import Mathlib

/- Fixed-length capacity reduction for the logarithmically improved budget.
   Adapted from the verified D/L1 bridge, sub_8ce61d04bfdc3772c0c03c5b766d5bc1.
   The counting and amplification tools were adapted from zsyty,
   sub_679f34c86488510e59fa83547b3fc229, LinearWeightedUpgrade. -/
private abbrev SCSavedBridge.Sm (X : Type) := Finset (X × Bool)
namespace SCSavedBridge
open Finset
open scoped Classical
noncomputable section
private abbrev Cl (X : Type) := Set (X → Bool)
private def works {X : Type} (f : X → Bool) (S : Sm X) :=
    ∀ x y, (x,y) ∈ S → f x = y
private def real {X : Type} (H : Cl X) (S : Sm X) := ∃ h ∈ H, works h S
private def Test {X : Type} (F : Finset (Sm X)) (k : ℕ) (w : Sm X → ℕ) : Prop :=
    ∃ g : Sm X → X → Bool,
      (∑ S ∈ F, w S) ≤ ∑ S ∈ F, ∑ T ∈ S.powerset,
        if T.card ≤ k ∧ works (g T) S then w S else 0
private def Uniform {X : Type} (H : Cl X) (k : ℕ) :=
    ∀ F : Finset (Sm X), (∀ S ∈ F, real H S) → Test F k (fun _ => 1)
private def bins (n k : ℕ) : ℕ := ∑ i ∈ range (k+1), n.choose i
private def big (m k : ℕ) : ℕ := (2^34)^(k+1) * (bins (3*m) k)^2
private def level (k : ℕ) := 32*(k+1)
private def cutoff (k : ℕ) := 2^20*(k+1)
variable {X : Type} [Fintype X]
private def keys (X : Type) [Fintype X] (k : ℕ) : Finset (Sm X) :=
  univ.filter fun T : Sm X => T.card ≤ k
private def val (F : Finset (Sm X)) (w : Sm X → ℕ) (T : Sm X) (f : X → Bool) :=
  ∑ S ∈ F, if T ⊆ S ∧ works f S then w S else 0
private def cap (F : Finset (Sm X)) (w : Sm X → ℕ) (T : Sm X) :=
  univ.sup fun f : X → Bool => val F w T f
private def total (F : Finset (Sm X)) (w : Sm X → ℕ) (k : ℕ) :=
  ∑ T ∈ keys X k, cap F w T
end
end SCSavedBridge


namespace SCSavedBridge.Num
open Finset
open scoped Classical
noncomputable section

private lemma choose_scale {n d c k : ℕ} (h : n ≤ c*(d-k)) (t : ℕ) (ht : t ≤ k) :
    n.choose t ≤ c^t * d.choose t := by
  induction t with
  | zero => simp
  | succ i ih =>
    have hi : i ≤ k := by omega
    have h' : n-i ≤ c*(d-i) :=
      (Nat.sub_le n i).trans (h.trans (Nat.mul_le_mul_left _ (by omega)))
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
    calc
      _ = n.choose i * (n-i) := Nat.choose_succ_right_eq _ _
      _ ≤ c^i * d.choose i * (c*(d-i)) := Nat.mul_le_mul (ih hi) h'
      _ = c^(i+1) * d.choose (i+1) * (i+1) := by
        rw [mul_assoc (c^(i+1)), Nat.choose_succ_right_eq, pow_succ]
        ring

private lemma choose_lower {n k c : ℕ} (h : c*k ≤ n-k) :
    c^k ≤ n.choose k := by
  induction k with
  | zero => simp
  | succ i ih =>
    have h' : c*i ≤ n-i := by rw [Nat.mul_succ] at h; omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
    rw [Nat.choose_succ_right_eq, pow_succ, mul_assoc]
    exact Nat.mul_le_mul (ih h') (h.trans (by omega))

private lemma bins_scale {n d c k : ℕ} (hc : 1 ≤ c) (h : n ≤ c*(d-k)) :
    bins n k ≤ c^k * bins d k := by
  unfold bins
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hit : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  exact (choose_scale h i hit).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc hit))

private lemma bins_max {n k : ℕ} (h : k ≤ n) : bins n k ≤ 2^n := by
  rw [← Nat.sum_range_choose]
  exact sum_le_sum_of_subset (range_mono (by omega : k+1 ≤ n+1))

private lemma bins_one (n k : ℕ) : 1 ≤ bins n k := by
  have h : 0 ∈ range (k+1) := mem_range.mpr (by omega)
  simpa [bins] using single_le_sum (f := fun i => n.choose i) (fun _ _ => Nat.zero_le _) h

private lemma quotient {a d c : ℕ} (hd : 0 < d) (hc : 1 ≤ c) (ha : c*d ≤ a) :
    ∃ q, c ≤ q ∧ q*d ≤ a ∧ a+1 ≤ 2*q*d := by
  let q := a/d
  have hq : c ≤ q := (Nat.le_div_iff_mul_le hd).mpr ha
  refine ⟨q,hq,Nat.div_mul_le_self a d,?_⟩
  have h1 := Nat.mod_lt a hd
  have h2 : a % d + d*q = a := Nat.mod_add_div a d
  have h3 : d ≤ d*q := Nat.le_mul_of_pos_right d (hc.trans hq)
  rw [mul_assoc, mul_comm q d]
  omega

private lemma amp_step {q : ℕ} (hq : 2^14 ≤ q) :
    (256*q * (256*q)) * (2^34 * (2048*q)^2) * 2^32 ≤ q^31 := by
  have h : 2^104 ≤ q^27 :=
    (by decide : 2^104 ≤ (2^14)^27).trans (Nat.pow_le_pow_left hq 27)
  calc
    _ = 2^104 * q^4 := by ring
    _ ≤ q^27 * q^4 := Nat.mul_le_mul_right _ h
    _ = _ := (pow_add _ 27 4).symm

private lemma amp {k m : ℕ} (hm : cutoff k < m) :
    m*(m+1)*big m k*2^(level k) ≤ (m-k).choose (level k-k) := by
  unfold cutoff at hm
  let h := k+1
  have hh : 1 ≤ h := by unfold h; omega
  have hh' : k < h := by unfold h; omega
  have hl : level k = 32*h := rfl
  obtain ⟨q,hq,h0,h1⟩ := quotient (by omega : 0 < 64*h) (by decide : 1 ≤ 2^14)
    (by unfold h; omega : 2^14 * (64*h) ≤ m)
  have hq1 : 1 ≤ q := by omega
  have hq2 : 1 ≤ 384*q := by omega
  have h2 : m+1 ≤ 128*q*h := by rwa [show 2*q*(64*h) = 128*q*h by ring] at h1
  have h3 : 3*m ≤ 384*q*(2*h-k) := calc
    _ ≤ 3*(128*q*h) := Nat.mul_le_mul_left _ (by omega)
    _ = 384*q*h := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have h4 : m+1 ≤ (256*q)^h := calc
    _ ≤ 128*q*h := h2
    _ ≤ (128*q)^h * 2^h := by
      apply Nat.mul_le_mul
      · simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 128*q) hh
      · exact (Nat.lt_two_pow_self).le
    _ = _ := by rw [← mul_pow,show 128*q*2 = 256*q by ring]
  have h5 : bins (3*m) k ≤ (2048*q)^h := calc
    _ ≤ (384*q)^k * 2^(2*h) :=
      (bins_scale hq2 h3).trans (Nat.mul_le_mul_left _ (bins_max (by omega)))
    _ ≤ (384*q)^h * 2^(2*h) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq2 hh'.le)
    _ = (1536*q)^h := by rw [pow_mul,← mul_pow,show 384*q*2^2 = 1536*q by ring]
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have h6 : big m k ≤ (2^34 * (2048*q)^2)^h := by
    change (2^34)^h * (bins (3*m) k)^2 ≤ _
    rw [mul_pow, ← pow_mul (2048*q) 2 h, mul_comm 2 h, pow_mul (2048*q) h 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 2)
  have h7 : q * (level k-k) ≤ m-k-(level k-k) := calc
    _ ≤ q * (32*h) := Nat.mul_le_mul_left _ (by omega)
    _ = 32 * (q*h) := by ring
    _ ≤ _ := by
      have hhq : h ≤ q*h := Nat.le_mul_of_pos_left _ hq1
      rw [show q*(64*h) = 64*(q*h) by ring] at h0
      omega
  calc
    _ ≤ ((256*q)^h * (256*q)^h) * (2^34 * (2048*q)^2)^h * 2^(32*h) := by
      rw [hl]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
        ((Nat.le_succ _).trans h4) h4) h6)
    _ = ((256*q * (256*q)) * (2^34 * (2048*q)^2) * 2^32)^h := by
      rw [pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
    _ ≤ (q^31)^h := Nat.pow_le_pow_left (amp_step hq) h
    _ = q^(31*h) := (pow_mul _ _ _).symm
    _ ≤ q^(level k-k) := Nat.pow_le_pow_right hq1 (by omega)
    _ ≤ _ := choose_lower h7

end
end SCSavedBridge.Num


namespace SCSavedBridge.Main
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]

private lemma from_test {F : Finset (Sm X)} {k : ℕ} (ht : Test F k (fun _ => 1)) :
    ∃ g : Sm X → X → Bool, F.card ≤ ∑ T ∈ keys X k, val F (fun _ => 1) T (g T) := by
  obtain ⟨g,hg⟩ := ht
  refine ⟨g,?_⟩
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hg
  refine hg.trans (le_of_eq ?_)
  unfold val
  rw [sum_comm (s := keys X k)]
  apply sum_congr rfl
  intro S _
  have h₁ : S.powerset = univ.filter (fun T => T ⊆ S) := by ext; simp
  rw [h₁,keys,sum_filter,sum_filter]
  apply sum_congr rfl
  intro T _
  by_cases h : T ⊆ S <;> by_cases h' : T.card ≤ k <;> simp [h,h']

end
end SCSavedBridge.Main

namespace SCSavedBridge
open Finset
open scoped Classical
noncomputable section

private lemma cap_telescope (C : ℕ) (a : ℕ → ℕ) (ha0 : a 0 = 0)
    (ha : ∀ m, m * (m+1) * a m ≤ C) (n : ℕ) :
    ∑ m ∈ range (n+1), a m ≤ C := by
  have h (t : ℕ) : (t+1) * (∑ m ∈ range (t+1), a m) ≤ t * C := by
    induction t with
    | zero => simp [ha0]
    | succ t ih =>
      apply Nat.le_of_mul_le_mul_left _ (show 0 < t+1 by omega)
      rw [sum_range_succ]
      nlinarith only [ha (t+1), Nat.mul_le_mul_left (t+2) ih]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1 by omega)
  exact (h n).trans (Nat.mul_le_mul_right C (by omega))

private lemma cap_count {Y : Type} [DecidableEq Y] (S T : Finset Y) (k l : ℕ)
    (ht : T ⊆ S) (htk : T.card ≤ k) (hkl : k ≤ l) (hls : l ≤ S.card) :
    (S.card - k).choose (l - k) ≤ ((S.powersetCard l).filter (T ⊆ ·)).card := by
  rw [card_filter_powersetCard_subset T S l ht (by omega)]
  calc
    _ = (S.card-k).choose (S.card-l) :=
      Nat.choose_symm_of_eq_add (by omega)
    _ ≤ (S.card-T.card).choose (S.card-l) := Nat.choose_le_choose _ (by omega)
    _ = _ := Nat.choose_symm_of_eq_add (by omega)

private lemma cap_overlap {Y : Type} [DecidableEq Y] (T0 V0 : Finset (Finset Y)) (l : ℕ)
    (hV : ∀ V ∈ V0, V.card = l) (W : Finset Y → ℕ) :
    (∑ T ∈ T0, ∑ V ∈ V0.filter (T ⊆ ·), W V) ≤ 2^l * ∑ V ∈ V0, W V := by
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun V hv => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  apply Nat.mul_le_mul_right
  have hh : T0.filter (· ⊆ V) ⊆ V.powerset :=
    fun T ht => mem_powerset.mpr (mem_filter.mp ht).2
  exact (card_le_card hh).trans (by rw [card_powerset, hV V hv])

end
end SCSavedBridge

namespace SCSavedBridge
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]

private lemma cap_attain (F : Finset (Sm X)) (w : Sm X → ℕ) (T : Sm X) :
    ∃ f : X → Bool, cap F w T = val F w T f := by
  obtain ⟨f, _, he⟩ := exists_mem_eq_sup (univ : Finset (X → Bool))
    univ_nonempty (val F w T)
  exact ⟨f, he⟩

private lemma cap_lower (F : Finset (Sm X)) (w : Sm X → ℕ) (T : Sm X) (f : X → Bool) :
    val F w T f ≤ cap F w T :=
  le_sup (f := val F w T) (mem_univ f)

/-- Every weighted hit of T on a fixed-size sample occurs in a full family of extensions. -/
private lemma cap_extend {F G : Finset (Sm X)} (hs : F ⊆ G) (w : Sm X → ℕ)
    {m k l : ℕ} (hk : k ≤ l) (hl : l ≤ m) (he : ∀ S ∈ F, S.card = m)
    (T : Sm X) (ht : T.card ≤ k) :
    (m-k).choose (l-k) * cap F w T ≤
      ∑ V ∈ (powersetCard l (univ : Sm X)).filter (T ⊆ ·), cap G w V := by
  obtain ⟨f, hf⟩ := cap_attain F w T
  rw [hf]
  let E := (powersetCard l (univ : Sm X)).filter (T ⊆ ·)
  calc
    _ ≤ ∑ V ∈ E, val F w V f := by
      unfold val
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun S hS => ?_
      by_cases h : T ⊆ S ∧ works f S
      · rw [ite_eq_left h, ← he S hS]
        let U := (S.powersetCard l).filter (T ⊆ ·)
        have hu : U ⊆ E := by
          intro V hV
          obtain ⟨hvs, htv⟩ := mem_filter.mp hV
          exact mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨subset_univ _, (mem_powersetCard.mp hvs).2⟩, htv⟩
        calc
          _ ≤ U.card * w S := Nat.mul_le_mul_right (w S)
            (cap_count S T k l h.1 ht hk (by rw [he S hS]; exact hl))
          _ = ∑ V ∈ U, if V ⊆ S ∧ works f S then w S else 0 := by
            rw [← smul_eq_mul, ← sum_const]
            exact sum_congr rfl fun V hv => (ite_eq_left
              (And.intro (mem_powersetCard.mp (mem_filter.mp hv).1).1 h.2)).symm
          _ ≤ _ := sum_le_sum_of_subset hu
      · rw [ite_eq_right h, mul_zero]
        exact Nat.zero_le _
    _ ≤ _ := sum_le_sum fun V _ =>
      le_trans (show val F w V f ≤ val G w V f from sum_le_sum_of_subset hs)
        (cap_lower G w V f)

/-- Keys of size l are used only once in the enlarged budget. -/
private lemma cap_amplify {F G : Finset (Sm X)} (hs : F ⊆ G) (w : Sm X → ℕ)
    {m k l L : ℕ} (hk : k ≤ l) (hl : l ≤ m) (hL : l ≤ L)
    (he : ∀ S ∈ F, S.card = m) :
    (m-k).choose (l-k) * total F w k ≤ 2^l * total G w L := by
  let V0 := powersetCard l (univ : Sm X)
  have hv (V) (h : V ∈ V0) : V.card = l := (mem_powersetCard.mp h).2
  have hsub : V0 ⊆ keys X L := fun V h =>
    mem_filter.mpr ⟨mem_univ _, (hv V h).le.trans hL⟩
  unfold total
  rw [mul_sum]
  calc
    _ ≤ ∑ T ∈ keys X k, ∑ V ∈ V0.filter (T ⊆ ·), cap G w V :=
      sum_le_sum fun T ht => cap_extend hs w hk hl he T (mem_filter.mp ht).2
    _ ≤ 2^l * ∑ V ∈ V0, cap G w V := cap_overlap _ _ _ hv _
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)

end
end SCSavedBridge

namespace SCSavedBridge
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]

/-- A maximizing predictor can be required to fit the key itself when realizable.
If it does not already do so, its score is zero. -/
private lemma cap_choice {H : Cl X} (F G : Finset (Sm X)) (w : Sm X → ℕ)
    (hr : ∀ S ∈ F, real H S) (T : Sm X) :
    ∃ f : X → Bool, cap G w T = val G w T f ∧ (T ∈ F → works f T) := by
  obtain ⟨f, hf⟩ := cap_attain G w T
  by_cases h : T ∈ F → works f T
  · exact ⟨f, hf, h⟩
  push Not at h
  obtain ⟨p, _, hp⟩ := hr T h.1
  refine ⟨p, le_antisymm ?_ (cap_lower _ _ _ _), fun _ => hp⟩
  have hz : val G w T f = 0 := by
    refine sum_eq_zero fun S _ => ite_eq_right ?_
    exact fun hh => h.2 (fun x y hxy => hh.2 x y (hh.1 hxy))
  rw [hf, hz]
  exact Nat.zero_le _

private lemma cap_swap (G : Finset (Sm X)) (w : Sm X → ℕ)
    (g : Sm X → X → Bool) (L : ℕ) (hg : ∀ T, cap G w T = val G w T (g T)) :
    total G w L = ∑ S ∈ G, ∑ T ∈ S.powerset,
      if T.card ≤ L ∧ works (g T) S then w S else 0 := by
  unfold total
  simp_rw [hg]
  unfold val
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have he : S.powerset = (univ : Finset (Sm X)).filter (· ⊆ S) := by
    ext T
    simp
  rw [keys, he, sum_filter, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases hk : T.card ≤ L <;> by_cases ht : T ⊆ S <;> simp [hk, ht]

private lemma cap_test {H : Cl X} (F : Finset (Sm X)) (w : Sm X → ℕ)
    (hr : ∀ S ∈ F, real H S) (L : ℕ)
    (hb : ∀ G ⊆ F, (∀ S ∈ G, L < S.card) → (∑ S ∈ G, w S) ≤ total G w L) :
    Test F L w := by
  let G := F.filter (fun S => L < S.card)
  have hG : G ⊆ F := filter_subset _ _
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice (cap_choice F G w hr)
  refine ⟨g, ?_⟩
  let r := fun S : Sm X => ∑ T ∈ S.powerset,
    if T.card ≤ L ∧ works (g T) S then w S else 0
  have hlarge : (∑ S ∈ G, w S) ≤ ∑ S ∈ G, r S :=
    (hb G hG (fun S hS => (mem_filter.mp hS).2)).trans_eq
      (cap_swap G w g L (fun T => (hg T).1))
  let p := fun S : Sm X => L < S.card
  have hsmall : (∑ S ∈ F.filter (fun S => ¬ p S), w S) ≤
      ∑ S ∈ F.filter (fun S => ¬ p S), r S := by
    refine sum_le_sum fun S hS => ?_
    obtain ⟨hf, hh⟩ := mem_filter.mp hS
    have hk : S.card ≤ L := le_of_not_gt hh
    have hit : S.card ≤ L ∧ works (g S) S := ⟨hk, (hg S).2 hf⟩
    unfold r
    apply le_trans _ (single_le_sum (f := fun T : Sm X =>
      if T.card ≤ L ∧ works (g T) S then w S else 0)
      (fun _ _ => Nat.zero_le _) (mem_powerset.mpr (Subset.rfl : S ⊆ S)))
    rw [ite_eq_left hit]
  change (∑ S ∈ F, w S) ≤ ∑ S ∈ F, r S
  rw [← sum_filter_add_sum_filter_not F p w, ← sum_filter_add_sum_filter_not F p r]
  exact Nat.add_le_add hlarge hsmall

end
end SCSavedBridge

-- The following bridge is new. E counts hits at one exact key size.
namespace SCSavedBridge
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]
private def E (F : Finset (Sm X)) (k : ℕ) : ℕ :=
  ∑ T ∈ powersetCard k (univ : Sm X), univ.sup fun f : X → Bool =>
    (F.filter fun S => T ⊆ S ∧ works f S).card

private lemma E_sum (F : Finset (Sm X)) (k : ℕ) :
    E F k = ∑ T ∈ powersetCard k (univ : Sm X), cap F (fun _ => 1) T := by
  unfold E cap val
  simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

private lemma large_keys (F : Finset (Sm X)) (k : ℕ) :
    E F k ≤ total F (fun _ => 1) k := by
  rw [E_sum]
  exact sum_le_sum_of_subset fun T h => mem_filter.mpr
    ⟨mem_univ _, (mem_powersetCard.mp h).2.le⟩

private lemma many_extensions (n : ℕ) : 2^(3*n) ≤ (5*n).choose (2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_succ, Nat.mul_succ, Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h : 2*n ∈ Finset.range (2*n+2).succ := Finset.mem_range.mpr (by omega)
    have le := Finset.single_le_sum
      (f := fun i : ℕ => (5*n).choose i * (5:ℕ).choose (2*n+2-i))
      (fun _ _ => Nat.zero_le _) h
    rw [show 2*n+2-2*n=2 by omega] at le
    exact (Nat.mul_le_mul ih (show 2^3 ≤ Nat.choose 5 2 by decide)).trans le

private lemma fixed_from_uniform {H : Cl X} {k n m : ℕ} (hu : Uniform H k)
    (hkn : k ≤ n) (hm : 2*(3*n) ≤ m) (F : Finset (Sm X))
    (hr : ∀ S ∈ F, real H S) (hs : ∀ S ∈ F, S.card = m) :
    F.card ≤ E F (3*n) := by
  obtain ⟨g,hg⟩ := Main.from_test (hu F hr)
  have low : F.card ≤ total F (fun _ => 1) n := by
    refine hg.trans ((sum_le_sum (fun T _ => cap_lower F (fun _ => 1) T (g T))).trans ?_)
    exact sum_le_sum_of_subset (fun T h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans hkn⟩)
  have bound : 2^(3*n) ≤ (m-n).choose (3*n-n) := by
    rw [show 3*n-n=2*n by omega]
    exact (many_extensions n).trans (Nat.choose_le_choose _ (by omega))
  let V0 := powersetCard (3*n) (univ : Sm X)
  have hv (V) (h : V ∈ V0) : V.card = 3*n := (mem_powersetCard.mp h).2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(3*n) by positivity)
  refine (Nat.mul_le_mul bound low).trans ?_
  rw [E_sum]
  unfold total
  rw [mul_sum]
  exact (sum_le_sum (fun T h => cap_extend (Subset.refl F) (fun _ => 1)
    (show n ≤ 3*n by omega) (by omega) hs T (mem_filter.mp h).2)).trans
      (cap_overlap _ _ _ hv _)

private lemma least_bad (P : Finset (Sm X) → Prop) (F : Finset (Sm X)) (bad : P F) :
    ∃ G ⊆ F, P G ∧ ∀ R ⊂ G, ¬ P R := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases q : ∃ G, G ⊂ F ∧ P G
    · obtain ⟨G,hs,hg⟩ := q
      obtain ⟨R,hr,hm⟩ := ih G hs hg
      exact ⟨R,hr.trans hs.1,hm⟩
    · exact ⟨F,Finset.Subset.refl _,bad,fun G hs hg => q ⟨G,hs,hg⟩⟩

-- zsyty's cap_layers, with w fixed before the per-layer hypothesis.
private lemma cap_layers_fixed {H : Cl X} {k : ℕ} (w : Sm X → ℕ)
    (layer : ∀ m : ℕ, cutoff k < m → ∀ (F : Finset (Sm X)) ,
      (∀ S ∈ F, real H S) → (∀ S ∈ F, S.card = m) →
        (∑ S ∈ F, w S) ≤ big m k * total F w k)
    (amp : ∀ m : ℕ, cutoff k < m →
      m*(m+1)*big m k*2^(level k) ≤ (m-k).choose (level k-k))
    (G : Finset (Sm X))
    (hr : ∀ S ∈ G, real H S) (hs : ∀ S ∈ G, cutoff k < S.card) :
    (∑ S ∈ G, w S) ≤ total G w (cutoff k) := by
  let F := fun m : ℕ => G.filter (fun S => S.card = m)
  let a := fun m : ℕ => ∑ S ∈ F m, w S
  have he (m) (S) (h : S ∈ F m) : S.card = m := (mem_filter.mp h).2
  have hsub (m) : F m ⊆ G := filter_subset _ _
  have hz (m) (h : m ≤ cutoff k) : a m = 0 := by
    apply sum_eq_zero
    intro S hS
    exact False.elim ((not_le.mpr (hs S (hsub m hS))) ((he m S hS).le.trans h))
  have hb (m) : m*(m+1) * a m ≤ total G w (cutoff k) := by
    by_cases hm : cutoff k < m
    · have hkl : k ≤ level k := by unfold level; omega
      have hlc : level k ≤ cutoff k := by unfold level cutoff; norm_num
      have hp := cap_amplify (hsub m) w hkl (hlc.trans hm.le) hlc (he m)
      have h1 : a m ≤ big m k * total (F m) w k :=
        layer m hm (F m) (fun S hS => hr S (hsub m hS)) (he m)
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(level k) by positivity)
      calc
        _ ≤ 2^(level k) * (m*(m+1) * (big m k * total (F m) w k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
        _ = m*(m+1)*big m k*2^(level k) * total (F m) w k := by
          rw [← Nat.mul_assoc (m*(m+1)) (big m k), ← Nat.mul_assoc (2^(level k)),
            Nat.mul_comm (2^(level k)) (m*(m+1)*big m k)]
        _ ≤ (m-k).choose (level k-k) * total (F m) w k :=
          Nat.mul_le_mul_right _ (amp m hm)
        _ ≤ _ := hp
    · rw [hz m (le_of_not_gt hm), mul_zero]
      exact Nat.zero_le _
  have hmap : ∀ S ∈ G, S.card ∈ range (G.sup Finset.card + 1) :=
    fun S hS => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Finset.card) hS))
  rw [← sum_fiberwise_of_maps_to hmap w]
  exact cap_telescope _ a (hz _ (Nat.zero_le _)) hb _

private lemma fixed_to_uniform {H : Cl X} {k : ℕ}
    (ok : ∀ m, 2*k ≤ m → ∀ F : Finset (Sm X), (∀ S ∈ F, real H S) →
      (∀ S ∈ F, S.card = m) → F.card ≤ E F k) : Uniform H (cutoff k) := by
  intro F hr
  apply cap_test F _ hr
  intro G sub hl
  refine cap_layers_fixed (H := H) (k := k) (fun _ => 1) ?_ (fun _ hm => Num.amp hm) G
    (fun S h => hr S (sub h)) hl
  intro m hm A ra ha
  -- Only the all-ones weighting is needed below.
  have hm' : 2*k ≤ m := by unfold cutoff at hm; norm_num at hm; omega
  have h := (ok m hm' A ra ha).trans (large_keys A k)
  have hp : 0 < big m k := by
    have hp : 0 < bins (3*m) k := Num.bins_one _ _
    unfold big
    positivity
  simpa using h.trans (Nat.le_mul_of_pos_left (total A (fun _ => 1) k) hp)

private lemma log_bounds {d : ℕ} (hd : 0 < d) :
    1 + Nat.log 2 d ≤ d ∧ 1 + Nat.log 2 d ≤ d*d := by
  have h := Nat.log_lt_self 2 hd.ne'
  have h1 : 1 + Nat.log 2 d ≤ d := by omega
  exact ⟨h1,h1.trans (Nat.le_mul_of_pos_left _ hd)⟩

private lemma scale_bounds (a : ℕ) {d : ℕ} (hd : 0 < d) :
    let L := 1 + Nat.log 2 d
    let q := a*d*d / L + 1
    a*d*d ≤ q*L ∧ q*L ≤ (a+1)*d*d := by
  intro L q
  have hL : 0 < L := by unfold L; omega
  have lo := Nat.mod_lt (a*d*d) hL
  have hi := Nat.div_mul_le_self (a*d*d) L
  have e := Nat.div_add_mod (a*d*d) L
  rw [Nat.mul_comm L] at e
  have hl : L ≤ d*d := (log_bounds hd).2
  unfold q
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul a 1, Nat.one_mul, Nat.add_mul]
  omega


private theorem bridge : ((by
    classical
    let Sample (X : Type) := Finset (X × Bool)
    let Family (X : Type) := Finset (Sample X)
    let fits {X : Type} (f : X → Bool) (S : Sample X) : Prop :=
      ∀ x y, (x,y) ∈ S → f x = y
    let vc {X : Type} (H : Set (X → Bool)) (d : ℕ) : Prop :=
      ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
    let valid {X : Type} (H : Set (X → Bool)) (m : ℕ) (S : Sample X) : Prop :=
      (∃ h ∈ H, fits h S) ∧ S.card = m
    let keys (X : Type) [Fintype X] (k : ℕ) := (Finset.univ : Sample X).powersetCard k
    let wins {X : Type} (F : Family X) (T : Sample X) (f : X → Bool) :=
      F.filter fun S => T ⊆ S ∧ fits f S
    let cap {X : Type} [Fintype X] (F : Family X) (T : Sample X) :=
      Finset.univ.sup fun f : X → Bool => (wins F T f).card
    let total {X : Type} [Fintype X] (F : Family X) (k : ℕ) := ∑ T ∈ keys X k, cap F T
    let deficit {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop := total F k < F.card
    let Core {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop :=
      (∀ S ∈ F, ∃ h, fits h S) ∧ deficit F k ∧ ∀ G ⊂ F, G.card ≤ total G k
    exact
      ∃ A : ℕ, 0 < A ∧
      ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d n m : ℕ) (F : Family X),
        0 < d → A*d*d ≤ n*(1 + Nat.log 2 d) → 2*(3*n) ≤ m → vc H d →
        (∀ Q ∈ F, valid H m Q) → Core F (3*n) → False) ↔ (by
    classical
    let Smp (X : Type) := Finset (X × Bool)
    let ClassB (X : Type) := Set (X → Bool)
    let VC {X : Type} (H : ClassB X) (d : ℕ) :=
      ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
    let works {X : Type} (f : X → Bool) (S : Smp X) :=
      ∀ x y, (x,y) ∈ S → f x = y
    let real {X : Type} (H : ClassB X) (S : Smp X) := ∃ h ∈ H, works h S
    let Test {X : Type} (F : Finset (Smp X)) (k : ℕ) (w : Smp X → ℕ) : Prop :=
      ∃ g : Smp X → X → Bool,
        (∑ S ∈ F, w S) ≤ ∑ S ∈ F, ∑ T ∈ S.powerset,
          if T.card ≤ k ∧ works (g T) S then w S else 0
    let Uniform {X : Type} (H : ClassB X) (k : ℕ) :=
      ∀ F : Finset (Smp X), (∀ S ∈ F, real H S) → Test F k (fun _ => 1)
    let Cost := ℕ → ℕ → ℕ → Prop
    let Rule := ∀ {X : Type}, ClassB X → ℕ → Prop
    let savedLog : Cost := fun A d k => k * (1 + Nat.log 2 d) ≤ A*d*d
    let Reach (c : Cost) (P : Rule) (A d : ℕ) {X : Type} (H : ClassB X) :=
      ∃ k, c A d k ∧ P H k
    let Bound (c : Cost) (P : Rule) :=
      ∃ A : ℕ, ∀ (X : Type) [Fintype X] (H : ClassB X) (d : ℕ),
        0 < d → VC H d → Reach c P A d H
    exact Bound savedLog (@Uniform))) := by
  constructor
  · rintro ⟨A,_,elim⟩
    refine ⟨2^20*(3*(A+1)+1), ?_⟩
    intro X inst H d hd hv
    let L := 1 + Nat.log 2 d
    let n := A*d*d / L + 1
    have hLo : A*d*d ≤ n*L := (scale_bounds A hd).1
    have hHi : n*L ≤ (A+1)*d*d := (scale_bounds A hd).2
    refine ⟨cutoff (3*n), ?_, ?_⟩
    · change 2^20*(3*n+1)*L ≤ 2^20*(3*(A+1)+1)*d*d
      calc
        _ = 2^20 * (3*(n*L)+L) := by ring
        _ ≤ 2^20 * (3*((A+1)*d*d)+d*d) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left 3 hHi) (log_bounds hd).2)
        _ = _ := by ring
    apply fixed_to_uniform (H := H) (k := 3*n)
    intro m hm F hr hs
    by_contra! bad
    obtain ⟨G,sub,fail,minimal⟩ := least_bad (fun R => E R (3*n) < R.card) F bad
    apply elim X H d n m G hd hLo hm hv (fun S a => ⟨hr S (sub a), hs S (sub a)⟩)
    refine ⟨?_,fail,fun R ss => le_of_not_gt (minimal R ss)⟩
    intro S hS
    obtain ⟨f,_,hit⟩ := hr S (sub hS)
    exact ⟨f,hit⟩
  · rintro ⟨A,hA⟩
    refine ⟨A+1, by omega, ?_⟩
    intro X inst H d n m F hd hn hm hv hF hcore
    obtain ⟨k,hk,hu⟩ := hA X H d hd hv
    change k * (1 + Nat.log 2 d) ≤ A*d*d at hk
    have ha : A*d*d ≤ (A+1)*d*d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hkn : k ≤ n :=
      Nat.le_of_mul_le_mul_right (hk.trans (ha.trans hn)) (by omega)
    apply (not_lt_of_ge (show F.card ≤ E F (3*n) from ?_)) hcore.2.1
    exact fixed_from_uniform (H := H) hu hkn hm F (fun S a => (hF S a).1) (fun S a => (hF S a).2)


end
end SCSavedBridge

theorem Conjectures.SampleCompression.SubquadraticDeficitEquivalence : ((by
    classical
    let Sample (X : Type) := Finset (X × Bool)
    let Family (X : Type) := Finset (Sample X)
    let fits {X : Type} (f : X → Bool) (S : Sample X) : Prop :=
      ∀ x y, (x,y) ∈ S → f x = y
    let vc {X : Type} (H : Set (X → Bool)) (d : ℕ) : Prop :=
      ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
    let valid {X : Type} (H : Set (X → Bool)) (m : ℕ) (S : Sample X) : Prop :=
      (∃ h ∈ H, fits h S) ∧ S.card = m
    let keys (X : Type) [Fintype X] (k : ℕ) := (Finset.univ : Sample X).powersetCard k
    let wins {X : Type} (F : Family X) (T : Sample X) (f : X → Bool) :=
      F.filter fun S => T ⊆ S ∧ fits f S
    let cap {X : Type} [Fintype X] (F : Family X) (T : Sample X) :=
      Finset.univ.sup fun f : X → Bool => (wins F T f).card
    let total {X : Type} [Fintype X] (F : Family X) (k : ℕ) := ∑ T ∈ keys X k, cap F T
    let deficit {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop := total F k < F.card
    let Core {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop :=
      (∀ S ∈ F, ∃ h, fits h S) ∧ deficit F k ∧ ∀ G ⊂ F, G.card ≤ total G k
    exact
      ∃ A : ℕ, 0 < A ∧
      ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d n m : ℕ) (F : Family X),
        0 < d → A*d*d ≤ n*(1 + Nat.log 2 d) → 2*(3*n) ≤ m → vc H d →
        (∀ Q ∈ F, valid H m Q) → Core F (3*n) → False) ↔ (by
    classical
    let Smp (X : Type) := Finset (X × Bool)
    let ClassB (X : Type) := Set (X → Bool)
    let VC {X : Type} (H : ClassB X) (d : ℕ) :=
      ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
    let works {X : Type} (f : X → Bool) (S : Smp X) :=
      ∀ x y, (x,y) ∈ S → f x = y
    let real {X : Type} (H : ClassB X) (S : Smp X) := ∃ h ∈ H, works h S
    let Test {X : Type} (F : Finset (Smp X)) (k : ℕ) (w : Smp X → ℕ) : Prop :=
      ∃ g : Smp X → X → Bool,
        (∑ S ∈ F, w S) ≤ ∑ S ∈ F, ∑ T ∈ S.powerset,
          if T.card ≤ k ∧ works (g T) S then w S else 0
    let Uniform {X : Type} (H : ClassB X) (k : ℕ) :=
      ∀ F : Finset (Smp X), (∀ S ∈ F, real H S) → Test F k (fun _ => 1)
    let Cost := ℕ → ℕ → ℕ → Prop
    let Rule := ∀ {X : Type}, ClassB X → ℕ → Prop
    let savedLog : Cost := fun A d k => k * (1 + Nat.log 2 d) ≤ A*d*d
    let Reach (c : Cost) (P : Rule) (A d : ℕ) {X : Type} (H : ClassB X) :=
      ∃ k, c A d k ∧ P H k
    let Bound (c : Cost) (P : Rule) :=
      ∃ A : ℕ, ∀ (X : Type) [Fintype X] (H : ClassB X) (d : ℕ),
        0 < d → VC H d → Reach c P A d H
    exact Bound savedLog (@Uniform))) := by
  exact SCSavedBridge.bridge
