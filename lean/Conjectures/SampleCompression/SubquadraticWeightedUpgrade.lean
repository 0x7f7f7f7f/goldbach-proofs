import Mathlib



private abbrev SC.Sm (X : Type) := Finset (X × Bool)
namespace SC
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
private def Weighted {X : Type} (H : Cl X) (k : ℕ) :=
    ∀ F : Finset (Sm X), (∀ S ∈ F, real H S) → ∀ w : Sm X → ℕ, Test F k w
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
end SC


namespace SC.Num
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

private lemma ratio {n m k t : ℕ} (hm : cutoff k < m) (hn : 2^24*m < n) (ht : t ≤ k) :
    (2*n).choose t ≤ 4^k * (n-m).choose t := by
  unfold cutoff at hm
  have h : 2*n ≤ 4*(n-m-k) := by omega
  exact (choose_scale h t ht).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 1 ≤ 4) ht))

private lemma small {n m k : ℕ} (hm : cutoff k < m) (hn : n ≤ 2^24*m) :
    bins (2*n) k ≤ big m k := by
  unfold cutoff at hm
  apply (bins_scale (by decide : 1 ≤ 2^24) (by omega : 2*n ≤ 2^24 * (3*m-k))).trans
  unfold big
  apply Nat.mul_le_mul
  · exact (Nat.pow_le_pow_left (by decide : 2^24 ≤ 2^34) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · simpa using Nat.pow_le_pow_right (bins_one (3*m) k) (by decide : 1 ≤ 2)

private lemma absorb {n m k : ℕ} (hm : cutoff k < m) (hn : 2^24*m < n) :
    64 * (2*n).choose m * (bins (2*n) k)^2 ≤ (n-m).choose (3*m) := by
  unfold cutoff at hm
  obtain ⟨q,hq,h0,h1⟩ := quotient (by omega : 0 < 8*m) (by decide : 1 ≤ 2^21)
    (by omega : 2^21*(8*m) ≤ n)
  have hq1 : 1 ≤ q := by omega
  have hq2 : 1 ≤ 32*q := by omega
  have h2 : 2*n ≤ (32*q)*m := by
    rw [show 2*q*(8*m) = 16*(q*m) by ring] at h1
    rw [mul_assoc]
    omega
  have h3 : 2*n ≤ (32*q)*(2*m-m) := by rwa [show 2*m-m = m by omega]
  have h4 : 2*n ≤ (32*q)*(2*m-k) := h2.trans (Nat.mul_le_mul_left _ (by omega))
  have ha : (2*n).choose m ≤ (32*q)^m * 2^(2*m) :=
    (choose_scale h3 m le_rfl).trans (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))
  have hb : bins (2*n) k ≤ (32*q)^k * 2^(2*m) :=
    (bins_scale hq2 h4).trans (Nat.mul_le_mul_left _ (bins_max (by omega)))
  have hc : (bins (2*n) k)^2 ≤ (32*q)^m * 2^(4*m) := calc
    _ ≤ ((32*q)^k * 2^(2*m))^2 := Nat.pow_le_pow_left hb 2
    _ = (32*q)^(2*k) * 2^(4*m) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq2 (by omega))
  have hd : q*(3*m) ≤ n-m-3*m := by
    have hq' : m ≤ q*m := Nat.le_mul_of_pos_left _ hq1
    rw [show q*(8*m) = 8*(q*m) by ring] at h0
    rw [show q*(3*m) = 3*(q*m) by ring]
    omega
  have he : 64 ≤ 2^m := by
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 6 ≤ m)
  calc
    _ ≤ 2^m * ((32*q)^m * 2^(2*m)) * ((32*q)^m * 2^(4*m)) :=
      Nat.mul_le_mul (Nat.mul_le_mul he ha) hc
    _ = (2^17 * q^2)^m := by
      rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      ring
    _ ≤ (q^3)^m := Nat.pow_le_pow_left
      (by rw [pow_succ' q 2]; exact Nat.mul_le_mul_right _ (by omega)) _
    _ = q^(3*m) := (pow_mul _ _ _).symm
    _ ≤ _ := choose_lower hd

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
end SC.Num


namespace SC.Main
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]

private def graph (f : X → Bool) : Sm X := univ.image fun x => (x, f x)

private lemma graph_works (f : X → Bool) : works f (graph f) := by
  rintro x y h
  obtain ⟨z,_,e⟩ := mem_image.mp h
  cases e
  rfl

private lemma graph_card (f : X → Bool) : (graph f).card = Fintype.card X := by
  unfold graph
  rw [card_image_of_injective _ (by intro x y e; exact (Prod.mk.inj e).1),card_univ]

private lemma into_graph {f : X → Bool} {S : Sm X} (h : works f S) : S ⊆ graph f := by
  rintro ⟨x,y⟩ hx
  exact mem_image.mpr ⟨x,mem_univ _,Prod.ext rfl (h x y hx)⟩

private lemma works_of_subset {f : X → Bool} {S U : Sm X} (h : works f U)
    (hs : S ⊆ U) : works f S := fun x y hx => h x y (hs hx)

private lemma graph_eq {f g : X → Bool} (h : works f (graph g)) : f = g := by
  funext x
  exact h _ _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩)

private lemma key_count (X : Type) [Fintype X] (k : ℕ) :
    (keys X k).card = bins (2*Fintype.card X) k := by
  have hm : ∀ T ∈ keys X k, T.card ∈ range (k+1) := by
    intro T h
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  rw [show (keys X k).card = ∑ _ ∈ keys X k, (1:ℕ) by simp]
  rw [← sum_fiberwise_of_maps_to (g := fun T : Sm X => T.card) hm]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have eq : ((keys X k).filter fun T => T.card = i) =
      (univ : Finset (X × Bool)).powersetCard i := by
    ext T
    simp only [keys,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
    omega
  rw [eq]
  simp [card_powersetCard,Fintype.card_prod,mul_comm]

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

private lemma to_total {F : Finset (Sm X)} (w : Sm X → ℕ) (k : ℕ)
    (f : X → Bool) : (∑ S ∈ F, if works f S then w S else 0) ≤ total F w k := by
  have h := Finset.le_sup (s := (univ : Finset (X → Bool)))
    (f := fun h => val F w ∅ h) (mem_univ f)
  have h' : (∅ : Sm X) ∈ keys X k := by simp [keys]
  refine le_trans (b := cap F w ∅) ?_ (single_le_sum
    (f := cap F w) (fun _ _ => Nat.zero_le _) h')
  simpa [val,cap] using h

end
end SC.Main


namespace SC.Main
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]

private lemma bound_full {k : ℕ} {H : Cl X} (h : Uniform H k) :
    (univ.filter fun f : X → Bool => f ∈ H).card ≤ bins (2*Fintype.card X) k := by
  let A := univ.filter fun f : X → Bool => f ∈ H
  have hg : ∀ S ∈ A.image graph, real H S := by
    intro S hS
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hS
    exact ⟨f,(mem_filter.mp hf).2,graph_works f⟩
  obtain ⟨g,hg'⟩ := from_test (h _ hg)
  have hi : Function.Injective (@graph X _) := by
    intro f f' he
    apply graph_eq
    rw [← he]
    exact graph_works f
  rw [card_image_of_injective _ hi] at hg'
  refine hg'.trans ?_
  rw [← key_count X k,show (keys X k).card = ∑ _ ∈ keys X k, (1:ℕ) by simp]
  apply sum_le_sum
  intro T _
  unfold val
  rw [sum_image hi.injOn]
  refine le_trans (b := ∑ f ∈ A, if g T = f then (1:ℕ) else 0) (sum_le_sum ?_) ?_
  · intro f _
    split
    · rename_i hh
      rw [if_pos (graph_eq hh.2)]
    · exact Nat.zero_le _
  · rw [sum_ite_eq]
    split <;> omega

private lemma small_layer {H : Cl X} {k : ℕ} (h : Uniform H k)
    (F : Finset (Sm X)) (w : Sm X → ℕ) (hr : ∀ S ∈ F, real H S) :
    (∑ S ∈ F, w S) ≤ bins (2*Fintype.card X) k * total F w k := by
  let A := univ.filter fun f : X → Bool => f ∈ H
  refine le_trans (b := ∑ S ∈ F, ∑ f ∈ A, if works f S then w S else 0)
    (sum_le_sum ?_) ?_
  · intro S hS
    obtain ⟨f,hf,hs⟩ := hr _ hS
    exact (le_of_eq (if_pos hs).symm).trans
      (single_le_sum (f := fun f => if works f S then w S else 0)
        (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,hf⟩ : f ∈ A))
  · rw [sum_comm]
    refine le_trans (sum_le_sum (fun f (_ : f ∈ A) => to_total (F := F) w k f)) ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (bound_full h)
end
end SC.Main


namespace SC.Main
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]
private def score (g : Sm X → X → Bool) (S U T V : Sm X) : ℕ :=
  if T ⊆ S ∧ works (g (T ∪ V)) S ∧ V ⊆ U then 1 else 0

private lemma project_one (k : ℕ) (S U : Sm X) (g : Sm X → X → Bool) :
    (∑ P ∈ keys X k, if P ⊆ S ∪ U ∧ works (g P) (S ∪ U) then (1:ℕ) else 0) ≤
    ∑ T ∈ keys X k, ∑ V ∈ keys X k, score g S U T V := by
  let K := keys X k
  let d := fun P : Sm X => (P ∩ S, P ∩ U)
  let J := K.filter fun P => P ⊆ S ∪ U ∧ works (g P) (S ∪ U)
  have hd (P : Sm X) (hP : P ∈ J) : (d P).1 ∪ (d P).2 = P := by
    have h := (mem_filter.mp hP).2.1
    exact (inter_union_distrib_left P S U).symm.trans (inter_eq_left.mpr h)
  have hi : Set.InjOn d ↑J := by
    intro P hP Q hQ he
    exact (hd P hP).symm.trans ((congrArg (fun v : Sm X × Sm X => v.1 ∪ v.2) he).trans (hd Q hQ))
  have hm : J.image d ⊆ K ×ˢ K := by
    intro a ha
    obtain ⟨P,hP,rfl⟩ := mem_image.mp ha
    have hp := (mem_filter.mp (mem_filter.mp hP).1).2
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,(card_le_card inter_subset_left).trans hp⟩,
       mem_filter.mpr ⟨mem_univ _,(card_le_card inter_subset_left).trans hp⟩⟩
  rw [← sum_filter,← sum_product']
  refine sum_le_sum_of_injOn d hi hm ?_ (fun _ _ _ => Nat.zero_le _)
  intro P hP
  change 1 ≤ score g S U (d P).1 (d P).2
  rw [score,hd P hP]
  exact le_of_eq (if_pos ⟨inter_subset_right,
    works_of_subset (mem_filter.mp hP).2.2 subset_union_left,inter_subset_right⟩).symm

private def load (R : Sm X → Finset (Sm X)) (S V : Sm X) :=
  ((R S).filter fun U => V ⊆ U).card

private lemma project_many {H : Cl X} {k : ℕ} (h : Uniform H k)
    (F : Finset (Sm X)) (R : Sm X → Finset (Sm X))
    (hr : ∀ S ∈ F, ∀ U ∈ R S, real H (S ∪ U))
    (hi : ∀ S ∈ F, ∀ U ∈ R S, ∀ T ∈ F, ∀ V ∈ R T, S ∪ U = T ∪ V → S = T ∧ U = V) :
    ∃ g : Sm X → X → Bool, (∑ S ∈ F, (R S).card) ≤
      ∑ T ∈ keys X k, ∑ V ∈ keys X k, ∑ S ∈ F,
        if T ⊆ S ∧ works (g (T ∪ V)) S then load R S V else 0 := by
  let f := fun a : Σ _ : Sm X, Sm X => a.1 ∪ a.2
  let J := F.sigma R
  have hf : Set.InjOn f ↑J := by
    rintro ⟨S,U⟩ hu ⟨T,V⟩ hv he
    obtain ⟨hS,hU⟩ := mem_sigma.mp hu
    obtain ⟨hT,hV⟩ := mem_sigma.mp hv
    obtain ⟨rfl,rfl⟩ := hi S hS U hU T hT V hV he
    rfl
  have ha : ∀ W ∈ J.image f, real H W := by
    intro W hW
    obtain ⟨⟨S,U⟩,hu,rfl⟩ := mem_image.mp hW
    obtain ⟨hS,hU⟩ := mem_sigma.mp hu
    exact hr S hS U hU
  obtain ⟨g,hg⟩ := from_test (h _ ha)
  rw [card_image_of_injOn hf,show J = F.sigma R from rfl,card_sigma] at hg
  refine ⟨g,hg.trans ?_⟩
  unfold val
  rw [sum_comm,sum_image hf]
  let K := keys X k
  refine le_trans (b := ∑ a ∈ J, ∑ T ∈ K, ∑ V ∈ K, score g a.1 a.2 T V)
    (sum_le_sum fun a _ => project_one k a.1 a.2 g) ?_
  rw [sum_comm]
  apply sum_le_sum
  intro T _
  rw [sum_comm]
  apply sum_le_sum
  intro V _
  dsimp only [J]
  rw [sum_sigma]
  apply sum_le_sum
  intro S _
  by_cases h1 : T ⊆ S
  · by_cases h2 : works (g (T ∪ V)) S
    · rw [if_pos ⟨h1,h2⟩,load,card_filter]
      simp only [score,h1,h2,true_and,le_refl]
    · simp [score,h1,h2]
  · simp [score,h1]
end
end SC.Main


namespace SC.Main
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]

private def charge (F : Finset (Sm X)) (R : Sm X → Finset (Sm X))
    (g : Sm X → X → Bool) (T V : Sm X) :=
  ∑ S ∈ F, if T ⊆ S ∧ works (g (T ∪ V)) S then load R S V else 0

private lemma charge_one (F : Finset (Sm X)) (R : Sm X → Finset (Sm X))
    (w a : Sm X → ℕ) (W L d c : ℕ)
    (ha : ∀ S ∈ F, W*a S ≤ L*w S)
    (g : Sm X → X → Bool) (T V : Sm X)
    (hl : ∀ S ∈ F, load R S V ≤ 1 + c * a S / d) :
    d * (W * charge F R g T V) ≤ d * (W * F.card) + c * L * cap F w T := by
  let b := g (T ∪ V)
  have hval : val F w T b ≤ cap F w T :=
    le_sup (f := val F w T) (mem_univ b)
  refine le_trans (b := d * (W * F.card) + c * L * val F w T b)
    ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hval) _)
  have hf : F.card = ∑ _ ∈ F, (1:ℕ) := by simp
  unfold charge val
  rw [hf,mul_sum,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  by_cases hp : T ⊆ S ∧ works b S
  · dsimp only [b] at *
    rw [if_pos hp,if_pos hp]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hl S hS))).trans ?_
    rw [Nat.mul_add,Nat.mul_add]
    apply Nat.add_le_add_left
    calc
      _ = W * (d * (c * a S / d)) := by ring
      _ ≤ W * (c * a S) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ = c * (W * a S) := by ring
      _ ≤ c * (L * w S) := Nat.mul_le_mul_left _ (ha S hS)
      _ = _ := by ring
  · dsimp only [b] at hp
    rw [if_neg hp]
    simp

private lemma charge_bin {m k : ℕ} (hm : cutoff k < m)
    (hn : 2^24*m < Fintype.card X)
    (F : Finset (Sm X)) (R : Sm X → Finset (Sm X))
    (w a : Sm X → ℕ) (W L : ℕ) (ha : ∀ S ∈ F, W*a S ≤ L*w S)
    (hl : ∀ S ∈ F, ∀ V : Sm X, V.card ≤ k →
        load R S V ≤ 1 + 4*bins (3*m) k*a S*((3*m).choose V.card)/((Fintype.card X-m).choose V.card))
    (g : Sm X → X → Bool) (T : Sm X) (t : ℕ) (ht : t ≤ k) :
    W * (∑ V ∈ (univ : Finset (X × Bool)).powersetCard t, charge F R g T V) ≤
      (2*Fintype.card X).choose t * (W*F.card) +
      (3*m).choose t * (4^k*4*bins (3*m) k*L*cap F w T) := by
  let d := (Fintype.card X-m).choose t
  let c := 4*bins (3*m) k*((3*m).choose t)
  let J := (univ : Finset (X × Bool)).powersetCard t
  have hd : 0 < d := by
    unfold d
    apply Nat.choose_pos
    unfold cutoff at hm
    omega
  have hc : J.card = (2*Fintype.card X).choose t := by
    simp [J,card_powersetCard,Fintype.card_prod,mul_comm]
  have hb (V : Sm X) (hv : V ∈ J) :
      d * (W * charge F R g T V) ≤ d*(W*F.card)+c*L*cap F w T := by
    apply charge_one F R w a W L d c ha g T V
    intro S hS
    have he := (mem_powersetCard.mp hv).2
    have h0 := hl S hS V (he.trans_le ht)
    rw [he] at h0
    unfold c d
    rwa [mul_right_comm (4*bins (3*m) k) _ (a S)]
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [mul_sum _ _ W,mul_sum _ _ d]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,smul_eq_mul,hc,mul_add,mul_add d]
  apply Nat.add_le_add
  · exact le_of_eq (by ring)
  · refine (Nat.mul_le_mul_right _ (Num.ratio hm hn ht)).trans ?_
    unfold d c
    exact le_of_eq (by ring)
end
end SC.Main


namespace SC.Main
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]

private lemma sum_keys (k : ℕ) (f : Sm X → ℕ) :
    (∑ V ∈ keys X k, f V) =
      ∑ t ∈ range (k+1), ∑ V ∈ (univ : Finset (X × Bool)).powersetCard t, f V := by
  have hm : ∀ T ∈ keys X k, T.card ∈ range (k+1) := by
    intro T h
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  rw [← sum_fiberwise_of_maps_to (g := fun T : Sm X => T.card) hm]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  apply sum_congr _ fun _ _ => rfl
  ext T
  simp only [keys,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
  omega

private lemma bundle {m k : ℕ} (hm : cutoff k < m)
    (hn : 2^24*m < Fintype.card X)
    (F : Finset (Sm X)) (R : Sm X → Finset (Sm X))
    (w a : Sm X → ℕ) (W L : ℕ) (ha : ∀ S ∈ F, W*a S ≤ L*w S)
    (hl : ∀ S ∈ F, ∀ V : Sm X, V.card ≤ k →
        load R S V ≤ 1 + 4*bins (3*m) k*a S*((3*m).choose V.card)/((Fintype.card X-m).choose V.card))
    (g : Sm X → X → Bool) :
    W * (∑ T ∈ keys X k, ∑ V ∈ keys X k, charge F R g T V) ≤
      bins (2*Fintype.card X) k ^ 2 * (W*F.card) +
      (4^k * 4 * bins (3*m) k ^ 2 * L) * total F w k := by
  let b := bins (2*Fintype.card X) k
  let A := 4^k * 4 * bins (3*m) k ^ 2 * L
  have hc (T : Sm X) : W * (∑ V ∈ keys X k, charge F R g T V) ≤
      b * (W*F.card) + A * cap F w T := by
    rw [sum_keys,mul_sum]
    refine (sum_le_sum fun t ht =>
      charge_bin hm hn F R w a W L ha hl g T t (Nat.le_of_lt_succ (mem_range.mp ht))).trans ?_
    rw [sum_add_distrib,← sum_mul,← sum_mul]
    apply Nat.add_le_add_left
    change bins (3*m) k * _ ≤ _
    unfold A
    exact le_of_eq (by ring)
  rw [mul_sum]
  refine (sum_le_sum (fun T (_ : T ∈ keys X k) => hc T)).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,key_count]
  change b * (b * (W*F.card)) + A * total F w k ≤ b^2 * _ + A * total F w k
  exact le_of_eq (by ring)
end
end SC.Main


namespace SC.Num

private lemma pay {n m k W L A f Z : ℕ} (hm : cutoff k < m) (hn : 2^24*m < n)
    (hf : f ≤ (2*n).choose m) (hW : 0 < W) (hL : L = (n-m).choose (3*m) / 4)
    (ha : L ≤ A + f)
    (hp : W*A ≤ bins (2*n) k ^ 2 * (W*f) + (4^k * 4 * bins (3*m) k ^ 2 * L) * Z) :
    W ≤ big m k * Z := by
  clear hW
  let R := (bins (2*n) k)^2
  let b := 4^k * 4 * (bins (3*m) k)^2
  have hr : 1 ≤ R := one_le_pow₀ (bins_one _ _)
  have hl : 16 * R * (2*n).choose m ≤ L := by
    rw [hL]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    refine le_trans ?_ (absorb hm hn)
    unfold R
    exact le_of_eq (by ring)
  have hlp : 0 < L :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) hr) (Nat.choose_pos (by omega))) hl
  have hx : 4*R*f ≤ L :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right R (by decide : 4 ≤ 16)) hf).trans hl
  have hb : 2*b ≤ big m k := by
    unfold b big
    rw [← mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_right _ (by
      calc
        _ ≤ 2^(k+1) * 4^(k+1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
            (by decide : 1 ≤ 2) (by omega : 1 ≤ k+1))
        _ = (2*4)^(k+1) := (mul_pow _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_left (by decide) _)
  have h1 : W*f ≤ R*(W*f) := Nat.le_mul_of_pos_left _ hr
  have h2 : W*L ≤ R*(W*f) + b*L*Z + R*(W*f) := by
    apply (Nat.mul_le_mul_left _ ha).trans
    rw [mul_add]
    exact Nat.add_le_add hp h1
  have h3 : 2*(W*L) ≤ W*L + big m k * Z * L := calc
    _ ≤ 2*(R*(W*f) + b*L*Z + R*(W*f)) := Nat.mul_le_mul_left _ h2
    _ = W*(4*R*f) + 2*b*Z*L := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ hx)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))
  apply Nat.le_of_mul_le_mul_right _ hlp
  omega

end SC.Num


namespace SC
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
end SC

namespace SC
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
end SC

namespace SC
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]

/-- Summing the amplified capacity inequalities costs only a telescoping integer factor. -/
private lemma cap_layers {H : Cl X} {k : ℕ}
    (layer : ∀ m : ℕ, cutoff k < m → ∀ (F : Finset (Sm X)) (w : Sm X → ℕ),
      (∀ S ∈ F, real H S) → (∀ S ∈ F, S.card = m) →
        (∑ S ∈ F, w S) ≤ big m k * total F w k)
    (amp : ∀ m : ℕ, cutoff k < m →
      m*(m+1)*big m k*2^(level k) ≤ (m-k).choose (level k-k))
    (G : Finset (Sm X)) (w : Sm X → ℕ)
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
        layer m hm (F m) w (fun S hS => hr S (hsub m hS)) (he m)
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

end
end SC

namespace SC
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

private lemma upgrade {H : Cl X} {k : ℕ}
    (layer : ∀ m : ℕ, cutoff k < m → ∀ (F : Finset (Sm X)) (w : Sm X → ℕ),
      (∀ S ∈ F, real H S) → (∀ S ∈ F, S.card = m) →
        (∑ S ∈ F, w S) ≤ big m k * total F w k)
    (amp : ∀ m : ℕ, cutoff k < m →
      m*(m+1)*big m k*2^(level k) ≤ (m-k).choose (level k-k)) :
    Weighted H (cutoff k) := by
  intro F hr w
  refine cap_test F w hr _ fun G hG hs => ?_
  exact cap_layers layer amp G w (fun S hS => hr S (hG hS)) hs

end
end SC


namespace SC.Pad
open Finset
open scoped Classical
noncomputable section

variable {Y : Type} [DecidableEq Y]

private def load (P : Finset (Finset Y)) (V : Finset Y) : ℕ :=
  (P.filter fun U => V ⊆ U).card

private def limit (M d k a t : ℕ) : ℕ :=
  4*bins d k*a*d.choose t/M.choose t

private def hot (A : Finset Y) (P : Finset (Finset Y)) (d k a t : ℕ) : Finset (Finset Y) :=
  (A.powersetCard t).filter fun V => limit A.card d k a t < load P V

private def blocked (A : Finset Y) (P : Finset (Finset Y)) (d k a t : ℕ) :
    Finset (Finset Y) :=
  (hot A P d k a t).biUnion fun V => (A.powersetCard d).filter fun U => V ⊆ U

private def avoid (A : Finset Y) (P : Finset (Finset Y)) (d k a : ℕ) : Finset (Finset Y) :=
  (range (k+1)).biUnion (blocked A P d k a)

private lemma incident (A : Finset Y) (P : Finset (Finset Y)) (d t : ℕ)
    (hp : P ⊆ A.powersetCard d) :
    ∑ V ∈ A.powersetCard t, load P V = P.card * d.choose t := by
  simp only [load,card_filter]
  rw [sum_comm]
  refine sum_const_nat ?_
  intro U hu
  obtain ⟨hs,he⟩ := mem_powersetCard.mp (hp hu)
  have eq : ((A.powersetCard t).filter fun V => V ⊆ U) = U.powersetCard t := by
    ext V
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hs,h.2⟩,h.1⟩⟩
  rw [← card_filter,eq,card_powersetCard,he]

private lemma extensions (A V : Finset Y) (d t : ℕ) (hv : V ∈ A.powersetCard t) :
    ((A.powersetCard d).filter fun U => V ⊆ U).card ≤ (A.card-t).choose (d-t) := by
  obtain ⟨hs,ht⟩ := mem_powersetCard.mp hv
  have hc : ((A \ V).powersetCard (d-t)).card = (A.card-t).choose (d-t) := by
    rw [card_powersetCard,card_sdiff_of_subset hs,ht]
  rw [← hc]
  refine card_le_card_of_injOn (fun U => U \ V) ?_ ?_
  · intro U hu
    obtain ⟨hU,hV⟩ := mem_filter.mp hu
    obtain ⟨ha,hd⟩ := mem_powersetCard.mp hU
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro y hy
      exact mem_sdiff.mpr ⟨ha (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩
    · rw [card_sdiff_of_subset hV,hd,ht]
  · intro U hU W hW he
    have hx := congrArg (fun B : Finset Y => B ∪ V) he
    change U \ V ∪ V = W \ V ∪ V at hx
    rwa [sdiff_union_of_subset (mem_filter.mp hU).2,
      sdiff_union_of_subset (mem_filter.mp hW).2] at hx

private lemma hot_card (A : Finset Y) (P : Finset (Finset Y)) (d k a t : ℕ)
    (hp : P ⊆ A.powersetCard d) (ha : P.card ≤ a) (ha0 : 0 < a)
    (hd : d ≤ A.card) (ht : t ≤ d) :
    4 * bins d k * (hot A P d k a t).card ≤ A.card.choose t := by
  have hpos := Nat.choose_pos (ht.trans hd)
  have hload : ∑ V ∈ hot A P d k a t, load P V ≤ a * d.choose t := by
    calc
      _ ≤ ∑ V ∈ A.powersetCard t, load P V :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := incident A P d t hp
      _ ≤ _ := Nat.mul_le_mul_right _ ha
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ha0 (Nat.choose_pos ht))
  calc
    _ = ∑ _ ∈ hot A P d k a t, 4 * bins d k * a * d.choose t := by
      rw [sum_const,Nat.nsmul_eq_mul]
      ring
    _ ≤ ∑ V ∈ hot A P d k a t, load P V * A.card.choose t := by
      apply sum_le_sum
      intro V hV
      exact ((Nat.div_lt_iff_lt_mul hpos).mp (mem_filter.mp hV).2).le
    _ = (∑ V ∈ hot A P d k a t, load P V) * A.card.choose t := by rw [sum_mul]
    _ ≤ _ := by
      rw [mul_comm (A.card.choose t)]
      exact Nat.mul_le_mul_right _ hload

private lemma blocked_card (A : Finset Y) (P : Finset (Finset Y)) (d k a t : ℕ)
    (hp : P ⊆ A.powersetCard d) (ha : P.card ≤ a) (ha0 : 0 < a)
    (hd : d ≤ A.card) (ht : t ≤ d) :
    4 * bins d k * (blocked A P d k a t).card ≤ A.card.choose d * d.choose t := by
  have hb : (blocked A P d k a t).card ≤
      (hot A P d k a t).card * (A.card-t).choose (d-t) := by
    apply card_biUnion_le.trans
    rw [← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun V hV => extensions A V d t (mem_filter.mp hV).1)
  apply (Nat.mul_le_mul_left _ hb).trans
  rw [← mul_assoc,Nat.choose_mul ht]
  exact Nat.mul_le_mul_right _ (hot_card A P d k a t hp ha ha0 hd ht)

private lemma avoid_card (A : Finset Y) (P : Finset (Finset Y)) (d k a : ℕ)
    (hp : P ⊆ A.powersetCard d) (ha : P.card ≤ a) (ha0 : 0 < a)
    (hd : d ≤ A.card) (hk : k ≤ d) :
    4 * (avoid A P d k a).card ≤ A.card.choose d := by
  have hb : 0 < bins d k := by
    have hx : d.choose 0 ≤ bins d k := single_le_sum (f := fun i => d.choose i)
      (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos k))
    exact (Nat.choose_pos (Nat.zero_le _)).trans_le hx
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    _ = 4 * bins d k * (avoid A P d k a).card := by ring
    _ ≤ 4 * bins d k * ∑ t ∈ range (k+1), (blocked A P d k a t).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ t ∈ range (k+1), A.card.choose d * d.choose t := by
      rw [mul_sum]
      apply sum_le_sum
      intro t ht
      exact blocked_card A P d k a t hp ha ha0 hd ((Nat.le_of_lt_succ (mem_range.mp ht)).trans hk)
    _ = _ := by rw [← mul_sum]; rfl

private lemma join_inj (S A : Finset Y) (h : Disjoint S A) {U W : Finset Y}
    (hu : U ⊆ A) (hw : W ⊆ A) (he : S ∪ U = S ∪ W) : U = W := by
  have h1 : Disjoint U S := h.symm.mono_left hu
  have h2 : Disjoint W S := h.symm.mono_left hw
  have hx := congrArg (fun B : Finset Y => B \ S) he
  change (S ∪ U) \ S = (S ∪ W) \ S at hx
  rwa [union_sdiff_left,union_sdiff_left,sdiff_eq_self_of_disjoint h1,
    sdiff_eq_self_of_disjoint h2] at hx

private lemma fresh (S A : Finset Y) (B P : Finset (Finset Y)) (d k a : ℕ)
    (hs : Disjoint S A) (hd : d ≤ A.card) (hk : k ≤ d)
    (hb : B.card ≤ A.card.choose d / 4) (ha : a ≤ A.card.choose d / 4)
    (hp : P ⊆ A.powersetCard d) (hl : P.card < a) :
    ∃ U ∈ A.powersetCard d, U ∉ P ∧ S ∪ U ∉ B ∧ U ∉ avoid A P d k a := by
  let Z := (A.powersetCard d).filter fun U => S ∪ U ∈ B
  have hZ : Z.card ≤ B.card := by
    refine card_le_card_of_injOn (fun U => S ∪ U) ?_ ?_
    · intro U hU
      exact (mem_filter.mp hU).2
    · intro U hU W hW he
      exact join_inj S A hs (mem_powersetCard.mp (mem_filter.mp hU).1).1
        (mem_powersetCard.mp (mem_filter.mp hW).1).1 he
  have hA := avoid_card A P d k a hp hl.le (lt_of_le_of_lt (Nat.zero_le _) hl) hd hk
  have hc : ((P ∪ Z) ∪ avoid A P d k a).card < (A.powersetCard d).card := by
    rw [card_powersetCard]
    have hpz := card_union_le P Z
    have hpza := card_union_le (P ∪ Z) (avoid A P d k a)
    omega
  obtain ⟨U,hU,hno⟩ := exists_mem_notMem_of_card_lt_card hc
  rw [mem_union,mem_union,not_or,not_or] at hno
  exact ⟨U,hU,hno.1.1,fun he => hno.1.2 (mem_filter.mpr ⟨hU,he⟩),hno.2⟩

private lemma row (S A : Finset Y) (B : Finset (Finset Y)) (d k a : ℕ)
    (hs : Disjoint S A) (hd : d ≤ A.card) (hk : k ≤ d)
    (hb : B.card ≤ A.card.choose d / 4) (ha : a ≤ A.card.choose d / 4)
    (q : ℕ) (hq : q ≤ a) :
    ∃ P : Finset (Finset Y), P.card = q ∧ P ⊆ A.powersetCard d ∧
      (∀ U ∈ P, S ∪ U ∉ B) ∧
      ∀ V : Finset Y, V.card ≤ k → load P V ≤ 1 + limit A.card d k a V.card := by
  induction q with
  | zero =>
    refine ⟨∅,card_empty,empty_subset _,by simp,?_⟩
    intro V _
    simp [load]
  | succ q ih =>
    have hl : q < a := hq
    obtain ⟨P,hc,hp,hB,hh⟩ := ih hl.le
    obtain ⟨U,hU,hnew,hout,hok⟩ :=
      fresh S A B P d k a hs hd hk hb ha hp (hc.trans_lt hl)
    refine ⟨insert U P,by rw [card_insert_of_notMem hnew,hc],insert_subset hU hp,?_,?_⟩
    · intro V hV
      rcases mem_insert.mp hV with rfl|hV
      · exact hout
      · exact hB V hV
    intro V hV
    unfold load
    rw [filter_insert]
    split
    · rename_i hsub
      have hsmall : load P V ≤ limit A.card d k a V.card := by
        by_contra! he
        have hvA : V ⊆ A := hsub.trans (mem_powersetCard.mp hU).1
        have hvh : V ∈ hot A P d k a V.card := mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨hvA,rfl⟩,he⟩
        exact hok (mem_biUnion.mpr ⟨V.card,mem_range.mpr (Nat.lt_succ_of_le hV),
          mem_biUnion.mpr ⟨V,hvh,mem_filter.mpr ⟨hU,hsub⟩⟩⟩)
      apply (card_insert_le _ _).trans
      rw [add_comm 1]
      exact Nat.add_le_add_right hsmall 1
    · exact hh V hV

private lemma pad {X : Type} [Fintype X] {n m k : ℕ} (hm : cutoff k < m)
    (hn : 2^24*m < n) (F : Finset (Sm X)) (a : Sm X → ℕ) (A : Sm X → Sm X)
    (hc : ∀ S ∈ F, (A S).card=n-m) (hd : ∀ S∈F, Disjoint S (A S))
    (hs : (∑ S∈F,a S) ≤ (n-m).choose (3*m)/4) :
    ∃ R : Sm X → Finset (Sm X),
      (∀ S ∈ F, (R S).card = a S ∧ R S ⊆ (A S).powersetCard (3*m)) ∧
      (∀ S ∈ F, ∀ U ∈ R S, ∀ T ∈ F, ∀ V ∈ R T, S ∪ U = T ∪ V → S = T ∧ U = V) ∧
      ∀ S ∈ F, ∀ V : Sm X, V.card ≤ k →
        ((R S).filter fun U => V ⊆ U).card ≤
          1 + 4*bins (3*m) k*a S*((3*m).choose V.card)/((n-m).choose V.card) := by
  have hk : k ≤ 3*m := by
    unfold cutoff at hm
    norm_num at hm
    omega
  have hm' : 3*m ≤ n-m := by
    norm_num at hn
    omega
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp⟩
  | @insert S F hSF ih =>
    rw [sum_insert hSF] at hs
    have hi (T) (hT : T ∈ F) : T ∈ insert S F := mem_insert_of_mem hT
    have hne {T} (hT : T ∈ F) : T ≠ S := fun he => hSF (he ▸ hT)
    obtain ⟨R,hR,hI,hL⟩ := ih (fun T hT => hc T (hi T hT))
      (fun T hT => hd T (hi T hT)) ((Nat.le_add_left _ _).trans hs)
    let B := F.biUnion fun T => (R T).image fun V => T ∪ V
    have ha := hc S (mem_insert_self _ _)
    have hb : B.card ≤ (A S).card.choose (3*m)/4 := by
      rw [ha]
      apply (le_trans _ ((Nat.le_add_left _ _).trans hs))
      exact card_biUnion_le.trans (sum_le_sum fun T hT => card_image_le.trans (hR T hT).1.le)
    have hS := hd S (mem_insert_self _ _)
    have hSm : 3*m ≤ (A S).card := ha.symm ▸ hm'
    have hSa : a S ≤ (A S).card.choose (3*m)/4 := by
      rw [ha]
      exact (Nat.le_add_right _ _).trans hs
    obtain ⟨P,hcP,hp,hout,hlim⟩ := row S (A S) B (3*m) k (a S) hS hSm hk hb hSa (a S) le_rfl
    have hin {T V} (hT : T ∈ F) (hV : V ∈ R T) : T ∪ V ∈ B :=
      mem_biUnion.mpr ⟨T,hT,mem_image.mpr ⟨V,hV,rfl⟩⟩
    refine ⟨Function.update R S P,?_,?_,?_⟩
    · intro T hT
      rcases mem_insert.mp hT with rfl|hT
      · rw [Function.update_self]
        exact ⟨hcP,hp⟩
      · rw [Function.update_of_ne (hne hT)]
        exact hR T hT
    · intro T hT' U hU W hW' V hV he
      rcases mem_insert.mp hT' with rfl|hT
      · rw [Function.update_self] at hU
        rcases mem_insert.mp hW' with rfl|hW
        · rw [Function.update_self] at hV
          exact ⟨rfl,join_inj _ _ hS (mem_powersetCard.mp (hp hU)).1
            (mem_powersetCard.mp (hp hV)).1 he⟩
        · rw [Function.update_of_ne (hne hW)] at hV
          exact False.elim (hout U hU (he.symm ▸ hin hW hV))
      · rw [Function.update_of_ne (hne hT)] at hU
        rcases mem_insert.mp hW' with rfl|hW
        · rw [Function.update_self] at hV
          exact False.elim (hout V hV (he ▸ hin hT hU))
        · rw [Function.update_of_ne (hne hW)] at hV
          exact hI T hT U hU W hW V hV he
    · intro T hT V hV
      rcases mem_insert.mp hT with rfl|hT
      · rw [Function.update_self,← ha]
        exact hlim V hV
      · rw [Function.update_of_ne (hne hT)]
        exact hL T hT V hV

end
end SC.Pad


namespace SC.Pad
open Finset
open scoped Classical
noncomputable section

private lemma rounding {X : Type} (F : Finset (Sm X)) (w : Sm X → ℕ)
    (L : ℕ) (h : 0 < ∑ S ∈ F, w S) :
    ∃ a : Sm X → ℕ, (∀ S ∈ F, (∑ S ∈ F, w S)*a S ≤ L*w S) ∧
      (∑ S ∈ F, a S) ≤ L ∧ L ≤ (∑ S ∈ F, a S) + F.card := by
  let W := ∑ S ∈ F, w S
  let a := fun S => L*w S/W
  have ha (S) : W*a S ≤ L*w S := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hb (S) : L*w S ≤ (a S+1)*W :=
    ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self (a S))).le
  refine ⟨a, fun S _ => ha S, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ h
    rw [mul_comm (∑ S ∈ F, a S), mul_sum, mul_sum]
    exact sum_le_sum fun S _ => ha S
  · apply Nat.le_of_mul_le_mul_right _ h
    rw [mul_sum,← show ∑ _ ∈ F, (1:ℕ) = F.card from F.card_eq_sum_ones.symm,
      ← sum_add_distrib,sum_mul]
    exact sum_le_sum fun S _ => hb S

end
end SC.Pad


namespace SC.Main
open Finset
open scoped Classical
noncomputable section

private lemma layer {X : Type} [Fintype X] {H : Cl X} {k : ℕ} (h : Uniform H k)
    (m : ℕ) (hm : cutoff k < m) (F : Finset (Sm X)) (w : Sm X → ℕ)
    (hr : ∀ S ∈ F, real H S) (he : ∀ S ∈ F, S.card = m) :
    (∑ S ∈ F,w S) ≤ big m k * total F w k := by
  let n := Fintype.card X
  by_cases hn : n ≤ 2^24*m
  · exact (small_layer h F w hr).trans (Nat.mul_le_mul_right _ (Num.small hm hn))
  have hn' := lt_of_not_ge hn
  by_cases h0 : 0 < ∑ S ∈ F, w S
  · let L := (n-m).choose (3*m)/4
    obtain ⟨a,ha,hs,hl⟩ := Pad.rounding F w L h0
    choose! f hf hfit using hr
    let A := fun S : Sm X => graph (f S) \ S
    have hc (S) (hS : S ∈ F) : (A S).card = n-m := by
      unfold A
      rw [card_sdiff_of_subset (into_graph (hfit S hS)),graph_card,he S hS]
    have hd : ∀ S ∈ F, Disjoint S (A S) :=
      fun _ _ => disjoint_sdiff_self_right
    obtain ⟨R,hR,hI,hload⟩ := Pad.pad hm hn' F a A hc hd hs
    have hext (S) (hS : S ∈ F) (U) (hU : U ∈ R S) : real H (S ∪ U) := by
      refine ⟨f S,hf S hS,works_of_subset (graph_works _) (union_subset (into_graph (hfit S hS)) ?_)⟩
      exact Subset.trans (mem_powersetCard.mp ((hR S hS).2 hU)).1 sdiff_subset
    obtain ⟨g,hg⟩ := project_many h F R hext hI
    have hf' : F.card ≤ (2*n).choose m := by
      have hsub : F ⊆ (univ : Finset (X × Bool)).powersetCard m :=
        fun S hS => mem_powersetCard.mpr ⟨subset_univ _,he S hS⟩
      simpa [n,card_powersetCard,Fintype.card_prod,mul_comm] using card_le_card hsub
    refine Num.pay hm hn' hf' h0 (L := L) rfl hl ?_
    have hsum := sum_congr (s₁ := F) (s₂ := F) rfl (fun S hS => (hR S hS).1)
    rw [hsum] at hg
    exact (Nat.mul_le_mul_left _ hg).trans (bundle hm hn' F R w a _ L ha hload g)
  · exact le_trans (le_of_not_gt h0) (Nat.zero_le _)

private theorem up {X : Type} [Fintype X] {H : Cl X} {k : ℕ} (h : Uniform H k) :
    Weighted H (cutoff k) :=
  upgrade (layer h) (fun _ hm => Num.amp hm)

end
end SC.Main


namespace SC.Num

private theorem subquad (up : ∀ {X : Type} [Fintype X] {H : Cl X} {k : ℕ},
    Uniform H k → Weighted H (cutoff k)) : (by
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
  let Weighted {X : Type} (H : ClassB X) (k : ℕ) :=
    ∀ F : Finset (Smp X), (∀ S ∈ F, real H S) → ∀ w : Smp X → ℕ, Test F k w
  let Cost := ℕ → ℕ → ℕ → Prop
  let Rule := ∀ {X : Type}, ClassB X → ℕ → Prop
  let savedLog : Cost := fun A d k => k * (1 + Nat.log 2 d) ≤ A*d*d
  let Reach (c : Cost) (P : Rule) (A d : ℕ) {X : Type} (H : ClassB X) :=
    ∃ k, c A d k ∧ P H k
  let Transfer (c : Cost) (P Q : Rule) :=
    ∀ A : ℕ, ∃ B : ℕ, ∀ (X : Type) [Fintype X] (H : ClassB X) (d : ℕ),
      0 < d → VC H d → Reach c P A d H → Reach c Q B d H
  exact Transfer savedLog (@Uniform) (@Weighted)) := by
  dsimp only
  intro A
  refine ⟨2^20*(A+1), ?_⟩
  intro X inst H d hd _ h
  obtain ⟨k,hk,hu⟩ := h
  refine ⟨cutoff k,?_,up (X := X) (H := H) (k := k) hu⟩
  change k * (1 + Nat.log 2 d) ≤ A*d*d at hk
  change 2^20*(k+1)*(1+Nat.log 2 d) ≤ 2^20*(A+1)*d*d
  have h1 : 1 + Nat.log 2 d ≤ d := by have := Nat.log_lt_self 2 hd.ne'; omega
  have h2 : d ≤ d*d := Nat.le_mul_of_pos_left _ hd
  calc
    _ = 2^20 * (k * (1+Nat.log 2 d) + (1+Nat.log 2 d)) := by ring
    _ ≤ 2^20 * (A*d*d + d*d) := Nat.mul_le_mul_left _ (Nat.add_le_add hk (h1.trans h2))
    _ = _ := by ring

end SC.Num




theorem Conjectures.SampleCompression.SubquadraticWeightedUpgrade : (by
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
  let Weighted {X : Type} (H : ClassB X) (k : ℕ) :=
    ∀ F : Finset (Smp X), (∀ S ∈ F, real H S) → ∀ w : Smp X → ℕ, Test F k w
  let Cost := ℕ → ℕ → ℕ → Prop
  let Rule := ∀ {X : Type}, ClassB X → ℕ → Prop
  let savedLog : Cost := fun A d k => k * (1 + Nat.log 2 d) ≤ A*d*d
  let Reach (c : Cost) (P : Rule) (A d : ℕ) {X : Type} (H : ClassB X) :=
    ∃ k, c A d k ∧ P H k
  let Transfer (c : Cost) (P Q : Rule) :=
    ∀ A : ℕ, ∃ B : ℕ, ∀ (X : Type) [Fintype X] (H : ClassB X) (d : ℕ),
      0 < d → VC H d → Reach c P A d H → Reach c Q B d H
  exact Transfer savedLog (@Uniform) (@Weighted)) := by
  exact SC.Num.subquad @SC.Main.up
