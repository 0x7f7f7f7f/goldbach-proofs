import Conjectures.Erdos.P787.Interface
import Conjectures.Erdos.P787.Bohr
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Log.Basic

section
/-
Section 3 of Korsky, including the ordered midpoint induction,
and two pieces of the concentration argument in Section 5.
The sifting step uses Erdos787Beker.asymmetric_sifting from AVBohr.
-/

namespace AV787
open Finset
open scoped Classical
variable {m : ℕ} {H E B C : Finset (ZMod m)} {f : ZMod m → ℕ}

theorem free_union (hb : Free H E f B) (hc : Free H E f C)
    (h : ∀ x ∈ B, ∀ y ∈ C, f x ≠ f y) : Free H E f (B ∪ C) := by
  refine ⟨union_subset hb.1 hc.1, ?_⟩
  intro u hu v hv hne heq
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
  · exact hb.2 u hu v hv hne heq
  · exact (h u hu v hv heq).elim
  · exact (h v hv u hu heq.symm).elim
  · exact hc.2 u hu v hv hne heq

/-- Partition the labels by threshold crossings of the maximum cardinality below
each cut. Two successive integer quotients isolate any heavy single label. -/
theorem blocks {s r : ℕ} (hs : 0 < s)
    (bad : ∀ B, Free H E f B → B.card < s * r) :
    ∃ I : ZMod m → ℕ, (∀ u, I u < 2*r) ∧
      (∀ u v, f u ≤ f v → I u ≤ I v) ∧
      (∀ j B, Free H E f B → (∀ u ∈ B, I u = j) → s ≤ B.card →
        ∀ x y, I x = j → I y = j → f x = f y) := by
  classical
  have ex (n : ℕ) : ∃ W, Free H E f W ∧ (∀ x ∈ W, f x < n) ∧
      ∀ U, Free H E f U → (∀ x ∈ U, f x < n) → U.card ≤ W.card := by
    let V := H.powerset.filter (fun W => Free H E f W ∧ ∀ x ∈ W, f x < n)
    have hV : V.Nonempty := by
      refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset H), ?_⟩⟩
      simp [Free]
    obtain ⟨W,hW,hmax⟩ := V.exists_max_image Finset.card hV
    exact ⟨W,(mem_filter.mp hW).2.1,(mem_filter.mp hW).2.2,
      fun U hU hlt => hmax U (mem_filter.mpr ⟨mem_powerset.mpr hU.1,hU,hlt⟩)⟩
  choose W hw hwlt hmax using ex
  let d := fun n => (W n).card / s
  have hmono : Monotone d :=
    fun i j hij => Nat.div_le_div_right (hmax j _ (hw i)
      (fun x hx => lt_of_lt_of_le (hwlt i x hx) hij))
  have hd (n : ℕ) : d n < r := by
    exact (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; exact bad _ (hw n))
  let I := fun u => d (f u) + d (f u + 1)
  have imono (u v : ZMod m) (h : f u ≤ f v) : I u ≤ I v :=
    Nat.add_le_add (hmono h) (hmono (Nat.succ_le_succ h))
  refine ⟨I, ?_, imono, ?_⟩
  · intro u
    dsimp [I]
    have := hd (f u)
    have := hd (f u + 1)
    omega
  intro j B hB hI hcard x y hx hy
  have hbe : B.Nonempty := card_pos.mp (lt_of_lt_of_le hs hcard)
  obtain ⟨a,ha,ha'⟩ := B.exists_min_image f hbe
  obtain ⟨b,hb,hb'⟩ := B.exists_max_image f hbe
  have sep : ∀ u ∈ W (f a), ∀ v ∈ B, f u ≠ f v := by
    intro u hu v hv
    exact ne_of_lt (lt_of_lt_of_le (hwlt _ u hu) (ha' v hv))
  have dis : Disjoint (W (f a)) B :=
    disjoint_left.mpr (fun {u} hu hu' => sep u hu u hu' rfl)
  have hab : d (f a) < d (f b + 1) := by
    have hh := hmax (f b+1) _ (free_union (hw (f a)) hB sep) (by
      intro u hu
      rcases mem_union.mp hu with hu|hu
      · exact Nat.lt_succ_of_le ((hwlt _ u hu).le.trans (hb' a ha))
      · exact Nat.lt_succ_of_le (hb' _ hu))
    rw [card_union_of_disjoint dis] at hh
    have next := Nat.div_le_div_right (show (W (f a)).card+s ≤ (W (f b+1)).card by omega) (c := s)
    rw [Nat.add_div_right _ hs] at next
    exact next
  have hja := hI a ha
  have hjb := hI b hb
  change d (f a) + d (f a + 1) = j at hja
  change d (f b) + d (f b + 1) = j at hjb
  have hle := hmono (ha' b hb)
  have hle' : d (f a+1) ≤ d (f b+1) := hmono (Nat.succ_le_succ (ha' b hb))
  have hcross : d (f a) < d (f a + 1) := by omega
  have uniq (u : ZMod m) (hu : I u = j) : f u = f a := by
    change d (f u) + d (f u + 1) = j at hu
    rcases lt_trichotomy (f u) (f a) with h|h|h
    · have := hmono (show f u + 1 ≤ f a from h)
      have := hmono h.le
      omega
    · exact h
    · have := hmono (show f a + 1 ≤ f u from h)
      have hax : d (f a+1) ≤ d (f u+1) := hmono (Nat.succ_le_succ h.le)
      omega
  exact (uniq _ hx).trans (uniq _ hy).symm
end AV787

namespace AV787
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {P H E B V A F D : Finset (ZMod m)} {f : ZMod m → ℕ}

def clean (P A F V : Finset (ZMod m)) : Finset (ZMod m) :=
  (P ∩ A).filter (fun u => u ∉ V ∧ ∀ v ∈ V, ¬ ∃ w ∈ F, u + v = w + w)

lemma clean_in : clean P A F V ⊆ A :=
  fun _ h => (mem_inter.mp (mem_filter.mp h).1).2

def Upward (H A : Finset (ZMod m)) (f : ZMod m → ℕ) : Prop :=
  A ⊆ H ∧ ∀ u ∈ A, ∀ w ∈ H, f u < f w → w ∈ A

lemma lift_free (ha : Upward H A f) (hd : D ⊆ A)
    (h : Free D (E ∪ (A \ D)) f B) : Free H E f B := by
  refine ⟨h.1.trans (hd.trans ha.1),?_⟩
  intro u hu v hv hne heq w hw
  obtain ⟨he, hD⟩ := h.2 u hu v hv hne heq w hw
  refine ⟨fun he' => he (mem_union_left _ he'),?_⟩
  intro hH
  by_contra! hlt
  have hA := ha.2 u (hd (h.1 hu)) w hH hlt
  exact he (mem_union_right _ (mem_sdiff.mpr ⟨hA,fun h' => hlt.not_ge (hD h')⟩))

lemma block_free {T : Finset (ZMod m)} (ha : Upward H A f)
    (h : Free (A \ T) (E ∪ T) f B) : Free H E f B := by
  apply lift_free ha sdiff_subset
  refine ⟨h.1,?_⟩
  intro u hu v hv hne heq w hw
  obtain ⟨he,hw'⟩ := h.2 u hu v hv hne heq w hw
  exact ⟨fun z => he (by simp only [mem_union,mem_sdiff] at *; tauto),hw'⟩

lemma dense_of_forbidden {K : ℝ} (ha : A ⊆ H) (he : E ⊆ F)
    (hc : ∀ u ∈ A, ∀ w ∈ H, f u < f w → w ∈ F)
    (bad : ∀ B, Free H E f B → (B.card:ℝ) ≤ K) :
    DensePairs A F K := by
  intro W hw hK
  by_contra hn
  apply hK.not_ge
  apply bad
  refine ⟨hw.trans ha,?_⟩
  intro u hu v hv hne _ w heq
  have hf : w ∉ F := fun h => hn ⟨u,hu,v,hv,hne,w,h,heq⟩
  exact ⟨fun h => hf (he h),fun h => le_of_not_gt (fun h' => hf (hc u (hw hu) w h h'))⟩

lemma clean_add (ha : Upward H A f) (he : E ⊆ F) (hf : A ⊆ F) (hv : Free H E f V)
    (hb : Free (clean P A F V) (E ∪ (A \ clean P A F V)) f B) :
    Free H E f (B ∪ V) ∧ (B ∪ V).card = B.card + V.card := by
  have hb' := lift_free ha clean_in hb
  have cross (u : ZMod m) (hu : u ∈ B) (v : ZMod m) (hv : v ∈ V) (w : ZMod m)
      (hw : u + v = w + w) : w ∉ F := by
    exact fun h => (mem_filter.mp (hb.1 hu)).2.2 v hv ⟨w,h,hw⟩
  have ok (u : ZMod m) (hu : u ∈ B) (v : ZMod m) (hv : v ∈ V) (w : ZMod m)
      (hw : u + v = w + w) : w ∉ E ∧ (w ∈ H → f w ≤ f u) := by
    have h := cross u hu v hv w hw
    exact ⟨fun h' => h (he h'), fun h' => le_of_not_gt (fun hlt =>
      h (hf (ha.2 u (clean_in (hb.1 hu)) w h' hlt)))⟩
  refine ⟨⟨union_subset hb'.1 hv.1,?_⟩,card_union_of_disjoint (disjoint_left.mpr ?_)⟩
  · intro u hu v hv' hne heq w hw
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv' with hv'|hv'
    · exact hb'.2 _ hu _ hv' hne heq w hw
    · exact ok _ hu _ hv' w hw
    · rw [heq]
      exact ok _ hv' _ hu w ((add_comm v u).trans hw)
    · exact hv.2 _ hu _ hv' hne heq w hw
  · intro x hx
    exact (mem_filter.mp (hb.1 hx)).2.1

/-- Insert sets in decreasing order of their region index. -/
lemma backwards {s r : ℕ} (ha : Upward H A f) (he : E ⊆ F) (hf : A ⊆ F)
    (Q : Fin r → Finset (ZMod m))
    (step : ∀ (i : Fin r) V, Free H E f V → (∀ v ∈ V, ∃ j, i < j ∧ v ∈ Q j) →
      ∃ B, Free (clean (Q i) A F V) (E ∪ (A \ clean (Q i) A F V)) f B ∧ s ≤ B.card) :
    ∃ B, Free H E f B ∧ s*r ≤ B.card := by
  have go (n : ℕ) (hn : n ≤ r) : ∃ V, Free H E f V ∧ s*n ≤ V.card ∧
      ∀ v ∈ V, ∃ j : Fin r, r ≤ j.val + n ∧ v ∈ Q j := by
    induction n with
    | zero => exact ⟨∅,by simp [Free]⟩
    | succ n ih =>
      obtain ⟨V,hv,hc,hq⟩ := ih (by omega)
      let i : Fin r := ⟨r-(n+1),by omega⟩
      obtain ⟨B,hb,hs⟩ := step i V hv (by
        intro v h
        obtain ⟨j,hj,hm⟩ := hq v h
        exact ⟨j,show i.val < j.val by dsimp [i]; omega,hm⟩)
      obtain ⟨hnew,hcard⟩ := clean_add ha he hf hv hb
      refine ⟨B ∪ V,hnew,?_,?_⟩
      · rw [hcard,Nat.mul_succ]
        omega
      · intro v h
        rcases mem_union.mp h with h|h
        · exact ⟨i,by dsimp [i]; omega,(mem_inter.mp (mem_filter.mp (hb.1 h)).1).1⟩
        · obtain ⟨j,hj,hm⟩ := hq v h
          exact ⟨j,by omega,hm⟩
  obtain ⟨B,hb,hc,_⟩ := go r le_rfl
  exact ⟨B,hb,hc⟩
end
end AV787

namespace AV787
noncomputable section
open Finset
open scoped Classical
variable {m : ℕ} {P H E B V A F T : Finset (ZMod m)} {f : ZMod m → ℕ}

lemma d_nonneg (P A : Finset (ZMod m)) : 0 ≤ den P A := by
  unfold den; positivity

lemma d_mono (P : Finset (ZMod m)) (h : A ⊆ B) : den P A ≤ den P B := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (inter_subset_inter (Subset.refl P) h)

lemma d_empty (P : Finset (ZMod m)) : den P ∅ = 0 := by simp [den]

lemma d_unit (P A : Finset (ZMod m)) : den P A ≤ 1 := by
  by_cases h : 0 < P.card
  · apply (div_le_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr h)).2
    rw [one_mul]
    exact_mod_cast card_le_card (inter_subset_left (s₁ := P) (s₂ := A))
  · have : P.card = 0 := by omega
    simp [den,this]

lemma d_union (P A B : Finset (ZMod m)) : den P (A ∪ B) ≤ den P A + den P B := by
  unfold den
  rw [← add_div, inter_union_distrib_left]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_union_le _ _

lemma d_split (P A B : Finset (ZMod m)) : den P A ≤ den P (A \ B) + den P B := by
  apply le_trans _ (d_union _ _ _)
  exact d_mono _ (by intro u hu; simp only [mem_union,mem_sdiff]; tauto)

lemma clean_cost {K ε b : ℝ} (he : 0 < ε) (hp : 1 / ε ≤ (P.card:ℝ)) (hb : 0 ≤ b)
    (hv : (V.card:ℝ) ≤ K) (hi : ∀ v ∈ V, hits P F v ≤ b) (A : Finset (ZMod m)) :
    den P (A \ clean P A F V) ≤ K * ε + K * b := by
  let U (v : ZMod m) := P.filter fun u => ∃ w ∈ F, u + v = w + w
  have hs : (P ∩ (A \ clean P A F V)) ⊆ V ∪ V.biUnion U := by
    intro u hu
    obtain ⟨huP,hu'⟩ := mem_inter.mp hu
    obtain ⟨huA,hn⟩ := mem_sdiff.mp hu'
    by_cases hV : u ∈ V
    · exact mem_union_left _ hV
    · apply mem_union_right
      by_contra h
      apply hn
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨huP,huA⟩,hV,?_⟩
      intro v hv heq
      exact h (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨huP,heq⟩⟩)
  have hcard : (P ∩ (A \ clean P A F V)).card ≤ V.card + ∑ v ∈ V, (U v).card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hp' : (0:ℝ) < P.card := lt_of_lt_of_le (by positivity) hp
  have hinv : 1 / (P.card:ℝ) ≤ ε := (div_le_iff₀ hp').2 (by
    rw [mul_comm]
    exact (div_le_iff₀ he).1 hp)
  calc
    _ ≤ (V.card:ℝ) / P.card + ∑ v ∈ V, hits P F v := by
      unfold den hits
      rw [← Finset.sum_div, ← add_div]
      apply div_le_div_of_nonneg_right _ hp'.le
      exact_mod_cast hcard
    _ ≤ K*ε + ∑ _v ∈ V, b := by
      apply add_le_add _ (sum_le_sum hi)
      convert mul_le_mul hv hinv (by positivity) (le_trans (Nat.cast_nonneg _) hv) using 1
      ring
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hv hb)

/-- The last sufficiently dense tail, together with the next (possibly empty) one. -/
lemma last_tail {n : ℕ} {I : ZMod m → ℕ} (hr : 0 < n) (hi : ∀ u, I u < n)
    (hm : ∀ u v, f u ≤ f v → I u ≤ I v)
    {z : ℝ} (hz : 0 < z) (hd : z ≤ den P H) :
    ∃ j : Fin n, let A := H.filter (fun u => j.val ≤ I u)
                 let T := H.filter (fun u => j.val < I u)
                 Upward H A f ∧ z ≤ den P A ∧ den P T < z ∧
                   ∀ u ∈ A \ T, I u = j.val := by
  let U (j : Fin n) := H.filter (fun u => j.val ≤ I u)
  let R := univ.filter (fun j : Fin n => z ≤ den P (U j))
  have hR : R.Nonempty := by
    refine ⟨⟨0,hr⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simpa [U] using hd
  obtain ⟨j,hj,hmax⟩ := exists_max_image R Fin.val hR
  refine ⟨j,⟨filter_subset _ _,?_⟩,(mem_filter.mp hj).2,?_,?_⟩
  · intro u hu w hw h
    exact mem_filter.mpr ⟨hw,(mem_filter.mp hu).2.trans (hm _ _ h.le)⟩
  · by_contra! h
    have hlt : j.val+1 < n := by
      by_contra! h'
      have hem : H.filter (fun u => j.val < I u) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        have := (mem_filter.mp hu).2
        have := hi u
        omega
      rw [hem,d_empty] at h
      exact hz.not_ge h
    have : j.val+1 ≤ j.val := hmax ⟨j.val+1,hlt⟩ (mem_filter.mpr ⟨mem_univ _,h⟩)
    omega
  · intro u hu
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    obtain ⟨hH,hI⟩ := mem_filter.mp hu
    exact le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hH,h⟩)) hI
end
end AV787

namespace AV787
noncomputable section
def tol (K : ℝ) (t : ℕ) : ℝ := 1 / K^(100 * 10^t)

lemma tol_step (K : ℝ) (t : ℕ) : tol K (t+1) = (tol K t)^10 := by
  simp only [tol,div_pow,one_pow,← pow_mul, Nat.pow_succ 10 t, Nat.mul_assoc]

lemma invpow_antitone {K : ℝ} (hK : 1 ≤ K) {a b : ℕ} (h : a ≤ b) :
    1 / K^b ≤ 1 / K^a := by
  have : 0 < K := lt_of_lt_of_le (by norm_num) hK
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hK h)

structure Safe (K ε η : ℝ) (r : ℕ) : Prop where
  hK : 2 ≤ K
  hp : 0 < η
  tiny : K^31 * η ≤ 1/100
  ep : 0 < ε
  small : ε ≤ η^60
  lower : 1 / K^(9*r) ≤ η^54

lemma safe_tol {K : ℝ} {t r : ℕ} (hK : 2 ≤ K) (hr : 100 * 10^(t+1) ≤ r) :
    Safe K (1 / K^(r^2)) (tol K t) r := by
  have hk : 1 ≤ K := by linarith
  have hk0 : 0 < K := by linarith
  let a := 100*10^t
  have ha : 100 ≤ a := Nat.le_mul_of_pos_right _ (by positivity)
  have hr' : a * 10 ≤ r := by simpa only [a,pow_succ,Nat.mul_assoc] using hr
  change Safe K (1/K^(r^2)) (1/K^a) r
  refine ⟨hK,by positivity,?_,by positivity,?_,?_⟩
  · have h7 : (100:ℝ) ≤ K^7 :=
      le_trans (by norm_num : (100:ℝ) ≤ 2^7) (pow_le_pow_left₀ (by norm_num) hK _)
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    calc
      _ ≤ K^31 * K^7 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = K^(31+7) := (pow_add _ _ _).symm
      _ ≤ K^a := pow_le_pow_right₀ hk (by omega)
  · rw [div_pow,one_pow,← pow_mul]
    apply invpow_antitone hk
    exact le_trans (show a * 60 ≤ r * 6 by omega)
      (by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega))
  · rw [div_pow,one_pow,← pow_mul]
    exact invpow_antitone hk (by omega)

namespace Safe
variable {K ε η x α e : ℝ} {r : ℕ} (s : Safe K ε η r)
include s

lemma K1 : 1 ≤ K := by linarith [s.hK]
lemma Kpos : 0 < K := by linarith [s.hK]

lemma tiny_pow {n : ℕ} (hn : n ≤ 31) : K^n * η ≤ (1:ℝ)/100 :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.K1 hn) s.hp.le).trans s.tiny

lemma eta_small : η ≤ (1:ℝ)/100 := by
  simpa using s.tiny_pow (show 0 ≤ 31 by decide)
lemma eta_one : η ≤ 1 := by linarith [s.eta_small]
lemma eta_anti {a b : ℕ} (h : a ≤ b) : η^b ≤ η^a :=
  pow_le_pow_of_le_one s.hp.le s.eta_one h
lemma eta_le {a : ℕ} (h : 1 ≤ a) : η^a ≤ η := by
  simpa using s.eta_anti h

lemma err_abs (hx : x ≤ 1) (he : e ≤ K * η^10 * x) : e ≤ η^4 := by
  have hk := s.Kpos
  have hp := s.hp
  have hh : K * η ≤ 1 := by
    simpa using (s.tiny_pow (show 1 ≤ 31 by decide)).trans (by norm_num : (1:ℝ)/100 ≤ 1)
  calc
    e ≤ K * η^10 * x := he
    _ ≤ K * η^10 := mul_le_of_le_one_right (by positivity) hx
    _ = K * η * η^9 := by ring
    _ ≤ η^9 := mul_le_of_le_one_left (by positivity) hh
    _ ≤ η^4 := s.eta_anti (by decide)

lemma alpha_min (hx : η^50 ≤ x) (ha : η^4 * x ≤ α) : η^54 ≤ α := by
  have hp := s.hp
  exact (show η^54 = η^4 * η^50 by ring).le.trans
    ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ha)

lemma high {b t : ℝ} (ha : η^2 < α) (ht : t ≤ η^4) (hb : α ≤ b + t)
    (he : e ≤ η^4) : η^3 ≤ b ∧ e+t ≤ η*b ∧ e+t < (1 / K^5) * α := by
  have hp := s.hp
  have hk := s.Kpos
  have hq : 4*η ≤ 1 := by linarith [s.eta_small]
  have he4 : 4*η^4 ≤ η^3 := by
    calc
      _ = 4*η*η^3 := by ring
      _ ≤ η^3 := mul_le_of_le_one_left (by positivity) hq
  have he3 : 4*η^3 ≤ η^2 := by
    calc
      _ = 4*η*η^2 := by ring
      _ ≤ η^2 := mul_le_of_le_one_left (by positivity) hq
  have hb2 : η^2 ≤ 2*b := by linarith [show 0 < η^3 by positivity]
  refine ⟨by linarith [show 0 < η^3 by positivity],?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left hb2 hp.le
    linarith
  · rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity)]
    have h5 : 2*(K^5*η) ≤ 1 := by linarith [s.tiny_pow (show 5 ≤ 31 by decide)]
    calc
      _ ≤ 2*η^4*K^5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2*(K^5*η)*η^3 := by ring
      _ ≤ η^3 := mul_le_of_le_one_left (by positivity) h5
      _ ≤ η^2 := s.eta_anti (by decide)
      _ < α := ha
end Safe
end
end AV787

namespace AV787.Safe
variable {K ε η x α e : ℝ} {r : ℕ} (s : Safe K ε η r)
include s

lemma low {τ e' z b : ℝ} (hx : η^50 ≤ x) (ha : η^4 * x ≤ α)
    (he : e ≤ K * η^10 * x) (hl : α ≤ η^2) (ht : τ ≤ 2*α)
    (he' : e' ≤ K^20 * (e+ε) / α) (hn : 0 ≤ e')
    (hc : z ≤ K * ε + K * (K^20 * τ)) (hd : 1 / K^10 ≤ b+z) :
    η^3 ≤ b ∧ e'+z ≤ η*b := by
  have hk := s.Kpos
  have hp := s.hp
  have ha0 : η^54 ≤ α := s.alpha_min hx ha
  have hapos : 0 < α := lt_of_lt_of_le (by positivity) ha0
  have hep : ε ≤ η^2*α := by
    calc
      _ ≤ η^60 := s.small
      _ ≤ η^56 := s.eta_anti (by decide)
      _ = η^2*η^54 := by ring
      _ ≤ η^2*α := mul_le_mul_of_nonneg_left ha0 (by positivity)
  have he0 : e ≤ K*η^2 * α := by
    calc
      _ ≤ K*η^10*x := he
      _ = K*η^6*(η^4*x) := by ring
      _ ≤ K*η^6*α := mul_le_mul_of_nonneg_left ha (by positivity)
      _ ≤ K*η^2*α := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (s.eta_anti (by decide)) hk.le) hapos.le
  have fee : e' ≤ 2*K^21*η^2 := by
    apply he'.trans
    rw [div_le_iff₀ hapos]
    calc
      _ ≤ K^20*(K*η^2*α + K*(η^2*α)) :=
        mul_le_mul_of_nonneg_left (add_le_add he0
          (hep.trans (le_mul_of_one_le_left (by positivity) s.K1))) (by positivity)
      _ = _ := by ring
  have loss : z ≤ 3*K^21*η^2 := by
    apply hc.trans
    calc
      _ ≤ K^21*η^2+K*(K^20*(2*η^2)) := by
        apply add_le_add
        · exact mul_le_mul (by simpa using pow_le_pow_right₀ s.K1 (show 1 ≤ 21 by decide))
            (s.small.trans (s.eta_anti (by decide))) s.ep.le (by positivity)
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (ht.trans (by gcongr)) (by positivity)) hk.le
      _ = _ := by ring
  have combined : e'+z ≤ η*(1/(2*K^10)) := by
    calc
      _ ≤ 5*K^21*η^2 := by linarith
      _ ≤ η*(1/(2*K^10)) := by
        rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
        calc
          _ = 10*(K^31*η)*η := by ring
          _ ≤ η := mul_le_of_le_one_left hp.le (by linarith [s.tiny])
  have hb : 1/(2*K^10) ≤ b := by
    have hc1 : e'+z ≤ 1/(2*K^10) :=
      combined.trans (mul_le_of_le_one_left (by positivity) s.eta_one)
    have hhalf : (1:ℝ)/K^10 = 2*(1/(2*K^10)) := by field_simp
    linarith
  refine ⟨?_,combined.trans (mul_le_mul_of_nonneg_left hb hp.le)⟩
  apply le_trans (s.eta_le (by decide)) (le_trans _ hb)
  rw [le_div_iff₀ (by positivity)]
  linarith [s.tiny_pow (show 10 ≤ 31 by decide)]

end AV787.Safe

namespace AV787
open Finset
open scoped Classical
noncomputable section
variable {m r s : ℕ} [NeZero m] {K ε η l : ℝ}

lemma advance (g : Geometry m r K ε) (safe : Safe K ε η r) (hr : 2 ≤ r)
    (H E A T P : Finset (ZMod m)) (f : ZMod m → ℕ) (I : ZMod m → ℕ) (j : ℕ)
    (reg : g.region P l) (level : l + (r:ℝ)^12 ≤ (r:ℝ)^19)
    (stable : g.stable P l A)
    (mon : ∀ u v, f u ≤ f v → I u ≤ I v)
    (htdef : T = H.filter (fun u => j < I u)) (up : Upward H A f)
    (hblock : ∀ u ∈ A \ T, I u = j)
    (hheavy : ∀ B, Free H E f B → (∀ u ∈ B, I u = j) → s ≤ B.card →
      ∀ x y, I x = j → I y = j → f x = f y)
    (hx : η^50 ≤ den P H) (he : den P E ≤ K * η^10 * den P H)
    (ha : η^4 * den P H ≤ den P A) (ht : den P T < η^4 * den P H)
    (bad : ∀ B, Free H E f B → (B.card:ℝ) ≤ K)
    (ih : ∀ (Q : Finset (ZMod m)) (q : ℝ), g.region Q q → q ≤ l + (r:ℝ)^12 →
      ∀ U Z : Finset (ZMod m), η^3 ≤ den Q U → den Q Z ≤ η * den Q U →
        ∃ B, Free U Z f B ∧ s ≤ B.card) :
    ∃ B, Free H E f B ∧ s*r ≤ B.card := by
  have hp := safe.hp
  have hk := safe.Kpos
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have ll : l ≤ (r:ℝ)^19 := (le_add_of_nonneg_right (by positivity)).trans level
  have hmin := safe.lower.trans (safe.alpha_min hx ha)
  have err := safe.err_abs (d_unit P H) he
  have ht' : den P T ≤ η^4 :=
    ht.le.trans (mul_le_of_le_one_right (by positivity) (d_unit _ _))
  by_cases hc : η^2 < den P A
  · obtain ⟨hL,hZ,hsmall⟩ := safe.high hc ht' (d_split P A T) err
    obtain ⟨B,hB,hsize⟩ := ih P l reg (le_add_of_nonneg_right (by positivity)) (A \ T)
      (E ∪ T) hL ((d_union _ _ _).trans hZ)
    have same := hheavy B (block_free up hB) (fun u hu => hblock u (hB.1 hu)) hsize
    have incl (u : ZMod m) (hu : u ∈ A) (w : ZMod m) (hw : w ∈ H)
        (hlt : f u < f w) : w ∈ E ∪ T := by
      apply mem_union_right
      by_contra hnot
      have hwu := up.2 u hu w hw hlt
      have hnt : u ∉ T := by
        intro h
        apply hnot
        rw [htdef] at h ⊢
        exact mem_filter.mpr ⟨hw,lt_of_lt_of_le (mem_filter.mp h).2 (mon u w hlt.le)⟩
      exact hlt.ne (same u w (hblock _ (mem_sdiff.mpr ⟨hu,hnt⟩))
        (hblock _ (mem_sdiff.mpr ⟨hwu,hnot⟩)))
    have pair := dense_of_forbidden up.1 (subset_union_left (s₁ := E) (s₂ := T)) incl bad
    have htau : den P (E ∪ T) ≤ 2*den P A := by
      have hm : η^4 ≤ η^2 := safe.eta_anti (by decide)
      linarith [d_union P E T]
    exact (hsmall.not_ge ((g.split reg ll stable hmin htau pair).1.trans (d_union P E T))).elim
  · have h1 : K*η ≤ 1 := by
      simpa using (safe.tiny_pow (show 1 ≤ 31 by decide)).trans (by norm_num : (1:ℝ)/100 ≤ 1)
    have he' : den P E ≤ den P A := calc
      _ ≤ K*η^10*den P H := he
      _ = (K*η)*η^9*den P H := by ring
      _ ≤ η^4*den P H := by
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (by positivity) h1).trans (safe.eta_anti (by decide)))
          (d_nonneg _ _)
      _ ≤ _ := ha
    have htau : den P (E ∪ A) ≤ 2*den P A := by linarith [d_union P E A]
    have pair := dense_of_forbidden up.1 (subset_union_left (s₁ := E) (s₂ := A))
      (fun u hu w hw hlt => mem_union_right _ (up.2 u hu w hw hlt)) bad
    obtain ⟨Q,hreg,hden,hhits⟩ := (g.split reg ll stable hmin htau pair).2 E
    apply backwards up (subset_union_left (s₁ := E) (s₂ := A)) subset_union_right Q
    intro i V hv hvq
    obtain ⟨q,hq,hq'⟩ := hreg i
    have hlarge := g.large hq (hq'.trans (level.trans (pow_le_pow_right₀ hr1 (by decide))))
    have hcost := clean_cost safe.ep hlarge
      (show 0 ≤ K^20 * den P (E ∪ A) from mul_nonneg (by positivity) (d_nonneg _ _))
      (bad V hv) (fun v h => by
        obtain ⟨j,hj,hj'⟩ := hvq v h
        exact hhits i j hj v hj') A
    obtain ⟨h1,h2⟩ := safe.low hx ha he (le_of_not_gt hc) htau
      (hden i).2 (d_nonneg _ _) hcost ((hden i).1.trans (by
        have h := d_split (Q i) A (clean (Q i) A (E ∪ A) V)
        rw [add_comm] at h
        exact h))
    exact ih (Q i) q hq hq' _ _ h1 ((d_union _ _ _).trans h2)
end
end AV787

namespace AV787
open Finset
open scoped Classical
variable {m r : ℕ} [NeZero m] {K : ℝ}

/-- The induction of Korsky §3, with an explicit remaining budget. -/
theorem grow (g : Geometry m r K (1/K^(r^2))) (hr : 2 ≤ r) (hk : 2 ≤ K)
    (f : ZMod m → ℕ) (t : ℕ) (ht : 100*10^t ≤ r) (hK : (r:ℝ)^t ≤ K)
    (P : Finset (ZMod m)) (l : ℝ) (reg : g.region P l)
    (hl : l + (t:ℝ)*(r:ℝ)^17 ≤ (r:ℝ)^19) (H E : Finset (ZMod m))
    (hx : (tol K t)^3 ≤ den P H) (he : den P E ≤ tol K t * den P H) :
    ∃ B, Free H E f B ∧ r^t ≤ B.card := by
  have hk1 : 1 ≤ K := by linarith
  have hk0 : 0 < K := by linarith
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (1:ℝ) ≤ r := by linarith
  induction t generalizing P l H E with
  | zero =>
    have hpos : 0 < den P H := lt_of_lt_of_le (by unfold tol; positivity) hx
    have hn : H.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, d_empty] at hpos
      exact (lt_irrefl _ hpos)
    obtain ⟨u,hu⟩ := hn
    refine ⟨{u},⟨singleton_subset_iff.mpr hu,?_⟩,by simp⟩
    intro v hv w hw hne
    exact (hne ((mem_singleton.mp hv).trans (mem_singleton.mp hw).symm)).elim
  | succ t ih =>
    have hs := safe_tol hk ht
    let η := tol K t
    have hp : 0 < η := hs.hp
    have hpay : (r:ℝ)^16 + (r:ℝ)^12 ≤ (r:ℝ)^17 := by
      have h16 : (r:ℝ)^12 ≤ (r:ℝ)^16 := pow_le_pow_right₀ hr1 (by decide)
      have h17 : 2*(r:ℝ)^16 ≤ (r:ℝ)^17 := by
        rw [pow_succ (r:ℝ) 16,mul_comm]
        gcongr
      linarith
    have hlevel : l ≤ (r:ℝ)^19 := (le_add_of_nonneg_right (by positivity)).trans hl
    have hslo : 1/K^r ≤ tol K (t+1) := invpow_antitone hk1 ht
    have hshi : tol K (t+1) ≤ 1 / K := by
      have hn : 1 ≤ 100*10^(t+1) := by exact Nat.succ_le_of_lt (by positivity)
      simpa [tol] using invpow_antitone hk1 hn
    by_contra hn
    have bad (B : Finset (ZMod m)) (hb : Free H E f B) : B.card < r^t*r := by
      rw [← pow_succ]
      exact lt_of_not_ge (fun h => hn ⟨B,hb,h⟩)
    obtain ⟨I,hi,hm,hw⟩ := blocks (show 0 < r^t from pow_pos (by omega) _) bad
    let U (j : Fin (2*r)) := H.filter (fun u => j.val ≤ I u)
    obtain ⟨Q,q,hq,hq',hd,he',st⟩ := g.stabilize reg hlevel hslo hshi hx he
      (n := 2*r) (by omega) le_rfl U (fun _ => filter_subset _ _)
    rw [tol_step,← pow_mul] at hd
    change η^50 ≤ den Q H at hd
    rw [tol_step] at he'
    change den Q E ≤ K * η^10 * den Q H at he'
    have hdx : 0 < den Q H := lt_of_lt_of_le (by positivity) hd
    have hsub : η^4 * den Q H ≤ den Q H :=
      mul_le_of_le_one_left hdx.le ((hs.eta_le (by decide)).trans hs.eta_one)
    obtain ⟨j,hup,hU,hT,hblock⟩ :=
      last_tail (P := Q) (by omega : 0 < 2*r) hi hm (by positivity) hsub
    have hst := st j (le_trans (mul_le_mul_of_nonneg_right
      (by rw [tol_step]; exact hs.eta_anti (by decide)) hdx.le) hU)
    have hremain : q+(r:ℝ)^12+(t:ℝ)*(r:ℝ)^17 ≤ (r:ℝ)^19 := by
      rw [Nat.cast_succ,add_mul,one_mul] at hl
      linarith
    have hsmall : q + (r:ℝ)^12 ≤ (r:ℝ)^19 :=
      (le_add_of_nonneg_right (by positivity)).trans hremain
    have hbK (B : Finset (ZMod m)) (hb : Free H E f B) : (B.card:ℝ) ≤ K := by
      apply le_trans _ hK
      exact_mod_cast (by rw [pow_succ]; exact (bad B hb).le : B.card ≤ r^(t+1))
    apply hn
    rw [pow_succ]
    apply advance g hs hr H E (U j) (H.filter (fun u => j.val < I u)) Q f I j.val
      hq hsmall hst hm rfl hup hblock (hw j.val) hd he' hU hT hbK
    intro R a hR hR' A Z hA hZ
    have ht' : 100*10^t ≤ r :=
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_succ _))).trans ht
    exact ih ht' ((pow_le_pow_right₀ hr1 (Nat.le_succ _)).trans hK) R a hR
      (by linarith) A Z hA hZ

end AV787

namespace AV787
open Filter Finset
open scoped Classical

lemma unrestricted {r d m : ℕ} [NeZero m] {K : ℝ}
    (g : Geometry m r K (1/K^(r^2))) (hk : 2 ≤ K) (hr : 2 ≤ r) (hd : d ≤ r)
    (ht : 100*10^d ≤ r) (hK : (r:ℝ)^d ≤ K)
    (H : Finset (ZMod m)) (f : ZMod m → ℕ) (hH : m ≤ 10*H.card) :
    ∃ B, Free H ∅ f B ∧ r^d ≤ B.card := by
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hk0 : 0 < K := by linarith
  have hcard : 1/10 ≤ den (univ : Finset (ZMod m)) H := by
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    rw [den,univ_inter,card_univ,ZMod.card,le_div_iff₀ hm]
    have hh : (m:ℝ) ≤ 10 * (H.card:ℝ) := by exact_mod_cast hH
    linarith
  have hinit : tol K d ^ 3 ≤ 1/10 := by
    rw [tol,div_pow,one_pow,← pow_mul]
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10)
    have hn : 1 ≤ (10:ℕ)^d := Nat.succ_le_of_lt (by positivity)
    calc
      _ ≤ (2:ℝ)^4 := by norm_num
      _ ≤ K^4 := pow_le_pow_left₀ (by norm_num) hk _
      _ ≤ K^_ := pow_le_pow_right₀ (by linarith) (by omega)
  have hl : 1 + (d:ℝ)*(r:ℝ)^17 ≤ (r:ℝ)^19 := by
    have hd' : (d:ℝ) ≤ r := by exact_mod_cast hd
    have h18 : 1 ≤ (r:ℝ)^18 := one_le_pow₀ hr1
    have hstep : 2*(r:ℝ)^18 ≤ (r:ℝ)^19 := by
      rw [pow_succ (r:ℝ) 18,mul_comm]
      gcongr
    have hstep' : (d:ℝ)*(r:ℝ)^17 ≤ (r:ℝ)^18 := by
      rw [pow_succ (r:ℝ) 17,mul_comm]
      gcongr
    linarith
  apply grow g hr hk f d ht hK _ 1 g.start hl H ∅ (hinit.trans hcard)
  rw [d_empty]
  exact mul_nonneg (by unfold tol; positivity) (d_nonneg _ _)

set_option maxRecDepth 4096 in
lemma fit_power {p : ℕ} {x : ℝ} (hp : 2 ≤ p) (hx : (p:ℝ)^100 ≤ x) :
    ∃ r : ℕ, p ≤ r ∧ (r:ℝ)^100 ≤ x ∧ x < ((r:ℝ)+1)^100 := by
  have ex : ∃ n : ℕ, x < (n:ℝ)^100 := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max 1 x)
    have h := (lt_of_le_of_lt (le_max_left _ _) hn).le
    apply Exists.intro n
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hn)
      (by simpa using pow_le_pow_right₀ h (show 1 ≤ 100 by decide))
  have hgt : p < Nat.find ex := by
    by_contra! hn
    have hle : (Nat.find ex:ℝ) ≤ p := by exact_mod_cast hn
    exact (Nat.find_spec ex).not_ge ((pow_le_pow_left₀ (by positivity) hle 100).trans hx)
  let r := Nat.find ex - 1
  have hr : r + 1 = Nat.find ex := by dsimp [r]; omega
  refine ⟨r,by omega,le_of_not_gt (Nat.find_min ex (show r < Nat.find ex by omega)),?_⟩
  rw [← Nat.cast_add_one,hr]
  exact Nat.find_spec ex

lemma power_event (d : ℕ) : ∀ᶠ r : ℕ in atTop, (r:ℝ)^d ≤ (2:ℝ)^r := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt d
    (by norm_num : (1:ℝ) < 2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with r h
  simpa using ((div_lt_iff₀ (by positivity : (0:ℝ) < 2^r)).mp h).le

set_option maxRecDepth 4096 in
lemma ordered_of_degree (models : HasModels) (d : ℕ) (hd : 101*210 = d) : OrderedBound := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (models.and (power_event d))
  let p := N + d + 2^100 + 100*10^d + 2
  have hp : 2 ≤ p := by dsimp [p]; omega
  have ev : ∀ᶠ m : ℕ in atTop, (p:ℝ)^100 ≤ Real.log (m:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  unfold OrderedBound
  filter_upwards [ev] with m hm
  intro hm0 ho H f hH
  let : NeZero m := ⟨hm0.ne'⟩
  obtain ⟨r,hpr,hlo,hhi⟩ := fit_power hp hm
  have hf : N ≤ r := by dsimp [p] at hpr; omega
  have hr : 2 ≤ r := hp.trans hpr
  obtain ⟨hg,hpow⟩ := hN r hf
  obtain ⟨g⟩ := hg m ho hlo
  have hk : (2:ℝ) ≤ 2^r := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ r by omega)
  obtain ⟨B,hb,hc⟩ := unrestricted g hk hr (d := d)
    (by dsimp [p] at hpr; omega) (by dsimp [p] at hpr; omega) hpow H f hH
  refine ⟨B,hb,?_⟩
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h2 : (2:ℝ)^100 ≤ r := by exact_mod_cast (show 2^100 ≤ r by dsimp [p] at hpr; omega)
  have hlog : Real.log (m:ℝ) ≤ (r:ℝ)^101 := calc
    _ ≤ ((r:ℝ)+1)^100 := hhi.le
    _ ≤ (2*(r:ℝ))^100 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = (2:ℝ)^100 * (r:ℝ)^100 := mul_pow _ _ _
    _ ≤ (r:ℝ)^101 := by
      rw [pow_succ (r:ℝ) 100,mul_comm]
      gcongr
  calc
    _ ≤ ((r:ℝ)^101)^210 := pow_le_pow_left₀
      (lt_of_lt_of_le (by positivity) hlo).le hlog _
    _ = (r:ℝ)^d := by rw [←pow_mul, hd]
    _ ≤ (B.card:ℝ) := by exact_mod_cast hc

theorem ordered (models : HasModels) : OrderedBound :=
  ordered_of_degree models _ rfl

end AV787

namespace AV787.Sifting
noncomputable section
open Finset
open scoped Pointwise Classical
variable {m : ℕ} {K ε : ℝ} {p : ℕ} {D C U T : Finset (ZMod m)}

def left (U : Finset (ZMod m)) (x : ZMod m) := U.image (fun u => u+x)
def right (T : Finset (ZMod m)) (y : ZMod m) := T.image (fun t => t-y)
def size (K t : ℝ) (p : ℕ) : ℝ := 1 / (2*K^p) * (1/K^5*t)^p

lemma count_eq (U T : Finset (ZMod m)) (x y : ZMod m) :
    (left U x ∩ right T y).card = (T.filter (fun f => f - (x+y) ∈ U)).card := by
  symm
  refine card_bij (fun f _ => f-y) ?_ ?_ ?_
  · intro f h
    obtain ⟨ht,hu⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨mem_image.mpr ⟨f-(x+y),hu,by abel⟩,mem_image.mpr ⟨f,ht,rfl⟩⟩
  · intro f _ g _ h
    exact sub_left_injective h
  · intro v hv
    obtain ⟨hl,hr⟩ := mem_inter.mp hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    obtain ⟨u,hu,heq⟩ := mem_image.mp hl
    refine ⟨t,mem_filter.mpr ⟨ht,?_⟩,rfl⟩
    rw [show t-(x+y) = u by rw [show t-(x+y) = t-y-x by abel, ←heq]; abel]
    exact hu

lemma count_corr (U T : Finset (ZMod m)) (x y : ZMod m) :
    corr U T (x+y) = ((left U x ∩ right T y).card:ℝ)/T.card := by
  rw [count_eq]; rfl

lemma many (hk : 0 < K) (hd : D.Nonempty) (hs : smallShift ε D C) (hε : ε ≤ 1/K^p)
    (hc : 1/K^p * D.card ≤ ((D.filter fun v => 1/K^5 ≤ corr U T v).card : ℝ))
    (y : ZMod m) (hy : y ∈ C) :
    1/(2*K^p) * D.card ≤ ((D.filter fun x => 1/K^5 ≤ corr U T (x+y)).card : ℝ) := by
  let f (x : ZMod m) := if 1/K^5 ≤ corr U T x then (1:ℝ) else 0
  have he := hs.2 y hy f (by intro x; dsimp [f]; split <;> norm_num)
    (by intro x; dsimp [f]; split <;> norm_num)
  simp only [av,f,sum_boole] at he
  have hD : (0:ℝ) < D.card := Nat.cast_pos.mpr hd.card_pos
  rw [← le_div_iff₀ hD] at hc ⊢
  have hn := (abs_le.mp he).1
  rw [show (1:ℝ)/(2*K^p) = (1/K^p)/2 by ring]
  linarith [show 0 ≤ 1/K^p by positivity]

lemma moment (hk : 0 < K) (hd : D.Nonempty) (hs : smallShift ε D C)
    (ht : T.Nonempty) (hε : ε ≤ 1/K^p)
    (hc : 1/K^p * D.card ≤ ((D.filter fun v => 1/K^5 ≤ corr U T v).card : ℝ)) :
    (D.card:ℝ) * C.card * size K T.card p ≤
      ∑ e ∈ D ×ˢ C, ((left U e.1 ∩ right T e.2).card:ℝ)^p := by
  have ht' : (0:ℝ) < T.card := Nat.cast_pos.mpr ht.card_pos
  rw [sum_product_right]
  calc
    _ = ∑ _ ∈ C, (1/(2*K^p)*D.card)*(1/K^5*(T.card:ℝ))^p := by
      rw [sum_const,nsmul_eq_mul]
      unfold size
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro y hy
      let W := D.filter (fun x => 1/K^5 ≤ corr U T (x+y))
      calc
        _ ≤ (W.card:ℝ)*(1/K^5*(T.card:ℝ))^p :=
          mul_le_mul_of_nonneg_right (many hk hd hs hε hc y hy) (by positivity)
        _ = ∑ _ ∈ W, (1/K^5*(T.card:ℝ))^p := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ x ∈ W, ((left U x ∩ right T y).card:ℝ)^p := by
          apply sum_le_sum
          intro x hx
          have h := (mem_filter.mp hx).2
          rw [count_corr] at h
          exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ ht').mp h) _
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
          intro x _ _; positivity)
end
end AV787.Sifting

namespace AV787.Sifting
open Finset
open scoped Pointwise
noncomputable section
variable {K n a t v x : ℝ} {p : ℕ}

lemma size_eq (K t : ℝ) (p : ℕ) :
    size K t p = t^p / (2*(K^p)^6) := by
  rw [size,mul_pow,div_pow,one_pow,pow_right_comm K 5 p]
  ring

lemma sifting_small (hK : 0 < K) (hR : 32 ≤ K^p) (ht : 0 < t)
    (hn : 0 ≤ v) (h : v/t < 1/K^7) :
    v^p < (1/4) * size K t p / 2 := by
  have h' : v ≤ t/K^7 := by
    simpa only [div_mul_eq_mul_div,one_mul] using ((div_lt_iff₀ ht).mp h).le
  rw [size_eq]
  calc
    v^p ≤ (t/K^7)^p := pow_le_pow_left₀ hn h' _
    _ = t^p/(K^p)^7 := by rw [div_pow,pow_right_comm K 7 p]
    _ < t^p/(16*(K^p)^6) := by
      apply div_lt_div_of_pos_left (by positivity) (by positivity)
      rw [pow_succ (K^p) 6, mul_comm 16]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = _ := by ring

lemma sifting_size (hK : 0 < K) (hR : 32 ≤ K^p) (ht : 0 < t) (ha : 0 < a)
    (hn : 0 < n) (ha' : a ≤ K^3*t) (h : n*size K t p/(4*a^p)<x) :
    0 < x ∧ n ≤ K^(22*p) * x := by
  have hm : 0 < size K t p := by unfold size; positivity
  have h1 : 1 ≤ K^p := by linarith
  have h13 : 8 ≤ (K^p)^13 := by
    have h' : K^p ≤ (K^p)^13 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 13 by decide)
    linarith
  have key : 4*a^p ≤ K^(22*p) * size K t p := by
    rw [Nat.mul_comm 22,pow_mul,size_eq]
    calc
      _ ≤ 4*(K^3*t)^p := by gcongr
      _ = 4*(K^p)^3*t^p := by rw [mul_pow,pow_right_comm K 3 p]; ring
      _ = (8*(K^p)^9)*(t^p/(2*(K^p)^6)) := by field_simp; ring
      _ ≤ ((K^p)^13*(K^p)^9)*(t^p/(2*(K^p)^6)) := by gcongr
      _ = _ := by ring
  refine ⟨lt_of_lt_of_le (by positivity) h.le,?_⟩
  calc
    n ≤ K^(22*p)*(n*size K t p/(4*a^p)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left key hn.le).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by positivity)

lemma proportion {m : ℕ} {X Y D C U T : Finset (ZMod m)} (hK : 0 < K)
    (hR : 32 ≤ K^p) (ht : (0:ℝ) < T.card) (hx : X ⊆ D) (hy : Y ⊆ C)
    (hx0 : (0:ℝ) < X.card) (hy0 : (0:ℝ) < Y.card)
    (hb : (((X ×ˢ Y).filter (fun e =>
      ((left U e.1 ∩ right T e.2).card:ℝ)^p < (1/4) * size K T.card p / 2)).card:ℝ)
        < 1/4*X.card*Y.card) :
    3/4 ≤ pairMass X Y (goodSums K D C U T) 0 := by
  let G (e : ZMod m × ZMod m) := e.1+e.2-0 ∈ goodSums K D C U T
  have sub : ((X ×ˢ Y).filter fun e => ¬ G e) ⊆ (X ×ˢ Y).filter (fun e =>
      ((left U e.1 ∩ right T e.2).card:ℝ)^p < (1/4)*size K T.card p/2) := by
    intro e he
    obtain ⟨hxy,hbad⟩ := mem_filter.mp he
    obtain ⟨hu,hv⟩ := mem_product.mp hxy
    refine mem_filter.mpr ⟨hxy,sifting_small hK hR ht (Nat.cast_nonneg _) ?_⟩
    rw [← count_corr]
    exact lt_of_not_ge fun h => hbad (by
      dsimp [G,goodSums]
      rw [sub_zero]
      exact mem_filter.mpr ⟨add_mem_add (hx hu) (hy hv),h⟩)
  have he := lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sub)) hb
  have count := congrArg (fun n : ℕ => (n:ℝ)) (card_filter_add_card_filter_not (s:=X ×ˢ Y) G)
  simp only [Nat.cast_add,card_product,Nat.cast_mul] at count
  unfold pairMass
  rw [le_div_iff₀ (by positivity)]
  change 3/4 * ((X.card:ℝ)*Y.card) ≤ (((X ×ˢ Y).filter G).card:ℝ)
  linarith
end
end AV787.Sifting

namespace AV787
open Finset Filter Sifting
open scoped Pointwise

/-- Sifting in Korsky §5. Take the 10r-th moment and use the asymmetric
sifting lemma from the Beker formalization on the translates U+x and T-y. -/
theorem sifter : CanSift := by
  unfold CanSift
  filter_upwards [eventually_ge_atTop 10] with r hr
  intro m inst K ε
  let p := 10*r
  have hK2 : 2 ≤ K := by
    simpa [K] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ r by omega)
  have hk : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hp : 5 ≤ p := by dsimp [p]; omega
  have hR : 32 ≤ K^p := by
    calc
      (32:ℝ) = 2^5 := by norm_num
      _ ≤ K^5 := pow_le_pow_left₀ (by norm_num) hK2 _
      _ ≤ K^p := pow_le_pow_right₀ hK1 hp
  have he : 1 / K^(r^2) ≤ 1 / K^p := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ hK1 (by rw [pow_two]; exact Nat.mul_le_mul_right r hr)
  intro D C U T hd hc hs hu ht hut hC
  have Ht : (0:ℝ) < T.card := Nat.cast_pos.mpr ht.card_pos
  have Hu : (0:ℝ) < U.card := Nat.cast_pos.mpr hu.card_pos
  have hd' : (0:ℝ) < D.card := Nat.cast_pos.mpr hd.card_pos
  have hc' : (0:ℝ) < C.card := Nat.cast_pos.mpr hc.card_pos
  have hm := moment hk hd hs ht he hC
  obtain ⟨X,hX,Y,hY,hx,hy,hb⟩ :=
    Erdos787Beker.asymmetric_sifting D C hd hc (left U) (right T) p Hu Ht
      (show 0 < size K T.card p by unfold size; positivity) (show (0:ℝ) < 1/4 by norm_num)
      (fun _ _ => Nat.cast_le.mpr card_image_le) (fun _ _ => Nat.cast_le.mpr card_image_le) hm
  have hTT : (T.card:ℝ) ≤ K^3 * T.card :=
    le_mul_of_one_le_left Ht.le (one_le_pow₀ hK1)
  obtain ⟨hx',hx''⟩ := sifting_size hk hR Ht Ht hd' hTT hx
  obtain ⟨hy',hy''⟩ := sifting_size hk hR Ht Hu hc' hut hy
  rw [show 22*p=220*r by dsimp [p]; omega] at hx'' hy''
  exact ⟨X,hX,Y,hY,card_pos.mp (Nat.cast_pos.mp hx'),card_pos.mp (Nat.cast_pos.mp hy'),
    hx'',hy'',proportion hk hR Ht hX hY hx' hy' hb⟩

end AV787

namespace AV787
open Finset
open scoped Pointwise
noncomputable section
variable {m : ℕ} {K : ℝ} {D C U T X Y W : Finset (ZMod m)}

lemma rect_mean {S : Finset (ZMod m)} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hp : ∀ t ∈ W, 1/2 ≤ pairMass X Y S t) :
    ∃ x ∈ X, ∃ y ∈ Y, (W.card:ℝ)/2 ≤
      ∑ w ∈ W, if x+y-w ∈ S then (1:ℝ) else 0 := by
  have hx : (0:ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hy : (0:ℝ) < Y.card := Nat.cast_pos.mpr hY.card_pos
  have hs : (∑ _ ∈ X ×ˢ Y, (W.card:ℝ)/2) ≤
      ∑ e ∈ X ×ˢ Y, ∑ t ∈ W, if e.1+e.2-t ∈ S then (1:ℝ) else 0 := by
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ W, (1/2:ℝ)*((X.card:ℝ)*Y.card) := by
        rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_product,Nat.cast_mul]
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro t h
        rw [sum_boole]
        exact (le_div_iff₀ (mul_pos hx hy)).mp (hp t h)
  obtain ⟨⟨x,y⟩,he,hxy⟩ := exists_le_of_sum_le (hX.product hY) hs
  obtain ⟨hx,hy⟩ := mem_product.mp he
  exact ⟨x,hx,y,hy,hxy⟩

lemma av_shift_corr (X U T : Finset (ZMod m)) (b : ZMod m) :
    av T (fun f => den (X.image fun w => -b + f + w) U) =
    av X (fun w => corr U T (b-w)) := by
  have count (f : ZMod m) : den (X.image fun w => -b + f + w) U =
      (∑ w ∈ X, if f - (b-w) ∈ U then (1:ℝ) else 0) / X.card := by
    have hi : Function.Injective (fun w : ZMod m => -b + f + w) :=
      fun _ _ h => add_left_cancel h
    rw [den,card_image_of_injective _ hi,sum_boole]
    congr 2
    symm
    refine card_bij (fun w _ => -b + f + w) ?_ ?_ ?_
    · intro w h
      obtain ⟨hw,hu⟩ := mem_filter.mp h
      exact mem_inter.mpr ⟨mem_image.mpr ⟨w,hw,rfl⟩,by rwa [show -b+f+w = f-(b-w) by abel]⟩
    · exact fun _ _ _ _ eq => hi eq
    · intro z hz
      obtain ⟨hz,hu⟩ := mem_inter.mp hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact ⟨w,mem_filter.mpr ⟨hw,by rwa [show f-(b-w) = -b+f+w by abel]⟩,rfl⟩
  simp only [av,count,corr,← Finset.sum_div]
  rw [sum_comm,div_right_comm]
  simp only [sum_boole]

/-- Fix a pair after averaging over the almost periods. The sign in the
translate follows from the convention f−v used by corr. -/
theorem fix_sum (hk : 2 ≤ K) (hd : ∀ d ∈ D, -d ∈ D) (hc : C ⊆ D)
    (hx : X ⊆ D) (hy : Y ⊆ C) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hw : W.Nonempty) (ht : T.Nonempty)
    (hp : ∀ t ∈ W, 1/2 ≤ pairMass X Y (goodSums K D C U T) t) :
    ∃ z ∈ D + D, 1 / K^9 ≤ av T (fun f => den (W.image fun w => z + f + w) U) := by
  obtain ⟨x,hx',y,hy',h⟩ := rect_mean hX hY hp
  refine ⟨-(x+y),by rw [neg_add]; exact add_mem_add (hd x (hx hx')) (hd y (hc (hy hy'))),?_⟩
  rw [av_shift_corr,av]
  have hw' : (0:ℝ) < W.card := Nat.cast_pos.mpr hw.card_pos
  have ht' : (0:ℝ) < T.card := Nat.cast_pos.mpr ht.card_pos
  have hk0 : 0 < K := by linarith
  rw [le_div_iff₀ hw']
  calc
    _ ≤ (1/K^7) * (W.card/2:ℝ) := by
      rw [show (1/K^7)*(W.card/2:ℝ) = 1/(2*K^7)*W.card by ring]
      apply mul_le_mul_of_nonneg_right _ hw'.le
      apply one_div_le_one_div_of_le (by positivity)
      have h2 : 2 ≤ K^2 := by nlinarith
      calc
        _ ≤ K^2*K^7 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = K^9 := by ring
    _ ≤ (1/K^7) * (∑ w ∈ W, if x+y-w ∈ goodSums K D C U T then (1:ℝ) else 0) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun w _ => ?_
      split_ifs with hh
      · rw [mul_one]
        exact (mem_filter.mp hh).2
      · rw [mul_zero]
        unfold corr
        positivity
end
end AV787
end

section
namespace AV787

theorem radius_bound {r : ℕ} (hr : 10^6 ≤ r) {l b d ρ : ℝ}
    (hL : -Real.log ρ ≤ l) (hρ : 0 < ρ) (hb : 1 ≤ b) (hb' : b ≤ (r:ℝ)^20)
    (hd : 0 ≤ d) (hd' : d ≤ (r:ℝ)^9) :
    -Real.log (ρ * (1 / ((2:ℝ)^r)^(300*r)) / (400000 * b^2 * (2*d+1)) / 2)
      ≤ l + (r:ℝ)^9 := by
  have hr' : (1000000:ℝ) ≤ r := by exact_mod_cast (by norm_num at hr; exact hr : 1000000 ≤ r)
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hr0 : (0:ℝ) < r := by linarith
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < 2*d+1 := by positivity
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h4 : Real.log 400000 ≤ 400000 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<400000)]
  have hlog := Real.log_le_sub_one_of_pos hr0
  have hblog : Real.log b ≤ 20 * r := by
    have h := Real.log_le_log hb0 hb'
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hdlog : Real.log (2*d+1) ≤ 2 + 9*r := by
    have h := Real.log_le_log hd0
      (show 2*d+1 ≤ 3 * (r:ℝ)^9 by linarith [one_le_pow₀ (n := 9) hr1])
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith
  have hbase : ((300:ℝ)*r)*(r*Real.log 2) ≤ 300*(r:ℝ)^2 := by
    calc
      _ = 300*(r:ℝ)^2*Real.log 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h2
  have htop : 300*(r:ℝ)^2 + 49*r + 400003 ≤ (r:ℝ)^9 := by
    calc
      _ ≤ 301*(r:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right hr' hr0.le]
      _ ≤ (r:ℝ)^3 := by
        rw [pow_succ (r:ℝ) 2,mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := pow_le_pow_right₀ hr1 (by decide)
  rw [Real.log_div (by positivity) (by norm_num),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul hρ.ne' (by positivity), Real.log_div one_ne_zero (by positivity),
    Real.log_one, Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) hd0.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  push_cast
  linarith
end AV787
end

section
namespace AV787
open Finset Filter

theorem assemble (split : CanSplit) (stab : CanStabilize)
    (frames : ∀ᶠ r : ℕ in atTop, ∀ (m : ℕ) [NeZero m], Odd m →
      (r : ℝ)^100 ≤ Real.log (m : ℝ) →
      Nonempty (Frame m r ((2 : ℝ)^r) (1 / ((2 : ℝ)^r)^(r^2)))) : HasModels := by
  unfold CanSplit at split
  unfold CanStabilize at stab
  unfold HasModels
  filter_upwards [split,stab,frames] with r hsp hst hf
  intro m inst ho hm
  obtain ⟨b⟩ := hf m ho hm
  have start : b.reg univ 1 := ⟨0,univ,b.initial,by simp⟩
  have level : ∀ {P l}, b.reg P l → 0 ≤ l := by
    rintro P l ⟨a,D,hD,_⟩
    exact b.level hD
  have ne : ∀ {P l}, b.reg P l → l ≤ (r:ℝ)^20 → P.Nonempty := by
    rintro P l ⟨a,D,hD,rfl⟩ _
    exact (b.nonempty hD).image _
  refine ⟨{ region := b.reg
            stable := Stable r (1/((2:ℝ)^r)^(r^2)) b.reg
            start := start
            level := level
            large := ?_
            stabilize := hst m b.reg level ne
            split := hsp m ho b }⟩
  rintro P l ⟨a,D,hD,rfl⟩ hl
  rw [card_image_of_injective D (show Function.Injective (fun x => a+x) from
    fun _ _ h => add_left_cancel h)]
  exact b.large hD hl

end AV787
end
