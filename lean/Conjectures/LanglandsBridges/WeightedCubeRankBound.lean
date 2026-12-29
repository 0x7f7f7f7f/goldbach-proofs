import Mathlib

open scoped symmDiff
open Finset

theorem lbVanish {K : Type*} [Field K] {Y : Type*} [AddCommGroup Y] [Module K Y]
    {s d : ℕ} (C : Finset (Fin s) → Y) (B S : Finset (Fin s)) (hs : d < S.card) :
    (∑ T ∈ S.powerset, (-1 : K)^T.card •
      (∑ I ∈ (B ∆ T).powerset.filter (fun I => I.card ≤ d), C I)) = 0 := by
  classical
  let D := (univ : Finset (Finset (Fin s))).filter (fun I => I.card ≤ d)
  have he (T : Finset (Fin s)) :
      (B ∆ T).powerset.filter (fun I => I.card ≤ d) = D.filter (fun I => I ⊆ B ∆ T) := by
    ext I
    simp [D, and_comm]
  simp_rw [he, sum_filter, Finset.smul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro I hI
  have hI' := (mem_filter.mp hI).2
  obtain ⟨a, ha, hai⟩ : ∃ a ∈ S, a ∉ I := by
    by_contra! h
    exact (not_le.mpr hs) ((card_le_card (show S ⊆ I from fun i hi => h i hi)).trans hI')
  have heq (T : Finset (Fin s)) : I ⊆ B ∆ insert a T ↔ I ⊆ B ∆ T := by
    simp only [Finset.subset_iff]
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro hi
    have hne : i ≠ a := fun h => hai (h ▸ hi)
    simp only [mem_symmDiff, mem_insert, hne, false_or]
  rw [← insert_erase ha, sum_powerset_insert (notMem_erase a S), ← sum_add_distrib]
  apply sum_eq_zero
  intro T hT
  have hna : a ∉ T := fun h => notMem_erase a S ((mem_powerset.mp hT) h)
  simp only [card_insert_of_notMem hna, pow_succ, mul_neg_one, neg_smul, heq, add_neg_cancel]

theorem lbBall {K : Type*} [Field K] {Y : Type*} [AddCommGroup Y] [Module K Y]
    {s d : ℕ} (C : Finset (Fin s) → Y) (B : Finset (Fin s)) (H : Submodule K Y)
    (hb : ∀ T : Finset (Fin s), T.card ≤ d →
        (∑ I ∈ (B ∆ T).powerset.filter (fun I => I.card ≤ d), C I) ∈ H) :
    ∀ S : Finset (Fin s), (∑ I ∈ (B ∆ S).powerset.filter (fun I => I.card ≤ d), C I) ∈ H := by
  classical
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.card ≤ d
    · exact hb S hs
    have h := lbVanish (K := K) C B S (lt_of_not_ge hs)
    rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl S))] at h
    apply (H.smul_mem_iff (pow_ne_zero S.card (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)))).mp
    rw [eq_neg_of_add_eq_zero_right h]
    apply H.neg_mem
    apply H.sum_mem
    intro T hT
    obtain ⟨hne, hsub⟩ := mem_erase.mp hT
    exact H.smul_mem _ (ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hsub, hne⟩))

theorem lbSup {K : Type*} [Field K] {Y : Type*} [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] {ι : Type*} (D : Finset ι) (f : ι → Submodule K Y) :
    Module.finrank K (D.sup f : Submodule K Y) ≤ ∑ i ∈ D, Module.finrank K (f i) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    rw [Finset.sup_insert, sum_insert ha]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (f a) (D.sup f)
    omega

theorem lbSize (s d : ℕ) :
    ((univ : Finset (Finset (Fin s))).filter (fun T => T.card ≤ d)).card ≤
      ∑ j ∈ Finset.range (min s d + 1), Nat.choose s j := by
  let f := fun j => Finset.powersetCard j (univ : Finset (Fin s))
  have h : (univ : Finset (Finset (Fin s))).filter (fun T => T.card ≤ d) ⊆
      (Finset.range (min s d + 1)).biUnion f := by
    intro T hT
    have ht : T.card ≤ s := by simpa using card_le_univ T
    have he : T.card ≤ min s d := le_min ht (mem_filter.mp hT).2
    exact mem_biUnion.mpr ⟨T.card, mem_range.mpr (Nat.lt_succ_of_le he),
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  apply le_trans (card_le_card h)
  apply le_trans card_biUnion_le
  simp [f, card_powersetCard]

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.WeightedCubeRankBound : (by
  classical
  exact
    ∀ (K : Type*) [Field K]
      (X : Type*) [AddCommGroup X] [Module K X] [FiniteDimensional K X]
      (Y : Type*) [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
      (s d : ℕ) (c : Finset (Fin s) → K)
      (M C : Finset (Fin s) → (X →ₗ[K] Y)),
      (∀ w, c w ≠ 0) →
      (∀ w, M w = c w • (∑ T ∈ w.powerset.filter (fun T => T.card ≤ d), C T)) →
      2 ^ s * Module.finrank K (LinearMap.range (∑ w : Finset (Fin s), M w)) ≤
        (∑ j ∈ Finset.range (min s d + 1), Nat.choose s j) *
        (∑ w : Finset (Fin s), Module.finrank K (LinearMap.range (M w)))) := by
  classical
  intro K _ X _ _ _ Y _ _ _ s d c M C hc hM
  let D := (univ : Finset (Finset (Fin s))).filter (fun T => T.card ≤ d)
  let r := fun w => Module.finrank K (LinearMap.range (M w))
  let h := Module.finrank K (LinearMap.range (∑ w, M w))
  have localBound (B : Finset (Fin s)) : h ≤ ∑ T ∈ D, r (B ∆ T) := by
    let f := fun T => LinearMap.range (M (B ∆ T))
    let H := D.sup f
    have hle : LinearMap.range (∑ w, M w) ≤ H := by
      rintro _ ⟨x, rfl⟩
      have hb : ∀ T : Finset (Fin s), T.card ≤ d →
          (∑ I ∈ (B ∆ T).powerset.filter (fun I => I.card ≤ d), C I x) ∈ H := by
        intro T hT
        have hsub : f T ≤ H := Finset.le_sup (f := f) (s := D) (mem_filter.mpr ⟨mem_univ T, hT⟩)
        have hm : M (B ∆ T) x ∈ H := hsub ⟨x, rfl⟩
        rw [hM, LinearMap.smul_apply, LinearMap.sum_apply] at hm
        exact (H.smul_mem_iff (hc _)).mp hm
      rw [LinearMap.sum_apply]
      apply H.sum_mem
      intro w _
      have hmem := lbBall (fun I => C I x) B H hb (B ∆ w)
      rw [symmDiff_symmDiff_cancel_left] at hmem
      rw [hM, LinearMap.smul_apply, LinearMap.sum_apply]
      exact H.smul_mem _ hmem
    exact (Submodule.finrank_mono hle).trans (lbSup D f)
  have shift (T : Finset (Fin s)) : (∑ B, r (B ∆ T)) = ∑ B, r B := by
    let e : Equiv.Perm (Finset (Fin s)) :=
      ⟨fun B => B ∆ T, fun B => B ∆ T, fun B => symmDiff_symmDiff_cancel_right T B,
        fun B => symmDiff_symmDiff_cancel_right T B⟩
    exact Equiv.sum_comp e r
  calc
    2 ^ s * h = ∑ _B : Finset (Fin s), h := by
      simp [Fintype.card_finset]
    _ ≤ ∑ B : Finset (Fin s), ∑ T ∈ D, r (B ∆ T) :=
      sum_le_sum fun B _ => localBound B
    _ = D.card * ∑ w, r w := by
      rw [sum_comm]
      simp_rw [shift]
      rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (lbSize s d)
