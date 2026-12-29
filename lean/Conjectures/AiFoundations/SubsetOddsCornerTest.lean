import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith

private lemma mass_update_affine {I : Type} [DecidableEq I]
    (H : Finset (Finset I)) (w : Finset I → ℝ) (t : I → ℝ) (i : I) :
    ∃ a b : ℝ, ∀ x : ℝ,
      (∑ A ∈ H, w A * ∏ j ∈ A, Function.update t i x j) = a * x + b := by
  refine ⟨∑ A ∈ H, if i ∈ A then w A * ∏ j ∈ A.erase i, t j else 0,
    ∑ A ∈ H, if i ∈ A then 0 else w A * ∏ j ∈ A, t j, ?_⟩
  intro x
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, add_zero]
    rw [← Finset.mul_prod_erase A (Function.update t i x) hi]
    rw [Function.update_self]
    have hprod : ∏ j ∈ A.erase i, Function.update t i x j = ∏ j ∈ A.erase i, t j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      exact Function.update_of_ne (Finset.ne_of_mem_erase hj) x t
    rw [hprod, mul_left_comm, mul_comm x]
  · simp only [hi, ↓reduceIte, zero_mul, zero_add]
    have hprod : ∏ j ∈ A, Function.update t i x j = ∏ j ∈ A, t j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      exact Function.update_of_ne hne x t
    rw [hprod]

private lemma linear_comb_step {I : Type} [DecidableEq I]
    (S T : Finset (Finset I)) (w : Finset I → ℝ) (C α β : ℝ) (hC : 1 ≤ C)
    (t : I → ℝ) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ C) (i : I) :
    ∃ x : ℝ, (x = 1 ∨ x = C) ∧
      α * (∑ A ∈ S, w A * ∏ j ∈ A, Function.update t i x j) +
      β * (∑ A ∈ T, w A * ∏ j ∈ A, Function.update t i x j) ≤
      α * (∑ A ∈ S, w A * ∏ j ∈ A, t j) +
      β * (∑ A ∈ T, w A * ∏ j ∈ A, t j) := by
  obtain ⟨aS, bS, hS⟩ := mass_update_affine S w t i
  obtain ⟨aT, bT, hT⟩ := mass_update_affine T w t i
  set m := α * aS + β * aT
  set b := α * bS + β * bT
  have haff : ∀ x : ℝ,
      α * (∑ A ∈ S, w A * ∏ j ∈ A, Function.update t i x j) +
      β * (∑ A ∈ T, w A * ∏ j ∈ A, Function.update t i x j) = m * x + b := by
    intro x
    rw [hS x, hT x, mul_add, mul_add]
    dsimp only [m, b]
    rw [add_mul, mul_assoc, mul_assoc]
    linarith
  have ht_eq := haff (t i)
  rw [Function.update_eq_self] at ht_eq
  by_cases hm : 0 ≤ m
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [haff 1, ht_eq]
    have h1 : 0 ≤ m * (t i - 1) := mul_nonneg hm (by linarith [(ht i).1])
    rw [mul_sub, mul_one] at h1
    linarith
  · refine ⟨C, Or.inr rfl, ?_⟩
    rw [haff C, ht_eq]
    have h1 : 0 ≤ (-m) * (C - t i) := mul_nonneg (by linarith) (by linarith [(ht i).2])
    rw [neg_mul, mul_sub] at h1
    linarith

private lemma linear_comb_finset {I : Type} [DecidableEq I]
    (S T : Finset (Finset I)) (w : Finset I → ℝ) (C α β : ℝ) (hC : 1 ≤ C)
    (K : Finset I) :
    ∀ t : I → ℝ, (∀ j, 1 ≤ t j ∧ t j ≤ C) →
      ∃ u : I → ℝ, (∀ j, 1 ≤ u j ∧ u j ≤ C) ∧ (∀ j ∈ K, u j = 1 ∨ u j = C) ∧
        α * (∑ A ∈ S, w A * ∏ j ∈ A, u j) + β * (∑ A ∈ T, w A * ∏ j ∈ A, u j) ≤
        α * (∑ A ∈ S, w A * ∏ j ∈ A, t j) + β * (∑ A ∈ T, w A * ∏ j ∈ A, t j) := by
  induction K using Finset.induction with
  | empty =>
    intro t ht
    exact ⟨t, ht, fun _ hj => by simp at hj, le_rfl⟩
  | @insert i K hi ih =>
    intro t ht
    obtain ⟨v, hv_box, hv_K, hv_le⟩ := ih t ht
    obtain ⟨x, hx, hstep⟩ := linear_comb_step S T w C α β hC v hv_box i
    refine ⟨Function.update v i x, ?_, ?_, le_trans hstep hv_le⟩
    · intro j
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        rcases hx with rfl | rfl
        · exact ⟨le_rfl, hC⟩
        · exact ⟨hC, le_rfl⟩
      · rw [Function.update_of_ne hji]
        exact hv_box j
    · intro j hj
      rw [Finset.mem_insert] at hj
      rcases hj with rfl | hjK
      · rw [Function.update_self]
        exact hx
      · have hji : j ≠ i := fun h => hi (h ▸ hjK)
        rw [Function.update_of_ne hji]
        exact hv_K j hjK

theorem Conjectures.AiFoundations.SubsetOddsCornerTest : (by
  classical
  exact ∀ (I : Type) [Fintype I] (S T : Finset (Finset I)) (w : Finset I → ℝ)
    (C : ℝ), 1 ≤ C →
    let mass := fun (H : Finset (Finset I)) (t : I → ℝ) => ∑ A ∈ H, w A * ∏ i ∈ A, t i
    let vertex := fun u : I → ℝ => ∀ i, u i = 1 ∨ u i = C
    let box := fun t : I → ℝ => ∀ i, 1 ≤ t i ∧ t i ≤ C
    (∀ t, box t → ∃ u, vertex u ∧ mass S u * mass T t ≤ mass S t * mass T u) ∧
    (∀ a : ℝ, (∀ t, box t → a * mass T t ≤ mass S t) ↔
      (∀ u, vertex u → a * mass T u ≤ mass S u))) := by
  classical
  intro I _ S T w C hC
  dsimp only
  constructor
  · intro t ht
    obtain ⟨u, _, hu_v, hu_le⟩ :=
      linear_comb_finset S T w C (∑ A ∈ T, w A * ∏ i ∈ A, t i)
        (-(∑ A ∈ S, w A * ∏ i ∈ A, t i)) hC Finset.univ t ht
    refine ⟨u, fun i => hu_v i (Finset.mem_univ i), ?_⟩
    rw [neg_mul, neg_mul] at hu_le
    have hcomm :
        (∑ A ∈ T, w A * ∏ i ∈ A, t i) * (∑ A ∈ S, w A * ∏ i ∈ A, u i) =
        (∑ A ∈ S, w A * ∏ i ∈ A, u i) * (∑ A ∈ T, w A * ∏ i ∈ A, t i) := mul_comm _ _
    have hcomm2 :
        (∑ A ∈ T, w A * ∏ i ∈ A, t i) * (∑ A ∈ S, w A * ∏ i ∈ A, t i) =
        (∑ A ∈ S, w A * ∏ i ∈ A, t i) * (∑ A ∈ T, w A * ∏ i ∈ A, t i) := mul_comm _ _
    linarith
  · intro a
    constructor
    · intro h u hu
      apply h u
      intro i
      rcases hu i with h1 | h2
      · rw [h1]; exact ⟨le_rfl, hC⟩
      · rw [h2]; exact ⟨hC, le_rfl⟩
    · intro h t ht
      obtain ⟨u, _, hu_v, hu_le⟩ :=
        linear_comb_finset S T w C 1 (-a) hC Finset.univ t ht
      have hu : a * (∑ A ∈ T, w A * ∏ i ∈ A, u i) ≤ ∑ A ∈ S, w A * ∏ i ∈ A, u i :=
        h u (fun i => hu_v i (Finset.mem_univ i))
      rw [one_mul, one_mul, neg_mul, neg_mul] at hu_le
      linarith
