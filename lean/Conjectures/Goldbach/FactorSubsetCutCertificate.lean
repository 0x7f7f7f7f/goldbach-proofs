import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

theorem Conjectures.Goldbach.FactorSubsetCutCertificate : (by
  classical
  exact (∀ (α β : Type) (s : Finset α) (t : Finset β) (w c e : α → β → ℝ)
    (u : α → ℝ) (v : β → ℝ) (x y : ℝ),
    (∑ i ∈ s, (1-u i)*∑ j ∈ t, w i j) ≤ x →
    (∑ j ∈ t, v j*∑ i ∈ s, w i j) ≤ y →
    (∀ i ∈ s, ∀ j ∈ t, (u i-v j)*w i j ≤ c i j+e i j) →
    (∑ i ∈ s, ∑ j ∈ t, w i j)-x-y-(∑ i ∈ s, ∑ j ∈ t, e i j) ≤
      ∑ i ∈ s, ∑ j ∈ t, c i j) ∧
    (∀ (α β : Type) (s : Finset α) (m : α → ℝ),
    (∀ i ∈ s, m i ≤ 2/9) → 1/9 ≤ ∑ i ∈ s, m i →
    ∃ S ⊆ s, 1/9 ≤ ∑ i ∈ S, m i ∧ (∑ i ∈ S, m i) ≤ 2/9 ∧
    ∀ (t : Finset β) (w c e : α → β → ℝ) (u : α → ℝ) (v : β → ℝ) (x y : ℝ),
    (∑ i ∈ S, (1-u i)*∑ j ∈ t, w i j) ≤ x →
    (∑ j ∈ t, v j*∑ i ∈ S, w i j) ≤ y →
    (∀ i ∈ S, ∀ j ∈ t, (u i-v j)*w i j ≤ c i j+e i j) →
    (∑ i ∈ S, ∑ j ∈ t, w i j)-x-y-(∑ i ∈ S, ∑ j ∈ t, e i j) ≤
      ∑ i ∈ S, ∑ j ∈ t, c i j)) := by
  classical
  constructor
  · intro α β s t w c e u v x y hx hy hc
    have h1 : ∑ i ∈ s, ∑ j ∈ t, (u i - v j) * w i j ≤ ∑ i ∈ s, ∑ j ∈ t, (c i j + e i j) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hc i hi j hj
    have h3 : ∑ j ∈ t, v j*∑ i ∈ s, w i j = ∑ i ∈ s, ∑ j ∈ t, v j * w i j := by
      simp only [Finset.mul_sum]; exact Finset.sum_comm
    have h4 : ∑ i ∈ s, (1-u i)*∑ j ∈ t, w i j = ∑ i ∈ s, ∑ j ∈ t, w i j - ∑ i ∈ s, ∑ j ∈ t, u i * w i j := by
      simp only [Finset.mul_sum, sub_mul, one_mul, Finset.sum_sub_distrib]
    have h5 : ∑ i ∈ s, ∑ j ∈ t, (u i - v j) * w i j = ∑ i ∈ s, ∑ j ∈ t, u i * w i j - ∑ i ∈ s, ∑ j ∈ t, v j * w i j := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    have h6 : ∑ i ∈ s, ∑ j ∈ t, (c i j + e i j) = ∑ i ∈ s, ∑ j ∈ t, c i j + ∑ i ∈ s, ∑ j ∈ t, e i j := by
      simp only [Finset.sum_add_distrib]
    linarith
  · intro α β s0 m hm hs
    obtain ⟨s, hS, k1, k2⟩ : ∃ S ⊆ s0, 1/9 ≤ ∑ i ∈ S, m i ∧ ∑ i ∈ S, m i ≤ 2/9 := by
      induction s0 using Finset.strongInduction with
      | H s ih =>
        by_cases h : ∑ i ∈ s, m i ≤ 2/9
        · exact ⟨s, subset_refl _, hs, h⟩
        · by_cases ha : ∃ a ∈ s, 1/9 ≤ ∑ i ∈ s.erase a, m i
          · obtain ⟨a, ha, h3⟩ := ha
            obtain ⟨S, hS, h4⟩ := ih (s.erase a) (Finset.erase_ssubset ha) (fun i hi => hm i (Finset.mem_of_mem_erase hi)) h3
            exact ⟨S, hS.trans (Finset.erase_subset _ _), h4⟩
          · push_neg at ha
            obtain ⟨a, ha'⟩ : s.Nonempty := by
              by_contra hne
              rw [Finset.not_nonempty_iff_eq_empty] at hne
              subst hne
              norm_num at hs
            have q1 := Finset.sum_erase_add s m ha'
            have q2 := ha a ha'
            refine ⟨{a}, Finset.singleton_subset_iff.mpr ha', ?_, ?_⟩
            · simp only [Finset.sum_singleton]; linarith
            · simp only [Finset.sum_singleton]; exact hm a ha'
    refine ⟨s, hS, k1, k2, ?_⟩
    intro t w c e u v x y hx hy hc
    have h1 : ∑ i ∈ s, ∑ j ∈ t, (u i - v j) * w i j ≤ ∑ i ∈ s, ∑ j ∈ t, (c i j + e i j) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hc i hi j hj
    have h3 : ∑ j ∈ t, v j*∑ i ∈ s, w i j = ∑ i ∈ s, ∑ j ∈ t, v j * w i j := by
      simp only [Finset.mul_sum]; exact Finset.sum_comm
    have h4 : ∑ i ∈ s, (1-u i)*∑ j ∈ t, w i j = ∑ i ∈ s, ∑ j ∈ t, w i j - ∑ i ∈ s, ∑ j ∈ t, u i * w i j := by
      simp only [Finset.mul_sum, sub_mul, one_mul, Finset.sum_sub_distrib]
    have h5 : ∑ i ∈ s, ∑ j ∈ t, (u i - v j) * w i j = ∑ i ∈ s, ∑ j ∈ t, u i * w i j - ∑ i ∈ s, ∑ j ∈ t, v j * w i j := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    have h6 : ∑ i ∈ s, ∑ j ∈ t, (c i j + e i j) = ∑ i ∈ s, ∑ j ∈ t, c i j + ∑ i ∈ s, ∑ j ∈ t, e i j := by
      simp only [Finset.sum_add_distrib]
    linarith
