import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Danus, Langlands_function_fields_fact_graph, 5da4e9adbbd16c13, L67. Direct row elimination. -/


theorem Conjectures.LanglandsBridges.DanusHeightSixIncidence : (by
  classical
  exact
    ∀ (k : Type) [Field k],
      let M : Matrix (Fin 7) (Fin 7) k :=
       !![1,0,1,0,0,0,0; 1,1,0,1,0,0,0; 0,1,0,0,1,0,0;
          0,0,1,1,0,0,0; 0,0,0,1,1,1,0; 0,0,0,0,1,0,1; 0,0,0,0,0,1,1]
      let v : Fin 7 → k := ![1,-2,-1,1,2,2,-2]
      (∀ x : Fin 7 → k, (M.mulVec x = 0 ↔ ((5 : k)*x 0 = 0 ∧ x = x 0 • v))) ∧
      (Function.Injective M.mulVec ↔ (5 : k) ≠ 0)) := by
  intro k _ M v
  have ker (x : Fin 7 → k) : M.mulVec x = 0 ↔ ((5 : k)*x 0 = 0 ∧ x = x 0 • v) := by
    constructor
    · intro h
      simp [M, funext_iff, Fin.forall_fin_succ, dotProduct, Fin.sum_univ_succ] at h
      obtain ⟨a,b,c,d,e,f,g⟩ := h
      have h3 : x 3 = x 0 := by linear_combination d - a
      have h1 : x 1 = -2*x 0 := by linear_combination b - h3
      have h4 : x 4 = 2*x 0 := by linear_combination c - h1
      have h6 : x 6 = -2*x 0 := by linear_combination f - h4
      have h5 : x 5 = 2*x 0 := by linear_combination g - h6
      refine ⟨by linear_combination e - h3 - h4 - h5, ?_⟩
      have h2 : x 2 = -(x 0) := by linear_combination a
      simp [v, funext_iff, Fin.forall_fin_succ, h1, h2, h3, h4, h5, h6, mul_comm]
    · rintro ⟨h,hx⟩
      rw [hx]
      simp [M, v, funext_iff, Fin.forall_fin_succ]
      repeat' first | constructor | ring1 | linear_combination h
  refine ⟨ker, ?_, ?_⟩
  · intro hinj h
    have hv : M.mulVec v = 0 := (ker v).2 (by simp [v,h])
    have he := congrFun (hinj (hv.trans (Matrix.mulVec_zero M).symm)) 0
    simp [v] at he
  · intro h x y hxy
    obtain ⟨ha,hb⟩ := (ker (x-y)).1 (by rw [Matrix.mulVec_sub, hxy, sub_self])
    rw [(mul_eq_zero.mp ha).resolve_left h, zero_smul] at hb
    exact sub_eq_zero.mp hb
