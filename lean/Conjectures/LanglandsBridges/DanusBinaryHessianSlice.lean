import Mathlib

open Polynomial

set_option maxHeartbeats 850000 in
theorem Conjectures.LanglandsBridges.DanusBinaryHessianSlice : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [CharZero k] [Fintype I] (a b c d : k) (L : I → k × k),
      (¬ ∃ m u v : k, a = m*u^3 ∧ b = m*u^2*v ∧ c = m*u*v^2 ∧ d = m*v^3) →
      (∀ i, L i ≠ 0) →
      ∃ t : k, (a+b*t)*(c+d*t) - (b+c*t)^2 ≠ 0 ∧
        (∀ i, (L i).1 + (L i).2*t ≠ 0)) := by
  classical
  intro k I _ _ _ a b c d L h hl
  let P : k[X] := (C a + C b * X) * (C c + C d * X) - (C b + C c * X)^2
  let Q (i : I) : k[X] := C (L i).1 + C (L i).2 * X
  have hp : P ≠ 0 := by
    intro e
    have ev (t : k) : (a+b*t)*(c+d*t) - (b+c*t)^2 = 0 := by
      simpa [P] using congrArg (eval t) e
    have h₀ : a*c = b^2 := by linear_combination ev 0
    have h₁ : a*d = b*c := by
      apply mul_left_cancel₀ (by norm_num : (2:k) ≠ 0)
      linear_combination ev 1 - ev (-1)
    have h₂ : b*d = c^2 := by
      apply mul_left_cancel₀ (by norm_num : (2:k) ≠ 0)
      linear_combination ev 1 + ev (-1) - 2 * ev 0
    apply h
    by_cases ha : a = 0
    · have hb : b = 0 := by simpa [ha,pow_two] using h₀.symm
      have hc : c = 0 := by simpa [hb,pow_two] using h₂.symm
      exact ⟨d,0,1,by simp [ha,hb,hc]⟩
    refine ⟨a,1,b/a,by ring,by field_simp,?_,?_⟩
    · field_simp
      linear_combination h₀
    · field_simp
      linear_combination a*h₁ + b*h₀
  have hq (i : I) : Q i ≠ 0 := by
    intro e
    have u : (L i).1 = 0 := by simpa [Q] using congrArg (eval 0) e
    have v : (L i).2 = 0 := by simpa [Q,u] using congrArg (eval 1) e
    exact hl i (Prod.ext u v)
  have ne : P * (∏ i, Q i) ≠ 0 := mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr (fun i _ => hq i))
  by_contra! hn
  apply ne
  apply Polynomial.funext
  intro t
  rw [eval_mul,eval_zero]
  by_cases he : eval t P = 0
  · rw [he,zero_mul]
  obtain ⟨i,hi⟩ := hn t (by simpa [P] using he)
  rw [eval_prod,Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [Q] using hi),mul_zero]
