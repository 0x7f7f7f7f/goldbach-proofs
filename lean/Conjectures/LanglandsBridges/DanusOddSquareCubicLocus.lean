import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.DanusOddSquareCubicLocus : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 3] (a b c d e f : k),
      let M : Matrix (Fin 3) (Fin 3) k := !![a,d,e; d,b,f; e,f,c]
      ((∀ i j, M.adjugate i j = 0) ↔
       ∃ (s : k) (v : Fin 3 → k), ∀ i j, M i j = s*v i*v j)) := by
  classical
  intro k _ _ a b c d e f M
  constructor
  · intro h
    have p := h 0 0
    have q := h 0 1
    have r := h 0 2
    have u := h 1 1
    have v := h 1 2
    have w := h 2 2
    simp [M, Matrix.adjugate_fin_three_of] at p q r u v w
    have key (i j l : Fin 3) : M i j * M l l = M i l * M j l := by
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [M] <;> first | ring1 | grind
    by_cases hx : ∃ i, M i i ≠ 0
    · obtain ⟨l,hl⟩ := hx
      refine ⟨(M l l)⁻¹,fun i => M i l,?_⟩
      intro i j
      change M i j = (M l l)⁻¹ * M i l * M j l
      rw [mul_assoc, ← key, mul_comm (M i j), inv_mul_cancel_left₀ hl]
    push Not at hx
    refine ⟨0,fun _ => 0,?_⟩
    intro i j
    have z := key i i j
    rw [hx i,zero_mul] at z
    have zz := (mul_eq_zero.mp z.symm).elim id id
    simp [zz]
  · rintro ⟨s,v,h⟩ i j
    rw [Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;> simp only [h] <;> simp <;> ring
