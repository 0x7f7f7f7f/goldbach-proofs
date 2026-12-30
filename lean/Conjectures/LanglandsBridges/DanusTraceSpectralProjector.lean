import Mathlib

theorem Conjectures.LanglandsBridges.DanusTraceSpectralProjector : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [Finite I]
      (A : Module.End k V) (v : I → V) (c : I → k),
      Submodule.span k (Set.range v) = ⊤ →
      (∀ i, A (v i) = c i • v i) →
      ∃ p : Polynomial k, p.eval 0 = 0 ∧ (∀ i, c i ≠ 0 → p.eval (c i) = 1) ∧
        let e := Polynomial.aeval A p
        e * e = e ∧ LinearMap.range e = LinearMap.range A ∧ LinearMap.ker e = LinearMap.ker A) := by
  classical
  intro k V I _ _ _ _ A v c span eig
  let _ := Fintype.ofFinite I
  let S := Finset.univ.filter fun i => c i ≠ 0
  let f (i : I) : Polynomial k := 1 - Polynomial.C (c i)⁻¹ * Polynomial.X
  let p : Polynomial k := 1 - ∏ i ∈ S, f i
  have h0 : p.eval 0 = 0 := by simp [p, Polynomial.eval_prod, f]
  have hi (i : I) (h : c i ≠ 0) : p.eval (c i) = 1 := by
    have mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hz : ∏ j ∈ S, (f j).eval (c i) = 0 := by
      apply Finset.prod_eq_zero mem
      simp [f,h]
    unfold p
    rw [Polynomial.eval_sub, Polynomial.eval_prod, hz, Polynomial.eval_one, sub_zero]
  refine ⟨p, h0, hi, ?_⟩
  let e : Module.End k V := Polynomial.aeval A p
  have he (i : I) : e (v i) = p.eval (c i) • v i :=
    Module.End.aeval_apply_of_mem_apply_eq_smul (eig i)
  have absorb : e * A = A := by
    apply LinearMap.ext_on_range span
    intro i
    rw [mul_apply_eq_comp, eig i, map_smul, he]
    by_cases h : c i = 0
    · simp [h]
    · rw [hi i h, one_smul]
  have other : A * e = A := by
    apply LinearMap.ext_on_range span
    intro i
    rw [mul_apply_eq_comp, he, map_smul, eig i]
    by_cases h : c i = 0
    · simp [h]
    · rw [hi i h, one_smul]
  obtain ⟨b, hb⟩ := Polynomial.X_dvd_iff.mpr
    (show p.coeff 0 = 0 by rw [Polynomial.coeff_zero_eq_eval_zero, h0])
  let B := Polynomial.aeval A b
  have left : e = A * B := by
    unfold e B
    rw [hb, map_mul, Polynomial.aeval_X]
  have right : e = B * A := by
    unfold e B
    rw [hb, mul_comm Polynomial.X, map_mul, Polynomial.aeval_X]
  change e * e = e ∧ LinearMap.range e = LinearMap.range A ∧ LinearMap.ker e = LinearMap.ker A
  refine ⟨?_, ?_, ?_⟩
  · calc
      e * e = e * (A * B) := congrArg (e * ·) left
      _ = e := by rw [← mul_assoc, absorb, ← left]
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨B x, by rw [left, mul_apply_eq_comp]⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨A x, LinearMap.congr_fun absorb x⟩
  · ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hx
      have h : A (e x) = A x := LinearMap.congr_fun other x
      rw [← h, hx, map_zero]
    · intro hx
      rw [right, mul_apply_eq_comp, hx, map_zero]
