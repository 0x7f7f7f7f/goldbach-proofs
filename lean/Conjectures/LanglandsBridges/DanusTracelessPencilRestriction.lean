import Mathlib

theorem Conjectures.LanglandsBridges.DanusTracelessPencilRestriction : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharP k 3] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (A : Module.End k V) (x : V) (a : k),
      Module.finrank k V = 2 → x ≠ 0 →
      let B := A - (LinearMap.trace k V A / 2) • (1 : Module.End k V)
      LinearMap.trace k V B = 0 ∧
        (A x = a • x → (a - LinearMap.trace k V A / 2)^2 = -LinearMap.det B)) := by
  intro k V _ _ _ _ _ A x a hdim hx B
  have h2 : (2 : k) ≠ 0 := by
    have h : ¬ (3 : ℕ) ∣ 2 := by decide
    simpa using mt (CharP.cast_eq_zero_iff k 3 2).mp h
  have tr : LinearMap.trace k V B = 0 := by
    unfold B
    rw [map_sub, map_smul, LinearMap.trace_one, hdim, Nat.cast_ofNat,
      smul_eq_mul, div_mul_cancel₀ _ h2, sub_self]
  refine ⟨tr,?_⟩
  intro ha
  let u := a - LinearMap.trace k V A / 2
  have he : B.HasEigenvalue u := by
    rw [Module.End.hasEigenvalue_iff]
    have hmem : x ∈ B.eigenspace u := by
      rw [Module.End.mem_eigenspace_iff]
      simp [B,u,ha,sub_smul]
    intro eq
    rw [eq] at hmem
    exact hx (by simpa using hmem)
  have root := (Module.End.hasEigenvalue_iff_isRoot_charpoly B u).mp he
  let b := Module.finBasisOfFinrankEq k V hdim
  rw [← LinearMap.charpoly_toMatrix B b, Matrix.charpoly_fin_two,
    ← LinearMap.trace_eq_matrix_trace k b, tr, LinearMap.det_toMatrix,
    Polynomial.IsRoot.def] at root
  apply eq_neg_of_add_eq_zero_left
  simpa [u] using root
