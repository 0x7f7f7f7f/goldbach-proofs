import Mathlib


open Polynomial WeierstrassCurve
private noncomputable def chordT {K : Type} [Field K] (V : WeierstrassCurve K) : Polynomial K :=
  C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X - C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)


set_option maxHeartbeats 400000 in
theorem Conjectures.MolsTen.TangentPolynomialSplitsVariableChange : (∀ (k : Type) [Field k] (W : WeierstrassCurve k) (c : WeierstrassCurve.VariableChange k), ((Polynomial.C (c • W).c₄ * Polynomial.X ^ 2 + Polynomial.C ((c • W).a₁ * (c • W).c₄) * Polynomial.X - Polynomial.C (54 * (c • W).b₆ - 3 * (c • W).b₂ * (c • W).b₄ + (c • W).a₂ * (c • W).c₄)).Splits ↔ (Polynomial.C W.c₄ * Polynomial.X ^ 2 + Polynomial.C (W.a₁ * W.c₄) * Polynomial.X - Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).Splits) ∧ ∀ (k' : Type) [Field k'] (i : k ≃+* k'), ((Polynomial.C (W.map (i : k →+* k')).c₄ * Polynomial.X ^ 2 + Polynomial.C ((W.map (i : k →+* k')).a₁ * (W.map (i : k →+* k')).c₄) * Polynomial.X - Polynomial.C (54 * (W.map (i : k →+* k')).b₆ - 3 * (W.map (i : k →+* k')).b₂ * (W.map (i : k →+* k')).b₄ + (W.map (i : k →+* k')).a₂ * (W.map (i : k →+* k')).c₄)).Splits ↔ (Polynomial.C W.c₄ * Polynomial.X ^ 2 + Polynomial.C (W.a₁ * W.c₄) * Polynomial.X - Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).Splits)) := by
  intro k _ W c
  constructor
  · change (chordT (c • W)).Splits ↔ (chordT W).Splits
    let v : kˣ := c.u⁻¹
    let g : Polynomial k := C (v : k) * X + C (-(v : k) * c.s)
    have dg : g.natDegree = 1 := Polynomial.natDegree_linear v.ne_zero
    have e : (chordT (c • W)).comp g = C ((v : k) ^ 6) * chordT W := by
      simp only [chordT, g, v, variableChange_c₄, variableChange_a₁, variableChange_a₂,
        variableChange_b₂, variableChange_b₄, variableChange_b₆]
      simp only [WeierstrassCurve.c₄, sub_comp, add_comp, mul_comp, pow_comp, X_comp,
        C_comp]
      simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat]
      ring
    rw [Polynomial.splits_iff_comp_splits_of_natDegree_eq_one dg, e]
    exact Polynomial.splits_mul_iff_right (Polynomial.C_ne_zero.mpr (pow_ne_zero 6 v.ne_zero)) (Polynomial.Splits.C _)
  · intro k' _ i
    change (chordT (W.map (i : k →+* k'))).Splits ↔ (chordT W).Splits
    have he : chordT (W.map (i : k →+* k')) = (chordT W).map (i : k →+* k') := by
      simp only [chordT, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
      simp only [WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂, map_add, map_mul, map_sub, map_ofNat, WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₆,
        WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄]
    rw [he]
    exact ⟨fun h => Polynomial.Splits.of_splits_map (i : k →+* k') h
      (fun a _ => ⟨i.symm a, i.apply_symm_apply a⟩), fun h => h.map (i : k →+* k')⟩
