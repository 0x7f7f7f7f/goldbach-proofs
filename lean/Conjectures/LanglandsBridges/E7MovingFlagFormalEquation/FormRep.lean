import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Common
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Coords

noncomputable section
open scoped Classical Pointwise
namespace EMF

variable {R ι : Type} [CommRing R] [Fintype ι]

private theorem quad_on_unit (B : Matrix ι ι R) (i : ι) :
    quad B (Pi.single i 1) = B i i := by
  simp [quad, Pi.single_apply, mul_ite]

private theorem quad_on_pair (B : Matrix ι ι R) (i j : ι) :
    quad B (Pi.single i 1 + Pi.single j 1) = B i i + B j i + B i j + B j j := by
  simp [quad, Pi.single_apply, mul_add, mul_ite, Finset.sum_add_distrib]
  ring

theorem quad_symm_ext {K ι : Type} [Field K] [CharP K 3] [Fintype ι]
    {B C : Matrix ι ι K} (hb : B.transpose = B) (hc : C.transpose = C)
    (h : ∀ x, quad B x = quad C x) : B = C := by
  have htwo : (2 : K) ≠ 0 := by
    rw [Ne, ← Nat.cast_ofNat, CharP.cast_eq_zero_iff K 3]
    decide
  have diag (i : ι) : B i i = C i i := by
    simpa only [quad_on_unit] using h (Pi.single i 1)
  apply Matrix.ext
  intro i j
  have he := h (Pi.single i 1 + Pi.single j 1)
  rw [quad_on_pair, quad_on_pair, Matrix.IsSymm.apply hb i j, Matrix.IsSymm.apply hc i j,
    diag i, diag j] at he
  apply mul_left_cancel₀ htwo
  linear_combination he

private def HasForm (u : U → R) (t f : R) : Prop :=
  ∃ (B : Matrix U U R) (a : U → R) (d : R), B.transpose = B ∧ f = form B a d u t

variable {u : U → R} {t f g : R}

private theorem HasForm.add (hf : HasForm u t f) (hg : HasForm u t g) :
    HasForm u t (f + g) := by
  obtain ⟨B, a, d, hb, rfl⟩ := hf
  obtain ⟨C, c, e, hc, rfl⟩ := hg
  refine ⟨B + C, a + c, d + e, by rw [Matrix.transpose_add, hb, hc], ?_⟩
  simp only [form, quad, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  abel

private theorem HasForm.mul (hf : HasForm u t f) (z : R) : HasForm u t (z * f) := by
  obtain ⟨B, a, d, hb, rfl⟩ := hf
  refine ⟨z • B, z • a, z * d, by rw [Matrix.transpose_smul, hb], ?_⟩
  simp only [form, quad, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]

private theorem unit_form (u : U → R) (i j : U) (z : R) :
    quad (Matrix.single i j z) u = z * u i * u j := by
  simp [quad, Matrix.single_apply, ite_mul, ite_and]

private theorem pair_form (h3 : (3 : R) = 0) (u : U → R) (t : R) (i j : U) :
    HasForm u t (u i * u j) := by
  refine ⟨Matrix.single i j (-1) + Matrix.single j i (-1), 0, 0, ?_, ?_⟩
  · rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single, add_comm]
  · have hsum (B C : Matrix U U R) : quad (B + C) u = quad B u + quad C u := by
      simp only [quad, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [form, hsum, unit_form, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    linear_combination (u i * u j) * h3

private theorem cross_form (u : U → R) (t : R) (i : U) : HasForm u t (u i * t) := by
  refine ⟨0, Pi.single i 1, 0, by simp, ?_⟩
  simp [form, quad, Pi.single_apply, ite_mul]

private theorem span_square_form (h3 : (3 : R) = 0)
    (hf : f ∈ (Ideal.span (Set.range u ∪ {t})) ^ 2) : HasForm u t f := by
  rw [pow_two, Ideal.span_mul_span] at hf
  refine Submodule.span_induction (p := fun z _ => HasForm u t z) ?_ ?_ ?_ ?_ hf
  · intro z hz
    obtain ⟨v, hv, w, hw, rfl⟩ := Set.mem_mul.mp hz
    rcases hv with ⟨i, rfl⟩ | (hv : v = t) <;> rcases hw with ⟨j, rfl⟩ | (hw : w = t)
    · exact pair_form h3 u t i j
    · rw [hw]
      exact cross_form u t i
    · rw [hv, mul_comm]
      exact cross_form u t j
    · rw [hv, hw]
      exact ⟨0, 0, 1, by simp, by simp [form, quad, pow_two]⟩
  · exact ⟨0, 0, 0, by simp, by simp [form, quad]⟩
  · exact fun _ _ _ _ h k => h.add k
  · exact fun z _ _ h => h.mul z

theorem form_rep {K : Type} [Field K] [CharP K 3] {x f : O K}
    (hf : f ∈ axisIdeal x ^ 2) :
    ∃ (B : Matrix U U (O K)) (a : U → O K) (d : O K),
      B.transpose = B ∧ f = form B a d uvar x := by
  have h3 : (3 : O K) = 0 := by
    have he := congrArg (MvPowerSeries.C (σ := P)) (CharP.cast_eq_zero K 3)
    rw [map_natCast, map_zero, Nat.cast_ofNat] at he
    exact he
  exact span_square_form h3 hf

end EMF
