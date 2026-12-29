import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Common
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Moving
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ProbeLaws

noncomputable section
open scoped Classical
open MvPowerSeries Matrix
namespace EMF

private theorem quad_by_mulVec {ι R : Type} [Fintype ι] [CommRing R]
    (B : Matrix ι ι R) (v : ι → R) : quad B v = v ⬝ᵥ B *ᵥ v := by
  simp only [quad, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem shift_quad {R : Type} [CommRing R] (h3 : (3 : R) = 0)
    {B : Matrix U U R} (hs : B.transpose = B) {a b : U → R} (hb : B *ᵥ b = -a)
    (w : R) (v : U → R) (t : R) :
    form B a w v t = quad B (fun i => v i + b i * t) + (w - quad B b) * t ^ 2 := by
  have hcross : b ⬝ᵥ B *ᵥ v = -(a ⬝ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, hb, neg_dotProduct]
  have he : (fun i => v i + b i * t) = v + t • b := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm t]
  change quad B v + (a ⬝ᵥ v) * t + w * t ^ 2 = _
  rw [he, quad_by_mulVec, quad_by_mulVec, quad_by_mulVec, mulVec_add, mulVec_smul]
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, hcross, hb, dotProduct_neg, dotProduct_comm v a]
  linear_combination (t * (a ⬝ᵥ v)) * h3

variable {K : Type} [Field K] {B : Matrix U U (O K)} {a b : U → O K}

private def lineXY (B : Matrix U U (O K)) : Matrix J J (O K) :=
  Matrix.of fun i j => onLine (B (.inl i) (.inr j))

private theorem lineXY_unit
    (hxy : ∀ i j : J, constantCoeff (B (.inl i) (.inr j)) = if i = j then -1 else 0) :
    IsUnit (lineXY B) := by
  have he : constantCoeff.mapMatrix (lineXY B) = -(1 : Matrix J J K) := by
    ext i j
    change constantCoeff (onLine (B (.inl i) (.inr j))) = _
    rw [cc_onLine, hxy, Matrix.neg_apply, Matrix.one_apply]
    split <;> simp
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, RingHom.map_det, he,
    Matrix.det_neg, Matrix.det_one, mul_one]
  exact (isUnit_one.neg).pow _

private theorem line_quad_zero (hb : B *ᵥ b = -a)
    (hxy : ∀ i j : J, constantCoeff (B (.inl i) (.inr j)) = if i = j then -1 else 0)
    (hxx : ∀ i j : J, onLine (B (.inl i) (.inl j)) = 0)
    (ha : ∀ i : J, onLine (a (.inl i)) = 0) :
    onLine (quad B b) = 0 := by
  have hy : (fun j : J => onLine (b (.inr j))) = 0 := by
    apply Matrix.mulVec_injective_of_isUnit (lineXY_unit hxy)
    rw [mulVec_zero]
    funext i
    have he := congrArg (onLineAlg K) (congrFun hb (.inl i))
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Pi.neg_apply, map_add, map_neg,
      map_sum, map_mul, onLineAlg_apply, hxx, ha, zero_mul, Finset.sum_const_zero,
      zero_add, neg_zero] at he
    exact he
  have hr (j : J) : onLine (b (.inr j)) = 0 := congrFun hy j
  rw [quad_by_mulVec, hb, ← onLineAlg_apply, dotProduct, Fintype.sum_sum_type]
  simp only [Pi.neg_apply, map_add, map_sum, map_mul, map_neg, onLineAlg_apply, hr, ha,
    neg_zero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]

theorem complete_square {K : Type} [Field K] [CharP K 3]
    (a : U → O K) (w : O K) {B : Matrix U U (O K)} (hs : B.transpose = B)
    (hu : IsUnit B.det)
    (hxy : ∀ i j : J, constantCoeff (B (.inl i) (.inr j)) = if i = j then -1 else 0)
    (hxx : ∀ i j : J, onLine (B (.inl i) (.inl j)) = 0)
    (ha : ∀ i : J, onLine (a (.inl i)) = 0) :
    ∃ (b : U → O K) (w' : O K), onLine w' = onLine w ∧ ∀ (v : U → O K) (t : O K),
      form B a w v t = quad B (fun i => v i + b i * t) + w' * t ^ 2 := by
  let b := B⁻¹ *ᵥ (-a)
  have hb : B *ᵥ b = -a := by
    simp only [b, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  refine ⟨b, w - quad B b, ?_, ?_⟩
  · rw [← onLineAlg_apply, map_sub, onLineAlg_apply, onLineAlg_apply,
      line_quad_zero hb hxy hxx ha, sub_zero]
  · have h3 : (3 : O K) = 0 := by
      have he := congrArg (C : K →+* O K) (CharP.cast_eq_zero K 3)
      rw [map_natCast, map_zero, Nat.cast_ofNat] at he
      exact he
    exact shift_quad h3 hs hb w

end EMF
