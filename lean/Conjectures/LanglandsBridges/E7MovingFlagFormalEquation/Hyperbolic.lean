import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Gram
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.FormRep

noncomputable section
open scoped Classical
open MvPowerSeries Matrix
namespace EMF

variable {R K : Type} [CommRing R] [Field K]

-- In characteristic three, the squares of x + y and c times x − y sum to xy when c² = −1.
private def splitDiag (c : R) : Matrix U U R :=
  Matrix.fromBlocks (1 : Matrix J J R) 1 (c • 1) ((-c) • 1)

private theorem splitDiag_map (f : R →+* K) (c : R) :
    (splitDiag c).map f = splitDiag (f c) := by
  unfold splitDiag
  rw [Matrix.fromBlocks_map, Matrix.map_smul' f _ _ (map_mul f),
    Matrix.map_smul' f _ _ (map_mul f), Matrix.map_one f (map_zero f) (map_one f), map_neg]

private theorem splitDiag_unit {c : R} (hc : c ^ 2 = -1) (h3 : (3 : R) = 0) :
    IsUnit (splitDiag c).det := by
  have hu : IsUnit c := IsUnit.of_mul_eq_one (-c) (by rw [mul_neg, ← sq, hc, neg_neg])
  have he : -c - c = c := by linear_combination -c * h3
  let : Invertible (1 : Matrix J J R) := invertibleOne
  unfold splitDiag
  rw [Matrix.det_fromBlocks₁₁, invOf_one, Matrix.det_one, one_mul, mul_one, mul_one,
    ← sub_smul, he, Matrix.det_smul, Matrix.det_one, mul_one]
  exact hu.pow _

private theorem splitDiag_dot {c : R} (hc : c ^ 2 = -1) (h3 : (3 : R) = 0)
    (v : U → R) :
    dotProduct ((splitDiag c).mulVec v) ((splitDiag c).mulVec v) = mixed v := by
  unfold splitDiag dotProduct mixed
  rw [Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.one_mulVec, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let x := v (.inl i)
  let y := v (.inr i)
  change (x + y) * (x + y) + (c * x + -c * y) * (c * x + -c * y) = x * y
  linear_combination (x - y) ^ 2 * hc + x * y * h3

private theorem quad_dot (B : Matrix U U R) (v : U → R) :
    quad B v = dotProduct v (B.mulVec v) := by
  unfold quad Matrix.mulVec
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

private theorem quad_gram (D : Matrix U U R) (v : U → R) :
    quad (D.transpose * D) v = dotProduct (D.mulVec v) (D.mulVec v) := by
  rw [quad_dot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

-- Apply a congruence to make the residue the identity and then undo the change of basis.
private theorem lift_gram [IsAlgClosed K] [CharP K 3]
    {B : Matrix U U (O K)} (hs : B.transpose = B)
    (N : Matrix U U (O K)) (hN : IsUnit N.det)
    (he : B.map constantCoeff = (N.transpose * N).map constantCoeff) :
    ∃ A : Matrix U U (O K), IsUnit A.det ∧ A.transpose * A = B := by
  have hc : N⁻¹.transpose * (N.transpose * N) * N⁻¹ = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv N hN,
      Matrix.transpose_one, one_mul, Matrix.mul_nonsing_inv N hN]
  have hres : (N⁻¹.transpose * B * N⁻¹).map constantCoeff = 1 := by
    rw [Matrix.map_mul, Matrix.map_mul, he, ← Matrix.map_mul, ← Matrix.map_mul, hc,
      Matrix.map_one constantCoeff (map_zero _) (map_one _)]
  have hsym : (N⁻¹.transpose * B * N⁻¹).transpose = N⁻¹.transpose * B * N⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs,
      Matrix.mul_assoc]
  obtain ⟨H, hHc, hH⟩ := gram _ hsym hres
  have hHu : IsUnit H.det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det]
    change IsUnit (H.map constantCoeff).det
    rw [hHc, Matrix.det_one]
    exact isUnit_one
  refine ⟨H * N, by rw [Matrix.det_mul]; exact hHu.mul hN, ?_⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ H, hH,
    Matrix.mul_assoc _ _ N, Matrix.nonsing_inv_mul N hN, mul_one, ← Matrix.mul_assoc,
    ← Matrix.transpose_mul, Matrix.nonsing_inv_mul N hN, Matrix.transpose_one, one_mul]

-- Lift the given split presentation of the quadratic form at the origin.
theorem hyperbolic [IsAlgClosed K] [CharP K 3]
    {B : Matrix U U (O K)} (hs : B.transpose = B)
    (hp : ∃ M : Matrix U U K, IsUnit M.det ∧ ∀ v : U → K,
      quad (B.map constantCoeff) v = mixed (M.mulVec v)) :
    IsUnit B.det ∧ ∃ M : Matrix U U (O K), IsUnit M.det ∧
      ∀ v : U → O K, quad B v = mixed (M.mulVec v) := by
  obtain ⟨M, hu, hm⟩ := hp
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hc' : (C c : O K) ^ 2 = -1 := by rw [← map_pow, hc, map_neg, map_one]
  have h3' : (3 : O K) = 0 := by simpa [map_ofNat] using congrArg (C (σ := P)) h3
  let D := splitDiag (C c : O K)
  have hD : IsUnit D.det := splitDiag_unit hc' h3'
  have hDc : D.map constantCoeff = splitDiag c := by
    unfold D
    rw [splitDiag_map, constantCoeff_C]
  let N := D * M.map C
  have hN : IsUnit N.det := by
    unfold N
    rw [Matrix.det_mul]
    have h := hu.map (C (σ := P))
    rw [RingHom.map_det] at h
    exact hD.mul h
  have hNc : N.map constantCoeff = splitDiag c * M := by
    have hM : (M.map (C (σ := P))).map constantCoeff = M :=
      Matrix.ext fun i j => constantCoeff_C (σ := P) (M i j)
    unfold N
    rw [Matrix.map_mul, hDc, hM]
  have he : B.map constantCoeff = (N.transpose * N).map constantCoeff := by
    rw [Matrix.map_mul, Matrix.transpose_map, hNc]
    refine quad_symm_ext (by rw [← Matrix.transpose_map, hs])
      (by rw [Matrix.transpose_mul, Matrix.transpose_transpose]) fun v => ?_
    rw [hm v, quad_gram, ← Matrix.mulVec_mulVec, splitDiag_dot hc h3]
  obtain ⟨A, hAu, hA⟩ := lift_gram hs N hN he
  refine ⟨?_, D⁻¹ * A, ?_, fun v => ?_⟩
  · rw [← hA, Matrix.det_mul, Matrix.det_transpose]
    exact hAu.mul hAu
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact hD.ringInverse.mul hAu
  · rw [← hA, quad_gram, ← splitDiag_dot hc' h3', Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv D hD, one_mul]

end EMF
