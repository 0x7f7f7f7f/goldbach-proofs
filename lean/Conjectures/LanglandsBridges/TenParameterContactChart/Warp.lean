import Mathlib.Tactic.Abel
import Conjectures.LanglandsBridges.TenParameterContactChart.Filtered
import Conjectures.LanglandsBridges.TenParameterContactChart.Quadratic
import Conjectures.LanglandsBridges.TenParameterContactChart.DualProbe

noncomputable section
open scoped Classical
open MvPolynomial Matrix

namespace TC.Split
variable {V J R : Type} [CommRing R] [Fintype V] [Fintype J]
variable {wt : V → ℕ} {w : J → ℕ} {t : ℕ}
variable {N A : Matrix J J (MvPolynomial V R)} {K : Matrix J J R}
variable {z : J → MvPolynomial V R}

theorem StrictGrade.hom_warp (ha : StrictGrade wt w t A)
    (hk : ∀ i j, w i + w j ≠ t → K i j = 0) (hz : ∀ j, Hom wt (z j) 0 (w j)) (i : J) :
    Hom wt (((K.map C * A) *ᵥ z) i) 0 (w i) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.map_apply,Finset.sum_mul]
  apply Hom.sum
  intro k _
  apply Hom.sum
  intro j _
  by_cases he : w i + w j = t
  · exact (((Hom.C wt _ _).trans (ha.deg j k)).mul (hz k)).adjust (by omega)
  rw [hk i j he,map_zero,zero_mul,zero_mul]
  exact Hom.zero _ _ _

theorem StrictGrade.linear_warp (ha : StrictGrade wt w t A)
    (K : Matrix J J R) (hz : ∀ j, constantCoeff (z j) = 0) (i : J) (l : V) :
    (((K.map C * A) *ᵥ z) i).coeff (Finsupp.single l 1) = 0 := by
  simp only [Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.map_apply,Finset.sum_mul,
    coeff_sum]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro j _
  have h : constantCoeff (A j k) = 0 := by
    by_cases he : w j + w k = t
    · rw [ha.vanish j k he.ge,map_zero]
    exact (ha.deg j k).constant_zero he
  rw [coeff_single_mul,map_mul,h,hz,mul_zero,zero_mul,mul_zero,add_zero]

variable [DecidableEq J]

theorem move_matrix (hw : ∀ i, 0 < wt i) (hN : grade wt w t N)
    (B : Matrix J J R) (hB : Bᵀ = B) (hu : IsUnit B.det)
    (hk : ∀ i j, w i + w j ≠ t → B i j = 0)
    (he : ∀ i j, B i j = constantCoeff (N i j) + constantCoeff (N j i))
    (r : R) (hr : r * 2 = 1) (hz : ∀ j, Hom wt (z j) 0 (w j))
    (h0 : ∀ j, constantCoeff (z j) = 0) :
    ∃ U : J → MvPolynomial V R,
      (∀ j, Hom wt (U j) 0 (w j)) ∧
      (∀ j l, (U j).coeff (Finsupp.single l 1) = (z j).coeff (Finsupp.single l 1)) ∧
      quad N z = quad ((r • B).map C) U := by
  let b : Matrix J J (MvPolynomial V R) := B.map C
  let k : Matrix J J (MvPolynomial V R) := B⁻¹.map C
  let n : Matrix J J (MvPolynomial V R) := (N.map constantCoeff).map C
  let h : MvPolynomial V R := C r
  have hh : h * 2 = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (C (σ := V)) hr
  have hb : bᵀ = b := by
    change Bᵀ.map C = B.map C
    rw [hB]
  have hbk : b * k = 1 := by
    unfold b k
    rw [← Matrix.map_mul,B.mul_nonsing_inv hu,Matrix.map_one _ (map_zero C) (map_one C)]
  have hn : b = n + nᵀ := by
    ext i j
    simp only [b,n,Matrix.transpose_apply,Matrix.add_apply,Matrix.map_apply,he i j,map_add]
  have hmap : (r • B).map C = h • b := by
    ext i j
    simp only [b,h,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
  have hk' := inv_zero hk hu
  obtain ⟨A,ha,hA⟩ := filtered_solve (strip_constant hw hN) r hk'
  refine ⟨z + (k * A) *ᵥ z,fun i => (hz i).add (ha.hom_warp hk' hz i),?_,?_⟩
  · intro j l
    rw [Pi.add_apply,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ha.linear_warp B⁻¹ h0 j l,add_zero]
  rw [hmap,quadratic_correction b k A h hh hb hbk]
  change A + h • (Aᵀ * (k * A)) = N - n at hA
  rw [hA,hn,quad_symm h hh,quad_sub]
  abel

end TC.Split
