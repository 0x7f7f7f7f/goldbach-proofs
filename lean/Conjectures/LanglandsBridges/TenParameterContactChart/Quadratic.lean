import Conjectures.LanglandsBridges.TenParameterContactChart.Expansion

noncomputable section
open scoped Classical
open Matrix
namespace TC.Split
variable {J S : Type} [Fintype J] [CommRing S]

theorem quad_add (A B : Matrix J J S) (z : J → S) :
    quad (A + B) z = quad A z + quad B z := by
  simp only [quad,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

theorem quad_sub (A B : Matrix J J S) (z : J → S) :
    quad (A - B) z = quad A z - quad B z := by
  simp only [quad,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem quad_scale (h : S) (A : Matrix J J S) (z : J → S) :
    quad (h • A) z = h * quad A z := by
  simp only [quad,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem quad_trans (A : Matrix J J S) (z : J → S) :
    quad Aᵀ z = quad A z := by
  unfold quad
  rw [Finset.sum_comm]
  simp only [Matrix.transpose_apply,mul_comm,mul_left_comm]

theorem quad_symm (h : S) (hh : h * 2 = 1) (A : Matrix J J S) (z : J → S) :
    quad (h • (A + Aᵀ)) z = quad A z := by
  rw [quad_scale,quad_add,quad_trans,← two_mul,← mul_assoc,hh,one_mul]

theorem quad_dot (A : Matrix J J S) (z : J → S) :
    quad A z = z ⬝ᵥ (A *ᵥ z) := by
  simp only [quad,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quad_congr (A L : Matrix J J S) (z : J → S) :
    quad A (L *ᵥ z) = quad (Lᵀ * (A * L)) z := by
  rw [quad_dot,quad_dot,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec z Lᵀ,
    Matrix.vecMul_transpose,Matrix.mulVec_mulVec]

variable [DecidableEq J]

theorem quadratic_correction (B K A : Matrix J J S) (h : S) (hh : h * 2 = 1)
    (hb : Bᵀ = B) (hk : B * K = 1) (z : J → S) :
    quad (h • B) (z + (K * A) *ᵥ z) =
      quad (h • B) z + quad (A + h • (Aᵀ * (K * A))) z := by
  have h1 : B * (K * A) = A := by rw [← Matrix.mul_assoc,hk,Matrix.one_mul]
  have h2 : (K * A)ᵀ * B = Aᵀ := by
    simpa only [Matrix.transpose_mul,hb] using congrArg Matrix.transpose h1
  have eq : (1 + K * A)ᵀ * (B * (1 + K * A)) =
      B + A + (Aᵀ + Aᵀ * (K * A)) := by
    rw [Matrix.transpose_add,Matrix.transpose_one,Matrix.add_mul,Matrix.one_mul,
      ← Matrix.mul_assoc,h2,Matrix.mul_add,Matrix.mul_one,h1,Matrix.mul_add,Matrix.mul_one]
  have ez : z + (K * A) *ᵥ z = (1 + K * A) *ᵥ z := by
    rw [Matrix.add_mulVec,Matrix.one_mulVec]
  rw [ez,quad_scale,quad_congr,eq]
  simp only [quad_add,quad_scale,quad_trans]
  linear_combination quad A z * hh

end TC.Split
