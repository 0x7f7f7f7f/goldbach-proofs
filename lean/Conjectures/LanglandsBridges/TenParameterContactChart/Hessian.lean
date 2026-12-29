import Conjectures.LanglandsBridges.TenParameterContactChart.WeightedChange
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC
variable {V J R : Type} [Fintype V] [Fintype J] [CommRing R]
variable {wt : V → ℕ} {H : MvPolynomial V R} {r t : ℕ}

theorem Hom.diff (hh : Hom wt H r t) (i : V) :
    Hom wt (pderiv i H) (wt i + r) t := by
  intro m hm
  rw [mem_support_iff,coeff_pderiv] at hm
  have h := hh (m + Finsupp.single i 1)
    (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  simp only [Finsupp.add_apply,Nat.add_mul,Finset.sum_add_distrib] at h
  simpa [Finsupp.single_apply,ite_mul,add_assoc] using h

omit [Fintype V] in
theorem constant_diff (i : V) (p : MvPolynomial V R) :
    constantCoeff (pderiv i p) = p.coeff (Finsupp.single i 1) := by
  simp [constantCoeff_eq,coeff_pderiv]

namespace Split

def hess (u : J → V) (p : MvPolynomial V R) : Matrix J J R :=
  Matrix.of fun i j => (pderiv (u i) p).coeff (Finsupp.single (u j) 1)

variable {u : J → V}

omit [Fintype V] [Fintype J] in
theorem hess_symm (u : J → V) (p : MvPolynomial V R) :
    (hess u p).transpose = hess u p := by
  ext i j
  simp only [hess,Matrix.transpose_apply,Matrix.of_apply,← constant_diff]
  rw [pderiv_comm]

omit [Fintype J] in
theorem hess_zero (u : J → V) (hh : Hom wt H 0 t) (i j : J)
    (hne : wt (u i) + wt (u j) ≠ t) : hess u H i j = 0 :=
  (hh.diff (u i)).coeff_zero (u j) (by omega)

variable [DecidableEq J]

theorem inv_zero {w : J → ℕ} {M : Matrix J J R}
    (h : ∀ i j, w i + w j ≠ t → M i j = 0) (hu : IsUnit M.det)
    (i j : J) (hne : w i + w j ≠ t) : M⁻¹ i j = 0 := by
  let D := Matrix.diagonal (fun k => if w k = w i then (1 : R) else 0)
  let E := Matrix.diagonal (fun k => if w k + w i = t then (1 : R) else 0)
  have hc : M * D = E * M := by
    ext a b
    dsimp only [D,E]
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases he : w a + w b = t
    · rw [mul_comm]
      by_cases heq : w b = w i
      · rw [ite_eq_left heq,ite_eq_left (show w a + w i = t by omega)]
      · rw [ite_eq_right heq,ite_eq_right (show w a + w i ≠ t by omega)]
    · rw [h a b he,zero_mul,mul_zero]
  have hd : D * M⁻¹ = M⁻¹ * E := by
    calc
      D * M⁻¹ = M⁻¹ * (M * D) * M⁻¹ := by rw [M.nonsing_inv_mul_cancel_left D hu]
      _ = M⁻¹ * E := by
        rw [hc,Matrix.mul_assoc,Matrix.mul_assoc,M.mul_nonsing_inv hu,Matrix.mul_one]
  have he := congrArg (fun N => N i j) hd
  dsimp only [D,E] at he
  rwa [Matrix.diagonal_mul,Matrix.mul_diagonal,ite_eq_left rfl,
    ite_eq_right (show w j + w i ≠ t by omega),one_mul,mul_zero] at he

def gradCoord (u : J → V) (H : MvPolynomial V R) (i : J) : MvPolynomial V R :=
  ∑ j, C ((hess u H)⁻¹ i j) * pderiv (u j) H

theorem grad_hom (hh : Hom wt H 0 t) (hu : IsUnit (hess u H).det) (i : J) :
    Hom wt (gradCoord u H i) 0 (wt (u i)) := by
  apply Hom.sum
  intro j _
  by_cases he : wt (u i) + wt (u j) = t
  · exact (Hom.C wt _ 0).trans ((hh.diff (u j)).adjust (by omega))
  · rw [inv_zero (w := wt ∘ u) (hess_zero u hh) hu i j he,map_zero,zero_mul]
    exact Hom.zero _ _ _

omit [Fintype V] in
theorem grad_coeff (hu : IsUnit (hess u H).det) (i k : J) :
    (gradCoord u H i).coeff (Finsupp.single (u k) 1) = (1 : Matrix J J R) i k := by
  unfold gradCoord
  simp only [coeff_sum,coeff_C_mul]
  exact congrArg (fun N => N i k) ((hess u H).nonsing_inv_mul hu)

omit [Fintype V] in
theorem grad_recover (hu : IsUnit (hess u H).det) (i : J) :
    ∑ j, C (hess u H i j) * gradCoord u H j = pderiv (u i) H := by
  simp only [gradCoord,Finset.mul_sum,← mul_assoc,← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,← map_sum,← Matrix.mul_apply,(hess u H).mul_nonsing_inv hu,
    Matrix.one_apply,apply_ite C,map_zero,map_one,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end Split
end TC
