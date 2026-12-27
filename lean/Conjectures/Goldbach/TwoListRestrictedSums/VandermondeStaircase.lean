import Conjectures.Goldbach.TwoListRestrictedSums.WeightedSelection
import Mathlib.LinearAlgebra.Vandermonde

/-!
奇次幂的范德蒙德行列式。两端的幂次互补保证偶次幂的中心系数非零，
再把最后一个行列式展开，用换元将所有阶梯项化为一个。
-/

open Finset Matrix MvPolynomial TwoListRestrictedSumsWeightedSelection
noncomputable section
namespace TwoListRestrictedSumsVandermondeStaircase

variable {n : ℕ} {F : Type} [Field F]

def delta (F : Type) [Field F] (n : ℕ) : MvPolynomial (Fin n) F :=
  (vandermonde X).det

def reverseDet (F : Type) [Field F] (n : ℕ) : MvPolynomial (Fin n) F :=
  ((vandermonde X).submatrix id Fin.revPerm).det

def unitCost (n : ℕ) : Fin n →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single i (n-1)

def stair (m : ℕ) (σ : Equiv.Perm (Fin n)) : Fin n →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (σ i) (m*(n-1)+i.val)

def extra (σ : Equiv.Perm (Fin n)) : Fin n →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (σ i) (Fin.revPerm i).val

theorem combined (m : ℕ) (σ : Equiv.Perm (Fin n)) :
    stair m σ + extra σ = (m+1) • unitCost n := by
  unfold stair extra unitCost
  rw [← sum_add_distrib,← Equiv.sum_comp σ (fun i => Finsupp.single i (n-1)),Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finsupp.single_add,Finsupp.smul_single,smul_eq_mul,Fin.revPerm_apply,Fin.val_rev,add_mul]
  congr 1
  omega

theorem stair_id (m : ℕ) (i : Fin n) :
    stair m (Equiv.refl _) i = m*(n-1)+i.val := by
  simp only [stair,Finsupp.finsetSum_apply,Finsupp.single_apply,Equiv.refl_apply]
  simp

theorem dual (F : Type) [Field F] (n : ℕ) :
    Mirror (unitCost n) (delta F n) (reverseDet F n) := by
  unfold unitCost delta reverseDet
  apply Mirror.det
  intro i j
  simp only [submatrix_apply,id_eq,vandermonde_apply,X_pow_eq_monomial]
  have he : Finsupp.single i j.val + Finsupp.single i (Fin.revPerm j).val =
      Finsupp.single i (n-1) := by
    rw [← Finsupp.single_add,Fin.revPerm_apply,Fin.val_rev]
    congr 1
    omega
  rw [← he]
  exact Mirror.single _ _ _

theorem powers (F : Type) [Field F] (n k : ℕ) :
    Mirror (k • unitCost n) (delta F n ^ k) (reverseDet F n ^ k) := by
  have h := Mirror.prod (range k) (fun _ => unitCost n)
    (fun _ => delta F n) (fun _ => reverseDet F n) (fun _ _ => dual F n)
  simpa only [sum_const,card_range,prod_const] using h

theorem main_term (n m : ℕ) :
    (delta ℚ n ^ (2*m+1) * reverseDet ℚ n).coeff ((m+1) • unitCost n) ≠ 0 := by
  have hd : delta ℚ n ≠ 0 := det_vandermonde_ne_zero_iff.mpr X_injective
  have h := TwoListRestrictedSumsReciprocalSelection.Dual.coeff_pos (powers ℚ n (m+1)) (fun _ => one_pos)
    (pow_ne_zero (m+1) hd)
  let c : ℚ := ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℚ)
  have he : reverseDet ℚ n = C c * delta ℚ n := by
    dsimp only [reverseDet,c,delta]
    rw [det_permute',map_intCast]
  have hf : delta ℚ n ^ (m+1) * reverseDet ℚ n ^ (m+1) =
      C (c^m) * (delta ℚ n ^ (2*m+1) * reverseDet ℚ n) := by
    rw [pow_succ (reverseDet ℚ n),he,mul_pow,map_pow,show 2*m+1=m+1+m by omega,
      pow_add (delta ℚ n) (m+1)]
    ring
  rw [hf,coeff_C_mul] at h
  exact right_ne_zero_of_mul h.ne'

theorem permute (σ : Equiv.Perm (Fin n)) :
    rename σ (delta F n) = C ((Equiv.Perm.sign σ : ℤ) : F) * delta F n := by
  let φ := (rename (R := F) σ).toRingHom
  have he : φ.mapMatrix (vandermonde X) = (vandermonde X).submatrix σ id := by
    ext i j
    simp [φ,RingHom.mapMatrix,vandermonde_apply]
  change φ _ = _
  unfold delta
  rw [RingHom.map_det,he,det_permute,map_intCast]

theorem vanish_all (m d : ℕ)
    (h : (delta F n ^ d).coeff (stair m (Equiv.refl _)) = 0)
    (σ : Equiv.Perm (Fin n)) : (delta F n ^ d).coeff (stair m σ) = 0 := by
  have he : Finsupp.mapDomain σ.symm (stair m σ) = stair m (Equiv.refl _) := by
    simp only [stair,Finsupp.mapDomain_finsetSum,Finsupp.mapDomain_single,
      Equiv.symm_apply_apply,Equiv.refl_apply]
  rw [← coeff_rename_mapDomain _ σ.symm.injective,he,map_pow,permute,mul_pow,← map_pow,
    coeff_C_mul,h,mul_zero]

theorem staircase_rat (n m : ℕ) :
    (delta ℚ n ^ (2*m+1)).coeff (stair m (Equiv.refl _)) ≠ 0 := by
  intro hz
  apply main_term n m
  unfold reverseDet
  rw [Matrix.det_apply',mul_sum,coeff_sum]
  apply sum_eq_zero
  intro σ _
  have hp : (∏ i : Fin n, (((vandermonde X).submatrix id Fin.revPerm)
        (σ i) i : MvPolynomial (Fin n) ℚ)) = monomial (extra σ) 1 := by
    simp only [extra,monomial_sum_one,submatrix_apply,id_eq,vandermonde_apply,X_pow_eq_monomial]
  rw [hp,mul_left_comm,← combined m σ,
    show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℚ) =
      C ((Equiv.Perm.sign σ : ℤ) : ℚ) by rw [map_intCast],
    coeff_C_mul,coeff_mul_monomial,vanish_all m _ hz σ,zero_mul,mul_zero]

/-- 不需要展开全体排列，也不需要知道系数的绝对值。 -/
theorem staircase [CharZero F] (n m : ℕ) :
    (delta F n ^ (2*m+1)).coeff (stair m (Equiv.refl _)) ≠ 0 := by
  let φ := Rat.castHom F
  have hd : MvPolynomial.map φ (delta ℚ n) = delta F n := by
    simp [delta,det_vandermonde]
  rw [← hd,← map_pow,coeff_map]
  exact (map_ne_zero_iff φ φ.injective).mpr (staircase_rat _ _)

end TwoListRestrictedSumsVandermondeStaircase
