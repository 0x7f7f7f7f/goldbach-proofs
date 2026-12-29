import Conjectures.LanglandsBridges.TenParameterContactChart.DerivedTerms

/-! The tail Hessian is nondegenerate over any ring in which 2 is a unit.
    The sparse integer rows below encode twice the inverse. -/
noncomputable section
namespace TC.Calc
open MvPolynomial (pderiv)
namespace Tail

def rows : Fin 55 → List (ℤ × Fin 55) := ![
  [(2,54)],
  [(-1,1),(-1,27),(-1,28)],
  [(-2,53)],
  [(2,52)],
  [(-2,51)],
  [(2,50)],
  [(-2,49)],
  [(-2,47),(-2,48)],
  [(2,47)],
  [(-2,46)],
  [(2,45),(2,46)],
  [(2,43),(-2,44)],
  [(2,44)],
  [(-2,42)],
  [(2,41)],
  [(2,38),(2,39),(2,40)],
  [(-2,38),(-2,39)],
  [(2,38)],
  [(-2,37)],
  [(2,36),(2,37)],
  [(2,35),(2,36),(2,37)],
  [(-2,34)],
  [(-2,33),(-2,34)],
  [(2,32),(-2,33),(-2,34)],
  [(2,31)],
  [(2,29),(2,30),(-2,31)],
  [(2,29)],
  [(-1,1),(-1,27),(1,28)],
  [(-1,1),(1,27),(-1,28)],
  [(2,25),(2,26)],
  [(2,25)],
  [(2,24),(-2,25)],
  [(2,23)],
  [(-2,22),(-2,23)],
  [(-2,21),(-2,22),(-2,23)],
  [(2,20)],
  [(2,19),(2,20)],
  [(-2,18),(2,19),(2,20)],
  [(2,15),(-2,16),(2,17)],
  [(2,15),(-2,16)],
  [(2,15)],
  [(2,14)],
  [(-2,13)],
  [(2,11)],
  [(-2,11),(2,12)],
  [(2,10)],
  [(-2,9),(2,10)],
  [(-2,7),(2,8)],
  [(-2,7)],
  [(-2,6)],
  [(2,5)],
  [(-2,4)],
  [(2,3)],
  [(-2,2)],
  [(2,0)]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
private theorem left_check : ∀ i j : Fin 55,
    ((rows i).map fun p => p.1 * coefficient (D₀ p.2) (j.natAdd 2)).sum =
    if i = j then 2 else 0 := by
  decide +kernel

variable {R : Type} [CommRing R]

def twiceInv (R : Type) [CommRing R] : Matrix (Fin 55) (Fin 55) R :=
  Matrix.of fun i j => ((rows i).map fun p => if p.2 = j then (p.1 : R) else 0).sum

private theorem row_mul (Y : Matrix (Fin 55) (Fin 55) R) (i j : Fin 55) :
    (twiceInv R * Y) i j = ((rows i).map fun p => (p.1 : R) * Y p.2 j).sum := by
  simp only [Matrix.mul_apply,twiceInv,Matrix.of_apply]
  generalize rows i = L
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,ih,ite_mul,zero_mul]
    simp

private theorem hess_entry (i j : Fin 55) :
    Split.hess tail (potential β₀ γ₀ : A R) i j = (coefficient (D₀ i) (j.natAdd 2) : R) := by
  rw [Split.hess, Matrix.of_apply, tail, tail, trim_hessian, bare_eq, diff_eq]

private theorem row_sum (L : List (ℤ × Fin 55)) (j : Fin 55) :
    (L.map fun p => (p.1 : R) * Split.hess tail (potential β₀ γ₀) p.2 j).sum =
    ((L.map fun p => p.1 * coefficient (D₀ p.2) (j.natAdd 2)).sum : ℤ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.cast_add,
      Int.cast_mul, hess_entry, ih]

theorem twiceInv_mul :
    twiceInv R * Split.hess tail (potential β₀ γ₀) =
      (2 : R) • (1 : Matrix (Fin 55) (Fin 55) R) := by
  apply Matrix.ext
  intro i j
  rw [row_mul, row_sum, left_check, Matrix.smul_apply, Matrix.one_apply]
  split <;> simp

end Tail

theorem hessian_unit (R : Type) [CommRing R]
    (hR : ∀ n : ℕ, ¬ 3 ∣ n → IsUnit (n : R)) :
    IsUnit (Matrix.of fun i j : Fin 55 =>
      (pderiv (tail i) (potential β₀ γ₀ : A R)).coeff (Finsupp.single (tail j) 1)).det := by
  have ht : IsUnit (2 : R) := by simpa using hR 2 (by decide)
  obtain ⟨u,hu⟩ := ht
  have hi : ((↑u⁻¹ : R) • Tail.twiceInv R) * Split.hess tail (potential β₀ γ₀) = 1 := by
    rw [Matrix.smul_mul, Tail.twiceInv_mul, smul_smul, ← hu, Units.inv_mul, one_smul]
  exact Matrix.isUnit_det_of_left_inverse hi

end TC.Calc
