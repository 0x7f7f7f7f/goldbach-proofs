import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup014ChargeWindow
import Conjectures.TwinPrimes.OddtwinCuspGeometricUnfolding

/- We use quietsmile's DSWBlock definitions for polynomial matrices and
wuyichao71's CGU definitions for the principal congruence test. -/
noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm
variable {K : Type} [Field K]
abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

def mat {R : Type} (B : Arr R) : Mat R := !![B.a,B.b;B.c,B.d]

def rat (A : Arr K[X]) : Mat (RatFunc K) :=
  (mat A).map (algebraMap K[X] (RatFunc K))

def Meets (A B : Mat (RatFunc K)) (g : Mat K[X]) :=
  CGU.qK (A⁻¹ * g.map (algebraMap K[X] (RatFunc K)) * B)

abbrev Corr (Q H : K[X]) (A B : Mat (RatFunc K)) :=
  {g : Mat K[X] // g.det = H ∧ Q ∣ g 1 0 ∧ Meets A B g}

abbrev Ix (H : K[X]) :=
  {e : Σ r : Fin (H.natDegree+1), (Fin (r:ℕ) → K) × (Fin (H.natDegree-(r:ℕ)) → K) //
      CGU.mkM _ e.2.1 ∣ H}

def tri (H : K[X]) (e : Ix H) : Arr K[X] :=
  ⟨CGU.mkM _ e.val.2.1, CGU.mkV _ e.val.2.2, 0, H / CGU.mkM _ e.val.2.1⟩

@[simp] theorem mat_det {R : Type} [CommRing R] (B : Arr R) : (mat B).det = B.det := by
  simp [mat, Matrix.det_fin_two, Arr.det]

@[simp] theorem mat_mul {R : Type} [CommRing R] (A B : Arr R) : mat (A*B) = mat A * mat B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem rat_mul (A B : Arr K[X]) : rat (A*B) = rat A * rat B := by
  rw [rat, mat_mul, rat, rat]
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem rat_det (B : Arr K[X]) :
    (rat B).det = algebraMap K[X] (RatFunc K) B.det := by
  simp [rat, mat, Matrix.det_fin_two, Arr.det]

end Herm
end
