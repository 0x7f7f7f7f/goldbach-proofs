import Conjectures.Liuxiv.OddOrthogonalIntegralRoots.Defs

namespace RootO
variable {R U : Type} [CommRing R] [AddCommGroup U] [Module R U]

theorem undoX (h : R) (B : LinearMap.BilinForm R U) (hh : 2*h=1) (t : U) (x : Sp R U) :
    X h B (-t) (X h B t x) = x := by
  ext <;> simp [X,smul_eq_mul]
  linear_combination -(B t t*x.2.2)*hh
theorem undoY (h : R) (B : LinearMap.BilinForm R U) (hh : 2*h=1) (t : U) (x : Sp R U) :
    Y h B (-t) (Y h B t x) = x := by
  ext <;> simp [Y,smul_eq_mul]
  linear_combination -(B t t*x.1)*hh

theorem hz (h : R) (hh : 2*h=1) (a : Rˣ) (b : R) (e : a.val*b + b*a.val = 0) : b=0 := by
  linear_combination -b*hh + h*a⁻¹.val*e - 2*h*b*a.inv_val

theorem detTrans [Module.Free R U] [Module.Finite R U] (g f : Sp R U ≃ₗ[R] Sp R U)
    (hg : LinearMap.det g.toLinearMap = 1) (hf : LinearMap.det f.toLinearMap = 1) :
    LinearMap.det (g.trans f).toLinearMap = 1 := by
  change LinearMap.det (f.toLinearMap.comp g.toLinearMap) = 1
  rw [LinearMap.det_comp,hf,hg,one_mul]
end RootO
