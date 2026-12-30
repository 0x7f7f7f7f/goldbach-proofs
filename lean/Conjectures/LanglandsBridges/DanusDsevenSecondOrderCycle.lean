import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Module

theorem Conjectures.LanglandsBridges.DanusDsevenSecondOrderCycle : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (a : R) (M : Module.End R (Fin 14 → R)),
      let v := fun i : Fin 14 => (Pi.single i (1:R) : Fin 14 → R)
      M (v 0) = v 1 → M (v 1) = v 2 → M (v 2) = v 3 → M (v 3) = v 4 →
      M (v 4) = v 5 → M (v 5) = v 6 + v 13 → M (v 6) = -v 12 →
      M (v 13) = -v 12 → M (v 12) = -v 11 → M (v 11) = -v 10 →
      M (v 10) = -v 9 → M (v 9) = -v 8 →
      M (v 8) = -v 7 + a • v 0 → M (v 7) = -(a • v 1) →
      (M^12) (v 1) = (-4*a) • v 1 ∧ (M^27) (v 1) = (16*a^2) • v 4) := by
  intro R _ a M v h0 h1 h2 h3 h4 h5 h6 h13 h12 h11 h10 h9 h8 h7
  have h : (M^12) (v 1) = (-4*a) • v 1 := by
    iterate 12 rw [pow_succ,mul_apply_eq_comp]
    simp only [pow_zero,one_apply_eq_self,h0,h1,h2,h3,h4,h5,h6,h13,h12,h11,h10,h9,h8,h7,map_add,map_neg,map_smul]
    module
  refine ⟨h,?_⟩
  rw [show 27 = 3 + 12 + 12 by rfl,pow_add,mul_apply_eq_comp,h,map_smul,pow_add,mul_apply_eq_comp,h,map_smul]
  iterate 3 rw [pow_succ,mul_apply_eq_comp]
  simp only [pow_zero,one_apply_eq_self,h1,h2,h3]
  module
