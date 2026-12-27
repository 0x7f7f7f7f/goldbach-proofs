import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.RootFactorization

namespace ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]

theorem fracVelocity (a b : ℂ) : HasDerivAt (fun t : ℂ => b*t/(1+a*t)) b 0 := by
  simpa using (((hasDerivAt_id' (0 : ℂ)).const_mul b).fun_div
    (((hasDerivAt_id' (0 : ℂ)).const_mul a).const_add 1) (by simp))

theorem diagonalVelocity (ρ : SL →* A) (e f : A)
    (hu : Velocity (fun t => ρ (upper t)) e) (hl : Velocity (fun t => ρ (lower t)) f) :
    ∃ h, Velocity (fun t => ρ (cartanCurve t)) h := by
  have h1 := hl.reparam (f := fun t => (-(1 : ℂ))*t/(1+1*t)) (by simp) (fracVelocity 1 (-1))
  have h2 := hu.reparam (f := fun t => (1 : ℂ)*t/(1+1*t)) (by simp) (fracVelocity 1 1)
  have hc := ((Velocity.const (ρ (upper 1))).mul hl).mul (Velocity.const (ρ (upper (-1))))
  have hh := (h1.mul hc).mul h2
  refine ⟨_,hh.congr ?_⟩
  exact Filter.Eventually.of_forall fun t => by simp [cartanCurve,neg_div]

theorem gaussVelocity (ρ : SL →* A) (e f h : A)
    (hu : Velocity (fun t => ρ (upper t)) e) (hl : Velocity (fun t => ρ (lower t)) f)
    (hd : Velocity (fun t => ρ (cartanCurve t)) h) (a : ℂ) :
    ρ (upper a) * f * ρ (upper (-a)) = f + a • h + (-a^2) • e := by
  have l := hl.reparam (f := fun t => (1 : ℂ)*t/(1+a*t)) (by simp) (fracVelocity a 1)
  have d := hd.reparam (f := fun t => a*t) (by simp) ((hasDerivAt_id' (0 : ℂ)).const_mul a)
  have u := hu.reparam (f := fun t => -a^2*t/(1+a*t)) (by simp) (fracVelocity a (-a^2))
  have rhs := (l.mul d).mul u
  have lhs := ((Velocity.const (ρ (upper a))).mul hl).mul (Velocity.const (ρ (upper (-a))))
  have eq := lhs.unique (rhs.congr (by
    filter_upwards [gaussNear a] with t ht
    simpa only [map_mul,one_mul] using congrArg ρ ht))
  simpa using eq

theorem deriveBracket (ρ : SL →* A) (e f h : A)
    (hu : Velocity (fun t => ρ (upper t)) e) (hl : Velocity (fun t => ρ (lower t)) f)
    (hd : Velocity (fun t => ρ (cartanCurve t)) h) :
    e*f-f*e = h := by
  have inv := hu.reparam (f := fun t => -t) (by simp) (hasDerivAt_id' (0 : ℂ)).neg
  have lhs := (hu.mul (Velocity.const f)).mul inv
  have rhs : Velocity (fun a : ℂ => f + a • h + (-a^2) • e) h := by
    intro l
    simp only [map_add,map_smul,smul_eq_mul]
    have id := hasDerivAt_id' (0 : ℂ)
    simpa using! (((id.mul_const (l h)).const_add (l f)).add (((id.pow 2).neg).mul_const (l e)))
  have eq := lhs.unique (rhs.congr (Filter.Eventually.of_forall (gaussVelocity ρ e f h hu hl hd)))
  simpa [sub_eq_add_neg] using eq

end
end ResearchSupport.Defs.Ramanujan.Integration
