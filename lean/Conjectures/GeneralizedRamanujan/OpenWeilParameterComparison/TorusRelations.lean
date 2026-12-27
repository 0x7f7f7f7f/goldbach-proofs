import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.GaussVelocity
namespace ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]

theorem rootScale (ρ : SL →* A) (s : SL) (r : ℂ → SL) (x : A) (c : ℂ)
    (hx : Velocity (fun t => ρ (r t)) x) (h : ∀ t, s * r t * s⁻¹ = r (c*t)) :
    ρ s * x = (c • x) * ρ s := by
  have l := (Velocity.const (ρ s)).mul hx
  have r' := (hx.reparam (f := fun t => c*t) (by simp)
    ((hasDerivAt_id' (0 : ℂ)).const_mul c)).mul (Velocity.const (ρ s))
  have eq := l.unique (r'.congr (Filter.Eventually.of_forall fun t => by
    simpa only [map_mul] using congrArg ρ (mul_inv_eq_iff_eq_mul.mp (h t))))
  simpa using eq

theorem torusWeight (ρ : SL →* A) (r : ℂ → SL) (x h : A)
    (hx : Velocity (fun t => ρ (r t)) x)
    (hd : Velocity (fun t => ρ (cartanCurve t)) h)
    (c : ℂ → ℂ) (b : ℂ) (hc : HasDerivAt c b 0) (h0 : c 0 = 1)
    (he : ∀ᶠ t : ℂ in 𝓝 0, ∀ s, cartanCurve t * r s * (cartanCurve t)⁻¹ = r (c t*s)) :
    h*x-x*h = b • x := by
  have l := hd.mul (Velocity.const x)
  have rhs := ((Velocity.const x).smul hc).mul hd
  have eq := l.unique (rhs.congr (he.mono fun t ht => rootScale ρ _ r x _ hx ht))
  simp only [mul_zero,add_zero,smul_zero,h0,one_smul,cartanZero,map_one,mul_one] at eq
  exact sub_eq_iff_eq_add.mpr eq

theorem torusRelations (ρ : SL →* A) (e f : A)
    (hu : Velocity (fun t => ρ (upper t)) e) (hl : Velocity (fun t => ρ (lower t)) f) :
    (e*f-f*e)*e-e*(e*f-f*e) = (2 : ℂ) • e ∧
    (e*f-f*e)*f-f*(e*f-f*e) = (-2 : ℂ) • f := by
  obtain ⟨h,hd⟩ := diagonalVelocity ρ e f hu hl
  rw [deriveBracket ρ e f h hu hl hd]
  have hh : ∀ᶠ t : ℂ in 𝓝 0, 1+t ≠ 0 :=
    (show ContinuousAt (fun t : ℂ => 1+t) 0 by fun_prop).eventually_ne (by simp)
  have der := (hasDerivAt_id' (0 : ℂ)).const_add 1
  constructor
  · apply torusWeight ρ upper e h hu hd (fun t => (1+t)^2) _ (by simpa using! der.pow 2) (by simp)
    filter_upwards [hh] with t ht
    rw [cartanEq t ht]
    exact diagUpper _
  · apply torusWeight ρ lower f h hl hd (fun t => (1+t)⁻¹^2) _
      (by simpa using! (der.inv (by simp)).pow 2) (by simp)
    filter_upwards [hh] with t ht
    rw [cartanEq t ht]
    intro s
    rw [diagLower]
    simp

end
end ResearchSupport.Defs.Ramanujan.Integration
