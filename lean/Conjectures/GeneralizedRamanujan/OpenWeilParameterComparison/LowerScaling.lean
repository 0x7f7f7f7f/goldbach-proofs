import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.NoLowest
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
variable {W : Type} [Group W] {J G : Subgroup (Module.End ℂ V)ˣ}
  {r : W →* G} {z : W →* ℂˣ} {e : Module.End ℂ V} {ψ : W × SL →* G}

omit [Module.Finite ℂ V] in
theorem truncVelocity (x : Module.End ℂ V) (n : ℕ) (hn : x^n = 0) :
    Velocity (truncated n x) x := by
  have hh : truncated n x = truncated (n+2) x := by
    funext t
    rw [← expTruncated x n hn,← expTruncated x (n+2) (by rw [pow_add,hn,zero_mul])]
  rw [hh]
  exact fun l => (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates
    _ x (n+2) (by omega) l).2

theorem lowerReflect (p : TripleRealization J G r z e ψ) :
    p.f = conjMap (slUnits ψ reflectRoot) (-e) := by
  obtain ⟨hn,hf⟩ := flippedExponential (slUnits ψ) e p.n p.nilE p.up
  have eq : truncated p.n p.f = truncated p.n (conjMap (slUnits ψ reflectRoot) (-e)) :=
    funext fun t => (p.low t).symm.trans (hf t)
  exact (truncVelocity _ _ p.nilF).unique (eq.symm ▸ truncVelocity _ _ hn)

theorem lowerScale (p : TripleRealization J G r z e ψ) (a : W) :
    conjMap (r a).val p.f = ((z a : ℂ)^2)⁻¹ • p.f := by
  have hv : Velocity (fun t => wdValue ψ (1,lower t)) p.f := by
    simp_rw [p.low]
    exact truncVelocity _ _ p.nilF
  have eq (t : ℂ) : (a,diagonal (z a)) * (1,lower t) * (a,diagonal (z a))⁻¹ =
      (1,lower (((z a : ℂ)^2)⁻¹*t)) := by
    ext1
    · simp
    · simp [diagLower]
  have hl := (Velocity.const (r a).val.val).mul hv
  have hr := (hv.reparam (f := fun t => ((z a : ℂ)^2)⁻¹*t)
    (by simp) ((hasDerivAt_id' (0 : ℂ)).const_mul _)).mul (Velocity.const (r a).val.val)
  have he := hl.unique (hr.congr (Filter.Eventually.of_forall fun t => by
    rw [← p.diagonalValue]
    simpa only [map_mul] using! congrArg (wdValue ψ) (mul_inv_eq_iff_eq_mul.mp (eq t))))
  simp only [zero_mul,add_zero,zero_add,mul_zero,mul_one] at he
  rw [conj_apply,he,mul_assoc,Units.mul_inv,mul_one]

end
end ResearchSupport.Defs.Ramanujan.Integration
