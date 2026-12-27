import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.ReflectedRoot
namespace ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
variable {W : Type} [Group W] {G : Subgroup (Module.End ℂ V)ˣ}

def slUnits (ψ : W × SL →* G) : SL →* (Module.End ℂ V)ˣ :=
  G.subtype.comp (ψ.comp (MonoidHom.inr W SL))

theorem cartanFixed (r : W →* G) (z : W →* ℂˣ) (ψ : W × SL →* G)
    (hd : ∀ a, ψ (a,diagonal (z a)) = r a)
    (h : Module.End ℂ V) (hv : Velocity (fun t => wdValue ψ (1,cartanCurve t)) h)
    (a : W) : Commute h (r a).val.val := by
  let c := (r a).val.val
  have hh : ∀ᶠ t : ℂ in 𝓝 0, 1+t ≠ 0 :=
    (show ContinuousAt (fun t : ℂ => 1+t) 0 by fun_prop).eventually_ne (by simp)
  have he : (fun t => wdValue ψ (1,cartanCurve t)*c) =ᶠ[𝓝 0]
      (fun t => c*wdValue ψ (1,cartanCurve t)) := by
    filter_upwards [hh] with t ht
    unfold c
    rw [← hd,cartanEq t ht]
    change wdValue ψ _ * wdValue ψ (a,diagonal (z a)) = wdValue ψ (a,diagonal (z a)) * wdValue ψ _
    rw [← map_mul,← map_mul]
    congr 1
    ext1
    · simp
    · simp only [Prod.snd_mul,← map_mul,mul_comm (z a)]
  have eq := (hv.mul (Velocity.const c)).unique (((Velocity.const c).mul hv).congr he)
  change h*c = c*h
  simpa using eq

theorem recoverTriple (J : Subgroup (Module.End ℂ V)ˣ)
    (hnorm : ∀ u ∈ G, ∀ g ∈ J, u*g*u⁻¹ ∈ J) (r : W →* G) (z : W →* ℂˣ) (ψ : W × SL →* G)
    (hd : ∀ a, ψ (a,diagonal (z a)) = r a)
    (e : Module.End ℂ V) (ht : Tangent J e) (n : ℕ) (hn : 2 ≤ n) (he : e^n = 0)
    (hu : ∀ t, wdValue ψ (1,upper t) = truncated n e t) :
    Nonempty (TripleRealization J G r z e ψ) := by
  let u := slUnits ψ reflectRoot
  let f := conjMap u (-e)
  have hfl : f^n = 0 ∧ ∀ t, wdValue ψ (1,lower t) = truncated n f t :=
    flippedExponential (slUnits ψ) e n he hu
  let ρ := (Units.coeHom _).comp (slUnits ψ)
  have vel (s : ℂ → SL) (x : Module.End ℂ V)
      (hx : ∀ t, wdValue ψ (1,s t) = truncated n x t) : Velocity (fun t => ρ (s t)) x := by
    intro l
    change HasDerivAt (fun t => l (wdValue ψ (1,s t))) _ _
    simp only [hx]
    exact (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates _ x n hn l).2
  have vu := vel upper e hu
  have vl := vel lower f hfl.2
  obtain ⟨h,hv⟩ := diagonalVelocity ρ e f vu vl
  have ef := deriveBracket ρ e f h vu vl hv
  obtain ⟨eh,fh⟩ := torusRelations ρ e f vu vl
  rw [ef] at eh fh
  have hg : u ∈ G := (ψ (1,reflectRoot)).property
  have tf : Tangent J f := by
    obtain ⟨S,hS⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J
    exact Conjectures.GeneralizedRamanujan.TangentConjugation _ J u
      (hnorm u hg) (-e)
      ((hS _).mp (S.neg_mem ((hS _).mpr ht)))
  have th : Tangent J h := ef ▸ (show Tangent J (e*f-f*e) from
    Conjectures.GeneralizedRamanujan.TangentCommutator _ J e f ht tf)
  exact ⟨⟨h,f,n,th,ef,eh,fh,cartanFixed r z ψ hd h hv,hd,he,hfl.1,hu,hfl.2⟩⟩

end
end ResearchSupport.Defs.Ramanujan.Integration
