import Mathlib

/- EDGE II Appendix A, bounded local models, and IV C3.
   Choose residue coordinates compatibly with the prescribed parameter. -/
namespace GRDiscCoordinates
noncomputable section
open IsLocalRing

theorem coefficient_section (R : Type) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)]
    (p : ℕ) [Fact p.Prime] [CharP R p] :
    ∃ s : ResidueField R →+* R, ∀ a, residue R (s a) = a := by
  let _ := ZMod.algebra R p
  have : Module.Finite (ZMod p) (ResidueField R) := Module.Finite.of_finite
  have : Algebra.FormallySmooth (ZMod p) (ResidueField R) :=
    Algebra.FormallySmooth.of_perfectField
  let f : ResidueField R →ₐ[ZMod p] R ⧸ maximalIdeal R := AlgHom.id _ _
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  exact ⟨g.toRingHom, fun x => DFunLike.congr_fun hg x⟩

end

noncomputable section
open IsLocalRing PowerSeries Filter Topology
open scoped PowerSeries.WithPiTopology
variable {R : Type} [CommRing R] [IsLocalRing R] {u : R}
  (hu : maximalIdeal R = Ideal.span {u})
  (s : ResidueField R →+* R) (hs : ∀ a, residue R (s a) = a)
  (E : (ResidueField R)⟦X⟧ →+* R)
  (hx : E X = u) (hc : ∀ a, E (C a) = s a)

include hu hs hx hc in
theorem series_approximation (n : ℕ) (x : R) :
    ∃ f, E f - x ∈ maximalIdeal R ^ n := by
  induction n generalizing x with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    let a := residue R x
    have h : x - s a ∈ maximalIdeal R := by
      rw [← residue_eq_zero_iff,map_sub,hs]
      exact sub_self _
    rw [hu, Ideal.mem_span_singleton] at h
    obtain ⟨y,hy⟩ := h
    obtain ⟨f,hf⟩ := ih y
    refine ⟨C a + X * f, ?_⟩
    rw [map_add,map_mul,hx,hc, show s a + u * E f - x = (E f - y) * u by
      rw [show x = u*y + s a from sub_eq_iff_eq_add.mp hy]; ring, pow_succ]
    exact Ideal.mul_mem_mul hf (hu.symm ▸ Ideal.subset_span (Set.mem_singleton u))

include hx in
theorem series_injective [IsDomain R] (hn : u ≠ 0) : Function.Injective E := by
  apply (injective_iff_map_eq_zero E).mpr
  intro f he
  by_contra h
  have hm := (isUnit_divided_by_X_pow_order h).map E
  have e := congrArg E (X_pow_order_mul_divXPowOrder (f := f))
  rw [map_mul,map_pow,hx,he] at e
  exact mul_ne_zero (pow_ne_zero _ hn) hm.ne_zero e

include hu hs in
theorem series_coordinates [Finite (ResidueField R)] [IsDomain R]
    [IsAdicComplete (maximalIdeal R) R] (hn : u ≠ 0) :
    ∃ e : (ResidueField R)⟦X⟧ ≃+* R, e X = u ∧ ∀ a, e (C a) = s a := by
  let _ : WithIdeal R := ⟨maximalIdeal R⟩
  have ad : IsAdic (maximalIdeal R) := rfl
  obtain ⟨hcomp,ht⟩ := ad.isAdicComplete_iff.mp inferInstance
  let _ : UniformSpace (ResidueField R) := ⊥
  have : DiscreteTopology (ResidueField R) := discreteTopology_bot _
  have : IsUniformAddGroup (ResidueField R) := by infer_instance
  have hφ : Continuous s := continuous_of_discreteTopology
  have ha : HasEval u := by
    rw [hasEval_def]
    apply WithIdeal.isTopologicallyNilpotent_of_mem
    change u ∈ maximalIdeal R
    rw [hu]
    exact Ideal.subset_span (Set.mem_singleton u)
  let E := eval₂Hom hφ ha
  have eq : ⇑E = eval₂ s u := coe_eval₂Hom hφ ha
  have hx : E X = u := by rw [eq,eval₂_X]
  have hc : ∀ a, E (C a) = s a := by rw [eq]; exact eval₂_C s u
  have ce : Continuous E := by rw [eq]; exact continuous_eval₂ hφ ha
  have : CompactSpace (ResidueField R) := Finite.compactSpace
  have : CompactSpace ((ResidueField R)⟦X⟧) :=
    inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → ResidueField R))
  have closed := (isCompact_range ce).isClosed
  have surj : Function.Surjective E := by
    intro x
    change x ∈ Set.range E
    rw [← closed.closure_eq,mem_closure_iff_nhds_zero]
    intro U hU
    obtain ⟨n,hn⟩ := (isAdic_iff.mp ad).2 U hU
    obtain ⟨f,hf⟩ := series_approximation hu s hs E hx hc n x
    exact ⟨E f,⟨f,rfl⟩,hn hf⟩
  exact ⟨RingEquiv.ofBijective E ⟨series_injective E hx hn,surj⟩,hx,hc⟩

end
end GRDiscCoordinates

theorem Conjectures.GeneralizedRamanujan.CompleteDiscCoordinates :
  (by
  classical
  exact ∀ (R : Type) [CommRing R] [NoZeroDivisors R] [IsLocalRing R] [Finite (IsLocalRing.ResidueField R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (p : ℕ) [Fact p.Prime] [CharP R p] (u : R), u ≠ 0 → IsLocalRing.maximalIdeal R = Ideal.span {u} → ∃ e : PowerSeries (IsLocalRing.ResidueField R) ≃+* R, e PowerSeries.X = u ∧ ∀ a, IsLocalRing.residue R (e (PowerSeries.C a)) = a) := by
  intro R _ _ _ _ _ p _ _ u hn hu
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  obtain ⟨s,hs⟩ := GRDiscCoordinates.coefficient_section R p
  obtain ⟨e,hx,hc⟩ := GRDiscCoordinates.series_coordinates hu s hs hn
  exact ⟨e,hx,fun a => by rw [hc,hs]⟩
