import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateTraces
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TorsionLines
import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalParameters

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.IsogenyReduction in the Goldbach archive (Apache-2.0).

section RationalNeighbor

/-!
Over any complete algebraically closed extension of an odd-adic field,
the two orientations give a rational neighbouring j-invariant. The
descent uses Galois stability of the subgroup, not of its generator.
-/

open TateCurvesTheta MazurLine MazurQuotient
open scoped Classical
noncomputable section
namespace MazurTate

variable {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [CharZero K] [IsAlgClosed K] {p : ℕ} {s t : TateParameter K}
    {E : WeierstrassCurve ℚ} {P : Geom E} {ι : L →ₐ[ℚ] K}

theorem rational_down (h : TameResidueChar K) (a : Model E t.tateCurve ι)
    (hs : Stable E P) (ho : addOrderOf P = p) (hp : 0 < p) (hod : Odd p)
    (hst : s.q ^ p = t.q)
    (he : AddSubgroup.zmultiples (a.f P) =
      AddSubgroup.zmultiples (parametrization t h (Additive.ofMul s.q))) :
    ∃ r : ℚ, algebraMap ℚ K r = s.tateJ := by
  have : NeZero p := ⟨hp.ne'⟩
  haveI := s.tateCurve_isElliptic h.2
  obtain ⟨φ,ψ,e⟩ := quotient_pair (cover t h) (cover s h) (m := p) hst
  rw [s.tateJ_eq_j h.2]
  exact a.rational hs ho hp hod (frame_on_cover (cover t h))
    (finite_torsion t h (by decide)) φ ψ (e.up_down (cover t h))
    ((e.down _).trans (cover s h).at_period) he (e.trace_down hst)

theorem rational_up (h : TameResidueChar K) (a : Model E s.tateCurve ι)
    (hs : Stable E P) (ho : addOrderOf P = p) (hp : 0 < p) (hod : Odd p)
    (hst : s.q ^ p = t.q) (ζ : Kˣ) (hz : IsPrimitiveRoot (ζ : K) p)
    (he : AddSubgroup.zmultiples (a.f P) =
      AddSubgroup.zmultiples (parametrization s h (Additive.ofMul ζ))) :
    ∃ r : ℚ, algebraMap ℚ K r = t.tateJ := by
  have : NeZero p := ⟨hp.ne'⟩
  haveI := t.tateCurve_isElliptic h.2
  obtain ⟨φ,ψ,e⟩ := quotient_pair (cover t h) (cover s h) (m := p) hst
  have hk : ψ (parametrization s h (Additive.ofMul ζ)) = 0 := by
    rw [e.up_param,show ζ^p = 1 from Units.ext hz.pow_eq_one]
    exact map_zero _
  rw [t.tateJ_eq_j h.2]
  exact a.rational hs ho hp hod (frame_on_cover (cover s h))
    (finite_torsion s h (by decide)) ψ φ (e.down_up (cover s h)) hk he (e.trace_up hst ζ hz)

theorem rational_neighbor (h : TameResidueChar K) (ι : L →ₐ[ℚ] K) [E.IsElliptic]
    (hs : Stable E P) (ho : addOrderOf P = p) (hp : p.Prime) (hod : Odd p)
    (ht : t.tateJ = algebraMap ℚ K E.j) :
    ∃ (s : TateParameter K) (r : ℚ), algebraMap ℚ K r = s.tateJ ∧
      (t.q ^ p = s.q ∨ s.q ^ p = t.q) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  haveI := t.tateCurve_isElliptic h.2
  obtain ⟨a⟩ := model_exists E t.tateCurve ι ((t.tateJ_eq_j h.2).symm.trans ht)
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  obtain ⟨v,hval,hv,gen⟩ := root_on_circle z hz hp.pos
  have hop := (addOrderOf_injective _ a.inj P).trans ho
  rcases (cover t h).orientation hp hop hv gen with he | ⟨u,⟨hu,he⟩,_⟩
  · let s : TateParameter K := ⟨t.q^p, by
      rw [Units.val_pow_eq_pow_val,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) t.norm_lt_one hp.ne_zero⟩
    obtain ⟨r,hr⟩ := rational_up (t := s) h a hs ho hp.pos hod rfl v.toMul
      (by rw [hval];exact hz) he
    exact ⟨s,r,hr,Or.inl rfl⟩
  · have hu' : u.toMul^p = t.q := congrArg Additive.toMul hu
    have hn : ‖(u.toMul : K)‖ ^ p < 1 := by
      rw [←norm_pow,←Units.val_pow_eq_pow_val,hu']
      exact t.norm_lt_one
    let s : TateParameter K := ⟨u.toMul,lt_of_not_ge (fun hge => hn.not_ge (one_le_pow₀ hge))⟩
    obtain ⟨r,hr⟩ := rational_down (s := s) h a hs ho hp.pos hod hu' he.symm
    exact ⟨s,r,hr,Or.inr hu'⟩

end MazurTate

end
end RationalNeighbor


section OddReduction

/-! A rational cyclic isogeny at a pole determines an ordered pair on
the rational part of an odd-adic punctured cusp disk. -/

open MazurLine TateCurvesTheta
open scoped Classical
namespace MazurTate

theorem pair_of_isogeny {ℓ p : ℕ} [Fact ℓ.Prime] {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {P : Geom E} (hs : Stable E P) (ho : addOrderOf P = p) (hp : p.Prime)
    (hod : Odd p) (hℓ : 2 < ℓ) (hd : ℓ ∣ E.j.den) :
    ∃ b : ℚ, PairAt ℓ p E.j b ∨ PairAt ℓ p b E.j := by
  obtain ⟨t,ht⟩ := period_exists hd
  obtain ⟨s,b,hb,he⟩ := rational_neighbor (tame hℓ) IsAlgClosed.lift hs ho hp hod ht
  obtain ⟨u,hu,rfl⟩ := period_lift t ht.symm
  obtain ⟨v,hv,rfl⟩ := period_lift s hb
  refine ⟨b,?_⟩
  rcases he with he | he
  · exact .inl ⟨u,v,hu,hv,lift_relation _ _ he⟩
  · exact .inr ⟨v,u,hv,hu,lift_relation _ _ he⟩

end MazurTate

end OddReduction

section PairConverse

/-! Recover a marked elliptic curve from a pair of rational Tate values.
This realizes the rational-pair criterion in both directions. -/

open WeierstrassCurve MazurLine MazurQuotient TateCurvesTheta
open scoped Classical
namespace MazurTate

variable {ℓ p : ℕ} [Fact ℓ.Prime] {a b : ℚ}

theorem PairAt.stable (h : PairAt ℓ p a b) (hℓ : 2 < ℓ) (hp : p.Prime) (hod : Odd p) :
    ∃ P : Geom (ofJ b), addOrderOf P = p ∧ Stable (ofJ b) P := by
  obtain ⟨s,t,hs,ht,hst⟩ := h
  let ι : L →ₐ[ℚ] ℂ_[ℓ] := IsAlgClosed.lift
  let s' := s.baseChange ℂ_[ℓ]
  let t' := t.baseChange ℂ_[ℓ]
  have hs' : s'.tateJ = algebraMap ℚ ℂ_[ℓ] a := by
    rw [←s.algebraMap_tateJ ℂ_[ℓ],hs]
    exact ((algebraMap ℚ_[ℓ] ℂ_[ℓ]).map_rat_algebraMap a)
  have ht' : t'.tateJ = algebraMap ℚ ℂ_[ℓ] (ofJ b).j := by
    rw [←t.algebraMap_tateJ ℂ_[ℓ],ht,ofJ_j]
    exact ((algebraMap ℚ_[ℓ] ℂ_[ℓ]).map_rat_algebraMap b)
  have hst' : s'.q ^ p = t'.q := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,TateParameter.baseChange_q_coe,
      TateParameter.baseChange_q_coe,←map_pow,←Units.val_pow_eq_pow_val,hst]
  have hm := tame hℓ
  have := t'.tateCurve_isElliptic hm.2
  obtain ⟨A⟩ := model_exists (ofJ b) t'.tateCurve ι ((t'.tateJ_eq_j hm.2).symm.trans ht')
  obtain ⟨P,ho,hP⟩ := A.period_lift hm hp.pos hst'
  refine ⟨P,ho,?_⟩
  intro σ
  have he := A.stable_period hm hp hod hst' ho hP hs' σ
  have hmem : conjugate (ofJ b) σ P ∈ AddSubgroup.zmultiples P := by
    rw [←he]
    exact AddSubgroup.mem_zmultiples _
  have hf := addOrderOf_pos_iff.mp (ho.symm ▸ hp.pos : 0 < addOrderOf P)
  obtain ⟨i,hi⟩ := (finEquivZMultiples hf).surjective ⟨_,hmem⟩
  exact ⟨i.val,(congrArg Subtype.val hi).symm⟩

end MazurTate

end PairConverse
