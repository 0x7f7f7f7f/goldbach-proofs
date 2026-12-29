import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateCurve
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateJInvariant
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateTraces

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LocalParameters in the Goldbach archive (Apache-2.0).

section PadicParameter

/-! Descending the period, including the normalized root of the period,
from the completed algebraic closure to the local ground field. -/

open TateCurvesTheta
noncomputable section

namespace MazurTate
variable {ℓ : ℕ} [Fact ℓ.Prime] {a : ℚ} {n : ℕ}

theorem pole_iff : ℓ ∣ a.den ↔ 1 < ‖(a : ℚ_[ℓ])‖ := by
  rw [←not_le,Padic.norm_rat_le_one_iff_padicValuation_le_one,
    Rat.padicValuation_le_one_iff,not_not]

theorem tame (hℓ : 2 < ℓ) : TameResidueChar ℂ_[ℓ] := by
  refine ⟨?_, by norm_num⟩
  have h2 : ‖(2 : ℚ_[ℓ])‖ = 1 := by
    have hc := (Nat.coprime_primes (Fact.out : ℓ.Prime) Nat.prime_two).mpr (by omega)
    simpa only [Nat.cast_ofNat] using (Padic.norm_natCast_eq_one_iff (p := ℓ)).mpr hc
  simpa only [map_ofNat] using
    (norm_algebraMap' ℂ_[ℓ] (2 : ℚ_[ℓ])).trans h2

theorem period_exists (h : ℓ ∣ a.den) :
    ∃ t : TateParameter ℂ_[ℓ], t.tateJ = algebraMap ℚ ℂ_[ℓ] a := by
  have hn : 1 < ‖algebraMap ℚ ℂ_[ℓ] a‖ := by
    rw [IsScalarTower.algebraMap_apply ℚ ℚ_[ℓ] ℂ_[ℓ],norm_algebraMap']
    exact pole_iff.mp h
  exact TateParameter.exists_tateParameter_tateJ_eq (by norm_num) hn

theorem period_lift (t : TateParameter ℂ_[ℓ]) (he : algebraMap ℚ ℂ_[ℓ] a = t.tateJ) :
    ∃ u : TateParameter ℚ_[ℓ], u.tateJ = (a : ℚ_[ℓ]) ∧ u.baseChange ℂ_[ℓ] = t := by
  have hn := t.one_lt_norm_tateJ (by norm_num)
  rw [←he,IsScalarTower.algebraMap_apply ℚ ℚ_[ℓ] ℂ_[ℓ],norm_algebraMap'] at hn
  obtain ⟨u,hu⟩ := TateParameter.exists_tateParameter_tateJ_eq (by norm_num) hn
  refine ⟨u,hu,(u.baseChange ℂ_[ℓ]).tateJ_injective t (by norm_num) ?_⟩
  rw [← u.algebraMap_tateJ ℂ_[ℓ],hu,←IsScalarTower.algebraMap_apply,he]

theorem lift_relation (u v : TateParameter ℚ_[ℓ])
    (h : (u.baseChange ℂ_[ℓ]).q ^ n = (v.baseChange ℂ_[ℓ]).q) : u.q ^ n = v.q := by
  apply Units.ext
  apply (algebraMap ℚ_[ℓ] ℂ_[ℓ]).injective
  have e := congrArg Units.val h
  rwa [Units.val_pow_eq_pow_val,TateParameter.baseChange_q_coe,
    TateParameter.baseChange_q_coe,← map_pow,←Units.val_pow_eq_pow_val] at e

def PairAt (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) (a b : ℚ) : Prop :=
  ∃ u v : TateParameter ℚ_[ℓ], u.tateJ = (a : ℚ_[ℓ]) ∧ v.tateJ = (b : ℚ_[ℓ]) ∧
    u.q ^ p = v.q

theorem PairAt.den {b : ℚ} (h : PairAt ℓ n a b) :
    ℓ ∣ a.den ∧ ℓ ∣ b.den ∧ ‖(b : ℚ_[ℓ])‖ = ‖(a : ℚ_[ℓ])‖ ^ n := by
  obtain ⟨u,v,ha,hb,he⟩ := h
  rw [pole_iff,pole_iff,←ha,←hb]
  refine ⟨u.one_lt_norm_tateJ (by norm_num),v.one_lt_norm_tateJ (by norm_num),?_⟩
  rw [v.norm_tateJ (by norm_num),u.norm_tateJ (by norm_num),←he,
    Units.val_pow_eq_pow_val,norm_pow,inv_pow]

end MazurTate

end
end PadicParameter

section DiskFamily

/-! Simultaneously mark the same geometric line over all embeddings of
a number field when the two prescribed invariants lie on one cusp disk. -/

open MazurLine MazurTate TateCurvesTheta WeierstrassCurve
open scoped Classical
noncomputable section

namespace MazurQuotient

structure DiskFamily (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] where
  large : 2 < p
  first : F
  second : F
  s : (F →ₐ[ℚ] ℂ_[p]) → TateParameter ℂ_[p]
  t : (F →ₐ[ℚ] ℂ_[p]) → TateParameter ℂ_[p]
  left : ∀ σ, (s σ).tateJ = σ first
  right : ∀ σ, (t σ).tateJ = σ second
  period : ∀ σ, (s σ).q ^ p = (t σ).q

namespace DiskFamily

variable {F : Type} [Field F] [NumberField F] [Algebra F L]
  {p : ℕ} [hp : Fact p.Prime] (d : DiskFamily F p)

def extend (σ : F →ₐ[ℚ] ℂ_[p]) :
    letI : Algebra F ℂ_[p] := σ.toRingHom.toAlgebra
    L →ₐ[F] ℂ_[p] := by
  letI : Algebra F ℂ_[p] := σ.toRingHom.toAlgebra
  haveI : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  exact IsAlgClosed.lift

def extRat (σ : F →ₐ[ℚ] ℂ_[p]) : L →ₐ[ℚ] ℂ_[p] :=
  letI : Algebra F ℂ_[p] := σ.toRingHom.toAlgebra
  (extend σ).toRingHom.toRatAlgHom

theorem extRat_map (σ : F →ₐ[ℚ] ℂ_[p]) (x : F) :
    extRat σ (algebraMap F L x) = σ x :=
  letI : Algebra F ℂ_[p] := σ.toRingHom.toAlgebra
  (extend σ).commutes x

abbrev curve := ofJ d.second

theorem local_model (σ : F →ₐ[ℚ] ℂ_[p]) :
    letI : Algebra F ℂ_[p] := σ.toRingHom.toAlgebra
    Nonempty (Model d.curve (d.t σ).tateCurve (extend σ)) := by
  letI : Algebra F ℂ_[p] := σ.toRingHom.toAlgebra
  have h := tame d.large
  have := (d.t σ).tateCurve_isElliptic h.2
  apply model_exists
  rw [←(d.t σ).tateJ_eq_j h.2,d.right]
  unfold curve
  rw [ofJ_j]
  rfl

structure FixedLine (P : Points d.curve) : Prop where
  order : addOrderOf P = p
  value : HasInvariant p P (algebraMap F L d.first)
  stable : ∀ σ : L ≃ₐ[F] L, AddSubgroup.zmultiples (conjugate d.curve σ P) =
    AddSubgroup.zmultiples P

theorem line_exists : ∃ P : Points d.curve, d.FixedLine P := by
  let σ : F →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  letI : Algebra F ℂ_[p] := σ.toRingHom.toAlgebra
  have h := tame d.large
  have hod := hp.out.odd_of_ne_two (ne_of_gt d.large)
  obtain ⟨a⟩ := d.local_model σ
  obtain ⟨P,ho,he⟩ := a.period_lift h hp.out.pos (d.period σ)
  refine ⟨P,ho,?_,a.stable_period h hp.out hod (d.period σ) ho he (d.left σ)⟩
  have ev := a.evaluate_down h ho hp.out.pos hod (d.period σ)
    (congrArg AddSubgroup.zmultiples he)
  intro A B C hF
  exact (extend σ).injective ((ev A B C hF).trans
    ((d.left σ).trans (extRat_map σ d.first).symm))

variable {d} {P : Points d.curve}

theorem FixedLine.local_marking (hP : d.FixedLine P) (σ : F →ₐ[ℚ] ℂ_[p]) :
    letI : Algebra F ℂ_[p] := σ.toRingHom.toAlgebra
    Nonempty (Marking (d.s σ) (d.t σ) p P (extend σ)) := by
  letI : Algebra F ℂ_[p] := σ.toRingHom.toAlgebra
  obtain ⟨a⟩ := d.local_model σ
  have hod := hp.out.odd_of_ne_two (ne_of_gt d.large)
  have h := tame d.large
  refine ⟨⟨a,h,hp.out,hod,d.period σ,?_⟩⟩
  apply a.period_line h hp.out hod (d.period σ) hP.order
  intro A B C hF
  rw [hP.value A B C hF,d.left]
  exact extRat_map σ d.first

theorem FixedLine.finite (hP : d.FixedLine P) (r : ℕ) : (values p r P).Finite := by
  let σ : F →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  letI : Algebra F ℂ_[p] := σ.toRingHom.toAlgebra
  obtain ⟨a⟩ := hP.local_marking σ
  exact a.finite_values r

theorem FixedLine.prod (hP : d.FixedLine P) (r : ℕ) (σ : F →ₐ[ℚ] ℂ_[p])
    (g : ℂ_[p] → ℂ_[p]) (S : Finset L) (hS : (S : Set L) = values p r P) :
    (∏ b ∈ S, g (extRat σ b)) =
      ∏ z ∈ Polynomial.nthRootsFinset (p^r) ((d.s σ).q : ℂ_[p]), g (TateUnit.j z) := by
  letI : Algebra F ℂ_[p] := σ.toRingHom.toAlgebra
  obtain ⟨a⟩ := hP.local_marking σ
  exact a.prod_values r g S hS

end DiskFamily
end MazurQuotient

end
end DiskFamily
