import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.SampleSpread

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from SampleSpread in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


-- Centering on an ideal class gives displacements in the ideal, which
-- may be larger than the subgroup of scalar multiples of its norm.
noncomputable section
open Finset Filter Qrt2.Rank
open scoped Classical BigOperators Topology
namespace Qrt2.Fejer
open Edge Residue

variable {M N : ℕ} {R D A B C : ℝ}

def idealTiny (M : ℕ) (R : ℝ) (x : Grid N) : Prop :=
  ∃ v : Triple, reduce N v = x ∧ ‖v‖ ≤ R ∧ res M v = 0

theorem idealTiny.mono {x : Grid N} (h : idealTiny M R x) (hd : R ≤ D) : idealTiny M D x := by
  obtain ⟨v,hv,hb,hr⟩ := h
  exact ⟨v,hv,hb.trans hd,hr⟩

theorem idealTiny.add {x y : Grid N} (h : idealTiny M R x) (h' : idealTiny M D y) : idealTiny M (R + D) (x+y) := by
  obtain ⟨v,rfl,hv,hv'⟩ := h
  obtain ⟨w,rfl,hw,hw'⟩ := h'
  exact ⟨v+w,by rw [map_add], (norm_add_le _ _).trans (add_le_add hv hw),
    by rw [map_add,hv',hw',add_zero]⟩

theorem idealTiny.neg {x : Grid N} (h : idealTiny M R x) : idealTiny M R (-x) := by
  obtain ⟨v,rfl,hv,hv'⟩ := h
  exact ⟨-v,by simp,by simpa using hv,by simp [hv']⟩

theorem idealTiny.zero (M N : ℕ) (hR : 0 ≤ R) : idealTiny M R (0 : Grid N) :=
  ⟨0, by simp, by simpa, by simp⟩

variable [NeZero N] {F G : Freq N → ℂ}

/-- Bounded physical coefficients in a specified congruence neighbourhood of the origin. -/
structure IdealTame (M : ℕ) (R B : ℝ) (F : Freq N → ℂ) : Prop where
  mass : anorm F ≤ B
  loc : ∀ x, synth F x ≠ 0 → idealTiny M R x

theorem IdealTame.pos (h : IdealTame M R B F) : 0 ≤ B := (anorm_nonneg _).trans h.mass

theorem IdealTame.mono (h : IdealTame M R B F) (hd : R ≤ D) (hc : B ≤ C) : IdealTame M D C F :=
  ⟨h.mass.trans hc,fun x hx => (h.loc x hx).mono hd⟩

theorem IdealTame.mul (h : IdealTame M R B F) (h' : IdealTame M D C G) :
    IdealTame M (R+D) (B*C) (F*G) := by
  refine ⟨(anorm_mul_le _ _).trans (mul_le_mul h.mass h'.mass (anorm_nonneg _) h.pos),?_⟩
  intro x hx
  obtain ⟨y,z,hy,hz,rfl⟩ := synth_mul_ne hx
  exact (h.loc y hy).add (h'.loc z hz)

/-- A single physical average with at least A distinct shifts, followed by a tame factor. -/
def IdealSpreadAtom (M : ℕ) (R A B : ℝ) (F : Freq N → ℂ) : Prop :=
  ∃ (s : Finset (Grid N)) (β : Grid N → ℂ) (P : Freq N → ℂ),
    A ≤ s.card ∧ (∀ i ∈ s, idealTiny M R i) ∧ (∀ i, ‖β i‖ = 1) ∧
      IdealTame M R B P ∧ F = circle s id β * P

abbrev IdealSpread (M : ℕ) (R A B : ℝ) (F : Freq N → ℂ) := SpreadEnvelope (IdealSpreadAtom M R A) B F

theorem IdealSpread.nonneg (h : IdealSpread M R A B F) : 0 ≤ B := by
  refine SpreadEnvelope.nonneg h ?_
  rintro a f ⟨_,_,_,_,_,_,hh,_⟩
  exact hh.pos

theorem IdealSpread.mul (h : IdealSpread M R A B F) (h' : IdealTame M D C G) (hd : 0 ≤ D) :
    IdealSpread M (R+D) A (B*C) (F*G) := by
  refine SpreadEnvelope.map h (LinearMap.mulRight ℂ G) h'.pos ?_
  rintro c z ⟨s,β,P,hs,hm,hβ,hp,rfl⟩
  exact .atom ⟨s,β,P*G,hs, fun i hi => (hm i hi).mono (le_add_of_nonneg_right hd),
    hβ,hp.mul h',mul_assoc _ _ _⟩

theorem IdealSpread.enlarge (h : IdealSpread M R A B F) {U : ℝ} (hd : R ≤ D) (hu : U ≤ A) :
    IdealSpread M D U B F := by
  induction h with
  | atom h =>
    obtain ⟨s,β,P,hs,hm,hβ,hp,rfl⟩ := h
    exact .atom ⟨s,β,P,hu.trans hs,fun i hi => (hm i hi).mono hd,hβ,hp.mono hd le_rfl,rfl⟩
  | zero => exact .zero
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale c _ h₁ => exact h₁.scale c
  | mono _ h h₁ => exact h₁.mono h


omit [NeZero N] in
lemma tiny.to_ideal {x : Grid N} (hx : tiny (Supply.period M) R x) : idealTiny M R x := by
  obtain ⟨v,rfl,hv,hg⟩ := hx
  have he := congrArg (Ideal.Quotient.factor
    (Supply.scalar_le (dvd_refl (Supply.period M)))) hg
  rw [map_zero] at he
  exact ⟨v,rfl,hv,he⟩

lemma Tame.to_ideal (h : Tame (Supply.period M) R B F) : IdealTame M R B F :=
  ⟨h.mass,fun x hx => (h.loc x hx).to_ideal⟩

lemma Spread.to_ideal (h : Spread (Supply.period M) R A B F) : IdealSpread M R A B F := by
  induction h with
  | atom h =>
    obtain ⟨s,β,P,hs,hm,hβ,hp,rfl⟩ := h
    exact .atom ⟨s,β,P,hs,fun i hi => (hm i hi).to_ideal,hβ,hp.to_ideal,rfl⟩
  | zero => exact .zero
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale c _ h₁ => exact h₁.scale c
  | mono _ h h₁ => exact h₁.mono h

end Qrt2.Fejer
end
