import Conjectures.Bsd.ClosureErFoundW28Reserve.G2D1_04_BalletV6Perform

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- The stadium step of RankCircuits/Assembly/Stadium.lean, rebuilt on the
   V6 performance theorem. The legacy proof feeds an unrestricted ballet
   implication into the stadium. Here the proved V6 performance is used
   instead, and the quota is read on the V x V product gates of each play.
   Every hypothesis is pointwise data on individual plays. No hypothesis
   mentions a run, a register output or a performance conclusion. -/

noncomputable section

namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Arena

open Filter
open ErUpperMegaA.NSA ErUpperMegaA.Square PatchUpperBalletAirV4.BalletV4

/-- One seat of the stadium: a V4 play together with its payment bundle. -/
structure Slot where
  G : Scale
  κC : ErUpperMegaA.HX.Sig G
  κH : ErUpperMegaA.HX.Sig G
  C : CurveV4 G κC κH
  V : SpaceObjV4 G κC
  V' : HPrime → SpaceObjV4 G κH
  d : RecipeV4
  q : StripV4
  ε : HReal
  p : PlayV4 d q ε V
  z : G.R
  a : C.Bundle V V'

section Mono

variable {G : Scale} {κC κH : ErUpperMegaA.HX.Sig G}
    {C : CurveV4 G κC κH} {V : SpaceObjV4 G κC} {V' : HPrime → SpaceObjV4 G κH}
    {d : RecipeV4} {q : StripV4} {ε : HReal}

/-- Quota monotonicity, read on the V x V product gates. -/
theorem quota_mono {p : PlayV4 d q ε V} {a : C.Bundle V V'} {k K : ℝ} (i : k ≤ K)
    (h : p.Quota a k) : p.Quota a K := by
  have e : (std (k * premiumV4 q d) : HReal) ≤ std (K * premiumV4 q d) :=
    BalletV6.std_le (mul_le_mul_of_nonneg_right i (BalletV6.premium_pos d q).le)
  exact ⟨fun j lo hi => let ⟨R, g, c⟩ := h.gate j lo hi; ⟨R, g, c.trans e⟩,
    fun j lo hi => (h.ramp j lo hi).trans e,
    fun j s hi f => (h.jitter j s hi f).trans e⟩

/-- A product gate witness of the quota at the larger constant. -/
theorem gate_witness {p : PlayV4 d q ε V} {a : C.Bundle V V'} {k K : ℝ} (i : k ≤ K)
    (h : p.Quota a k) {j : ℕ} (lo : 0 < j) (hi : j ≤ d.N) :
    ∃ R : (prodObjV4 V V).Flag, p.Gate j R ∧
      feeV4 (C.bundlePair a) ε R ≤ std (K * premiumV4 q d) :=
  (quota_mono i h).gate j lo hi

end Mono

variable {α : Type*}

/-- The stadium conclusion at stage `x`: every seat performs with factor `K`. -/
def Stadium (seats : α → Set Slot) (m : ℝ) (x : α) (K : ℝ) : Prop :=
  ∀ s ∈ seats x, s.p.Perform s.a m K

/-- Eventual geometric flight of every seat: floor, packing and guides. -/
structure Lit (Slow : Filter α) (seats : α → Set Slot) : Prop where
  flight : ∀ᶠ x in Slow, ∀ s ∈ seats x,
    FloorV4 s.C s.V s.ε ∧ s.p.Packs s.z ∧ BalletV6.Guided s.p

/-- Eventual choreography: a quota constant `k` on the product gates, with
    the angle and the local analytical laws at the raised constant. -/
def Choreography (Slow : Filter α) (seats : α → Set Slot) (m wingK : ℝ) : Prop :=
  ∀ᶠ x in Slow, ∃ k : ℝ, 1 ≤ k ∧ ∀ s ∈ seats x,
    s.p.Quota s.a k ∧ s.p.Angle (max k wingK) ∧
      BalletV6.LocalLaws s.p s.a m (max k wingK)

/-- V6 form of `Lit.stadium`. The ballet input is the proved theorem
    `BalletV6.performance`, applied at the raised constant `max k wingK`. -/
theorem Lit.stadium {Slow : Filter α} {seats : α → Set Slot} {m wingK : ℝ}
    (mp : 0 < m) (r : Lit Slow seats) (c : Choreography Slow seats m wingK) :
    ∀ᶠ x in Slow, ∃ K : ℝ, 1 ≤ K ∧ Stadium seats m x K := by
  filter_upwards [r.flight, c] with x f h
  obtain ⟨k, pk, h⟩ := h
  have one : 1 ≤ max k wingK := pk.trans (le_max_left _ _)
  obtain ⟨K, pK, t⟩ := BalletV6.performance m mp (max k wingK) one
  refine ⟨K, pK, ?_⟩
  intro s hs
  obtain ⟨fl, pc, gd⟩ := f s hs
  obtain ⟨qt, an, lw⟩ := h s hs
  exact t s.p s.a fl pc an (quota_mono (le_max_left _ _) qt) gd lw

/-- The same stadium with the explicit V6 output factor. -/
theorem Lit.stadium_factor {Slow : Filter α} {seats : α → Set Slot} {m wingK : ℝ}
    (mp : 0 < m) (r : Lit Slow seats) (c : Choreography Slow seats m wingK) :
    ∀ᶠ x in Slow, ∃ k : ℝ, 1 ≤ k ∧
      Stadium seats m x (BalletV6.factor m (max k wingK)) := by
  filter_upwards [r.flight, c] with x f h
  obtain ⟨k, pk, h⟩ := h
  have one : 1 ≤ max k wingK := pk.trans (le_max_left _ _)
  refine ⟨k, pk, ?_⟩
  intro s hs
  obtain ⟨fl, pc, gd⟩ := f s hs
  obtain ⟨qt, an, lw⟩ := h s hs
  have fit : FitV4 s.p s.z (max k wingK) :=
    ⟨fl.small, fl.large, BalletV6.floor_wide fl, pc, an, one⟩
  obtain ⟨S, run⟩ := BalletV6.runV6 s.p fit gd
  exact BalletV6.perform lw mp one pc (quota_mono (le_max_left _ _) qt) run

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Arena
