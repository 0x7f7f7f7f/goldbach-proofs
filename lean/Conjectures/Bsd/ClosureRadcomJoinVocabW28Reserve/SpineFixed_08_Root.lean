import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_02_Effective
import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_07_Interfaces

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/BSD/RADCOM/{Hub/Spine,C09/Stage,C13/Stage,C15/StageProof}.
   The carrier is independent of the five public mathematical statements. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677

open SeedC03 (Coh)
open SeedC03.Sheet (UPTheory)
open SeedC04 (EvalTheory GoodSet)
open SeedC07 (QGroup Rotation PhaseRF)
open SeedEcTower (Tower)
open RadcomC06Faithful (Monster RRegular)
open RadcomC08Spine (HasTapes rotor PhasePriceTheory price)
open RadcomMegaC07C08 (Coords cohN curveTr PriceTheory KernelPriceBasic)
open MegaC14C15.Mix
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L

section
open OAI.NumberTheory.RankCircuits

/-- Both normalizations count precisely the same rational primes, including at x = 0. -/
theorem effective : PNT.Effective := unconditional_pntEffective

theorem scalarRamp (S : Set Nat.Primes) (h : Sᶜ.Finite) :
    Coarse (fun x => ramps S (fun _ _ => 1) x -
      4 * (Real.exp (x/2) + Real.exp (-x/2))) :=
  Scalar.bound effective S h

theorem analyticInput (h : TraceTask) : AnalyticInput where
  ramps {W a} ord := ⟨scalarRamp, h W a ord⟩

end

theorem curveTrace_eq (E : SeedEcTower.Curve) :
    tr ⟨E.a, E.b, E.disc⟩ = curveTr E := by
  funext p
  rfl

theorem rampOfOrder (trace : TraceTask) {E : SeedEcTower.Curve} {a : ℕ}
    (ord : BridgeLowerMega.HasOrder E.a E.b a) : RampLaw (curveTr E) a := by
  rw [← curveTrace_eq]
  exact (analyticInput trace).ramps (W := ⟨E.a, E.b, E.disc⟩) ord

section
variable [EvalTheory] [UPTheory]

/-- Simultaneous supply retains both colours, the common trace, all arities
    of the same masked calibration and the original price comparison. -/
def Prepared (T : Tower) [T.Bridge] : Prop :=
  ∃ (W : Coh) (_ : Coords W) (_ : W.Dense) (_ : W.Trimmed) (_ : Monster W)
    (_ : W.TorComplete) (_ : W.Scaled) (P : GoodSet) (_ : RRegular W P)
    (Y : TowerUnified.Tests T (cohN W)) (K : ℝ)
    (G : QGroup) (R : Rotation (W.evalBase P) G) (F : PhaseRF W P G),
    Book2Keep.Bookable2 W ∧ (∃ d, SeedC04.Sep.CatSep d (cohN W)) ∧ C07InputFixed P Y K ∧
    G.Full ∧ R.Haar ∧ R.Trace (curveTr T.E) ∧ F.Ready R ∧ F.fam.ρ = 1 ∧ FixedAllDet Y K R

theorem prepare [C07StageFixed] (supply : PhaseSupply)
    (T : Tower) [T.Laws] [T.Levels] [T.Bridge] : Prepared T := by
  obtain ⟨W, coords, dense, trimmed, monster, tor, scaled, P, reg, Y, K, book, sep, input⟩ :=
    supply T
  obtain ⟨G, R, F, full, haar, trace, ready, unit, primed⟩ := C07StageFixed.build input
  exact ⟨W, coords, dense, trimmed, monster, tor, scaled, P, reg, Y, K, G, R, F,
    book, sep, input, full, haar, trace, ready, unit, primed⟩

/-- The input to the actual-room step contains no order or rank assumption. -/
theorem packetOfPhase [PhasePriceTheory] [PriceTheory] [Phase.CollisionThm]
    (law : RotorLaws) (energy : Phase.EnergyStatement.{1})
    {t : Nat.Primes → ℤ} {a : ℕ} (ramp : RampLaw t a)
    {W : Coh} [W.Here] [W.Scaled] [W.TorComplete] {P : GoodSet} {G : QGroup}
    (full : G.Full) {R : Rotation (W.evalBase P) G} (trace : R.Trace t)
    {F : PhaseRF W P G} (ready : F.Ready R) :
    HasTapes (rotor R) ∧ LowerWaveFV1.PacketBound a (price (rotor R)).cost := by
  obtain ⟨tapes, eq, _⟩ := PhasePriceTheory.bridge ready.toPrefull
  letI : (rotor R).Law := law ready.rotation_haar
  letI : KernelPriceBasic (price (rotor R)) := (PriceTheory.spec (rotor R)).basic
  exact ⟨tapes, Phase.transfer (price (rotor R)) eq
    (energy ramp full trace (Phase.CollisionThm.collision ready))⟩

/-- Package the exact inputs of the calibration theorem before invoking it. -/
def RoomInput (T : Tower) [T.Bridge] (a : ℕ) : Prop :=
  ∃ (W : Coh) (_ : Coords W) (_ : W.Dense) (_ : W.Trimmed) (_ : Monster W)
    (_ : W.TorComplete) (_ : W.Scaled) (P : GoodSet) (_ : RRegular W P)
    (Y : TowerUnified.Tests T (cohN W)) (K : ℝ)
    (G : QGroup) (R : Rotation (W.evalBase P) G) (F : PhaseRF W P G)
    (r : C10.Room W G a),
    Book2Keep.Bookable2 W ∧ (∃ d, SeedC04.Sep.CatSep d (cohN W)) ∧ C07InputFixed P Y K ∧
    G.Full ∧ R.Haar ∧ R.Trace (curveTr T.E) ∧ F.Ready R ∧ F.fam.ρ = 1 ∧
    FixedAllDet Y K R ∧ HasTapes (rotor R) ∧ r.Φ = (rotor R).action ∧ r.Good

theorem realizeRoom [PhasePriceTheory] [PriceTheory] (law : RotorLaws)
    (rooms : RoomTask) {T : Tower} [T.Bridge] {a : ℕ} (ha : 0 < a)
    (ramp : RampLaw (curveTr T.E) a) (front : Prepared T) : RoomInput T a := by
  obtain ⟨coll, energy, liftRoom⟩ := @rooms inferInstance inferInstance
  obtain ⟨W, coords, dense, trimmed, monster, tor, scaled, P, reg, Y, K, G, R, F,
    book, sep, input, full, haar, trace, ready, unit, fixed⟩ := front
  obtain ⟨tapes, packet⟩ := packetOfPhase law energy ramp full trace ready
  letI : (rotor R).Law := law haar
  obtain ⟨r, same, good⟩ := liftRoom full (rotor R) ha packet
  exact ⟨W, coords, dense, trimmed, monster, tor, scaled, P, reg, Y, K, G, R, F, r,
    book, sep, input, full, haar, trace, ready, unit, fixed, tapes, same, good⟩

theorem realizeMix (descent : RoomDescent) (translate : Translate)
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {a : ℕ} (ha : 0 < a)
    (data : RoomInput T a) : RealizedMix T a := by
  obtain ⟨W, coords, dense, trimmed, monster, tor, scaled, P, reg, Y, K, G, R, F, r,
    book, sep, input, full, haar, trace, ready, unit, fixed, tapes, same, good⟩ := data
  obtain ⟨D, dc, dt, ds, dr, gs, hd, M, core, en, transfer, copies, sat, keep,
    scalars, rules, center, test⟩ :=
    descent T a ha W P Y K book sep input G R F full haar trace ready unit fixed tapes r same good
  have trn := translate (Ps := P) gs hd (canonical T) M copies (input.primes .E) sat
  have cfg : MegaC14C15.C15.Final T D P a :=
    ⟨ha, sat, keep, scalars, fun {p} hp => input.primes .E p hp,
      fun {p} hp => input.primes .M p hp⟩
  exact ⟨D, dc, dt, ds, P, dr, gs, hd, M, core, en, transfer, trn, cfg, rules, center, test⟩

end

end Conjectures.Bsd.SpineP677
end

/-- Prime carrier for the common declarations. -/
theorem Conjectures.Bsd.SpineP677.carrier677 :
    (∀ (n : ℕ), 677 ∣ n ^ 677 - n) := by
  intro n
  have hp : Nat.Prime 677 := by norm_num
  have : Fact (Nat.Prime 677) := ⟨hp⟩
  have hle : n ≤ n ^ 677 := Nat.le_self_pow (by norm_num) n
  have hcast : ((n ^ 677 - n : ℕ) : ZMod 677) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 677 - n) 677).mp hcast
