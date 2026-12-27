import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_02b_Bounds
import Conjectures.Bsd.ClosureLowerWaveFV1.M01C09EnergySkyWeaver
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P03_C09Room
import Conjectures.Bsd.ClosureStage3AxisFoundation

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
BSD/RADCOM/C09/{Energy/Input,Energy/Statement,Stage} and C07/E/Collision.
The open-interval packet lower semicontinuity proof follows the merged
WavefC09EnergyTransfer proof. Only its profile argument is used here. -/

noncomputable section

namespace Conjectures.Bsd.SpineP677.Phase

open Filter Set Topology
open scoped Quaternion RealInnerProductSpace
open SeedC03 (Coh)
open SeedC04 (EvalTheory GoodSet)
open SeedC07 (QGroup Z EvalBase Rotation PhaseRF)
open SeedC08 (Profile)
open LowerWaveFV1 (Wave Packet Price Charge CollisionLaw PacketBound)
open RadcomC08Spine (KernelPrice PhasePriceTheory HasTapes rotor price)
open RadcomMegaC07C08 (KernelPriceBasic PriceTheory)

universe u

/-- The translation here is the pullback along multiplication by the inverse. -/
structure Scaling {G : QGroup} (h : Price G) : Prop where
  lower {P : Profile G} (hP : P.Lsc) {w : ℝ} (hw : P.mass < w) :
    ↑((w - P.mass) * P.comass : ℝ) ≤ h w P
  rt {P : Profile G} (hP : P.Lsc) {w : ℝ} (hw : P.mass < w) (y : Z G) :
    h w (P.rt y) = ↑y.R * h w P
  scale {P : Profile G} (hP : P.Lsc) {w : ℝ} (hw : P.mass < w) {r : ℝ} (hr : 0 < r) :
    h (r*w) (P.scale r) = ↑(r^2 : ℝ) * h w P

/-- The two coarse ramp estimates enter the packet bound at the evaluation
base universe of the actual rotation. -/
def EnergyStatement : Prop :=
  ∀ ⦃t : Nat.Primes → ℤ⦄ ⦃a : ℕ⦄ ⦃G : QGroup⦄ ⦃B : EvalBase.{u}⦄
    ⦃R : Rotation B G⦄ ⦃h : Price G⦄ ⦃c : Charge G⦄,
    RampLaw t a → G.Full → R.Trace t → CollisionLaw R h c → Scaling h → PacketBound a h

class CollisionThm [EvalTheory] : Prop where
  collision {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G} (ready : F.Ready R) :
    CollisionLaw R F.h (fun B => F.charge B 0)

private theorem waveLsc (G : QGroup) (w : Wave) : (w.profile G).Lsc := by
  have hc : Continuous (w.density (G := G)) := by
    unfold Wave.density Wave.harmonic
    exact ((Real.continuous_exp.comp (Z.continuous_t.neg.div_const 2)).mul
      (continuous_const.add (continuous_const.mul
        (continuous_inner.comp
          ((continuous_subtype_val.comp Z.continuous_g).prodMk continuous_const))))).div_const _
  have ho : IsOpen (Z.t (G := G) ⁻¹' w.I) := isOpen_Ioo.preimage Z.continuous_t
  intro z b hb
  change b < (Z.t ⁻¹' w.I).indicator w.density z at hb
  by_cases hz : z ∈ Z.t ⁻¹' w.I
  · rw [indicator_of_mem hz] at hb
    filter_upwards [ho.mem_nhds hz, hc.continuousAt.eventually (Ioi_mem_nhds hb)] with x hx h
    change b < (Z.t ⁻¹' w.I).indicator w.density x
    rwa [indicator_of_mem hx]
  · rw [indicator_of_notMem hz] at hb
    exact Eventually.of_forall fun x => hb.trans_le ((w.profile G).nonneg x)

theorem packetLsc (G : QGroup) (p : Packet) : (p.profile G).Lsc := by
  induction p using Multiset.induction_on with
  | empty =>
    change LowerSemicontinuous (fun _ : Z G => (0 : ℝ))
    exact lowerSemicontinuous_const
  | cons w p ih =>
    unfold Packet.profile Packet.fold
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact LowerSemicontinuous.add (waveLsc G w) ih

private theorem rtLsc {G : QGroup} {P : Profile G} (hp : P.Lsc) (z : Z G) :
    (P.rt z).Lsc := by
  intro x b hb
  exact (Homeomorph.mulRight z⁻¹).continuous.continuousAt.eventually
    (hp (x * z⁻¹) b hb)

private theorem scaleLsc {G : QGroup} {P : Profile G} (hp : P.Lsc)
    {r : ℝ} (hr : 0 < r) : (P.scale r).Lsc := by
  intro z b hb
  rw [Profile.scale_apply_of_nonneg _ hr.le] at hb
  have h : b / r < P z := (div_lt_iff₀ hr).mpr (by rwa [mul_comm])
  filter_upwards [hp z (b/r) h] with x hx
  rw [Profile.scale_apply_of_nonneg _ hr.le, mul_comm]
  exact (div_lt_iff₀ hr).mp hx

/-- Lower semicontinuous equality suffices for scaling and for the evaluation
of every packet, including the empty packet. -/
theorem transfer {G : QGroup} {h : Price G} (k : KernelPrice G) [basic : KernelPriceBasic k]
    {a : ℕ} (eq : ∀ w, ∀ {P : Profile G}, P.Lsc → h w P = k.cost w P)
    (pb : Scaling h → PacketBound a h) : PacketBound a k.cost := by
  have hs : Scaling h := by
    constructor
    · intro P hp w _
      rw [eq w hp]
      exact basic.lower hp w
    · intro P hp w _ y
      rw [eq w (rtLsc hp y), eq w hp]
      exact basic.rt hp w y
    · intro P hp w _ r hr
      rw [eq _ (scaleLsc hp hr), eq w hp]
      exact basic.scale hp w hr
  obtain ⟨C,hC,hb⟩ := pb hs
  refine ⟨C,hC,?_⟩
  intro p t ht
  rw [← eq _ (packetLsc G p)]
  exact hb p ht

end Conjectures.Bsd.SpineP677.Phase
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
BSD/RADCOM/{C14/SimultaneousReturns,C15/Stage,Hub/Spine}, using the p661 frame and ClosureMegaC15Stage. -/

noncomputable section

namespace Conjectures.Bsd.SpineP677

open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L

/-- Shape of the data at the exit of C13, with the same gauge and literal
base sections as the arithmetic estimates. The coordinate system is shared
by the mixed action and the final arithmetic assumptions. -/
def RealizedMix (T : Tower) [T.Bridge] (a : ℕ) : Prop :=
  ∃ (W : Coh) (_ : MegaC14C15.Coh.Coords W) (_ : W.TorComplete) (_ : W.Scaled)
    (Ps : GoodSet) (_ : MegaC14C15.Coh.RRegular W Ps)
    (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (M : Mix T W a),
    Core M gs hd (canonical T) ∧ Energy M ∧ Transfer M gs ∧ Translates gs M Ps ∧
    C15.Final T W Ps a ∧ AdmissibleRules gs (canonical T) ∧
    CenterBounds T a gs ∧ TestAdmissible a gs

end Conjectures.Bsd.SpineP677
end
end
