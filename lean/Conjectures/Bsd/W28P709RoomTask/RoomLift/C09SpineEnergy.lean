import Conjectures.Bsd.W28P709RoomTask.RoomLift.EnergyMesh
import Conjectures.Bsd.W28P709RoomTask.RoomLift.EnergyTwirl
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P03_C09Room
import Conjectures.Bsd.ClosureC08Persistence

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

open MeasureTheory Filter Topology Set Function
open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.RankLowerIndependentRational.Energy

open Conjectures.Bsd.LowerWaveFV1
namespace Model

variable {B : EvalBase} {G : QGroup} (m : Model B G)
variable {w r : ℝ} {P Q : Profile G} (T : Finset B.good)
def offset (T : Finset B.good) (w : ℝ) (P : Profile G) : ℝ :=
  w * P.comass - saved m.R T P P
lemma cell_increment {I : Band} {b : ℝ} (hi : I.ell ≤ step)
    (hp : P.Lsc) (hp' : ∀ z ∈ P.support, z.t ≤ I.lo)
    (hq : m.Can I (square Q) b) (hw : (P+Q).mass < w)
    (hr : m.h w P ≤ ↑(r + m.offset T w P : ℝ)) :
    m.h w (P+Q) ≤ ↑(r + b + m.offset T w (P+Q) : ℝ) := by
  have hQ : Local I Q := by simpa using hq.toLocal.root
  have hd : P ⊓ Q = 0 := by
    apply disjoint_iff.mp
    exact (Profile.disjoint_iff_support_disjoint ..).mpr
      (disjoint_left.mpr (fun z hz hz' => (hp' z hz).not_gt (hQ.supp hz').1))
  obtain ⟨x,hx⟩ := saved_le_some m.R P Q T
  let y : Z G := ⟨0,x⟩
  have hy : y.R = 1 := Real.exp_zero
  have hwp : P.mass < w :=
    lt_of_le_of_lt (by rw [Profile.mass_add]; linarith [Q.mass_nonneg]) hw
  have hpR : m.h w (P.rt y) = m.h w P := by
    rw [m.scaling.rt hp hwp, hy, EReal.coe_one, one_mul]
  obtain ⟨D,hD⟩ := (hQ.rt y).box
  have hc : m.c D (Q.rt y) ≤ ↑b := by
    rw [← m.ξ_box (hQ.rt y).lsc hD, m.ξ_rt hQ, hy, EReal.coe_one, one_mul]
    exact (m.ξ_le_A_square _).trans hq.bound
  have he := m.collision.collision (hp.rt y) (hQ.lsc.rt y)
    (by rw [← Profile.rt_inf, hd, Profile.rt_zero]) hD
    ((hc.trans_lt (EReal.coe_lt_top _)).ne)
    (by rw [← Profile.rt_add, Profile.mass_rt]; exact hw)
    (by rw [hpR]; exact (hr.trans_lt (EReal.coe_lt_top _)).ne) T
  rw [hpR, ← Profile.rt_add, m.scaling.rt (hp.add hQ.lsc) hw,
    Profile.comass_rt, hy, EReal.coe_one, one_mul, one_mul] at he
  rw [sub_eq_add_neg] at he
  refine he.trans ((add_le_add_left (add_le_add (add_le_add_left hr _) hc) _).trans ?_)
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_add,
      EReal.coe_le_coe_iff, offset, offset,
      saved_add_left, saved_add_right, Profile.comass_add]
  have hz : saved m.R T Q (P+Q) = 0 := by
    apply saved_vanish
    intro z hz v hv
    have hlo : I.lo < z.t := (hQ.supp hz).1
    have hhi : v.t < I.hi := by
      rw [Profile.support_add] at hv
      exact hv.elim (fun h => (hp' v h).trans_lt I.lo_lt_hi) (fun h => (hQ.supp h).2)
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    unfold Band.ell step at hi
    linarith
  rw [hz]
  unfold y
  linarith only [hx]
def Sep (P Q : Profile G) : Prop :=
  ∃ d : ℝ, (∀ z ∈ P.support, z.t ≤ d) ∧ ∀ z ∈ Q.support, d < z.t

open Mesh in
lemma mesh_increment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Finset B.good) (p q : Packet) (w r : ℝ),
      let P := p.profile G
      let Q := q.profile G
      Sep P Q → (P+Q).mass < w → m.h w P ≤ ↑(r + m.offset T w P : ℝ) →
      m.h w (P+Q) ≤ ↑(r + C * q.δ^2 + m.offset T w (P+Q) : ℝ) := by
  obtain ⟨c,hc,h⟩ := budget m
  refine ⟨25*c, by positivity, ?_⟩
  intro T p q w r P Q hs hw hr
  obtain ⟨d,hp,hq⟩ := hs
  let X n := P + partialSum d Q n
  let b (n : ℕ) := load (cell d n) q ^ 2 * c
  have hX (n : ℕ) :
      (X n).Lsc ∧ m.h w (X n) ≤
        ↑(r + (∑ i ∈ Finset.range n, b i) + m.offset T w (X n) : ℝ) := by
    induction n with
    | zero =>
      simp only [X, partial_zero, add_zero, Finset.range_zero, Finset.sum_empty]
      exact ⟨p.lsc_profile G, hr⟩
    | succ n ih =>
      have he : X (n+1) = X n + Q.piece (cell d n).strip := by
        simp only [X, partial_succ, add_assoc]
      rw [he, Finset.sum_range_succ, ← add_assoc]
      have hi := (cell_ell d n).le
      have hB := h (cell d n) hi q
      refine ⟨ih.1.add (by simpa [Q] using hB.toLocal.root.lsc),
        m.cell_increment T hi ih.1 ?_ hB ?_ ih.2⟩
      · intro z hz
        simp only [X, Profile.support_add, mem_union] at hz
        rw [cell_lo]
        rcases hz with hz|hz
        · exact (hp z hz).trans ((edge_zero d).symm.le.trans
            ((edge_strictMono d).monotone (Nat.zero_le _)))
        · exact le_of_not_ge fun hn => hz (partial_out d Q n hn)
      · rw [← he]
        exact (Profile.mass_mono (add_le_add_right (partial_le d Q _) _)).trans_lt hw
  obtain ⟨n,hn⟩ := partial_end d Q hq
  have ha : (X n) =ᵐ[kappa G] (P+Q : Profile G) := by
    filter_upwards [hn] with z hz
    simp only [X, Profile.add_apply, hz]
  have he : m.offset T w (X n) = m.offset T w (P+Q) := by
    have hec : (X n).comass = (P+Q).comass :=
      integral_congr_ae (ha.mono fun z hz => congrArg (z.R * ·) hz)
    rw [offset, offset, hec, saved_congr _ _ ha ha]
  rw [← m.collision.ae ha ((P+Q).mass_nonneg.trans_lt hw), ← he]
  refine (hX n).2.trans (EReal.coe_le_coe (add_le_add_left (add_le_add_right ?_ _) _))
  simp only [b, ← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (sum_load_sq ..) hc).trans_eq (by ring)
def mainTerm (a : ℕ) (w : ℝ) (p : Packet) : ℝ :=
  (w-p.mass) * p.comass + a * ‖p.q‖^2
lemma offset_add (hG : G.Full) (a : ℕ) (p q : Packet) (w : ℝ) :
    m.offset T w (p.profile G + q.profile G) =
      m.offset T w (p.profile G) - mainTerm a w p + mainTerm a w (p+q) +
        defect m.R T a q q / 2 + defect m.R T a p q := by
  simp only [offset, Profile.comass_add, p.comass_profile hG, q.comass_profile hG,
    saved_add_left, saved_add_right, mainTerm, defect, Packet.mass_add, Packet.comass_add,
    Packet.q_add, norm_add_sq_real, real_inner_self_eq_norm_sq]
  ring

variable {tr : Nat.Primes → ℤ} {a : ℕ}
lemma increment (hramp : RampLaw tr a) (hG : G.Full) (hR : m.R.Trace tr) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p q : Packet) (w r : ℝ),
      Sep (p.profile G) (q.profile G) → p.mass + q.mass < w →
      m.h w (p.profile G) ≤ ↑(r + mainTerm a w p : ℝ) →
      m.h w ((p+q).profile G) ≤ ↑(r + mainTerm a w (p+q) + C * (q.δ^2 + p.δ*q.δ) : ℝ) := by
  obtain ⟨C,hC,h⟩ := m.mesh_increment
  obtain ⟨D,hD,hd⟩ := defect_bound hramp hG hR
  refine ⟨C+D, by positivity, fun p q w r hs hw hr => ?_⟩
  obtain ⟨T,h₁,h₂⟩ := ((hd q q).and (hd p q)).exists
  rw [Packet.profile_add]
  have hw' : (p.profile G + q.profile G).mass < w := by
    rwa [Profile.mass_add, p.mass_profile hG, q.mass_profile hG]
  have he := h T p q w (r + mainTerm a w p - m.offset T w (p.profile G)) hs hw'
    (by rwa [sub_add_cancel])
  rw [m.offset_add T hG a] at he
  apply he.trans
  rw [EReal.coe_le_coe_iff]
  linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).2,
    mul_nonneg hC (mul_nonneg p.δ_nonneg q.δ_nonneg), mul_nonneg hD (sq_nonneg q.δ)]
lemma packetBound (hramp : RampLaw tr a) (hG : G.Full) (hR : m.R.Trace tr) :
    PacketBound a m.h := by
  obtain ⟨C,hC,h⟩ := m.increment hramp hG hR
  refine ⟨C,hC,?_⟩
  intro p t ht d
  let w := t+p.mass
  have hw : p.mass < w := by dsimp [w]; linarith
  have hw' : 0 < w := p.mass_nonneg.trans_lt hw
  have hu : d ≤ ↑(mainTerm a w p + C*p.δ^2 : ℝ) := by
    obtain ⟨l,hl⟩ := ((p.profile G).isCompact_closure_support.image Z.continuous_t).bddBelow
    have hs : Sep ((0 : Packet).profile G) (p.profile G) := by
      refine ⟨l-1, by simp, fun z hz => ?_⟩
      have : l ≤ z.t := hl ⟨_,subset_closure hz,rfl⟩
      linarith
    simpa [d,w] using h 0 p w 0 hs (by simpa using hw)
      (by simp [m.collision.zero hw', mainTerm])
  have hb : d ≠ ⊥ :=
    ((EReal.bot_lt_coe _).trans_le (m.scaling.lower (p.lsc_profile G)
      (show (p.profile G).mass < w by rwa [p.mass_profile hG]))).ne'
  have ht' : d ≠ ⊤ := (hu.trans_lt (EReal.coe_lt_top _)).ne
  let r := d.toReal - mainTerm a w p
  have he : d = ↑(r + mainTerm a w p : ℝ) := by
    rw [show r = _ from rfl, sub_add_cancel, EReal.coe_toReal ht' hb]
  rw [he, EReal.coe_le_coe_iff] at hu
  refine ⟨hb, ht', ?_⟩
  rw [show d.toReal - t * p.comass - a * ‖p.q‖^2 = r by
    simp only [r, mainTerm, w]; ring]
  refine ⟨?_, by linarith only [hu]⟩
  obtain ⟨u,hu⟩ := ((p.profile G).isCompact_closure_support.image Z.continuous_t).bddAbove
  have htend : Tendsto (fun e => r + C * (e^2 + p.δ * e)) (𝓝[>] 0) (𝓝 r) := by
    have hc : Continuous (fun e => r + C * (e^2 + p.δ * e)) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Ioi 0) (x := 0)
  apply ge_of_tendsto htend
  filter_upwards [Ioo_mem_nhdsGT ht] with e hε
  obtain ⟨q,hq,-,hd,hm,hs⟩ := Packet.exists_small_right G (-p.q) hε.1 u
  have hsep : Sep (p.profile G) (q.profile G) :=
    ⟨u,fun z hz => hu ⟨_,subset_closure hz,rfl⟩, fun _ hz => hs hz⟩
  have hwq : p.mass + q.mass < w := by unfold w; linarith [hε.2]
  have hl : ↑(mainTerm a w (p+q)) ≤ m.h w ((p+q).profile G) := by
    have hl := m.scaling.lower ((p+q).lsc_profile G)
      (show ((p+q).profile G).mass < w by rwa [Packet.mass_profile _ hG, Packet.mass_add])
    rw [Packet.mass_profile _ hG, Packet.comass_profile _ hG] at hl
    rw [mainTerm, Packet.q_add, hq, add_neg_cancel, norm_zero]
    simpa using hl
  have h1 := EReal.coe_le_coe_iff.mp (hl.trans (h p q w r hsep hwq he.le))
  refine le_trans (show 0 ≤ r + C * (q.δ^2 + p.δ * q.δ) by linarith only [h1]) ?_
  have := p.δ_nonneg
  have := q.δ_nonneg
  gcongr

end Model
theorem numeric : Statement := by
  intro tr a G B R h c hramp hG hR hC hS
  exact Model.packetBound ⟨R,h,c,hC,hS⟩ hramp hG hR

end Conjectures.Bsd.RankLowerIndependentRational.Energy


namespace Conjectures.Bsd.RankLowerIndependentRational

open Filter Set Topology
open SeedC03 (Coh)
open SeedC03.Sheet (UPTheory)
open SeedC04 (EvalTheory GoodSet)
open SeedC07 (QGroup Z EvalBase Rotation PhaseRF)
open SeedC08 (Profile)
open LowerWaveFV1 (Packet Price Charge CollisionLaw PacketBound)
open RadcomC06Faithful (Monster)
open RadcomC08Spine (Rotor KernelPrice PhasePriceTheory HasTapes price rotor)
open RadcomMegaC07C08 (KernelPriceBasic PriceTheory curveTr)

namespace Phase

/-- The collision law of the phase price at the ready rotation (C07/E/Collision). -/
class CollisionThm [EvalTheory] : Prop where
  collision {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G} (ready : F.Ready R) :
    CollisionLaw R F.h (fun B => F.charge B 0)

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

/-- Equality of costs on lower semicontinuous profiles transfers the
scaling law and the packet bound (C09/Stage, `transfer`). -/
theorem transfer {G : QGroup} {h : Price G} (k : KernelPrice G) [basic : KernelPriceBasic k]
    {a : ℕ} (eq : ∀ w, ∀ {P : Profile G}, P.Lsc → h w P = k.cost w P)
    (pb : Energy.ScalingLaw h → PacketBound a h) : PacketBound a k.cost := by
  have hs : Energy.ScalingLaw h := by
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
  obtain ⟨C, hC, hb⟩ := pb hs
  refine ⟨C, hC, ?_⟩
  intro p t ht
  rw [← eq _ (Packet.lsc_profile G p)]
  exact hb p ht

/-- The packet bound for the actual rotor price, from the proved energy
statement `Energy.numeric` and the two coarse ramp estimates. -/
theorem bound [EvalTheory] [PhasePriceTheory] [PriceTheory] [CollisionThm]
    {t : Nat.Primes → ℤ} {a : ℕ} (ramp : RampLaw t a)
    {W : Coh} [W.Here] [W.Scaled] [W.TorComplete] {P : GoodSet} {G : QGroup}
    (full : G.Full) {R : Rotation (W.evalBase P) G} (trace : R.Trace t)
    {F : PhaseRF W P G} (ready : F.Ready R) :
    HasTapes (rotor R) ∧ PacketBound a (price (rotor R)).cost := by
  obtain ⟨tapes, eq, _⟩ := PhasePriceTheory.bridge ready.toPrefull
  letI : (rotor R).Law := ClosureC08PersistenceAux.rotor_law ready.rotation_haar
  letI : KernelPriceBasic (price (rotor R)) := (PriceTheory.spec (rotor R)).basic
  exact ⟨tapes, transfer (price (rotor R)) eq
    (Energy.numeric ramp full trace (CollisionThm.collision ready))⟩

end Phase

/-- The analytic trace and the C07 trace count points of the same model. -/
theorem curveTrace_eq (E : SeedEcTower.Curve) :
    tr ⟨E.a, E.b, E.disc⟩ = curveTr E := by
  funext p
  rfl

theorem rampOfPatchOrder (input : AnalyticInput) {E : SeedEcTower.Curve} {a : ℕ}
    (ord : PatchC09C13Faithful.HasOrder E.a E.b a) : RampLaw (curveTr E) a := by
  rw [← curveTrace_eq]
  exact input.ramps (W := ⟨E.a, E.b, E.disc⟩) ord

/-- The remaining C09/C10 construction: the Weaver link, the sky laws and
matrix law, and the actual good room realizing the rotor action, all from
the packet bound (C09/Star/Service, C09/Volume/LawService, C10/Actual/Service).
No neutral room, order or rank oracle is assumed. -/
def RoomLift [UPTheory] : Prop :=
  ∀ {W : Coh} [W.Here] [W.Dense] [W.Trimmed] [Monster W] [W.Scaled] [W.TorComplete]
    {G : QGroup}, G.Full → ∀ (R : Rotor W G) [R.Law] [HasTapes R]
    {a : ℕ}, 0 < a → PacketBound a (price R).cost →
      ∃ r : PatchC09C13Faithful.C10.Room W G a, r.Φ = R.action ∧ r.Good

/-- The faithful C09 spine with the energy estimate discharged. -/
theorem spineOfRoomLift [EvalTheory] [UPTheory] [PhasePriceTheory] [PriceTheory]
    [Phase.CollisionThm] (input : AnalyticInput) (liftRoom : RoomLift) :
    PatchC09C13Faithful.C09.Spine := by
  constructor
  intro E a ha ord W here dense trimmed monster scaled tor P G full R trace ready
  obtain ⟨F, hF⟩ := ready
  obtain ⟨tapes, packet⟩ :=
    Phase.bound (rampOfPatchOrder input (E := E) ord) full trace hF
  letI : (rotor R).Law := ClosureC08PersistenceAux.rotor_law hF.rotation_haar
  exact ⟨tapes, liftRoom full (rotor R) ha packet⟩

end Conjectures.Bsd.RankLowerIndependentRational
