import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV07
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV05PrimerAndActivationExact
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationUpper.AU05FinishCostToProof
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaPulseVerbatim.PV04Burst

/-! Charged screen transport and activation.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
(ShaAV/SF/Activation/Day, Proof), and from the private adjustment proof
in CrossAccessExact.C04TransportAndEstimates. Copyright (c) OpenAI.
SPDX-License-Identifier: Apache-2.0 -/

noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvArenaV2.Jets


namespace Conjectures.Bsd.ShaAvActivationPrimer

variable {u : ParamV} {d : ActDataV u}

open ShaAvImpossibleV1.AR ShaInitialV2.Fixed PriceFixed PriceFixed.Fsq
open ShaOpsExactSupportsFull ShaOpsExactSupportsFull.Cross ShaAccessExact
open ShowCurtain FsRebuildFixed.FSBase FsRebuildFixed.FsFlow FsRebuildFixed.TapeExtra
open Stage Stage.Obj Function Filter

namespace Charged
variable {D : Script} [TapeTheoryFull]

private theorem adjustBop {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (H : ScCurrent S Good view B) (s : S.menu) (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) {T : D.Bop}
    (ht : scriptBopRat D T)
    (hcomm_pow : ∀ d : ℝ, ((S.slot s).hot u T).comp ((S.slot s).power u d) =
      ((S.slot s).power u d).comp ((S.slot s).hot u T))
    (hstab_view : ∀ m ∈ B, ((S.slot s).act T).map (view s m.X) ≤ view s m.X)
    {L K : ((S.slot s).loc u).Lat}
    (hL : ((S.slot s).hot u T).Sends L K) :
    ((S.slot s).hot u T).Sends (scAdjust S view B s u L) (scAdjust S view B s u K) := by
  induction B with
  | nil => exact hL
  | cons m B ih =>
    have ih' := ih ⟨H.core, fun a ha => H.active a (List.mem_cons_of_mem _ ha),
        fun a ha => H.good a (List.mem_cons_of_mem _ ha)⟩
      (fun a ha => hstab_view a (List.mem_cons_of_mem _ ha))
    rw [scAdjust_cons, scAdjust_cons]
    split_ifs
    · intro x hx
      have hstab : ((S.slot s).act T).map (scGuard S view s m u) ≤ scGuard S view s m u := by
        rw [scGuard, Hom.map_sup]
        refine sup_le ((hstab_view m (List.mem_cons_self ..)).trans le_sup_left) ?_
        change ((S.slot s).act T).map (((S.slot s).pr {τ | scHere D u τ ≠ m.v}).range) ≤ _
        rw [Hom.range, ← Hom.comp_map]
        have hm1 := (S.slot s).act_mul ht (sc_rat_proj D {τ | scHere D u τ ≠ m.v})
        have hm2 := (S.slot s).act_mul (sc_rat_proj D {τ | scHere D u τ ≠ m.v}) ht
        have hce : T * scriptProj D {τ | scHere D u τ ≠ m.v} =
            scriptProj D {τ | scHere D u τ ≠ m.v} * T := by
          funext τ; simp only [Pi.mul_apply, sc_proj_apply]; split_ifs <;> simp
        rw [← hm1, hce, hm2, Hom.comp_map]
        exact (((S.slot s).pr _).map_mono le_top).trans le_sup_right
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
      refine AddSubgroup.mem_sup.mpr ⟨_, ⟨ih' ha.1,
        ((S.slot s).sync ht 0 0 u).carries hstab ha.2⟩, _, ?_, by rw [map_add]⟩
      change (S.slot s).power u (-m.d) ((S.slot s).hot u T b) ∈ scAdjust S view B s u K
      have hc := DFunLike.congr_fun (hcomm_pow (-m.d)) b
      dsimp only [Tower.Hom.comp_apply] at hc
      rw [← hc]
      exact ih' hb
    · exact ih'

variable [FlagTheory.{1}]

lemma gates_send {S : FoldedSqFull D} {p : Nat.Primes}
    (R : Dose S p) (s : S.menu) (v : ShaAvImpossibleV1.FinPlace D.K)
    (hv : Unram D.K v.1) (full : PlateFullFixed D (S.slot s))
    (g : D.Br → Gate) (hg : ∀ σ, R.Fixed (g σ)) :
    ((S.slot s).hot v (gatesFixed D g)).Sends
      (ShaOpsSweetspotV2.basesWithFull S R.hist s v)
      (ShaOpsSweetspotV2.basesWithFull S R.hist s v) := by
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.fits
  have ht := gatesFixed_rat D g
  rw [show ShaOpsSweetspotV2.basesWithFull S R.hist s v =
        scAdjust S.toSquareFull S.view R.hist s v ((S.slot s).base v) from adjust_eq S R.hist s v _]
  refine adjustBop R.current s v ht ?_ ?_ (plate_sends_base_unram_fixed full ht hv
    (sc_bop_integralAtFixed_of_good D (fun σ => (op_good_gate (S := D.S) (K := D.K)
      (Fits.large D.S (n := D.n)) (g σ)).1) (VPlaceRep v.2)))
  · intro z
    have hm := scriptBopRat_lift (script_rat_pow D v.1 z)
    rw [Board.power, ← board_hot_mul (S.slot s).toBoard v ht hm,
      ← board_hot_mul (S.slot s).toBoard v hm ht]
    congr 1
    funext σ
    exact (script_scalar_commute (script_scalar_pow D v.1 z) _).eq.symm
  · intro m hm
    have hgood := R.stored.good m hm
    refine ShaActivationLower.Channels.act_map_le (S.slot s).toBAction (S.tie.split s hgood) ht ?_
    intro σ
    have hgate := op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) (g σ)
    have he := (S.tie.show_grade s hgood hgood hgate.1).2
    rw [sup_eq_right.mpr (R.gate_on_hist (hg σ) m hm)] at he
    exact sup_eq_right.mp he.symm

variable {W : WC (scriptWt D)} [W.Sound] {s : Stamp}

lemma trace_route (P : Board D W s) (v : ShaAvImpossibleV1.FinPlace D.K)
    (L : (P.loc v).Lat) (r : ℝ) (hr : 0 ≤ r)
    (g : D.Br → Gate) (hg : (P.hot v (gatesFixed D g)).Sends L L)
    (hi : (P.hot v (gatesFixed D g⁻¹)).Sends L L)
    (screen : F P.obj.Cut → F (L.window (L.down r)).Cut)
    (hc : ∀ x t, cut (screen x) t = (P.red v (cut x t)).cut L (L.down r))
    (x y : F P.obj.Cut) :
    dist (screen (routeFixed P.toBAction g x)) (screen (routeFixed P.toBAction g y)) =
      dist (screen x) (screen y) := by
  let f := (P.hot v (gatesFixed D g)).win hg (hg.down r)
  let t := (P.hot v (gatesFixed D g⁻¹)).win hi (hi.down r)
  have inv : LeftInverse t f := by
    intro z
    obtain ⟨a,rfl⟩ := L.cls_surj (L.down r) z
    dsimp only [t,f]
    rw [Tower.Hom.win_cls, Tower.Hom.win_cls]
    apply congrArg (L.cls (L.down r))
    apply Subtype.ext
    have e := board_hot_mul P v (gatesFixed_rat D g⁻¹) (gatesFixed_rat D g)
    rw [← gatesFixed_mul, inv_mul_cancel, gatesFixed_one, board_hot_one] at e
    exact DFunLike.congr_fun e.symm a.val
  have hf : Bijective f := ⟨inv.injective, Hom.range_eq_top.mp
    (eq_of_len_eq le_top (Hom.len_map_of_injective inv.injective ⊤))⟩
  let tr (X : P.obj.Cut) := (P.red v X).cut L (L.down r)
  have length (X : P.obj.Cut) : len (tr X) = r * len X := by
    have h : (P.red v X).rank = len X := WC.Sound.rank_red (P.can 0) _ _
    unfold tr
    rw [Tower.Sub.len_cut_down _ _ hr, W.unit, one_mul, h, mul_comm]
  have eq (X : P.obj.Cut) : f.map (tr X) = tr ((P.act (gatesFixed D g)).map X) := by
    have le : f.map (tr X) ≤ tr ((P.act (gatesFixed D g)).map X) := by
      intro _ hy
      obtain ⟨z,hz,rfl⟩ := Hom.mem_map.mp hy
      obtain ⟨a,ha,rfl⟩ := Tower.Sub.mem_cut.mp hz
      refine Tower.Sub.mem_cut.mpr ⟨⟨_, hg a.2⟩,
        WC.Sound.carries (P.sync (gatesFixed_rat D g) 0 0 v) le_rfl ha, ?_⟩
      exact (Tower.Hom.win_cls ..).symm
    refine eq_of_len_eq le ((len_mono le).antisymm ?_)
    rw [Hom.len_map_of_injective hf.1, length, length]
    exact mul_le_mul_of_nonneg_left ((P.act _).len_map_le X) hr
  have e (z) : screen (routeFixed P.toBAction g z) = ShaActivationUpper.warp f (screen z) := by
    apply cut_ext'
    intro a
    rw [hc, cut_routeFixed, ShaActivationUpper.cut_warp hf, hc]
    exact (eq _).symm
  rw [e, e, ShaActivationUpper.dist_warp]

end Charged

local instance NF8 (a : ActDataV u) : NumberField a.K := a.nf
local instance Gal8 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance Idx8 (a : ActDataV u) : NSA.HIdx a.S := a.idx
variable [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]

theorem safe (c : SceneVExact d) (full : FullScene c) : c.ScreenSafe := by
  letI := c.S.sound
  intro m g hg x y
  let v : ShaAvImpossibleV1.FinPlace d.script.K := ⟨d.arena.p, VPlace.mk m⟩
  exact Charged.trace_route c.P.toBoard v
    (ShaOpsSweetspotV2.basesWithFull c.S.toFoldedSqFull c.dose.hist c.slot v)
    (bigP u) (bigP_pos u).le g
    (Charged.gates_send c.dose c.slot v d.arena.unram (full c.slot) g
      (fun σ => c.dose_fixed _ (hg σ)))
    (Charged.gates_send c.dose c.slot v d.arena.unram (full c.slot) g⁻¹
      (fun σ => c.dose_fixed _ (c.l.safe.inv_mem (hg σ))))
    (c.screen m) (c.cut_screen m) x y

open ShaOpsExactSupportsFull.Assembly ShaAvImpossibleV1.Terminal

/-- The remaining estimates before the two summands are integrated. -/
def CostEstimate (kit : Jets.MatrixKitV d) : Prop :=
  ∀ (c : SceneVExact d), FullScene c → c.Tensor →
    (plans d c.q).ticket c.S.fee ≤ scale c.q * u.L ^ 4 →
    ∀ {Y Z}, c.Primer (vouchers d c.q).w kit.arch (vouchers d c.q).N Y Z →
      PrintBounds kit c (vouchers d c.q) Z

def MotionEstimate (kit : Jets.MatrixKitV d) : Prop :=
  ∀ (c : SceneVExact d), FullScene c → c.Tensor →
    ∀ {Y Z}, c.Primer (vouchers d c.q).w kit.arch (vouchers d c.q).N Y Z →
      SwitchBounds kit c (vouchers d c.q) Y Z

theorem active_on_gauge [PrimerTheoryV] [PulseTheoryV] (kit : Jets.MatrixKitV d)
    (cost : CostEstimate kit) (motion : MotionEstimate kit)
    (c : SceneVExact d) (full : FullScene c) (tensor : c.Tensor)
    (bill : (gaugeAccount d).bill c.q c.S.fee ≤ 21) : c.Active :=
  activeV kit c (vouchers d c.q) (plans d c.q) tensor bill (safe c full)
    (cost c full tensor) (motion c full tensor)

section Access
variable {a : ActDataV u} {n k : ℕ}
variable (x : ExperimentV a n k) (S : ModelFull a.script)
local instance sound8 (T : ModelFull a.script) : T.W.Sound := T.sound

/- Specialization of C05.ExperimentV.won to one square, following
upstreamport's AV05.won_on_model. The pinned snapshot predates this lemma. -/
set_option maxRecDepth 4096 in
private lemma winFull (t : ℚ) (hfull : ∀ s, PlateFullFixed a.script (S.slot s))
    (regular : ∀ s, MaskRegular S.toFoldedSqFull s)
    {d : ℝ} (hd : 0 < d) (thin : d ≤ scale t / 10)
    {q : Nat.Primes} (h : x.HasHarvest S t) (hq : q ≠ a.arena.p) :
    (x.projection S hd q).Won (x.signal S)
      ((hereV (a := a) S).leaf (x.test (hereV (a := a) S)) t) (targetV u) := by
  obtain ⟨s,R,cash,M,N,near,hν,hw,fixed,fee,hm,hn,ahead⟩ := h
  obtain ⟨r⟩ := report_of_full R s hfull (regular s) hq hd (period_pos u)
  refine ahead.won (scale_pos t) _ (len_signalV _ x.l)
    (r.simple hm) (r.good hm) (fun i => r.simple (hn i)) (fun i => r.good (hn i))
    (near.close _ ((r.near hm).trans ?_) ?_) ?_
    (fun i b => x.cost_le S s R t hd thin r hν hm (hn i) i b (fixed i b))
  · exact mul_le_mul_of_nonneg_left ((add_le_add_right thin s.val.width).trans hw)
      (Real.sqrt_nonneg d)
  · intro y z
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
    rw [mul_pow, Real.sq_sqrt hd.le]
    exact push_dist_sq_le (grade_toPush (x.projection S hd q).grade) y z
  · rw [mul_comm]
    refine le_trans ?_ (r.signal hm (x.cheap_signal S) (len_signalV _ x.l))
    rw [fee, zero_add]
    exact le_rfl

/-- The account is chosen before the model. The parameter of the bill is a
rational trial label, whereas the index of readiness is a prepared offset. -/
theorem activate_from_gaugeOpening_of_estimates [PrimerTheoryV] [PulseTheoryV]
    (d : ActDataV u) (kit : Jets.MatrixKitV d)
    (cost : CostEstimate kit) (motion : MotionEstimate kit) :
    ∃ ac : GaugeAccountV d, ∀ S : ModelFull d.script, targetMenu ≤ S.menu →
      (∀ s, PlateFullFixed d.script (S.slot s)) →
      (∀ s, MaskRegular S.toFoldedSqFull s) →
      TensorModel (hereV (a := d) S) →
      ∀ q : d.arena.Offsets, d.arena.Prepared q →
        ReadyV (hereV (a := d) S) q ac.bill := by
  refine ⟨gaugeAccount d, fun S menu full regular tensor q prep => ExperimentV.ready prep ?_⟩
  intro n k x req
  obtain ⟨δ,hδ,thin⟩ := narrowV req
  refine ⟨x.family S hδ, ?_⟩
  intro t ht low
  change (plans d t).bill (hereV (a := d) S).budget ≤ 21 at low
  rw [bill_budget (d := d)] at low
  have act := active_on_gauge kit cost motion (scene x S menu t) full tensor low
  have harvest := x.hasHarvest_of_activation S t (activation_of_scene x S menu t tensor act)
  filter_upwards [eventually_cofinite_ne d.arena.p] with q' hq'
  exact winFull x S t full regular hδ (thin t ht) harvest hq'

/-- `PulseTheoryV` discharged by `pulseTheoryV_uncond` (PV04Burst). -/
theorem activate_from_gaugeOpening_of_estimates_pulse [PrimerTheoryV]
    (d : ActDataV u) (kit : Jets.MatrixKitV d)
    (cost : CostEstimate kit) (motion : MotionEstimate kit) :
    ∃ ac : GaugeAccountV d, ∀ S : ModelFull d.script, targetMenu ≤ S.menu →
      (∀ s, PlateFullFixed d.script (S.slot s)) →
      (∀ s, MaskRegular S.toFoldedSqFull s) →
      TensorModel (hereV (a := d) S) →
      ∀ q : d.arena.Offsets, d.arena.Prepared q →
        ReadyV (hereV (a := d) S) q ac.bill := by
  haveI : PulseTheoryV := pulseTheoryV_uncond
  exact activate_from_gaugeOpening_of_estimates d kit cost motion

end Access

end Conjectures.Bsd.ShaAvActivationPrimer
