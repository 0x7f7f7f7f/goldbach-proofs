import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV04BeaconToProof
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Gain

/-!
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0
ShaAV/SF/Activation on the exact-price model.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
open Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaAvActivationPrimer
open Conjectures.Bsd.ShaAccessExact

namespace Conjectures.Bsd.ShaAvActivationPrimer

variable {u : ParamV} {d : ActDataV u}
local instance DNF5 (a : ActDataV u) : NumberField a.K := a.nf
local instance DGal5 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance DHidx5 (a : ActDataV u) : NSA.HIdx a.S := a.idx


open Conjectures.Bsd.ShaWearFixed
open Conjectures.Bsd.ShaOpsSweetspotV2

/-! ## The two account interfaces

For a general fee vector the ordinary component alone gives an admissible
merged account. The extra ticket bound would have to use information about the
actual square. Below we make this distinction precise, including the threshold 21.
-/

def ordinaryBill (u : ParamV) (D : Script) (q : ℚ) (f : Fee D → ℝ) : ℝ :=
  f (.ordinary (actSlot q)) / (scale q * u.L ^ 3)

theorem ordinary_opening (q : ℚ) {D : Script} {C : ℝ} {f : Fee D → ℝ}
    (hc : 1e30 * C ≤ u.L) (ho : Opening C D f) : ordinaryBill u D q f ≤ 1 := by
  have hl := pL_pos_V u
  have hs := scale_pos q
  have h := Budget.Plan.opening_estimate (u := u) (q := q) C 0 hc le_rfl (by positivity)
  rw [ordinaryBill, div_le_one (by positivity)]
  refine (ho.ordinary (Budget.core_actSlot q)).trans ?_
  change C * scale q ≤ _
  simpa only [mul_zero, add_zero] using h

def ordinaryAccount (d : ActDataV u) : AccountV d where
  bill := ordinaryBill u d.script
  isFee q := Budget.IsFee.div_const (Budget.IsFee.proj _)
    (mul_pos (scale_pos q) (pow_pos (pL_pos_V u) 3)).le
  congr {q} {f} {f'} h := congrArg (· / (scale q * u.L ^ 3))
    (h _ (Budget.valid_ordinary (Budget.actSlot_mem q)))
  opening hc ho q := ordinary_opening q hc ho

theorem ordinary_budget {q : ℚ} {f : Fee d.script → ℝ}
    (h : (ordinaryAccount d).bill q f ≤ 21) :
    f (.ordinary (actSlot q)) ≤ scale q * u.L ^ 4 := by
  have hl := pL_pos_V u
  have hs := scale_pos q
  change ordinaryBill u d.script q f ≤ 21 at h
  rw [ordinaryBill, div_le_iff₀ (by positivity)] at h
  refine h.trans ?_
  rw [mul_comm (21:ℝ), mul_assoc, show (4:ℕ) = 3+1 by decide, pow_succ]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (largeL u (by norm_num)) (by positivity)) hs.le

theorem bill_dominates_ordinary {q : ℚ} (p : Budget.Plan u d.script q)
    {f : Fee d.script → ℝ} (hf : 0 ≤ f) :
    (ordinaryAccount d).bill q f ≤ p.bill f := by
  have hl := pL_pos_V u
  have hs := scale_pos q
  change ordinaryBill u d.script q f ≤ p.bill f
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
    (Budget.IsFee.nonneg p.ticket_isFee hf)) (by positivity)

theorem merged_cannot_bound_ticket (ac : AccountV d) {q : ℚ} (p : Budget.Plan u d.script q)
    (R : ℝ) :
    ∃ f : Fee d.script → ℝ, 0 ≤ f ∧ Opening 0 d.script f ∧
      ac.bill q f ≤ 1 ∧ R < p.ticket f :=
  AccountAudit.unbounded_ticket ac q (pL_pos_V u).le p.fee p.probe_ne_none R

theorem merged_cannot_recover_pieces (ac : AccountV d) {q : ℚ}
    (p : Budget.Plan u d.script q) :
    ¬ ∀ f : Fee d.script → ℝ, 0 ≤ f → ac.bill q f ≤ 21 → p.ticket f ≤ scale q * u.L ^ 4 := by
  intro h
  obtain ⟨f,hf,_,hb,ht⟩ := merged_cannot_bound_ticket ac p (scale q * u.L ^ 4)
  exact ht.not_ge (h f hf (hb.trans (by norm_num)))

theorem merged_cannot_recover_plan (ac : AccountV d) {q : ℚ} (p : Budget.Plan u d.script q) :
    ¬ ∀ f : Fee d.script → ℝ, 0 ≤ f → ac.bill q f ≤ 21 → p.bill f ≤ 21 := by
  intro h
  exact merged_cannot_recover_pieces ac p (fun _ hf hb => (p.pieces_le hf (h _ hf hb)).2)

variable [TapeTheoryFull] [FlagTheory.{1}]

theorem model_fee_nonneg (c : SceneVExact d) : 0 ≤ c.S.fee :=
  fun b => Conjectures.Bsd.PriceFixed.square_fee_nonneg c.S.toSquareFull b

theorem model_ordinary (c : SceneVExact d) :
    c.S.fee (.ordinary (actSlot c.q)) = c.critical.mass :=
  CabinetFactsFull.fee_ordinary c.S.toCabinetFull c.slot

theorem model_low (c : SceneVExact d) (h : (ordinaryAccount d).bill c.q c.S.fee ≤ 21) :
    c.critical.mass ≤ scale c.q * u.L ^ 4 :=
  (model_ordinary c).symm.le.trans (ordinary_budget h)

theorem model_pieces (c : SceneVExact d) (p : Budget.Plan u d.script c.q)
    (h : p.bill c.S.fee ≤ 21) :
    c.critical.mass ≤ scale c.q * u.L ^ 4 ∧ p.ticket c.S.fee ≤ scale c.q * u.L ^ 4 := by
  rw [← model_ordinary]
  exact p.pieces_le (model_fee_nonneg c) h

end Conjectures.Bsd.ShaAvActivationPrimer

open ProbabilityTheory
open scoped NNReal
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact

/-! ## Charge on an actual experiment

The totalized reading constructor either supplies a finite bit register or
uses its zero fallback. Both have a Gaussian law with a dyadic cardinal; the
chosen register has size at most the entropy of the tag alphabet.
-/

variable [FlagTheory.{1}]
variable {X : Type 1} [Flags X]

lemma displ_push_exact (f : RIso (Obj X) (Obj X)) (x : X) :
    displ 0 (push f x : X) = displ 0 x := by
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := displ 0 x),
    tail_displ', tail_displ', push_cut (riso_toPush f), f.len_eq]

lemma displ_dil_exact {r : ℝ} (hr : 0 < r) (x : X) :
    displ 0 (dil r x) = (displ 0 x).map (r * ·) := by
  refine Measure.ext_of_Ici _ _ fun t => ?_
  have e : (r * ·) ⁻¹' Set.Ici t = Set.Ici (t / r) := by
    ext z
    exact (div_le_iff₀' hr).symm
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici, e]
  have tail (z : X) (s : ℝ) :
      displ 0 z (Set.Ici s) = ENNReal.ofReal (len (cut z s)) := by
    rw [← tail_displ', ofReal_measureReal]
  rw [tail, tail, cut_dil hr]

lemma reading_bits {α : Type} (r : TapeBits → α) :
    ∃ n : ℕ, varianceBits (reading r).vec = Real.log (Nat.card (Fin n)) := by
  classical
  unfold reading
  split
  · rename_i h
    refine ⟨2 ^ h.choose_spec.choose.card, ?_⟩
    dsimp only
    rw [variance_ones, Nat.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  · exact ⟨1, by simp [varianceBits]⟩

lemma read_law (m : Meter X) {α : Type} (r : TapeBits → α) :
    displ 0 (m.read r) = ENNReal.ofReal (rate X) •
      gaussianReal 0 (varianceBits (reading r).vec).toNNReal := by
  rw [Meter.read, Meter.eval, Meter.act, gateAct, displ_push_exact, m.dial_law]

lemma variance_nonneg (a : Vec) : 0 ≤ varianceBits a :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma dial_scale {v h : ℝ} (hv : 0 ≤ v) (hh : 0 < h) :
    (NNReal.mk ((√h)⁻¹ ^ 2) (sq_nonneg _)) * v.toNNReal = (v / h).toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hv, Real.coe_toNNReal _ (div_nonneg hv hh.le)]
  change (√h)⁻¹ ^ 2 * v = v / h
  rw [inv_pow, Real.sq_sqrt hh.le, div_eq_inv_mul]

lemma scaled_law (m : Meter X) {α : Type} (r : TapeBits → α) (h : ℝ) (hh : 0 < h) :
    displ 0 (dil (√h)⁻¹ (m.read r)) = ENNReal.ofReal (rate X) •
      gaussianReal 0 (varianceBits (reading r).vec / h).toNNReal := by
  rw [displ_dil_exact (by positivity), read_law, Measure.map_smul, gaussianReal_map_const_mul,
    mul_zero, dial_scale (variance_nonneg _) hh]
  fun_prop

variable {u : ParamV} {d : ActDataV u}
local instance NF52 (a : ActDataV u) : NumberField a.K := a.nf
local instance Gal52 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
variable [TapeTheoryFull] (c : SceneVExact d)

lemma near (v : VPlace d.K d.arena.p) :
    dist (shift (c.dose.Q v) c.cash) (c.target v) ≤ scale c.q / u.P := by
  let r := c.tag v ∘ c.l.mark
  haveI : Finite c.α := (c.balanced v).finite
  haveI : Nonempty c.α := ⟨r (fun _ => false)⟩
  obtain ⟨n,hn⟩ := reading_bits r
  have h := scaled_law c.S.meter r u.h (ph_pos u.base)
  rw [c.rate_state, hn] at h
  have hv : Real.log (Nat.card (Fin n)) ≤ u.L ^ (0.001:ℝ) * u.h :=
    hn.ge.trans ((variance_read r).trans c.entropy_hi)
  rw [cash_eq]
  exact ChiExact.nearV_of_law (u := u) (q := c.q) (α := Fin n) (y := c.marker v)
    h hv c.rate_state

lemma fix_by_mark (v : VPlace d.K d.arena.p) (k : Gate)
    (he : ∀ z, c.l.mark (k z) = c.l.mark z) :
    gateAct c.S.motion k (c.dose.Q v) = c.dose.Q v := by
  let r := c.tag v ∘ c.l.mark
  have e : gateAct c.S.motion k (c.marker v) = c.marker v := by
    rw [marker, gateAct_dil', ← c.S.action]
    exact congrArg _ (read_fixed c.S.meter r k (fun z => congrArg (c.tag v) (he z)))
  change gateAct c.S.motion k (ChiExact.chargeV u c.q (c.marker v)) = _
  unfold ChiExact.chargeV
  apply round_fixed (X := c.State) c.S.motion k
  rw [gateAct_shift', gateAct_dil', e]

lemma dose_fixed (k : Gate) (hk : k ∈ c.l.safe) : c.dose.Fixed k :=
  fun v => c.fix_by_mark v k hk

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAvActivationPrimer

open Conjectures.Bsd.ShaAccessExact.SceneVExact

/-! ## Entropy of the experiment

The logarithm of the alphabet is `n * k * pSteps * h`. Both occurrences of
`pSteps` are needed. The second comes from the cardinal of the register.
-/

lemma steps_lower (u : ParamV) : 1 ≤ (pSteps u : ℝ) := by
  have hp : 0 < pSteps u := by
    have hd := u.dim_pos
    unfold pSteps Param.B
    positivity
  exact_mod_cast hp

lemma steps_upper (u : ParamV) : (pSteps u : ℝ) ≤ u.Y :=
  Nat.cast_le.mpr u.steps_bound

lemma y_power (u : ParamV) : (u.Y : ℝ) ^ 42 ≤ u.L ^ (0.001:ℝ) := by
  have ht : (u.t : ℝ) ≤ u.L := by
    have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h₂
    rw [ParamV.L, Param.L, ph_eq]
    have ht0 := Nat.cast_nonneg (α := ℝ) u.t
    nlinarith only [ht0, mul_le_mul_of_nonneg_left h₂ ht0]
  have hl := pL_pos_V u
  calc
    _ ≤ ((u.t : ℝ) ^ (1e-8:ℝ)) ^ 42 := pow_le_pow_left₀ (by positivity) u.y_small 42
    _ ≤ (u.L ^ (1e-8:ℝ)) ^ 42 := pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) ht (by norm_num)) 42
    _ ≤ _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]
      exact Real.rpow_le_rpow_of_exponent_le (largeL u (by norm_num)) (by norm_num)

variable {u : ParamV} {a : ActDataV u} {n k : ℕ}
local instance NF53 (d : ActDataV u) : NumberField d.K := d.nf
local instance Gal53 (d : ActDataV u) : IsGalois ℚ d.K := d.gal

lemma experiment_card (x : ExperimentV a n k) :
    Real.log (Nat.card (TagsV u n k)) =
      ((u.Y : ℝ)^40 * (pSteps u : ℝ)^2) * u.h := by
  rw [TagsV, Nat.card_fun, Nat.cast_pow, Real.log_pow, Step, Nat.card_prod, Nat.card_fin,
    Nat.card_fin, Nat.cast_mul, x.dim.blocks, x.dim.digits]
  change _ * pG u = _
  rw [gamma_log]
  ring

lemma experiment_entropy (x : ExperimentV a n k) :
    u.h ≤ Real.log (Nat.card (TagsV u n k)) ∧
    Real.log (Nat.card (TagsV u n k)) ≤ u.L ^ (0.001 : ℝ) * u.h := by
  rw [experiment_card x]
  have hh := ph_pos u.base
  have hy : 1 ≤ (u.Y : ℝ) := (by norm_num : (1:ℝ) ≤ 100).trans (y_lower u)
  constructor
  · exact le_mul_of_one_le_left hh.le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hy) (one_le_pow₀ (steps_lower u)))
  · apply mul_le_mul_of_nonneg_right _ hh.le
    calc
      _ ≤ (u.Y : ℝ) ^ 40 * (u.Y : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (steps_upper u) _) (by positivity)
      _ = _ := (pow_add (u.Y : ℝ) 40 2).symm
      _ ≤ _ := y_power u

variable [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]
variable (x : ExperimentV a n k) (S : ModelFull a.script) (menu : targetMenu ≤ S.menu) (t : ℚ)

def scene : SceneVExact a where
  S := S
  menu := menu
  q := t
  M := WordV u n k
  α := TagsV u n k
  l := x.l
  tag v := tagsV (x.q v) x.e
  balanced := x.balanced
  entropy_lo := (experiment_entropy x).1
  entropy_hi := (experiment_entropy x).2

lemma ideal_eq (v : VPlace a.K a.arena.p) :
    (scene x S menu t).target v = dil (scale t) (x.test (hereV (a := a) S) v) := by
  have hs := scale_pos t
  have hh := ph_pos u.base
  have hl := pL_pos_V u
  rw [target_eq]
  change dil (scale t * u.P * u.L) (dil (√u.h)⁻¹ (S.meter.read (x.marker v))) =
    dil (scale t) (dil (multiplierV u) (S.meter.read (x.marker v)))
  rw [multiplierV, pP_eq_bigP]
  have hp := bigP_pos u
  rw [dil_dil (by positivity) (by positivity), dil_dil (by positivity) (by positivity)]
  congr 1
  ring

lemma experiment_near (v : VPlace a.K a.arena.p) :
    dist (shift ((scene x S menu t).dose.Q v) (scene x S menu t).cash)
      (dil (scale t) (x.test (hereV (a := a) S) v)) ≤ scale t / 1e50 := by
  erw [← ideal_eq x S menu t v]
  refine ((scene x S menu t).near v).trans ?_
  have hp : 1e50 ≤ u.P := le_trans
    ((pConst_le_X_V u (by norm_num : (1e50:ℝ) ≤ 1e90)).trans
      (le_self_pow₀ (one_le_X u) (by decide : (100:ℕ) ≠ 0))) (param_X_pow100_le_P u)
  rw [pP_eq_bigP] at hp ⊢
  exact div_le_div_of_nonneg_left (scale_pos t).le (by norm_num) hp

lemma experiment_fixed (i : Step n k) (b : Bool) (w : FinEmb a.K a.arena.p) :
    (scene x S menu t).dose.Fixed ((x.event i b).gate w) :=
  (scene x S menu t).dose_fixed _ (keeps_mark x.l (x.sh i b w))

lemma experiment_signal (T : TensorModel (hereV (a := a) S)) :
    (∑ v, VPlaceWeight v * pair ((scene x S menu t).dose.Q v) (x.signal S)) = 0 := by
  refine Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ ?_
  have hm : T.block.On x.l.mark.bits ((scene x S menu t).dose.Q v) :=
    lives_round (lives_shift' (lives_dil' (lives_dil'
      (T.ch_on (x.marker_on S v)) (√u.h)⁻¹) (ChiExact.multV u t))
      (-ChiExact.cashV u t)) (ChiExact.gridV u t)
  have hs : T.block.On x.l.y.bits (x.signal S) :=
    lives_dil' (T.ch_on (read_on S.meter x.l.y)) (normerV u)
  exact (block_pair T.block (Finset.disjoint_coe.mpr x.l.disj.symm) hm hs).trans
    (mul_eq_zero_of_right _ (len_signalV _ x.l))

end Conjectures.Bsd.ShaAvActivationPrimer

namespace Conjectures.Bsd.ShaAvActivationPrimer

variable {u : ParamV} {a : ActDataV u} {n k : ℕ}
local instance NF54 (d : ActDataV u) : NumberField d.K := d.nf
local instance Gal54 (d : ActDataV u) : IsGalois ℚ d.K := d.gal

variable [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]
variable (x : ExperimentV a n k) (S : ModelFull a.script) (menu : targetMenu ≤ S.menu) (t : ℚ)

/-- A constant family of gates acts via the vertical gate operator of the slot. -/
lemma routed_eq (g : Gate) (J : (scene x S menu t).Flag) :
    ExperimentV.routed S (scene x S menu t).slot g J =
      routeFixed (scene x S menu t).P.toBAction (fun _ => g) J := by
  apply cut_ext'
  intro r
  exact (ExperimentV.cut_routed S (scene x S menu t).slot g J r).trans
    (cut_routeFixed (scene x S menu t).P.toBAction (fun _ => g) J r).symm

lemma test_to_experiment {J : (scene x S menu t).Flag} (h : (scene x S menu t).Test J) :
    ExperimentV.Test S (scene x S menu t).slot (scene x S menu t).dose t J :=
  ⟨h.simple, h.cap, h.mask, h.cost⟩

set_option maxRecDepth 4096 in
lemma tracks_to_experiment {J K : (scene x S menu t).Flag}
    {z : SwitchV a.arena (WordV u n k)} (h : (scene x S menu t).Tracks J z K) :
    x.Tracks S (scene x S menu t).slot (scene x S menu t).dose t J z K := by
  intro ev sh hit
  have ht := h ev sh hit
  rw [Finset.expect_eq_sum_div_card]
  refine le_trans (le_of_eq ?_) ht
  refine congrArg (· / (ev.card : ℝ)) (Finset.sum_congr rfl fun w _ => ?_)
  rw [routed_eq x S menu t]
  let c := scene x S menu t
  letI : c.S.W.Sound := c.S.sound
  let δ (p : ℝ) := dist
    (pushF (c.dose.bar c.slot w p) K :
       F ((c.dose.can c.slot c.slot.val.width).bar ⟨a.arena.p, VPlace.mk w⟩ p).Cut)
    (pushF (c.dose.bar c.slot w p) (c.targetFlag (sh w) J)) ^ 2
  exact congrArg δ (pP_eq_bigP u)

lemma active_to_experiment (h : (scene x S menu t).Active) :
    x.Active S (scene x S menu t).slot (scene x S menu t).dose t := by
  obtain ⟨J, test, signal, follow⟩ := h
  refine ⟨J,test_to_experiment x S menu t test,signal,fun z => ?_⟩
  obtain ⟨K,hK,hz⟩ := follow z
  exact ⟨K,test_to_experiment x S menu t hK,tracks_to_experiment x S menu t hz⟩

lemma activation_of_scene (T : TensorModel (hereV (a := a) S))
    (h : (scene x S menu t).Active) : x.HasActivation S t := by
  let c := scene x S menu t
  refine ⟨c.slot,c.dose,c.cash,experiment_near x S menu t,?_,actSlot_width_eq t,
    experiment_fixed x S menu t,experiment_signal x S menu t T,
    active_to_experiment x S menu t h⟩
  exact (actSlot_nu_le t).trans (by norm_num)

/-- No assumptions on probes are added to the activation argument. -/
theorem activates_of_exact (hact : ActivationTheoryVExact) : Activates := by
  intro u d kit
  obtain ⟨ac,ha⟩ := hact.activate d kit
  refine ⟨ac,?_⟩
  intro S menu T n k x t low
  exact activation_of_scene x S menu t T (ha (scene x S menu t) T low)

theorem access_of_exact [CrossTheoryExact] (hact : ActivationTheoryVExact) : AccessVExact :=
  accessVExact_of_activation (activates_of_exact hact)

theorem full_of_exact (hact : ActivationTheoryVExact) : ActivationTheoryVFullFixed where
  activate d kit := by
    obtain ⟨ac,ha⟩ := hact.activate d kit
    exact ⟨ac, fun c _ => ha c⟩

/-- Fullness here ranges over all models in the exact activation type. -/
theorem exact_of_full
    (hfull : ∀ {E : Script} (T : FoldedSqFull E) (s : T.menu),
      Conjectures.Bsd.ShowCurtain.PlateFullFixed E (T.slot s))
    (hact : ActivationTheoryVFullFixed) : ActivationTheoryVExact where
  activate d kit := by
    obtain ⟨ac,ha⟩ := hact.activate d kit
    exact ⟨ac, fun c => ha c (hfull c.S.toFoldedSqFull)⟩

/-- Fullness and mask regularity are precisely the hypotheses of C04's
crossing theorem. This is a conditional access theorem. -/
theorem blockAccessVFullFixed (d : ActDataV u) (kit : Jets.MatrixKitV d)
    (hfull : ∀ {E : Script} (T : FoldedSqFull E) (s : T.menu),
      Conjectures.Bsd.ShowCurtain.PlateFullFixed E (T.slot s))
    (hm : ∀ {E : Script} (T : FoldedSqFull E) (s : T.menu), MaskRegular T s)
    (hact : ActivationTheoryVFullFixed) :
    ∃ ac : AccountV d, ∀ S : ModelFull d.script, targetMenu ≤ S.menu →
      TensorModel (hereV (a := d) S) →
      ∀ q : d.arena.Offsets, d.arena.Prepared q →
        ReadyV (hereV (a := d) S) q ac.bill := by
  letI : CrossTheoryExact := crossTheoryExact_of_full hfull hm
  exact (access_of_exact (exact_of_full hfull hact)).activate d kit

end Conjectures.Bsd.ShaAvActivationPrimer

namespace Conjectures.Bsd.ShaAvActivationPrimer

/-! ## Activation from a prepared slot

Only the individual estimates below are inputs. The switch family, both
flags, the conditioning loss on the event and the signal estimate are
constructed in the proof. No additional input is installed as an instance.
-/

variable {u : ParamV} {d : ActDataV u}
local instance NF55 (a : ActDataV u) : NumberField a.K := a.nf
local instance Gal55 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance Idx55 (a : ActDataV u) : NSA.HIdx a.S := a.idx
variable [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]
variable (kit : Jets.MatrixKitV d) (c : SceneVExact d) (v : VoucherV d c.q)

/-- These are the two cost estimates used in FinishCost before integration. -/
def PrintBounds (Z : c.Flag) : Prop :=
  ∀ {s : SwitchV d.arena c.M} {T : d.script.Bop}, SpecsV v.w kit.arch c.l s T →
    (∫ t in window, c.balance (cut (c.printFlag v.N T Z) t)) ≤ scale c.q * u.X ^ 41 ∧
    ∀ t, c.dose.cost c.slot (cut (c.printFlag v.N T Z) t) ≤
      c.balance (cut (c.printFlag v.N T Z) t) + scale c.q / u.P

/-- Pointwise estimate before averaging over the event. -/
def SwitchBounds (Y Z : c.Flag) : Prop :=
  ∀ {s : SwitchV d.arena c.M} {T : d.script.Bop}, SpecsV v.w kit.arch c.l s T →
    c.ShiftApprox v.N Y Z s T

lemma active_of_primer [PulseTheoryV] (low : c.critical.mass ≤ scale c.q * u.L ^ 4)
    {Y Z : c.Flag} (h : c.Primer v.w kit.arch v.N Y Z)
    (safe : c.ScreenSafe) (cost : PrintBounds kit c v Z) (motion : SwitchBounds kit c v Y Z) :
    c.Active := by
  have quiet := PulseTheoryV.quiet (c := c) low h.pulse
  refine ⟨c.baseFlag v.N Z, ?_, h.signal_base, fun s => ?_⟩
  · obtain ⟨s,zero⟩ := kit.idle c.M
    obtain ⟨T,p⟩ := kit.switch v.w c.l s
    rw [← c.idle p zero]
    exact h.test p (cost p).1 (cost p).2
  · obtain ⟨T,p⟩ := kit.switch v.w c.l s
    exact ⟨c.printFlag v.N T Z, h.test p (cost p).1 (cost p).2,
      h.tracks safe (motion p) quiet⟩

variable [PrimerTheoryV] [PulseTheoryV]

lemma active_of_bounds (tensor : c.Tensor) (low : c.critical.mass ≤ scale c.q * u.L ^ 4)
    (safe : c.ScreenSafe)
    (cost : ∀ {Y Z}, c.Primer v.w kit.arch v.N Y Z → PrintBounds kit c v Z)
    (motion : ∀ {Y Z}, c.Primer v.w kit.arch v.N Y Z → SwitchBounds kit c v Y Z) :
    c.Active := by
  obtain ⟨Y,Z,h⟩ := PrimerTheoryV.primer c v.w kit.arch v.N v.mesh_large tensor low
  exact active_of_primer kit c v low h safe (cost h) (motion h)

/-- The proof on the upstream designated-probe account. -/
lemma activeV (p : Budget.Plan u d.script c.q)
    (tensor : c.Tensor) (bill : p.bill c.S.fee ≤ 21)
    (safe : c.ScreenSafe)
    (cost : p.ticket c.S.fee ≤ scale c.q * u.L ^ 4 →
      ∀ {Y Z}, c.Primer v.w kit.arch v.N Y Z → PrintBounds kit c v Z)
    (motion : ∀ {Y Z}, c.Primer v.w kit.arch v.N Y Z → SwitchBounds kit c v Y Z) :
    c.Active := by
  obtain ⟨low,ticket⟩ := model_pieces c p bill
  exact active_of_bounds kit c v tensor low safe (cost ticket) motion

/-- Explicit model-local version of the outstanding estimate. This is only
quantified on cabinets that occur in the exact site, never on arbitrary
nonnegative functions on fees. -/
def ModelTicket (c : SceneVExact d) (p : Budget.Plan u d.script c.q) : Prop :=
  c.Tensor → (ordinaryAccount d).bill c.q c.S.fee ≤ 21 →
    p.ticket c.S.fee ≤ scale c.q * u.L ^ 4

def FullScene (c : SceneVExact d) : Prop :=
  ∀ s, letI : c.S.W.Sound := c.S.sound
       Conjectures.Bsd.ShowCurtain.PlateFullFixed d.script (c.S.slot s)

/-- A sufficient collection of outstanding estimates on actual full models.
This is not an unconditional activation theorem. -/
theorem activation_of_model_bounds
    (vouchers : ∀ {u : ParamV} (d : ActDataV u) (q : ℚ), VoucherV d q)
    (plans : ∀ {u : ParamV} (d : ActDataV u) (q : ℚ), Budget.Plan u d.script q)
    (tickets : ∀ {u : ParamV} {d : ActDataV u} (c : SceneVExact d),
      FullScene c → ModelTicket c (plans d c.q))
    (safe : ∀ {u : ParamV} {d : ActDataV u} (c : SceneVExact d),
      FullScene c → c.Tensor → c.ScreenSafe)
    (cost : ∀ {u : ParamV} {d : ActDataV u} (kit : Jets.MatrixKitV d) (c : SceneVExact d),
      FullScene c → c.Tensor → (plans d c.q).ticket c.S.fee ≤ scale c.q * u.L ^ 4 →
      ∀ {Y Z}, c.Primer (vouchers d c.q).w kit.arch (vouchers d c.q).N Y Z →
        PrintBounds kit c (vouchers d c.q) Z)
    (motion : ∀ {u : ParamV} {d : ActDataV u} (kit : Jets.MatrixKitV d) (c : SceneVExact d),
      FullScene c → c.Tensor →
      ∀ {Y Z}, c.Primer (vouchers d c.q).w kit.arch (vouchers d c.q).N Y Z →
        SwitchBounds kit c (vouchers d c.q) Y Z) : ActivationTheoryVFullFixed where
  activate d kit := by
    refine ⟨ordinaryAccount d,fun c hfull tensor bill => ?_⟩
    have ticket := tickets c hfull tensor bill
    exact active_of_bounds kit c (vouchers d c.q) tensor (model_low c bill)
      (safe c hfull tensor) (cost kit c hfull tensor ticket) (motion kit c hfull tensor)

end Conjectures.Bsd.ShaAvActivationPrimer
