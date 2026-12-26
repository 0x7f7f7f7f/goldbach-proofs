import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A05aLeafExact
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A01ParamAndBounds

/-!
`ShaAccessExact.A05AccessWinFullFixed`:
Bridges `ActivationTheoryVExact` (and `ActivationTheoryVFullFixed`) + `CrossTheoryExact`
(and `ShowCurtain.PlateFullFixed` + `Cross.MaskRegular`) directly into
`CrossAccessExact.C05`'s `ExperimentV.HasHarvest`, `Harvests`, and `BlockAccessVExact`.

Covers verbatim `OAI/NumberTheory/ShaAV/SF/Assembly/{Experiment,Leaf,Harvest,Win}.lean`:
`experiment_entropy`, `leafScene`, `leaf_{signal_eq,target_eq,credit_integral,cost_small,rate,
toll_small,near,signal_fee,harvest}`, `harvests_of_activation`,
`blockAccessVExact_of_cross_activation`, `blockAccessVFullFixed`.
`SmallIntegral`/`proxy_smallV`/`aheadV`/`discrepancyV`/`narrowV` are reused from `A01`
(`A01.AheadV`/`proxyV` are definitionally `Assembly.AheadV`/`proxyV`).
Zero `p647` / blacklisted imports.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAccessExact

open scoped BigOperators Topology NNReal
open Filter MeasureTheory ProbabilityTheory Set
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
  (cut_ext' push_cut gateAct_cut' exists_maxFlat_pair' Simple
   grade_toPush embed_toPush riso_embed embed_dist_push_sq embed_pair_push
   antitone_cut' tail_displ')
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly


local instance actDataNF5 {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance actDataGal5 {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal

instance window_finite : IsFiniteMeasure (volume.restrict window) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

theorem pY_pos (u : ParamV) : 0 < (u.Y : ℝ) := param_Y_pos u

theorem pConst_le_Y (u : ParamV) {c : ℝ} (hc : c ≤ 1e90) : c ≤ (u.Y : ℝ) :=
  param_const_le_Y (u := u) (hc.trans (by norm_num))

theorem pP_eq_rpow (u : ParamV) : u.P = u.X ^ (100 * (1 + (u.dim : ℝ))) := by
  rw [param_P_eq u, ← Real.rpow_natCast]
  push_cast
  ring_nf

theorem log_card_pΓ (u : ParamV) :
    Real.log (Nat.card (pΓ u)) = (pSteps u : ℝ) * u.h := by
  have hD : u.D = 2 ^ (100 * Param.B * (u.t * (1 + u.dim))) := (Param.pow2Aux _).2
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card, hD, ← pow_mul,
    Nat.cast_pow, Real.log_pow, show u.h = (u.t : ℝ) * Real.log 2 from ph_eq u.base]
  unfold pSteps
  push_cast
  ring



section HarvestProof

variable [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]

lemma experiment_entropy {u : ParamV} {a : ActDataV u} {n k : ℕ} (x : ExperimentV a n k) :
    u.h ≤ Real.log (Nat.card (TagsV u n k)) ∧
    Real.log (Nat.card (TagsV u n k)) ≤ u.L ^ (0.001 : ℝ) * u.h := by
  have hcard : Real.log (Nat.card (TagsV u n k)) =
      ((u.Y : ℝ) ^ 40 * (pSteps u : ℝ)) * ((pSteps u : ℝ) * u.h) := by
    rw [TagsV, Nat.card_fun, Nat.cast_pow, Real.log_pow, log_card_pΓ, Terminal.Step,
      Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.cast_mul, x.dim.blocks, x.dim.digits]
  rw [hcard]
  have hY1 : 1 ≤ (u.Y : ℝ) := pConst_le_Y u (by norm_num : (1 : ℝ) ≤ 1e90)
  have hS1 : 1 ≤ (pSteps u : ℝ) := by
    have h0 : 0 < pSteps u := by exact_mod_cast param_steps_pos u
    exact_mod_cast h0
  have hSY : (pSteps u : ℝ) ≤ (u.Y : ℝ) := param_steps_le_Y u
  have hh : 0 < u.h := ph_pos u.base
  have hY40 : (1 : ℝ) ≤ (u.Y : ℝ) ^ 40 := one_le_pow₀ hY1
  constructor
  · have h1 : (1 : ℝ) ≤ ((u.Y : ℝ) ^ 40 * (pSteps u : ℝ)) * (pSteps u : ℝ) := by
      have := mul_le_mul hY40 hS1 zero_le_one (by positivity)
      have := mul_le_mul this hS1 zero_le_one (by positivity)
      simpa using this
    nlinarith
  · have h42 : ((u.Y : ℝ) ^ 40 * (pSteps u : ℝ)) * (pSteps u : ℝ) ≤ u.L ^ (0.001 : ℝ) := by
      have h1 : ((u.Y : ℝ) ^ 40 * (pSteps u : ℝ)) * (pSteps u : ℝ) ≤ (u.Y : ℝ) ^ 42 := by
        have hS0 : (0 : ℝ) ≤ (pSteps u : ℝ) := by positivity
        calc ((u.Y : ℝ) ^ 40 * (pSteps u : ℝ)) * (pSteps u : ℝ)
            ≤ ((u.Y : ℝ) ^ 40 * (u.Y : ℝ)) * (u.Y : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hSY (by positivity)) hSY hS0 (by positivity)
          _ = (u.Y : ℝ) ^ 42 := by ring
      have ht_pos : 0 < (u.t : ℝ) := param_t_pos u.base
      have h2 : (u.Y : ℝ) ^ 42 ≤ (u.t : ℝ) ^ (42e-8 : ℝ) := by
        calc (u.Y : ℝ) ^ 42 ≤ ((u.t : ℝ) ^ (1e-8 : ℝ)) ^ 42 :=
              pow_le_pow_left₀ (pY_pos u).le u.y_small 42
          _ = (u.t : ℝ) ^ (42e-8 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
      have ht_L : (u.t : ℝ) ≤ u.L := by
        rw [ParamV.L, Param.L, ph_eq]
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
          norm_num at this; exact this
        nlinarith [show (0 : ℝ) ≤ u.t from Nat.cast_nonneg _]
      calc ((u.Y : ℝ) ^ 40 * (pSteps u : ℝ)) * (pSteps u : ℝ) ≤ (u.Y : ℝ) ^ 42 := h1
        _ ≤ (u.t : ℝ) ^ (42e-8 : ℝ) := h2
        _ ≤ u.L ^ (42e-8 : ℝ) := Real.rpow_le_rpow ht_pos.le ht_L (by norm_num)
        _ ≤ u.L ^ (0.001 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le
              (by linarith [pConst_le_L u.base (by norm_num : (1 : ℝ) ≤ 1e90)]) (by norm_num)
    calc ((u.Y : ℝ) ^ 40 * (pSteps u : ℝ)) * ((pSteps u : ℝ) * u.h)
        = (((u.Y : ℝ) ^ 40 * (pSteps u : ℝ)) * (pSteps u : ℝ)) * u.h := by ring
      _ ≤ u.L ^ (0.001 : ℝ) * u.h := mul_le_mul_of_nonneg_right h42 hh.le


variable {u : ParamV} {a : ActDataV u} {n k : ℕ}

/-- The activation scene of a leaf (verbatim `Assembly/Leaf.lean` `LeafV.scene`). -/
abbrev leafScene (x : ExperimentV a n k) (S : ModelFull a.script) (hmenu : targetMenu ≤ S.menu)
    (t : ℚ) : SceneVExact a where
  S := S
  menu := hmenu
  q := t
  M := WordV u n k
  α := TagsV u n k
  l := x.l
  tag := fun v => tagsV (x.q v) x.e
  balanced := x.balanced
  entropy_lo := (experiment_entropy x).1
  entropy_hi := (experiment_entropy x).2

section Leaf

variable (x : ExperimentV a n k) (S : ModelFull a.script) (hmenu : targetMenu ≤ S.menu) (t : ℚ)


lemma leaf_signal_eq :
    x.signal S = dil (shrinkV u) (leafScene x S hmenu t).signal := by
  change dil (normerV u) (S.meter.read x.l.y.apply) =
    dil (shrinkV u) (dil (Real.sqrt (pG u))⁻¹ (S.meter.read x.l.y.apply))
  rw [dil_dil (by unfold shrinkV; positivity) (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rfl

set_option maxRecDepth 8000 in
lemma leaf_target_eq (v : VPlace a.K a.arena.p) :
    (leafScene x S hmenu t).target v = dil (scale t) (x.test (hereV (a := a) S) v) := by
  have hm : 0 ≤ multiplierV u := by
    unfold multiplierV
    have := pP_pos_V u; have := pL_pos_V u
    positivity
  change dil (scale t * bigP u * u.L) (dil (Real.sqrt u.base.h)⁻¹
      (S.meter.read (tagsV (x.q v) x.e ∘ x.l.mark.apply))) =
    dil (scale t) (dil (multiplierV u) (S.meter.read (tagsV (x.q v) x.e ∘ x.l.mark.apply)))
  have h1 : 0 ≤ scale t * bigP u * u.L := by
    have := bigP_pos u; have := pL_pos_V u; have := scale_pos t; positivity
  rw [dil_dil h1 (inv_nonneg.mpr (Real.sqrt_nonneg _)), dil_dil (scale_pos t).le hm]
  congr 1
  unfold multiplierV
  rw [pP_eq_bigP]
  change scale t * bigP u * u.L * (Real.sqrt u.h)⁻¹ = scale t * (bigP u * u.L / Real.sqrt u.h)
  ring

lemma simple_integrableOn_window {X : Type 1} [Flags X] {J : X} (hJ : Simple J) (g : Obj X → ℝ) :
    IntegrableOn (fun r => g (cut J r)) window volume :=
  ((hJ.cutFunc).map g).integrable_of_isFiniteMeasure

lemma leaf_credit_integral {J : (leafScene x S hmenu t).Flag}
    (hj : (leafScene x S hmenu t).Test J) :
    (∫ r in window, x.credit S (leafScene x S hmenu t).slot (cut J r)) =
      pair J ((leafScene x S hmenu t).showFlag (x.signal S)) := by
  have hlen0 : len ((leafScene x S hmenu t).showFlag (x.signal S)) = 0 := by
    have h := Conjectures.Bsd.PriceFixed.grade_len_push
      (X := FoldedSqFull.State S.toFoldedSqFull) (Y := (leafScene x S hmenu t).Flag)
      (embed_realize S.toFoldedSqFull (leafScene x S hmenu t).slot).toGrade (x.signal S)
    have h0 : len (show FoldedSqFull.State S.toFoldedSqFull from x.signal S) = 0 :=
      len_signalV _ x.l
    rw [h0, mul_zero] at h
    exact h
  have hbot : (ind (⊥ : (leafScene x S hmenu t).Cut) : (leafScene x S hmenu t).Flag) = anchor 0 := by
    refine cut_ext' fun r => ?_
    rw [Flags.cut_ind, Conjectures.Bsd.PriceFixed.cut_anchor']
    split_ifs <;> first | rfl | (exfalso; linarith) | simp_all | (exfalso; simp_all; linarith)
  have hsp := hj.simple.spread_eq (f := fun U => pair (ind U) ((leafScene x S hmenu t).showFlag (x.signal S)))
    (by
      show pair (ind (⊥ : (leafScene x S hmenu t).Cut) : (leafScene x S hmenu t).Flag) _ = 0
      rw [hbot, Conjectures.Bsd.ShaAvImpossibleV1.AR.pair_comm, pair_anchor, zero_mul]) hj.cap
  rw [Conjectures.Bsd.PriceFixed.spread_pair'] at hsp
  have hftop : pair (ind (⊤ : (leafScene x S hmenu t).Cut) : (leafScene x S hmenu t).Flag) ((leafScene x S hmenu t).showFlag (x.signal S)) = 0 := by
    rw [Cross.Dose.ind_top_anchor, Conjectures.Bsd.ShaAvImpossibleV1.AR.pair_comm, pair_anchor,
      hlen0, mul_zero]
  rw [hftop, mul_zero, zero_add] at hsp
  exact hsp.symm

lemma leaf_cost_small {J : (leafScene x S hmenu t).Flag} (hj : (leafScene x S hmenu t).Test J) :
    SmallIntegral window
      (fun r => (leafScene x S hmenu t).dose.cost (leafScene x S hmenu t).slot (cut J r))
      (u.X ^ 52 * scale t) := by
  refine ⟨simple_integrableOn_window hj.simple _, hj.cost.trans ?_⟩
  have h1 : (1 : ℝ) ≤ u.X := (pOne_lt_X u.base).le
  calc scale t * u.X ^ 51 ≤ scale t * u.X ^ 52 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num)) (scale_pos t).le
    _ = u.X ^ 52 * scale t := by ring

set_option maxRecDepth 8000 in
lemma leaf_rate (w : FinEmb a.K a.arena.p) :
    rate ((leafScene x S hmenu t).ScreenFlag w) ≤ scale t * u.P := by
  rw [Conjectures.Bsd.PriceFixed.rate_F']
  have hg := (leafScene x S hmenu t).grade_screen w
  have htot : total (((leafScene x S hmenu t).dose.can (leafScene x S hmenu t).slot (leafScene x S hmenu t).slot.val.width).bar ⟨a.arena.p, VPlace.mk w⟩ (bigP u)).Cut =
      bigP u * total (leafScene x S hmenu t).Cut := by
    unfold total
    rw [← hg.top, hg.len_eq]
    rfl
  rw [htot]
  have e : total (leafScene x S hmenu t).Cut = (leafScene x S hmenu t).P.obj.vol := rfl
  rw [e, (leafScene x S hmenu t).vol, actSlot_width_eq, ← pP_eq_bigP]
  nlinarith [mul_pos (scale_pos t) (pP_pos_V u)]

set_option maxRecDepth 8000 in
lemma leaf_toll_small {J K : (leafScene x S hmenu t).Flag}
    (hj : (leafScene x S hmenu t).Test J) (hk : (leafScene x S hmenu t).Test K)
    (i : Step n k) (b : Bool) (h : (leafScene x S hmenu t).Tracks J (x.switch i) K) :
    SmallIntegral window
      (fun r => x.toll S (leafScene x S hmenu t).slot (leafScene x S hmenu t).dose t i b
        (cut J r) (cut K r))
      (scale t / (u.Y : ℝ) ^ 15) := by
  have hne : (x.event i b).ev.Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast (x.event i b).card_pos)
  have htr := h (x.ev i b) (x.sh i b) (x.realizes i b)
  have hd := discrepancyV hne (scale_pos t) window (leaf_rate x S hmenu t)
    (x := fun w => (leafScene x S hmenu t).screen w K) (y := fun w => (leafScene x S hmenu t).screen w ((leafScene x S hmenu t).targetFlag (x.sh i b w) J))
    (by rw [Finset.expect_eq_sum_div_card]; exact htr)
  refine proxy_smallV window_volume_le (scale_pos t) (scriptGFixed_pos a.script)
    (x.event i b).card_pos (x.event i b).mass (leaf_cost_small x S hmenu t hj)
    (leaf_cost_small x S hmenu t hk) ?_
  convert hd using 2 with r
  unfold ExperimentV.legGap
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [(leafScene x S hmenu t).cut_screen, (leafScene x S hmenu t).cut_screen, SceneVExact.targetFlag, cut_routeFixed, dist_comm,
    pP_eq_bigP]
  rfl

lemma leaf_near :
    Near (hereV (a := a) S) t (x.test (hereV (a := a) S)) (leafScene x S hmenu t).dose.Q
      (leafScene x S hmenu t).cash := by
  apply Near.of_forall
  intro v
  rw [← leaf_target_eq x S hmenu t v]
  refine (near_lx (leafScene x S hmenu t) v).trans ?_
  have h1e50 : (1e50 : ℝ) ≤ u.P := by
    calc (1e50 : ℝ) ≤ u.X := pConst_le_X_V u (by norm_num : (1e50 : ℝ) ≤ 1e90)
      _ = u.X ^ 1 := (pow_one _).symm
      _ ≤ u.X ^ 100 := pow_le_pow_right₀ (pOne_lt_X u.base).le (by norm_num)
      _ ≤ u.P := param_X_pow100_le_P u
  exact div_le_div_of_nonneg_left (scale_pos t).le (by norm_num) h1e50

set_option maxRecDepth 8000 in
lemma leaf_signal_fee (T : TensorModel (hereV (a := a) S)) :
    (∑ v, VPlaceWeight v * pair ((leafScene x S hmenu t).dose.Q v) (x.signal S)) = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  have hread {α : Type} {r : TapeBits → α} {A : Set ℕ} (hr : DependsOn r A) :
      T.block.On A (S.meter.read r) :=
    T.ch_on ⟨reading r, reading_supported_lx hr, rfl⟩
  have hmark : DependsOn ((leafScene x S hmenu t).tag v ∘ (leafScene x S hmenu t).l.mark) x.l.mark.bits :=
    fun _ _ hxy => congrArg ((leafScene x S hmenu t).tag v) (x.l.mark.dep hxy)
  have hon_m : T.block.On x.l.mark.bits ((leafScene x S hmenu t).marker v) :=
    Conjectures.Bsd.PriceFixed.lives_dil' (hread hmark) _
  have hon_q : T.block.On x.l.mark.bits ((leafScene x S hmenu t).dose.Q v) :=
    lives_round_lx (Conjectures.Bsd.PriceFixed.lives_shift'
      (Conjectures.Bsd.PriceFixed.lives_dil' hon_m _) _) _
  have hon_s : T.block.On x.l.y.bits (x.signal S) :=
    Conjectures.Bsd.PriceFixed.lives_dil' (hread x.l.y.dep) _
  refine mul_eq_zero_of_right _ ?_
  exact (block_pair_eq_lx T.block (Finset.disjoint_coe.mpr x.l.disj.symm) hon_q hon_s).trans
    (by rw [len_signalV, mul_zero])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
lemma leaf_harvest (T : TensorModel (hereV (a := a) S))
    (hact : (leafScene x S hmenu t).Active) : x.HasHarvest S t := by
  obtain ⟨J₀, hj₀, hsig, htr⟩ := hact
  choose K hk htrack using fun i => htr (x.switch i)
  have hcred_lb : scale t / (u.Y : ℝ) ^ 7 ≤ ∫ r in window, x.credit S (leafScene x S hmenu t).slot (cut J₀ r) := by
    have hnn : 0 ≤ shrinkV u := by unfold shrinkV; positivity
    rw [leaf_credit_integral x S hmenu t hj₀, leaf_signal_eq x S hmenu t]
    change scale t / (u.Y : ℝ) ^ 7 ≤
      pair J₀ (push (realize S.toFoldedSqFull (leafScene x S hmenu t).slot) (dil (shrinkV u) (leafScene x S hmenu t).signal))
    rw [Conjectures.Bsd.PriceFixed.push_dil' (X := FoldedSqFull.State S.toFoldedSqFull)
      (Y := (leafScene x S hmenu t).Flag) (embed_toPush (embed_realize S.toFoldedSqFull (leafScene x S hmenu t).slot)), pair_dil_right hnn]
    have hmul := mul_le_mul_of_nonneg_left hsig hnn
    have hpow : shrinkV u * (scale t / (u.Y : ℝ) ^ 3) = scale t / (u.Y : ℝ) ^ 7 := by
      unfold shrinkV
      field_simp [(pow_pos (param_Y_pos u) 3).ne', (pow_pos (param_Y_pos u) 4).ne']
      try ring
    change scale t / (u.Y : ℝ) ^ 7 ≤ shrinkV u * pair J₀ ((leafScene x S hmenu t).showFlag (leafScene x S hmenu t).signal)
    linarith
  obtain ⟨r, -, hahead⟩ := aheadV measurableSet_Ioc window_volume_le x.dim (scale_pos t)
    (simple_integrableOn_window hj₀.simple _) hcred_lb
    (fun i b => leaf_toll_small x S hmenu t hj₀ (hk i) i b (htrack i))
  exact ⟨(leafScene x S hmenu t).slot, (leafScene x S hmenu t).dose, (leafScene x S hmenu t).cash, cut J₀ r, fun i => cut (K i) r,
    leaf_near x S hmenu t, (actSlot_nu_le t).trans (by norm_num),
    by rw [actSlot_width_eq t]; linarith [scale_pos t],
    fun i b w => fixed_lx (leafScene x S hmenu t) (mark_shift_lx x.l (x.sh i b w)),
    leaf_signal_fee x S hmenu t T, hj₀.mask r, fun i => (hk i).mask r, hahead⟩

end Leaf

theorem harvests_of_activation [hAct : ActivationTheoryVExact] : Harvests := by
  intro u a kit
  obtain ⟨ac, hact⟩ := hAct.activate a kit
  refine ⟨ac, fun S hmenu T n k x t low => ?_⟩
  exact leaf_harvest x S hmenu t T (hact (leafScene x S hmenu t) T low)

end HarvestProof

/-- Direct composition: `CrossTheoryExact` + `ActivationTheoryVExact` → `BlockAccessVExact`. -/
theorem blockAccessVExact_of_cross_activation
    (hc : [TapeTheoryFull] → [FlagTheory.{1}] → [ShaOpsExactSupportsFull.BasicPriceTheoryExact] →
      CrossTheoryExact)
    (ha : [TapeTheoryFull] → [FlagTheory.{1}] → [ShaOpsExactSupportsFull.PriceTheoryExact] →
      ActivationTheoryVExact) :
    BlockAccessVExact :=
  blockAccessVExact_of_harvest hc
    (fun [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact] =>
      letI : ActivationTheoryVExact := ha
      harvests_of_activation)

/-- `CHIEF-STAGE1` entry point with explicit `PlateFullFixed` + `MaskRegular`
+ `ActivationTheoryVFullFixed` (avoiding the `I04.scriptBopIntegralAt` bug at split primes). -/
theorem blockAccessVFullFixed
    [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]
    {u : ParamV} (a : ActDataV u) (kit : Jets.MatrixKitV a)
    (hfull : ∀ {E : Script} (T : FoldedSqFull E) (s : T.menu),
      Conjectures.Bsd.ShowCurtain.PlateFullFixed E (T.slot s))
    (hm : ∀ {E : Script} (T : FoldedSqFull E) (s : T.menu), MaskRegular T s)
    (hact : ActivationTheoryVFullFixed) :
    ∃ ac : AccountV a, ∀ S : ModelFull a.script, targetMenu ≤ S.menu →
      TensorModel (hereV (a := a) S) →
      ∀ q : a.arena.Offsets, a.arena.Prepared q →
        ReadyV (hereV (a := a) S) q ac.bill := by
  letI : CrossTheoryExact := crossTheoryExact_of_full hfull hm
  obtain ⟨ac, hactive⟩ := hact.activate a kit
  refine ⟨ac, fun S hmenu T q hprep => ExperimentV.ready hprep ?_⟩
  intro n k x req
  obtain ⟨d, hd, thin⟩ := Conjectures.Bsd.ShaAccessExact.narrowV req
  refine ⟨x.family S hd, ?_⟩
  intro t ht low
  rw [bill_hereV] at low
  have hh : x.HasHarvest S t := leaf_harvest x S hmenu t T
    (hactive (leafScene x S hmenu t) (fun s => hfull S.toFoldedSqFull s) T low)
  filter_upwards [eventually_cofinite_ne a.arena.p] with q' hq'
  exact x.won S t hd (thin t ht) hh hq'

end Conjectures.Bsd.ShaAccessExact
