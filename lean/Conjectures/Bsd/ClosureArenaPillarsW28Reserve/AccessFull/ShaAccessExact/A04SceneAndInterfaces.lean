import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.CrossAccessExact.C05CrossProofAndAccessExact

/-!
`ShaAccessExact.A04SceneAndInterfaces`:
Frozen verbatim `p653` (`ClosureShaOpsExactSupportsV2`) definitions for:
- `C0`, `window`, `routeFixed` (and `cut_routeFixed`, `pair_routeFixed`, `dist_routeFixed`)
- `gaussian_clip_weighted_exact` (`OAI/Flags/GaussianClip.lean`)
- `ChiExact.{multV, cashV, gridV, pullV, chargeV, supports_chargeV, cut_chargeV, nearV}`
- `SceneVExact` (`slot`, `P`, `Cut`, `Flag`, `site`, `Tensor`, `full`, `vol`,
  `marker`, `target`, `cash`, `signal`, `showFlag`, `key`, `dose`, `cut_dose`,
  `cash_eq`, `near`, `fixed`, `screen`, `grade_screen`, `cut_screen`, `targetFlag`,
  `Test`, `Tracks`, `Active`, `Pulse`, `ripple`, `Quiet`)
- Frozen target classes for parallel lanes:
  `PulseTheoryVExact`, `ActivationTheoryVExact`, `ActivationTheoryVFullFixed`.

Anchored on `CrossAccessExact.C05CrossProofAndAccessExact` (zero `p647` / blacklisted imports).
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
open Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

local instance actDataNF {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance actDataGal {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal

/-! ## 1. Window Constant & Basic `ParamV` / `actSlot` Bounds -/

/-- Verbatim `ShaFiniteness.C0` (`Gauge/Tilt.lean:16`). -/
def C0 : ℝ := 1e20

/-- Verbatim `Activation.window` (`Activation/Interface.lean:22`). -/
abbrev window : Set ℝ := Set.Ioc (-(2 * C0)) (2 * C0)

lemma window_volume_le : volume.real window ≤ 1e21 := by
  norm_num [window, Real.volume_real_Ioc, C0]

lemma pX_eq_two_pow (u : Param) : u.X = (2 : ℝ) ^ u.t := by
  simp [Param.X, Param.r, Param.pow2Aux]

lemma pOne_lt_X (u : Param) : 1 < u.X := by
  rw [pX_eq_two_pow]
  have ht : 0 < u.t := by
    by_contra h
    have ht0 : u.t = 0 := Nat.eq_zero_of_not_pos h
    have := u.t_big; simp [ht0] at this
    linarith [Real.exp_pos (1e100 : ℝ)]
  exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) ht.ne'

lemma pX_pos (u : Param) : 0 < u.X := zero_lt_one.trans (pOne_lt_X u)

lemma ph_eq (u : Param) : u.h = (u.t : ℝ) * Real.log 2 := by
  rw [Param.h, pX_eq_two_pow, Real.log_pow]

lemma ph_pos (u : Param) : 0 < u.h := Real.log_pos (pOne_lt_X u)

lemma pExp_le_L (u : Param) : Real.exp 1e100 ≤ u.L := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this; exact this
  rw [Param.L, ph_eq]
  nlinarith [u.t_big, Real.exp_pos (1e100 : ℝ)]

lemma pL_pos (u : Param) : 0 < u.L := (Real.exp_pos _).trans_le (pExp_le_L u)

lemma pL_pos_V (u : ParamV) : 0 < u.L := pL_pos u.base

lemma pX_pos_V (u : ParamV) : 0 < u.X := pX_pos u.base

/-- Non-recursive alias equal to `u.P` (avoids `maxRecDepth` on `ParamV.P`). -/
def bigP (u : ParamV) : ℝ := u.X ^ (100 * (1 + (u.dim : ℝ)))

lemma pP_eq_bigP (u : ParamV) : u.P = bigP u := by
  have heq : u.P = u.X ^ (100 * (1 + u.dim)) := by
    unfold ParamV.P Param.P ParamV.big ParamV.X ParamV.t
    rw [pX_eq_two_pow, pX_eq_two_pow, ← pow_mul, ← pow_mul]
    congr 1; ring
  rw [heq, bigP, ← Real.rpow_natCast]
  push_cast; rfl

lemma bigP_pos (u : ParamV) : 0 < bigP u :=
  Real.rpow_pos_of_pos (pX_pos_V u) _

lemma pP_pos_V (u : ParamV) : 0 < u.P := by
  rw [pP_eq_bigP]; exact bigP_pos u

lemma pConst_le_L (u : Param) {c : ℝ} (hc : c ≤ 1e90) : c ≤ u.L := by
  have h1 : 1 + 1e100 ≤ Real.exp 1e100 := by linarith [Real.add_one_le_exp (1e100 : ℝ)]
  linarith [pExp_le_L u]

lemma pConst_le_X (u : Param) {c : ℝ} (hc : c ≤ 1e90) : c ≤ u.X := by
  have h1 : (u.t : ℝ) * Real.log 2 ≤ u.X := by
    rw [← ph_eq, Param.h]
    linarith [Real.log_le_sub_one_of_pos (pX_pos u)]
  have h2 : (1 : ℝ) + 1e100 ≤ Real.exp 1e100 := by linarith [Real.add_one_le_exp (1e100 : ℝ)]
  have h3 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this; exact this
  nlinarith [u.t_big]

lemma pConst_le_X_V (u : ParamV) {c : ℝ} (hc : c ≤ 1e90) : c ≤ u.X := pConst_le_X u.base hc

lemma pL_le_X (u : Param) : u.L ≤ 100 * u.X := by
  rw [Param.L, Param.h]
  linarith [Real.log_le_sub_one_of_pos (pX_pos u)]

lemma actSlot_width_eq (q : ℚ) : (actSlot q).width = scale q * 0.1 := by
  change scale q * Real.log (scale q * Real.exp 0.1 / scale q) = scale q * 0.1
  rw [mul_div_cancel_left₀ _ (scale_pos q).ne', Real.log_exp]

lemma actSlot_nu_le (q : ℚ) : (actSlot q).nu ≤ 0.1 := by
  have hs : 0 < scale q := scale_pos q
  have hnu : (actSlot q).nu = 1 - Real.exp (-0.1) := by
    change scale q * ((scale q)⁻¹ - (scale q * Real.exp 0.1)⁻¹) = 1 - Real.exp (-0.1)
    rw [Real.exp_neg]
    field_simp [hs.ne']
  have hsub : -0.1 + 1 ≤ Real.exp (-0.1 : ℝ) := Real.add_one_le_exp (-0.1 : ℝ)
  linarith

lemma actSlot_mem_target (q : ℚ) : actSlot q ∈ targetMenu := by
  have h1 : actSlot q = thinSlot q 1 one_pos := by
    cases h : actSlot q with
    | mk toBand t t_pos b_le =>
      have ht : scale q = t := by
        have := congrArg Stamp.t h
        simpa [actSlot] using this
      simp [thinSlot, h, ht]
  rw [h1]
  have hmem : thinSlot q 1 one_pos ∈ Set.range (fun p : ℚ × {f : ℚ // 0 < f} =>
      thinSlot p.1 p.2 p.2.prop) := ⟨(q, ⟨1, one_pos⟩), rfl⟩
  exact Menu.subset_generated _ hmem

/-! ## 2. `gateAct` Scaling & Routing by Branch Gates -/

lemma gateAct_dil_exact [FlagTheory.{1}] {X : Type 1} [Flags X]
    (ρ : GateAction (Obj X)) (g : Gate) {r : ℝ} (hr : 0 ≤ r) (x : X) :
    gateAct ρ g (dil r x) = dil r (gateAct ρ g x) := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp only [dil_zero_left]
    refine cut_ext' fun t => ?_
    rw [gateAct_cut' ρ g, cut_zero]
    split
    · exact OrderIso.map_top (ρ g).toOrderIso
    · exact OrderIso.map_bot (ρ g).toOrderIso
  · refine cut_ext' fun t => ?_
    rw [gateAct_cut' ρ g, cut_dil hpos, cut_dil hpos, gateAct_cut' ρ g]

lemma gateAct_shift_exact [FlagTheory.{1}] {X : Type 1} [Flags X]
    (ρ : GateAction (Obj X)) (g : Gate) (s : ℝ) (x : X) :
    gateAct ρ g (shift x s) = shift (gateAct ρ g x) s := by
  refine cut_ext' fun t => ?_
  rw [gateAct_cut' ρ g, cut_shift, cut_shift, gateAct_cut' ρ g]

lemma gateAct_round_exact [FlagTheory.{1}] {X : Type 1} [Flags X]
    (ρ : GateAction (Obj X)) (g : Gate) (lvl : Levels) (x : X) :
    gateAct ρ g (lvl.round x) = lvl.round (gateAct ρ g x) := by
  have h1 : lvl.Supports' (gateAct ρ g (lvl.round x)) := by
    intro s t hst
    rw [gateAct_cut' ρ g, gateAct_cut' ρ g]
    exact congrArg (ρ g) (Levels.supports_round lvl x hst)
  have h2 : lvl.Supports' (lvl.round (gateAct ρ g x)) := Levels.supports_round lvl _
  refine Conjectures.Bsd.ShaAvImpossibleV1.Levels.Supports'.ext h1 h2 fun i => ?_
  rw [gateAct_cut' ρ g, Levels.cut_round, Levels.cut_round, gateAct_cut' ρ g]

def gatesFixed (D : Script) (g : D.Br → Gate) : D.Bop :=
  fun σ => Op.gate (g σ)

lemma gatesFixed_mul (D : Script) (g h : D.Br → Gate) :
    gatesFixed D (g * h) = gatesFixed D g * gatesFixed D h := by
  funext σ
  change Op.gate (S := D.S) (K := D.K) (g σ * h σ) = Op.gate (g σ) * Op.gate (h σ)
  exact Conjectures.Bsd.PriceFixed.op_gate_mul (S := D.S) (K := D.K) (g σ) (h σ)

lemma gatesFixed_one (D : Script) : gatesFixed D 1 = 1 := by
  funext σ
  change Op.gate (S := D.S) (K := D.K) 1 = 1
  exact Conjectures.Bsd.PriceFixed.op_gate_one (S := D.S) (K := D.K)

lemma gatesFixed_rat (D : Script) (g : D.Br → Gate) : scriptBopRat D (gatesFixed D g) :=
  fun σ => Conjectures.Bsd.PriceFixed.op_rat_gate (S := D.S) (K := D.K) (n := D.n) (g σ)

lemma act_gatesFixed_bijective {D : Script} {C : Stage} {V : C.Obj}
    (P : BAction D V) (g : D.Br → Gate) : Function.Bijective (P.act (gatesFixed D g)) := by
  have hleft : (P.act (gatesFixed D g⁻¹)).comp (P.act (gatesFixed D g)) = Stage.Obj.id V := by
    rw [← P.act_mul (gatesFixed_rat D g⁻¹) (gatesFixed_rat D g),
      ← gatesFixed_mul, inv_mul_cancel, gatesFixed_one, P.act_one]
  have hright : (P.act (gatesFixed D g)).comp (P.act (gatesFixed D g⁻¹)) = Stage.Obj.id V := by
    rw [← P.act_mul (gatesFixed_rat D g) (gatesFixed_rat D g⁻¹),
      ← gatesFixed_mul, mul_inv_cancel, gatesFixed_one, P.act_one]
  exact ⟨(show Function.LeftInverse (P.act (gatesFixed D g⁻¹)) (P.act (gatesFixed D g))
      from fun x => DFunLike.congr_fun hleft x).injective,
    (show Function.RightInverse (P.act (gatesFixed D g⁻¹)) (P.act (gatesFixed D g))
      from fun x => DFunLike.congr_fun hright x).surjective⟩

def homRIso {C : Stage} [C.Full] {V : C.Obj} {f : Stage.Obj.Hom V V}
    (hf : Function.Bijective f) : RIso V.Cut V.Cut where
  toOrderIso :=
    { toFun := f.map
      invFun := f.comap
      left_inv := fun U => le_antisymm
        (fun x hx => by
          obtain ⟨y, hy, hyeq⟩ := (Stage.Obj.Hom.mem_map).mp hx
          exact (hf.1 hyeq) ▸ hy)
        (fun x hx => (Stage.Obj.Hom.mem_map).mpr ⟨x, hx, rfl⟩)
      right_inv := fun U => le_antisymm
        (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := (Stage.Obj.Hom.mem_map).mp hy
          exact hx)
        (fun y hy => by
          obtain ⟨x, rfl⟩ := hf.2 y
          exact (Stage.Obj.Hom.mem_map).mpr ⟨x, hy, rfl⟩)
      map_rel_iff' := fun {U W} => by
        constructor
        · intro h x hx
          have hmem : f x ∈ f.map U := (Stage.Obj.Hom.mem_map).mpr ⟨x, hx, rfl⟩
          have hmemW : f x ∈ f.map W := h hmem
          obtain ⟨y, hy, hyeq⟩ := (Stage.Obj.Hom.mem_map).mp hmemW
          exact (hf.1 hyeq) ▸ hy
        · exact fun h => f.map_mono h }
  len_eq := Stage.Obj.Hom.len_map_of_injective hf.1

def routeFixed {D : Script} {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj}
    (P : BAction D V) (g : D.Br → Gate) : F V.Cut → F V.Cut :=
  pushF (homRIso (act_gatesFixed_bijective P g))

lemma cut_routeFixed {D : Script} {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj}
    (P : BAction D V) (g : D.Br → Gate) (x : F V.Cut) (t : ℝ) :
    cut (routeFixed P g x) t = (P.act (gatesFixed D g)).map (cut x t) :=
  push_cut (embed_toPush (riso_embed (homRIso (act_gatesFixed_bijective P g)))) x t

lemma routeFixed_one {D : Script} {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj}
    (P : BAction D V) (x : F V.Cut) : routeFixed P 1 x = x := by
  refine cut_ext' fun t => ?_
  rw [cut_routeFixed, gatesFixed_one, P.act_one, Stage.Obj.Hom.id_map]

lemma routeFixed_mul {D : Script} {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj}
    (P : BAction D V) (g h : D.Br → Gate) (x : F V.Cut) :
    routeFixed P (g * h) x = routeFixed P g (routeFixed P h x) := by
  refine cut_ext' fun t => ?_
  rw [cut_routeFixed, cut_routeFixed, cut_routeFixed, gatesFixed_mul,
    P.act_mul (gatesFixed_rat D g) (gatesFixed_rat D h), Stage.Obj.Hom.comp_map]

lemma dist_routeFixed {D : Script} {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj}
    (P : BAction D V) (g : D.Br → Gate) (x y : F V.Cut) :
    dist (routeFixed P g x) (routeFixed P g y) = dist x y := by
  have h := embed_dist_push_sq (X := F V.Cut) (Y := F V.Cut)
    (riso_embed (homRIso (act_gatesFixed_bijective P g))) x y
  rw [one_mul] at h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

lemma pair_routeFixed {D : Script} {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj}
    (P : BAction D V) (g : D.Br → Gate) (x y : F V.Cut) :
    pair (routeFixed P g x) (routeFixed P g y) = pair x y := by
  have h := embed_pair_push (X := F V.Cut) (Y := F V.Cut)
    (riso_embed (homRIso (act_gatesFixed_bijective P g))) x y
  rwa [one_mul] at h

/-! ## 3. Gaussian Clipping Error (`OAI/Flags/GaussianClip.lean`) -/

section GaussianClip
variable {X : Type 1} [Flags X] [FlagTheory.{1}]

private lemma clip_point_bound {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (max (min t a) (-a) - t) ^ 2 ≤ t ^ 8 / a ^ 6 := by
  rcases le_total t (-a) with ht | ht
  · rw [max_eq_right (le_trans (min_le_left ..) ht), le_div_iff₀ (by positivity)]
    calc (-a - t) ^ 2 * a ^ 6 ≤ (-t) ^ 2 * (-t) ^ 6 := by gcongr <;> linarith
      _ = t ^ 8 := by ring
  rw [max_eq_left (le_min ht (by linarith))]
  rcases le_total t a with h | h
  · rw [min_eq_left h, sub_self]; norm_num; positivity
  · rw [min_eq_right h, show (a - t) ^ 2 = (t - a) ^ 2 by ring, le_div_iff₀ (by positivity)]
    calc (t - a) ^ 2 * a ^ 6 ≤ t ^ 2 * t ^ 6 := by gcongr; linarith
      _ = t ^ 8 := by ring

private lemma tail_point_bound (x : ℝ) :
    x ^ 8 ≤ 40320 * (Real.exp x + Real.exp (-x)) := by
  have hpos (y : ℝ) (hy : 0 ≤ y) : y ^ 8 ≤ 40320 * Real.exp y := by
    have h := Real.pow_div_factorial_le_exp y hy 8
    norm_num [Nat.factorial] at h
    linarith
  rcases le_total 0 x with hx | hx
  · linarith [hpos x hx, Real.exp_pos (-x)]
  · linarith [hpos (-x) (by linarith), Real.exp_pos x]

private lemma clip_bound_gaussian (v : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    ∫ t, (max (min t a) (-a) - t) ^ 2 ∂gaussianReal 0 v ≤ 1e6 * (v : ℝ) ^ 4 / a ^ 6 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [min_eq_left ha.le, max_eq_left (neg_nonpos.mpr ha.le)]
  have hv' : 0 < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  let r := (Real.sqrt v)⁻¹
  have hr : (v : ℝ) * r ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hv'.le, mul_inv_cancel₀ hv'.ne']
  have hm (x : ℝ) : (∫ t, Real.exp (x * t) ∂gaussianReal 0 v) =
      Real.exp (0 * x + (v : ℝ) * x ^ 2 / 2) := congrFun mgf_fun_id_gaussianReal x
  refine le_trans (b := ∫ t, (v : ℝ) ^ 4 *
      (40320 * (Real.exp (r * t) + Real.exp (-r * t))) / a ^ 6 ∂gaussianReal 0 v) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ?_ ?_
    · exact ((((integrable_exp_mul_gaussianReal r).add
        (integrable_exp_mul_gaussianReal (-r))).const_mul _).const_mul _).div_const _
    · exact .of_forall fun t => (clip_point_bound ha t).trans
        (div_le_div_of_nonneg_right (by
          rw [neg_mul]
          refine le_trans (b := (v : ℝ) ^ 4 * (r * t) ^ 8) ?_
            (mul_le_mul_of_nonneg_left (tail_point_bound _) (by positivity))
          rw [mul_pow, ← mul_assoc, show (8 : ℕ) = 2 * 4 from rfl, pow_mul r, ← mul_pow,
            hr, one_pow, one_mul]) (by positivity))
  · rw [integral_div, integral_const_mul, integral_const_mul,
      integral_add (integrable_exp_mul_gaussianReal r) (integrable_exp_mul_gaussianReal (-r)),
      hm, hm, neg_sq, hr, zero_mul, zero_mul, zero_add]
    have hexp : Real.exp (1 / 2) ≤ 2 := by
      rw [← Real.le_log_iff_exp_le (by norm_num)]
      simpa [show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num] using
        Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [mul_comm (1e6 : ℝ)]
    have h4 : (40320 : ℝ) * (Real.exp (1 / 2) + Real.exp (1 / 2)) ≤ 1e6 := by linarith
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)

lemma gaussian_clip_weighted_exact {x : X} {a c : ℝ} {v : ℝ≥0}
    (h : displ 0 x = ENNReal.ofReal c • gaussianReal 0 v)
    (hc : 0 ≤ c) (ha : 0 < a) :
    dist x (clip x (-a) a) ^ 2 ≤ c * (1e6 * (v : ℝ) ^ 4 / a ^ 6) := by
  obtain ⟨S, hS, hx, hy⟩ := exists_maxFlat_pair' x (clip x (-a) a)
  obtain ⟨μ, k⟩ := ScoreTheory.scores_scale hS zero_le_one
  have ex : μ.map (fun ω => ω x) = displ 0 x := by simpa using k.map_eval hx
  have ey : μ.map (fun ω => ω (clip x (-a) a) - ω x) = displ x (clip x (-a) a) := by
    simpa using k.map_diff hx hy
  have hsq : dist x (clip x (-a) a) ^ 2 = ∫ t, (max (min t a) (-a) - t) ^ 2 ∂displ 0 x := by
    have hsec : (∫ t, t ^ 2 ∂displ x (clip x (-a) a)) = dist x (clip x (-a) a) ^ 2 :=
      ((DisplAPI.laws X).displ_area x (clip x (-a) a)).trans
        (((DisplAPI.laws X).area_eq_iff (BT.tight x)).mpr (BT.tight _))
    rw [← hsec, ← ey, ← ex,
      integral_map (by fun_prop) (by fun_prop),
      integral_map (measurable_pi_apply x).aemeasurable (by fun_prop)]
    refine integral_congr_ae ?_
    have hb := Conjectures.Bsd.PriceFixed.maxFlat_anchor_mem hS a
    filter_upwards [k.ae_inf hx hb, k.ae_sup (Conjectures.Bsd.PriceFixed.maxFlat_inf_mem hS hx hb)
      (Conjectures.Bsd.PriceFixed.maxFlat_anchor_mem hS (-a)),
      k.ae_anchor (-a), k.ae_anchor a] with ω h₁ h₂ h₃ h₄
    rw [clip, h₂, h₁, h₃, h₄]
  rw [hsq, h, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (clip_bound_gaussian v ha) hc

end GaussianClip

/-! ## 4. Marker Charge Grid (`ShaAV/SF/Chi/Score.lean`) -/

namespace ChiExact

/-- Uniform finite grid on `[a, b]` with step `≤ δ`. -/
def uniformGrid (a b δ : ℝ) (hab : a < b) (_hδ : 0 < δ) : Levels :=
  let N : ℕ := max 1 ⌈(b - a) / δ⌉₊
  { n := N
    val := fun i => a + (i.val : ℝ) * ((b - a) / (N : ℝ))
    strictMono := fun i j hij => by
      have hN : (0 : ℝ) < (N : ℝ) := by
        exact_mod_cast (show 0 < N from lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
      have hstep : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hN
      have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
      linarith [mul_lt_mul_of_pos_right hij' hstep] }

lemma uniformGrid_lo (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ) :
    (uniformGrid a b δ hab hδ).val 0 = a := by
  simp [uniformGrid]

lemma uniformGrid_hi (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ) :
    (uniformGrid a b δ hab hδ).hi = b := by
  unfold Levels.hi uniformGrid
  dsimp only
  have hN : (0 : ℝ) < (max 1 ⌈(b - a) / δ⌉₊ : ℕ) := by
    exact_mod_cast (show 0 < max 1 ⌈(b - a) / δ⌉₊ from lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
  rw [Fin.val_last, mul_div_cancel₀ _ hN.ne']
  ring

lemma uniformGrid_mesh_le (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ) :
    (uniformGrid a b δ hab hδ).mesh ≤ δ := by
  have hN : (b - a) / δ ≤ (max 1 ⌈(b - a) / δ⌉₊ : ℕ) := by
    calc (b - a) / δ ≤ (⌈(b - a) / δ⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (max 1 ⌈(b - a) / δ⌉₊ : ℕ) := by exact_mod_cast le_max_right 1 _
  have hNpos : (0 : ℝ) < (max 1 ⌈(b - a) / δ⌉₊ : ℕ) := by
    exact_mod_cast (show 0 < max 1 ⌈(b - a) / δ⌉₊ from lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
  have hstep : (b - a) / (max 1 ⌈(b - a) / δ⌉₊ : ℕ) ≤ δ := by
    rw [div_le_iff₀ hNpos]
    have := (div_le_iff₀ hδ).mp hN
    linarith
  unfold Levels.mesh
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro x (rfl | ⟨i, rfl⟩)
  · exact hδ.le
  · unfold Levels.jump uniformGrid
    dsimp only
    change a + ((i.val + 1 : ℕ) : ℝ) * ((b - a) / (max 1 ⌈(b - a) / δ⌉₊ : ℕ)) -
      (a + (i.val : ℝ) * ((b - a) / (max 1 ⌈(b - a) / δ⌉₊ : ℕ))) ≤ δ
    have heq : a + ((i.val + 1 : ℕ) : ℝ) * ((b - a) / (max 1 ⌈(b - a) / δ⌉₊ : ℕ)) -
        (a + (i.val : ℝ) * ((b - a) / (max 1 ⌈(b - a) / δ⌉₊ : ℕ))) =
        (b - a) / (max 1 ⌈(b - a) / δ⌉₊ : ℕ) := by push_cast; ring
    rw [heq]
    exact hstep

def multV (u : ParamV) (q : ℚ) : ℝ := scale q * bigP u * u.L
def cashV (u : ParamV) (q : ℚ) : ℝ := multV u q * bigP u

lemma multV_eq (u : ParamV) (q : ℚ) : multV u q = scale q * u.P * u.L := by
  unfold multV; rw [pP_eq_bigP]

lemma cashV_eq (u : ParamV) (q : ℚ) : cashV u q = scale q * u.P ^ 2 * u.L := by
  unfold cashV multV; rw [pP_eq_bigP]; ring

lemma mult_posV (u : ParamV) (q : ℚ) : 0 < multV u q :=
  mul_pos (mul_pos (scale_pos q) (bigP_pos u)) (pL_pos_V u)

lemma cash_posV (u : ParamV) (q : ℚ) : 0 < cashV u q :=
  mul_pos (mult_posV u q) (bigP_pos u)

def gridV (u : ParamV) (q : ℚ) : Levels :=
  uniformGrid (-(2 * cashV u q)) 0 (scale q / (bigP u) ^ 2)
    (by linarith [cash_posV u q])
    (div_pos (scale_pos q) (pow_pos (bigP_pos u) 2))

lemma loV (u : ParamV) (q : ℚ) : (gridV u q).val 0 = -(2 * cashV u q) :=
  uniformGrid_lo ..

lemma hiV (u : ParamV) (q : ℚ) : (gridV u q).hi = 0 :=
  uniformGrid_hi ..

lemma meshV (u : ParamV) (q : ℚ) : (gridV u q).mesh ≤ scale q / u.P ^ 2 := by
  rw [pP_eq_bigP]; exact uniformGrid_mesh_le ..

def pullV (u : ParamV) (q : ℚ) (t : ℝ) : ℝ := (t + cashV u q) / multV u q

def chargeV [FlagTheory.{1}] {L : Type 1} [RankLat L] (u : ParamV) (q : ℚ) (x : F L) : F L :=
  (gridV u q).round (shift (dil (multV u q) x) (-cashV u q))

lemma supports_chargeV [FlagTheory.{1}] {L : Type 1} [RankLat L] (u : ParamV) (q : ℚ) (x : F L) :
    SupportsExact (gridV u q) (chargeV u q x) :=
  Levels.supports_round (gridV u q) _

lemma cut_chargeV [FlagTheory.{1}] {L : Type 1} [RankLat L] (u : ParamV) (q : ℚ) (x : F L)
    (i : Fin (gridV u q).n) :
    cut (chargeV u q x) ((gridV u q).val i.succ) =
      cut x (pullV u q ((gridV u q).val i.succ)) := by
  rw [chargeV, Levels.cut_round, cut_shift, cut_dil (mult_posV u q), sub_neg_eq_add]
  rfl

private lemma nearV_alg {s P L v : ℝ} (hs : 0 < s) (hP : 0 < P) (hL : 0 < L)
    (hv_nn : 0 ≤ v) (hv_le : v ≤ L ^ (0.001 : ℝ)) (hP2 : 2 ≤ P)
    (hL1 : 1 ≤ L) (hbig : 4e6 * L ^ 3 ≤ P ^ 2) :
    s / P ^ 2 + s * P * L * Real.sqrt (1e6 * v ^ 4 / P ^ 6) ≤ s / P := by
  have hLr4 : (L ^ (0.001 : ℝ)) ^ 4 ≤ L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    calc L ^ ((0.001 : ℝ) * 4) ≤ L ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  have h2 : s * P * L * Real.sqrt (1e6 * v ^ 4 / P ^ 6) ≤ s / (2 * P) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (s * P * L) ^ 2 * (1e6 * v ^ 4 / P ^ 6)
        ≤ (s * P * L) ^ 2 * (1e6 * (L ^ (0.001 : ℝ)) ^ 4 / P ^ 6) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_nn hv_le 4) (by norm_num))
            (by positivity)) (sq_nonneg _)
      _ ≤ (s * P * L) ^ 2 * (1e6 * L / P ^ 6) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLr4 (by norm_num)) (by positivity)) (sq_nonneg _)
      _ = (s / (2 * P)) ^ 2 * (4e6 * L ^ 3 / P ^ 2) := by field_simp [hP.ne']; ring
      _ ≤ (s / (2 * P)) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hbig) (sq_nonneg _)
      _ = (s / (2 * P)) ^ 2 := by ring
  have h1 : s / P ^ 2 ≤ s / (2 * P) :=
    div_le_div_of_nonneg_left hs.le (by positivity) (by nlinarith)
  calc s / P ^ 2 + s * P * L * Real.sqrt (1e6 * v ^ 4 / P ^ 6)
      ≤ s / (2 * P) + s / (2 * P) := by linarith
    _ = s / P := by ring

lemma nearV_of_law [FlagTheory.{1}] {L : Type 1} [RankLat L] {u : ParamV} {q : ℚ}
    {y : F L} {α : Type}
    (hlaw : displ 0 y =
      ENNReal.ofReal (1 : ℝ) • gaussianReal 0 (Real.toNNReal (Real.log (Nat.card α) / u.h)))
    (k : Real.log (Nat.card α) ≤ u.L ^ (0.001 : ℝ) * u.h)
    (hone : rate (F L) = 1) :
    dist (shift (chargeV u q y) (cashV u q)) (dil (multV u q) y) ≤ scale q / u.P := by
  let g := gridV u q
  have hm : 0 < multV u q := mult_posV u q
  have hP : 0 < bigP u := bigP_pos u
  have hL : 0 < u.L := pL_pos_V u
  have hs : 0 < scale q := scale_pos q
  have hclip_eq :
      shift (clip (shift (dil (multV u q) y) (-cashV u q)) (-(2 * cashV u q)) 0) (cashV u q) =
      dil (multV u q) (clip y (-bigP u) (bigP u)) := by
    have ha : -(2 * cashV u q) = multV u q * (-bigP u) + (-cashV u q) := by unfold cashV; ring
    have hb : (0 : ℝ) = multV u q * bigP u + (-cashV u q) := by unfold cashV; ring
    rw [ha, hb, ← shift_clip, ← dil_clip hm.le, shift_shift, neg_add_cancel, shift_zero]
  have hstep1 : dist (shift (chargeV u q y) (cashV u q))
      (dil (multV u q) (clip y (-bigP u) (bigP u))) ≤ g.mesh := by
    rw [← hclip_eq, dist_shift]
    have hrc : dist (g.round (shift (dil (multV u q) y) (-cashV u q)))
        (clip (shift (dil (multV u q) y) (-cashV u q)) g.lo g.hi) ≤
        Real.sqrt (rate (F L)) * g.mesh :=
      Levels.dist_round_clip g _
    rw [show g.lo = -(2 * cashV u q) from loV u q, hiV, hone, Real.sqrt_one, one_mul] at hrc
    exact hrc
  let vv : ℝ := (Real.toNNReal (Real.log (Nat.card α) / u.h) : ℝ)
  have hvv_nn : 0 ≤ vv := NNReal.coe_nonneg _
  have hvv_le : vv ≤ u.L ^ (0.001 : ℝ) := by
    have hmax : vv = max (Real.log (Nat.card α) / u.h) 0 := by
      simp [vv, Real.coe_toNNReal]
    rw [hmax]
    exact max_le ((div_le_iff₀ (ph_pos u.base)).mpr k) (Real.rpow_nonneg hL.le _)
  have htail_sq : dist (clip y (-bigP u) (bigP u)) y ^ 2 ≤ 1e6 * vv ^ 4 / (bigP u) ^ 6 := by
    rw [dist_comm]
    have hg := gaussian_clip_weighted_exact (v := Real.toNNReal (Real.log (Nat.card α) / u.h))
      hlaw zero_le_one hP
    rwa [one_mul] at hg
  have htail_lin : dist (dil (multV u q) (clip y (-bigP u) (bigP u))) (dil (multV u q) y) ≤
      scale q * bigP u * u.L * Real.sqrt (1e6 * vv ^ 4 / (bigP u) ^ 6) := by
    rw [dist_dil hm.le]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le htail_sq) hm.le
  have hX1e9 : (1e9 : ℝ) ≤ u.X := pConst_le_X_V u (by norm_num : (1e9 : ℝ) ≤ 1e90)
  have hX100 : u.X ^ 100 ≤ bigP u := by
    unfold bigP
    calc u.X ^ 100 = u.X ^ (100 : ℝ) := by norm_cast
      _ ≤ u.X ^ (100 * (1 + (u.dim : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (pOne_lt_X u.base).le
          (by nlinarith [Nat.cast_nonneg (α := ℝ) u.dim])
  have hbig : 4e6 * u.L ^ 3 ≤ (bigP u) ^ 2 := by
    have hL3 : u.L ^ 3 ≤ (100 * u.X) ^ 3 := pow_le_pow_left₀ hL.le (pL_le_X u.base) 3
    have hX4 : 4e6 * (100 * u.X) ^ 3 ≤ u.X ^ 200 := by
      have hX197 : (4e12 : ℝ) ≤ u.X ^ 197 := by
        calc (4e12 : ℝ) ≤ u.X ^ 2 := by nlinarith
          _ ≤ u.X ^ 197 := pow_le_pow_right₀ (pOne_lt_X u.base).le (by norm_num)
      calc 4e6 * (100 * u.X) ^ 3 = 4e12 * u.X ^ 3 := by ring
        _ ≤ u.X ^ 197 * u.X ^ 3 := mul_le_mul_of_nonneg_right hX197 (by positivity)
        _ = u.X ^ 200 := by ring
    calc 4e6 * u.L ^ 3 ≤ 4e6 * (100 * u.X) ^ 3 := mul_le_mul_of_nonneg_left hL3 (by norm_num)
      _ ≤ u.X ^ 200 := hX4
      _ = (u.X ^ 100) ^ 2 := by ring
      _ ≤ (bigP u) ^ 2 := pow_le_pow_left₀ (by positivity) hX100 2
  have hP2 : 2 ≤ bigP u := by
    have : (2 : ℝ) ≤ u.X ^ 100 := by
      calc (2 : ℝ) ≤ u.X := by linarith
        _ = u.X ^ 1 := by ring
        _ ≤ u.X ^ 100 := pow_le_pow_right₀ (pOne_lt_X u.base).le (by norm_num)
    linarith
  have hL1 : 1 ≤ u.L := pConst_le_L u.base (by norm_num : (1 : ℝ) ≤ 1e90)
  have htri := dist_triangle (shift (chargeV u q y) (cashV u q))
    (dil (multV u q) (clip y (-bigP u) (bigP u))) (dil (multV u q) y)
  have halg := nearV_alg hs hP hL hvv_nn hvv_le hP2 hL1 hbig
  rw [pP_eq_bigP]
  have hmesh : g.mesh ≤ scale q / (bigP u) ^ 2 := uniformGrid_mesh_le ..
  linarith

end ChiExact

/-! ## 5. Verbatim `p653` Activation Scene & Frozen Parallel-Lane Interfaces -/

/-- Activation scene anchored directly on `p653` (`ModelFull`, `Cross.Dose`, `Cross.Mask`,
`SupportsExact`). Verbatim `OAI/NumberTheory/ShaAV/SF/Activation/Scene.lean`. -/
structure SceneVExact [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} (d : ActDataV u) where
  S : ModelFull d.script
  menu : targetMenu ≤ S.menu
  q : ℚ
  M : Type
  α : Type
  l : LayoutV u M
  tag : VPlace d.K d.arena.p → M → α
  balanced (v : VPlace d.K d.arena.p) : Balanced (tag v ∘ l.mark)
  entropy_lo : u.h ≤ Real.log (Nat.card α)
  entropy_hi : Real.log (Nat.card α) ≤ u.L ^ (0.001 : ℝ) * u.h

namespace SceneVExact

variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : SceneVExact d)

abbrev slot : c.S.menu := ⟨actSlot c.q, c.menu (actSlot_mem_target c.q)⟩
abbrev P := c.S.slot c.slot
abbrev Cut := c.P.obj.Cut
abbrev Flag := F c.Cut

abbrev site [ShaOpsExactSupportsFull.PriceTheoryExact] :=
  ModelFullExact.exactSite c.S d.arena.unram targetMenu
abbrev Tensor [ShaOpsExactSupportsFull.PriceTheoryExact] := TensorModel c.site

theorem full :
    letI : c.S.W.Sound := c.S.sound
    Conjectures.Bsd.ShowCurtain.PlateFullFixed d.script c.P := c.S.full c.slot
theorem vol : c.P.obj.vol = (actSlot c.q).width := c.S.slot_vol c.slot

def marker (v : VPlace d.K d.arena.p) : FoldedSqFull.State c.S.toFoldedSqFull :=
  dil (Real.sqrt u.base.h)⁻¹ (c.S.meter.read (c.tag v ∘ c.l.mark))

def target (v : VPlace d.K d.arena.p) : FoldedSqFull.State c.S.toFoldedSqFull :=
  dil (scale c.q * bigP u * u.L) (c.marker v)

def cash : ℝ := scale c.q * (bigP u) ^ 2 * u.L

def signal : FoldedSqFull.State c.S.toFoldedSqFull :=
  dil (Real.sqrt (pG u))⁻¹ (c.S.meter.read c.l.y)

def showFlag (x : FoldedSqFull.State c.S.toFoldedSqFull) : c.Flag :=
  pushF (realize c.S.toFoldedSqFull c.slot) x

def key (w : FinEmb d.K d.arena.p) (σ : d.script.Br) : c.M → c.α :=
  c.tag (VPlace.mk (w.comp σ))

lemma cheap_marker (v : VPlace d.K d.arena.p) :
    Lives (cheapLattice' c.S.toFoldedSqFull) (c.marker v) := by
  intro r
  have hpos : 0 < (Real.sqrt u.base.h)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (ph_pos u.base))
  change cut (dil (Real.sqrt u.base.h)⁻¹ (c.S.meter.read (c.tag v ∘ c.l.mark))) r ∈ _
  rw [cut_dil hpos]
  exact c.S.cheap_eval (reading (c.tag v ∘ c.l.mark)) _

/-- Concrete marker dose on `p653` `Cross.Dose` (verbatim `Chi/Dose.lean:29-35`). -/
def dose : Dose c.S.toFoldedSqFull d.arena.p where
  active := d.arena.unram
  g := ChiExact.gridV u c.q
  Q v := ChiExact.chargeV u c.q (c.marker v)
  supports _ := ChiExact.supports_chargeV u c.q _
  hi := ChiExact.hiV u c.q
  cheap v t := by
    let hs := ChiExact.supports_chargeV u c.q (c.marker v)
    change c.S.tape.Cheap (cut (ChiExact.chargeV u c.q (c.marker v)) t).val
    cases t using (ChiExact.gridV u c.q).cases with
    | lo hk =>
      rw [Conjectures.Bsd.ShaAvImpossibleV1.Levels.Supports'.lo hs hk]
      exact c.S.tape_valid.cheap_top
    | hi hk =>
      rw [Conjectures.Bsd.ShaAvImpossibleV1.Levels.Supports'.hi hs hk]
      exact c.S.tape_valid.cheap_bot
    | gap i hl hr =>
      rw [Conjectures.Bsd.ShaAvImpossibleV1.Levels.Supports'.gap hs i hl hr, ChiExact.cut_chargeV]
      exact c.cheap_marker v _

lemma cut_dose (v : VPlace d.K d.arena.p) (i : Fin c.dose.g.n) :
    cut (c.dose.Q v) (c.dose.g.val i.succ) =
      cut (c.marker v) (ChiExact.pullV u c.q (c.dose.g.val i.succ)) :=
  ChiExact.cut_chargeV u c.q _ i

lemma cash_eq : c.cash = ChiExact.cashV u c.q := by
  unfold cash ChiExact.cashV ChiExact.multV; ring

/-- Target flag type of the charged screen bar (verbatim `Activation/Screen.lean:24`). -/
abbrev ScreenFlag (w : FinEmb d.K d.arena.p) :=
  F ((c.dose.can c.slot c.slot.val.width).bar ⟨d.arena.p, VPlace.mk w⟩ (bigP u)).Cut

def screen (w : FinEmb d.K d.arena.p) (x : c.Flag) : c.ScreenFlag w :=
  pushF (c.dose.bar c.slot w (bigP u)) x

lemma grade_screen (w : FinEmb d.K d.arena.p) : Grade (bigP u) (c.dose.bar c.slot w (bigP u)) := by
  letI : c.S.W.Sound := c.S.sound
  exact Cross.grade_trace (c.dose.can c.slot c.slot.val.width) ⟨d.arena.p, VPlace.mk w⟩ (bigP_pos u).le

lemma cut_screen (w : FinEmb d.K d.arena.p) (x : c.Flag) (t : ℝ) :
    cut (c.screen w x) t = c.dose.bar c.slot w (bigP u) (cut x t) :=
  push_cut (grade_toPush (c.grade_screen w)) x t

def targetFlag (sh : c.M → pΓ u) (J₀ : c.Flag) : c.Flag :=
  routeFixed c.P.toBAction (fun _ => c.l.shift sh) J₀

/-- Test flag condition (verbatim `Activation/Interface.lean:27-32`). -/
structure Test [ShaOpsExactSupportsFull.BasicPriceTheoryExact] (J : c.Flag) : Prop where
  simple : Simple J
  cap : InCap (-(2 * C0)) (2 * C0) J
  mask (t : ℝ) : Mask c.S.toFoldedSqFull c.slot (cut J t)
  cost : (∫ t in window, c.dose.cost c.slot (cut J t)) ≤ scale c.q * u.X ^ 51

def Tracks [ShaOpsExactSupportsFull.BasicPriceTheoryExact]
    (J₀ : c.Flag) (s : SwitchV d.arena c.M) (J : c.Flag) : Prop :=
  ∀ (ev : Finset (FinEmb d.K d.arena.p)) (sh : FinEmb d.K d.arena.p → c.M → pΓ u),
    s.Realizes ev sh c.tag →
      ((∑ w ∈ ev, dist (c.screen w J) (c.screen w (c.targetFlag (sh w) J₀)) ^ 2) /
        (ev.card : ℝ)) ≤ scale c.q * u.P / u.L ^ (0.01 : ℝ)

def Active [ShaOpsExactSupportsFull.BasicPriceTheoryExact] : Prop :=
  ∃ J₀ : c.Flag, c.Test J₀ ∧
    scale c.q / (u.Y : ℝ) ^ 3 ≤ pair J₀ (c.showFlag c.signal) ∧
    ∀ s : SwitchV d.arena c.M, ∃ J : c.Flag, c.Test J ∧ c.Tracks J₀ s J

/-- Slot seed properties for charge shifts (verbatim `Activation/Pulse.lean`). -/
structure Pulse (Y : c.Flag) : Prop where
  size_sq : size Y ^ 2 ≤ scale c.q
  fixed (g : d.script.Br → Gate) (hg : ∀ σ x, c.l.mark (g σ x) = c.l.mark x) :
    routeFixed c.P.toBAction g Y = Y
  ortho {x : FoldedSqFull.State c.S.toFoldedSqFull} (hx : c.S.meter.Ch c.l.mark.bits x) :
    pair Y (c.showFlag x) = 0
  absorb (v : VPlace d.K d.arena.p) (a : d.script.Br → c.α → pΓ u) :
    let H := cadd Y (c.showFlag (c.marker v))
    dist (routeFixed c.P.toBAction (fun σ => c.l.shift (a σ ∘ c.tag v)) H) H ^ 2 ≤
      scale c.q / u.L ^ (0.2 : ℝ)

def ripple (w : FinEmb d.K d.arena.p) (a : d.script.Br → c.α → pΓ u) (σ : d.script.Br) : Gate :=
  c.l.shift (a σ ∘ c.key w σ)

/-- Quiet seed under charge-relative shifts (verbatim `Activation/Quiet.lean`). -/
def Quiet (Y : c.Flag) : Prop :=
  ∃ ε : FinEmb d.K d.arena.p → ℝ,
    (∀ w, 0 ≤ ε w) ∧
    ((∑ w, ε w) / (Fintype.card (FinEmb d.K d.arena.p) : ℝ)) ≤ scale c.q * u.X ^ 10 ∧
    ∀ w a, dist (c.screen w (routeFixed c.P.toBAction (c.ripple w a) Y)) (c.screen w Y) ^ 2 ≤
      scale c.q * u.P / u.L ^ (0.1 : ℝ) + ε w

end SceneVExact

/-! ## 6. Frozen Parallel-Lane Classes (`PulseTheoryVExact`, `ActivationTheoryVExact`) -/

/-- Frozen target for our `Chi` / `Pulse` lane (verbatim `ShaFiniteness.PulseTheoryV`). -/
class PulseTheoryVExact [TapeTheoryFull] [FlagTheory.{1}] : Prop where
  quiet {u : ParamV} {d : ActDataV u} {c : SceneVExact d}
    (low : (c.P.can (actSlot c.q).width).mass ≤ scale c.q * u.L ^ 4)
    {Y : c.Flag} (seed : c.Pulse Y) : c.Quiet Y

/-- Frozen target for `Activation` (verbatim `ShaFiniteness.ActivationTheoryV`). -/
class ActivationTheoryVExact [TapeTheoryFull] [FlagTheory.{1}]
    [ShaOpsExactSupportsFull.PriceTheoryExact] : Prop where
  activate {u : ParamV} (d : ActDataV u) (kit : Jets.MatrixKitV d) :
    ∃ ac : AccountV d, ∀ c : SceneVExact d,
      c.Tensor → ac.bill c.q c.S.fee ≤ 21 → c.Active

/-- Same activation theorem, allowing a `PlateFullFixed` hypothesis on the model
(so `CHIEF-STAGE1` can feed `InitialTheory`'s `ModelFullFixed` directly). -/
class ActivationTheoryVFullFixed [TapeTheoryFull] [FlagTheory.{1}]
    [ShaOpsExactSupportsFull.PriceTheoryExact] : Prop where
  activate {u : ParamV} (d : ActDataV u) (kit : Jets.MatrixKitV d) :
    ∃ ac : AccountV d, ∀ c : SceneVExact d,
      (∀ s,
        letI : c.S.W.Sound := c.S.sound
        Conjectures.Bsd.ShowCurtain.PlateFullFixed d.script (c.S.slot s)) →
      c.Tensor → ac.bill c.q c.S.fee ≤ 21 → c.Active

end Conjectures.Bsd.ShaAccessExact
