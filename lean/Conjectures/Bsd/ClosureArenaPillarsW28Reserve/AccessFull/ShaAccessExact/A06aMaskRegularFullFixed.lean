import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.CrossAccessExact.C04TransportAndEstimates
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse03

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, ShaFiniteness, Laminate and MaskCal,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed.FSBase
open Conjectures.Bsd.FsRebuildFixed
open Conjectures.Bsd.FsRebuildFixed.OpExt
open Stage Stage.Obj Filter

/- Uses the folded-square lemmas of FR04e, V05e, OpsFeeFull, OpsFeeView
and OpsGoodView with the bundle API imported by Cross. -/
namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Mask
open Conjectures.Bsd.ShaAvCoarseV1 (Unram)
open WC Topology
variable {D : Script} [TapeTheoryFull]
section
variable (S : FoldedSqFull D) (B : S.tape.Hist)
theorem feeCurrent (h : FoldedValidFull S B) : ScCurrent S.toSquareFull S.Good S.view B where
  core := {
    adm := S.tie.adm
    bot := S.tie.bot
    top := S.tie.top
    grade := S.tie.grade
    show_grade := S.tie.show_grade
    split := S.tie.split
    len_branch := S.tie.len_branch
    cal_branch := S.tie.cal_branch }
  active := h.active
  good m hm := (h.fine m hm).good

end
theorem feeOrtho (S : SquareFull D) (s : S.menu) :
    Ortho (fun σ : D.Br => (S.slot s).pr {σ}) ∧
      ∑ σ : D.Br, (S.slot s).pr {σ} = (S.slot s).obj.id := by
  have h := proj_ortho (S.slot s).toBAction
  exact ⟨⟨h.sq, fun hne => h.mul hne⟩, sum_proj (S.slot s).toBAction⟩

def moveCost {Q : SquareFull D} (t : TapeFull Q) (m : Move D.K t.Cut) : ℝ :=
  VPlaceWeight m.v.2 * m.d

variable (S : FoldedSqFull D)

theorem feeLenView (s : S.menu) {X : S.tape.Cut} (hx : S.Good X) :
    len (S.view s X) = s.val.width * len X := by
  obtain ⟨h, he⟩ := feeOrtho S.toSquareFull s
  rw [h.len_eq_sum he (S.tie.split s hx),
      show (∑ σ : D.Br, len (((S.slot s).pr {σ}).map (S.view s X))) =
        ∑ _ : D.Br, s.val.width / Conjectures.Bsd.ShowCurtain.scriptGFixed D * len X from
        Finset.sum_congr rfl fun σ _ => S.tie.len_branch s σ hx,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_br_eq_scriptGFixed]
  field_simp [(Conjectures.Bsd.ShowCurtain.scriptGFixed_pos D).ne']

theorem feeGapView (s : S.menu) {X Y : S.tape.Cut} (hx : S.Good X) (hy : S.Good Y) :
    gap (S.view s X) (S.view s Y) = s.val.width * gap X Y := by
  have hg := (S.tie.grade hx hy (op_is_good_one D)).1
  have h := (S.tie.show_grade s hx hy (op_is_good_one D)).1
  have hv : (S.slot s).vert 1 = (1 : Stage.Obj.Hom (S.slot s).obj (S.slot s).obj) := (S.slot s).act_one
  rw [S.tape_valid.act_one, show Hom.comap (1 : Hom S.tape.Reg S.tape.Reg) Y = Y from
    Cut.ext fun _ => Iff.rfl] at hg h
  rw [hv, show Hom.comap (1 : Hom (S.slot s).obj (S.slot s).obj) (S.view s Y) = S.view s Y from
    Cut.ext fun _ => Iff.rfl] at h
  rw [gap, gap, ← h, feeLenView S s hx, feeLenView S s hg, mul_sub]

theorem feeMove (X : S.tape.Cut) (c : ℝ) :
    ∃ m : Move D.K S.tape.Cut, m.X = X ∧ Unram D.K m.v.1 ∧ c < moveCost S.tape m := by
  let q := Script.otherPrime D ⟨2, Nat.prime_two⟩
  have hne : (Finset.univ : Finset (VPlace D.K q)).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    have := sum_VPlaceWeight (K := D.K) (p := q)
    rw [he, Finset.sum_empty] at this
    norm_num at this
  obtain ⟨v, _⟩ := hne
  have hp := VPlaceWeight_pos v
  refine ⟨⟨⟨q,v⟩,(|c|+1) / VPlaceWeight v, div_nonneg (by positivity) hp.le, X⟩,
    rfl, Script.unram_otherPrime D _, ?_⟩
  change c < VPlaceWeight v * ((|c|+1) / VPlaceWeight v)
  rw [mul_div_cancel₀ _ hp.ne']
  linarith [le_abs_self c]

theorem feeLeak (B : S.tape.Hist) (m : Move D.K S.tape.Cut) (hm : S.tape.Small m.X)
    {w : ℝ} {Y : S.tape.Cut} (oy : S.tape.Opt (m :: B) w Y) :
    (moveCost S.tape m - w) * gap Y m.X ≤ S.tape.deg B (m.X ⊔ Y) - S.tape.deg B m.X := by
  have hg := S.tape_valid.delay_good (m :: B)
  have hs : S.tape.deg (m :: B) m.X + S.tape.deg (m :: B) Y ≤
      S.tape.deg (m :: B) (m.X ⊓ Y) + S.tape.deg (m :: B) (m.X ⊔ Y) := hg.super hm oy.1
  have hi : S.tape.deg (m :: B) (m.X ⊓ Y) + w * len (m.X ⊓ Y) ≤
      S.tape.deg (m :: B) Y + w * len Y := (hg.bound (hg.inf hm oy.1) w).trans_eq oy.2.symm
  have ha : S.tape.Adm m.X := subset_closure hm
  rw [tape_deg_cons_of_ge S.tape S.tape_valid ha ha le_rfl,
      tape_deg_cons_of_ge S.tape S.tape_valid (subset_closure (hg.sup hm oy.1)) ha le_sup_left] at hs
  rw [gap, inf_comm]
  unfold moveCost
  linear_combination hs + hi - (VPlaceWeight m.v.2 * m.d) * len_val m.X Y

theorem feeEvSat {X : S.tape.Cut} (hx : S.Fine X) (s : S.menu) (w : ℝ) :
    (S.ev s w).map (S.tape.sat X w) ≤ S.view s X := by
  let A := (S.ev s w).map (S.tape.sat X w)
  by_contra h
  have hp : 0 < gap A (S.view s X) :=
    lt_of_le_of_ne (gap_nonneg ..) (Ne.symm fun e => h (gap_eq_zero.mp e))
  let c := -S.tape.deg [] X
  obtain ⟨m, hm, hu, hc⟩ := feeMove S X (max w (w + s.val.width * c / gap A (S.view s X)))
  have hw := (le_max_left _ _).trans_lt hc
  have hd := (le_max_right _ _).trans_lt hc
  have hms : S.tape.Small m.X := hm.symm ▸ hx.small
  let Y := S.tape.hn [m] w
  have hy : S.tape.Opt [m] w Y := tape_opt_hn S.tape S.tape_valid _ _
  have ha : History.Active [m] := by
    intro i hi; have := List.mem_singleton.mp hi; subst i; exact hu
  have hg : History.On S.Good [m] := by
    intro i hi; have := List.mem_singleton.mp hi; subst i; rw [hm]; exact hx.good
  have le : A ≤ S.view s Y := by
    have hs := S.tape_valid.sol_cons (m := m) hms [] w
    rw [hm, TapeFull.sec, S.tape_valid.sol_nil, Pi.top_apply, top_inf_eq] at hs
    exact ((S.ev s w).map_mono hs).trans (S.tie.ev_le ha hg s w)
  have lk := feeLeak S [] m hms hy
  rw [hm] at lk
  have hn := tape_ht_nonneg S.tape S.tape_valid ((S.tape_valid.delay_good []).sup hx.small hy.1)
  have hb : (moveCost S.tape m - w) * gap Y X ≤ c :=
    lk.trans (by
      rw [tape_deg_nil S.tape (X ⊔ Y)]
      unfold c
      linarith only [hn])
  have hk := gap_mono_left le (S.view s X)
  rw [feeGapView S s (S.tie.good_hn ha hg w) hx.good] at hk
  have hpos : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
  have hf := (mul_le_mul_of_nonneg_left hk (sub_pos.mpr hw).le).trans
    ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left hb hpos.le))
  exact (not_lt_of_ge hf) ((div_lt_iff₀ hp).mp (by linarith))


/-- An extra move of cost greater than w - a forces all sections at w
    into the original optimizer. -/
theorem feeSolEq (B : S.tape.Hist) {a w : ℝ} (m : Move D.K S.tape.Cut)
    (ox : S.tape.Opt B a m.X) (hc : w - a < moveCost S.tape m) :
    S.tape.sol (m :: B) w = S.tape.sec B m.X w := by
  let Y := S.tape.hn (m :: B) w
  have oy : S.tape.Opt (m :: B) w Y := tape_opt_hn S.tape S.tape_valid _ _
  have hl := feeLeak S B m ox.1 oy
  have hu : S.tape.deg B (m.X ⊔ Y) + a * len (m.X ⊔ Y) ≤ S.tape.deg B m.X + a * len m.X :=
    ((S.tape_valid.delay_good B).bound ((S.tape_valid.delay_good B).sup ox.1 oy.1) a).trans_eq ox.2.symm
  have hgap : gap Y m.X = len (m.X ⊔ Y) - len m.X := by
    rw [gap, inf_comm]; linarith only [len_val m.X Y]
  have hh : (moveCost S.tape m - (w - a)) * gap Y m.X ≤ 0 := by
    rw [hgap] at hl ⊢
    linarith only [hl, hu]
  have hle := gap_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hh (sub_pos.mpr hc)) (gap_nonneg ..))
  have hs : S.tape.sat Y ≤ S.tape.sat m.X :=
    S.tape_valid.le_sat (S.tape_valid.module_sat Y) (S.tape_valid.deg_sat Y)
      ((S.tape_valid.generic_sat_le Y).trans hle)
  exact le_antisymm (le_inf (S.tape_valid.sol_anti m B w)
    ((tape_opt_sol_le_sat S.tape S.tape_valid oy le_rfl).trans (hs w)))
    (S.tape_valid.sol_cons ox.1 B w)

theorem feeEvOpt {B : S.tape.Hist} (h : FoldedValidFull S B)
    {a w : ℝ} {X : S.tape.Cut} (hx : S.Fine X) (ox : S.tape.Opt B a X)
    (s : S.menu) (hw : a + s.val.width ≤ w) :
    (S.ev s w).map (S.tape.sec B X w) = S.view s X := by
  have hw0 : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
  obtain ⟨m, hm, hu, hc⟩ := feeMove S X (w - a)
  subst X
  have ha : History.Active (m :: B) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hu
    · exact h.active i hi
  have hg : History.On S.Good (m :: B) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hx.good
    · exact (h.fine i hi).good
  have hk := S.tie.ev_kernel ha hg s w
  rw [feeSolEq S B m ox hc, feeSolEq S B m ox (show w - s.val.width - a < _ by linarith)] at hk
  apply eq_of_len_eq (((S.ev s w).map_mono (tape_sec_le_sat S.tape B _ w)).trans (feeEvSat S hx s w))
  have hr := (S.ev s w).rank (S.tape.sec B m.X w)
  rw [hk, tape_len_sec_opt S.tape S.tape_valid B ox (show a ≤ w by linarith),
    tape_len_sec_opt S.tape S.tape_valid B ox (le_sub_iff_add_le.mpr hw)] at hr
  rw [feeLenView S s hx.good]
  linarith only [hr]


theorem feeReady {B : S.tape.Hist} (h : FoldedValidFull S B) :
    ScReady S.toSquareFull S.Good S.view B where
  toScCurrent := feeCurrent S B h
  small m hm := (h.fine m hm).small
  cover m hm := feeEvSat S (h.fine m hm)

theorem feeQuoteOpt (hfull : ∀ s : S.menu, PlateFullFixed D (S.slot s))
    {B : S.tape.Hist} (h : FoldedValidFull S B)
    {a w : ℝ} {X : S.tape.Cut} (hx : S.Fine X) (ox : S.tape.Opt B a X)
    (s : S.menu) (hw : a + s.val.width ≤ w) :
    Quote (scCharged S.toSquareFull S.view B s w) (S.view s X) 0 0 := by
  have H := feeReady S h
  erw [← feeEvOpt S h hx ox s hw]
  have hneut : (S.V w).deg (S.tape.sec B X w) = 0 := by
    obtain ⟨m, hm, -, hc⟩ := feeMove S X (w - a)
    subst X
    rw [← feeSolEq S B m ox hc]
    exact S.tape_valid.deg_sol _ _
  have hsol_good : (S.V w).Good (S.tape.sec B X w) := by
    change (S.V w).deg (S.tape.sec B X w) ≠ ⊥
    rw [hneut]; exact WithBot.coe_ne_bot
  let incl : Obj.Hom ((S.V w).sub (S.tape.sec B X w) hsol_good).obj (S.V w).obj :=
    (S.tape.sec B X w).incl
  let compEv : Obj.Hom ((S.V w).sub (S.tape.sec B X w) hsol_good).obj ((S.slot s).can w).obj :=
    (S.ev s w).comp incl
  have hInt0 : ((S.V w).sub (S.tape.sec B X w) hsol_good).Integral ((S.slot s).can w) compEv := by
    show ((S.V w).sub (S.tape.sec B X w) hsol_good).Fee ((S.slot s).can w) compEv 0
    have h1 := Bundle.Fee.comp (S.ev_integral s w) ((S.V w).integral_incl (S.tape.sec B X w) hsol_good)
    rwa [add_zero] at h1
  have hInt : ((S.V w).sub (S.tape.sec B X w) hsol_good).Integral (scCharged S.toSquareFull S.view B s w) compEv :=
    wc_integral_modify_right hInt0 fun u => by
      have hs : ((S.V w).sub (S.tape.sec B X w) hsol_good).Sync ((S.slot s).can w) compEv u _ :=
        ((WC.Bundle.Fee.specialize (S.ev_integral s w) u).sync).comp
          (((S.V w).spec_incl (S.tape.sec B X w) hsol_good u).sync)
      rw [hs.hot]
      exact fun x hx => scReady_pass_ev hfull H s u w hx ((S.V w).red_mono u (tape_sec_le_sol S.tape B X w) x.property)
  have hsub_top : ((S.V w).sub (S.tape.sec B X w) hsol_good).Neutral ⊤ :=
    (Sound.deg_sub (S.V w) (S.tape.sec B X w) hsol_good ⊤).trans
      (by rw [Hom.map_top, Cut.range_incl]; exact hneut)
  have hsub_neut : ((S.V w).sub (S.tape.sec B X w) hsol_good).Semistable :=
    ⟨hsub_top, fun Z =>
      (Sound.deg_sub (S.V w) (S.tape.sec B X w) hsol_good Z).trans_le
        ((S.neutral w).le (incl.map Z))⟩
  have hq := (wc_semistable_quote hsub_neut hsub_top).map hInt
  have hmap_eq : compEv.map ⊤ = (S.ev s w).map (S.tape.sec B X w) := by
    change ((S.ev s w).comp incl).map ⊤ = _
    rw [Hom.comp_map, Hom.map_top]
    congr 1
    exact Cut.range_incl _
  exact hmap_eq ▸ hq



theorem feePriceApprox {X : S.tape.Cut} (hx : S.Fine X) (ε : ℝ) (he : 0 < ε) :
    ∃ B : S.tape.Hist, ∃ a : ℝ, ∃ Y : S.tape.Cut, FoldedValidFull S B ∧ S.Fine Y ∧
      S.tape.Opt B a Y ∧ 0 ≤ a ∧ 2 * S.tape.deg [] X ≤ S.tape.deg B Y ∧ dist Y X < ε := by
  let c := -S.tape.deg [] X
  let w := |3*c / ε| + 1
  have hw : 0 < w := by unfold w; positivity
  have hw' : 3*c < w * ε := (div_lt_iff₀ he).mp ((le_abs_self _).trans_lt (lt_add_one _))
  obtain ⟨m, hm, hu, hc⟩ := feeMove S X (2*w)
  subst X
  let Y := S.tape.hn [m] w
  have hy : S.tape.Opt [m] w Y := tape_opt_hn S.tape S.tape_valid _ _
  have ha : History.Active [m] := by
    intro i hi; have := List.mem_singleton.mp hi; subst i; exact hu
  have hf : History.On S.Fine [m] := by
    intro i hi; have := List.mem_singleton.mp hi; subst i; exact hx
  refine ⟨[m], w, Y, ⟨ha,hf⟩,
    ⟨S.tie.good_hn ha (fun i hi => (hf i hi).good) w, hy.1⟩, hy, hw.le, ?_⟩
  have lk := feeLeak S [] m hx.small hy
  have hn := tape_ht_nonneg S.tape S.tape_valid ((S.tape_valid.delay_good []).sup hx.small hy.1)
  have hb : w * gap Y m.X ≤ c := by
    refine (mul_le_mul_of_nonneg_right (show w ≤ moveCost S.tape m - w by linarith)
      (gap_nonneg ..)).trans (lk.trans ?_)
    rw [tape_deg_nil S.tape (m.X ⊔ Y)]
    unfold c
    linarith only [hn]
  have h0 : S.tape.deg [m] Y + 0 * len Y ≤ len (S.tape.sol [m] 0) :=
    (S.tape_valid.delay_good [m]).bound hy.1 0
  have hz : len (S.tape.sol [m] 0) ≤ 0 := by
    refine (len_mono (show S.tape.sol [m] 0 ≤ (⊤ : (S.V 0).obj.Cut) from le_top)).trans ?_
    rw [Obj.len_top, S.V_vol]; simp
  have hl : S.tape.deg [m] m.X + w * len m.X ≤ S.tape.deg [m] Y + w * len Y :=
    ((S.tape_valid.delay_good [m]).bound hx.small w).trans_eq hy.2.symm
  rw [tape_deg_cons_of_ge S.tape S.tape_valid (S.tie.adm hx.good) (S.tie.adm hx.good) le_rfl,
    sub_self, mul_zero, sub_zero] at hl
  constructor
  · have hgap : len Y - len m.X ≤ gap Y m.X :=
      sub_le_sub_left (len_mono (inf_le_right : Y ⊓ m.X ≤ m.X)) _
    have ht := (mul_le_mul_of_nonneg_left hgap hw.le).trans hb
    unfold c at ht
    linarith only [ht, hl]
  apply lt_of_mul_lt_mul_left _ hw.le
  rw [RankLat.dist_eq_d1]
  dsimp only [d1, gap] at hb ⊢
  rw [inf_comm m.X Y]
  unfold c at hb hw'
  linarith only [hb, h0, hz, hl, hw']


theorem feeResOpt {B : S.tape.Hist} (h : FoldedValidFull S B)
    {a : ℝ} {X : S.tape.Cut} (hx : S.Fine X) (ox : S.tape.Opt B a X) {s t : S.menu}
    (ht : t.val.Thin s.val) : (S.res s t).map (S.view s X) = S.view t X := by
  let w := max (a+s.val.width) (a+t.val.width)
  have hs : a+s.val.width ≤ w := le_max_left ..
  have ht' : a+t.val.width ≤ w := le_max_right ..
  rw [← feeEvOpt S h hx ox s hs, ← feeEvOpt S h hx ox t ht', ← Hom.comp_map, S.res_ev ht]

theorem feeResView {X : S.tape.Cut} (hx : S.Fine X) {s t : S.menu}
    (ht : t.val.Thin s.val) : (S.res s t).map (S.view s X) = S.view t X := by
  have hc : X ∈ closure {Y : S.tape.Cut | S.Good Y ∧ (S.res s t).map (S.view s Y) = S.view t Y} := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨B,a,Y,h,hy,oy,_,_,hd⟩ := feePriceApprox S hx ε hε
    exact ⟨Y, ⟨hy.good, feeResOpt S h hy oy ht⟩, (dist_comm ..).trans_lt hd⟩
  obtain ⟨F,hF,kF⟩ := mem_closure_iff_seq_limit.mp hc
  have k (i : S.menu) : Tendsto (fun n => S.view i (F n)) atTop (𝓝 (S.view i X)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have he (n : ℕ) : dist (S.view i (F n)) (S.view i X) = i.val.width * dist (F n) X := by
      rw [RankLat.dist_eq_d1, RankLat.dist_eq_d1]
      dsimp only [d1]
      rw [feeGapView S i (hF n).1 hx.good, feeGapView S i hx.good (hF n).1, mul_add]
    simp_rw [he]
    simpa using (tendsto_iff_dist_tendsto_zero.mp kF).const_mul i.val.width
  exact tendsto_nhds_unique_of_eventuallyEq (((S.res s t).continuous_map.tendsto _).comp (k s))
    (k t) (Eventually.of_forall fun i => (hF i).2)

theorem core_view_bot (s : S.menu) : S.view s ⊥ = ⊥ := by
  symm
  apply eq_of_len_eq bot_le
  rw [feeLenView S s S.tie.bot, len_bot, len_bot, mul_zero]

theorem core_view_top (s : S.menu) : S.view s ⊤ = ⊤ := by
  apply eq_of_len_eq le_top
  rw [feeLenView S s S.tie.top, show len (⊤ : S.tape.Cut) = 1 from S.tape_valid.total_cut,
      mul_one]
  exact (S.slot_vol s).symm

theorem core_good_inf {X Y : S.tape.Cut} (hx : S.Good X) (hy : S.Good Y) :
    S.Good (X ⊓ Y) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  have h := (S.tie.grade hx hy OpExt.good_one).1
  rw [S.tape_valid.act_one, show Stage.Obj.Hom.comap (1 : Stage.Obj.Hom S.tape.Reg S.tape.Reg) Y = Y from
    Stage.Obj.Cut.ext fun _ => Iff.rfl] at h
  exact h

theorem core_good_sup {X Y : S.tape.Cut} (hx : S.Good X) (hy : S.Good Y) :
    S.Good (X ⊔ Y) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  have h := (S.tie.grade hx hy OpExt.good_one).2
  rw [S.tape_valid.act_one, show Stage.Obj.Hom.map (1 : Stage.Obj.Hom S.tape.Reg S.tape.Reg) X = X from
    Stage.Obj.Hom.id_map X] at h
  exact h

theorem core_view_inf (s : S.menu) {X Y : S.tape.Cut} (hx : S.Good X) (hy : S.Good Y) :
    S.view s (X ⊓ Y) = S.view s X ⊓ S.view s Y := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  have h := (S.tie.show_grade s hx hy OpExt.good_one).1
  have hv1 : (S.slot s).vert 1 = (1 : Stage.Obj.Hom (S.slot s).obj (S.slot s).obj) := (S.slot s).act_one
  rw [S.tape_valid.act_one, hv1,
      show Stage.Obj.Hom.comap (1 : Stage.Obj.Hom S.tape.Reg S.tape.Reg) Y = Y from
        Stage.Obj.Cut.ext fun _ => Iff.rfl,
      show Stage.Obj.Hom.comap (1 : Stage.Obj.Hom (S.slot s).obj (S.slot s).obj) (S.view s Y) = S.view s Y from
        Stage.Obj.Cut.ext fun _ => Iff.rfl] at h
  exact h

theorem core_view_sup (s : S.menu) {X Y : S.tape.Cut} (hx : S.Good X) (hy : S.Good Y) :
    S.view s (X ⊔ Y) = S.view s X ⊔ S.view s Y := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  have h := (S.tie.show_grade s hx hy OpExt.good_one).2
  have hv1 : (S.slot s).vert 1 = (1 : Stage.Obj.Hom (S.slot s).obj (S.slot s).obj) := (S.slot s).act_one
  rw [S.tape_valid.act_one, hv1,
      show Stage.Obj.Hom.map (1 : Stage.Obj.Hom S.tape.Reg S.tape.Reg) X = X from
        Stage.Obj.Hom.id_map X,
      show Stage.Obj.Hom.map (1 : Stage.Obj.Hom (S.slot s).obj (S.slot s).obj) (S.view s X) = S.view s X from
        Stage.Obj.Hom.id_map (S.view s X)] at h
  exact h

theorem core_scalar {X : S.tape.Cut} (hx : S.Good X)
    {a : NSA.Hy D.K} (ha : a ≠ 0) (hr : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a)) :
    (S.tape.act (Op.scalar a)).map X = X ∧ (S.tape.act (Op.scalar a)).comap X = X := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  have hri : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a⁻¹) := OpExt.Rat.inv hr
  have h : (S.tape.act (Op.scalar a)).map X ≤ X :=
    S.tape_valid.stable_scalar hr ⟨a, rfl⟩ (S.tie.adm hx)
  have hi : (S.tape.act (Op.scalar a⁻¹)).map X ≤ X :=
    S.tape_valid.stable_scalar hri ⟨a⁻¹, rfl⟩ (S.tie.adm hx)
  constructor
  · refine h.antisymm ?_
    have e := (S.tape.act (Op.scalar a)).map_mono hi
    rwa [← Stage.Obj.Hom.mul_map, ← S.tape_valid.act_mul hr hri,
         ← OpExt.scalar_mul, mul_inv_cancel₀ ha, OpExt.scalar_one,
         S.tape_valid.act_one, Stage.Obj.Hom.one_map] at e
  · refine le_antisymm ?_ ((Stage.Obj.Hom.gc _ _ _).mp h)
    have e := (S.tape.act (Op.scalar a)).comap_mono ((Stage.Obj.Hom.gc _ _ _).mp hi)
    rwa [← Stage.Obj.Hom.mul_comap, ← S.tape_valid.act_mul hri hr,
         ← OpExt.scalar_mul, inv_mul_cancel₀ ha, OpExt.scalar_one,
         S.tape_valid.act_one, Stage.Obj.Hom.one_comap] at e

theorem core_view_map_good (s : S.menu) {X : S.tape.Cut} (hx : S.Good X)
    {T : D.R} (h : Op.Good D.n T) :
    S.view s ((S.tape.act T).map X) = ((S.slot s).vert T).map (S.view s X) := by
  simpa [core_view_bot S s] using (S.tie.show_grade s hx S.tie.bot h).2

theorem core_view_comap_good (s : S.menu) {Y : S.tape.Cut} (hy : S.Good Y)
    {T : D.R} (h : Op.Good D.n T) :
    S.view s ((S.tape.act T).comap Y) = ((S.slot s).vert T).comap (S.view s Y) := by
  simpa [core_view_top S s] using (S.tie.show_grade s S.tie.top hy h).1

theorem core_map_good {X : S.tape.Cut} (hx : S.Good X) {T : D.R} (h : Op.Rat D.n T) :
    S.Good ((S.tape.act T).map X) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  obtain ⟨a, ha, hg, hga⟩ := h
  have hr : Op.Rat D.n T := ⟨a, ha, hg, hga⟩
  have hgr : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a) := op_good_rat hg
  have e := (S.tie.grade hx S.tie.bot hga).2
  rwa [sup_bot_eq, (OpExt.scalar_commute a T).eq, S.tape_valid.act_mul hr hgr,
       Stage.Obj.Hom.mul_map, (core_scalar S hx ha hgr).1] at e

theorem core_comap_good {Y : S.tape.Cut} (hy : S.Good Y) {T : D.R} (h : Op.Rat D.n T) :
    S.Good ((S.tape.act T).comap Y) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  obtain ⟨a, ha, hg, hga⟩ := h
  have hr : Op.Rat D.n T := ⟨a, ha, hg, hga⟩
  have hgr : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a) := op_good_rat hg
  have e := (S.tie.grade S.tie.top hy hga).1
  rwa [top_inf_eq, S.tape_valid.act_mul hgr hr,
       Stage.Obj.Hom.mul_comap, (core_scalar S hy ha hgr).2] at e

theorem core_view_map (s : S.menu) {X : S.tape.Cut} (hx : S.Good X)
    {T : D.R} (h : Op.Rat D.n T) :
    S.view s ((S.tape.act T).map X) = ((S.slot s).vert T).map (S.view s X) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  obtain ⟨a, ha, hg, hga⟩ := h
  have hr : Op.Rat D.n T := ⟨a, ha, hg, hga⟩
  have hgr : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a) := op_good_rat hg
  have e := core_view_map_good S s hx hga
  rw [(OpExt.scalar_commute a T).eq, S.tape_valid.act_mul hr hgr,
      baction_vert_mul (S.slot s).toBAction hr hgr] at e
  have h1 := (core_scalar S hx ha hgr).1
  rw [Stage.Obj.Hom.mul_map, h1] at e
  rw [Stage.Obj.Hom.comp_map] at e
  have h2 := core_view_map_good S s hx hg
  rw [h1] at h2
  exact e.trans (congrArg ((S.slot s).vert T).map h2.symm)

theorem core_view_comap (s : S.menu) {Y : S.tape.Cut} (hy : S.Good Y)
    {T : D.R} (h : Op.Rat D.n T) :
    S.view s ((S.tape.act T).comap Y) = ((S.slot s).vert T).comap (S.view s Y) := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  obtain ⟨a, ha, hg, hga⟩ := h
  have hr : Op.Rat D.n T := ⟨a, ha, hg, hga⟩
  have hgr : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a) := op_good_rat hg
  have e := core_view_comap_good S s hy hga
  rw [S.tape_valid.act_mul hgr hr,
      baction_vert_mul (S.slot s).toBAction hgr hr] at e
  have h2 := (core_scalar S hy ha hgr).2
  rw [Stage.Obj.Hom.mul_comap, h2] at e
  rw [Stage.Obj.Hom.comp_comap] at e
  have h3 := core_view_comap_good S s hy hg
  rw [h2] at h3
  exact e.trans (congrArg ((S.slot s).vert T).comap h3.symm)


variable {S} {s t : S.menu}
/-- Clear the scalar on the side where it acts on the original fine cut. -/
lemma fineImage {X : S.tape.Cut} (h : S.Fine X) {T : D.R} (r : Op.Rat D.n T) :
    S.Fine ((S.tape.act T).map X) ∧ S.Fine ((S.tape.act T).comap X) := by
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.ne
  refine ⟨⟨core_map_good S h.good r, ?_⟩, ⟨core_comap_good S h.good r, ?_⟩⟩
  · obtain ⟨a,ha,hg,hm⟩ := r
    have hr : Op.Rat D.n T := ⟨a,ha,hg,hm⟩
    have hc := op_good_rat hg
    have e := S.tape_valid.small_map hm h.small
    rwa [(Conjectures.Bsd.FsRebuildFixed.OpExt.scalar_commute a T).eq,
      S.tape_valid.act_mul hr hc, Hom.mul_map, (core_scalar S h.good ha hc).1] at e
  · obtain ⟨a,ha,hg,hm⟩ := r
    have hr : Op.Rat D.n T := ⟨a,ha,hg,hm⟩
    have hc := op_good_rat hg
    have e := S.tape_valid.small_comap hm h.small
    rwa [S.tape_valid.act_mul hc hr, Hom.mul_comap, (core_scalar S h.good ha hc).2] at e

section
variable {X Y : (S.slot s).obj.Cut} {T : D.Bop}

lemma split_grade (hx : (S.slot s).Split X) (hy : (S.slot s).Split Y)
    (r : scriptBopRat D T) :
    (S.slot s).Split (X ⊓ ((S.slot s).act T).comap Y) ∧
    (S.slot s).Split (((S.slot s).act T).map X ⊔ Y) := by
  constructor <;> intro σ
  · refine Hom.map_le.mpr fun x h => ⟨hx σ ⟨x,h.1,rfl⟩, Hom.mem_comap.mpr ?_⟩
    have e := DFunLike.congr_fun (BAct.pr_commute (S.slot s).toBAction {σ}
      (sc_rat_proj D _) r).eq x
    exact hy σ ⟨_,Hom.mem_comap.mp h.2,e⟩
  · rw [BAct.branch_sup]
    refine sup_le_sup ?_ (hy σ)
    unfold BAction.branch
    rw [← Hom.mul_map, (BAct.pr_commute (S.slot s).toBAction {σ}
      (sc_rat_proj D _) r).eq, Hom.mul_map]
    exact Hom.map_mono _ (hx σ)

lemma branch_ker (σ : D.Br) (hx : (S.slot s).Split X) (hy : (S.slot s).Split Y)
    (r : scriptBopRat D T) :
    (S.slot s).branch σ (X ⊓ ((S.slot s).act T).comap Y) =
      (S.slot s).branch σ X ⊓ ((S.slot s).vert (T σ)).comap ((S.slot s).branch σ Y) := by
  let p := (S.slot s).pr {σ}
  have e : p.comp ((S.slot s).act T) = ((S.slot s).vert (T σ)).comp p := by
    unfold p BAction.pr BAction.vert
    rw [← (S.slot s).act_mul (sc_rat_proj D _) r, scriptProj_mul_bop,
      (scriptProj_commute D {σ} (scriptLift D (T σ))).eq,
      (S.slot s).act_mul (sc_rat_lift D (r σ)) (sc_rat_proj D _)]
  apply le_antisymm
  · rintro _ ⟨x,h,rfl⟩
    exact ⟨⟨x,h.1,rfl⟩, Hom.mem_comap.mpr ⟨_,Hom.mem_comap.mp h.2,DFunLike.congr_fun e x⟩⟩
  · rintro _ ⟨⟨x,hx',rfl⟩,hy'⟩
    have sq : p.comp p = p := (feeOrtho S.toSquareFull s |>.1).sq σ
    have c : p.comp ((S.slot s).act T) = ((S.slot s).act T).comp p :=
      (BAct.pr_commute (S.slot s).toBAction {σ} (sc_rat_proj D _) r).eq
    refine ⟨p x, ⟨hx σ ⟨x,hx',rfl⟩, Hom.mem_comap.mpr ?_⟩, DFunLike.congr_fun sq x⟩
    exact (DFunLike.congr_fun (e.symm.trans c) x) ▸ hy σ (Hom.mem_comap.mp hy')

lemma branch_img (σ : D.Br) (r : scriptBopRat D T) (X Y : (S.slot s).obj.Cut) :
    (S.slot s).branch σ (((S.slot s).act T).map X ⊔ Y) =
      ((S.slot s).vert (T σ)).map ((S.slot s).branch σ X) ⊔ (S.slot s).branch σ Y := by
  rw [BAct.branch_sup, BAct.branch_act _ σ (sc_rat_proj D _) r (sc_rat_lift D (r σ))]

lemma branch_ext (hx : (S.slot s).Split X) (hy : (S.slot s).Split Y)
    (e : ∀ σ, (S.slot s).branch σ X = (S.slot s).branch σ Y) : X = Y :=
  (Ortho.iSup_map ((feeOrtho S.toSquareFull s).2) hx).symm.trans
    ((congrArg iSup (funext e)).trans (Ortho.iSup_map ((feeOrtho S.toSquareFull s).2) hy))
end

structure Tissue (S : FoldedSqFull D) where
  cut : D.Br → S.tape.Cut
  fine (σ) : S.Fine (cut σ)

namespace Tissue
variable (X Y : Tissue S) {T : D.Bop}

def realize (s : S.menu) := ⨆ σ, (S.slot s).branch σ (S.view s (X.cut σ))

theorem branch (s σ) : (S.slot s).branch σ (X.realize s) =
    (S.slot s).branch σ (S.view s (X.cut σ)) :=
  (feeOrtho S.toSquareFull s |>.1).map_iSup_map (fun τ => S.view s (X.cut τ)) σ

theorem split (s) : (S.slot s).Split (X.realize s) := by
  intro σ
  rw [X.branch]
  exact le_iSup (fun τ => (S.slot s).branch τ (S.view s (X.cut τ))) σ

def diag {A} (h : S.Fine A) : Tissue S := ⟨fun _ => A,fun _ => h⟩

@[simp] theorem realize_diag {A} (h : S.Fine A) (s) :
    (diag h).realize s = S.view s A :=
  Ortho.iSup_map ((feeOrtho S.toSquareFull s).2) (S.tie.split s h.good)

theorem res (h : t.val.Thin s.val) : (S.res s t).map (X.realize s) = X.realize t := by
  unfold realize BAction.branch BAction.pr
  rw [Hom.map_iSup]
  congr 1
  funext σ
  rw [← Hom.comp_map, S.res_act h (sc_rat_proj D _), Hom.comp_map, feeResView S (X.fine σ) h]

def ker (h : scriptBopRat D T) : Tissue S where
  cut σ := X.cut σ ⊓ (S.tape.act (T σ)).comap (Y.cut σ)
  fine σ := ⟨core_good_inf S (X.fine σ).good (core_comap_good S (Y.fine σ).good (h σ)),
    (S.tape_valid.delay_good []).inf (X.fine σ).small ((fineImage (Y.fine σ) (h σ)).2.small)⟩

def img (h : scriptBopRat D T) : Tissue S where
  cut σ := (S.tape.act (T σ)).map (X.cut σ) ⊔ Y.cut σ
  fine σ := ⟨core_good_sup S (core_map_good S (X.fine σ).good (h σ)) (Y.fine σ).good,
    (S.tape_valid.delay_good []).sup ((fineImage (X.fine σ) (h σ)).1.small) (Y.fine σ).small⟩

theorem realize_ker (s) (h : scriptBopRat D T) : (X.ker Y h).realize s =
    X.realize s ⊓ ((S.slot s).act T).comap (Y.realize s) := by
  apply branch_ext ((X.ker Y h).split s) (split_grade (X.split s) (Y.split s) h).1
  intro σ
  rw [branch,branch_ker σ (X.split s) (Y.split s) h,X.branch,Y.branch]
  have hx := (X.fine σ).good
  have hy := (Y.fine σ).good
  dsimp only [ker]
  rw [core_view_inf S s hx (core_comap_good S hy (h σ)),core_view_comap S s hy (h σ)]
  exact branch_ker σ (S.tie.split s hx) (S.tie.split s hy) (sc_rat_lift D (h σ))

theorem realize_img (s) (h : scriptBopRat D T) : (X.img Y h).realize s =
    ((S.slot s).act T).map (X.realize s) ⊔ Y.realize s := by
  apply branch_ext ((X.img Y h).split s) (split_grade (X.split s) (Y.split s) h).2
  intro σ
  rw [branch,branch_img σ h,X.branch,Y.branch]
  have hx := (X.fine σ).good
  have hy := (Y.fine σ).good
  dsimp only [img]
  rw [core_view_sup S s (core_map_good S hx (h σ)) hy,core_view_map S s hx (h σ)]
  exact branch_img (S := S) (s := s) σ (sc_rat_lift D (h σ)) _ _

end Tissue
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Mask
