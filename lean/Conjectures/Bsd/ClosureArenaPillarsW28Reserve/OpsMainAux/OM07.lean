import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM06
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse03
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC03OpCrt
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Coarse bin OM07: concatenation of OpsFeeView, OpsFeeBlock, OpsFeeRank, OpsFeeLength, OpsFeeClip, OpsFeeMono, OpsFeeRat, OpsGoodView. -/

/-! ### Begin original module OpsFeeView -/
section

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, ShaFiniteness, Fs/Exact, Fee/Proportion, Fee/Web,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Stage Stage.Obj WC Filter

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

open Conjectures.Bsd.FsRebuildFixed.OpExtras
open Topology

theorem feeStableView (s : S.menu) {X : S.tape.Cut} (hx : S.Good X) (k : S.tape.Sp X)
    {T : D.R} (hg : Op.Good D.n T) (hp : Op.Pure T) :
    ((S.slot s).vert T).Stable (S.view s X) := by
  have h1 : S.Good ((S.tape.act T).map X) := by
    simpa using (S.tie.grade hx S.tie.bot hg).2
  have h2 : S.view s ((S.tape.act T).map X) = ((S.slot s).vert T).map (S.view s X) := by
    simpa [view_bot S s] using (S.tie.show_grade s hx S.tie.bot hg).2
  change ((S.slot s).vert T).map (S.view s X) ≤ _
  rw [← h2]
  exact gap_eq_zero.mp (by rw [feeGapView S s h1 hx, gap_eq_zero.mpr (k hg hp), mul_zero])

theorem feeResOpt {B : S.tape.Hist} (h : FoldedValidFull S B)
    {a : ℝ} {X : S.tape.Cut} (hx : S.Fine X) (ox : S.tape.Opt B a X) {s t : S.menu}
    (ht : t.val.Thin s.val) : (S.res s t).map (S.view s X) = S.view t X := by
  let w := max (a+s.val.width) (a+t.val.width)
  have hs : a+s.val.width ≤ w := le_max_left .. 
  have ht' : a+t.val.width ≤ w := le_max_right ..
  rw [← feeEvOpt S h hx ox s hs, ← feeEvOpt S h hx ox t ht', ← Hom.comp_map, S.res_ev ht]

theorem feeApprox {X : S.tape.Cut} (hx : S.Fine X) (ε : ℝ) (he : 0 < ε) :
    ∃ B : S.tape.Hist, ∃ a : ℝ, ∃ Y : S.tape.Cut, FoldedValidFull S B ∧ S.Fine Y ∧
      S.tape.Opt B a Y ∧ dist Y X < ε := by
  let c := -S.tape.deg [] X
  let w := |3*c / ε| + 1
  have hw : 0 < w := by unfold w; positivity
  have hw' : 3*c < w * ε := (div_lt_iff₀ he).mp ((le_abs_self _).trans_lt (lt_add_one _))
  obtain ⟨m, hm, hu, hc⟩ := feeMove S X (2*w)
  subst X
  let Y := S.tape.hn [m] w
  have hy : S.tape.Opt [m] w Y := delay_opt_leader (S.tape_valid.delay_good _) _
  have ha : History.Active [m] := by
    intro i hi; have := List.mem_singleton.mp hi; subst i; exact hu
  have hf : History.On S.Fine [m] := by
    intro i hi; have := List.mem_singleton.mp hi; subst i; exact hx
  refine ⟨[m], w, Y, ⟨ha,hf⟩,
    ⟨S.tie.good_hn ha (fun i hi => (hf i hi).good) w, hy.1⟩, hy, ?_⟩
  have lk := feeLeak S [] m hx.small hy
  have hn := tape_ht_nonneg S.tape S.tape_valid ((S.tape_valid.delay_good []).sup hx.small hy.1)
  have hb : w * gap Y m.X ≤ c := by
    refine (mul_le_mul_of_nonneg_right (show w ≤ moveCost S.tape m - w by linarith)
      (gap_nonneg ..)).trans (lk.trans ?_)
    rw [deg_nil_fixed S (m.X ⊔ Y)]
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
  apply lt_of_mul_lt_mul_left _ hw.le
  rw [RankLat.dist_eq_d1]
  dsimp only [d1, gap] at hb ⊢
  rw [inf_comm m.X Y]
  unfold c at hb hw'
  linarith only [hb, h0, hz, hl, hw']

theorem feeResView {X : S.tape.Cut} (hx : S.Fine X) {s t : S.menu}
    (ht : t.val.Thin s.val) : (S.res s t).map (S.view s X) = S.view t X := by
  have hc : X ∈ closure {Y : S.tape.Cut | S.Good Y ∧ (S.res s t).map (S.view s Y) = S.view t Y} := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨B,a,Y,h,hy,oy,hd⟩ := feeApprox S hx ε hε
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

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsFeeView -/

/-! ### Begin original module OpsFeeBlock -/
section

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, ShaFiniteness, Fs/Exact, Fee/Proportion, Fee/Web,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Stage Stage.Obj WC Filter

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

open Conjectures.Bsd.FsRebuildFixed.OpExtras
open Topology


open Conjectures.Bsd.FsRebuildFixed.OpExt

abbrev feeBlock (s : S.menu) (p : FeeProbe D) (i : Fin p.N) :=
  (S.slot s).vert (opBlockExact p.block i)

theorem feeBlockOrtho (s : S.menu) (p : FeeProbe D) :
    Ortho (feeBlock S s p) ∧ ∑ i, feeBlock S s p i = (S.slot s).obj.id := by
  classical
  let F : Fin p.N → D.R := fun i => opBlockExact p.block i
  have hr (i) : Op.Rat D.n (F i) := rat_opBlockExact p.block i
  have hr0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
  have hz : (S.slot s).act 0 = 0 := left_eq_add.mp (by rw [← (S.slot s).act_add hr0 hr0, add_zero])
  constructor
  · refine ⟨fun i => ?_, fun {i j} hn => ?_⟩
    · change ((S.slot s).act (scriptLift D (F i))).comp ((S.slot s).act (scriptLift D (F i))) = _
      rw [← (S.slot s).act_mul (sc_rat_lift D (hr i)) (sc_rat_lift D (hr i))]
      change (S.slot s).vert (F i * F i) = _
      rw [show F i * F i = F i from opBlockExact_idem p.block i]
    · change ((S.slot s).act (scriptLift D (F i))).comp ((S.slot s).act (scriptLift D (F j))) = _
      rw [← (S.slot s).act_mul (sc_rat_lift D (hr i)) (sc_rat_lift D (hr j))]
      change (S.slot s).vert (F i * F j) = _
      rw [show F i * F j = 0 from (opBlockExact_mul p.block i j).trans (if_neg hn)]
      exact hz
  · have hsum (I : Finset (Fin p.N)) : (S.slot s).vert (∑ i ∈ I, F i) = ∑ i ∈ I, feeBlock S s p i := by
      induction I using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact hz
      | @insert a I ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        exact (S.slot s).act_add (sc_rat_lift D (hr a)) (sc_rat_lift D (rat_sum I (fun i _ => hr i)))
    rw [← hsum, show (∑ i, F i) = 1 from sum_opBlockExact p.block]
    exact (S.slot s).act_one

theorem feeWebEq (s : S.menu) (p : FeeProbe D) :
    S.web s p.block p.thinner = ⨆ i, (feeBlock S s p i).map (S.suffix s (p.thinner i)) := by
  rfl

theorem feeSuffixStable (s : S.menu) (t : Option Stamp) {T : D.Bop} (h : scriptBopRat D T) :
    ((S.slot s).act T).Stable (S.suffix s t) := by
  unfold CabinetFull.suffix
  cases he : Fee.request S.menu s.val t with
  | none => exact le_top
  | some v =>
    have ht : v.val.Thin s.val := by
      cases t with
      | none => cases he
      | some u =>
        dsimp only [Fee.request] at he
        split at he
        · rename_i hv; cases he; exact hv.2
        · cases he
    change ((S.slot s).act T).map (S.res s v).ker ≤ (S.res s v).ker
    rintro _ ⟨x,hx,rfl⟩
    exact Hom.mem_ker.mpr ((DFunLike.congr_fun (S.res_act ht h) x).trans
      (by rw [Hom.comp_apply, Hom.mem_ker.mp hx, map_zero]))

theorem feeSplitMap (s : S.menu) {X : (S.slot s).obj.Cut} (hx : (S.slot s).Split X)
    {T : D.Bop} (ht : scriptBopRat D T) : (S.slot s).Split (((S.slot s).act T).map X) := by
  intro σ
  change ((S.slot s).act (scriptProj D {σ})).map _ ≤ _
  have e : scriptProj D {σ} * T = T * scriptProj D {σ} := by
    funext τ; simp only [Pi.mul_apply, sc_proj_apply]; split <;> simp
  rw [← Hom.comp_map, ← (S.slot s).act_mul (sc_rat_proj D {σ}) ht, e,
    (S.slot s).act_mul ht (sc_rat_proj D {σ}), Hom.comp_map]
  exact ((S.slot s).act T).map_mono (hx σ)

theorem feeProbeSplit (s : S.menu) (p : FeeProbe D) : (S.slot s).Split (S.probe s p) := by
  refine feeSplitMap S s ?_ (fun σ => op_good_rat (p.okA σ).1)
  intro σ
  rw [feeWebEq, BAction.branch, Hom.map_iSup]
  refine iSup_mono fun i => ?_
  exact feeSplitMap S s (fun τ => feeSuffixStable S s (p.thinner i) (sc_rat_proj D {τ}))
    (sc_rat_lift D (rat_opBlockExact p.block i)) σ


private theorem feeActOn (s : S.menu) {X : S.tape.Cut} (hx : S.Good X) (k : S.tape.Sp X)
    {T : D.Bop} (ht : FeeOkMat D T) : ((S.slot s).act T).Stable (S.view s X) := by
  classical
  have hr : scriptBopRat D T := fun σ => op_good_rat (ht σ).1
  have part (F : Finset D.Br) :
      ((S.slot s).act (scriptProj D (↑F : Set D.Br) * T)).Stable (S.view s X) := by
    induction F using Finset.induction_on with
    | empty =>
      have hz : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
      have e : (S.slot s).act 0 = 0 := left_eq_add.mp (by rw [← (S.slot s).act_add hz hz, add_zero])
      have he : scriptProj D (↑(∅ : Finset D.Br) : Set D.Br) * T = 0 := by
        funext τ; simp [Pi.mul_apply, sc_proj_apply]
      rw [he, e]
      exact (Hom.zero_map _).le.trans bot_le
    | @insert σ F hσ ih =>
      have he : scriptProj D (↑(insert σ F) : Set D.Br) * T =
          scriptProj D {σ} * scriptLift D (T σ) + scriptProj D (↑F : Set D.Br) * T := by
        funext τ
        by_cases h : τ = σ
        · subst τ; simp [Pi.mul_apply, sc_proj_apply, hσ, scriptLift]
        · simp [Pi.mul_apply, sc_proj_apply, h]
      have hσ' := sc_rat_lift D (op_good_rat (ht σ).1)
      erw [he, (S.slot s).act_add (fun τ => op_rat_mul (sc_rat_proj D {σ} τ) (hσ' τ))
        (fun τ => op_rat_mul (sc_rat_proj D (↑F : Set D.Br) τ) (hr τ)),
        (S.slot s).act_mul (sc_rat_proj D {σ}) hσ']
      rintro _ ⟨x,hx',rfl⟩
      have hi : (S.slot s).act (scriptProj D (↑F : Set D.Br) * T) x ∈ S.view s X :=
        ih ⟨x,hx',rfl⟩
      have ht' : (S.slot s).vert (T σ) x ∈ S.view s X :=
        feeStableView S s hx k (ht σ).1 (ht σ).2 ⟨x,hx',rfl⟩
      exact (S.view s X).sg.add_mem (S.tie.split s hx σ ⟨_,ht',rfl⟩) hi
  have he : scriptProj D (↑(Finset.univ : Finset D.Br) : Set D.Br) * T = T := by
    funext τ; simp [Pi.mul_apply, sc_proj_apply]
  exact he ▸ part Finset.univ

theorem feeProbeInf (s : S.menu) (p : FeeProbe D) {X : S.tape.Cut}
    (hx : S.Good X) (k : S.tape.Sp X) :
    S.probe s p ⊓ S.view s X =
      ((S.slot s).act p.A).map (S.web s p.block p.thinner ⊓ S.view s X) := by
  have he : ((S.slot s).act p.B).comp ((S.slot s).act p.A) = (S.slot s).obj.id := by
    rw [← (S.slot s).act_mul (fun σ => op_good_rat (p.okB σ).1)
      (fun σ => op_good_rat (p.okA σ).1), show p.B * p.A = 1 from funext p.inv₁,
      (S.slot s).act_one]
  apply le_antisymm
  · rintro y ⟨⟨x,hx',rfl⟩,hy⟩
    refine ⟨x, ⟨hx', ?_⟩, rfl⟩
    exact feeActOn S s hx k p.okB ⟨_,hy,DFunLike.congr_fun he x⟩
  · exact le_inf (((S.slot s).act p.A).map_mono inf_le_left)
      ((((S.slot s).act p.A).map_mono inf_le_right).trans (feeActOn S s hx k p.okA))

theorem feeBlockWeb (s : S.menu) (p : FeeProbe D) (i : Fin p.N) :
    (feeBlock S s p i).map (S.web s p.block p.thinner) =
    (feeBlock S s p i).map (S.suffix s (p.thinner i)) := by
  have ho := (feeBlockOrtho S s p).1
  have hsq : (feeBlock S s p i).comp (feeBlock S s p i) = feeBlock S s p i := ho.sq i
  rw [feeWebEq, Hom.map_iSup]
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rw [← Hom.comp_map]
    by_cases h : i = j
    · subst j; rw [hsq]
    · rw [show (feeBlock S s p i).comp (feeBlock S s p j) = 0 from ho.mul h, Hom.zero_map]; exact bot_le
  · refine le_iSup_of_le i ?_
    rw [← Hom.comp_map, hsq]

theorem feeBlockWebInf (s : S.menu) (p : FeeProbe D) (i : Fin p.N)
    {Y : (S.slot s).obj.Cut} (hy : (feeBlock S s p i).Stable Y) :
    (feeBlock S s p i).map (S.web s p.block p.thinner ⊓ Y) =
    (feeBlock S s p i).map (S.suffix s (p.thinner i) ⊓ Y) := by
  have hi : feeBlock S s p i * feeBlock S s p i = feeBlock S s p i := (feeBlockOrtho S s p).1.sq i
  have hw : (feeBlock S s p i).Stable (S.web s p.block p.thinner) := by
    rw [Hom.Stable, feeBlockWeb]
    exact (le_iSup (fun i => (feeBlock S s p i).map (S.suffix s (p.thinner i))) i).trans_eq
      (feeWebEq S s p).symm
  have hs : (feeBlock S s p i).Stable (S.suffix s (p.thinner i)) :=
    feeSuffixStable S s _ (sc_rat_lift D (rat_opBlockExact p.block i))
  rw [Hom.map_inf hi hw hy, Hom.map_inf hi hs hy, feeBlockWeb]

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsFeeBlock -/

/-! ### Begin original module OpsFeeRank -/
section

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math ShaFiniteness/Fs/Rank at 25d68c071b4859f800ddbe07a3d51f37830104d2
and FsRebuildFixed.FR01eOpExtras. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux.FeeRank
open Classical
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Op
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.FsRebuildFixed.OpExt

/-! ## 1. Pay & Algebra Helpers for `opBlockExact` -/

private theorem opBlockExact_common_pay {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {N : ℕ} (b : Arr S (HFin (std N))) :
    ∃ (r : Reidx (obj_single_tok S).choose)
      (dv : ∀ k, DecidableEq ((obj_single_tok S).choose_spec.choose (r k)))
      (fv : ∀ k, (obj_single_tok S).choose_spec.choose (r k) → Fin N),
      ∀ i : Fin N,
        pay r.stage (fun k =>
          letI := dv k
          Matrix.diagonal (fun x => if fv k x = i then (1 : MonoidAlgebra K G) else 0)) =
        payload (opBlockExact (K := K) (G := G) b i) := by
  let pt := obj_single_tok S
  let st := pt.choose
  let α := pt.choose_spec.choose
  have hS : S.token = NSA.GermKit.g st α := pt.choose_spec.choose_spec
  have hH : (HFin (std N)).token = NSA.GermKit.g st (fun _ => Fin N) := by
    rw [HFin, NSA.Obj.token_ofToken]; exact Subtype.ext rfl
  have hD : (DecEqObj S).token = NSA.GermKit.g st (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hS]; rfl
  have hF : (Arr S (HFin (std N))).token = NSA.GermKit.g st (fun k => α k → Fin N) := by
    rw [Arr, obj₂, NSA.Obj.token_ofToken, hS, hH]; rfl
  let pd := exists_pay ((tok_payload (HIdx.idxDec (I := S))).trans hD)
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let pf := exists_pay ((tok_payload b).trans (hF.trans (g_reidx rd _).symm))
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let r1 := rd.comp rf
  refine ⟨r1, fun k => dv (rf k), fv, fun i => ?_⟩
  unfold opBlockExact
  exact (Conjectures.Bsd.FsRebuildFixed.OpExt.payload_fromPayload ..).symm


variable {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]

private theorem binary01 {A : Op S K G} {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha0 : pay r.stage av = payload A)
    (h : ∀ k i j, av k i j = 0 ∨ av k i j = 1) : Binary A := by
  intro x y gp
  obtain ⟨qx, xv, hxv⟩ := elem_reidx_lift x r
  let r1 := r.comp qx
  obtain ⟨qy, yv, hyv⟩ := elem_reidx_lift y r1
  let r2 := r1.comp qy
  obtain ⟨jg, gv0, hgv0⟩ := hy_single_germ gp
  let jt := r2.stage.joint jg
  let q2 := Reidx.grow (ShelfModel.Stage.le_joint_left r2.stage jg)
  let qg := Reidx.grow (ShelfModel.Stage.le_joint_right r2.stage jg)
  let rt := r2.comp q2
  let qq := (qx.comp qy).comp q2
  have ha := op_reidx_pay ha0 qq
  have hi : pay rt.stage (fun k => xv (qy (q2 k))) = payload x :=
    (pay_reidx (qy.comp q2) xv).trans hxv
  have hj : pay rt.stage (fun k => yv (q2 k)) = payload y :=
    (pay_reidx q2 yv).trans hyv
  have hg : germ jt (fun k => gv0 (qg k)) = gp :=
    (germ_reidx qg gv0).trans hgv0
  have hc := op_coeff_eval A x y gp ha hi hj hg
  let cfn (w : ShelfModel.Sample) : K :=
    (av (qq w) (xv (qy (q2 w))) (yv (q2 w))).coeff (gv0 (qg w))
  have hval : ∀ᶠ w in base jt, cfn w = 0 ∨ cfn w = 1 :=
    Filter.Eventually.of_forall fun w => by
      unfold cfn
      rcases h (qq w) (xv (qy (q2 w))) (yv (q2 w)) with e|e
      · rw [e]; exact Or.inl rfl
      · rw [e]; change (Finsupp.single (1 : G) (1 : K)) (gv0 (qg w)) = 0 ∨ (Finsupp.single (1 : G) (1 : K)) (gv0 (qg w)) = 1
        rw [Finsupp.single_apply]; split <;> simp
  have hsplit : (∀ᶠ w in base jt, cfn w = 0) ∨ (∀ᶠ w in base jt, cfn w = 1) := by
    have hu : {w | cfn w = 0} ∪ {w | cfn w = 1} ∈ (base jt : Filter _) := hval
    have hmem : {w | cfn w = 0} ∪ {w | cfn w = 1} ∈ (ShelfModel.uf.map (ShelfModel.trim jt) : Filter _) := hu
    exact Ultrafilter.union_mem_iff.mp hmem
  rcases hsplit with h0 | h1
  · left; rw [hc, hy_zero_eq, ← germ_const jt (0 : K)]; exact germ_eq.mpr h0
  · right; rw [hc, hy_one_eq, ← germ_const jt (1 : K)]; exact germ_eq.mpr h1


private theorem pure01 {A : Op S K G} {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A)
    (h : ∀ k i j, av k i j = 0 ∨ av k i j = 1) : Op.Pure A := by
  refine (supported_iff_pay ha).mpr (Filter.Eventually.of_forall fun w x y gp hne => ?_)
  rcases h w x y with e|e
  · rw [e] at hne; exact absurd rfl hne
  · rw [e] at hne
    change (Finsupp.single (1 : G) (1 : K)) gp ≠ 0 at hne
    rw [Finsupp.single_apply] at hne
    by_cases hg : (1 : G) = gp
    · exact Set.mem_singleton_iff.mpr hg.symm
    · rw [ite_eq_right hg] at hne; exact absurd rfl hne

private theorem existsOp (r : Reidx (obj_single_tok S).choose)
    (av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)) :
    ∃ A : Op S K G, pay r.stage av = payload A := by
  have ht : tok (pay r.stage av) = (opObj S K G).token :=
    (tok_pay ..).trans ((g_reidx r _).trans (op_tok_eq S K G).symm)
  exact ⟨fromPayload _ _ ht, (Conjectures.Bsd.FsRebuildFixed.OpExt.payload_fromPayload ..).symm⟩

def Mask (A : Op S K G) : Prop :=
  ∃ (r : Reidx (obj_single_tok S).choose)
    (dv : ∀ k, DecidableEq ((obj_single_tok S).choose_spec.choose (r k)))
    (f : ∀ k, (obj_single_tok S).choose_spec.choose (r k) → Prop),
    pay r.stage (fun k =>
      letI := dv k
      Matrix.diagonal (fun x => if f k x then (1 : MonoidAlgebra K G) else 0)) = payload A

theorem maskBlock {N : ℕ} (b : Arr S (HFin (std N))) (i : Fin N) :
    Mask (opBlockExact (K := K) (G := G) b i) := by
  obtain ⟨r,dv,fv,hb⟩ := opBlockExact_common_pay (K := K) (G := G) b
  refine ⟨r,dv,fun k x => fv k x = i, ?_⟩
  refine (pay_eq.mpr (Filter.Eventually.of_forall fun k => ?_)).trans (hb i)
  dsimp only
  congr 1; funext x
  by_cases h : fv k x = i <;> simp [h]

theorem Mask.ok [NumberField K] {n : Hy ℕ} {A : Op S K G} (ha : Mask A) :
    Op.Good n A ∧ Op.Pure A := by
  obtain ⟨r,dv,f,hf⟩ := ha
  have he (k : ShelfModel.Sample) (x y : (obj_single_tok S).choose_spec.choose (r k)) :
      letI := dv k
      let M := Matrix.diagonal (fun z => if f k z then (1 : MonoidAlgebra K G) else 0)
      M x y = 0 ∨ M x y = 1 := by
    letI := dv k
    dsimp only
    rw [Matrix.diagonal_apply]
    split_ifs <;> simp
  have hp := pure01 hf he
  exact ⟨Binary.good (binary01 hf he) (Pure.supp hp), hp⟩

private theorem disj_perm {I : Type} [Finite I] (f : I → Prop)
    (h : Nonempty ({i // f i} ↪ {i // ¬ f i})) :
    ∃ e : Equiv.Perm I, ∀ i, f i → ¬ f (e i) := by
  obtain ⟨u⟩ := h
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair Subtype.val (Subtype.val ∘ u)
    Subtype.val_injective (Subtype.val_injective.comp u.injective)
  exact ⟨e, fun i hi ↦ show ¬ f (e (Subtype.val ⟨i,hi⟩)) by
    rw [he]
    exact (u ⟨i,hi⟩).2⟩

private theorem disj_perm' {I : Type} [Fintype I] (f : I → Prop) :
    ∃ (f' : I → Prop) (e : Equiv.Perm I),
      (f' = f ∨ f' = (¬ f ·)) ∧ ∀ i, f' i → ¬ f' (e i) := by
  classical
  rcases le_total (Fintype.card {i // f i}) (Fintype.card {i // ¬ f i}) with h|h
  · obtain ⟨e,he⟩ := disj_perm f (Function.Embedding.nonempty_of_card_le h)
    exact ⟨_, e, .inl rfl, he⟩
  · obtain ⟨e,he⟩ := disj_perm (¬ f ·)
      (Function.Embedding.nonempty_of_card_le (by simpa using h))
    exact ⟨_, e, .inr rfl, he⟩



private theorem matrixDouble {I R : Type} [Fintype I] [DecidableEq I] [Semiring R] (f : I → Prop) :
    let d (p : I → Prop) := Matrix.diagonal (fun i => if p i then (1 : R) else 0)
    ∃ (a b c : I → Prop) (P Q : Matrix I I R),
      (d a = d f ∨ d a + d f = 1) ∧
      d a * d a = d a ∧ d a * d b = 0 ∧ d b * d a = 0 ∧ d c = d a + d b ∧
      d b = P * d a * Q ∧ d a = Q * d b * P ∧
      (∀ i j, P i j = 0 ∨ P i j = 1) ∧ (∀ i j, Q i j = 0 ∨ Q i j = 1) := by
  intro d
  obtain ⟨a,e,h0,h⟩ := disj_perm' f
  let P : Matrix I I R := .of fun i j => if e i = j then 1 else 0
  let Q : Matrix I I R := .of fun i j => if e.symm i = j then 1 else 0
  refine ⟨a,a ∘ e,fun i => a i ∨ a (e i),P,Q,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rcases h0 with rfl|rfl
    · exact Or.inl rfl
    · right
      ext i j
      by_cases h : i = j <;> by_cases k : f j <;> simp [d, Matrix.diagonal_apply, Matrix.one_apply,h,k]
  · unfold d; rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split <;> simp
  · unfold d; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; by_cases hi : a i <;> simp [hi,h i]
  · unfold d; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; by_cases hi : a i <;> simp [hi,h i]
  · unfold d; rw [Matrix.diagonal_add]
    congr 1; funext i; by_cases hi : a i <;> simp [hi,h i]
  · rw [mul_assoc]
    ext i j : 1
    rw [Matrix.mul_apply]
    simp only [P,Q,Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp [d,Matrix.diagonal_apply]
  · rw [mul_assoc]
    ext i j : 1
    rw [Matrix.mul_apply]
    simp only [P,Q,Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp [d,Matrix.diagonal_apply]
  · intro i j; simp only [P, Matrix.of_apply]; split <;> simp
  · intro i j; simp only [Q, Matrix.of_apply]; split <;> simp

set_option maxHeartbeats 1200000 in
theorem Mask.double [NumberField K] {n : Hy ℕ} {A : Op S K G} (ha : Mask A) :
    ∃ U V Z P Q : Op S K G, Mask U ∧ Mask V ∧ Mask Z ∧
    (U = A ∨ U + A = 1) ∧ U * U = U ∧ U * V = 0 ∧ V * U = 0 ∧ Z = U + V ∧
    V = P * U * Q ∧ U = Q * V * P ∧
    Op.Good n P ∧ Op.Pure P ∧ Op.Good n Q ∧ Op.Pure Q := by
  obtain ⟨r0,d0,f0,h0⟩ := ha
  obtain ⟨qf,finv,hf⟩ := fint_reidx_lift r0
  obtain ⟨qd,dv,hd⟩ := deceq_reidx_lift (r0.comp qf)
  let q := qf.comp qd
  let r := (r0.comp qf).comp qd
  let I := fun k => (obj_single_tok S).choose_spec.choose (r k)
  let fi : ∀ k, Fintype (I k) := fun k => finv (qd k)
  have hfi : pay r.stage fi = payload (HIdx.idxFin (I := S)) := (pay_reidx qd finv).trans hf
  let f : ∀ k, I k → Prop := fun k => f0 (q k)
  let diag := fun k (p : I k → Prop) => @Matrix.diagonal (I k) (MonoidAlgebra K G) (dv k) _ (fun i => if p i then 1 else 0)
  have hA : pay r.stage (fun k => diag k (f k)) = payload A := by
    refine (pay_eq.mpr (Filter.Eventually.of_forall fun k => ?_)).trans (op_reidx_pay h0 q)
    have e : dv k = d0 (q k) := Subsingleton.elim _ _
    unfold diag
    exact congrArg (fun d : DecidableEq (I k) => @Matrix.diagonal (I k) (MonoidAlgebra K G) d _ (fun i => if f k i then 1 else 0)) e
  have step (k : ShelfModel.Sample) := @matrixDouble (I k) (MonoidAlgebra K G) (fi k) (dv k) _ (f k)
  dsimp only at step
  choose a b c p q' e e1 e2 e3 e4 e5 e6 ep eq using step
  obtain ⟨U,hu⟩ := existsOp r fun k => diag k (a k)
  obtain ⟨V,hv⟩ := existsOp r fun k => diag k (b k)
  obtain ⟨Z,hz⟩ := existsOp r fun k => diag k (c k)
  obtain ⟨P,hp⟩ := existsOp r p
  obtain ⟨Q,hq⟩ := existsOp r q'
  have hpp := pure01 hp ep
  have hqp := pure01 hq eq
  refine ⟨U,V,Z,P,Q,⟨r,dv,a,hu⟩,⟨r,dv,b,hv⟩,⟨r,dv,c,hz⟩,?_,?_,?_,?_,?_,?_,?_,
    Binary.good (binary01 hp ep) (Pure.supp hpp), hpp,
    Binary.good (binary01 hq eq) (Pure.supp hqp), hqp⟩
  · let l := {k | diag k (a k) = diag k (f k)}
    let t := {k | letI : DecidableEq (I k) := dv k; diag k (a k) + diag k (f k) = 1}
    have hm : l ∪ t ∈ (ShelfModel.uf.map (ShelfModel.trim r.stage) : Filter _) :=
      Filter.Eventually.of_forall e
    rcases Ultrafilter.union_mem_iff.mp hm with hl|ht
    · exact Or.inl (op_eq_of_pay hu hA hl)
    · exact Or.inr (op_eq_of_pay (op_add_pay hu hA) (op_one_pay (r := r) hd) ht)
  · exact op_eq_of_pay (op_mul_pay hfi hd hu hu) hu (Filter.Eventually.of_forall e1)
  · exact op_eq_of_pay (op_mul_pay hfi hd hu hv) (op_zero_pay r) (Filter.Eventually.of_forall e2)
  · exact op_eq_of_pay (op_mul_pay hfi hd hv hu) (op_zero_pay r) (Filter.Eventually.of_forall e3)
  · exact op_eq_of_pay hz (op_add_pay hu hv) (Filter.Eventually.of_forall e4)
  · exact op_eq_of_pay hv (op_mul_pay hfi hd (op_mul_pay hfi hd hp hu) hq)
      (Filter.Eventually.of_forall e5)
  · exact op_eq_of_pay hu (op_mul_pay hfi hd (op_mul_pay hfi hd hq hv) hp)
      (Filter.Eventually.of_forall e6)

end Conjectures.Bsd.ShaOpsV2MainAux.FeeRank

end

end
/-! ### End original module OpsFeeRank -/

/-! ### Begin original module OpsFeeLength -/
section

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, ShaFiniteness, Fs/Rank, Fee/Proportion, Fee/Web,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Stage Stage.Obj WC Filter

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

open Conjectures.Bsd.FsRebuildFixed.OpExtras
open Topology


open Conjectures.Bsd.FsRebuildFixed.OpExt


def FeeInvariant (s : S.menu) (X : (S.slot s).obj.Cut) : Prop :=
  ∀ {T : D.R}, Op.Good D.n T → Op.Pure T → ((S.slot s).vert T).Stable X

set_option maxHeartbeats 800000 in
theorem feeMaskLen (s : S.menu) {X : (S.slot s).obj.Cut} (hx : FeeInvariant S s X)
    {T : D.R} (ht : FeeRank.Mask T) :
    len (((S.slot s).vert T).map X) = len X * T.rank := by
  let P := S.slot s
  let l := fun (Y : P.obj.Cut) (A : D.R) => len ((P.vert A).map Y)
  have h0 : P.vert 0 = 0 := by
    have hz : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
    have hz' : P.act 0 = 0 := left_eq_add.mp (by rw [← P.act_add hz hz, add_zero])
    exact hz'
  have ha (Y : P.obj.Cut) (hy : FeeInvariant S s Y) {A B : D.R}
      (hA : FeeRank.Mask A) (hB : FeeRank.Mask B)
      (hAA : A * A = A) (hAB : A * B = 0) (hBA : B * A = 0) :
      l Y (A+B) = l Y A + l Y B := by
    have ra := sc_rat_lift D (op_good_rat (hA.ok (n := D.n)).1)
    have rb := sc_rat_lift D (op_good_rat (hB.ok (n := D.n)).1)
    have he : P.vert (A+B) = P.vert A + P.vert B := P.act_add ra rb
    unfold l
    rw [he]
    exact Hom.len_add_map (f := P.vert A) (g := P.vert B)
      ((P.act_mul ra ra).symm.trans (congrArg P.vert hAA))
      ((P.act_mul ra rb).symm.trans ((congrArg P.vert hAB).trans h0))
      ((P.act_mul rb ra).symm.trans ((congrArg P.vert hBA).trans h0))
      (hy (hA.ok (n := D.n)).1 (hA.ok (n := D.n)).2)
  have hs (Y : P.obj.Cut) (hy : FeeInvariant S s Y) {A B C : D.R}
      (hA : FeeRank.Mask A) (hB : Op.Good D.n B) (hC : Op.Good D.n C) (pc : Op.Pure C) :
      l Y (B*A*C) ≤ l Y A := by
    have rA := op_good_rat (hA.ok (n := D.n)).1
    have rB := op_good_rat hB
    have he : P.vert (B*A*C) = ((P.vert B).comp (P.vert A)).comp (P.vert C) := by
      have k : P.vert (B*A) = (P.vert B).comp (P.vert A) := P.act_mul (sc_rat_lift D rB) (sc_rat_lift D rA)
      rw [← k]
      exact P.act_mul (sc_rat_lift D (op_rat_mul rB rA)) (sc_rat_lift D (op_good_rat hC))
    unfold l
    rw [he, Hom.comp_map, Hom.comp_map]
    exact (Hom.len_map_le ..).trans (len_mono ((P.vert A).map_mono (hy hC pc)))
  let d := fun A => l X A * P.obj.vol - len X * l ⊤ A
  have htop : FeeInvariant S s ⊤ := fun _ _ => le_top
  have hd {A B : D.R} (hA : FeeRank.Mask A) (hB : FeeRank.Mask B)
      (hAA : A * A = A) (hAB : A * B = 0) (hBA : B * A = 0) :
      d (A+B) = d A + d B := by
    unfold d
    rw [ha X hx hA hB hAA hAB hBA, ha ⊤ htop hA hB hAA hAB hBA]
    ring
  have hone : d 1 = 0 := by
    unfold d l
    rw [show P.vert 1 = P.obj.id from P.act_one, Hom.id_map, Hom.id_map, Obj.len_top]
    ring
  have dbl (A : D.R) (hA : FeeRank.Mask A) : ∃ Z : D.R, FeeRank.Mask Z ∧ |d Z| = |d A| * 2 := by
    obtain ⟨U,V,Z,B,C,hu,hv,hz,e,e1,e2,e3,e4,e5,e6,hb,pb,hc,pc⟩ := hA.double (n := D.n)
    have hsame (Y : P.obj.Cut) (hy : FeeInvariant S s Y) : l Y V = l Y U :=
      le_antisymm ((congrArg (l Y) e5).trans_le (hs Y hy hu hb hc pc))
        ((congrArg (l Y) e6).trans_le (hs Y hy hv hc hb pb))
    have hsame' : d V = d U := by unfold d; rw [hsame X hx, hsame ⊤ htop]
    have hu' : |d U| = |d A| := by
      rcases e with e|e
      · rw [e]
      have hleft : U*A = 0 := by
        have e' := congrArg (fun t => U*t) e
        rw [mul_add, mul_one, e1] at e'
        exact add_left_cancel (e'.trans (add_zero _).symm)
      have hright : A*U = 0 := by
        have e' := congrArg (fun t => t*U) e
        rw [add_mul, one_mul, e1] at e'
        exact add_left_cancel (e'.trans (add_zero _).symm)
      have hsum := hd hu hA e1 hleft hright
      rw [e, hone] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum.symm, abs_neg]
    refine ⟨Z,hz,?_⟩
    rw [e4, hd hu hv e1 e2 e3, hsame', ← mul_two, abs_mul, hu', abs_of_pos (by norm_num : (0:ℝ)<2)]
  let I := {A : D.R // FeeRank.Mask A}
  let E (a : I) := |d a.val|
  have hv : 0 ≤ P.obj.vol := by rw [← Obj.len_top]; exact Cut.len_nonneg _
  have hb : BddAbove (Set.range E) := by
    refine ⟨P.obj.vol * P.obj.vol, ?_⟩
    rintro _ ⟨a,rfl⟩
    apply abs_sub_le_iff.mpr
    constructor
    · exact (sub_le_self _ (mul_nonneg X.len_nonneg (Cut.len_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (Cut.len_le_vol _) hv)
    · exact (sub_le_self _ (mul_nonneg (Cut.len_nonneg _) hv)).trans
        (mul_le_mul (Cut.len_le_vol _) (Cut.len_le_vol _) (Cut.len_nonneg _) hv)
  letI : Nonempty I := ⟨⟨T,ht⟩⟩
  have hhalf : iSup E ≤ iSup E / 2 := by
    refine ciSup_le fun a => ?_
    obtain ⟨Z,hz,e⟩ := dbl a.val a.property
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    exact e.symm.trans_le (le_ciSup hb (⟨Z,hz⟩ : I))
  have he : d T = 0 := abs_nonpos_iff.mp
    ((le_ciSup hb (⟨T,ht⟩ : I)).trans (by linarith only [hhalf]))
  have hp : 0 < P.obj.vol := (show 0 < s.val.width from mul_pos s.val.t_pos s.val.toBand.ell_pos).trans_eq (S.slot_vol s).symm
  unfold d l at he
  erw [Hom.map_top, (S.full s).rank_vert (ht.ok (n := D.n)).2 (op_good_rat (ht.ok (n := D.n)).1)] at he
  apply mul_right_cancel₀ hp.ne'
  linear_combination he

theorem feeSuffixLen (s : S.menu) (t : Option Stamp) {X : S.tape.Cut} (hx : S.Fine X) :
    len (S.suffix s t ⊓ S.view s X) = len (S.view s X) * feeKeep S.menu s.val t := by
  unfold CabinetFull.suffix feeKeep
  cases he : Fee.request S.menu s.val t with
  | none => simp
  | some v =>
    have ht : v.val.Thin s.val := by
      cases t with
      | none => cases he
      | some u =>
        dsimp only [Fee.request] at he
        split at he
        · rename_i hv; cases he; exact hv.2
        · cases he
    have hw : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
    change len ((S.res s v).ker ⊓ S.view s X) = len (S.view s X) * (1 - v.val.width / s.val.width)
    have h := (S.res s v).rank (S.view s X)
    rw [feeResView S hx ht, feeLenView S v hx.good] at h
    rw [inf_comm, show len (S.view s X ⊓ (S.res s v).ker) =
      len (S.view s X) - v.val.width * len X by linarith only [h], feeLenView S s hx.good]
    field_simp
    <;> ring

theorem feeProbeLen (s : S.menu) (p : FeeProbe D) {X : S.tape.Cut}
    (hx : S.Fine X) (k : S.tape.Sp X) :
    len (S.probe s p ⊓ S.view s X) = len (S.view s X) * probeKeepExact p S.menu s.val := by
  have hi : Function.Injective ((S.slot s).act p.A) := by
    have he : ((S.slot s).act p.B).comp ((S.slot s).act p.A) = (S.slot s).obj.id := by
      rw [← (S.slot s).act_mul (fun σ => op_good_rat (p.okB σ).1)
        (fun σ => op_good_rat (p.okA σ).1), show p.B * p.A = 1 from funext p.inv₁,
        (S.slot s).act_one]
    exact Function.LeftInverse.injective (g := (S.slot s).act p.B) (fun x => DFunLike.congr_fun he x)
  have hy (i : Fin p.N) : (feeBlock S s p i).Stable (S.view s X) :=
    feeStableView S s hx.good k (good_opBlockExact p.block i) (pure_opBlockExact p.block i)
  have hs (i : Fin p.N) : (feeBlock S s p i).Stable (S.web s p.block p.thinner ⊓ S.view s X) := by
    rw [Hom.Stable, feeBlockWebInf S s p i (hy i)]
    apply le_inf
    · exact ((feeBlock S s p i).map_mono inf_le_left).trans
        ((le_iSup (fun j => (feeBlock S s p j).map (S.suffix s (p.thinner j))) i).trans_eq
          (feeWebEq S s p).symm)
    · exact ((feeBlock S s p i).map_mono inf_le_right).trans (hy i)
  obtain ⟨ho,he⟩ := feeBlockOrtho S s p
  rw [feeProbeInf S s p hx.good k, Hom.len_map_of_injective hi, ho.len_eq_sum he hs,
    probeKeepExact, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [feeBlockWebInf S s p i (hy i)]
  have hf : FeeInvariant S s (S.suffix s (p.thinner i) ⊓ S.view s X) := by
    intro T hg hp
    exact le_inf ((((S.slot s).vert T).map_mono inf_le_left).trans
      (feeSuffixStable S s _ (sc_rat_lift D (op_good_rat hg))))
      ((((S.slot s).vert T).map_mono inf_le_right).trans (feeStableView S s hx.good k hg hp))
  unfold feeBlock
  rw [feeMaskLen S s hf (FeeRank.maskBlock p.block i), feeSuffixLen S s _ hx]
  ring

theorem feeProbeGap (s : S.menu) (p : FeeProbe D) {X : S.tape.Cut}
    (hx : S.Fine X) (k : S.tape.Sp X) :
    gap (S.probe s p) (S.view s X) = (s.val.width * (1 - len X)) * probeKeepExact p S.menu s.val := by
  have ha : S.Fine ⊤ := ⟨S.tie.top, tape_small_top S.tape S.tape_valid⟩
  have hk : S.tape.Sp ⊤ := by intro T hg hp; exact le_top
  have ht := feeProbeLen S s p ha hk
  rw [view_top, inf_top_eq, Obj.len_top, S.slot_vol] at ht
  rw [gap, ht, feeProbeLen S s p hx k, feeLenView S s hx.good]
  ring

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsFeeLength -/

/-! ### Begin original module OpsFeeClip -/
section

/- Copyright (c) 2026 Contributors. SPDX-License-Identifier: Apache-2.0
Adapted from ShowCurtain/FsCharged.lean and openai/math ShaFiniteness/Fs
at 25d68c071b4859f800ddbe07a3d51f37830104d2. Specialize the index
decomposition to views to track degree at arbitrary width. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux.FeeCalTransport
open Conjectures.Bsd.ShowCurtain
open Filter Topology Function
open Conjectures.Bsd.ShaAvCoarseV1 (Cp FinEmb Unram IsInertia diffLog)
open Conjectures.Bsd.ShaAvArenaV2 (VPlace)
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Stage Stage.Obj Tower WC

variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
private theorem vert_pow_comp (P : Board D W s) (q : Nat.Primes) (x y : ℝ) :
    (P.vert (scriptPow D q x)).comp (P.vert (scriptPow D q y)) =
      P.vert (scriptPow D q (x + y)) := by
  change (P.act _).comp (P.act _) = _
  rw [← P.act_mul (sc_rat_lift D (sc_rat_pow D q x)) (sc_rat_lift D (sc_rat_pow D q y)),
    show scriptLift D (scriptPow D q x) * scriptLift D (scriptPow D q y) =
      scriptLift D (scriptPow D q x * scriptPow D q y) from rfl,
    ← sc_pow_add]

private theorem vert_pow_inv_left (P : Board D W s) (q : Nat.Primes) (x : ℝ) (y : P.obj) :
    P.vert (scriptPow D q (-x)) (P.vert (scriptPow D q x) y) = y := by
  have h : (P.vert (scriptPow D q (-x))).comp (P.vert (scriptPow D q x)) = P.obj.id := by
    rw [vert_pow_comp, neg_add_cancel, sc_pow_zero]; exact P.act_one
  exact DFunLike.congr_fun h y

private theorem vert_pow_inv_right (P : Board D W s) (q : Nat.Primes) (x : ℝ) (y : P.obj) :
    P.vert (scriptPow D q x) (P.vert (scriptPow D q (-x)) y) = y := by
  have h : (P.vert (scriptPow D q x)).comp (P.vert (scriptPow D q (-x))) = P.obj.id := by
    rw [vert_pow_comp, add_neg_cancel, sc_pow_zero]; exact P.act_one
  exact DFunLike.congr_fun h y

private theorem viewTilt (P : Plate D W s) {X : P.obj.Cut} (hc : P.Cal X)
    (q : Nat.Primes) (hq : Unram D.K q) (x w : ℝ) :
    (boardTilt P.toBoard w (sc_fiber D q) x).deg X =
      (P.can w).deg X + ↑(-x * (s.rate * len X)) := by
  have hdm := wc_deg_modify_sum (P.can w) (tiltBases P.toBoard (sc_fiber D q) x)
    (tiltBases_fin P.toBoard (sc_fiber D q) x) (sc_fiber D q)
    (fun u hu => ite_eq_right hu) X
  have hsum : ∑ u ∈ sc_fiber D q, scriptWt D u *
      (P.red u X).idx (tiltBases P.toBoard (sc_fiber D q) x u) (P.base u) =
      -x * (s.rate * len X) := by
    have hterm : ∀ u ∈ sc_fiber D q,
        (P.red u X).idx (tiltBases P.toBoard (sc_fiber D q) x u) (P.base u) =
        -x * (s.rate * len X) := fun u hu => by
      rw [tiltBases, ite_eq_left hu, Sub.idx_comm,
        FeeWidth.board_cal_idx_shift P.toBoard hc u x (P.base u)]
      ring
    calc ∑ u ∈ sc_fiber D q, scriptWt D u * _
        = ∑ u ∈ sc_fiber D q, scriptWt D u * (-x * (s.rate * len X)) :=
          Finset.sum_congr rfl fun u hu => by rw [hterm u hu]
      _ = (∑ u ∈ sc_fiber D q, scriptWt D u) * (-x * (s.rate * len X)) :=
          (Finset.sum_mul ..).symm
      _ = -x * (s.rate * len X) := by rw [sum_sc_fiber_wt, one_mul]
  exact hdm.trans (by
    change (P.can w).deg X + ↑(∑ u ∈ sc_fiber D q, scriptWt D u *
      (P.red u X).idx (tiltBases P.toBoard (sc_fiber D q) x u) (P.base u)) = _
    rw [hsum])

private theorem integral_le_inj {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    (hf : A.Integral B f) (hi : Function.Injective f) (X : A.obj.Cut) :
    A.deg X ≤ B.deg (f.map X) := by
  have h := wc_fee_grade hf X ⊥
  have hker : X ⊓ f.comap ⊥ = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact Obj.Cut.mem_bot.mpr (hi ((Obj.Cut.mem_bot.mp (Obj.Hom.mem_comap.mp hx.2)).trans (map_zero f).symm))
  rw [hker, Bundle.deg_bot, Bundle.deg_bot, add_zero, zero_add, sup_bot_eq,
    WithBot.coe_zero, add_zero] at h
  exact h

theorem viewDeg (P : Plate D W s) {X : P.obj.Cut} (hc : P.Cal X)
    (w x : ℝ) :
    (P.can (w + x)).deg X =
      (P.can w).deg X + ↑(x * (s.rate * len X)) := by
  let q := Script.otherPrime D ⟨2, Nat.prime_two⟩
  have hq : Unram D.K q := Script.unram_otherPrime D _
  have aux (a d : ℝ) : (P.can a).deg X ≤
      (P.can (a+d)).deg X + ↑(-d * (s.rate * len X)) := by
    have he : (P.vert (scriptPow D q d)).map X = X := by
      refine le_antisymm (hc.stable q d) ?_
      intro y hy
      exact ⟨P.vert (scriptPow D q (-d)) y, hc.stable q (-d)
        ⟨y, hy, rfl⟩, vert_pow_inv_right P.toBoard q d y⟩
    have hh := integral_le_inj (plate_integral_twist P q d a)
      (Function.LeftInverse.injective (vert_pow_inv_left P.toBoard q d)) X
    erw [he, viewTilt P hc q hq d (a+d)] at hh
    exact hh
  apply le_antisymm
  · refine (aux (w+x) (-x)).trans_eq ?_
    exact congrArg₂ (· + ·) (congrArg (fun z : ℝ => (P.can z).deg X)
      (show w+x + -x = w by ring))
      (congrArg (fun z : ℝ => (↑(z * (s.rate * len X)) : WithBot ℝ)) (neg_neg x))
  · refine (add_le_add_left (aux w x) _).trans_eq ?_
    rw [add_assoc, ← WithBot.coe_add, neg_mul, neg_add_cancel, WithBot.coe_zero, add_zero]

theorem modifiedDeg (P : Plate D W s) {X : P.obj.Cut} (hc : P.Cal X)
    (w x : ℝ) (L : P.Bases) (hL : ∀ᶠ u in cofinite, L u = P.base u) :
    ((P.can (w+x)).modify L hL).deg X =
      ((P.can w).modify L hL).deg X +
        ↑(x * (s.rate * len X)) := by
  erw [bundle_deg_modify (P.can (w+x)) L hL X,
    bundle_deg_modify (P.can w) L hL X, viewDeg P hc w x, add_right_comm]
  <;> rfl


end Conjectures.Bsd.ShaOpsV2MainAux.FeeCalTransport

namespace Conjectures.Bsd.ShaOpsV2MainAux
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Stage Stage.Obj WC Filter

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)


theorem feeClipIntegral {B : S.tape.Hist} (h : FoldedValidFull S B)
    (s : S.menu) (p : FeeProbe D) (w : ℝ) :
    (clippedFull S B s p w).Integral (scCharged S.toSquareFull S.view B s w) (S.slot s).obj.id := by
  refine wc_fee_modify (hl := clipsFull_fin S B s p)
    (hk := scBases_fin S.toSquareFull S.view B s) (Bundle.integral_id ((S.slot s).can w))
    (fun u => ⟨_, Sound.spec_id _ u, ?_⟩)
  change clipsFull S B s p u ≤ scBases S.toSquareFull S.view B s u
  unfold clipsFull
  split
  · rw [feeBases_eq]
  · rename_i hu
    unfold scBases
    rw [scAdjust_eq _ _ _ _ _ (fun m hm e => hu (e ▸ h.active m hm))]
    exact S.shrink_le s p u

theorem feeClipGood (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D) (w : ℝ)
    {X : (S.slot s).obj.Cut} (hg : ((S.slot s).can 0).Good X) :
    (clippedFull S B s p w).Good X :=
  (Bundle.good_modify _).mpr ((plate_good_can (S.slot s) w).mpr hg)

theorem feeClipShift (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D)
    {X : (S.slot s).obj.Cut} (hg : ((S.slot s).can 0).Good X) (hc : (S.slot s).Cal X) (b : ℝ) :
    (clippedFull S B s p (b + s.val.width)).price X =
      (clippedFull S B s p s.val.width).price X + b * (s.val.rate * len X) := by
  apply Bundle.price_eq
  rw [WithBot.coe_add, ← (feeClipGood S B s p s.val.width hg).price, add_comm b s.val.width]
  exact FeeCalTransport.modifiedDeg (S.slot s) hc s.val.width b _ (clipsFull_fin S B s p)

theorem feeProngBound {B : S.tape.Hist} (h : FoldedValidFull S B)
    (s : S.menu) (p : FeeProbe D) (w : ℝ) {X Y : S.tape.Cut}
    (hv : S.view s X ≤ S.view s Y)
    (qx : Quote (scCharged S.toSquareFull S.view B s w) (S.view s X) 0 0)
    (qy : Quote (scCharged S.toSquareFull S.view B s w) (S.view s Y) 0 0)
    (hp : ((S.slot s).can 0).Good (S.probe s p ⊓ S.view s Y)) :
    (scCharged S.toSquareFull S.view B s w).price (S.view s X) -
      (clippedFull S B s p w).price (S.probe s p ⊓ S.view s X) ≤
    (scCharged S.toSquareFull S.view B s w).price (S.view s Y) -
      (clippedFull S B s p w).price (S.probe s p ⊓ S.view s Y) := by
  let A := clippedFull S B s p w
  let C := scCharged S.toSquareFull S.view B s w
  have ha := feeClipGood S B s p w hp
  have hk := wc_fee_grade (feeClipIntegral S h s p w) (S.probe s p ⊓ S.view s Y) (S.view s X)
  erw [Hom.id_comap, Hom.id_map, inf_assoc, inf_eq_right.mpr hv, ha.price, qx.good.price,
    ← WithBot.coe_add, WithBot.coe_zero, add_zero] at hk
  have hx : A.Good (S.probe s p ⊓ S.view s X) := by
    intro e
    erw [e] at hk
    simp at hk
  have hz : C.Good ((S.probe s p ⊓ S.view s Y) ⊔ S.view s X) := by
    intro e
    erw [e] at hk
    simp at hk
  have hq := qy.le (sup_le inf_le_right hv) hz
  erw [hx.price, hz.price, ← WithBot.coe_add, WithBot.coe_le_coe] at hk
  dsimp only [A, C] at hk hq
  rw [zero_mul, sub_zero] at hq
  have hs := hk.trans (add_le_add_right (sub_nonneg.mp hq) _)
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le, add_comm _ ((clippedFull S B s p w).price _), add_comm ((scCharged S.toSquareFull S.view B s w).price (S.view s Y))]
  exact hs

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsFeeClip -/

/-! ### Begin original module OpsFeeMono -/
section

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, ShaFiniteness, Fee/Monotone, Rebuild/CreditNonneg,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Stage Stage.Obj WC Filter

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)


theorem feeKeepBound (s : S.menu) (p : FeeProbe D) : probeKeepExact p S.menu s.val ≤ 1 := by
  have ha : S.Fine ⊤ := ⟨S.tie.top, tape_small_top S.tape S.tape_valid⟩
  have hk : S.tape.Sp ⊤ := by intro T hg hp; exact le_top
  have ht := feeProbeLen S s p ha hk
  rw [view_top, inf_top_eq, Obj.len_top, S.slot_vol] at ht
  have hw : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
  exact (mul_le_mul_iff_right₀ hw).mp (by
    rw [mul_one, ← ht, ← S.slot_vol s]; exact Cut.len_le_vol _)

variable (hfull : ∀ s : S.menu, PlateFullFixed D (S.slot s))

theorem feePotShift {B : S.tape.Hist} (h : FoldedValidFull S B)
    (s : S.menu) (p : FeeProbe D) {X : S.tape.Cut} (hx : S.Fine X) (kx : S.tape.Sp X)
    (hg : ((S.slot s).can 0).Good (S.probe s p ⊓ S.view s X))
    (hc : (S.slot s).Cal (S.probe s p ⊓ S.view s X)) (b : ℝ)
    (hq : (scCharged S.toSquareFull S.view B s (b + s.val.width)).Good (S.view s X)) :
    potFull S B s (some p) X =
      (scCharged S.toSquareFull S.view B s (b + s.val.width)).price (S.view s X) -
      (clippedFull S B s p (b + s.val.width)).price (S.probe s p ⊓ S.view s X) -
      (1 - probeKeepExact p S.menu s.val) * s.val.nu * (S.tape.deg B X + b * len X) := by
  have hw : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
  have hr : s.val.rate * len (S.probe s p ⊓ S.view s X) =
      s.val.nu * len X * probeKeepExact p S.menu s.val := by
    rw [feeProbeLen S s p hx kx, feeLenView S s hx.good, ← mul_assoc, ← mul_assoc, Stamp.rate,
      div_mul_cancel₀ _ hw.ne']
  rw [potFull, prongFull, feePriceEq S B s X, feePriceShift S h s hx.good b hq]
  erw [feeClipShift S B s p hg hc b, hr]
  have alg (c r d n t x : ℝ) :
      c - r - (1-t)*n*d =
        c + b*(n*x) - (r + b*(n*x*t)) - (1-t)*n*(d+b*x) := by ring
  exact alg _ _ (S.tape.deg B X) s.val.nu (probeKeepExact p S.menu s.val) (len X)

include hfull in
set_option maxHeartbeats 600000 in
theorem feePotMono {B : S.tape.Hist} (h : FoldedValidFull S B) (k : B.On S.tape.Sp)
    (s : S.menu) (p : FeeProbe D)
    (hreg : ∀ {Z}, S.Fine Z → S.tape.Sp Z →
      ((S.slot s).can 0).Good (S.probe s p ⊓ S.view s Z) ∧ (S.slot s).Cal (S.probe s p ⊓ S.view s Z))
    {a b : ℝ} {X Y : S.tape.Cut} (hx : S.Fine X) (kx : S.tape.Sp X) (ox : S.tape.Opt B a X)
    (hy : S.Fine Y) (ky : S.tape.Sp Y) (oy : S.tape.Opt B b Y) (le : X ≤ Y) (ab : a ≤ b) :
    potFull S B s (some p) X ≤ potFull S B s (some p) Y := by
  have hP (t : ℝ) : S.Fine (S.tape.hn B t) ∧ S.tape.Sp (S.tape.hn B t) :=
    ⟨⟨S.tie.good_hn h.active (fun m hm => (h.fine m hm).good) t,
      (delay_opt_leader (S.tape_valid.delay_good B) t).1⟩, S.tape_valid.sp_hn k t⟩
  refine fee_telescope S B (fun Z => S.Fine Z ∧ S.tape.Sp Z) hP
    (potFull S B s (some p)) ((1-probeKeepExact p S.menu s.val)*s.val.nu) ?_
    ox oy ⟨hx,kx⟩ ⟨hy,ky⟩ le ab
  intro a b x y ox oy px py le ab
  have qx := feeQuoteOpt S hfull h px.1 ox s (add_le_add_left ab s.val.width)
  have qy := feeQuoteOpt S hfull h py.1 oy s le_rfl
  have hv : S.view s x ≤ S.view s y := gap_eq_zero.mp (by
    rw [feeGapView S s px.1.good py.1.good, gap_eq_zero.mpr le, mul_zero])
  obtain ⟨gx,cx⟩ := hreg px.1 px.2
  obtain ⟨gy,cy⟩ := hreg py.1 py.2
  rw [feePotShift S h s p px.1 px.2 gx cx b qx.good, feePotShift S h s p py.1 py.2 gy cy b qy.good]
  have q := feeProngBound S h s p (b+s.val.width) hv qx qy gy
  have ho : S.tape.deg B y + a * len y ≤ S.tape.deg B x + a * len x :=
    ((S.tape_valid.delay_good B).bound py.1.small a).trans_eq ox.2.symm
  have hn : 0 < s.val.nu := mul_pos s.val.t_pos s.val.toBand.mu_pos
  linear_combination q + mul_le_mul_of_nonneg_left ho
    (mul_nonneg (sub_nonneg.mpr (feeKeepBound S s p)) hn.le)

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsFeeMono -/

/-! ### Begin original module OpsFeeRat -/
section

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, ShaFiniteness, Bundle/WC and local V05gProbeGood,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Stage Stage.Obj WC Filter

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

open Conjectures.Bsd.FsRebuildFixed.OpExtras
open Topology


open Conjectures.Bsd.FsRebuildFixed.OpExt


private theorem feeRatGraph {W : WC (scriptWt D)} [W.Sound] {A B : W.Bundle}
    {f : Hom A.obj B.obj} : A.Rational B f ↔ (A.prod B).Good f.graph := by
  constructor
  · rintro ⟨k,h⟩
    simpa [Bundle.Good] using ((bot_lt_iff_ne_bot.mpr (Sound.good_top A)).trans_le h).ne'
  · intro h
    refine ⟨A.mass - (A.prod B).price f.graph, ?_⟩
    rw [Bundle.Fee, h.price, (Sound.good_top A).price, ← WithBot.coe_add, add_sub_cancel]
    exact le_rfl

private theorem feePrRat (hf : ∀ t : S.menu, PlateFullFixed D (S.slot t))
    (s : S.menu) (σ : D.Br) :
    ((S.slot s).can 0).Rational ((S.slot s).can 0) ((S.slot s).pr {σ}) := by
  let P := S.slot s
  have hr : (P.sep 0).Rational (P.sep 0) (P.pr {σ}) := ⟨_, (hf s).integral_pr σ 0⟩
  have hg := (feeRatGraph (D := D) (A := P.sep 0) (B := P.sep 0) (f := P.pr {σ})).mp hr
  apply (feeRatGraph (D := D) (A := P.can 0) (B := P.can 0) (f := P.pr {σ})).mpr
  exact (((P.can 0).prod (P.can 0)).good_iff _).mpr ((((P.sep 0).prod (P.sep 0)).good_iff _).mp hg)

set_option maxHeartbeats 700000 in
theorem feeActRat (hf : ∀ t : S.menu, PlateFullFixed D (S.slot t))
    (s : S.menu) {T : D.Bop} (ht : FeeOkMat D T) :
    ((S.slot s).can 0).Rational ((S.slot s).can 0) ((S.slot s).act T) := by
  classical
  have hr : scriptBopRat D T := fun σ => op_good_rat (ht σ).1
  have part (F : Finset D.Br) :
      ((S.slot s).can 0).Rational ((S.slot s).can 0) ((S.slot s).act (scriptProj D (↑F : Set D.Br) * T)) := by
    induction F using Finset.induction_on with
    | empty =>
      have hz : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
      have e : (S.slot s).act 0 = 0 := left_eq_add.mp (by rw [← (S.slot s).act_add hz hz, add_zero])
      have he : scriptProj D (↑(∅ : Finset D.Br) : Set D.Br) * T = 0 := by
        funext τ; simp [Pi.mul_apply, sc_proj_apply]
      rw [he, e]
      have hi := Sound.integral_id ((S.slot s).can 0)
      have hz' := Sound.addFee hi (Sound.negFee hi)
      rw [add_neg_cancel] at hz'
      exact ⟨_,hz'⟩
    | @insert σ F hσ ih =>
      have he : scriptProj D (↑(insert σ F) : Set D.Br) * T =
          scriptProj D {σ} * scriptLift D (T σ) + scriptProj D (↑F : Set D.Br) * T := by
        funext τ
        by_cases h : τ = σ
        · subst τ; simp [Pi.mul_apply, sc_proj_apply, hσ, scriptLift]
        · simp [Pi.mul_apply, sc_proj_apply, h]
      have hσ' := sc_rat_lift D (op_good_rat (ht σ).1)
      erw [he, (S.slot s).act_add (fun τ => op_rat_mul (sc_rat_proj D {σ} τ) (hσ' τ))
        (fun τ => op_rat_mul (sc_rat_proj D (↑F : Set D.Br) τ) (hr τ)),
        (S.slot s).act_mul (sc_rat_proj D {σ}) hσ']
      obtain ⟨_,hpr⟩ := feePrRat S hf s σ
      obtain ⟨_,hih⟩ := ih
      let w := 0 + Op.cost D.n (T σ)
      have hv := (hf s).integral (ht σ).1 0 w le_rfl
      have ht' := Sound.compFee ((S.slot s).fee_id w 0) hv
      have ha : ((S.slot s).can 0).Rational ((S.slot s).can 0) ((S.slot s).vert (T σ)) :=
        ⟨_,ht'⟩
      obtain ⟨_,hvert⟩ := ha
      have hpiece := Sound.compFee hpr hvert
      have hsum := Sound.addFee hpiece hih
      exact ⟨_,hsum⟩
  have he : scriptProj D (↑(Finset.univ : Finset D.Br) : Set D.Br) * T = T := by
    funext τ; simp [Pi.mul_apply, sc_proj_apply]
  exact he ▸ part Finset.univ

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsFeeRat -/

/-! ### Begin original module OpsGoodView -/
section

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, ShaFiniteness, Fs/Exact, Fee/Proportion, Fee/Web,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Stage Stage.Obj WC Filter

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

open Conjectures.Bsd.FsRebuildFixed.OpExtras
open Topology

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
  have hy : S.tape.Opt [m] w Y := delay_opt_leader (S.tape_valid.delay_good _) _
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
    rw [deg_nil_fixed S (m.X ⊔ Y)]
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


theorem feeGoodView (hfull : ∀ t : S.menu, PlateFullFixed D (S.slot t)) (s : S.menu)
    {X : S.tape.Cut} (hx : S.Fine X) : ((S.slot s).can 0).Good (S.view s X) := by
  let r := s.val.nu * (2 * S.tape.deg [] X)
  let L := (S.slot s).can s.val.width
  have he : X ∈ closure {Y : S.tape.Cut | S.Good Y ∧ ↑r ≤ L.deg (S.view s Y)} := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨B,a,Y,h,hy,oy,ha,hl,hd⟩ := feePriceApprox S hx ε hε
    refine ⟨Y, ⟨hy.good, ?_⟩, (dist_comm ..).trans_lt hd⟩
    have hbot : S.Fine ⊥ := ⟨S.tie.bot, (tape_opt_bot S.tape S.tape_valid B).1⟩
    have k := feeMonoOrdinary S hfull h hbot (tape_opt_bot S.tape S.tape_valid B)
      hy oy bot_le ha s
    simp only [potFull, view_bot, tape_deg_bot _ S.tape_valid,
      mul_zero, sub_zero, feePriceEq] at k
    erw [bundle_price_bot, sub_nonneg] at k
    have hn : 0 < s.val.nu := mul_pos s.val.t_pos s.val.toBand.mu_pos
    have aux : r ≤ (scCharged S.toSquareFull S.view B s s.val.width).price (S.view s Y) :=
      (mul_le_mul_of_nonneg_left hl hn.le).trans k
    have hq := (feeQuoteOpt S hfull h hy oy s le_rfl).good
    have hg := (sc_good_charged S.toSquareFull S.view B s s.val.width (X := S.view s Y)).mpr
      ((sc_good_charged S.toSquareFull S.view B s (a+s.val.width) (X := S.view s Y)).mp hq)
    have hdg := WithBot.coe_le_coe.mpr aux
    rw [← hg.price] at hdg
    have hmod := wc_deg_modify ((S.slot s).can s.val.width)
      (scBases S.toSquareFull S.view B s) (scBases_fin S.toSquareFull S.view B s) (S.view s Y)
    have hdg' := hdg.trans_eq hmod
    refine hdg'.trans (add_le_of_nonpos_right ?_)
    rw [← WithBot.coe_zero, WithBot.coe_le_coe]
    rw [← neg_nonneg, ← finsum_neg_distrib]
    exact finsum_nonneg fun u => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (S.W.pos u).le (by
      exact ((((S.slot s).can s.val.width).red u (S.view s Y)).idx_mono_left
        (scCurrent_bases_le (feeCurrent S B h) s u) _).trans_eq (Tower.Sub.idx_self ..)))
  obtain ⟨F,hF,kF⟩ := mem_closure_iff_seq_limit.mp he
  have kt : Tendsto (fun n => S.view s (F n)) atTop (𝓝 (S.view s X)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have e (n : ℕ) : dist (S.view s (F n)) (S.view s X) = s.val.width * dist (F n) X := by
      rw [RankLat.dist_eq_d1, RankLat.dist_eq_d1]
      dsimp only [d1]
      rw [feeGapView S s (hF n).1 hx.good, feeGapView S s hx.good (hF n).1, mul_add]
    simp_rw [e]
    simpa using (tendsto_iff_dist_tendsto_zero.mp kF).const_mul s.val.width
  have hb : ↑r ≤ L.deg (S.view s X) := (Sound.usc L r).mem_of_tendsto kt
    (Eventually.of_forall fun n => (hF n).2)
  exact (plate_good_can (S.slot s) s.val.width).mp ((WithBot.bot_lt_coe r).trans_le hb).ne'

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsGoodView -/
