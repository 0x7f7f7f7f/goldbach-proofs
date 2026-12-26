import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationLower.AL01AccountToScreen

/- Adapted from the merged ShaPackE proofs, openai/math, Apache-2.0. -/
noncomputable section
namespace Conjectures.Bsd.ShaActivationLower.Wedge
open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped NNReal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.ShaPackA
open Conjectures.Bsd.ShaPackE
open Conjectures.Bsd.ShaPackE.Activation
open Conjectures.Bsd.ShaPackE.Chi

universe u
/-! ## ScoreOrder helpers -/

private lemma score_ae_le {X : Type u} [Flags X] {S : Set X} {μ : Measure (X → ℝ)} {c : ℝ}
    (m : ScoreLaw S μ c) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (h : x ≤ y) :
    ∀ᵐ ω ∂μ, ω x ≤ ω y := by
  filter_upwards [m.ae_inf hx hy] with ω hω
  rw [inf_eq_left.mpr h] at hω
  exact hω.le.trans (min_le_right ..)

private lemma score_le_of_ae {X : Type u} [Flags X] [CutTheory X] {S : Set X}
    {μ : Measure (X → ℝ)} {c : ℝ} (m : ScoreLaw S μ c) (hs : MaxFlat S) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (h : ∀ᵐ ω ∂μ, ω x ≤ ω y) (hc : c ≠ 0 := by exact one_ne_zero) :
    x ≤ y := by
  refine le_iff_cut.mpr (fun t =>
    (m.seen_le_iff hs (hs.cut_mem hx t) (hs.cut_mem hy t) hc).mp ?_)
  filter_upwards [m.seen_cut hx t, m.seen_cut hy t, h] with ω hxω hyω hxy ht
  exact hyω.mpr (le_trans (hxω.mp ht) hxy)

private lemma score_eq_of_ae {X : Type u} [Flags X] [CutTheory X] {S : Set X}
    {μ : Measure (X → ℝ)} {c : ℝ} (m : ScoreLaw S μ c) (hs : MaxFlat S) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (h : ∀ᵐ ω ∂μ, ω x = ω y) (hc : c ≠ 0 := by exact one_ne_zero) :
    x = y :=
  le_antisymm (score_le_of_ae m hs hx hy (h.mono fun _ => Eq.le) hc)
    (score_le_of_ae m hs hy hx (h.mono fun _ => Eq.ge) hc)

private lemma score_ae_cap {X : Type u} [Flags X] {S : Set X} {μ : Measure (X → ℝ)} {c : ℝ}
    (m : ScoreLaw S μ c) (hs : MaxFlat S) {x : X} (hx : x ∈ S) {a b : ℝ} (h : InCap a b x) :
    ∀ᵐ ω ∂μ, ω x ∈ Icc a b := by
  filter_upwards [score_ae_le m (hs.anchor_mem a) hx h.1, score_ae_le m hx (hs.anchor_mem b) h.2,
    m.ae_anchor a, m.ae_anchor b] with ω ha hb ea eb
  exact ⟨ea.ge.trans ha, hb.trans eb.le⟩
lemma gap_of_cap {X : Type u} [Flags X] {x y : X} {a b : ℝ}
    (hx : InCap a b x) (hy : InCap a b y) :
    gap x y = ∫ t in Icc a b, gap (cut x t) (cut y t) := by
  rw [← integral_gap_cut, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases lt : t < a
  · simp [lt.not_ge, hx.cut_top lt.le, hy.cut_top lt.le]
  by_cases gt : b < t
  · simp [gt.not_ge, hx.cut_bot gt, hy.cut_bot gt]
  simp [not_lt.mp lt, not_lt.mp gt]

lemma d1_eq_of_len_eq {X : Type u} [Flags X] {x y : X} (h : len x = len y) :
    d1 x y = 2 * gap x y := by
  rw [d1_eq]
  linarith only [gap_sub_rev x y, h]

lemma gap_clip {X : Type u} [Flags X] (x y : X) {a b : ℝ} (hab : a ≤ b) :
    gap (clip x a b) (clip y a b) = ∫ t in Icc a b, gap (cut x t) (cut y t) := by
  rw [gap_of_cap (inCap_clip _ hab) (inCap_clip _ hab), integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp [cut_clip, ht.1.not_ge, ht.2]

lemma gap_cadd_wedge {X : Type u} [Flags X] {x y : X} {R : ℝ}
    (hx : InCap (-R) R x) (hy : InCap (-R) R y) :
    IntegrableOn (fun t => len (cut x t ⊓ cut y (-t))) (Icc (-R) R) ∧
    gap (cadd x y) 0 = ∫ t in Icc (-R) R, len (cut x t ⊓ cut y (-t)) := by
  obtain ⟨S, hS, hx', hy'⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hS.scores
  have := h.finite
  let f (t : ℝ) (ω : X → ℝ) : ℝ := if t ≤ ω x ∧ -t ≤ ω y then 1 else 0
  have hf : Integrable (Function.uncurry f) ((volume.restrict (Icc (-R) R)).prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun z => ?_)
    · refine Measurable.aestronglyMeasurable (Measurable.ite ?_ measurable_const measurable_const)
      change MeasurableSet
        ({z : ℝ × (X → ℝ) | z.1 ≤ z.2 x} ∩ {z : ℝ × (X → ℝ) | -z.1 ≤ z.2 y})
      refine MeasurableSet.inter ?_ ?_
      · exact measurableSet_le measurable_fst ((measurable_pi_apply x).comp measurable_snd)
      · exact measurableSet_le measurable_fst.neg ((measurable_pi_apply y).comp measurable_snd)
    · simp only [Function.uncurry, f, Real.norm_eq_abs]
      split <;> norm_num
  have he (t : ℝ) : len (cut x t ⊓ cut y (-t)) = ∫ ω, f t ω ∂μ := by
    have huv := hS.patch.inf_mem (hS.cut_mem hx' t) (hS.cut_mem hy' (-t))
    rw [← one_mul (len _), ← h.measure_seen huv, ← integral_indicator_one (measurableSet_seen _)]
    refine integral_congr_ae ?_
    filter_upwards [(h.seen_inf (hS.cut_mem hx' t) (hS.cut_mem hy' (-t))).trans
      ((h.seen_cut hx' t).inter (h.seen_cut hy' (-t)))] with ω e
    have e' : ω ∈ seen (cut x t ⊓ cut y (-t)) ↔ t ≤ ω x ∧ -t ≤ ω y := e
    simp [indicator, f, e']
  simp_rw [he]
  refine ⟨hf.integral_prod_left, ?_⟩
  have hz := hS.flat.cadd_mem hx' hy'
  rw [integral_integral_swap hf, gap_eq_sup, len_zero, sub_zero, ← one_mul (len _),
    ← h.integral (hS.sup_mem hz hS.flat.zero_mem)]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_sup hz hS.flat.zero_mem, h.ae_zero, h.ae_cadd hx' hy',
    score_ae_cap h hS hx' hx, score_ae_cap h hS hy' hy] with ω hsup h0 hadd cx cy
  rw [hsup, h0, hadd]
  have hf' : (fun t => f t ω) = (Icc (-ω y) (ω x)).indicator (fun _ => (1 : ℝ)) := by
    ext t
    simp [f, indicator, neg_le, and_comm]
  rw [hf', setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr
    (Icc_subset_Icc (neg_le_neg cy.2) cx.2), setIntegral_const, Real.volume_real_Icc]
  simp

lemma gap_cadd_clip {X : Type u} [Flags X] (x y : X) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun t => len (cut x t ⊓ cut y (-t))) (Icc (-R) R) ∧
    gap (cadd (clip x (-R) R) (clip y (-R) R)) 0 =
      ∫ t in Icc (-R) R, len (cut x t ⊓ cut y (-t)) := by
  have h : -R ≤ R := neg_le_self hR
  obtain ⟨hi, he⟩ := gap_cadd_wedge (inCap_clip x h) (inCap_clip y h)
  have eq : (fun t => len (cut (clip x (-R) R) t ⊓ cut (clip y (-R) R) (-t)))
      =ᵐ[volume.restrict (Icc (-R) R)] (fun t => len (cut x t ⊓ cut y (-t))) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [cut_clip, ite_eq_right ht.1.not_ge, ite_eq_left ht.2.le,
      ite_eq_right (neg_lt_neg ht.2).not_ge, ite_eq_left (neg_le.mp ht.1.le)]
  exact ⟨hi.congr eq, he.trans (integral_congr_ae eq)⟩

lemma cap_cadd {X : Type u} [Flags X] {x y : X} {a b c d : ℝ}
    (hx : InCap a b x) (hy : InCap c d y) :
    InCap (a + c) (b + d) (cadd x y) := by
  constructor
  · simpa only [cadd_anchor, shift_anchor] using cadd_mono hx.1 hy.1
  · simpa only [cadd_anchor, shift_anchor] using cadd_mono hx.2 hy.2

lemma size_cadd_clip {X : Type u} [Flags X] {x y : X} {R : ℝ} (hR : 0 ≤ R)
    (he : len (clip x (-R) R) + len (clip y (-R) R) = 0) :
    size (cadd (clip x (-R) R) (clip y (-R) R)) ^ 2 ≤
      8 * R * ∫ t in Icc (-R) R, len (cut x t ⊓ cut y (-t)) := by
  refine (dist_sq_cap
    (cap_cadd (inCap_clip x (neg_le_self hR)) (inCap_clip y (neg_le_self hR)))
    ⟨anchor_nonpos (by linarith), anchor_nonneg (by linarith)⟩).trans_eq ?_
  rw [d1_eq_of_len_eq (by rw [len_cadd, he, len_zero]), (gap_cadd_clip x y hR).2]
  ring

lemma clip_opposite {X : Type u} [Flags X] {x y : X} {R : ℝ}
    (hop : cadd x y = 0) (hR : 0 ≤ R) :
    cadd (clip x (-R) R) (clip y (-R) R) = 0 := by
  obtain ⟨S, hS, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hS.scores
  have hb := hS.anchor_mem R
  have ha := hS.anchor_mem (-R)
  have cm {z : X} (hz : z ∈ S) : clip z (-R) R ∈ S := hS.sup_mem (hS.inf_mem hz hb) ha
  have ae {z : X} (hz : z ∈ S) :
      ∀ᵐ ω ∂μ, ω (clip z (-R) R) = max (min (ω z) R) (-R) := by
    filter_upwards [h.ae_inf hz hb, h.ae_sup (hS.inf_mem hz hb) ha, h.ae_anchor R,
      h.ae_anchor (-R)] with ω h1 h2 h3 h4
    rw [clip, h2, h1, h3, h4]
  refine score_eq_of_ae h hS (hS.flat.cadd_mem (cm hx) (cm hy)) hS.flat.zero_mem ?_
  filter_upwards [h.ae_zero, h.ae_cadd hx hy, h.ae_cadd (cm hx) (cm hy), ae hx, ae hy]
    with ω h0 hop' hc hx' hy'
  rw [hop, h0] at hop'
  rw [hc, h0, hx', hy', show ω y = -ω x by linarith]
  grind

end Conjectures.Bsd.ShaActivationLower.Wedge
end

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) OpenAI. Adapted from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2, ShaFiniteness/Activation.
Wedge Eligible Channels LedgeSize BlockCRT Eye Offset Pulse SceneSite Show
The fixed scene and grid use the local ShaAccessExact A04 derivation.
The gauge and bucket proofs use the ShaWearFixed and ShaInitialWear ports.
-/

noncomputable section
namespace Conjectures.Bsd.ShaActivationLower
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

local instance actDataNF2 {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance actDataGal2 {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal

open ShaWearFixed ShaWearFixed.Buckets
open ShaAvArenaV2.NSA

namespace BucketLaw
open NSA.GermKit ShelfModel FsRebuildFixed.OpExt Classical

private def dynApply (ab : Type × Type) (fx : D.{0} × D.{0}) : D.{0} :=
  if h : fx.1.type = (ab.1 → ab.2) ∧ fx.2.type = ab.1 then
    ⟨ab.2, (cast h.1 fx.1.val) (cast h.2 fx.2.val)⟩
  else fx.2

private def applyG (A B : G (Type)) (f x : G D.{0}) : G D.{0} :=
  G.map₂ dynApply (G.map₂ Prod.mk A B) (G.map₂ Prod.mk f x)

private theorem applyG_pay (j : ShelfModel.Stage) (α β : Sample → Type)
    (f : ∀ i, α i → β i) (x : ∀ i, α i) :
    applyG (g j α) (g j β) (pay j f) (pay j x) = pay j (fun i => f i (x i)) := by
  unfold applyG pay
  simp only [G.map₂_g]
  apply geq.mpr
  exact Eventually.of_forall fun i => by simp [dynApply]

private theorem apply_payload {A B : NSA.Obj.{0}} (f : Arr A B) (x : A) :
    payload (ieval f x) = applyG A.token B.token (payload f) (payload x) := by
  classical
  let pt := obj_pair_tok A B
  let j := pt.choose
  let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hA : A.token = g j α := pt.choose_spec.choose_spec.choose_spec.1
  have hB : B.token = g j β := pt.choose_spec.choose_spec.choose_spec.2
  have hF : (Arr A B).token = g j (fun i => α i → β i) := by
    rw [Arr, obj₂, NSA.Obj.token_ofToken, hA, hB]; rfl
  let pf := exists_pay ((tok_payload f).trans hF)
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let px := exists_pay ((tok_payload x).trans (hA.trans (g_reidx rf α).symm))
  let rx := px.choose
  let xv := px.choose_spec.choose
  let d := pay rx.stage (fun i => fv (rx i) (xv i))
  have hd : tok d = B.token := (tok_pay rx.stage _).trans (by
    change g rx.stage (fun i => β (rf (rx i))) = B.token
    rw [g_reidx rx (fun i => β (rf i)), g_reidx rf β, hB])
  change payload (fromPayload B d hd) = _
  have hα : g rx.stage (fun i => α (rf (rx i))) = A.token :=
    (g_reidx rx (fun i => α (rf i))).trans ((g_reidx rf α).trans hA.symm)
  have hβ : g rx.stage (fun i => β (rf (rx i))) = B.token :=
    (g_reidx rx (fun i => β (rf i))).trans ((g_reidx rf β).trans hB.symm)
  have hfv : pay rx.stage (fun i => fv (rx i)) = payload f :=
    (pay_reidx rx fv).trans pf.choose_spec.choose_spec
  have hxv : pay rx.stage xv = payload x := px.choose_spec.choose_spec
  have he : payload (fromPayload B d hd) = d :=
    congrArg Subtype.val (B.store.apply_symm_apply ⟨d, hd⟩)
  rw [he, ← hα, ← hβ, ← hfv, ← hxv, applyG_pay]

private def dynFin (n : ℕ) (v : D.{0}) : ℕ :=
  if h : v.type = Fin n then (cast h v.val).val else 0

private theorem fin_rep {n : Hy ℕ} (x : HFin n) :
    ∃ (j : ShelfModel.Stage) (m : Sample → ℕ) (v : ∀ i, Fin (m i)),
      g j m = germEquiv ℕ n ∧ pay j v = payload x ∧
      germ j (fun i => (v i).val) = hval x := by
  classical
  let s := g_surj ℕ (germEquiv ℕ n)
  let j := s.choose
  let ns := s.choose_spec.choose
  have htok : (HFin n).token = g j (fun i => Fin (ns i)) := by
    rw [HFin, NSA.Obj.token_ofToken, ← s.choose_spec.choose_spec]; rfl
  let px := exists_pay ((tok_payload x).trans htok)
  exact ⟨px.choose.stage, fun i => ns (px.choose i), px.choose_spec.choose,
    (g_reidx px.choose ns).trans s.choose_spec.choose_spec, px.choose_spec.choose_spec, rfl⟩

private theorem fin_decode {n : Hy ℕ} (x : HFin n) :
    germEquiv ℕ (hval x) = G.map₂ dynFin (germEquiv ℕ n) (payload x) := by
  obtain ⟨j,m,v,hm,hv,he⟩ := fin_rep x
  rw [← he, ← hm, ← hv, germEquiv_germ, pay, G.map₂_g]
  exact geq.mpr (Eventually.of_forall fun i => by simp [dynFin])

theorem hval_lt {n : Hy ℕ} (x : HFin n) : hval x < n := by
  obtain ⟨j,m,v,hm,_,he⟩ := fin_rep x
  have hn : germ j m = n := (germEquiv ℕ).injective ((germEquiv_germ ..).trans hm)
  rw [← he]
  exact lt_of_lt_of_eq ((hyPred₂_iff (· < ·)).mpr
    (Eventually.of_forall fun i => (v i).isLt)) hn

private theorem bucket_rep (N : ℕ) [NeZero N] (k : Hy ℕ) :
    ∃ (j : ShelfModel.Stage) (m : Sample → ℕ),
      g j m = germEquiv ℕ k ∧ pay j (fun i => bucketStd N (m i)) = payload (bucket N k) := by
  let s := support (germEquiv ℕ k)
  let kv := (support_le (d := germEquiv ℕ k) (j := s) le_rfl).choose
  have hk : GermKit.g s kv = germEquiv ℕ k :=
    (support_le (d := germEquiv ℕ k) (j := s) le_rfl).choose_spec
  have hH1 : (HFin k).token = GermKit.g s (fun m => Fin (kv m)) := by
    rw [HFin, NSA.Obj.token_ofToken, ← hk]; rfl
  have hH2 : (HFin (std N)).token = GermKit.g s (fun _ => Fin N) := by
    rw [HFin, NSA.Obj.token_ofToken]
    exact Subtype.ext rfl
  have hArr : (Arr (HFin k) (HFin (std N))).token =
      GermKit.g s (fun m => Fin (kv m) → Fin N) := by
    rw [Arr, obj₂, NSA.Obj.token_ofToken, hH1, hH2]; rfl
  let d := pay s (fun m => bucketStd N (kv m))
  exact ⟨s, kv, hk, (FsRebuildFixed.OpExt.payload_fromPayload (I := Arr (HFin k) (HFin (std N)))
    d ((tok_pay ..).trans hArr.symm)).symm⟩

theorem hval_bucket (N : ℕ) [NeZero N] {k : Hy ℕ} (x : HFin k) :
    hval (bucket N k x) = hyMap₂ (fun m i : ℕ => i * N / m) k (hval x) := by
  obtain ⟨j,m,hm,hf⟩ := bucket_rep N k
  have hA : (HFin k).token = g j (fun i => Fin (m i)) := by
    rw [HFin, NSA.Obj.token_ofToken, ← hm]; rfl
  obtain ⟨r,v,hv⟩ := exists_pay ((tok_payload x).trans hA)
  let n := fun i => m (r i)
  have h1 : g r.stage n = germEquiv ℕ k := (g_reidx r m).trans hm
  have h2 : g r.stage (fun _ => N) = germEquiv ℕ (std N) := by exact Subtype.ext rfl
  have h3 : pay r.stage (fun i => bucketStd N (n i)) = payload (bucket N k) :=
    (pay_reidx r (fun i => bucketStd N (m i))).trans hf
  have h4 : (HFin k).token = g r.stage (fun i => Fin (n i)) :=
    hA.trans (g_reidx r (fun i => Fin (m i))).symm
  have h5 : (HFin (std N)).token = g r.stage (fun _ => Fin N) := by
    rw [HFin, NSA.Obj.token_ofToken, ← h2]; rfl
  apply (germEquiv ℕ).injective
  change germEquiv ℕ (hval (ieval (bucket N k) x)) = _
  rw [fin_decode, apply_payload, hyMap₂, Equiv.apply_symm_apply, fin_decode,
    h4, h5, ← h1, ← h2, ← h3, ← hv, applyG_pay]
  simp only [pay, G.map₂_g]
  apply geq.mpr
  exact Eventually.of_forall fun i => by simp [dynFin, bucketStd, n]

end BucketLaw
namespace Budget

lemma core_actSlot (q : ℚ) : CoreStamp (actSlot q) :=
  ⟨rfl, by
    change Real.log (scale q * Real.exp 0.1 / scale q) = 1 / 10
    rw [mul_div_cancel_left₀ _ (scale_pos q).ne', Real.log_exp]
    norm_num⟩

lemma mark_diff_bound (u : ParamV) (N : ℕ) {x y : ℝ} (h : x ≤ y) :
    ((mark u N y).val : ℝ) - (mark u N x).val ≤ N * u.L * (y - x) + 1 := by
  have hL := pL_pos_V u
  set d := (N : ℝ) * u.L * (y - x)
  have hd : 0 ≤ d := mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have hh : (mark u N y).val ≤ (mark u N x).val + ⌈d⌉₊ := by
    unfold mark
    dsimp only
    rw [← min_add_add_right]
    refine min_le_min (by omega) ?_
    exact Nat.ceil_le.mpr (by
      push_cast
      linarith [Nat.le_ceil (N * u.L * x), Nat.le_ceil d])
  have hh' := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at hh'
  linarith [Nat.ceil_lt_add_one hd]

lemma large_mesh (u : ParamV) : (u.L * r0 + 1) * 2 ≤ u.P ^ (100 * Param.A) := by
  have hx : (1e30 : ℝ) ≤ u.X := pConst_le_X_V u (by norm_num)
  have h1 : (1 : ℝ) ≤ u.X := (pOne_lt_X u.base).le
  have hx2 : u.X ^ 2 ≤ u.P := by
    rw [pP_eq_bigP, bigP, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le h1
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) u.dim]
  refine le_trans ?_ (hx2.trans (le_self_pow₀ (by nlinarith) (by norm_num [Param.A])))
  have hl : u.L ≤ 100 * u.X := pL_le_X u.base
  unfold r0 C0
  nlinarith

section column

variable (u : ParamV) (q : ℚ) (N : ℕ) [NeZero N] (x : ℝ) (J n : ℕ)

def col (j : Fin J) : ℕ :=
  ⌈n * scale q * ((request u N x (bucketStd N J j)).val / (N : ℝ))⌉₊

lemma elim_thinner (i : Fin (N+1)) :
    (thinner q N i).elim 0 (fun s ↦ s.m n) =
      ⌈n * scale q * (i.val / (N : ℝ))⌉₊ := by
  unfold thinner
  split
  · simp [Stamp.m, thinSlot, mul_assoc]
  · rename_i h
    simp [show i.val = 0 by omega]

lemma col_mono : Monotone (col u q N x J n) := by
  intro i j hij
  unfold col
  apply Nat.ceil_mono
  have hr : request u N x (bucketStd N J i) ≤ request u N x (bucketStd N J j) :=
    monotone_mark _ _ (sub_le_sub_left
      (tilt_strictAnti.antitone (bucketStd_mono hij)) _)
  have := scale_pos q
  gcongr
  exact hr

lemma col_edge (hN : 4 ≤ N) (hx : -(4*C0) < x)
    (j : Fin J) (hj : J ≤ 2 * j.val) : col u q N x J n j = (actSlot q).m n := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hJ : (0 : ℝ) < J := by exact_mod_cast Fin.pos j
  have hr : -(r0 * j.val / (J : ℝ)) ≤ -(r0/2) := by
    have hj' : (J : ℝ) ≤ 2 * j.val := by exact_mod_cast hj
    rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num) hJ]
    unfold r0 C0
    linarith
  have hN'' : r0 / (N : ℝ) ≤ r0/4 :=
    div_le_div_of_nonneg_left (by unfold r0 C0; norm_num) (by norm_num) (by exact_mod_cast hN)
  have ht : 1 ≤ x - tilt N (bucketStd N J j) := by
    linarith [(bucketStd_tilt_bounds N j).2, show 4*C0 + 1 ≤ r0/4 by norm_num [C0, r0]]
  have hc : (request u N x (bucketStd N J j)).val = N := by
    unfold request mark
    refine min_eq_left ?_
    rw [← Nat.cast_le (α := ℝ)]
    refine le_trans ?_ (Nat.le_ceil _)
    rw [mul_assoc]
    exact le_mul_of_one_le_right hN'.le (one_le_mul_of_one_le_of_one_le (pConst_le_L u.base (by norm_num : (1:ℝ) ≤ 1e90)) ht)
  rw [col, hc, div_self hN'.ne', mul_one]
  rfl
lemma mark_diff_div (i j : Fin J) (h : i ≤ j) :
    (request u N x (bucketStd N J j)).val / (N : ℝ) -
      (request u N x (bucketStd N J i)).val / (N : ℝ) ≤
    u.L * r0 * (j.val - (i.val : ℝ)) / J + (u.L * r0 + 1) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hL := pL_pos_V u
  rw [← sub_div]
  unfold request
  calc
    _ ≤ (N * u.L *
        ((x - tilt N (bucketStd N J j)) - (x - tilt N (bucketStd N J i))) + 1) / N :=
      div_le_div_of_nonneg_right (mark_diff_bound _ _
        (sub_le_sub_left (tilt_strictAnti.antitone (bucketStd_mono h)) _)) hN.le
    _ ≤ (N * u.L * (r0 * (j.val - (i.val : ℝ)) / J + r0/N) + 1) / N := by
      refine div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ?_
        (by positivity)) le_rfl) hN.le
      rw [mul_sub, sub_div]
      linarith [(bucketStd_tilt_bounds N i).2, (bucketStd_tilt_bounds N j).1]
    _ = _ := by field_simp; ring

lemma col_ramp {α : ℝ} (hα : 0 < α) (hN : u.P ^ (100 * Param.A) ≤ (N : ℝ) * α)
    (hJ : n * (scale q * u.L ^ 2) ≤ (J : ℝ)) (hn : 2 ≤ n * scale q * α)
    (i j : Fin J) (h : i ≤ j) :
    (col u q N x J n j : ℝ) - col u q N x J n i ≤
      (j.val - (i.val : ℝ)) + α * (actSlot q).m n := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hJ' : (0 : ℝ) < J := by exact_mod_cast Fin.pos i
  have hs := scale_pos q
  have hji : 0 ≤ j.val - (i.val : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr h)
  have ha : n * scale q * (u.L * r0) / J ≤ 1 := by
    rw [div_le_one hJ']
    refine le_trans ?_ hJ
    rw [← mul_assoc (n : ℝ) _ (_ ^ 2)]
    exact mul_le_mul_of_nonneg_left (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (pConst_le_L u.base (by norm_num [r0, C0] : r0 ≤ 1e90)) (pL_pos_V u).le) (by positivity)
  have hb : (u.L * r0 + 1) / N ≤ α / 2 := by
    rw [div_le_div_iff₀ hN' (by norm_num), mul_comm α]
    exact le_trans (large_mesh u) hN
  have hr : n * scale q ≤ ((actSlot q).m n : ℝ) := Nat.le_ceil _
  let m (l : Fin J) := (request u N x (bucketStd N J l)).val / (N : ℝ)
  calc
    _ ≤ n * scale q * m j + 1 - n * scale q * m i :=
      sub_le_sub (Nat.ceil_lt_add_one (by positivity)).le (Nat.le_ceil _)
    _ = n * scale q * (m j - m i) + 1 := by ring
    _ ≤ n * scale q * (u.L * r0 * (j.val - (i.val : ℝ)) / J +
        (u.L * r0 + 1) / N) + 1 := by
      gcongr
      exact mark_diff_div _ _ _ _ _ _ h
    _ = (n * scale q * (u.L * r0) / J) * (j.val - (i.val : ℝ)) +
        n * scale q * ((u.L * r0 + 1) / N) + 1 := by ring
    _ ≤ 1 * (j.val - (i.val : ℝ)) + n * scale q * (α/2) + 1 := by gcongr
    _ ≤ _ := by linarith only [hn, mul_le_mul_of_nonneg_right hr hα.le]

end column

lemma padding (u : ParamV) (q : ℚ) (n J : ℕ) (hn : 2 ≤ n * scale q)
    (hJ : n * (scale q * u.L ^ 2) ≤ (J : ℝ)) :
    2 * (actSlot q).m n ≤ J := by
  have hs := scale_pos q
  have hr : ((actSlot q).m n : ℝ) < n * scale q + 1 :=
    Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * scale q by positivity)
  rw [← mul_assoc] at hJ
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left
    (show 4 ≤ u.L ^ 2 by
      nlinarith [show (2:ℝ) ≤ u.L from pConst_le_L u.base (by norm_num)]) (show 0 ≤ n * scale q by positivity)]

namespace Plan
variable {u : ParamV} {q : ℚ} {D : Script} (p : Plan u D q)
set_option maxRecDepth 4000 in
lemma mesh_large : u.P ^ (100 * Param.A) ≤ p.N :=
  p.fine.trans (mul_le_of_le_one_right (by positivity) (slack_le _))

private lemma mesh_inv (P : ℝ) (N e : ℕ) (h : 0 < P) (hN : P ^ e ≤ (N : ℝ)) :
    1 / (N : ℝ) ≤ 1 / P ^ e :=
  one_div_le_one_div_of_le (pow_pos h e) hN

set_option maxRecDepth 4000 in
lemma mesh_small : 1 / (p.N : ℝ) ≤ 1 / u.P ^ (100 * Param.A) :=
  mesh_inv u.P p.N (100 * Param.A) (pP_pos_V u) p.mesh_large

lemma large (D : Script) : Growth.Much (2 : Hy ℝ) 1 (hnatToReal D.n) :=
  D.fits.large

lemma ratio_bounds : 0 ≤ sts (hnatToReal p.g.J / hnatToReal D.n) ∧
    sts (hnatToReal p.g.J / hnatToReal D.n) ≤ 2 * (scale q * u.L ^ 2) := by
  have hn : 0 < hnatToReal D.n := zero_lt_one.trans (one_lt_n D)
  have hi : hnatToReal p.g.J / hnatToReal D.n ≤ std (2 * (scale q * u.L ^ 2)) := by
    rw [div_le_iff₀ hn, mul_comm]
    exact p.hi
  let R := {a : ℝ | EmbedStd.up a ≤ hnatToReal p.g.J / hnatToReal D.n}
  have h0 : 0 ∈ R := by
    change (0 : Hy ℝ) ≤ _
    exact div_nonneg (hnatToReal_nonneg _) hn.le
  have hmax (a : ℝ) (ha : a ∈ R) : a ≤ 2 * (scale q * u.L ^ 2) :=
    std_strictMono.le_iff_le.mp ((show std a ≤ _ from ha).trans hi)
  exact ⟨le_csSup (show BddAbove R from ⟨_, fun _ ha => hmax _ ha⟩) h0,
    csSup_le (show R.Nonempty from ⟨_,h0⟩) hmax⟩

lemma ramp_padding (x : ℝ) : 2 * Ramp.order (p.ramp x) ≤ p.g.J := by
  have hn := FsRebuildFixed.OpExt.std_le_of_much_one (large D) (2 / scale q)
  have hJ := p.lo
  obtain ⟨j, m, k, hm, hk⟩ := hy_pair_germ D.n p.g.J
  change hyPred₂ (· ≤ ·) (hyMap₂ (· * ·) (std (2 : ℕ))
      (hyMap (fun n : ℕ => (actSlot q).m n) D.n)) p.g.J
  rw [← hm, ← hk, ← germ_const j (2 : ℕ), hyMap_germ, hyMap₂_germ]
  unfold hnatToReal at hn hJ
  rw [← hm, ← germ_const j (2 / scale q), hyMap_germ] at hn
  change hyPred₂ (· ≤ ·) (hyMap₂ (· * ·) _ _) _ at hJ
  rw [← hm, ← hk, ← germ_const j (scale q * u.L ^ 2),
    hyMap_germ, hyMap_germ, hyMap₂_germ] at hJ
  refine (hyPred₂_iff (· ≤ ·)).mpr ?_
  filter_upwards [(hyPred₂_iff (· ≤ ·)).mp hn, (hyPred₂_iff (· ≤ ·)).mp hJ] with i hi hj
  exact padding u q (m i) (k i) ((div_le_iff₀ (scale_pos q)).mp hi) hj

lemma ticket_bound {C : ℝ} {f : Fee D → ℝ} (ho : GaugeOpening C D f)
    (he : ∀ x ∈ band, Ramp.Eligible (p.ramp x)) :
    p.ticket f ≤ 6 * C0 * (C * sts (hnatToReal p.g.J / hnatToReal D.n)) := by
  have ht : p.ticket f ≤ ∫ _ : ℝ in band, C * sts (hnatToReal p.g.J / hnatToReal D.n) := by
    refine setIntegral_mono_on (p.integrable _) (integrable_const _) measurableSet_Ioc ?_
    exact fun x hx => ho.ramp _ p.ok _ (he x hx)
  rw [setIntegral_const, smul_eq_mul] at ht
  have hv : volume.real band = 6*C0 := by rw [Real.volume_real_Ioc]; norm_num [C0]
  rwa [hv] at ht

lemma bill_bound {C : ℝ} {f : Fee D → ℝ}
    (hC : 1e30 * C ≤ u.L) (ho : GaugeOpening C D f)
    (he : ∀ x ∈ band, Ramp.Eligible (p.ramp x)) : p.bill f ≤ 1 := by
  have hq := scale_pos q
  have hl := pL_pos_V u
  have hC' : C ≤ u.L / 1e30 := by linarith
  rw [bill, div_le_one (by positivity)]
  refine le_trans (add_le_add (ho.ordinary (core_actSlot q)) (p.ticket_bound ho he)) ?_
  change C * scale q + _ ≤ _
  rcases p.ratio_bounds with ⟨h₁,h₂⟩
  refine le_trans (b := u.L/1e30 * scale q +
    6*C0 * ((u.L/1e30) * (2 * (scale q * u.L ^ 2)))) ?_ ?_
  · have h₃ := C0_pos
    exact add_le_add (mul_le_mul_of_nonneg_right hC' hq.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul hC' h₂ h₁ (by positivity)) (by positivity))
  · have h1 : 1 ≤ u.L := pConst_le_L u.base (by norm_num)
    have h3 : u.L ≤ u.L ^ 3 := le_self_pow₀ h1 (by decide)
    unfold C0
    linarith only [mul_le_mul_of_nonneg_left h3 hq.le,
      show 0 ≤ scale q * u.L ^ 3 by positivity]

open FsRebuildFixed.OpExt
private lemma four_nat (a b c d : Hy ℕ) :
    ∃ (j : ShelfModel.Stage) (w x y z : ShelfModel.Sample → ℕ),
      germ j w = a ∧ germ j x = b ∧ germ j y = c ∧ germ j z = d := by
  obtain ⟨j,w,x,hw,hx⟩ := hy_pair_germ a b
  obtain ⟨r,y,hy⟩ := germ_reidx_hy c j
  obtain ⟨t,z,hz⟩ := germ_reidx_hy d r.stage
  exact ⟨t.stage, fun i => w (r (t i)), fun i => x (r (t i)), fun i => y (t i), z,
    (germ_reidx (r.comp t) w).trans hw, (germ_reidx (r.comp t) x).trans hx,
    (germ_reidx t y).trans hy, hz⟩

private def cell (x : ℝ) (k i n : ℕ) : ℕ :=
  Ramp.thinOrder (p.ramp x) (i * p.N / k) n

private lemma cell_eq (x : ℝ) (k i n : ℕ) (hi : i < k) :
    p.cell x k i n = col u q p.N x k n ⟨i,hi⟩ := by
  have hb : i * p.N / k < (p.ramp x).N := (bucketStd p.N k ⟨i,hi⟩).isLt
  unfold cell Ramp.thinOrder
  rw [dif_pos hb]
  exact elim_thinner q p.N n (request u p.N x (bucketStd p.N k ⟨i,hi⟩))

private lemma l_eq (x : ℝ) (i : HFin p.g.J)
    {j : ShelfModel.Stage} {m k a : ShelfModel.Sample → ℕ}
    (hm : germ j m = D.n) (hk : germ j k = p.g.J) (ha : germ j a = hval i) :
    Ramp.l (p.ramp x) i = germ j (fun r => p.cell x (k r) (a r) (m r)) := by
  change hyMap₂ (Ramp.thinOrder (p.ramp x)) (hval (bucket p.N p.g.J i)) D.n = _
  rw [BucketLaw.hval_bucket, ← ha, ← hk, ← hm, hyMap₂_germ, hyMap₂_germ]
  rfl

private lemma order_eq (x : ℝ) {j : ShelfModel.Stage} {m : ShelfModel.Sample → ℕ}
    (hm : germ j m = D.n) : Ramp.order (p.ramp x) =
      germ j (fun i => (actSlot q).m (m i)) := by
  change hyMap (fun n => (actSlot q).m n) D.n = _
  rw [← hm, hyMap_germ]

private lemma bound_pair {x : ℝ} (i i' : HFin p.g.J) (h : hval i ≤ hval i') :
    Ramp.l (p.ramp x) i ≤ Ramp.l (p.ramp x) i' ∧
    hnatToReal (Ramp.l (p.ramp x) i') - hnatToReal (Ramp.l (p.ramp x) i) ≤
      hnatToReal (hval i') - hnatToReal (hval i) +
      std (slack D) * hnatToReal (Ramp.order (p.ramp x)) := by
  obtain ⟨j,m,k,a,b,hm,hk,ha,hb⟩ := four_nat D.n p.g.J (hval i) (hval i')
  have hai := BucketLaw.hval_lt i
  have hbi := BucketLaw.hval_lt i'
  rw [← ha, ← hk] at hai
  rw [← hb, ← hk] at hbi
  rw [← ha, ← hb] at h
  have hel := (hyPred₂_iff (· < ·)).mp hai
  have her := (hyPred₂_iff (· < ·)).mp hbi
  have hor := (hyPred₂_iff (· ≤ ·)).mp h
  rw [p.l_eq x i hm hk ha, p.l_eq x i' hm hk hb, p.order_eq x hm, ← ha, ← hb]
  constructor
  · apply (hyPred₂_iff (· ≤ ·)).mpr
    filter_upwards [hel,her,hor] with r hl hr he
    rw [p.cell_eq _ _ _ _ hl, p.cell_eq _ _ _ _ hr]
    exact col_mono _ _ _ _ _ _ (show (⟨a r,hl⟩ : Fin (k r)) ≤ ⟨b r,hr⟩ from he)
  · have hl := p.lo
    have hn := std_le_of_much_one (large D) (2 / (scale q * slack D))
    unfold hnatToReal at hl hn ⊢
    rw [← hm, ← hk, ← germ_const j (scale q * u.L ^ 2), hyMap_germ, hyMap_germ,
      germ_mul'] at hl
    rw [← hm, ← germ_const j (2 / (scale q * slack D)), hyMap_germ] at hn
    rw [← germ_const j (slack D)]
    simp only [hyMap_germ, germ_sub', germ_mul', germ_add']
    apply (hyPred₂_iff (· ≤ ·)).mpr
    filter_upwards [hel,her,hor,(hyPred₂_iff (· ≤ ·)).mp hl,
      (hyPred₂_iff (· ≤ ·)).mp hn] with r h1 h2 h3 h4 h5
    rw [p.cell_eq _ _ _ _ h1, p.cell_eq _ _ _ _ h2]
    have hh : 2 ≤ (m r : ℝ) * scale q * slack D := by
      rw [mul_assoc]
      exact (div_le_iff₀ (mul_pos (scale_pos q) (slack_pos D))).mp h5
    exact col_ramp u q p.N x (k r) (m r) (slack_pos D) p.fine h4 hh ⟨_,h1⟩ ⟨_,h2⟩ h3

lemma eligible {x : ℝ} (hx : -(4*C0) < x) : Ramp.Eligible (p.ramp x) := by
  refine ⟨core_actSlot q, p.ramp_padding x, p.dvd,
    fun {i i'} h => (p.bound_pair (x := x) i i' h).1, ?_,
    fun {i i'} h => (p.bound_pair (x := x) i i' h).2⟩
  intro i hi
  obtain ⟨j,m,k,a,_,hm,hk,ha,_⟩ := four_nat D.n p.g.J (hval i) (hval i)
  have hv := BucketLaw.hval_lt i
  rw [← ha, ← hk] at hv
  change hyPred₂ (· ≤ ·) p.g.J (hyMap₂ (· * ·) (std (2:ℕ)) (hval i)) at hi
  rw [← ha, ← hk, ← germ_const j (2:ℕ), hyMap₂_germ] at hi
  rw [p.l_eq x i hm hk ha, p.order_eq x hm]
  apply germ_eq.mpr
  filter_upwards [(hyPred₂_iff (· < ·)).mp hv, (hyPred₂_iff (· ≤ ·)).mp hi] with r hr he
  rw [p.cell_eq _ _ _ _ hr]
  have hN : 4 ≤ p.N := le_trans (by decide : 4 ≤ 64) (Nat.le_of_dvd (NeZero.pos _) p.many)
  exact col_edge u q p.N x (k r) (m r) hN hx ⟨_,hr⟩ he

lemma opening {C : ℝ} {f : Fee D → ℝ} (hC : 1e30 * C ≤ u.L)
    (ho : GaugeOpening C D f) : p.bill f ≤ 1 :=
  p.bill_bound hC ho fun _ hx => p.eligible hx.1

end Plan
end Budget

namespace Channels
open Stage Stage.Obj FsRebuildFixed.FSBase FsRebuildFixed.OpExt
variable {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)

lemma rat_proj (σ : D.Br) : scriptBopRat D (scriptProj D {σ}) := by
  intro τ
  rw [scriptProj_apply]
  split
  · exact rat_one
  · exact rat_zero

lemma rat_sum {ι : Type*} (s : Finset ι) {T : ι → D.Bop}
    (h : ∀ i, scriptBopRat D (T i)) : scriptBopRat D (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact scriptBopRat_zero D
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact fun σ => FsRebuildFixed.OpExt.Rat.add (h i σ) (ih σ)

lemma act_sum {ι : Type*} (s : Finset ι) {T : ι → D.Bop}
    (h : ∀ i, scriptBopRat D (T i)) :
    P.act (∑ i ∈ s, T i) = ∑ i ∈ s, P.act (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have hh := P.act_add (scriptBopRat_zero D) (scriptBopRat_zero D)
    rw [add_zero] at hh
    exact add_left_cancel (show P.act 0 + P.act 0 = P.act 0 + 0 by rw [← hh, add_zero])
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, P.act_add (h i) (rat_sum s h), ih]

lemma sum_pr : ∑ σ : D.Br, P.pr {σ} = 1 := by
  unfold BAction.pr
  rw [← act_sum P Finset.univ (rat_proj (D := D)), sum_scriptProj, P.act_one]
  rfl

lemma branch_le_imp_le {X Y : V.Cut} (h : ∀ σ, P.branch σ X ≤ Y) : X ≤ Y :=
  StageOrtho.le_of_map_le (sum_pr P) h

lemma act_map_le {X Y : V.Cut} {T : D.Bop} (hx : P.Split X) (ht : scriptBopRat D T)
    (h : ∀ σ, (P.vert (T σ)).map X ≤ Y) : (P.act T).map X ≤ Y := by
  refine branch_le_imp_le P fun σ => ?_
  rw [BAct.branch_act P σ (rat_proj σ) ht (fun _ => ht σ)]
  exact ((P.vert _).map_mono (hx σ)).trans (h σ)
end Channels

namespace Jets
lemma count_tail (j k N : ℕ) [NeZero N] :
    Nat.card {i : Fin j // ledgeBin N k i ≠ none} ≤ k := by
  have h (i : {i : Fin j // ledgeBin N k i ≠ none}) : j - i.val.val < k := by
    by_contra e
    exact i.property (by rw [ledgeBin, dite_eq_right e])
  refine le_trans (Nat.card_le_card_of_injective (fun i => (⟨_,h i⟩ : Fin k))
    (fun i i' e => Subtype.ext (Fin.ext ?_))) (Nat.card_fin k).le
  have : j - i.val.val = j - i'.val.val := Fin.mk.inj e
  omega

lemma tail_fraction (u : ParamV) (s : ℝ) (hs : 0 < s)
    (m j k N : ℕ) [NeZero N] (hm : 0 < m)
    (hj : (m : ℝ) * (s * u.L ^ 5) ≤ j) (hk : (k : ℝ) ≤ 2 * (m * (s * u.L ^ 2))) :
    (Nat.card {i : Fin j // ledgeBin N k i ≠ none} : ℝ) / j ≤ 2 / u.L ^ 3 := by
  have hl := pL_pos_V u
  have hj' : (0 : ℝ) < j := (show 0 < (m : ℝ) * (s * u.L ^ 5) by positivity).trans_le hj
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_tail j k N)) hj'.le)
  rw [div_le_div_iff₀ hj' (by positivity)]
  calc
    _ ≤ 2 * ((m:ℝ) * (s * u.L ^ 2)) * u.L ^ 3 :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = 2 * ((m:ℝ) * (s * u.L ^ 5)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hj (by norm_num)

lemma shelf_sq_bound (u : ParamV) {a : ℝ} (ha : a ≤ 2 / u.L ^ 3) :
    a * (2 * C0)^2 ≤ (1 / u.L)^2 := by
  have hl := pL_pos_V u
  refine le_trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) ?_
  field_simp
  exact pConst_le_L u.base (by norm_num [C0])

lemma shelf_weight_bound (N : ℕ) (w : Option (Fin N) → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * |ledge N i - (-C0)| ^ 2) ≤
      (∑ i, if i ≠ none then w i else 0) * (2*C0)^2 := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · have h := ledge_bounds N i
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith)) _) (hw i)
  · rename_i h
    rw [not_not.mp h, ledge]
    simp

end Jets

namespace Offset
open Stage Stage.Obj ShaOpsSweetspotV2 FsRebuildFixed.OpExtras
variable {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
  {N : ℕ} (b : Arr D.S (HFin (std N)))

def rack (i : Fin N) : Hom V V :=
  P.vert (opBlockExact b i)

lemma rack_sum : ∑ i, rack P b i = 1 := by
  let T (i : Fin N) := scriptLift D (opBlockExact b i)
  have ht : ∀ i, scriptBopRat D (T i) := fun i _ => rat_opBlockExact b i
  have hs : ∑ i, T i = 1 := by
    funext σ
    rw [Finset.sum_apply]
    exact sum_opBlockExact b
  change ∑ i, P.act (T i) = 1
  rw [← Channels.act_sum P Finset.univ ht, hs, P.act_one]
  rfl

lemma rack_projector (i : Fin N) : rack P b i * rack P b i = rack P b i := by
  let T := scriptLift D (opBlockExact b i)
  have ht : scriptBopRat D T := fun _ => rat_opBlockExact b i
  have he : T * T = T := by funext σ; exact opBlockExact_idem b i
  change (P.act T).comp (P.act T) = P.act T
  rw [← P.act_mul ht ht, he]

variable [C.Full]

def racks (s : Set (Fin N)) : V.Cut := ⨆ i ∈ s, (rack P b i).range

lemma racks_univ : racks P b Set.univ = ⊤ := by
  apply top_unique
  refine StageOrtho.le_of_map_le (rack_sum P b) fun i => ?_
  exact le_iSup₂_of_le i (Set.mem_univ _) le_rfl

lemma racks_mono : Monotone (racks P b) := by
  intro s t h
  exact iSup₂_le fun i hi => le_iSup₂_of_le i (h hi) le_rfl

def levels (t : ℝ) : V.Cut := racks P b {i | t ≤ tilt N i}

lemma levels_left (t : ℝ) : ∀ᶠ s in 𝓝[≤] t, levels P b s = levels P b t := by
  have he (i : Fin N) : ∀ᶠ s in 𝓝[≤] t, s ≤ tilt N i ↔ t ≤ tilt N i := by
    by_cases h : t ≤ tilt N i
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact iff_of_true (le_trans hs h) h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge h))] with s hs
      exact iff_of_false (not_le.mpr hs) h
  filter_upwards [eventually_all.mpr he] with s hs
  exact congrArg (racks P b) (Set.ext hs)

lemma levels_lo (t : ℝ) (h : t ≤ -r0) : levels P b t = ⊤ := by
  have he : {i | t ≤ tilt N i} = Set.univ :=
    Set.eq_univ_of_forall fun i => h.trans (tilt_large i).le
  rw [levels, he, racks_univ]

lemma levels_hi (t : ℝ) (h : 0 < t) : levels P b t = ⊥ := by
  have he : {i | t ≤ tilt N i} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i => not_le.mpr ((tilt_nonpos i).trans_lt h)
  simp [levels, he, racks]

variable [FlagTheory.{1}]
def offset : F V.Cut := assemble _ (levels P b)

lemma cut_offset (t : ℝ) : cut (offset P b) t = racks P b {i | t ≤ tilt N i} := by
  refine congrFun (PriceFixed.cut_assemble' (CutTheory.isFil_bounded (X := F V.Cut)
    (levels P b) ?_ ?_ _ _ (levels_lo P b) (levels_hi P b))) t
  · exact fun _ _ h => racks_mono P b fun _ hi => le_trans h hi
  · exact fun s => tendsto_const_nhds.congr' ((levels_left P b s).mono fun _ h => h.symm)

lemma simple_offset : Simple (offset P b) := by
  classical
  apply (Set.finite_range (racks P b)).subset
  rintro _ ⟨t,rfl⟩
  rw [cut_offset]
  exact Set.mem_range_self _

lemma cap_offset : InCap (-r0) 0 (offset P b) := by
  constructor
  · rw [PriceFixed.anchor_le_iff', cut_offset]
    exact levels_lo P b _ le_rfl
  · exact PriceFixed.le_anchor_iff'.mpr fun t h =>
      (cut_offset P b t).trans (levels_hi P b t h)
end Offset

section
open Stage Stage.Obj Function ShowCurtain FsRebuildFixed
abbrev ValidOp (D : Script) (A : D.Bop) (v : ShaAvImpossibleV1.FinPlace D.K) (H : Subgroup Gate) : Prop :=
  Branch.Valid A (VPlaceRep v.2) H
variable {D : Script} {W : WC (scriptWt D)} {s : Stamp}

structure Eye (P : Board D W s) where
  family : P.Bases
  v : ShaAvImpossibleV1.FinPlace D.K
  depth : ℝ
  precision : ℝ
  safe : Subgroup Gate
  depth_nn : 0 ≤ depth
  precision_nn : 0 ≤ precision
  power : (P.power v precision).Sends (family v) ((family v).down depth)
  sends {A : D.Bop} : ValidOp D A v safe → (P.hot v A).Sends (family v) (family v)

namespace Eye

variable {P : Board D W s}
variable (e : Eye P)

abbrev lat := e.family e.v
abbrev face := P.reset e.family
abbrev bar := e.lat.window (e.lat.down e.depth)
abbrev tail := e.lat.down e.depth
abbrev cls := e.lat.cls e.tail
abbrev trace (X : P.obj.Cut) : e.bar.Cut := (P.red e.v X).cut e.lat e.tail
abbrev Valid (A : D.Bop) := ValidOp D A e.v e.safe

open Classical in
/-- Image on the bar (junk when the lattice isn't preserved). -/
def see (A : D.Bop) : Stage.Obj.Hom e.bar e.bar :=
  if h : (P.hot e.v A).Sends e.lat e.lat then (P.hot e.v A).win h (h.down _) else 0

variable {A B : D.Bop}

theorem see_cls (h : e.Valid A) (x) :
    e.see A (e.cls x) = e.cls ⟨_,e.sends h x.2⟩ := by
  unfold see
  rw [dite_eq_left (show (P.hot e.v A).Sends e.lat e.lat from e.sends h)]
  exact Tower.Hom.win_cls ..

theorem ext_cls {f g : Stage.Obj.Hom e.bar e.bar}
    (h : ∀ x, f (e.cls x) = g (e.cls x)) : f = g := by
  apply Stage.Obj.Hom.ext
  intro y
  obtain ⟨x,rfl⟩ := e.lat.cls_surj e.tail y
  exact h x

variable [W.Sound]

theorem len_trace (X) : len (e.trace X) = e.depth * len X := by
  have h : (P.red e.v X).rank = len X := WC.Sound.rank_red (P.can 0) _ _
  change len ((P.red e.v X).cut e.lat (e.lat.down _)) = _
  rw [Tower.Sub.len_cut_down _ _ e.depth_nn, W.unit, one_mul, h, mul_comm]

theorem trace_top : e.trace ⊤ = ⊤ := by
  change (P.red e.v ⊤).cut _ _ = _
  have h : P.red e.v ⊤ = ⊤ := WC.Sound.red_top (P.can 0) _
  rw [h, Tower.Sub.cut_top]

omit [W.Sound] in
theorem trace_mono : Monotone e.trace :=
  fun _ _ h => Tower.Sub.cut_mono (P.red_mono e.v h) ..

theorem map_trace_le (a : e.Valid A) {X Y}
    (h : (P.act A).map X ≤ Y) :
    (e.see A).map (e.trace X) ≤ e.trace Y := by
  intro _ hz
  obtain ⟨t,ht,rfl⟩ := Hom.mem_map.mp hz
  obtain ⟨x,hx,rfl⟩ := Tower.Sub.mem_cut.mp ht
  exact Tower.Sub.mem_cut.mpr
    ⟨⟨_, e.sends a x.2⟩, WC.Sound.carries (P.sync a.rat 0 0 e.v) h hx, (e.see_cls a x).symm⟩

theorem map_trace (a : e.Valid A) (h : Function.Bijective (e.see A)) (X) :
    (e.see A).map (e.trace X) = e.trace ((P.act A).map X) := by
  have le := e.map_trace_le a (X := X) le_rfl
  refine eq_of_len_eq le ((len_mono le).antisymm ?_)
  rw [Hom.len_map_of_injective h.1, e.len_trace, e.len_trace]
  exact mul_le_mul_of_nonneg_left ((P.act A).len_map_le X) e.depth_nn

theorem len_range_le (a : e.Valid A) :
    len (e.see A).range ≤ e.depth * len (P.act A).range := by
  rw [← e.len_trace]
  apply len_mono
  have h := e.map_trace_le a (X := ⊤) le_rfl
  rwa [e.trace_top] at h
theorem see_mul (a : e.Valid A) (b : e.Valid B) :
    e.see (A*B) = e.see A * e.see B := by
  apply e.ext_cls
  intro x
  rw [e.see_cls (Branch.Valid.mul a b), Hom.mul_apply, e.see_cls b, e.see_cls a]
  apply congrArg e.cls
  apply Subtype.ext
  change P.hot e.v (A*B) x = _
  rw [board_hot_mul P e.v a.rat b.rat]
  rfl

theorem see_sub (a : e.Valid A) (b : e.Valid B) :
    e.see (A-B) = e.see A - e.see B := by
  apply e.ext_cls
  intro x
  rw [e.see_cls (Branch.Valid.sub a b), Hom.sub_apply, e.see_cls b, e.see_cls a, ← map_sub]
  apply congrArg e.cls
  apply Subtype.ext
  change P.hot e.v (A-B) x = _
  rw [board_hot_sub P e.v a.rat b.rat (Branch.Valid.sub a b).rat]
  rfl

theorem see_add (a : e.Valid A) (b : e.Valid B) :
    e.see (A+B) = e.see A + e.see B := by
  rw [← sub_eq_iff_eq_add, ← e.see_sub (Branch.Valid.add a b) b, add_sub_cancel_right]

@[simp] theorem see_one : e.see 1 = 1 := by
  apply e.ext_cls
  intro x
  rw [e.see_cls Branch.Valid.one, Hom.one_apply]
  apply congrArg e.cls
  apply Subtype.ext
  change P.hot e.v 1 x = _
  rw [board_hot_one P e.v]
  rfl

@[simp] theorem see_zero : e.see 0 = 0 := by simpa using e.see_sub Branch.Valid.one Branch.Valid.one

theorem see_sum {ι : Type*} (I : Finset ι) {f : ι → D.Bop}
    (h : ∀ i ∈ I, e.Valid (f i)) :
    e.see (∑ i ∈ I, f i) = ∑ i ∈ I, e.see (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      e.see_add h.1 (Branch.Valid.sum _ h.2), ih h.2]

theorem see_commute (a : e.Valid A) (b : e.Valid B) (h : Commute A B) :
    Commute (e.see A) (e.see B) := by
  unfold Commute SemiconjBy
  rw [← e.see_mul a b, ← e.see_mul b a, h.eq]

theorem see_eq_zero (a : e.Valid A) (h : Branch.DivAt A (VPlaceRep e.v.2) e.precision) :
    e.see A = 0 := by
  apply e.ext_cls
  intro x
  rw [e.see_cls a, Hom.zero_apply]
  apply (e.lat.cls_eq_zero ..).mpr
  let Q := scriptLift D (scriptPow D e.v.1 (-e.precision)) * A
  have b : e.Valid Q := Branch.Valid.scale a h
  have he : scriptLift D (scriptPow D e.v.1 e.precision) * Q = A := by
    unfold Q
    rw [← mul_assoc]
    have hh : scriptLift D (scriptPow D e.v.1 e.precision) *
        scriptLift D (scriptPow D e.v.1 (-e.precision)) = 1 := by
      funext σ
      change scriptPow D _ _ * scriptPow D _ _ = 1
      rw [← sc_pow_add, add_neg_cancel, sc_pow_zero]
    rw [hh, one_mul]
  have hr : scriptBopRat D (scriptLift D (scriptPow D e.v.1 e.precision)) :=
    fun _ => sc_rat_pow D _ _
  have H : P.hot e.v A = (P.power e.v e.precision).comp (P.hot e.v Q) := by
    rw [Board.power, ← board_hot_mul P e.v hr b.rat, he]
  change P.hot e.v A x ∈ e.tail
  rw [H]
  exact e.power (e.sends b x.prop)

theorem see_congr (a : e.Valid A) (b : e.Valid B)
    (h : Branch.DivAt (A-B) (VPlaceRep e.v.2) e.precision) :
    e.see A = e.see B := by
  rw [← sub_eq_zero, ← e.see_sub a b, e.see_eq_zero (Branch.Valid.sub a b) h]

end Eye
end

namespace Scene
open ShaAvArenaV2.Jets
variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : Scene d)
  (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

def label : Arr d.S (HFin (std N)) := arrComp (bucket N _) (Pas.hpGet w.probe)
def racks := Offset.racks c.P.toBAction (c.label w N)
def offset : c.Flag := Offset.offset c.P.toBAction (c.label w N)
lemma cut_offset (t : ℝ) : cut (c.offset w N) t = c.racks w N {i | t ≤ tilt N i} :=
  Offset.cut_offset _ _ _
lemma simple_offset : Simple (c.offset w N) := Offset.simple_offset _ _
lemma cap_offset : InCap (-r0) 0 (c.offset w N) := Offset.cap_offset _ _
end Scene

namespace Scene
variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : Scene d)
structure Pulse (Y : c.Flag) : Prop where
  size_sq : size Y ^ 2 ≤ scale c.q
  fixed (g : d.script.Br → Gate) (hg : ∀ σ, GateOn (g σ) (c.l.mark.bits : Set ℕ)) :
    routeFixed c.P.toBAction g Y = Y
  ortho {x : FoldedSqFull.State c.S.toFoldedSqFull} (hx : c.S.meter.Ch c.l.mark.bits x) :
    pair Y (c.showFlag x) = 0
  absorb (v : VPlace d.K d.arena.p) (a : d.script.Br → c.α → pΓ u) :
    let H := cadd Y (c.showFlag (c.marker v))
    dist (routeFixed c.P.toBAction (fun σ => c.l.shift (a σ ∘ c.tag v)) H) H ^ 2 ≤
      scale c.q / u.L ^ (0.2 : ℝ)

def ripple (w : FinEmb d.K d.arena.p) (a : d.script.Br → c.α → pΓ u) (σ : d.script.Br) : Gate :=
  c.l.shift (a σ ∘ c.key w σ)

abbrev site [ShaOpsExactSupportsFull.PriceTheoryExact] :=
  ModelFullExact.exactSite c.S d.arena.unram targetMenu
abbrev Tensor [ShaOpsExactSupportsFull.PriceTheoryExact] := TensorModel c.site
variable (x y : FoldedSqFull.State c.S.toFoldedSqFull)
lemma embed : Embed (actSlot c.q).width (realize c.S.toFoldedSqFull c.slot) :=
  embed_realize c.S.toFoldedSqFull c.slot

lemma cut_show (t) : cut (c.showFlag x) t = realize c.S.toFoldedSqFull c.slot (cut x t) :=
  push_cut (embed_toPush c.embed) x t

lemma size_show : size (c.showFlag x) = √((actSlot c.q).width) * size x := by
  apply (sq_eq_sq₀ (size_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by rw [actSlot_width_eq]; exact mul_nonneg (scale_pos _).le (by norm_num))]
  exact PriceFixed.embed_size_push_sq (X := FoldedSqFull.State c.S.toFoldedSqFull) (Y := c.Flag) c.embed x

lemma dist_sq_show : dist (c.showFlag x) (c.showFlag y) ^ 2 =
    (actSlot c.q).width * dist x y ^ 2 :=
  embed_dist_push_sq (X := FoldedSqFull.State c.S.toFoldedSqFull) (Y := c.Flag) c.embed x y

lemma len_show : len (c.showFlag x) = (actSlot c.q).width * len x :=
  PriceFixed.grade_len_push (X := FoldedSqFull.State c.S.toFoldedSqFull) (Y := c.Flag) c.embed.toGrade x

lemma pair_show : pair (c.showFlag x) (c.showFlag y) = (actSlot c.q).width * pair x y :=
  embed_pair_push (X := FoldedSqFull.State c.S.toFoldedSqFull) (Y := c.Flag) c.embed x y
lemma show_zero : c.showFlag 0 = 0 := PriceFixed.push_zero' (X := FoldedSqFull.State c.S.toFoldedSqFull) (Y := c.Flag) (embed_toPush c.embed)

lemma show_shift (r) : c.showFlag (shift x r) = shift (c.showFlag x) r :=
  PriceFixed.push_shift' (X := FoldedSqFull.State c.S.toFoldedSqFull) (Y := c.Flag) (embed_toPush c.embed) x r

lemma show_dil (r) : c.showFlag (dil r x) = dil r (c.showFlag x) :=
  PriceFixed.push_dil' (X := FoldedSqFull.State c.S.toFoldedSqFull) (Y := c.Flag) (embed_toPush c.embed) r x

open scoped unitInterval

lemma dist_show : dist (c.showFlag x) (c.showFlag y) =
    √((actSlot c.q).width) * dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
  rw [mul_pow, Real.sq_sqrt c.embed.nonneg]
  exact c.dist_sq_show x y

lemma show_chord (t : I) :
    c.showFlag (chord x y t) = chord (c.showFlag x) (c.showFlag y) t := by
  apply eq_chord
  · rw [c.dist_show, dist_chord_left, c.dist_show]
    exact le_of_eq (mul_left_comm ..)
  · rw [c.dist_show, dist_chord_right, c.dist_show]
    exact le_of_eq (mul_left_comm ..)

lemma show_cadd : c.showFlag (cadd x y) = cadd (c.showFlag x) (c.showFlag y) := by
  rw [cadd, cadd, c.show_dil, halfChord, halfChord, c.show_chord]

end Scene

end Conjectures.Bsd.ShaActivationLower
