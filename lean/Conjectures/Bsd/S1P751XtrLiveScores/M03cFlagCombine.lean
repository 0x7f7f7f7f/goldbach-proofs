import Conjectures.Bsd.S1P751XtrLiveScores.M03bFrameMetric

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Grain enumeration, ceil/above, Flag span/combine/add/rescore/scale/seg/mid/clamp/clip/zfloor,
   and StepCuts constructor. -/

noncomputable section

namespace Conjectures.Bsd.S1P751XtrLiveScores_aux

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.ErXtrClean.XTR
open Conjectures.Bsd.ErXtrClean.XTR.Player
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift
open Filter GermKit W2 ScaleExt
open W1 (Scale)
open W2.HX (Obs Knobs Sig)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps
open scoped Classical

namespace FlagCombine

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem base_reidx_ev {j : Stage} (r : Reidx j) {P : Sample → Prop}
    (h : ∀ᶠ k in base j, P k) : ∀ᶠ k in base r.stage, P (r k) := by
  change ∀ᶠ w in full, P (r (trim r.stage w))
  filter_upwards [h, r.eqv] with w hw he
  change r (trim r.stage w) = trim j w at he
  rw [he]; exact hw

private theorem truth_le_real (a b : Hy ℝ) :
    Truth (hyMap₂ (fun x y : ℝ => x ≤ y) a b) ↔ a ≤ b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  rw [hyMap₂_germ]
  have htr : Truth (germ j (fun k => fa k ≤ fb k)) ↔ ∀ᶠ k in base j, fa k ≤ fb k := by
    have h1 : Truth (germ j (fun k => fa k ≤ fb k)) ↔
        germ j (fun k => fa k ≤ fb k) = germ j (fun _ => True) := by
      unfold Truth; rw [germ_const j True]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext h),
        fun h => congrArg Subtype.val (congrArg (germEquiv Prop) h)⟩
    rw [h1, germ_eq]
    exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [htr]
  exact (hyPred₂_iff (· ≤ ·)).symm

private theorem patch_le {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}
    {P : Probe} {a b : P → Hy ℝ} (ha : IsInternal (A := P.obj) (B := fixed ℝ) a)
    (hb : IsInternal (A := P.obj) (B := fixed ℝ) b)
    {u v : P → V.Sub}
    (hu : C.zoneSpace.plot (I := P) (fun p => Law.code (u p).zone))
    (hv : C.zoneSpace.plot (I := P) (fun p => Law.code (v p).zone)) :
    C.zoneSpace.plot (I := P) (fun p => Law.code (if a p ≤ b p then u p else v p).zone) := by
  obtain ⟨q, hq⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x ≤ y) ha hb
  refine C.zoneSpace.patch q hu hv ?_ ?_
  · intro p hp
    have hle : a p ≤ b p := (truth_le_real (a p) (b p)).mp (by rwa [← congrFun hq p] at hp)
    rw [ite_eq_left hle]
  · intro p hp
    have hnle : ¬ a p ≤ b p := mt (truth_le_real (a p) (b p)).mpr (by rwa [← congrFun hq p] at hp)
    rw [ite_eq_right hnle]

/-! ## 1. Grain enumeration (`grainIdx`, `grainWeight`), `grainCeil`, `grainAbove`, `flagAfter` -/

section GrainExtra
variable {G : Scale}

/-- Internal index object `HFin (HFinset.card s.points)` enumerating a grain `s`. -/
abbrev grainIdx (s : W3.Grain G) : Obj.{0} := HFin (HFinset.card s.points)

theorem grainIdx_small (s : W3.Grain G) : G.Small (grainIdx s) :=
  ⟨(finite_fin _).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact s.light.1⟩

private theorem grain_card_pos_rep (s : W3.Grain G) :
    ∃ (j : Stage) (xs : Sample → Finset ℝ),
      payload s.points = pay j xs ∧
      (∀ k, (xs k).Nonempty) ∧
      HFinset.card s.points = germ j (fun k => (xs k).card) := by
  obtain ⟨x, hx⟩ := s.nonempty
  obtain ⟨j0, xs0, hxs0⟩ := exists_pay ((tok_payload s.points).trans (finsetTok (fixedTok ℝ Stage.first)))
  obtain ⟨r, ys, hys⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ j0.stage))
  have hm := (memPay (x := (show fixed ℝ from x)) hys.symm (payAt hxs0.symm r)).mp hx
  let xs : Sample → Finset ℝ := fun k => if (xs0 (r k)).Nonempty then xs0 (r k) else {ys k}
  have hne : ∀ k, (xs k).Nonempty := fun k => by
    dsimp only [xs]; split_ifs with h
    · exact h
    · exact Finset.singleton_nonempty (ys k)
  have hpay : payload s.points = pay r.stage xs := by
    refine (payAt hxs0.symm r).trans ?_
    apply pay_eq.mpr
    exact hm.mono fun k hk => by dsimp only [xs]; rw [ite_eq_left ⟨ys k, hk⟩]
  exact ⟨r.stage, xs, hpay, hne, cardPay (fixedTok ℝ r.stage) hpay⟩

theorem grainIdx_nonempty (s : W3.Grain G) : Nonempty (grainIdx s) := by
  obtain ⟨j, xs, _, hne, hcard⟩ := grain_card_pos_rep s
  have htok : (grainIdx s).token = g j (fun k => Fin (xs k).card) := fin_token hcard
  exact ⟨pack htok (fun k => ⟨0, Finset.card_pos.mpr (hne k)⟩)⟩

/-- Sorted enumeration arrow `grainIdx s ⟶ fixed ℝ` of `s.points`. -/
def grainWeightArr (s : W3.Grain G) : Arr (grainIdx s) (fixed ℝ) := by
  let hrep := grain_card_pos_rep s
  let j := hrep.choose
  let xs := hrep.choose_spec.choose
  have hcard : HFinset.card s.points = germ j (fun k => (xs k).card) :=
    hrep.choose_spec.choose_spec.2.2
  exact pack (arrTok (fin_token hcard) (fixedTok ℝ j))
    (fun k i => ((xs k).orderIsoOfFin rfl i : ℝ))

def grainWeight (s : W3.Grain G) (i : grainIdx s) : Hy ℝ :=
  ieval (grainWeightArr s) i

theorem grainWeight_internal (s : W3.Grain G) :
    IsInternal (A := grainIdx s) (B := fixed ℝ) (grainWeight s) :=
  ⟨grainWeightArr s, rfl⟩

theorem grainWeight_mem (s : W3.Grain G) (i : grainIdx s) :
    HFinset.mem (grainWeight s i) s.points := by
  let hrep := grain_card_pos_rep s
  let j := hrep.choose
  let xs := hrep.choose_spec.choose
  have hpay : payload s.points = pay j xs := hrep.choose_spec.choose_spec.1
  have hcard : HFinset.card s.points = germ j (fun k => (xs k).card) :=
    hrep.choose_spec.choose_spec.2.2
  obtain ⟨r, is, his⟩ := exists_pay ((tok_payload i).trans (fin_token hcard))
  have hgw_pay : payload (grainWeightArr s) = pay j (fun k t => ((xs k).orderIsoOfFin rfl t : ℝ)) := by
    unfold grainWeightArr; exact payPack _ _
  have hev := evalPay (fixedTok ℝ r.stage) (payAt hgw_pay r) his.symm
  rw [grainWeight, memPay (x := (ieval (grainWeightArr s) i : fixed ℝ)) hev (payAt hpay r)]
  exact Eventually.of_forall fun k => ((xs (r k)).orderIsoOfFin rfl (is k)).property

theorem grainWeight_mod (s : W3.Grain G) (i : grainIdx s) : G.Mod (grainWeight s i) :=
  s.mod (grainWeight_mem s i)

theorem exists_grainWeight_eq (s : W3.Grain G) {a : Hy ℝ} (ha : HFinset.mem a s.points) :
    ∃ i : grainIdx s, grainWeight s i = a := by
  let hrep := grain_card_pos_rep s
  let j := hrep.choose
  let xs := hrep.choose_spec.choose
  have hpay : payload s.points = pay j xs := hrep.choose_spec.choose_spec.1
  have hne : ∀ k, (xs k).Nonempty := hrep.choose_spec.choose_spec.2.1
  have hcard : HFinset.card s.points = germ j (fun k => (xs k).card) :=
    hrep.choose_spec.choose_spec.2.2
  obtain ⟨r, as, has⟩ := exists_pay ((tok_payload (I := fixed ℝ) a).trans (fixedTok ℝ j))
  have hm := (memPay (x := (a : fixed ℝ)) has.symm (payAt hpay r)).mp ha
  let idx : ∀ k, Fin (xs (r k)).card := fun k =>
    if h : as k ∈ xs (r k) then ((xs (r k)).orderIsoOfFin rfl).symm ⟨as k, h⟩
    else ⟨0, Finset.card_pos.mpr (hne (r k))⟩
  let i : grainIdx s := pack (atStage (fin_token hcard) r) idx
  refine ⟨i, ?_⟩
  have hgw_pay : payload (grainWeightArr s) = pay j (fun k t => ((xs k).orderIsoOfFin rfl t : ℝ)) := by
    unfold grainWeightArr; exact payPack _ _
  have hi_pay : payload i = pay r.stage idx := payPack _ _
  have hev := fixedPay (evalPay (fixedTok ℝ r.stage) (payAt hgw_pay r) hi_pay)
  have ha_eq : a = germ r.stage as := fixedPay (x := (a : fixed ℝ)) has.symm
  change ieval (grainWeightArr s) i = a
  rw [hev, ha_eq]
  apply germ_eq.mpr
  exact hm.mono fun k hk => by
    dsimp only [idx]
    rw [dite_eq_left hk]
    exact congrArg Subtype.val (((xs (r k)).orderIsoOfFin rfl).apply_symm_apply ⟨as k, hk⟩)

/-- Smallest point of `s` that is `≥ t` (or `grainHi s` if `t > grainHi s`). -/
def grainCeil (s : W3.Grain G) (t : Hy ℝ) : Hy ℝ := by
  let hrep := grain_card_pos_rep s
  let j := hrep.choose
  let xs := hrep.choose_spec.choose
  let hne := hrep.choose_spec.choose_spec.2.1
  let ht := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ j))
  let r := ht.choose
  let ts := ht.choose_spec.choose
  exact germ r.stage fun k =>
    let z := (xs (r k)).filter (fun x => ts k ≤ x)
    if h : z.Nonempty then z.min' h else (xs (r k)).max' (hne (r k))

theorem grainCeil_spec (s : W3.Grain G) {t : Hy ℝ} (ht : t ≤ grainHi s) :
    HFinset.mem (grainCeil s t) s.points ∧
    t ≤ grainCeil s t ∧
    (∀ a : Hy ℝ, HFinset.mem a s.points → t ≤ a → grainCeil s t ≤ a) := by
  let hrep := grain_card_pos_rep s
  let j := hrep.choose
  let xs := hrep.choose_spec.choose
  have hpay : payload s.points = pay j xs := hrep.choose_spec.choose_spec.1
  have hne : ∀ k, (xs k).Nonempty := hrep.choose_spec.choose_spec.2.1
  let ht0 := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ j))
  let r := ht0.choose
  let ts := ht0.choose_spec.choose
  have hts : t = germ r.stage ts := fixedPay (x := (t : fixed ℝ)) ht0.choose_spec.choose_spec.symm
  have hhi_mem : HFinset.mem (grainHi s) s.points := grainHi_mem s
  obtain ⟨q, hs, hhs⟩ := exists_pay ((tok_payload (I := fixed ℝ) (grainHi s)).trans (fixedTok ℝ r.stage))
  have hhi_eq : grainHi s = germ q.stage hs := fixedPay (x := (grainHi s : fixed ℝ)) hhs.symm
  have hhm := (memPay (x := (show fixed ℝ from grainHi s)) hhs.symm (payAt (payAt hpay r) q)).mp hhi_mem
  have htle : ∀ᶠ k in base q.stage, ts (q k) ≤ hs k := by
    rw [reindexGerm hts q, hhi_eq] at ht
    exact (hyPred₂_iff (· ≤ ·)).mp ht
  have hcf : grainCeil s t = germ q.stage (fun k =>
      let z := (xs (r (q k))).filter (fun x => ts (q k) ≤ x)
      if h : z.Nonempty then z.min' h else (xs (r (q k))).max' (hne (r (q k)))) :=
    reindexGerm rfl q
  refine ⟨?_, ?_, ?_⟩
  · rw [memPay (x := (show fixed ℝ from grainCeil s t)) (payFixed _ hcf) (payAt (payAt hpay r) q)]
    exact Eventually.of_forall fun k => by
      dsimp only
      split_ifs with h
      · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
      · exact Finset.max'_mem _ (hne (r (q k)))
  · rw [hcf, reindexGerm hts q]
    refine (hyPred₂_iff (· ≤ ·)).mpr ?_
    filter_upwards [hhm, htle] with k hmk htk
    have hne' : ((xs (r (q k))).filter (fun x => ts (q k) ≤ x)).Nonempty :=
      ⟨hs k, Finset.mem_filter.mpr ⟨hmk, htk⟩⟩
    rw [dite_eq_left hne']
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne')).2
  · intro a ha hta
    obtain ⟨u, as, has⟩ := exists_pay ((tok_payload (I := fixed ℝ) a).trans (fixedTok ℝ q.stage))
    have ha_eq : a = germ u.stage as := fixedPay (x := (a : fixed ℝ)) has.symm
    have ham := (memPay (x := (show fixed ℝ from a)) has.symm (payAt (payAt (payAt hpay r) q) u)).mp ha
    have htau : ∀ᶠ k in base u.stage, ts (q (u k)) ≤ as k := by
      rw [reindexGerm (reindexGerm hts q) u, ha_eq] at hta
      exact (hyPred₂_iff (· ≤ ·)).mp hta
    rw [reindexGerm hcf u, ha_eq]
    refine (hyPred₂_iff (· ≤ ·)).mpr ?_
    filter_upwards [ham, htau] with k hmk htk
    have hne' : ((xs (r (q (u k)))).filter (fun x => ts (q (u k)) ≤ x)).Nonempty :=
      ⟨as k, Finset.mem_filter.mpr ⟨hmk, htk⟩⟩
    rw [dite_eq_left hne']
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hmk, htk⟩)

/-- Smallest point of `s` strictly greater than `t` (or `t + 1` if none). -/
def grainAbove (s : W3.Grain G) (t : Hy ℝ) : Hy ℝ := by
  let hrep := grain_card_pos_rep s
  let j := hrep.choose
  let xs := hrep.choose_spec.choose
  let ht := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ j))
  let r := ht.choose
  let ts := ht.choose_spec.choose
  exact germ r.stage fun k =>
    let z := (xs (r k)).filter (fun x => ts k < x)
    if h : z.Nonempty then z.min' h else ts k + 1

theorem grainAbove_spec (s : W3.Grain G) (t : Hy ℝ) :
    t < grainAbove s t ∧
    ∀ a : Hy ℝ, HFinset.mem a s.points → t < a → grainAbove s t ≤ a := by
  let hrep := grain_card_pos_rep s
  let j := hrep.choose
  let xs := hrep.choose_spec.choose
  have hpay : payload s.points = pay j xs := hrep.choose_spec.choose_spec.1
  let ht0 := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ j))
  let r := ht0.choose
  let ts := ht0.choose_spec.choose
  have hts : t = germ r.stage ts := fixedPay (x := (t : fixed ℝ)) ht0.choose_spec.choose_spec.symm
  have hab0 : grainAbove s t = germ r.stage (fun k =>
      let z := (xs (r k)).filter (fun x => ts k < x)
      if h : z.Nonempty then z.min' h else ts k + 1) := rfl
  constructor
  · rw [hab0, hts]
    refine (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun k => ?_)
    dsimp only
    split_ifs with h
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    · exact lt_add_one (ts k)
  · intro a ha hta
    obtain ⟨q, as, has⟩ := exists_pay ((tok_payload (I := fixed ℝ) a).trans (fixedTok ℝ r.stage))
    have ha_eq : a = germ q.stage as := fixedPay (x := (a : fixed ℝ)) has.symm
    have ham := (memPay (x := (show fixed ℝ from a)) has.symm (payAt (payAt hpay r) q)).mp ha
    have htq : ∀ᶠ k in base q.stage, ts (q k) < as k := by
      rw [reindexGerm hts q, ha_eq] at hta
      exact (hyPred₂_iff (· < ·)).mp hta
    have hab : grainAbove s t = germ q.stage (fun k =>
        let z := (xs (r (q k))).filter (fun x => ts (q k) < x)
        if h : z.Nonempty then z.min' h else ts (q k) + 1) := reindexGerm rfl q
    rw [hab, ha_eq]
    refine (hyPred₂_iff (· ≤ ·)).mpr ?_
    filter_upwards [ham, htq] with k hmk htk
    have hne' : ((xs (r (q k))).filter (fun x => ts (q k) < x)).Nonempty :=
      ⟨as k, Finset.mem_filter.mpr ⟨hmk, htk⟩⟩
    rw [dite_eq_left hne']
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hmk, htk⟩)

theorem grainAbove_internal (s : W3.Grain G) :
    IsInternal (A := fixed ℝ) (B := fixed ℝ) (grainAbove s) := by
  let hrep := grain_card_pos_rep s
  let j := hrep.choose
  let xs := hrep.choose_spec.choose
  let f : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ j) (fixedTok ℝ j))
    (fun k r =>
      let z := (xs k).filter (fun x => r < x)
      if h : z.Nonempty then z.min' h else r + 1)
  have hf_pay : payload f = pay j (fun k r =>
      let z := (xs k).filter (fun x => r < x)
      if h : z.Nonempty then z.min' h else r + 1) := payPack _ _
  refine ⟨f, funext fun t => ?_⟩
  let ht0 := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ j))
  let r := ht0.choose
  exact (fixedPay (evalPay (fixedTok ℝ r.stage) (payAt hf_pay r) ht0.choose_spec.choose_spec.symm)).symm

theorem grained_ceil {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} {X : Flag V} {s : W3.Grain G}
    (hx : Grained X.cut s) {t : Hy ℝ} (ht : t ≤ grainHi s) :
    X.cut (grainCeil s t) = X.cut t := by
  obtain ⟨_, hle, hmin⟩ := grainCeil_spec s ht
  exact le_antisymm (X.antitone hle) (hx.le fun a ha hta => hmin a ha hta)

/-- Strict upper cut `flagAfter X t = X.cut (grainAbove s t)`. -/
def flagAfter {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} (X : Flag V) (t : Hy ℝ) : V.Sub :=
  X.cut (grainAbove X.support.choose t)

theorem flagAfter_is_cut {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} (X : Flag V) (t : Hy ℝ) :
    ∃ a, t < a ∧ flagAfter X t = X.cut a :=
  ⟨_, (grainAbove_spec _ t).1, rfl⟩

theorem grained_le_cut_above {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} {X : Flag V} {s : W3.Grain G}
    (hx : Grained X.cut s) {t a : Hy ℝ} (h : t < a) :
    X.cut a ≤ X.cut (grainAbove s t) :=
  hx.le fun b hb hl => (grainAbove_spec s t).2 b hb (h.trans_le hl)

theorem le_flagAfter {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} {X : Flag V} {t a : Hy ℝ}
    (h : t < a) : X.cut a ≤ flagAfter X t :=
  grained_le_cut_above X.support.choose_spec h

theorem flagAfter_le {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} {X : Flag V} {t : Hy ℝ} {u : V.Sub} :
    flagAfter X t ≤ u ↔ ∀ a, t < a → X.cut a ≤ u :=
  ⟨fun k _ h => (le_flagAfter h).trans k, fun k => k _ (grainAbove_spec _ t).1⟩

theorem flagAfter_le_cut {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} (X : Flag V) (t : Hy ℝ) :
    flagAfter X t ≤ X.cut t :=
  flagAfter_le.mpr fun _ h => X.antitone h.le

theorem grained_flagAfter {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj} {X : Flag V} {s : W3.Grain G}
    (hx : Grained X.cut s) (t : Hy ℝ) :
    flagAfter X t = X.cut (grainAbove s t) :=
  le_antisymm (flagAfter_le.mpr fun _ h => grained_le_cut_above hx h)
    (le_flagAfter (grainAbove_spec s t).1)

end GrainExtra

/-! ## 2. `flagSpan` and `flagCombine` -/

section SpanCombine
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}

/-- Image of a small nonempty internal map `w : I → fixed ℝ` as a `Grain G`. -/
def grainImage {I : Obj.{0}} (sm : G.Small I) [ne : Nonempty I]
    {w : I → Hy ℝ} (hw : IsInternal (A := I) (B := fixed ℝ) w) (mw : ∀ i, G.Mod (w i)) :
    W3.Grain G := by
  let a := obj_single_tok I
  let j0 := a.choose
  let α := a.choose_spec.choose
  have hI : I.token = g j0 α := a.choose_spec.choose_spec
  let u := hw.choose
  have hu : w = ieval u := hw.choose_spec
  let t1 := exists_pay ((tok_payload u).trans (arrTok hI (fixedTok ℝ j0)))
  let r := t1.choose
  let ws := t1.choose_spec.choose
  have hws : payload u = pay r.stage ws := t1.choose_spec.choose_spec.symm
  let hIr := atStage hI r
  let pts : HFinset (fixed ℝ) := pack (finsetTok (fixedTok ℝ r.stage))
    (fun k =>
      if h : Finite (α (r k)) then
        letI := Fintype.ofFinite (α (r k))
        Finset.univ.image (ws k)
      else ∅)
  have hpts : payload pts = pay r.stage (fun k =>
      if h : Finite (α (r k)) then
        letI := Fintype.ofFinite (α (r k))
        Finset.univ.image (ws k)
      else ∅) := payPack _ _
  have hfin : ∀ᶠ k in base r.stage, Finite (α (r k)) := (finiteAt hIr).mp sm.1
  have hmem : ∀ y : Hy ℝ, HFinset.mem y pts ↔ ∃ i : I, w i = y := by
    intro y
    constructor
    · intro hy
      obtain ⟨q, ys, hys⟩ := exists_pay ((tok_payload (I := fixed ℝ) y).trans (fixedTok ℝ r.stage))
      have hm := (memPay (x := (y : fixed ℝ)) hys.symm (payAt hpts q)).mp hy
      have hfq : ∀ᶠ k in base q.stage, Finite (α (r (q k))) :=
        (finiteAt (atStage hIr q)).mp sm.1
      obtain ⟨i0⟩ := ne
      obtain ⟨q', i0s, _⟩ := exists_pay ((tok_payload i0).trans (atStage hIr q))
      have hq' := atStage (atStage hIr q) q'
      let is : ∀ k, α (r (q (q' k))) := fun k =>
        if h : ∃ a : α (r (q (q' k))), ws (q (q' k)) a = ys (q' k) then h.choose else i0s k
      let i_pack : I := pack hq' is
      have hi_pay : payload i_pack = pay q'.stage is := payPack hq' is
      refine ⟨i_pack, ?_⟩
      rw [hu]
      have hev := fixedPay (evalPay (fixedTok ℝ q'.stage)
        (payAt (payAt hws q) q') hi_pay)
      have hy_eq : y = germ q'.stage (fun k => ys (q' k)) :=
        reindexGerm (fixedPay (x := (y : fixed ℝ)) hys.symm) q'
      rw [hev, hy_eq]
      apply germ_eq.mpr
      have hm' := base_reidx_ev q' hm
      have hfq' := base_reidx_ev q' hfq
      filter_upwards [hm', hfq'] with k hmk hfk
      rw [dite_eq_left hfk] at hmk
      obtain ⟨a0, _, ha0⟩ := Finset.mem_image.mp hmk
      dsimp only [is]
      rw [dite_eq_left ⟨a0, ha0⟩]
      exact (Exists.choose_spec (⟨a0, ha0⟩ : ∃ a, ws (q (q' k)) a = ys (q' k)))
    · rintro ⟨i, rfl⟩
      obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hIr)
      have hev := evalPay (fixedTok ℝ q.stage) (payAt hws q) his.symm
      rw [hu, memPay (x := (ieval u i : fixed ℝ)) hev (payAt hpts q)]
      have hfq : ∀ᶠ k in base q.stage, Finite (α (r (q k))) :=
        (finiteAt (atStage hIr q)).mp sm.1
      filter_upwards [hfq] with k hfk
      rw [dite_eq_left hfk]
      let _ := Fintype.ofFinite (α (r (q k)))
      exact Finset.mem_image.mpr ⟨is k, Finset.mem_univ _, rfl⟩
  have hlight : Light G pts := by
    refine ⟨?_⟩
    have hcard_le : hnatToReal (HFinset.card pts) ≤ hnatToReal (hcard I) := by
      rw [cardPay (fixedTok ℝ r.stage) hpts, cardAt hIr]
      simp only [hnatToReal, hyMap_germ]
      refine (hyPred₂_iff (· ≤ ·)).mpr ?_
      filter_upwards [hfin] with k hfk
      rw [dite_eq_left hfk]
      let _ := Fintype.ofFinite (α (r k))
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast (Finset.card_image_le.trans_eq Finset.card_univ)
    obtain ⟨n, hn⟩ := mod_iff.mp sm.2
    refine mod_iff.mpr ⟨n, le_trans ?_ hn⟩
    rw [abs_of_nonneg (real_nat_nn _)]
    exact hcard_le.trans (le_abs_self _)
  exact ⟨pts, hlight, ⟨w (Classical.choice ne), (hmem _).mpr ⟨Classical.choice ne, rfl⟩⟩,
    fun {y} hy => by obtain ⟨i, rfl⟩ := (hmem y).mp hy; exact mw i⟩

theorem grainImage_mem {I : Obj.{0}} (sm : G.Small I) [ne : Nonempty I]
    {w : I → Hy ℝ} (hw : IsInternal (A := I) (B := fixed ℝ) w) (mw : ∀ i, G.Mod (w i))
    {y : Hy ℝ} :
    HFinset.mem y (grainImage sm hw mw).points ↔ ∃ i : I, w i = y := by
  unfold grainImage
  dsimp only
  let a := obj_single_tok I
  let j0 := a.choose
  let α := a.choose_spec.choose
  have hI : I.token = g j0 α := a.choose_spec.choose_spec
  let u := hw.choose
  have hu : w = ieval u := hw.choose_spec
  let t1 := exists_pay ((tok_payload u).trans (arrTok hI (fixedTok ℝ j0)))
  let r := t1.choose
  let ws := t1.choose_spec.choose
  have hws : payload u = pay r.stage ws := t1.choose_spec.choose_spec.symm
  let hIr := atStage hI r
  let pts : HFinset (fixed ℝ) := pack (finsetTok (fixedTok ℝ r.stage)) (fun k =>
      if h : Finite (α (r k)) then
        letI := Fintype.ofFinite (α (r k))
        Finset.univ.image (ws k)
      else ∅)
  have hpts : payload pts = pay r.stage (fun k =>
      if h : Finite (α (r k)) then
        letI := Fintype.ofFinite (α (r k))
        Finset.univ.image (ws k)
      else ∅) := payPack _ _
  constructor
  · intro hy
    obtain ⟨q, ys, hys⟩ := exists_pay ((tok_payload (I := fixed ℝ) y).trans (fixedTok ℝ r.stage))
    have hm := (memPay (x := (y : fixed ℝ)) hys.symm (payAt hpts q)).mp hy
    have hfq : ∀ᶠ k in base q.stage, Finite (α (r (q k))) := (finiteAt (atStage hIr q)).mp sm.1
    obtain ⟨i0⟩ := ne
    obtain ⟨q', i0s, _⟩ := exists_pay ((tok_payload i0).trans (atStage hIr q))
    have hq' := atStage (atStage hIr q) q'
    let is : ∀ k, α (r (q (q' k))) := fun k =>
      if h : ∃ a : α (r (q (q' k))), ws (q (q' k)) a = ys (q' k) then h.choose else i0s k
    let i_pack : I := pack hq' is
    have hi_pay : payload i_pack = pay q'.stage is := payPack hq' is
    refine ⟨i_pack, ?_⟩
    rw [hu]
    have hev := fixedPay (evalPay (fixedTok ℝ q'.stage)
      (payAt (payAt hws q) q') hi_pay)
    have hy_eq : y = germ q'.stage (fun k => ys (q' k)) :=
      reindexGerm (fixedPay (x := (y : fixed ℝ)) hys.symm) q'
    rw [hev, hy_eq]
    apply germ_eq.mpr
    have hm' := base_reidx_ev q' hm
    have hfq' := base_reidx_ev q' hfq
    filter_upwards [hm', hfq'] with k hmk hfk
    rw [dite_eq_left hfk] at hmk
    obtain ⟨a0, _, ha0⟩ := Finset.mem_image.mp hmk
    dsimp only [is]
    rw [dite_eq_left ⟨a0, ha0⟩]
    exact (Exists.choose_spec (⟨a0, ha0⟩ : ∃ a, ws (q (q' k)) a = ys (q' k)))
  · rintro ⟨i, rfl⟩
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hIr)
    have hev := evalPay (fixedTok ℝ q.stage) (payAt hws q) his.symm
    have hwi : w i = ieval u i := congrFun hu i
    rw [hwi, memPay (x := (ieval u i : fixed ℝ)) hev (payAt hpts q)]
    have hfq : ∀ᶠ k in base q.stage, Finite (α (r (q k))) := (finiteAt (atStage hIr q)).mp sm.1
    filter_upwards [hfq] with k hfk
    rw [dite_eq_left hfk]
    let _ := Fintype.ofFinite (α (r (q k)))
    exact Finset.mem_image.mpr ⟨is k, Finset.mem_univ _, rfl⟩

/-- Span cuts `⋁ₕ_{i : I} (if t ≤ w i then u i else ⊥)`. -/
def flagSpanCuts {I : Obj.{0}} (sm : G.Small I)
    {w : I → Hy ℝ} (hw : IsInternal (A := I) (B := fixed ℝ) w)
    {u : I → V.Sub} (hu : LegalFam (fun i => (u i).zone)) (t : Hy ℝ) : V.Sub :=
  subJoin sm (fun i => if t ≤ w i then u i else ⊥) (by
    intro Q r
    have htr : IsInternal (A := Q.obj) (B := fixed ℝ) (fun _ => t) := internalConst Q.obj t
    have hwr : IsInternal (A := Q.obj) (B := fixed ℝ) (fun q => w (ieval r q)) :=
      internalComp hw ⟨r, rfl⟩
    exact patch_le htr hwr (hu Q r) ((C.zoneAll _).legal_all (⊥ : V.Sub).zone Q))

theorem flagSpanCuts_le {I : Obj.{0}} (sm : G.Small I)
    {w : I → Hy ℝ} (hw : IsInternal (A := I) (B := fixed ℝ) w)
    {u : I → V.Sub} (hu : LegalFam (fun i => (u i).zone)) {t : Hy ℝ} {p : V.Sub} :
    flagSpanCuts sm hw hu t ≤ p ↔ ∀ i, t ≤ w i → u i ≤ p := by
  unfold flagSpanCuts
  constructor
  · intro h i hi
    have h1 := (le_subJoin sm _ _ i).trans h
    rwa [ite_eq_left hi] at h1
  · intro h
    apply subJoin_le sm
    intro i
    split_ifs with hi
    · exact h i hi
    · exact bot_le

theorem flagSpanCuts_legal {I : Obj.{0}} (sm : G.Small I)
    {w : I → Hy ℝ} (hw : IsInternal (A := I) (B := fixed ℝ) w)
    {u : I → V.Sub} (hu : LegalFam (fun i => (u i).zone)) :
    Legal (fun t : fixed ℝ => flagSpanCuts sm hw hu t) := by
  apply ErXtrClean.legal_iff.mpr
  intro Q r
  have hpi : C.zoneSpace.plot (I := Q) (fun q => Law.code
      (C.piZone sm (A := fun _ : I => V.wire)
        (fun i => (if (ieval r q : Hy ℝ) ≤ w i then u i else (⊥ : V.Sub)).zone))) := by
    apply EngineHxLaws.legalPiZoneU (indexPlot_const Q I) (fun _ => sm)
    · intro P _ _ _; exact κ.allWire.legal_all V.wire P
    · intro P v k hk
      by_cases hne : Nonempty P
      · obtain ⟨p0⟩ := hne
        obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
        have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
        have ha : IsInternal (A := P.obj) (B := fixed ℝ) (fun p => ieval r (ieval v p)) :=
          internalComp ⟨r, rfl⟩ ⟨v, rfl⟩
        have hb : IsInternal (A := P.obj) (B := fixed ℝ) (fun p => w (k p)) := by
          have : (fun p : P => w (k p)) = fun p => w (ieval ka p) := funext fun p => by rw [hkeq p]
          rw [this]
          exact internalComp hw ⟨ka, rfl⟩
        have hux : C.zoneSpace.plot (I := P) (fun p => Law.code (u (k p)).zone) := by
          have : (fun p : P => Law.code (u (k p)).zone) = fun p => Law.code (u (ieval ka p)).zone :=
            funext fun p => by rw [hkeq p]
          rw [this]
          exact hu P ka
        exact patch_le ha hb hux ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P)
      · exact C.zoneSpace.empty hne _
  -- `flagSpanCuts ... (ieval r q)` has zone `C.imageZone (f.leftGraph (subPi ...)) snd` = `C.imageZone (C.piZone ...) codiag`?
  -- By `Hom.image_zone`, `(codiagHom sm V).image U` has zone `C.imageZone (leftGraph U) snd`, where `leftGraph U = zoneInf graph (prodZone U.zone V.num)`.
  have hprod := C.legal_prodZone (fun _ => Knobs.pi (fun _ : I => V.wire)) (fun _ => V.wire)
    _ (fun _ => V.num)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hpi ((C.zoneAll _).legal_all _ Q)
  have hinfProd := C.legal_prodZone
    (fun _ => Knobs.prod (Knobs.pi (fun _ : I => V.wire)) V.wire)
    (fun _ => Knobs.prod (Knobs.pi (fun _ : I => V.wire)) V.wire)
    (fun _ => (codiagHom sm V).graph.zone) _
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    ((C.zoneAll _).legal_all (codiagHom sm V).graph.zone Q) hprod
  have hcut := C.legal_cutZone _ _ _ (fun _ => Knobs.sub (Knobs.prod (Knobs.pi (fun _ : I => V.wire)) V.wire))
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hinfProd ((κ.allArr _ _).legal_all _ Q)
  have hleft := C.legal_imageZone _ _ _ (fun _ => Knobs.fst _ _)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hcut ((κ.allArr _ _).legal_all _ Q)
  have him := C.legal_imageZone _ _ _ (fun _ => Knobs.snd (Knobs.pi (fun _ : I => V.wire)) V.wire)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hleft ((κ.allArr _ _).legal_all _ Q)
  convert him using 1
  funext q
  exact congrArg Law.code (Hom.image_zone (codiagHom sm V) _)

theorem flagSpanCuts_grained {I : Obj.{0}} (sm : G.Small I)
    {w : I → Hy ℝ} (hw : IsInternal (A := I) (B := fixed ℝ) w)
    {u : I → V.Sub} (hu : LegalFam (fun i => (u i).zone))
    (s : W3.Grain G) (hws : ∀ i, HFinset.mem (w i) s.points) (hspan : subJoin sm u hu = ⊤) :
    Grained (flagSpanCuts sm hw hu) s where
  le k := (flagSpanCuts_le sm hw hu).mpr fun i hi =>
    (flagSpanCuts_le sm hw hu).mp le_rfl i (k (w i) (hws i) hi)
  full k := top_unique (hspan ▸ subJoin_le sm fun i =>
    (flagSpanCuts_le sm hw hu).mp le_rfl i (k (w i) (hws i)))
  empty k := bot_unique ((flagSpanCuts_le sm hw hu).mpr fun i hi =>
    (not_le.mpr (k (w i) (hws i)) hi).elim)

/-- Generate a `Flag V` from moderate labels `w` on spanning subspaces `u`. -/
def flagSpan {I : Obj.{0}} (sm : G.Small I) [Nonempty I]
    {w : I → Hy ℝ} (hw : IsInternal (A := I) (B := fixed ℝ) w) (mw : ∀ i, G.Mod (w i))
    {u : I → V.Sub} (hu : LegalFam (fun i => (u i).zone)) (hspan : subJoin sm u hu = ⊤) :
    Flag V where
  cut := flagSpanCuts sm hw hu
  legal := flagSpanCuts_legal sm hw hu
  support := ⟨grainImage sm hw mw,
    flagSpanCuts_grained sm hw hu _ (fun i => (grainImage_mem sm hw mw).mpr ⟨i, rfl⟩) hspan⟩

theorem cut_flagSpan_le {I : Obj.{0}} (sm : G.Small I) [Nonempty I]
    {w : I → Hy ℝ} (hw : IsInternal (A := I) (B := fixed ℝ) w) (mw : ∀ i, G.Mod (w i))
    {u : I → V.Sub} (hu : LegalFam (fun i => (u i).zone)) (hspan : subJoin sm u hu = ⊤)
    {t : Hy ℝ} {p : V.Sub} :
    (flagSpan sm hw mw hu hspan).cut t ≤ p ↔ ∀ i, t ≤ w i → u i ≤ p :=
  flagSpanCuts_le sm hw hu

/-- Binary monotone moderate internal score combination law. -/
structure CanCombine (G : Scale) (f : Hy ℝ → Hy ℝ → Hy ℝ) : Prop where
  mono {x y x' y'} : x ≤ x' → y ≤ y' → f x y ≤ f x' y'
  mod {x y} : G.Mod x → G.Mod y → G.Mod (f x y)
  internal : ∀ (P : Probe) (a b : P → fixed ℝ),
    IsInternal (A := P.obj) a → IsInternal (A := P.obj) b →
    IsInternal (A := P.obj) (B := fixed ℝ) (fun p => f (a p) (b p))

/-- Grid `grainIdx s × grainIdx r` for combining two flags. -/
abbrev rectGrid (s r : W3.Grain G) : Obj.{0} := ProdObj (grainIdx s) (grainIdx r)

theorem rectGrid_small (s r : W3.Grain G) : G.Small (rectGrid s r) := by
  have hs := grainIdx_small s
  have hr := grainIdx_small r
  let _ : HFinite (grainIdx s) := ⟨hs.1⟩
  let _ : HFinite (grainIdx r) := ⟨hr.1⟩
  refine ⟨(finite_prod (I := grainIdx s) (J := grainIdx r)).out, ?_⟩
  change G.Mod (hnatToReal (hcard (ProdObj (grainIdx s) (grainIdx r))))
  rw [card_prod, real_mul_nat]
  exact mod_mul hs.2 hr.2

theorem rectGrid_nonempty (s r : W3.Grain G) : Nonempty (rectGrid s r) := by
  obtain ⟨i⟩ := grainIdx_nonempty s
  obtain ⟨j⟩ := grainIdx_nonempty r
  exact ⟨zip i j⟩

def rectX {s r : W3.Grain G} (p : rectGrid s r) : Hy ℝ := grainWeight s (left p)
def rectY {s r : W3.Grain G} (p : rectGrid s r) : Hy ℝ := grainWeight r (right p)

theorem rectX_internal (s r : W3.Grain G) :
    IsInternal (A := rectGrid s r) (B := fixed ℝ) (rectX (s := s) (r := r)) := by
  unfold rectX
  exact internalComp (grainWeight_internal s) in_left

theorem rectY_internal (s r : W3.Grain G) :
    IsInternal (A := rectGrid s r) (B := fixed ℝ) (rectY (s := s) (r := r)) := by
  unfold rectY
  exact internalComp (grainWeight_internal r) in_right

theorem exists_rectXY {s r : W3.Grain G} {a b : Hy ℝ}
    (ha : HFinset.mem a s.points) (hb : HFinset.mem b r.points) :
    ∃ p : rectGrid s r, rectX p = a ∧ rectY p = b := by
  obtain ⟨i, hi⟩ := exists_grainWeight_eq s ha
  obtain ⟨j, hj⟩ := exists_grainWeight_eq r hb
  exact ⟨zip i j, by simp [rectX, left_zip, hi], by simp [rectY, right_zip, hj]⟩

def rectLo {s r : W3.Grain G} (X Y : Flag V) (p : rectGrid s r) : V.Sub :=
  X.cut (rectX p) ⊓ Y.cut (rectY p)

omit [EngineHxLaws C] in
theorem rectLo_legal {s r : W3.Grain G} (X Y : Flag V) :
    LegalFam (fun p : rectGrid s r => (rectLo X Y p).zone) := by
  intro Q u
  obtain ⟨ax, hax⟩ := internalComp (rectX_internal s r) ⟨u, rfl⟩
  obtain ⟨ay, hay⟩ := internalComp (rectY_internal s r) ⟨u, rfl⟩
  have hX : C.zoneSpace.plot (I := Q) (fun q => Law.code (X.cut (rectX (ieval u q))).zone) := by
    have h1 := ErXtrClean.legal_iff.mp X.legal Q ax
    convert h1 using 1; funext q; exact congrArg (fun x => Law.code (X.cut x).zone) (congrFun hax q)
  have hY : C.zoneSpace.plot (I := Q) (fun q => Law.code (Y.cut (rectY (ieval u q))).zone) := by
    have h2 := ErXtrClean.legal_iff.mp Y.legal Q ay
    convert h2 using 1; funext q; exact congrArg (fun x => Law.code (Y.cut x).zone) (congrFun hay q)
  have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hX hY
  have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
    (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
    ((κ.allArr _ _).legal_all _ Q)
  exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
    (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
    ((κ.allArr _ _).legal_all _ Q)

theorem rectLo_join {s r : W3.Grain G} {X Y : Flag V} (hx : Grained X.cut s) (hy : Grained Y.cut r) :
    subJoin (rectGrid_small s r) (rectLo X Y) (rectLo_legal X Y) = ⊤ := by
  obtain ⟨p, ha, hb⟩ := exists_rectXY (grainLo_mem s) (grainLo_mem r)
  apply top_unique
  have htop : rectLo X Y p = ⊤ := by
    unfold rectLo
    rw [ha, hb, hx.full (fun x h => grainLo_le h), hy.full (fun y h => grainLo_le h), top_inf_eq]
  exact htop ▸ le_subJoin (rectGrid_small s r) (rectLo X Y) (rectLo_legal X Y) p

/-- Combine two flags via a monotone moderate internal function `f`. -/
def flagCombineVia {s r : W3.Grain G} {X Y : Flag V} {f : Hy ℝ → Hy ℝ → Hy ℝ}
    (hf : CanCombine G f) (hx : Grained X.cut s) (hy : Grained Y.cut r) : Flag V :=
  letI := rectGrid_nonempty s r
  have hint : IsInternal (A := rectGrid s r) (B := fixed ℝ) (fun p => f (rectX p) (rectY p)) :=
    hf.internal ⟨rectGrid s r, small_testable (rectGrid_small s r)⟩ rectX rectY
      (rectX_internal s r) (rectY_internal s r)
  flagSpan (rectGrid_small s r) hint
    (fun p => hf.mod (grainWeight_mod s (left p)) (grainWeight_mod r (right p)))
    (rectLo_legal X Y) (rectLo_join hx hy)

theorem flagCombineVia_spec {s r : W3.Grain G} {X Y : Flag V} {f : Hy ℝ → Hy ℝ → Hy ℝ}
    (hf : CanCombine G f) (hx : Grained X.cut s) (hy : Grained Y.cut r) {t : Hy ℝ} {u : V.Sub} :
    (flagCombineVia hf hx hy).cut t ≤ u ↔
      ∀ a b : Hy ℝ, t ≤ f a b → X.cut a ⊓ Y.cut b ≤ u := by
  unfold flagCombineVia
  rw [cut_flagSpan_le]
  refine ⟨?_, fun k p e => k _ _ e⟩
  intro k a b ht
  rcases lt_or_ge (grainHi s) a with h1 | h1
  · rw [hx.empty (fun x hxm => (le_grainHi hxm).trans_lt h1), bot_inf_eq]; exact bot_le
  rcases lt_or_ge (grainHi r) b with h2 | h2
  · rw [hy.empty (fun y hym => (le_grainHi hym).trans_lt h2), inf_bot_eq]; exact bot_le
  rw [← grained_ceil hx h1, ← grained_ceil hy h2]
  obtain ⟨ha_mem, ha_le, _⟩ := grainCeil_spec s h1
  obtain ⟨hb_mem, hb_le, _⟩ := grainCeil_spec r h2
  obtain ⟨p, ep, gp⟩ := exists_rectXY ha_mem hb_mem
  rw [← ep, ← gp]
  apply k p
  rw [ep, gp]
  exact ht.trans (hf.mono ha_le hb_le)

def flagCombine (X Y : Flag V) (f : Hy ℝ → Hy ℝ → Hy ℝ) (hf : CanCombine G f) : Flag V :=
  flagCombineVia hf X.support.choose_spec Y.support.choose_spec

theorem cut_flagCombine_le {X Y : Flag V} {f : Hy ℝ → Hy ℝ → Hy ℝ} {hf : CanCombine G f}
    {t : Hy ℝ} {u : V.Sub} :
    (flagCombine X Y f hf).cut t ≤ u ↔ ∀ a b, t ≤ f a b → X.cut a ⊓ Y.cut b ≤ u :=
  flagCombineVia_spec hf _ _

theorem le_cut_flagCombine {X Y : Flag V} {f : Hy ℝ → Hy ℝ → Hy ℝ} {hf : CanCombine G f}
    {a b t : Hy ℝ} (ht : t ≤ f a b) :
    X.cut a ⊓ Y.cut b ≤ (flagCombine X Y f hf).cut t :=
  cut_flagCombine_le.mp le_rfl a b ht

theorem flagCombine_within {X Y : Flag V} {f : Hy ℝ → Hy ℝ → Hy ℝ} {hf : CanCombine G f}
    {a b c d : Hy ℝ} (hx : X.Within a b) (hy : Y.Within c d) :
    (flagCombine X Y f hf).Within (f a c) (f b d) where
  low k := top_unique (le_trans (by rw [hx.low le_rfl, hy.low le_rfl, inf_idem])
    (le_cut_flagCombine k))
  high k := by
    apply bot_unique
    apply cut_flagCombine_le.mpr
    intro i j e
    rcases lt_or_ge b i with x | x
    · rw [hx.high x, bot_inf_eq]
    rcases lt_or_ge d j with y | y
    · rw [hy.high y, inf_bot_eq]
    exact (not_le.mpr k (e.trans (hf.mono x y))).elim

/-! ## 3. Concrete Flag operations: `flagAdd`, `flagRescore`, `flagScale`, `flagSeg`, `flagMid`, `flagClamp`, `flagClip`, `flagZFloor` -/

theorem canCombine_add (G : Scale) : CanCombine G (fun x y => x + y) where
  mono hx hy := add_le_add hx hy
  mod hx hy := mod_add hx hy
  internal _ _ _ ha hb := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) ha hb

/-- Addition of two flags (`Flag.add`), with zero `Writes O` needed. -/
def flagAdd (X Y : Flag V) : Flag V :=
  flagCombine X Y (fun x y => x + y) (canCombine_add G)

theorem flagAdd_adds (X Y : Flag V) : Flag.Adds X Y (flagAdd X Y) :=
  fun _ _ => cut_flagCombine_le

theorem flagAdd_comm (X Y : Flag V) : flagAdd X Y = flagAdd Y X := by
  apply R12EngineLift.Flag.ext
  intro t
  apply le_antisymm
  · exact (flagAdd_adds X Y t _).mpr fun a b h => by
      rw [inf_comm]; exact (flagAdd_adds Y X t _).mp le_rfl b a (by linarith)
  · exact (flagAdd_adds Y X t _).mpr fun a b h => by
      rw [inf_comm]; exact (flagAdd_adds X Y t _).mp le_rfl b a (by linarith)

theorem flagAdd_zero_left (X : Flag V) : flagAdd (flagZero V) X = X :=
  (flagAdd_adds (flagZero V) X).left_zero (flagZero_isZero V)

theorem flagAdd_zero_right (X : Flag V) : flagAdd X (flagZero V) = X := by
  rw [flagAdd_comm]; exact flagAdd_zero_left X

theorem flagAdd_within {X Y : Flag V} {a b c d : Hy ℝ}
    (hx : X.Within a b) (hy : Y.Within c d) :
    (flagAdd X Y).Within (a + c) (b + d) :=
  flagCombine_within hx hy

/-- Unary monotone rescoring of a flag. -/
def flagRescore (X : Flag V) (f : Hy ℝ → Hy ℝ) (hf_mono : Monotone f)
    (hf_mod : ∀ {x}, G.Mod x → G.Mod (f x))
    (hf_int : ∀ (P : Probe) (a : P → fixed ℝ), IsInternal (A := P.obj) a →
      IsInternal (A := P.obj) (B := fixed ℝ) (fun p => f (a p))) : Flag V :=
  flagCombine X X (fun x _ => f x)
    ⟨fun hx _ => hf_mono hx, fun hx _ => hf_mod hx, fun P a _ ha _ => hf_int P a ha⟩

theorem cut_flagRescore_le {X : Flag V} {f : Hy ℝ → Hy ℝ} {hf_mono : Monotone f}
    {hf_mod : ∀ {x}, G.Mod x → G.Mod (f x)}
    {hf_int : ∀ (P : Probe) (a : P → fixed ℝ), IsInternal (A := P.obj) a →
      IsInternal (A := P.obj) (B := fixed ℝ) (fun p => f (a p))}
    {t : Hy ℝ} {u : V.Sub} :
    (flagRescore X f hf_mono hf_mod hf_int).cut t ≤ u ↔ ∀ a, t ≤ f a → X.cut a ≤ u := by
  unfold flagRescore
  rw [cut_flagCombine_le]
  exact ⟨fun h a e => (inf_idem _).symm.le.trans (h a a e),
    fun h a _ e => inf_le_left.trans (h a e)⟩

theorem le_cut_flagRescore {X : Flag V} {f : Hy ℝ → Hy ℝ} {hf_mono : Monotone f}
    {hf_mod : ∀ {x}, G.Mod x → G.Mod (f x)}
    {hf_int : ∀ (P : Probe) (a : P → fixed ℝ), IsInternal (A := P.obj) a →
      IsInternal (A := P.obj) (B := fixed ℝ) (fun p => f (a p))}
    {a t : Hy ℝ} (ht : t ≤ f a) :
    X.cut a ≤ (flagRescore X f hf_mono hf_mod hf_int).cut t :=
  cut_flagRescore_le.mp le_rfl a ht

theorem cut_flagRescore_of {X : Flag V} {f : Hy ℝ → Hy ℝ} {hf_mono : Monotone f}
    {hf_mod : ∀ {x}, G.Mod x → G.Mod (f x)}
    {hf_int : ∀ (P : Probe) (a : P → fixed ℝ), IsInternal (A := P.obj) a →
      IsInternal (A := P.obj) (B := fixed ℝ) (fun p => f (a p))}
    {t a : Hy ℝ} (h : ∀ u, t ≤ f u ↔ a ≤ u) :
    (flagRescore X f hf_mono hf_mod hf_int).cut t = X.cut a := by
  apply le_antisymm
  · exact cut_flagRescore_le.mpr fun u hu => X.antitone ((h u).mp hu)
  · exact le_cut_flagRescore ((h a).mpr le_rfl)

private theorem flagScale_mod {a : Hy ℝ} (ma : G.Mod a) {x : Hy ℝ} (hx : G.Mod x) :
    G.Mod (max a 0 * x) :=
  mod_mul (by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h]; exact mod_zero G
    · rw [max_eq_left h]; exact ma) hx

/-- Scale a flag by `max a 0` (matching upstream `Flag.scale`). -/
def flagScale (X : Flag V) (a : Hy ℝ) (ma : G.Mod a) : Flag V :=
  flagRescore X (fun x => max a 0 * x)
    (show Monotone (fun x => max a 0 * x) from fun _ _ h => mul_le_mul_of_nonneg_left h (le_max_right a 0))
    (fun hx => flagScale_mod ma hx)
    (fun P u hu => ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x * y)
      (internalConst P.obj (B := fixed ℝ) (max a 0)) hu)

theorem flagScale_eq_flagScalePos (X : Flag V) (a : Hy ℝ) (pa : 0 < a) (ma : G.Mod a) :
    flagScale X a ma = flagScalePos X a pa ma := by
  apply R12EngineLift.Flag.ext
  intro t
  change (flagScale X a ma).cut t = X.cut (t / a)
  unfold flagScale
  exact cut_flagRescore_of (hf_mod := fun hx => flagScale_mod ma hx)
    (fun u => by rw [max_eq_left pa.le, div_le_iff₀ pa, mul_comm])

theorem flagScale_nonpos (X : Flag V) (a : Hy ℝ) (ha : a ≤ 0) (ma : G.Mod a) :
    flagScale X a ma = flagZero V := by
  apply R12EngineLift.Flag.ext
  intro t
  unfold flagScale
  apply le_antisymm
  · exact (cut_flagRescore_le (hf_mod := fun hx => flagScale_mod ma hx)).mpr fun u hu => by
      rw [max_eq_right ha, zero_mul] at hu
      change _ ≤ if t ≤ 0 then ⊤ else ⊥
      rw [ite_eq_left hu]
      exact le_top
  · change (if t ≤ 0 then ⊤ else ⊥) ≤ _
    split_ifs with ht
    · obtain ⟨s, hs⟩ := X.support
      have htop : X.cut (grainLo s) = ⊤ := hs.full (fun x hx => grainLo_le hx)
      rw [← htop]
      exact le_cut_flagRescore (hf_mod := fun hx => flagScale_mod ma hx) (a := grainLo s)
        (by rw [max_eq_right ha, zero_mul]; exact ht)
    · exact bot_le

/-- Geodesic segment between `X` and `Y` at `t ∈ [0, 1]`. -/
def flagSeg (X Y : Flag V) (t : Hy ℝ) (_mt : G.Mod t) : Flag V :=
  let s := min (max t 0) 1
  have ms : G.Mod s := by
    have h0 : (0 : Hy ℝ) ≤ s := le_min (le_max_right t 0) zero_le_one
    have h1 : s ≤ 1 := min_le_right _ 1
    exact mod_iff.mpr ⟨0, by rw [pow_zero, abs_of_nonneg h0]; exact h1⟩
  flagAdd (flagScale X (1 - s) (mod_sub (mod_one G) ms)) (flagScale Y s ms)

/-- Midpoint `(X + Y).scale (1/2)`. -/
def flagMid (X Y : Flag V) : Flag V :=
  have mhalf : G.Mod ((1 : Hy ℝ) / 2) := by
    refine mod_iff.mpr ⟨0, ?_⟩
    rw [pow_zero, abs_of_nonneg (by norm_num)]
    norm_num
  flagScale (flagAdd X Y) (1 / 2) mhalf

theorem flagMid_comm (X Y : Flag V) : flagMid X Y = flagMid Y X := by
  unfold flagMid; rw [flagAdd_comm]

def flagClamp (X : Flag V) (a b : Hy ℝ) (ma : G.Mod a) (mb : G.Mod b) : Flag V :=
  flagInf (flagSup X (flagConst V a ma)) (flagConst V b mb)

def flagClip (X : Flag V) (b : Hy ℝ) (mb : G.Mod b) : Flag V :=
  flagClamp X (-b) b (mod_neg mb) mb

private theorem hy_floor_mono :
    Monotone (fun t : Hy ℝ => hintToReal (hyMap (fun r : ℝ => ⌊r⌋) t)) := by
  intro x y h
  obtain ⟨j, fx, fy, rfl, rfl⟩ := hy_pair_germ x y
  have hf : ∀ᶠ k in base j, fx k ≤ fy k := (hyPred₂_iff (· ≤ ·)).mp h
  simp only [hintToReal, hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (hf.mono fun k hk => by exact_mod_cast Int.floor_mono hk)

private theorem abs_germ (j : Stage) (f : Sample → ℝ) :
    |germ j f| = germ j (fun k => |f k|) := by
  change hyMap₂ max (germ j f) (hyMap Neg.neg (germ j f)) = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)

private theorem hy_floor_mod {G : Scale} {x : Hy ℝ} (hx : G.Mod x) :
    G.Mod (hintToReal (hyMap (fun r : ℝ => ⌊r⌋) x)) := by
  obtain ⟨j, fx, rfl⟩ := hy_single_germ x
  have hmx : G.Mod |germ j fx| :=
    mod_iff.mpr (by simpa only [abs_abs] using mod_iff.mp hx)
  obtain ⟨n, hn⟩ := mod_iff.mp (mod_add hmx (mod_one G))
  refine mod_iff.mpr ⟨n, le_trans ?_ hn⟩
  have hL : |hintToReal (hyMap (fun r : ℝ => ⌊r⌋) (germ j fx))| =
      germ j (fun k => |((⌊fx k⌋ : ℤ) : ℝ)|) := by
    simp only [hintToReal, hyMap_germ]
    exact abs_germ j (fun k => ((⌊fx k⌋ : ℤ) : ℝ))
  have hR1 : |germ j fx| + 1 = germ j (fun k => |fx k| + 1) := by
    rw [abs_germ j fx, show (1 : Hy ℝ) = germ j (fun _ => 1) from (germ_const _ _).symm]
    change hyMap₂ (fun a b : ℝ => a + b) _ _ = _
    exact hyMap₂_germ (fun a b : ℝ => a + b) _ _ _
  have hR : |(|germ j fx| + 1)| = germ j (fun k => |(|fx k| + 1)|) := by
    rw [hR1]; exact abs_germ j (fun k => |fx k| + 1)
  rw [hL, hR]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by
    have hfl : |((⌊fx k⌋ : ℤ) : ℝ)| ≤ |fx k| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le (fx k), Int.lt_floor_add_one (fx k)],
        by linarith [le_abs_self (fx k), Int.floor_le (fx k)]⟩
    exact hfl.trans (le_abs_self _))

private theorem hy_floor_internal (P : Probe) (a : P → fixed ℝ) (ha : IsInternal (A := P.obj) a) :
    IsInternal (A := P.obj) (B := fixed ℝ) (fun p => hintToReal (hyMap (fun r : ℝ => ⌊r⌋) (a p))) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨j, α, hP⟩ := obj_single_tok P.obj
  obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok hP (fixedTok ℝ j)))
  let f : Arr P.obj (fixed ℝ) := pack (arrTok (atStage hP r) (fixedTok ℝ r.stage))
    (fun k x => ((⌊us k x⌋ : ℤ) : ℝ))
  have hf_pay : payload f = pay r.stage (fun k x => ((⌊us k x⌋ : ℤ) : ℝ)) := payPack _ _
  refine ⟨f, funext fun p => ?_⟩
  obtain ⟨q, ps, hps⟩ := exists_pay ((tok_payload p).trans (atStage hP r))
  have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hf_pay q) hps.symm)
  have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hus.symm q) hps.symm)
  rw [e1, e2]
  simp only [hintToReal, hyMap_germ]

/-- Integer floor rescoring of a flag. -/
def flagZFloor (X : Flag V) : Flag V :=
  flagRescore X (fun t => hintToReal (hyMap (fun r : ℝ => ⌊r⌋) t))
    hy_floor_mono hy_floor_mod hy_floor_internal

theorem cut_flagZFloor (X : Flag V) (t : Hy ℝ) :
    (flagZFloor X).cut t = X.cut (ceilR t) := by
  unfold flagZFloor
  apply cut_flagRescore_of (hf_mod := hy_floor_mod)
  intro u
  obtain ⟨j, ft, fu, rfl, rfl⟩ := hy_pair_germ t u
  simp only [ceilR, hintToReal, hyMap_germ]
  change hyPred₂ (· ≤ ·) _ _ ↔ hyPred₂ (· ≤ ·) _ _
  rw [hyPred₂_iff, hyPred₂_iff]
  exact ⟨fun h => h.mono fun k hk =>
      (Int.cast_le.mpr (Int.ceil_le.mpr hk)).trans (Int.floor_le (fu k)),
    fun h => h.mono fun k hk =>
      (Int.le_ceil (ft k)).trans (Int.cast_le.mpr (Int.le_floor.mpr hk))⟩

theorem flagZFloor_zOn {X : Flag V} {a b : Hy ℤ} (h : X.Within (hintToReal a) (hintToReal b)) :
    (flagZFloor X).ZOn a b where
  integral t := by
    rw [cut_flagZFloor, cut_flagZFloor]
    have hc : ceilR (ceilR t) = ceilR t := by
      obtain ⟨j, ft, rfl⟩ := hy_single_germ t
      simp only [ceilR, hintToReal, hyMap_germ]
      exact germ_eq.mpr (Eventually.of_forall fun k => by simp only [Int.ceil_intCast])
    exact congrArg X.cut hc
  within :=
    ⟨fun {t} ht => by
      rw [cut_flagZFloor]
      apply h.low
      obtain ⟨j, ft, fa, rfl, rfl⟩ := hy_pair_germ t a
      simp only [ceilR, hintToReal, hyMap_germ] at ht ⊢
      have h1 := (hyPred₂_iff (· ≤ ·)).mp ht
      exact (hyPred₂_iff (· ≤ ·)).mpr (h1.mono fun k hk => by exact_mod_cast Int.ceil_le.mpr hk),
     fun {t} ht => by
      rw [cut_flagZFloor]
      exact h.high (ht.trans_le (le_ceilR t))⟩

theorem flagAdd_zOn {X Y : Flag V} {a b c d : Hy ℤ}
    (hx : X.ZOn a b) (hy : Y.ZOn c d) :
    (flagAdd X Y).ZOn (a + c) (b + d) where
  integral t := by
    apply le_antisymm ((flagAdd X Y).antitone (le_ceilR t))
    apply (flagAdd_adds X Y _ _).mpr
    intro u v l
    rw [← hx.integral u, ← hy.integral v]
    apply (flagAdd_adds X Y _ _).mp le_rfl
    have ⟨j, ft, fu, fv, hft, hfu, hfv⟩ :
        ∃ j ft fu fv, t = germ j ft ∧ u = germ j fu ∧ v = germ j fv := by
      obtain ⟨j1, ft, fu, h1, h2⟩ := hy_pair_germ t u
      obtain ⟨r, fv, h3⟩ := exists_pay ((tok_payload (I := fixed ℝ) v).trans (fixedTok ℝ j1))
      exact ⟨r.stage, fun k => ft (r k), fun k => fu (r k), fv,
        reindexGerm h1.symm r, reindexGerm h2.symm r, fixedPay (x := (v : fixed ℝ)) h3.symm⟩
    rw [hft, hfu, hfv] at l ⊢
    change hyPred₂ (· ≤ ·) (germ j ft) (hyMap₂ (fun x y : ℝ => x + y) (germ j fu) (germ j fv)) at l
    rw [hyMap₂_germ (fun x y : ℝ => x + y)] at l
    have hl := (hyPred₂_iff (· ≤ ·)).mp l
    simp only [ceilR, hintToReal, hyMap_germ]
    change hyPred₂ (· ≤ ·) _ (hyMap₂ (fun x y : ℝ => x + y) _ _)
    rw [hyMap₂_germ (fun x y : ℝ => x + y)]
    exact (hyPred₂_iff (· ≤ ·)).mpr (hl.mono fun k hk => by
      have hsum : ft k ≤ (⌈fu k⌉ : ℝ) + (⌈fv k⌉ : ℝ) :=
        hk.trans (add_le_add (Int.le_ceil _) (Int.le_ceil _))
      have hcast : (⌈fu k⌉ : ℝ) + (⌈fv k⌉ : ℝ) = ((⌈fu k⌉ + ⌈fv k⌉ : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast] at hsum ⊢
      exact_mod_cast Int.ceil_le.mpr hsum)
  within := by
    have hadd1 : hintToReal (a + c) = hintToReal a + hintToReal c := by
      obtain ⟨j, fa, fc, rfl, rfl⟩ := hy_pair_germ a c
      simp only [hintToReal, hyMap_germ]
      change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· + ·) _ _) = hyMap₂ (· + ·) _ _
      rw [hyMap₂_germ, hyMap_germ, hyMap₂_germ]
      exact germ_eq.mpr (Eventually.of_forall fun k => Int.cast_add _ _)
    have hadd2 : hintToReal (b + d) = hintToReal b + hintToReal d := by
      obtain ⟨j, fb, fd, rfl, rfl⟩ := hy_pair_germ b d
      simp only [hintToReal, hyMap_germ]
      change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· + ·) _ _) = hyMap₂ (· + ·) _ _
      rw [hyMap₂_germ, hyMap_germ, hyMap₂_germ]
      exact germ_eq.mpr (Eventually.of_forall fun k => Int.cast_add _ _)
    rw [hadd1, hadd2]
    exact flagAdd_within hx.within hy.within

/-- Integer-cut formula for `flagAdd X Y` when `X.ZOn a b`. -/
theorem flagAdd_cut_zOn {X : Flag V} {a b : Hy ℤ} (hx : X.ZOn a b) (hle : a ≤ b)
    (ma : G.Mod (hintToReal a)) (mb : G.Mod (hintToReal b)) (Y : Flag V) (t : Hy ℤ) :
    (flagAdd X Y).cut (hintToReal t) =
      subJoin (zseg_small ma mb)
        (fun i : ZSeg a b => X.cut (hintToReal (ZSeg.val i)) ⊓ Y.cut (hintToReal (t - ZSeg.val i)))
        (by
          intro Q u
          have hv : IsInternal (A := Q.obj) (B := fixed ℤ) (fun q => ZSeg.val (ieval u q)) :=
            internalComp (by
              obtain ⟨j, fa, fb, ha, hb⟩ := hy_pair_germ a b
              have hlen : zsegLen a b = germ j (fun k => (fb k - fa k + 1).toNat) := by
                rw [← ha, ← hb, zsegLen, hyMap₂_germ]
              let f_arr : Arr (ZSeg a b) (fixed ℤ) :=
                pack (arrTok (fin_token hlen) (fixedTok ℤ j))
                  (fun k (x : Fin ((fb k - fa k + 1).toNat)) => fa k + (x.val : ℤ))
              have hf_pay : payload f_arr =
                  pay j (fun k (x : Fin ((fb k - fa k + 1).toNat)) => fa k + (x.val : ℤ)) :=
                payPack _ _
              refine ⟨f_arr, funext fun i => ?_⟩
              obtain ⟨r, xs, hxs⟩ := exists_pay ((tok_payload i).trans (fin_token hlen))
              have hval' := valPay (reindexNat hlen r) hxs.symm
              have hev := fixedPay (evalPay (fixedTok ℤ r.stage) (payAt hf_pay r) hxs.symm)
              unfold ZSeg.val
              rw [hval', hev, hnatToInt, hyMap_germ, reindexGerm ha.symm r]
              exact hyMap₂_germ (· + ·) _ _ _) ⟨u, rfl⟩
          have hr1 : IsInternal (A := Q.obj) (B := fixed ℝ) (fun q => hintToReal (ZSeg.val (ieval u q))) := by
            obtain ⟨w, hw⟩ := hv
            obtain ⟨j, α, hQ⟩ := obj_single_tok Q.obj
            obtain ⟨r, ws, hws⟩ := exists_pay ((tok_payload w).trans (arrTok hQ (fixedTok ℤ j)))
            let f_r : Arr Q.obj (fixed ℝ) :=
              pack (arrTok (atStage hQ r) (fixedTok ℝ r.stage)) (fun k x => (ws k x : ℝ))
            have hfr_pay : payload f_r = pay r.stage (fun k x => (ws k x : ℝ)) := payPack _ _
            refine ⟨f_r, funext fun q => ?_⟩
            obtain ⟨p, qs, hqs⟩ := exists_pay ((tok_payload q).trans (atStage hQ r))
            have e1 := fixedPay (evalPay (fixedTok ℝ p.stage) (payAt hfr_pay p) hqs.symm)
            have e2 := fixedPay (evalPay (fixedTok ℤ p.stage) (payAt hws.symm p) hqs.symm)
            rw [e1, congrFun hw q, e2]
            simp only [hintToReal, hyMap_germ]
          have hr2 : IsInternal (A := Q.obj) (B := fixed ℝ) (fun q => hintToReal (t - ZSeg.val (ieval u q))) := by
            have hsub := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y)
              (internalConst Q.obj (B := fixed ℝ) (hintToReal t)) hr1
            convert hsub using 1
            funext q
            obtain ⟨j, ft, fz, hft, hfz⟩ := hy_pair_germ t (ZSeg.val (ieval u q))
            rw [← hft, ← hfz]
            simp only [hintToReal, hyMap_germ]
            change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (fun x y : ℤ => x - y) _ _) =
              hyMap₂ (fun x y : ℝ => x - y) _ _
            rw [hyMap₂_germ (fun x y : ℤ => x - y), hyMap_germ, hyMap₂_germ (fun x y : ℝ => x - y)]
            exact germ_eq.mpr (Eventually.of_forall fun k => Int.cast_sub _ _)
          obtain ⟨w1, hw1⟩ := hr1
          obtain ⟨w2, hw2⟩ := hr2
          have hX : C.zoneSpace.plot (I := Q) (fun q => Law.code (X.cut (hintToReal (ZSeg.val (ieval u q)))).zone) := by
            have h1 := ErXtrClean.legal_iff.mp X.legal Q w1
            convert h1 using 1; funext q; exact congrArg (fun x => Law.code (X.cut x).zone) (congrFun hw1 q)
          have hY : C.zoneSpace.plot (I := Q) (fun q => Law.code (Y.cut (hintToReal (t - ZSeg.val (ieval u q)))).zone) := by
            have h2 := ErXtrClean.legal_iff.mp Y.legal Q w2
            convert h2 using 1; funext q; exact congrArg (fun x => Law.code (Y.cut x).zone) (congrFun hw2 q)
          have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
            (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hX hY
          have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
            (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
            ((κ.allArr _ _).legal_all _ Q)
          exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
            (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
            ((κ.allArr _ _).legal_all _ Q)) := by
  apply le_antisymm
  · apply (flagAdd_adds X Y _ _).mpr
    intro u v e
    by_cases high : hintToReal b < u
    · rw [hx.within.high high, bot_inf_eq]; exact bot_le
    let cu : Hy ℤ := hyMap (fun r : ℝ => ⌈r⌉) u
    have hcu_le : cu ≤ b := by
      have hu_le : u ≤ hintToReal b := le_of_not_gt high
      obtain ⟨j, fu, fb, rfl, rfl⟩ := hy_pair_germ u b
      simp only [cu, hintToReal, hyMap_germ] at hu_le ⊢
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hu_le).mono fun k hk => Int.ceil_le.mpr hk)
    let m : Hy ℤ := max a cu
    have hma : a ≤ m := le_max_left a cu
    have hmb : m ≤ b := max_le hle hcu_le
    have ⟨j, fa, fb, fm, hfa, hfb, hfm⟩ :
        ∃ j fa fb fm, germ j fa = a ∧ germ j fb = b ∧ germ j fm = m := by
      obtain ⟨j1, fa, fb, h1, h2⟩ := hy_pair_germ a b
      obtain ⟨r, fm, h3⟩ := exists_pay ((tok_payload (I := fixed ℤ) m).trans (fixedTok ℤ j1))
      exact ⟨r.stage, fun k => fa (r k), fun k => fb (r k), fm,
        (reindexGerm h1.symm r).symm, (reindexGerm h2.symm r).symm,
        (fixedPay (x := (m : fixed ℤ)) h3.symm).symm⟩
    have hma' : ∀ᶠ k in base j, fa k ≤ fm k := by
      rw [← hfa, ← hfm] at hma; exact (hyPred₂_iff (· ≤ ·)).mp hma
    have hmb' : ∀ᶠ k in base j, fm k ≤ fb k := by
      rw [← hfb, ← hfm] at hmb; exact (hyPred₂_iff (· ≤ ·)).mp hmb
    have hle' : ∀ᶠ k in base j, fa k ≤ fb k := by
      rw [← hfa, ← hfb] at hle; exact (hyPred₂_iff (· ≤ ·)).mp hle
    have hlen : zsegLen a b = germ j (fun k => max (fb k - fa k + 1).toNat 1) := by
      rw [← hfa, ← hfb, zsegLen, hyMap₂_germ]
      exact germ_eq.mpr (hle'.mono fun k hk => by
        have hpos : 1 ≤ (fb k - fa k + 1).toNat := by omega
        exact (Nat.max_eq_left hpos).symm)
    let idx : ∀ k, Fin (max (fb k - fa k + 1).toNat 1) := fun k =>
      if h : fa k ≤ fm k ∧ fm k ≤ fb k then ⟨(fm k - fa k).toNat, by omega⟩
      else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩
    let i : ZSeg a b := pack (fin_token hlen) idx
    have hi_pay : payload i = pay j idx := payPack (fin_token hlen) idx
    have hval_i : ZSeg.val i = m := by
      have hv := valPay hlen hi_pay
      unfold ZSeg.val
      rw [hv, hnatToInt, hyMap_germ, ← hfa, ← hfm]
      change hyMap₂ (fun x y : ℤ => x + y) _ _ = _
      rw [hyMap₂_germ (fun x y : ℤ => x + y)]
      apply germ_eq.mpr
      filter_upwards [hma', hmb'] with k h1 h2
      dsimp only [idx]
      rw [dite_eq_left ⟨h1, h2⟩]
      dsimp only
      omega
    refine le_trans ?_ (le_subJoin (zseg_small ma mb) _ _ i)
    rw [hval_i]
    apply inf_le_inf
    · dsimp only [m]
      rcases le_total a cu with ha | ha
      · rw [max_eq_right ha]
        exact (hx.integral u).symm.le
      · rw [max_eq_left ha, hx.within.low le_rfl]
        exact le_top
    · apply Y.antitone
      have hsub : hintToReal (t - m) = hintToReal t - hintToReal m := by
        obtain ⟨j2, ft, fm2, hft, hfm2⟩ := hy_pair_germ t m
        rw [← hft, ← hfm2]
        simp only [hintToReal, hyMap_germ]
        change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (fun x y : ℤ => x - y) _ _) =
          hyMap₂ (fun x y : ℝ => x - y) _ _
        rw [hyMap₂_germ (fun x y : ℤ => x - y), hyMap_germ, hyMap₂_germ (fun x y : ℝ => x - y)]
        exact germ_eq.mpr (Eventually.of_forall fun k => Int.cast_sub _ _)
      rw [hsub, sub_le_iff_le_add']
      have hu_le_m : u ≤ hintToReal m := by
        have h1 : u ≤ hintToReal cu := le_ceilR u
        have h2 : hintToReal cu ≤ hintToReal m := by
          obtain ⟨j2, fc, fm2, hfc, hfm2⟩ := hy_pair_germ cu m
          have hcm : germ j2 fc ≤ germ j2 fm2 := by
            rw [hfc, hfm2]; exact le_max_right a cu
          have hcm' := (hyPred₂_iff (· ≤ ·)).mp hcm
          rw [← hfc, ← hfm2]
          simp only [hintToReal, hyMap_germ]
          exact (hyPred₂_iff (· ≤ ·)).mpr (hcm'.mono fun k hk => by exact_mod_cast hk)
        exact h1.trans h2
      exact e.trans (add_le_add hu_le_m le_rfl)
  · apply subJoin_le (zseg_small ma mb)
    intro i
    apply (flagAdd_adds X Y _ _).mp le_rfl
    obtain ⟨j, ft, fz, hft, hfz⟩ := hy_pair_germ t (ZSeg.val i)
    rw [← hft, ← hfz]
    simp only [hintToReal, hyMap_germ]
    change hyPred₂ (· ≤ ·) _ (hyMap₂ (fun x y : ℝ => x + y) _ (hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (fun x y : ℤ => x - y) _ _)))
    rw [hyMap₂_germ (fun x y : ℤ => x - y), hyMap_germ, hyMap₂_germ (fun x y : ℝ => x + y)]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by push_cast; linarith)

end SpanCombine

end FlagCombine

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end

