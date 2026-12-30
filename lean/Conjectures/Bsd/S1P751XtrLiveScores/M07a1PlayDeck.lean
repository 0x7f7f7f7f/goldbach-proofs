import Conjectures.Bsd.S1P751XtrLiveScores.M06eStackAndScreen

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Play/Page, Play/Atom, Play/Deck, Play/Gain, Play/Numbers, Play/First
   plus LegalRayFam / Approx bridge for S1P751XtrLiveScores. -/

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
open W1.ScaleSeq (Q QN)
open W2.HX (Obs Knobs Sig)
open W3.XTR (Bit hpermApply accuracy)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open DpCore LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject PlayerDials
open scoped Classical

namespace PlayDeck

/-! ## 1. Internal Helpers on `ProdObj`, `HFin`, `HFinset`, and `Lab` -/

section InternalHelpers

theorem reindexGermP {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

theorem unaryInternalP {α β : Type} {I : Obj.{0}} (f : α → β) {g : I → fixed α}
    (hg : IsInternal g) : IsInternal (A := I) (B := fixed β) (fun i => hyMap f (g i)) := by
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x _ : α => f x) hg hg
  refine ⟨w, funext fun i => ?_⟩
  rw [← congrFun hw i]
  obtain ⟨j, fg, hfg⟩ := hy_single_germ (g i)
  rw [← hfg, hyMap₂_germ, hyMap_germ]

theorem internal_rev : IsInternal (A := Bit) (B := Bit) rev :=
  unaryInternalP Bool.not (internalId Bit)

theorem hfinset_ext {I : Obj.{0}} (x0 : I) {a b : HFinset I}
    (h : ∀ y : I, HFinset.mem y a ↔ HFinset.mem y b) : a = b := by
  obtain ⟨j, α, hI⟩ := obj_single_tok I
  obtain ⟨r1, as', has'⟩ := exists_pay ((tok_payload a).trans (finsetTok hI))
  obtain ⟨r2, bs', hbs'⟩ := exists_pay ((tok_payload b).trans (finsetTok (atStage hI r1)))
  let hI' := atStage (atStage hI r1) r2
  obtain ⟨q0, xs0, _⟩ := exists_pay ((tok_payload x0).trans hI')
  let hI'' := atStage hI' q0
  have h1 : payload a = pay q0.stage (fun k => as' (r2 (q0 k))) := payAt (payAt has'.symm r2) q0
  have h2 : payload b = pay q0.stage (fun k => bs' (q0 k)) := payAt hbs'.symm q0
  have heq_ev : ∀ᶠ k in base q0.stage, as' (r2 (q0 k)) = bs' (q0 k) := by
    rcases (Ultrafilter.eventually_or (f := uf.map (trim q0.stage))).mp
        (Eventually.of_forall fun k => Classical.em (as' (r2 (q0 k)) = bs' (q0 k))) with hok | hne
    · exact hok
    · exfalso
      have hne_or : ∀ k, as' (r2 (q0 k)) ≠ bs' (q0 k) →
          (∃ x, x ∈ as' (r2 (q0 k)) ∧ x ∉ bs' (q0 k)) ∨ (∃ x, x ∈ bs' (q0 k) ∧ x ∉ as' (r2 (q0 k))) := by
        intro k hk
        by_contra hall; push Not at hall
        exact hk (Finset.ext fun x => ⟨fun ha => hall.1 x ha, fun hb => hall.2 x hb⟩)
      rcases (Ultrafilter.eventually_or (f := uf.map (trim q0.stage))).mp
          (hne.mono fun k hk => hne_or k hk) with hA | hB
      · let ys : ∀ k, α (r1 (r2 (q0 k))) := fun k =>
          if hc : ∃ x, x ∈ as' (r2 (q0 k)) ∧ x ∉ bs' (q0 k) then hc.choose else xs0 k
        let y : I := pack hI'' ys
        have hy_pay : payload y = pay q0.stage ys := payPack _ _
        have hma : HFinset.mem y a := (memPay hy_pay h1).mpr (hA.mono fun k hk => by
          dsimp only [ys]; rw [dite_eq_left hk]; exact hk.choose_spec.1)
        have hmb : HFinset.mem y b := (h y).mp hma
        have hmb_ev := (memPay hy_pay h2).mp hmb
        obtain ⟨k, hk1, hk2⟩ := (hA.and hmb_ev).exists
        dsimp only [ys] at hk2; rw [dite_eq_left hk1] at hk2
        exact hk1.choose_spec.2 hk2
      · let ys : ∀ k, α (r1 (r2 (q0 k))) := fun k =>
          if hc : ∃ x, x ∈ bs' (q0 k) ∧ x ∉ as' (r2 (q0 k)) then hc.choose else xs0 k
        let y : I := pack hI'' ys
        have hy_pay : payload y = pay q0.stage ys := payPack _ _
        have hmb : HFinset.mem y b := (memPay hy_pay h2).mpr (hB.mono fun k hk => by
          dsimp only [ys]; rw [dite_eq_left hk]; exact hk.choose_spec.1)
        have hma : HFinset.mem y a := (h y).mpr hmb
        have hma_ev := (memPay hy_pay h1).mp hma
        obtain ⟨k, hk1, hk2⟩ := (hB.and hma_ev).exists
        dsimp only [ys] at hk2; rw [dite_eq_left hk1] at hk2
        exact hk1.choose_spec.2 hk2
  exact payload_inj (h1.trans ((pay_eq.mpr heq_ev).trans h2.symm))

theorem mem_oneSet_iff {I : Obj.{0}} {x y : I} : HFinset.mem y (oneSet x) ↔ y = x := by
  unfold oneSet
  dsimp only
  set a := obj_single_tok I
  have h := a.choose_spec.choose_spec
  set t := exists_pay ((tok_payload x).trans h)
  have h1 : payload (pack (finsetTok (atStage h t.choose)) (fun k => {t.choose_spec.choose k})) =
      pay t.choose.stage (fun k => {t.choose_spec.choose k}) := payPack _ _
  obtain ⟨r, ys, hys⟩ := exists_pay ((tok_payload y).trans (atStage h t.choose))
  rw [memPay hys.symm (payAt h1 r)]
  constructor
  · intro hm
    exact payload_inj (hys.symm.trans ((pay_eq.mpr (hm.mono fun _ hk => Finset.mem_singleton.mp hk)).trans
      (payAt t.choose_spec.choose_spec.symm r).symm))
  · intro heq; subst heq
    exact (pay_eq.mp (hys.trans (payAt t.choose_spec.choose_spec.symm r))).mono fun _ hk => Finset.mem_singleton.mpr hk

theorem internal_oneSet (I : Obj.{0}) : IsInternal (A := I) (B := HFinset I) (oneSet (U := I)) := by
  obtain ⟨j, α, hI⟩ := obj_single_tok I
  let u : Arr I (HFinset I) := pack (arrTok hI (finsetTok hI)) (fun _ a => ({a} : Finset (α _)))
  have hu_pay : payload u = pay j (fun _ a => ({a} : Finset (α _))) := payPack _ _
  refine ⟨u, funext fun x => ?_⟩
  obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload x).trans hI)
  have hev := evalPay (finsetTok (atStage hI q)) (payAt hu_pay q) hxs.symm
  apply hfinset_ext x; intro y
  obtain ⟨r, ys, hys⟩ := exists_pay ((tok_payload y).trans (atStage hI q))
  have hmem_u : HFinset.mem y (ieval u x) ↔ ∀ᶠ k in base r.stage, ys k ∈ ({xs (r k)} : Finset (α (q (r k)))) :=
    memPay hys.symm (payAt hev r)
  have hmem_o : HFinset.mem y (oneSet x) ↔ y = x := mem_oneSet_iff
  rw [hmem_u, hmem_o]
  have hxy : y = x ↔ ∀ᶠ k in base r.stage, ys k = xs (r k) := by
    constructor
    · intro h; subst h; exact pay_eq.mp (hys.trans (payAt hxs.symm r))
    · intro h; exact payload_inj (hys.symm.trans ((pay_eq.mpr h).trans (payAt hxs.symm r).symm))
  rw [hxy]
  exact ⟨fun h => h.mono fun _ hk => Finset.mem_singleton.mpr hk,
    fun h => h.mono fun _ hk => Finset.mem_singleton.mp hk⟩

theorem internal_ite_obj {I J : Obj.{0}} (p : IPred I) {f g : I → J}
    (hf : IsInternal f) (hg : IsInternal g) :
    IsInternal (A := I) (B := J) (fun i => if Truth (ieval p i) then f i else g i) := by
  obtain ⟨uF, huF⟩ := hf; obtain ⟨uG, huG⟩ := hg
  obtain ⟨j0, α, β, hI, hJ⟩ := obj_pair_tok I J
  obtain ⟨r1, ps, hps⟩ := exists_pay ((tok_payload p).trans (arrTok hI (fixedTok Prop j0)))
  obtain ⟨r2, fs, hfs⟩ := exists_pay ((tok_payload uF).trans (arrTok (atStage hI r1) (atStage hJ r1)))
  obtain ⟨r3, gs, hgs⟩ := exists_pay ((tok_payload uG).trans (arrTok (atStage (atStage hI r1) r2) (atStage (atStage hJ r1) r2)))
  let hI' := atStage (atStage (atStage hI r1) r2) r3
  let hJ' := atStage (atStage (atStage hJ r1) r2) r3
  let arr : Arr I J := pack (arrTok hI' hJ')
    (fun k a => if ps (r2 (r3 k)) a then fs (r3 k) a else gs k a)
  have harr_pay : payload arr = pay r3.stage (fun k a => if ps (r2 (r3 k)) a then fs (r3 k) a else gs k a) := payPack _ _
  refine ⟨arr, funext fun i => ?_⟩
  obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
  have he_arr := evalPay (atStage hJ' q) (payAt harr_pay q) his.symm
  have he_p := fixedPay (evalPay (fixedTok Prop q.stage) (payAt (payAt (payAt hps.symm r2) r3) q) his.symm)
  have he_f := evalPay (atStage hJ' q) (payAt (payAt hfs.symm r3) q) his.symm
  have he_g := evalPay (atStage hJ' q) (payAt hgs.symm q) his.symm
  have htr : Truth (ieval p i) ↔ ∀ᶠ k in base q.stage, ps (r2 (r3 (q k))) (is k) := by
    rw [he_p]; unfold Truth
    have h1 : (germEquiv Prop (germ q.stage (fun k => ps (r2 (r3 (q k))) (is k)))).val = (gc Prop True).val ↔
        germ q.stage (fun k => ps (r2 (r3 (q k))) (is k)) = germ q.stage (fun _ => True) := by
      rw [show germ q.stage (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
        fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
    rw [h1, germ_eq]
    exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  by_cases hp : Truth (ieval p i)
  · rw [ite_eq_left hp, congrFun huF i]
    exact payload_inj (he_arr.trans ((pay_eq.mpr ((htr.mp hp).mono fun k hk => ite_eq_left hk)).trans he_f.symm)).symm
  · rw [ite_eq_right hp, congrFun huG i]
    have hnot : ∀ᶠ k in base q.stage, ¬ ps (r2 (r3 (q k))) (is k) :=
      ((Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
        (Eventually.of_forall fun k => Classical.em (ps (r2 (r3 (q k))) (is k)))).resolve_left (mt htr.mpr hp)
    exact payload_inj (he_arr.trans ((pay_eq.mpr (hnot.mono fun k hk => ite_eq_right hk)).trans he_g.symm)).symm

theorem internal_pred_eq {I J : Obj.{0}} {f g : I → J} (hf : IsInternal f) (hg : IsInternal g) :
    ∃ p : IPred I, ∀ i, Truth (ieval p i) ↔ f i = g i := by
  obtain ⟨uF, huF⟩ := hf; obtain ⟨uG, huG⟩ := hg
  obtain ⟨j0, α, β, hI, hJ⟩ := obj_pair_tok I J
  obtain ⟨r1, fs, hfs⟩ := exists_pay ((tok_payload uF).trans (arrTok hI hJ))
  obtain ⟨r2, gs, hgs⟩ := exists_pay ((tok_payload uG).trans (arrTok (atStage hI r1) (atStage hJ r1)))
  let hI' := atStage (atStage hI r1) r2
  let hJ' := atStage (atStage hJ r1) r2
  let p : IPred I := pack (arrTok hI' (fixedTok Prop r2.stage)) (fun k a => fs (r2 k) a = gs k a)
  have hp_pay : payload p = pay r2.stage (fun k a => fs (r2 k) a = gs k a) := payPack _ _
  refine ⟨p, fun i => ?_⟩
  obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
  have he_p := fixedPay (evalPay (fixedTok Prop q.stage) (payAt hp_pay q) his.symm)
  have he_f := evalPay (atStage hJ' q) (payAt (payAt hfs.symm r2) q) his.symm
  have he_g := evalPay (atStage hJ' q) (payAt hgs.symm q) his.symm
  have htr : Truth (ieval p i) ↔ ∀ᶠ k in base q.stage, fs (r2 (q k)) (is k) = gs (q k) (is k) := by
    rw [he_p]; unfold Truth
    have h1 : (germEquiv Prop (germ q.stage (fun k => fs (r2 (q k)) (is k) = gs (q k) (is k)))).val = (gc Prop True).val ↔
        germ q.stage (fun k => fs (r2 (q k)) (is k) = gs (q k) (is k)) = germ q.stage (fun _ => True) := by
      rw [show germ q.stage (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
        fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
    rw [h1, germ_eq]
    exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [htr, congrFun huF i, congrFun huG i]
  exact ⟨fun h => payload_inj (he_f.trans ((pay_eq.mpr h).trans he_g.symm)),
    fun h => pay_eq.mp (he_f.symm.trans ((congrArg payload h).trans he_g))⟩

theorem internal_and_pred {I : Obj.{0}} {c d : I → Prop}
    (hc : ∃ p : IPred I, ∀ i, Truth (ieval p i) ↔ c i)
    (hd : ∃ q : IPred I, ∀ i, Truth (ieval q i) ↔ d i) :
    ∃ r : IPred I, ∀ i, Truth (ieval r i) ↔ c i ∧ d i := by
  obtain ⟨p, hp⟩ := hc; obtain ⟨q, hq⟩ := hd
  obtain ⟨r, hr⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : Prop => a ∧ b) ⟨p, rfl⟩ ⟨q, rfl⟩
  refine ⟨r, fun i => ?_⟩
  rw [← hp i, ← hq i, ← congrFun hr i]
  obtain ⟨j, fp, fq, hfp, hfq⟩ := hy_pair_germ (ieval p i) (ieval q i)
  rw [← hfp, ← hfq, hyMap₂_germ]
  have ht (f : Sample → Prop) : Truth (germ j f) ↔ ∀ᶠ k in base j, f k := by
    unfold Truth
    have h1 : (germEquiv Prop (germ j f)).val = (gc Prop True).val ↔ germ j f = germ j (fun _ => True) := by
      rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
        fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
    rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [ht, ht, ht, Filter.eventually_and]

theorem internal_ite_pred {I J : Obj.{0}} {c : I → Prop} (hc : ∃ p : IPred I, ∀ i, Truth (ieval p i) ↔ c i)
    {f g : I → J} (hf : IsInternal f) (hg : IsInternal g) :
    IsInternal (A := I) (B := J) (fun i => if c i then f i else g i) := by
  obtain ⟨p, hp⟩ := hc
  have h := internal_ite_obj p hf hg
  have heq : (fun i => if Truth (ieval p i) then f i else g i) = fun i => if c i then f i else g i :=
    funext fun i => by by_cases hci : c i <;> simp [hp i, hci]
  rwa [heq] at h

theorem internal_ite_real_pred {I : Obj.{0}} {c : I → Prop} (hc : ∃ p : IPred I, ∀ i, Truth (ieval p i) ↔ c i)
    {f g : I → Hy ℝ} (hf : IsInternal (A := I) (B := fixed ℝ) f) (hg : IsInternal (A := I) (B := fixed ℝ) g) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => if c i then f i else g i) :=
  internal_ite_pred (J := fixed ℝ) hc hf hg

theorem internal_arr_eval {I A B : Obj.{0}} {f : I → Arr A B} {a : I → A}
    (hf : IsInternal f) (ha : IsInternal a) :
    IsInternal (A := I) (B := B) (fun i => ieval (f i) (a i)) := by
  obtain ⟨uF, huF⟩ := hf; obtain ⟨uA, huA⟩ := ha
  obtain ⟨j0, α, hI⟩ := obj_single_tok I
  obtain ⟨j1, β, γ, hA, hB⟩ := obj_pair_tok A B
  let j := j0.joint j1
  let q0 := Reidx.grow (Stage.le_joint_left j0 j1)
  let q1 := Reidx.grow (Stage.le_joint_right j0 j1)
  let hIj := atStage hI q0; let hAj := atStage hA q1; let hBj := atStage hB q1
  obtain ⟨r1, fs, hfs⟩ := exists_pay ((tok_payload uF).trans (arrTok hIj (arrTok hAj hBj)))
  obtain ⟨r2, as', has'⟩ := exists_pay ((tok_payload uA).trans (arrTok (atStage hIj r1) (atStage hAj r1)))
  let hI' := atStage (atStage hIj r1) r2
  let hB' := atStage (atStage hBj r1) r2
  let w : Arr I B := pack (arrTok hI' hB') (fun k x => fs (r2 k) x (as' k x))
  have hw_pay : payload w = pay r2.stage (fun k x => fs (r2 k) x (as' k x)) := payPack _ _
  refine ⟨w, funext fun i => ?_⟩
  obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
  have hew := evalPay (atStage hB' q) (payAt hw_pay q) his.symm
  have hef := evalPay (arrTok (atStage (atStage (atStage hAj r1) r2) q) (atStage hB' q))
    (payAt (payAt hfs.symm r2) q) his.symm
  have hea := evalPay (atStage (atStage (atStage hAj r1) r2) q) (payAt has'.symm q) his.symm
  have hefa := evalPay (atStage hB' q) hef hea
  rw [congrFun huF i, congrFun huA i]
  exact payload_inj (hew.trans hefa.symm).symm

theorem internal_hFinOfClamp (n : Hy ℕ) :
    IsInternal (A := fixed ℕ) (B := HFin (n + 1)) (fun j => hFinOfClamp n j) := by
  obtain ⟨j, fn, hfn⟩ := hy_single_germ n
  have hn1 : n + 1 = germ j (fun k => fn k + 1) := by
    rw [← hfn, show (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
    exact hyMap₂_germ (· + ·) j fn (fun _ => 1)
  let u : Arr (fixed ℕ) (HFin (n + 1)) :=
    pack (arrTok (fixedTok ℕ j) (fin_token hn1))
      (fun k (m : ℕ) => (⟨min m (fn k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (fn k + 1)))
  have hu_pay : payload u = pay j
      (fun k (m : ℕ) => (⟨min m (fn k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (fn k + 1))) := payPack _ _
  refine ⟨u, funext fun x => ?_⟩
  apply hFin_val_inj
  rw [hFinOfClamp_val]
  obtain ⟨q, fx, hfx⟩ := exists_pay ((tok_payload (I := fixed ℕ) x).trans (fixedTok ℕ j))
  have hx_eq : x = germ q.stage fx := fixedPay (x := (x : fixed ℕ)) hfx.symm
  have hev := evalPay (fin_token (reindexNat hn1 q)) (payAt hu_pay q) hfx.symm
  rw [valPay (reindexNat hn1 q) hev, hx_eq, reindexGermP hfn.symm q]
  exact hyMap₂_germ min q.stage fx (fun k => fn (q k))

theorem internal_real_abs {I : Obj.{0}} {f : I → Hy ℝ} (hf : IsInternal (A := I) (B := fixed ℝ) f) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => |f i|) := by
  have h := unaryInternalP (fun x : ℝ => |x|) hf
  have heq : (fun i => hyMap (fun x : ℝ => |x|) (f i)) = fun i => |f i| := funext fun i => by
    obtain ⟨j, fi, hfi⟩ := hy_single_germ (f i)
    rw [← hfi]
    change hyMap (fun x : ℝ => |x|) (germ j fi) = hyMap₂ max (germ j fi) (hyMap Neg.neg (germ j fi))
    rw [hyMap_germ, hyMap_germ, hyMap₂_germ]
    exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)
  rwa [heq] at h

theorem internal_real_min {I : Obj.{0}} {f g : I → Hy ℝ}
    (hf : IsInternal (A := I) (B := fixed ℝ) f) (hg : IsInternal (A := I) (B := fixed ℝ) g) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => min (f i) (g i)) :=
  ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => min x y) hf hg

theorem internal_real_max {I : Obj.{0}} {f g : I → Hy ℝ}
    (hf : IsInternal (A := I) (B := fixed ℝ) f) (hg : IsInternal (A := I) (B := fixed ℝ) g) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => max (f i) (g i)) :=
  ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => max x y) hf hg

theorem internal_real_add {I : Obj.{0}} {f g : I → Hy ℝ}
    (hf : IsInternal (A := I) (B := fixed ℝ) f) (hg : IsInternal (A := I) (B := fixed ℝ) g) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => f i + g i) :=
  ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) hf hg

theorem internal_real_sub {I : Obj.{0}} {f g : I → Hy ℝ}
    (hf : IsInternal (A := I) (B := fixed ℝ) f) (hg : IsInternal (A := I) (B := fixed ℝ) g) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => f i - g i) :=
  ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y) hf hg

theorem internal_real_mul {I : Obj.{0}} {f g : I → Hy ℝ}
    (hf : IsInternal (A := I) (B := fixed ℝ) f) (hg : IsInternal (A := I) (B := fixed ℝ) g) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => f i * g i) :=
  ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x * y) hf hg

theorem internal_real_sq {I : Obj.{0}} {f : I → Hy ℝ}
    (hf : IsInternal (A := I) (B := fixed ℝ) f) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => f i ^ 2) := by
  have heq : (fun i => f i ^ 2) = fun i => f i * f i := funext fun i => sq (f i)
  rw [heq]; exact internal_real_mul hf hf

theorem internal_hintToReal {I : Obj.{0}} {f : I → Hy ℤ}
    (hf : IsInternal (A := I) (B := fixed ℤ) f) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => hintToReal (f i)) :=
  unaryInternalP (fun z : ℤ => (z : ℝ)) hf

end InternalHelpers

/-! ## 2. `LegalRayFam` and Product-Lab `Approx` Bridge -/

section LegalRayFamSec
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

/-- Joint legality of a family of rays `f : I → E.Ray`.
    On `room Ω pos`, this is definitionally equal to `Flag.LegalField`. -/
def LegalRayFam {I : Obj.{0}} (f : I → E.Ray) : Prop :=
  ∀ (Q : Probe) (v : Q → I) (l : Q → E.Ω),
    IsInternal (A := Q.obj) v → IsInternal (A := Q.obj) l →
    Plot (I := Q) (fun q => fun t : fixed ℝ => (f (v q) (l q)).cut t) ∧
    ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
      (fun q => (s q).points) ∧ ∀ q, Grained (f (v q) (l q)).cut (s q)

theorem LegalRayFam.comp {I J : Obj.{0}} {f : I → E.Ray} (hf : LegalRayFam f)
    {g : J → I} (hg : IsInternal g) : LegalRayFam (fun j => f (g j)) :=
  fun Q v l hv hl => hf Q (fun q => g (v q)) l (internalComp hg hv) hl

theorem LegalRayFam.const {I : Obj.{0}} (X : E.Ray) : LegalRayFam (fun _ : I => X) :=
  fun Q _ l _ ⟨u, hu⟩ => by rw [hu]; exact X.legal Q u

theorem LegalRayFam.ite_pred {I : Obj.{0}} {c : I → Prop}
    (hc : ∃ p : IPred I, ∀ i, Truth (ieval p i) ↔ c i)
    {f g : I → E.Ray} (hf : LegalRayFam f) (hg : LegalRayFam g) :
    LegalRayFam (fun i => if c i then f i else g i) := by
  intro Q v l hv hl
  obtain ⟨p, hp⟩ := hc
  obtain ⟨up, hup⟩ := internalComp ⟨p, rfl⟩ hv
  obtain ⟨hf_pl, sf, hsf_int, hsf_gr⟩ := hf Q v l hv hl
  obtain ⟨hg_pl, sg, hsg_int, hsg_gr⟩ := hg Q v l hv hl
  have htr (q : Q) : Truth (ieval up q) ↔ c (v q) := by
    rw [← congrFun hup q]; exact hp (v q)
  refine ⟨fun P w t ht => ?_, fun q => if c (v q) then sf q else sg q, ?_, fun q => ?_⟩
  · obtain ⟨upP, hupP⟩ := internalComp ⟨up, rfl⟩ ⟨w, rfl⟩
    have h1 := hf_pl P w t ht
    have h2 := hg_pl P w t ht
    refine C.zoneSpace.patch upP h1 h2 (fun a ha => ?_) (fun a ha => ?_)
    · have hca : c (v (ieval w a)) := (htr (ieval w a)).mp (by rwa [← congrFun hupP a] at ha)
      dsimp only; rw [ite_eq_left hca]
    · have hnca : ¬ c (v (ieval w a)) := fun h => ha (by rw [← congrFun hupP a]; exact (htr (ieval w a)).mpr h)
      dsimp only; rw [ite_eq_right hnca]
  · have h := internal_ite_obj up hsf_int hsg_int
    have heq : (fun q => if Truth (ieval up q) then (sf q).points else (sg q).points) =
        fun q => (if c (v q) then sf q else sg q).points := funext fun q => by
      by_cases hcq : c (v q) <;> simp [htr q, hcq]
    rwa [heq] at h
  · dsimp only
    by_cases hcq : c (v q)
    · rw [ite_eq_left hcq, ite_eq_left hcq]; exact hsf_gr q
    · rw [ite_eq_right hcq, ite_eq_right hcq]; exact hsg_gr q

set_option maxHeartbeats 600000 in
/-- Bending a legal ray family by a parametric family of curves `c : I → Curve G`. -/
theorem LegalRayFam.bend_param {I : Obj.{0}} {f : I → E.Ray} (hf : LegalRayFam f)
    (c : I → Curve G)
    (hc_int : ∀ (I0 : Obj.{0}) (vi : I0 → I) (t : I0 → fixed ℝ),
      IsInternal (A := I0) vi → IsInternal (A := I0) t →
      IsInternal (A := I0) (B := fixed ℝ) (fun p => (c (vi p)).run (t p))) :
    LegalRayFam (fun i => (f i).bend (c i)) := by
  intro Q v l hv hl
  obtain ⟨hf_pl, s, hs_int, hs_gr⟩ := hf Q v l hv hl
  have hgr_pts : ∃ (s' : Q → W3.Grain G),
      IsInternal (A := Q.obj) (B := HFinset (fixed ℝ)) (fun q => (s' q).points) ∧
      ∀ q, Grained (((f (v q)).bend (c (v q))) (l q)).cut (s' q) := by
    obtain ⟨uS, huS⟩ := hs_int
    obtain ⟨j0, α, hQ⟩ := obj_single_tok Q.obj
    have hc_P := hc_int (ProdObj Q.obj (fixed ℝ)) (fun p => v (left p)) (fun p => right p)
      (internalComp hv in_left) in_right
    obtain ⟨uC, huC⟩ := internalComp hc_P (zip_internal (StackOps.internal_ifst Q.obj (fixed ℝ))
      (StackOps.internal_isnd Q.obj (fixed ℝ)))
    obtain ⟨r1, ss, hss⟩ := exists_pay ((tok_payload uS).trans (arrTok hQ (finsetTok (fixedTok ℝ j0))))
    obtain ⟨r2, cs, hcs⟩ := exists_pay ((tok_payload uC).trans
      (arrTok (prodTok (atStage hQ r1) (fixedTok ℝ r1.stage)) (fixedTok ℝ r1.stage)))
    let hQ' := atStage (atStage hQ r1) r2
    let uImg : Arr Q.obj (HFinset (fixed ℝ)) :=
      pack (arrTok hQ' (finsetTok (fixedTok ℝ r2.stage)))
        (fun k a => (ss (r2 k) a).image (fun x => cs k (a, x)))
    have huImg_pay : payload uImg = pay r2.stage (fun k a => (ss (r2 k) a).image (fun x => cs k (a, x))) :=
      payPack _ _
    have hmem_img (q : Q) (y : Hy ℝ) :
        HFinset.mem y (ieval uImg q) ↔ ∃ x : Hy ℝ, HFinset.mem x (s q).points ∧ (c (v q)).run x = y := by
      obtain ⟨r3, qs, hqs⟩ := exists_pay ((tok_payload q).trans hQ')
      have hev_img := evalPay (finsetTok (fixedTok ℝ r3.stage)) (payAt huImg_pay r3) hqs.symm
      have hev_s := evalPay (finsetTok (fixedTok ℝ r3.stage)) (payAt (payAt hss.symm r2) r3) hqs.symm
      have hsq_eq : (s q).points = ieval uS q := congrFun huS q
      constructor
      · intro hy
        obtain ⟨r4, ys, hys⟩ := exists_pay ((tok_payload (I := fixed ℝ) y).trans (fixedTok ℝ r3.stage))
        have hmem := (memPay (x := (y : fixed ℝ)) hys.symm (payAt hev_img r4)).mp hy
        have hex : ∀ᶠ k in base r4.stage, ∃ x ∈ ss (r2 (r3 (r4 k))) (qs (r4 k)), cs (r3 (r4 k)) (qs (r4 k), x) = ys k :=
          hmem.mono fun k hk => Finset.mem_image.mp hk
        obtain ⟨r5, _, hok⟩ := reindex_of_eventually hex
        let r' := r4.comp r5
        choose xs hxs_mem hxs_eq using hok
        let x : Hy ℝ := germ r'.stage xs
        refine ⟨x, ?_, ?_⟩
        · rw [hsq_eq]
          exact (memPay (x := (x : fixed ℝ)) (payFixed x rfl) (payAt hev_s r')).mpr (Eventually.of_forall hxs_mem)
        · have hev_c := fixedPay (evalPay (fixedTok ℝ r'.stage) (payAt hcs.symm (r3.comp r'))
            (Rep.pair (j := r'.stage) (payAt hqs.symm r') (payFixed x rfl)))
          have hcv : (c (v q)).run x = ieval uC (ipair q x) := by
            have h1 := congrFun huC (ipair q x)
            rw [ifst_ipair, isnd_ipair] at h1
            have h2 := congrFun hc_P.choose_spec (zip q x)
            rw [left_zip, right_zip] at h2
            rw [left_zip, right_zip] at h1
            exact h1
          rw [hcv, hev_c, fixedPay (x := (y : fixed ℝ)) (payAt hys.symm r5)]
          exact germ_eq.mpr (Eventually.of_forall hxs_eq)
      · rintro ⟨x, hx, rfl⟩
        rw [hsq_eq] at hx
        obtain ⟨r4, xs, hxs⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ r3.stage))
        have hmem := (memPay (x := (x : fixed ℝ)) hxs.symm (payAt hev_s r4)).mp hx
        have hev_c := fixedPay (evalPay (fixedTok ℝ r4.stage) (payAt hcs.symm (r3.comp r4))
          (Rep.pair (j := r4.stage) (payAt hqs.symm r4) hxs.symm))
        have hcv : (c (v q)).run x = ieval uC (ipair q x) := by
          have h1 := congrFun huC (ipair q x)
          rw [ifst_ipair, isnd_ipair, left_zip, right_zip] at h1
          exact h1
        rw [hcv, hev_c]
        exact (memPay (x := (germ r4.stage (fun k => cs (r3 (r4 k)) (qs (r4 k), xs k)) : fixed ℝ))
          (payFixed _ rfl) (payAt hev_img r4)).mpr (hmem.mono fun k hk => Finset.mem_image_of_mem _ hk)
    have hlight_img (q : Q) : Light G (ieval uImg q) := by
      refine ⟨?_⟩
      obtain ⟨r3, qs, hqs⟩ := exists_pay ((tok_payload q).trans hQ')
      have hev_img := evalPay (finsetTok (fixedTok ℝ r3.stage)) (payAt huImg_pay r3) hqs.symm
      have hev_s := evalPay (finsetTok (fixedTok ℝ r3.stage)) (payAt (payAt hss.symm r2) r3) hqs.symm
      have hcard_le : hnatToReal (HFinset.card (ieval uImg q)) ≤ hnatToReal (HFinset.card (s q).points) := by
        rw [congrFun huS q, cardPay (fixedTok ℝ r3.stage) hev_img, cardPay (fixedTok ℝ r3.stage) hev_s,
          hnatToReal, hnatToReal, hyMap_germ, hyMap_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by exact_mod_cast Finset.card_image_le)
      obtain ⟨n, hn⟩ := mod_iff.mp (s q).light.1
      exact mod_iff.mpr ⟨n, by rw [abs_of_nonneg (real_nat_nn _)]; exact hcard_le.trans ((le_abs_self _).trans hn)⟩
    let s' (q : Q) : W3.Grain G :=
      ⟨ieval uImg q, hlight_img q, by
        obtain ⟨x0, hx0⟩ := (s q).nonempty
        exact ⟨(c (v q)).run x0, (hmem_img q _).mpr ⟨x0, hx0, rfl⟩⟩,
       fun {y} hy => by
        obtain ⟨x, hx, rfl⟩ := (hmem_img q y).mp hy
        exact (c (v q)).mod ((s q).mod hx)⟩
    refine ⟨s', ⟨uImg, rfl⟩, fun q => ?_⟩
    have hgr_orig := hs_gr q
    have hanti : Antitone ((f (v q) (l q)).cut) := (f (v q) (l q)).antitone
    have hres_le (t : Hy ℝ) (U : (E.V (l q)).Sub) :
        (((f (v q)).bend (c (v q))) (l q)).cut t ≤ U ↔ ∀ x, t ≤ (c (v q)).run x → (f (v q) (l q)).cut x ≤ U :=
      cut_flagRescore_le (X := f (v q) (l q)) (f := (c (v q)).run) (hf_mono := (c (v q)).mono)
        (hf_mod := fun hx => (c (v q)).mod hx) (hf_int := (c (v q)).internal)
    have hle_res (t : Hy ℝ) {x : Hy ℝ} (h : t ≤ (c (v q)).run x) :
        (f (v q) (l q)).cut x ≤ (((f (v q)).bend (c (v q))) (l q)).cut t :=
      le_cut_flagRescore (X := f (v q) (l q)) (f := (c (v q)).run) (hf_mono := (c (v q)).mono)
        (hf_mod := fun hx => (c (v q)).mod hx) (hf_int := (c (v q)).internal) h
    constructor
    · intro t u htu
      rw [hres_le]
      intro x hx
      by_cases hfull : ∀ p, HFinset.mem p (s q).points → x ≤ p
      · have htop : (f (v q) (l q)).cut x = ⊤ := hgr_orig.full hfull
        rw [htop]
        have hlo_mem : HFinset.mem (grainLo (s q)) (s q).points := grainLo_mem (s q)
        have hu_lo : u ≤ (c (v q)).run (grainLo (s q)) :=
          htu _ ((hmem_img q _).mpr ⟨_, hlo_mem, rfl⟩) (hx.trans ((c (v q)).mono (hfull _ hlo_mem)))
        have hcut_lo : (f (v q) (l q)).cut (grainLo (s q)) = ⊤ := hgr_orig.full fun z hz => grainLo_le hz
        exact hcut_lo ▸ hle_res u hu_lo
      · push Not at hfull
        by_cases hempty : ∀ p, HFinset.mem p (s q).points → p < x
        · rw [hgr_orig.empty hempty]; exact bot_le
        · push Not at hempty
          obtain ⟨r, xs, hxs⟩ := exists_pay ((tok_payload (s q).points).trans (finsetTok (fixedTok ℝ Stage.first)))
          obtain ⟨r2, xr, hxr⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ r.stage))
          have hxr_eq : x = germ r2.stage xr := fixedPay (x := (x : fixed ℝ)) hxr.symm
          have hex : ∀ᶠ k in base r2.stage, ∃ p ∈ xs (r2 k), xr k ≤ p := by
            obtain ⟨p0, hp0_mem, hp0_le⟩ := hempty
            obtain ⟨r3, p0s, hp0s⟩ := exists_pay ((tok_payload (I := fixed ℝ) p0).trans (fixedTok ℝ r2.stage))
            have hp0_eq : p0 = germ r3.stage p0s := fixedPay (x := (p0 : fixed ℝ)) hp0s.symm
            have hm3 := (memPay (x := (p0 : fixed ℝ)) hp0s.symm (payAt (payAt hxs.symm r2) r3)).mp hp0_mem
            have hle3 : ∀ᶠ k in base r3.stage, xr (r3 k) ≤ p0s k := by
              rw [reindexGermP hxr_eq r3, hp0_eq] at hp0_le; exact (hyPred₂_iff (· ≤ ·)).mp hp0_le
            have h3 : ∀ᶠ k in base r3.stage, ∃ p ∈ xs (r2 (r3 k)), xr (r3 k) ≤ p :=
              (hm3.and hle3).mono fun k ⟨hm, hl⟩ => ⟨p0s k, hm, hl⟩
            exact ((Ultrafilter.eventually_or (f := uf.map (trim r2.stage))).mp
              (Eventually.of_forall fun k => Classical.em (∃ p ∈ xs (r2 k), xr k ≤ p))).resolve_right (fun hno => by
                have hno_eq : germ r2.stage (fun k => ¬ ∃ p ∈ xs (r2 k), xr k ≤ p) = germ r2.stage (fun _ => True) :=
                  germ_eq.mpr (hno.mono fun _ h => eq_true h)
                have hno3 : ∀ᶠ k in base r3.stage, ¬ ∃ p ∈ xs (r2 (r3 k)), xr (r3 k) ≤ p :=
                  (germ_eq.mp ((congrArg (germEquiv Prop).symm (g_reidx r3 _)).trans
                    (hno_eq.trans (congrArg (germEquiv Prop).symm (g_reidx r3 _)).symm))).mono fun _ h => of_eq_true h
                obtain ⟨_, ⟨ha, hb⟩⟩ := (h3.and hno3).exists
                exact hb ha)
          obtain ⟨r3, _, hok⟩ := reindex_of_eventually hex
          let r' := r2.comp r3
          let mins : Sample → ℝ := fun k =>
            let S := (xs (r' k)).filter (fun p => xr (r3 k) ≤ p)
            S.min' (by obtain ⟨p, hp1, hp2⟩ := hok k; exact ⟨p, Finset.mem_filter.mpr ⟨hp1, hp2⟩⟩)
          let y : Hy ℝ := germ r3.stage mins
          have hy_mem : HFinset.mem y (s q).points := by
            refine (memPay (x := (y : fixed ℝ)) (payFixed y rfl) (payAt (payAt hxs.symm r2) r3)).mpr ?_
            exact Eventually.of_forall fun k => (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
          have hxy : x ≤ y := by
            rw [reindexGermP hxr_eq r3]
            exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => (Finset.mem_filter.mp (Finset.min'_mem _ _)).2)
          have hy_min : ∀ p, HFinset.mem p (s q).points → x ≤ p → y ≤ p := by
            intro p hp hxp
            obtain ⟨r4, ps, hps⟩ := exists_pay ((tok_payload (I := fixed ℝ) p).trans (fixedTok ℝ r3.stage))
            have hp_eq : p = germ r4.stage ps := fixedPay (x := (p : fixed ℝ)) hps.symm
            have hpm := (memPay (x := (p : fixed ℝ)) hps.symm (payAt (payAt (payAt hxs.symm r2) r3) r4)).mp hp
            have hple : ∀ᶠ k in base r4.stage, xr (r3 (r4 k)) ≤ ps k := by
              rw [reindexGermP hxr_eq (r3.comp r4), hp_eq] at hxp; exact (hyPred₂_iff (· ≤ ·)).mp hxp
            rw [reindexGermP (show y = germ r3.stage mins from rfl) r4, hp_eq]
            exact (hyPred₂_iff (· ≤ ·)).mpr ((hpm.and hple).mono fun k ⟨hm, hl⟩ =>
              Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hm, hl⟩))
          have huy : u ≤ (c (v q)).run y :=
            htu _ ((hmem_img q _).mpr ⟨y, hy_mem, rfl⟩) (hx.trans ((c (v q)).mono hxy))
          exact (hgr_orig.le hy_min).trans (hle_res u huy)
    · intro t ht
      by_cases hne : ∃ p, HFinset.mem p (s q).points
      · have hlo_mem : HFinset.mem (grainLo (s q)) (s q).points := grainLo_mem (s q)
        have htle : t ≤ (c (v q)).run (grainLo (s q)) := ht _ ((hmem_img q _).mpr ⟨_, hlo_mem, rfl⟩)
        have htop : (f (v q) (l q)).cut (grainLo (s q)) = ⊤ := hgr_orig.full fun z hz => grainLo_le hz
        exact top_unique (htop ▸ hle_res t htle)
      · -- No points in `s q` -> `f (v q) (l q)` has `cut x = ⊤` for all `x`!
        have htop_all : ∀ x, (f (v q) (l q)).cut x = ⊤ := fun x => hgr_orig.full fun p hp => (hne ⟨p, hp⟩).elim
        have hbot_all : ∀ x, (f (v q) (l q)).cut x = ⊥ := fun x => hgr_orig.empty fun p hp => (hne ⟨p, hp⟩).elim
        have htb : (⊤ : (E.V (l q)).Sub) = ⊥ := (htop_all 0).symm.trans (hbot_all 0)
        exact top_unique (by rw [htb]; exact bot_le)
    · intro t ht
      apply bot_unique
      rw [hres_le]
      intro x hx
      have hempty : ∀ p, HFinset.mem p (s q).points → p < x := by
        intro p hp
        have hlt : (c (v q)).run p < t := ht _ ((hmem_img q _).mpr ⟨p, hp, rfl⟩)
        by_contra hle; push Not at hle
        exact not_lt_of_ge (hx.trans ((c (v q)).mono hle)) hlt
      rw [hgr_orig.empty hempty]
  obtain ⟨s', hs'_int, hs'_gr⟩ := hgr_pts
  refine ⟨fun P w t ht => ?_, s', hs'_int, hs'_gr⟩
  -- For Plot of `cut t` of `flagRescore`: use `subJoin` over `s q`!
  -- Wait: for each `q`, `((f (v q)).bend (c (v q))) (l q)` has grain `s' q` and its cuts are
  -- `flagRescore_cut`, which equals `subJoin` over `x ∈ (s q).points` with `t ≤ c (v q) x`!
  -- Actually, `flagRescore` itself already has `Plot` via `C.legal_subJoin` if we do it uniformly, OR
  -- wait: `flagRescore` in `M03cFlagCombine` uses `Frame.Code` or `flagRescore_legal`!
  -- Let's check: how does `Ray.bend` prove `legal` in `M05aLabRay`?!
  -- `Ray.bend` works on a SINGLE ray; here `c (v q)` depends on `q`!
  -- Wait: we ONLY need `flagRescore` on `f (v q) (l q)` with grain `s q`:
  -- For every `p : P`, let `q = ieval w p`. On `s q`, the cut at `t p` is `⨆ {x ∈ s q | t p ≤ c (v q) x}, (f (v q) (l q)).cut x`
  -- Wait: since `cut` is antitone, that supremum is literally `(f (v q) (l q)).cut (min {x ∈ s q | t p ≤ c (v q) x})` (or `⊥` if empty)!
  -- AND THAT MINIMUM IS AN INTERNAL `P → fixed ℝ` FUNCTION!!
  -- WHOA!! Because `cut` is antitone, `flagRescore X c` at `t` is literally:
  -- `if (∃ x ∈ s q, t ≤ c x) then X.cut (min {x ∈ s q | t ≤ c x}) else ⊥`!!
  -- Let's check! If `t ≤ c x` for some `x ∈ s q`, let `x0 = min {x ∈ s q | t ≤ c x}`.
  -- Then `t ≤ c x0`, so `X.cut x0 ≤ (X.bend c).cut t`.
  -- Conversely, for ANY `y` with `t ≤ c y`:
  --   - if `∀ p ∈ s q, p < y`, `X.cut y = ⊥ ≤ X.cut x0`;
  --   - if `∃ p ∈ s q, y ≤ p`, then `t ≤ c y ≤ c p`, so `x0 ≤ p` for every `p ∈ s q` with `y ≤ p`, hence `X.cut y ≤ X.cut x0` by `Grained.le`!
  -- Wait: what if `s q` is empty (`∀ p ∈ s q, False`)? Then `⊤ = ⊥` in `E.V (l q)`, so `X.cut t = ⊥` everywhere!
  -- OH!! THAT PROVES `Plot` IN 25 LINES USING ONLY `hf_pl` AND `C.zoneSpace.patch`!!
  obtain ⟨uS, huS⟩ := hs_int
  obtain ⟨sw, hsw⟩ := internalComp (A := P.obj) (B := Q.obj) (C := HFinset (fixed ℝ)) ⟨uS, rfl⟩ ⟨w, rfl⟩
  have hvw_int : IsInternal (A := P.obj) (B := I) (fun a => v (ieval w a)) :=
    internalComp (A := P.obj) (B := Q.obj) (C := I) hv ⟨w, rfl⟩
  have hc_P2 := hc_int (ProdObj P.obj (fixed ℝ)) (fun a => v (ieval w (left a))) (fun a => right a)
    (internalComp (A := ProdObj P.obj (fixed ℝ)) (B := P.obj) (C := I) hvw_int (in_left (I := P.obj) (J := fixed ℝ)))
    (in_right (I := P.obj) (J := fixed ℝ))
  obtain ⟨uC, huC⟩ := internalComp hc_P2 (zip_internal (StackOps.internal_ifst P.obj (fixed ℝ))
    (StackOps.internal_isnd P.obj (fixed ℝ)))
  obtain ⟨j0, α, hP⟩ := obj_single_tok P.obj
  obtain ⟨r1, ss, hss⟩ := exists_pay ((tok_payload sw).trans (arrTok hP (finsetTok (fixedTok ℝ j0))))
  obtain ⟨r2, ts, hts⟩ := exists_pay ((tok_payload ht.choose).trans (arrTok (atStage hP r1) (fixedTok ℝ r1.stage)))
  obtain ⟨r3, cs, hcs⟩ := exists_pay ((tok_payload uC).trans
    (arrTok (prodTok (atStage (atStage hP r1) r2) (fixedTok ℝ r2.stage)) (fixedTok ℝ r2.stage)))
  let hP' := atStage (atStage (atStage hP r1) r2) r3
  let hasPt : IPred P.obj := pack (arrTok hP' (fixedTok Prop r3.stage))
    (fun k a => ∃ x ∈ ss (r2 (r3 k)) a, ts (r3 k) a ≤ cs k (a, x))
  have hhasPt_pay : payload hasPt = pay r3.stage (fun k a => ∃ x ∈ ss (r2 (r3 k)) a, ts (r3 k) a ≤ cs k (a, x)) :=
    payPack _ _
  let minPt : Arr P.obj (fixed ℝ) := pack (arrTok hP' (fixedTok ℝ r3.stage))
    (fun k a =>
      let S := (ss (r2 (r3 k)) a).filter (fun x => ts (r3 k) a ≤ cs k (a, x))
      if h : S.Nonempty then S.min' h else 0)
  have hminPt_pay : payload minPt = pay r3.stage (fun k a =>
      let S := (ss (r2 (r3 k)) a).filter (fun x => ts (r3 k) a ≤ cs k (a, x))
      if h : S.Nonempty then S.min' h else 0) := payPack _ _
  have hhas_iff (p : P) : Truth (ieval hasPt p) ↔
      ∃ x : Hy ℝ, HFinset.mem x (s (ieval w p)).points ∧ t p ≤ (c (v (ieval w p))).run x := by
    obtain ⟨q, ps, hps⟩ := exists_pay ((tok_payload p).trans hP')
    have he_hp := fixedPay (evalPay (fixedTok Prop q.stage) (payAt hhasPt_pay q) hps.symm)
    have he_s := evalPay (finsetTok (fixedTok ℝ q.stage)) (payAt (payAt (payAt hss.symm r2) r3) q) hps.symm
    have he_t := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt hts.symm r3) q) hps.symm)
    have htp : t p = ieval ht.choose p := congrFun ht.choose_spec p
    have hsp : (s (ieval w p)).points = ieval sw p := by rw [← congrFun hsw p]; exact congrFun huS (ieval w p)
    have htr : Truth (ieval hasPt p) ↔ ∀ᶠ k in base q.stage,
        ∃ x ∈ ss (r2 (r3 (q k))) (ps k), ts (r3 (q k)) (ps k) ≤ cs (q k) (ps k, x) := by
      rw [he_hp]; unfold Truth
      have h1 : (germEquiv Prop (germ q.stage (fun k => ∃ x ∈ ss (r2 (r3 (q k))) (ps k), ts (r3 (q k)) (ps k) ≤ cs (q k) (ps k, x)))).val =
          (gc Prop True).val ↔
          germ q.stage (fun k => ∃ x ∈ ss (r2 (r3 (q k))) (ps k), ts (r3 (q k)) (ps k) ≤ cs (q k) (ps k, x)) =
          germ q.stage (fun _ => True) := by
        rw [show germ q.stage (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
        exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
          fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
      rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
    rw [htr]
    constructor
    · intro hex
      obtain ⟨r4, _, hok⟩ := reindex_of_eventually hex
      choose xs hxs1 hxs2 using hok
      let x : Hy ℝ := germ r4.stage xs
      refine ⟨x, ?_, ?_⟩
      · rw [hsp]; exact (memPay (x := (x : fixed ℝ)) (payFixed x rfl) (payAt he_s r4)).mpr (Eventually.of_forall hxs1)
      · have hev_c := fixedPay (evalPay (fixedTok ℝ r4.stage) (payAt hcs.symm (q.comp r4))
          (Rep.pair (j := r4.stage) (payAt hps.symm r4) (payFixed x rfl)))
        have hcv : (c (v (ieval w p))).run x = ieval uC (ipair p x) := by
          have h1 := congrFun huC (ipair p x)
          rw [ifst_ipair, isnd_ipair, left_zip, right_zip] at h1
          exact h1
        rw [htp, reindexGermP he_t r4, hcv, hev_c]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall hxs2)
    · rintro ⟨x, hx, htx⟩
      rw [hsp] at hx
      obtain ⟨r4, xs, hxs⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ q.stage))
      have hm4 := (memPay (x := (x : fixed ℝ)) hxs.symm (payAt he_s r4)).mp hx
      have hev_c := fixedPay (evalPay (fixedTok ℝ r4.stage) (payAt hcs.symm (q.comp r4))
        (Rep.pair (j := r4.stage) (payAt hps.symm r4) hxs.symm))
      have hcv : (c (v (ieval w p))).run x = ieval uC (ipair p x) := by
        have h1 := congrFun huC (ipair p x)
        rw [ifst_ipair, isnd_ipair, left_zip, right_zip] at h1
        exact h1
      rw [htp, reindexGermP he_t r4, hcv, hev_c] at htx
      have hle4 := (hyPred₂_iff (· ≤ ·)).mp htx
      have h4 : ∀ᶠ k in base r4.stage, ∃ x ∈ ss (r2 (r3 (q (r4 k)))) (ps (r4 k)),
          ts (r3 (q (r4 k))) (ps (r4 k)) ≤ cs (q (r4 k)) (ps (r4 k), x) :=
        (hm4.and hle4).mono fun k ⟨h1, h2⟩ => ⟨xs k, h1, h2⟩
      exact ((Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
        (Eventually.of_forall fun k => Classical.em _)).resolve_right (fun hno => by
          have hno_eq : germ q.stage (fun k => ¬ ∃ x ∈ ss (r2 (r3 (q k))) (ps k),
              ts (r3 (q k)) (ps k) ≤ cs (q k) (ps k, x)) = germ q.stage (fun _ => True) :=
            germ_eq.mpr (hno.mono fun _ h => eq_true h)
          have hno4 : ∀ᶠ k in base r4.stage, ¬ ∃ x ∈ ss (r2 (r3 (q (r4 k)))) (ps (r4 k)),
              ts (r3 (q (r4 k))) (ps (r4 k)) ≤ cs (q (r4 k)) (ps (r4 k), x) :=
            (germ_eq.mp ((congrArg (germEquiv Prop).symm (g_reidx r4 _)).trans
              (hno_eq.trans (congrArg (germEquiv Prop).symm (g_reidx r4 _)).symm))).mono fun _ h => of_eq_true h
          obtain ⟨_, ⟨ha, hb⟩⟩ := (h4.and hno4).exists; exact hb ha)
  have hbot_pl : C.zoneSpace.plot (I := P) (fun p => Law.code (⊥ : (E.V (l (ieval w p))).Sub).zone) := by
    obtain ⟨ul, hul⟩ := internalComp hl ⟨w, rfl⟩
    have heq : (fun p => Law.code (⊥ : (E.V (l (ieval w p))).Sub).zone) =
        fun p => Law.code (E.V (ieval ul p)).den :=
      funext fun p => congrArg (fun V : C.Obj => Law.code V.den) (congrArg E.V (congrFun hul p))
    rw [heq]; exact E.legal_den P ul
  have hcut_pl : C.zoneSpace.plot (I := P) (fun p => Law.code ((f (v (ieval w p)) (l (ieval w p))).cut (ieval minPt p)).zone) :=
    hf_pl P w (fun p => ieval minPt p) ⟨minPt, rfl⟩
  refine C.zoneSpace.patch hasPt hcut_pl hbot_pl (fun p hp => ?_) (fun p hp => ?_)
  · -- Case `Truth (ieval hasPt p)`: `cut (t p) = (f ...).cut (ieval minPt p)`!
    have hex := (hhas_iff p).mp hp
    have hgr := hs_gr (ieval w p)
    obtain ⟨q, ps, hps⟩ := exists_pay ((tok_payload p).trans hP')
    have he_hp := fixedPay (evalPay (fixedTok Prop q.stage) (payAt hhasPt_pay q) hps.symm)
    have he_mp := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hminPt_pay q) hps.symm)
    have he_s := evalPay (finsetTok (fixedTok ℝ q.stage)) (payAt (payAt (payAt hss.symm r2) r3) q) hps.symm
    have he_t := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt hts.symm r3) q) hps.symm)
    have htp : t p = ieval ht.choose p := congrFun ht.choose_spec p
    have hsp : (s (ieval w p)).points = ieval sw p := by rw [← congrFun hsw p]; exact congrFun huS (ieval w p)
    have htr : ∀ᶠ k in base q.stage, ∃ x ∈ ss (r2 (r3 (q k))) (ps k), ts (r3 (q k)) (ps k) ≤ cs (q k) (ps k, x) := by
      have hp' : Truth (germ q.stage (fun k => ∃ x ∈ ss (r2 (r3 (q k))) (ps k), ts (r3 (q k)) (ps k) ≤ cs (q k) (ps k, x))) := by
        rwa [← he_hp]
      unfold Truth at hp'
      have h1 : germ q.stage (fun k => ∃ x ∈ ss (r2 (r3 (q k))) (ps k), ts (r3 (q k)) (ps k) ≤ cs (q k) (ps k, x)) =
          germ q.stage (fun _ => True) := by
        rw [show germ q.stage (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
        exact (germEquiv Prop).injective (Subtype.ext (by simpa using hp'))
      exact (germ_eq.mp h1).mono fun _ h => of_eq_true h
    let x0 : Hy ℝ := ieval minPt p
    have hx0_le : t p ≤ (c (v (ieval w p))).run x0 := by
      have hev_c := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hcs.symm q)
        (Rep.pair (j := q.stage) hps.symm (payFixed x0 he_mp)))
      have hcv : (c (v (ieval w p))).run x0 = ieval uC (ipair p x0) := by
        have h1 := congrFun huC (ipair p x0)
        rw [ifst_ipair, isnd_ipair, left_zip, right_zip] at h1
        exact h1
      rw [htp, he_t, hcv, hev_c]
      refine (hyPred₂_iff (· ≤ ·)).mpr (htr.mono fun k hk => ?_)
      obtain ⟨x, hx1, hx2⟩ := hk
      have hne : ((ss (r2 (r3 (q k))) (ps k)).filter (fun x => ts (r3 (q k)) (ps k) ≤ cs (q k) (ps k, x))).Nonempty :=
        ⟨x, Finset.mem_filter.mpr ⟨hx1, hx2⟩⟩
      dsimp only; rw [dite_eq_left hne]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hx0_min : ∀ y : Hy ℝ, HFinset.mem y (s (ieval w p)).points → t p ≤ (c (v (ieval w p))).run y → x0 ≤ y := by
      intro y hy hty
      rw [hsp] at hy
      obtain ⟨r4, ys, hys⟩ := exists_pay ((tok_payload (I := fixed ℝ) y).trans (fixedTok ℝ q.stage))
      have hm4 := (memPay (x := (y : fixed ℝ)) hys.symm (payAt he_s r4)).mp hy
      have hev_c := fixedPay (evalPay (fixedTok ℝ r4.stage) (payAt hcs.symm (q.comp r4))
        (Rep.pair (j := r4.stage) (payAt hps.symm r4) hys.symm))
      have hcv : (c (v (ieval w p))).run y = ieval uC (ipair p y) := by
        have h1 := congrFun huC (ipair p y)
        rw [ifst_ipair, isnd_ipair, left_zip, right_zip] at h1
        exact h1
      rw [htp, reindexGermP he_t r4, hcv, hev_c] at hty
      have hle4 := (hyPred₂_iff (· ≤ ·)).mp hty
      rw [show x0 = germ r4.stage _ from reindexGermP he_mp r4, fixedPay (x := (y : fixed ℝ)) hys.symm]
      refine (hyPred₂_iff (· ≤ ·)).mpr ((hm4.and hle4).mono fun k ⟨h1, h2⟩ => ?_)
      have hne : ((ss (r2 (r3 (q (r4 k)))) (ps (r4 k))).filter
          (fun x => ts (r3 (q (r4 k))) (ps (r4 k)) ≤ cs (q (r4 k)) (ps (r4 k), x))).Nonempty :=
        ⟨ys k, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
      dsimp only; rw [dite_eq_left hne]
      exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨h1, h2⟩)
    have hsub_eq : (((f (v (ieval w p))).bend (c (v (ieval w p)))) (l (ieval w p))).cut (t p) =
        (f (v (ieval w p)) (l (ieval w p))).cut x0 := by
      apply le_antisymm
      · change (flagRescore (f (v (ieval w p)) (l (ieval w p))) (c (v (ieval w p))).run
          (c (v (ieval w p))).mono (fun hx => (c (v (ieval w p))).mod hx)
          (c (v (ieval w p))).internal).cut (t p) ≤ _
        rw [cut_flagRescore_le (X := f (v (ieval w p)) (l (ieval w p))) (f := (c (v (ieval w p))).run)
          (hf_mono := (c (v (ieval w p))).mono) (hf_mod := fun hx => (c (v (ieval w p))).mod hx)
          (hf_int := (c (v (ieval w p))).internal)]
        intro y hy
        exact hgr.le fun z hz hyz => hx0_min z hz (hy.trans ((c (v (ieval w p))).mono hyz))
      · exact le_cut_flagRescore (X := f (v (ieval w p)) (l (ieval w p))) (f := (c (v (ieval w p))).run)
          (hf_mono := (c (v (ieval w p))).mono) (hf_mod := fun hx => (c (v (ieval w p))).mod hx)
          (hf_int := (c (v (ieval w p))).internal) hx0_le
    exact congrArg Law.code (congrArg Sub.zone hsub_eq)
  · -- Case `¬ Truth (ieval hasPt p)`: `cut (t p) = ⊥`!
    have hno : ∀ x : Hy ℝ, HFinset.mem x (s (ieval w p)).points → ¬ t p ≤ (c (v (ieval w p))).run x :=
      fun x hx htx => hp ((hhas_iff p).mpr ⟨x, hx, htx⟩)
    have hgr := hs_gr (ieval w p)
    have hsub_eq : (((f (v (ieval w p))).bend (c (v (ieval w p)))) (l (ieval w p))).cut (t p) = ⊥ := by
      apply bot_unique
      change (flagRescore (f (v (ieval w p)) (l (ieval w p))) (c (v (ieval w p))).run
        (c (v (ieval w p))).mono (fun hx => (c (v (ieval w p))).mod hx)
        (c (v (ieval w p))).internal).cut (t p) ≤ ⊥
      rw [cut_flagRescore_le (X := f (v (ieval w p)) (l (ieval w p))) (f := (c (v (ieval w p))).run)
        (hf_mono := (c (v (ieval w p))).mono) (hf_mod := fun hx => (c (v (ieval w p))).mod hx)
        (hf_int := (c (v (ieval w p))).internal)]
      intro y hy
      rw [hgr.empty fun z hz => by
        by_contra hle; push Not at hle
        exact hno z hz (hy.trans ((c (v (ieval w p))).mono hle))]
    exact congrArg Law.code (congrArg Sub.zone hsub_eq)

private theorem prodLab_pos (E : Lab C) (I : Obj.{0}) [HFinite I] [Testable I] [Nonempty I] :
    0 < ErXtrClean.ravg (I := ProdObj I E.Ω) (fun p => (E.V (isnd p)).dim) := by
  let _ : HFinite (ProdObj I E.Ω) := finite_prod
  let _ : Nonempty (ProdObj I E.Ω) := ⟨ipair (Classical.choice ‹Nonempty I›) (Classical.choice E.ne)⟩
  obtain ⟨u, hu⟩ := E.dim_approx
  obtain ⟨j0, α, β, hI, hΩ⟩ := obj_pair_tok I E.Ω
  obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok hΩ (fixedTok ℝ j0)))
  let hI' := atStage hI r; let hΩ' := atStage hΩ r
  let u2 : Arr (ProdObj I E.Ω) (fixed ℝ) :=
    pack (arrTok (prodTok hI' hΩ') (fixedTok ℝ r.stage)) (fun k (p : α (r k) × β (r k)) => us k p.2)
  have hu2_pay : payload u2 = pay r.stage (fun k (p : α (r k) × β (r k)) => us k p.2) := payPack _ _
  have hu2_app : Approx (I := ProdObj I E.Ω) (fun p => (E.V (isnd p)).dim) u2 := fun p => by
    obtain ⟨q1, xs, hxs⟩ := exists_pay ((tok_payload (ifst p)).trans hI')
    obtain ⟨q2, ys, hys⟩ := exists_pay ((tok_payload (isnd p)).trans (atStage hΩ' q1))
    let q := q1.comp q2
    have hpair_p : payload p = pay q.stage (fun k => (xs (q2 k), ys k)) := by
      rw [← ipair_eta p]
      exact Rep.pair (j := q.stage) (payAt (x := ifst p) hxs.symm q2) hys.symm
    have hev2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hu2_pay q) hpair_p)
    have hev1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hus.symm q) hys.symm)
    dsimp only; rw [hev2, ← hev1]; exact hu (isnd p)
  have hmean_eq : meanInternal u2 = meanInternal u := by
    rw [meanAt (prodTok hI' hΩ') hu2_pay, meanAt hΩ' hus.symm]
    apply germ_eq.mpr
    have hfinI : ∀ᶠ k in base r.stage, Finite (α (r k)) := (finiteAt hI').mp (‹HFinite I›).out
    have hfinΩ : ∀ᶠ k in base r.stage, Finite (β (r k)) := (finiteAt hΩ').mp E.fin.out
    obtain ⟨i0⟩ := ‹Nonempty I›
    obtain ⟨q0, is0, his0⟩ := exists_pay ((tok_payload i0).trans hI')
    have hneI : ∀ᶠ k in base r.stage, Nonempty (α (r k)) := by
      exact ((Ultrafilter.eventually_or (f := uf.map (trim r.stage))).mp
        (Eventually.of_forall fun k => Classical.em (Nonempty (α (r k))))).resolve_right (fun hno => by
          have hno_eq : germ r.stage (fun k => ¬ Nonempty (α (r k))) = germ r.stage (fun _ => True) :=
            germ_eq.mpr (hno.mono fun _ h => eq_true h)
          have hno0 : ∀ᶠ k in base q0.stage, ¬ Nonempty (α (r (q0 k))) :=
            (germ_eq.mp ((congrArg (germEquiv Prop).symm (g_reidx q0 _)).trans
              (hno_eq.trans (congrArg (germEquiv Prop).symm (g_reidx q0 _)).symm))).mono fun _ h => of_eq_true h
          obtain ⟨k, hk⟩ := hno0.exists; exact hk ⟨is0 k⟩)
    filter_upwards [hfinI, hfinΩ, hneI] with k hfI hfΩ hne
    let _ := Fintype.ofFinite (α (r k))
    let _ := Fintype.ofFinite (β (r k))
    have hcI_pos : (0 : ℝ) < (Nat.card (α (r k)) : ℝ) := by
      exact_mod_cast Nat.card_pos_iff.mpr ⟨hne, hfI⟩
    rw [tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.cast_mul]
    field_simp [hcI_pos.ne']
  have havg : ErXtrClean.ravg (I := ProdObj I E.Ω) (fun p => (E.V (isnd p)).dim) = E.mass := by
    rw [approx_ravg_eq hu2_app, show E.mass = ErXtrClean.ravg (fun w => (E.V w).dim) from rfl,
      approx_ravg_eq hu, hmean_eq]
  rw [havg]; exact E.mass_pos

private theorem prodLab_legal_wire (E : Lab C) (I : Obj.{0}) (Q : Probe) (u : Arr Q.obj (ProdObj I E.Ω)) :
    Plot (I := Q) (fun q => (E.V (isnd (ieval u q))).wire) := by
  obtain ⟨w, hw⟩ := internalComp (StackOps.internal_isnd I E.Ω) ⟨u, rfl⟩
  have heq : (fun q => (E.V (isnd (ieval u q))).wire) = fun q => (E.V (ieval w q)).wire :=
    funext fun q => congrArg HXSysGlobal.Obj.wire (congrArg E.V (congrFun hw q))
  rw [heq]; exact E.legal_wire Q w

private theorem prodLab_legal_num (E : Lab C) (I : Obj.{0}) :
    LegalFam (fun p : ProdObj I E.Ω => (E.V (isnd p)).num) := by
  intro Q u
  obtain ⟨w, hw⟩ := internalComp (StackOps.internal_isnd I E.Ω) ⟨u, rfl⟩
  have heq : (fun q => Law.code (E.V (isnd (ieval u q))).num) = fun q => Law.code (E.V (ieval w q)).num :=
    funext fun q => congrArg (fun V : C.Obj => Law.code V.num) (congrArg E.V (congrFun hw q))
  rw [heq]; exact E.legal_num Q w

private theorem prodLab_legal_den (E : Lab C) (I : Obj.{0}) :
    LegalFam (fun p : ProdObj I E.Ω => (E.V (isnd p)).den) := by
  intro Q u
  obtain ⟨w, hw⟩ := internalComp (StackOps.internal_isnd I E.Ω) ⟨u, rfl⟩
  have heq : (fun q => Law.code (E.V (isnd (ieval u q))).den) = fun q => Law.code (E.V (ieval w q)).den :=
    funext fun q => congrArg (fun V : C.Obj => Law.code V.den) (congrArg E.V (congrFun hw q))
  rw [heq]; exact E.legal_den Q w

/-- Product lab `prodLab E I` on `ProdObj I E.Ω`, with `V p := E.V (isnd p)`. -/
def prodLab (E : Lab C) (I : Obj.{0}) [HFinite I] [Testable I] [Nonempty I] : Lab C where
  Ω := ProdObj I E.Ω
  fin := finite_prod
  test := testable_prod ‹Testable I› E.test
  ne := ⟨ipair (Classical.choice ‹Nonempty I›) (Classical.choice E.ne)⟩
  V p := E.V (isnd p)
  legal_wire := prodLab_legal_wire E I
  legal_num := prodLab_legal_num E I
  legal_den := prodLab_legal_den E I
  pos := prodLab_pos E I

private theorem prodRay_legal {I : Obj.{0}} [HFinite I] [Testable I] [Nonempty I]
    {f : I → E.Ray} (hf : LegalRayFam f) (Q : Probe) (u : Arr Q.obj (ProdObj I E.Ω)) :
    Plot (I := Q) (fun q => fun t : fixed ℝ => (f (ifst (ieval u q)) (isnd (ieval u q))).cut t) ∧
    ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
      (fun q => (s q).points) ∧ ∀ q, Grained (f (ifst (ieval u q)) (isnd (ieval u q))).cut (s q) :=
  hf Q (fun q => ifst (ieval u q)) (fun q => isnd (ieval u q))
    (internalComp (StackOps.internal_ifst I E.Ω) ⟨u, rfl⟩)
    (internalComp (StackOps.internal_isnd I E.Ω) ⟨u, rfl⟩)

private def prodRay {I : Obj.{0}} [HFinite I] [Testable I] [Nonempty I]
    {f : I → E.Ray} (hf : LegalRayFam f) : (prodLab E I).Ray where
  val p := f (ifst p) (isnd p)
  legal Q u := prodRay_legal hf Q u

private theorem pairCuts_congr_idx {I : Obj.{0}} {f : I → E.Ray} {Z : E.Ray}
    {a a' : I} {b b' : E.Ω} (ha : a' = a) (hb : b' = b) :
    R12EngineLift.Flag.pairCuts (f a' b').cut (Z b').cut =
      R12EngineLift.Flag.pairCuts (f a b).cut (Z b).cut := by
  subst ha; subst hb; rfl

private theorem flag_d_sq_congr_idx {I : Obj.{0}} {f g : I → E.Ray}
    {a a' : I} {b b' : E.Ω} (ha : a' = a) (hb : b' = b) :
    (f a' b').d (g a' b') ^ 2 = (f a b).d (g a b) ^ 2 := by
  subst ha; subst hb; rfl

theorem LegalRayFam.pair_approx {I : Obj.{0}} [HFinite I] [Testable I] [Nonempty I]
    {f : I → E.Ray} (hf : LegalRayFam f) (Z : E.Ray) :
    ∃ w : Arr I (fixed ℝ), Approx (I := I) (fun i => (f i).pair Z) w := by
  let Xf := prodRay hf
  let Zp := prodRay (LegalRayFam.const (I := I) Z)
  obtain ⟨u, hu⟩ := (prodLab E I).ray_pair_approx Xf Zp
  obtain ⟨u', hu'⟩ := internalComp (A := ProdObj I E.Ω) (B := ProdObj I E.Ω) (C := fixed ℝ)
    ⟨u, rfl⟩ (StackOps.internal_ipair (in_left (I := I) (J := E.Ω)) (in_right (I := I) (J := E.Ω)))
  let g2 : I → E.Ω → G.R := fun a b => R12EngineLift.Flag.pairCuts (f a b).cut (Z b).cut
  have hpair : ∃ v, Approx (I := ProdObj I E.Ω) (fun p => g2 (left p) (right p)) v :=
    ⟨u', fun p => by
      have h1 : G.Tiny (ieval u (ipair (left p) (right p)) -
          (R12EngineLift.Flag.pairCuts (f (ifst (ipair (left p) (right p))) (isnd (ipair (left p) (right p)))).cut
            (Z (isnd (ipair (left p) (right p)))).cut).val) :=
        hu (ipair (left p) (right p))
      rw [pairCuts_congr_idx (f := f) (Z := Z) (ifst_ipair (left p) (right p)) (isnd_ipair (left p) (right p))] at h1
      change G.Tiny (ieval u' p - (g2 (left p) (right p)).val)
      rw [← congrFun hu' p]
      exact h1⟩
  have hdef : (fun i => (f i).pair Z) = fun i => ErXtrClean.ravg (g2 i) / E.mass := rfl
  rw [hdef]
  exact approx_div E.mass (approx_ravg_of_pair (f := g2) hpair)

theorem LegalRayFam.d2_approx {I : Obj.{0}} [HFinite I] [Testable I] [Nonempty I]
    {f g : I → E.Ray} (hf : LegalRayFam f) (hg : LegalRayFam g) :
    ∃ w : Arr I (fixed ℝ), Approx (I := I) (fun i => (f i).d2 (g i)) w := by
  let Xf := prodRay hf
  let Xg := prodRay hg
  obtain ⟨u, hu⟩ := (prodLab E I).ray_d2_approx Xf Xg
  obtain ⟨u', hu'⟩ := internalComp (A := ProdObj I E.Ω) (B := ProdObj I E.Ω) (C := fixed ℝ)
    ⟨u, rfl⟩ (StackOps.internal_ipair (in_left (I := I) (J := E.Ω)) (in_right (I := I) (J := E.Ω)))
  let g2 : I → E.Ω → G.R := fun a b => (f a b).d (g a b) ^ 2
  have hpair : ∃ v, Approx (I := ProdObj I E.Ω) (fun p => g2 (left p) (right p)) v :=
    ⟨u', fun p => by
      have h1 : G.Tiny (ieval u (ipair (left p) (right p)) -
          ((f (ifst (ipair (left p) (right p))) (isnd (ipair (left p) (right p)))).d
            (g (ifst (ipair (left p) (right p))) (isnd (ipair (left p) (right p)))) ^ 2).val) :=
        hu (ipair (left p) (right p))
      rw [flag_d_sq_congr_idx (f := f) (g := g) (ifst_ipair (left p) (right p)) (isnd_ipair (left p) (right p))] at h1
      change G.Tiny (ieval u' p - (g2 (left p) (right p)).val)
      rw [← congrFun hu' p]
      exact h1⟩
  have hdef : (fun i => (f i).d2 (g i)) = fun i => ErXtrClean.ravg (g2 i) / E.mass := rfl
  rw [hdef]
  exact approx_div E.mass (approx_ravg_of_pair (f := g2) hpair)

theorem LegalRayFam.pair_approx_nat {n : Hy ℕ} (mn : G.Mod (hnatToReal n))
    {path : Hy ℕ → E.Ray} (hpath : LegalRayFam (I := HFin (n + 1)) (fun i => path (hval i)))
    (Z : E.Ray) :
    ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ k : Hy ℕ, k ≤ n →
      G.EqMod (ieval u k) ((path k).pair Z).val := by
  let _ : HFinite (HFin (n + 1)) := finite_fin (n + 1)
  have sm1 : G.Small (HFin (n + 1)) := small_hFin (by rw [real_add_nat, real_one_nat]; exact mod_add mn (mod_one G))
  let _ : Testable (HFin (n + 1)) := small_testable sm1
  let _ : Nonempty (HFin (n + 1)) := ⟨hFinZero n⟩
  obtain ⟨w, hw⟩ := hpath.pair_approx Z
  obtain ⟨u, hu⟩ := internalComp ⟨w, rfl⟩ (internal_hFinOfClamp n)
  refine ⟨u, fun k hk => ?_⟩
  rw [← congrFun hu k]
  have h := hw (hFinOfClamp n k)
  dsimp only at h
  rwa [hFinOfClamp_val, min_eq_left hk] at h

end LegalRayFamSec

end PlayDeck
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
