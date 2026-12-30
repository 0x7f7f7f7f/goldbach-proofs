import Conjectures.Bsd.S1P751XtrLiveScores.M05LabCore

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Ensemble Ray algebra, legality, approximation, and CAT(0) metric over Lab. -/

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
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open W3.XTR (hpermApply)
open scoped Classical

theorem reindexGerm_M05a {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

theorem mod_max_M05a {G : Scale} {a b : Hy ℝ} (ha : G.Mod a) (hb : G.Mod b) :
    G.Mod (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem abs_germ (j : Stage) (f : Sample → ℝ) :
    |germ j f| = germ j (fun k => |f k|) := by
  change hyMap₂ max (germ j f) (hyMap Neg.neg (germ j f)) = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)

namespace LabCore
namespace Lab
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] (E : Lab C)

/-- Ensemble random flag `Ray E`. -/
structure Ray (E : Lab C) where
  val : ∀ w, Flag (E.V w)
  legal : ∀ (Q : Probe) (u : Arr Q.obj E.Ω),
    Plot (I := Q) (fun q => fun t : fixed ℝ => (val (ieval u q)).cut t) ∧
    ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
      (fun q => (s q).points) ∧ ∀ q, Grained (val (ieval u q)).cut (s q)

theorem Ray.ext {X Y : E.Ray} (h : ∀ w, X.val w = Y.val w) : X = Y := by
  cases X; cases Y; congr; exact funext h

instance : CoeFun E.Ray (fun _ => ∀ w, Flag (E.V w)) := ⟨Ray.val⟩

private theorem hnatToReal_nonneg_aux (n : Hy ℕ) : (0 : Hy ℝ) ≤ hnatToReal n := by
  obtain ⟨j, ns, hns⟩ := hy_single_germ n
  rw [← hns, hnatToReal, hyMap_germ, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => Nat.cast_nonneg _)

private theorem reidx_iff {j : Stage} (r : Reidx j) {p : Sample → Prop} :
    (∀ᶠ k in base j, p k) ↔ (∀ᶠ k in base r.stage, p (r k)) := by
  have h1 : (∀ᶠ k in base j, p k) ↔ germ j p = germ j (fun _ => True) := by
    rw [germ_eq]
    exact ⟨fun h => h.mono fun _ hp => eq_true hp, fun h => h.mono fun _ hp => of_eq_true hp⟩
  have h2 : (∀ᶠ k in base r.stage, p (r k)) ↔
      germ r.stage (fun k => p (r k)) = germ r.stage (fun _ => True) := by
    rw [germ_eq]
    exact ⟨fun h => h.mono fun _ hp => eq_true hp, fun h => h.mono fun _ hp => of_eq_true hp⟩
  rw [h1, h2, ← reindexGerm_M05a (show germ j p = germ j p from rfl) r,
    ← reindexGerm_M05a (show germ j (fun _ => True) = germ j (fun _ => True) from rfl) r]

theorem reidx_mono_M05a {j : Stage} (r : Reidx j) {p : Sample → Prop}
    (h : ∀ᶠ k in base j, p k) : ∀ᶠ k in base r.stage, p (r k) :=
  (reidx_iff r).mp h

private theorem small_prodObj {G : Scale} {A B : Obj.{0}} (sa : G.Small A) (sb : G.Small B) :
    G.Small (ProdObj A B) := by
  have _ : HFinite A := ⟨sa.1⟩
  have _ : HFinite B := ⟨sb.1⟩
  refine ⟨(instHFiniteProd A B).out, ?_⟩
  change G.Mod (hnatToReal (hcard (ProdObj A B)))
  rw [card_prod, real_mul_nat]
  exact mod_mul sa.2 sb.2

theorem prod_testable_M05a {A B : Obj.{0}} (ta : Testable A) (tb : Testable B) :
    Testable (ProdObj A B) := by
  have _ : HFinite A := ⟨ta.1⟩
  have _ : HFinite B := ⟨tb.1⟩
  obtain ⟨na, hna⟩ := ta.2
  obtain ⟨nb, hnb⟩ := tb.2
  refine ⟨(instHFiniteProd A B).out, na + nb, ?_⟩
  rw [underN, pow_add]
  apply real_le_iff.mp
  change hnatToReal (hcard (ProdObj A B)) ≤ _
  rw [card_prod, real_mul_nat, real_mul_nat]
  exact mul_le_mul (real_le_iff.mpr hna) (real_le_iff.mpr hnb)
    (hnatToReal_nonneg_aux _) (hnatToReal_nonneg_aux _)

private theorem internal_real_le {P : Obj.{0}} {f g : P → Hy ℝ}
    (hf : IsInternal (A := P) (B := fixed ℝ) f) (hg : IsInternal (A := P) (B := fixed ℝ) g) :
    ∃ q : Arr P (fixed Prop), ∀ p : P, Truth (ieval q p) ↔ f p ≤ g p := by
  obtain ⟨q, hq⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x ≤ y) hf hg
  refine ⟨q, fun p => ?_⟩
  rw [← congrFun hq p]
  obtain ⟨j, fx, gy, hfx, hgy⟩ := hy_pair_germ (f p) (g p)
  rw [← hfx, ← hgy, hyMap₂_germ]
  have htr : Truth (germ j (fun k => fx k ≤ gy k)) ↔ ∀ᶠ k in base j, fx k ≤ gy k := by
    have h1 : Truth (germ j (fun k => fx k ≤ gy k)) ↔
        germ j (fun k => fx k ≤ gy k) = germ j (fun _ => True) := by
      unfold Truth; rw [germ_const j True]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext h),
        fun h => congrArg Subtype.val (congrArg (germEquiv Prop) h)⟩
    rw [h1, germ_eq]
    exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [htr]
  exact (hyPred₂_iff (· ≤ ·)).symm

theorem prod_eval_repr_M05a {A B : Obj.{0}} {j : Stage} {α β : Sample → Type}
    (hA : A.token = g j α) (hB : B.token = g j β) (w : Arr (ProdObj A B) (fixed ℝ)) :
    ∃ (r : Reidx j) (ws : ∀ k, α (r k) × β (r k) → ℝ),
      ∀ {q : Reidx r.stage} {a : A} {b : B} {as : ∀ k, α (r (q k))} {bs : ∀ k, β (r (q k))},
        payload a = pay q.stage as → payload b = pay q.stage bs →
        (ieval w (zip a b) : Hy ℝ) = germ q.stage (fun k => ws (q k) (as k, bs k)) := by
  have hp := prodTok hA hB
  let l0 : Arr (ProdObj A B) A := pack (arrTok hp hA) (fun _ => Prod.fst)
  let r0 : Arr (ProdObj A B) B := pack (arrTok hp hB) (fun _ => Prod.snd)
  have hl0 : payload l0 = pay j (fun _ => Prod.fst) := payPack _ _
  have hr0 : payload r0 = pay j (fun _ => Prod.snd) := payPack _ _
  obtain ⟨φ, hφ⟩ := in_zip (internal_eval l0) (internal_eval r0)
  let w' : Arr (ProdObj A B) (fixed ℝ) := icomp w φ
  obtain ⟨r, ws, hws⟩ := exists_pay ((tok_payload w').trans (arrTok hp (fixedTok ℝ j)))
  refine ⟨r, ws, fun {q a b as bs} ha hb => ?_⟩
  let p0 : ProdObj A B := pack (prodTok (atStage (atStage hA r) q) (atStage (atStage hB r) q))
    (fun k => (as k, bs k))
  have hp0 : payload p0 = pay q.stage (fun k => (as k, bs k)) := payPack _ _
  have hl : ieval l0 p0 = a :=
    payload_inj ((evalPay (atStage (atStage hA r) q) (payAt (payAt hl0 r) q) hp0).trans ha.symm)
  have hr : ieval r0 p0 = b :=
    payload_inj ((evalPay (atStage (atStage hB r) q) (payAt (payAt hr0 r) q) hp0).trans hb.symm)
  have hphi : ieval φ p0 = zip a b := by rw [← congrFun hφ p0, hl, hr]
  have hev := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hws.symm q) hp0)
  rw [← hphi, ← compEval w φ p0, hev]

theorem prod3_eval_repr_M05a {A B D : Obj.{0}} {j : Stage} {α β δ : Sample → Type}
    (hA : A.token = g j α) (hB : B.token = g j β) (hD : D.token = g j δ)
    (w : Arr (ProdObj (ProdObj A B) D) (fixed ℝ)) :
    ∃ (r : Reidx j) (ws : ∀ k, (α (r k) × β (r k)) × δ (r k) → ℝ),
      ∀ {q : Reidx r.stage} {a : A} {b : B} {d : D}
        {as : ∀ k, α (r (q k))} {bs : ∀ k, β (r (q k))} {ds : ∀ k, δ (r (q k))},
        payload a = pay q.stage as → payload b = pay q.stage bs → payload d = pay q.stage ds →
        (ieval w (zip (zip a b) d) : Hy ℝ) = germ q.stage (fun k => ws (q k) ((as k, bs k), ds k)) := by
  have hAB := prodTok hA hB
  have hp := prodTok hAB hD
  let l1 : Arr (ProdObj (ProdObj A B) D) A := pack (arrTok hp hA) (fun k (p : (α k × β k) × δ k) => p.1.1)
  let l2 : Arr (ProdObj (ProdObj A B) D) B := pack (arrTok hp hB) (fun k (p : (α k × β k) × δ k) => p.1.2)
  let r0 : Arr (ProdObj (ProdObj A B) D) D := pack (arrTok hp hD) (fun k (p : (α k × β k) × δ k) => p.2)
  have hl1 : payload l1 = pay j (fun k (p : (α k × β k) × δ k) => p.1.1) := payPack _ _
  have hl2 : payload l2 = pay j (fun k (p : (α k × β k) × δ k) => p.1.2) := payPack _ _
  have hr0 : payload r0 = pay j (fun k (p : (α k × β k) × δ k) => p.2) := payPack _ _
  obtain ⟨φ, hφ⟩ := in_zip (in_zip (internal_eval l1) (internal_eval l2)) (internal_eval r0)
  let w' : Arr (ProdObj (ProdObj A B) D) (fixed ℝ) := icomp w φ
  obtain ⟨r, ws, hws⟩ := exists_pay ((tok_payload w').trans (arrTok hp (fixedTok ℝ j)))
  refine ⟨r, ws, fun {q a b d as bs ds} ha hb hd => ?_⟩
  let p0 : ProdObj (ProdObj A B) D :=
    pack (prodTok (prodTok (atStage (atStage hA r) q) (atStage (atStage hB r) q)) (atStage (atStage hD r) q))
      (fun k => ((as k, bs k), ds k))
  have hp0 : payload p0 = pay q.stage (fun k => ((as k, bs k), ds k)) := payPack _ _
  have h1 : ieval l1 p0 = a :=
    payload_inj ((evalPay (atStage (atStage hA r) q) (payAt (payAt hl1 r) q) hp0).trans ha.symm)
  have h2 : ieval l2 p0 = b :=
    payload_inj ((evalPay (atStage (atStage hB r) q) (payAt (payAt hl2 r) q) hp0).trans hb.symm)
  have h3 : ieval r0 p0 = d :=
    payload_inj ((evalPay (atStage (atStage hD r) q) (payAt (payAt hr0 r) q) hp0).trans hd.symm)
  have hphi : ieval φ p0 = zip (zip a b) d := by rw [← congrFun hφ p0, h1, h2, h3]
  have hev := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hws.symm q) hp0)
  rw [← hphi, ← compEval w φ p0, hev]

private theorem pack_prod_arr {A B : Obj.{0}} {j : Stage} {α β : Sample → Type}
    (hA : A.token = g j α) (hB : B.token = g j β) (f : ∀ k, α k × β k → ℝ) :
    ∃ (r : Reidx j) (e : Arr (ProdObj A B) (fixed ℝ)),
      ∀ {q : Reidx r.stage} {a : A} {b : B} {as : ∀ k, α (r (q k))} {bs : ∀ k, β (r (q k))},
        payload a = pay q.stage as → payload b = pay q.stage bs →
        (ieval e (zip a b) : Hy ℝ) = germ q.stage (fun k => f (r (q k)) (as k, bs k)) := by
  obtain ⟨uL, huL⟩ := in_left (I := A) (J := B)
  obtain ⟨uR, huR⟩ := in_right (I := A) (J := B)
  have hP := prodTok hA hB
  obtain ⟨r1, ls, hls⟩ := exists_pay ((tok_payload uL).trans (arrTok hP hA))
  obtain ⟨r2, rs, hrs⟩ := exists_pay ((tok_payload uR).trans (arrTok (atStage hP r1) (atStage hB r1)))
  let r := r1.comp r2
  let e : Arr (ProdObj A B) (fixed ℝ) := pack (arrTok (atStage hP r) (fixedTok ℝ r.stage))
    (fun k p => f (r k) (ls (r2 k) p, rs k p))
  have he_pay : payload e = pay r.stage (fun k p => f (r k) (ls (r2 k) p, rs k p)) := payPack _ _
  refine ⟨r, e, fun {q a b as bs} ha hb => ?_⟩
  obtain ⟨q3, ps, hps⟩ := exists_pay ((tok_payload (zip a b)).trans (atStage (atStage hP r) q))
  have hl_ev := evalPay (atStage (atStage hA r) (q.comp q3)) (payAt (payAt hls.symm r2) (q.comp q3)) hps.symm
  have hr_ev := evalPay (atStage (atStage hB r) (q.comp q3)) (payAt hrs.symm (q.comp q3)) hps.symm
  have hl_eq : ieval uL (zip a b) = a := by rw [← congrFun huL (zip a b), left_zip]
  have hr_eq : ieval uR (zip a b) = b := by rw [← congrFun huR (zip a b), right_zip]
  have hel := pay_eq.mp (hl_ev.symm.trans ((congrArg payload hl_eq).trans (payAt ha q3)))
  have her := pay_eq.mp (hr_ev.symm.trans ((congrArg payload hr_eq).trans (payAt hb q3)))
  have hev := fixedPay (evalPay (fixedTok ℝ q3.stage) (payAt he_pay (q.comp q3)) hps.symm)
  rw [hev, reindexGerm_M05a (show germ q.stage (fun k => f (r (q k)) (as k, bs k)) = _ from rfl) q3]
  exact germ_eq.mpr ((hel.and her).mono fun k ⟨h1, h2⟩ => by
    dsimp only [Reidx.comp] at h1 h2 ⊢; rw [h1, h2])

private theorem grainSingle_mem_aux {G : Scale} (a : Hy ℝ) (ma : G.Mod a) :
    HFinset.mem a (grainSingle a ma).points := by
  obtain ⟨x, hx⟩ := (grainSingle a ma).nonempty
  have heq : x = a := by
    unfold grainSingle at hx
    dsimp only at hx
    let s : HFinset (fixed ℝ) :=
      pack (finsetTok (fixedTok ℝ (hy_single_germ a).choose))
        (fun k => {(hy_single_germ a).choose_spec.choose k})
    have hs_pay : payload s =
        pay (hy_single_germ a).choose (fun k => {(hy_single_germ a).choose_spec.choose k}) :=
      payPack _ _
    obtain ⟨r, xs, hxp⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans
      (fixedTok ℝ (hy_single_germ a).choose))
    have hp := (memPay (x := (x : fixed ℝ)) hxp.symm (payAt hs_pay r)).mp hx
    have hxe : x = germ r.stage xs := fixedPay (x := (x : fixed ℝ)) hxp.symm
    have ha_r : a = germ r.stage (fun k => (hy_single_germ a).choose_spec.choose (r k)) :=
      reindexGerm_M05a (hy_single_germ a).choose_spec.choose_spec.symm r
    exact hxe.trans ((germ_eq.mpr (hp.mono fun _ hk => Finset.mem_singleton.mp hk)).trans ha_r.symm)
  rwa [heq] at hx

theorem cut_plot_congr_M05a {Q : Probe} {f g : Q → E.Ω} (hfg : ∀ q, f q = g q)
    (X : E.Ray) {t : Q → Hy ℝ}
    (hp : C.zoneSpace.plot (I := Q) (fun q => Law.code ((X (g q)).cut (t q)).zone)) :
    C.zoneSpace.plot (I := Q) (fun q => Law.code ((X (f q)).cut (t q)).zone) := by
  convert hp using 1; funext q
  have hsub : ∀ x y : E.Ω, x = y →
      Law.code ((X x).cut (t q)).zone = Law.code ((X y).cut (t q)).zone :=
    fun x y h => by subst h; rfl
  exact hsub _ _ (hfg q)

def Ray.const (E : Lab C) (a : Hy ℝ) (ma : G.Mod a) : E.Ray where
  val w := flagConst (E.V w) a ma
  legal Q u := ⟨fun P v t ht => by
    obtain ⟨w, hw⟩ := internalComp ⟨u, rfl⟩ ⟨v, rfl⟩
    obtain ⟨qle, hqle⟩ := internal_real_le ht (internalConst P.obj (B := fixed ℝ) a)
    refine C.zoneSpace.patch qle (E.legal_num P w) (E.legal_den P w) ?_ ?_
    · intro p hp
      change Law.code ((flagConst (E.V (ieval u (ieval v p))) a ma).cut (t p)).zone =
        Law.code (E.V (ieval w p)).num
      have ht' : t p ≤ a := (hqle p).mp hp
      have hcut : (flagConst (E.V (ieval u (ieval v p))) a ma).cut (t p) = ⊤ := ite_eq_left ht'
      rw [hcut]
      have hsub : ∀ x y : E.Ω, x = y → Law.code (⊤ : (E.V x).Sub).zone = Law.code (E.V y).num :=
        fun x y h => by subst h; rfl
      exact hsub _ _ (congrFun hw p)
    · intro p hp
      change Law.code ((flagConst (E.V (ieval u (ieval v p))) a ma).cut (t p)).zone =
        Law.code (E.V (ieval w p)).den
      have ht' : ¬ t p ≤ a := fun h => hp ((hqle p).mpr h)
      have hcut : (flagConst (E.V (ieval u (ieval v p))) a ma).cut (t p) = ⊥ := ite_eq_right ht'
      rw [hcut]
      have hsub : ∀ x y : E.Ω, x = y → Law.code (⊥ : (E.V x).Sub).zone = Law.code (E.V y).den :=
        fun x y h => by subst h; rfl
      exact hsub _ _ (congrFun hw p),
    fun _ => grainSingle a ma, internalConst Q.obj (grainSingle a ma).points,
    fun q =>
      have hmem := grainSingle_mem_aux a ma
      { le := fun {t u'} h => by
          change (if t ≤ a then ⊤ else ⊥) ≤ (if u' ≤ a then ⊤ else ⊥)
          by_cases ht : t ≤ a
          · rw [ite_eq_left ht, ite_eq_left (h a hmem ht)]
          · rw [ite_eq_right ht]; exact bot_le
        full := fun {t} h => ite_eq_left (h a hmem)
        empty := fun {t} h => ite_eq_right (not_le.mpr (h a hmem)) }⟩

/-- Uniform grain support bound and small cardinality bound across `E.Ω` for any `Ray`. -/
theorem ray_uniform_grain (X : E.Ray) :
    ∃ (s : E.Ω → W3.Grain G) (N : Hy ℕ) (B : Hy ℝ) (e : Arr (ProdObj E.Ω (HFin N)) (fixed ℝ)),
      G.Mod (hnatToReal N) ∧ G.Mod B ∧ 0 ≤ B ∧
      IsInternal (A := E.Ω) (B := HFinset (fixed ℝ)) (fun w => (s w).points) ∧
      (∀ w, Grained (X w).cut (s w)) ∧
      (∀ w (k : HFin N), HFinset.mem (ieval e (zip w k)) (s w).points) ∧
      (∀ w x, HFinset.mem x (s w).points → ∃ k : HFin N, ieval e (zip w k) = x) ∧
      (∀ w x, HFinset.mem x (s w).points → |x| ≤ B) := by
  obtain ⟨_, s, hs_int, hs_gr⟩ := X.legal ⟨E.Ω, E.test⟩ (iid E.Ω)
  have hs_gr' : ∀ w, Grained (X w).cut (s w) := fun w => by
    have h := hs_gr w; rwa [idEval E.Ω w] at h
  obtain ⟨us, hus⟩ := hs_int
  obtain ⟨j0, α, hΩ⟩ := obj_single_tok E.Ω
  obtain ⟨r, ss, hss⟩ := exists_pay ((tok_payload us).trans (arrTok hΩ (finsetTok (fixedTok ℝ j0))))
  have hΩ' := atStage hΩ r
  have hne_ev : ∀ᶠ k in base r.stage, ∀ w : α (r k), (ss k w).Nonempty := by
    by_contra hnot
    have hbad : ∀ᶠ k in base r.stage, ∃ w : α (r k), ss k w = ∅ := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim r.stage))).mp
        (Eventually.of_forall fun k => Classical.em (∀ w : α (r k), (ss k w).Nonempty))
      exact (hor.resolve_left hnot).mono fun k hk => by
        push Not at hk; exact hk
    obtain ⟨q, _, hq⟩ := reindex_of_eventually hbad
    let w0 : E.Ω := pack (atStage hΩ' q) (fun k => (hq k).choose)
    have hw0_pay : payload w0 = pay q.stage (fun k => (hq k).choose) := payPack _ _
    obtain ⟨x0, hx0⟩ := (s w0).nonempty
    obtain ⟨q2, xs, hxs⟩ := exists_pay ((tok_payload (I := fixed ℝ) x0).trans (fixedTok ℝ q.stage))
    have hev := evalPay (finsetTok (fixedTok ℝ q2.stage)) (payAt (payAt hss.symm q) q2) (payAt hw0_pay q2)
    have hmem := (memPay (x := (x0 : fixed ℝ)) hxs.symm (by rw [congrFun hus w0]; exact hev)).mp hx0
    obtain ⟨k, hk⟩ := hmem.exists
    rw [(hq (q2 k)).choose_spec] at hk
    exact Finset.notMem_empty _ hk
  -- Pack `cardArr : Arr E.Ω (fixed ℝ)` and `radArr : Arr E.Ω (fixed ℝ)` to take internal maximum over `E.Ω`!
  let cardArr : Arr E.Ω (fixed ℝ) := pack (arrTok hΩ' (fixedTok ℝ r.stage)) (fun k w => ((ss k w).card : ℝ))
  let radArr : Arr E.Ω (fixed ℝ) := pack (arrTok hΩ' (fixedTok ℝ r.stage))
    (fun k w => if h : (ss k w).Nonempty then max |(ss k w).min' h| |(ss k w).max' h| else 0)
  have hcard_pay : payload cardArr = pay r.stage (fun k w => ((ss k w).card : ℝ)) := payPack _ _
  have hrad_pay : payload radArr = pay r.stage
    (fun k w => if h : (ss k w).Nonempty then max |(ss k w).min' h| |(ss k w).max' h| else 0) := payPack _ _
  obtain ⟨wN, hwN⟩ := internal_max_attained cardArr
  obtain ⟨wB, hwB⟩ := internal_max_attained radArr
  let N : Hy ℕ := HFinset.card (s wN).points
  let B : Hy ℝ := ieval radArr wB
  have hcard_eq (w : E.Ω) : (ieval cardArr w : Hy ℝ) = hnatToReal (HFinset.card (s w).points) := by
    obtain ⟨q, ws, hws⟩ := exists_pay ((tok_payload w).trans hΩ')
    have h1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hcard_pay q) hws.symm)
    have h2 := evalPay (finsetTok (fixedTok ℝ q.stage)) (payAt hss.symm q) hws.symm
    have h3 : (s w).points = ieval us w := congrFun hus w
    rw [h1, h3, cardPay (fixedTok ℝ q.stage) h2, hnatToReal, hyMap_germ]
  have hmN : G.Mod (hnatToReal N) := (s wN).light.1
  have hrad_val (w : E.Ω) : ∀ x, HFinset.mem x (s w).points → |x| ≤ ieval radArr w := fun x hx => by
    obtain ⟨q, ws, hws⟩ := exists_pay ((tok_payload w).trans hΩ')
    obtain ⟨q2, xs, hxs⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ q.stage))
    have h1 := fixedPay (evalPay (fixedTok ℝ q2.stage) (payAt (payAt hrad_pay q) q2) (payAt hws.symm q2))
    have h2 := evalPay (finsetTok (fixedTok ℝ q2.stage)) (payAt (payAt hss.symm q) q2) (payAt hws.symm q2)
    have hmem := (memPay (x := (x : fixed ℝ)) hxs.symm (by rw [congrFun hus w]; exact h2)).mp hx
    rw [fixedPay (x := (x : fixed ℝ)) hxs.symm, h1, abs_germ]
    refine (hyPred₂_iff (· ≤ ·)).mpr ?_
    filter_upwards [hmem] with k hk
    have hne : (ss (q (q2 k)) (ws (q2 k))).Nonempty := ⟨xs k, hk⟩
    rw [dite_eq_left hne]
    have hml := le_max_left |(ss (q (q2 k)) (ws (q2 k))).min' hne| |(ss (q (q2 k)) (ws (q2 k))).max' hne|
    exact abs_le.mpr ⟨by linarith [neg_abs_le ((ss _ _).min' hne), Finset.min'_le _ _ hk, hml],
      (Finset.le_max' _ _ hk).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hmB : G.Mod B := by
    have hlo : G.Mod (grainLo (s wB)) := (s wB).mod (grainLo_mem (s wB))
    have hhi : G.Mod (grainHi (s wB)) := (s wB).mod (grainHi_mem (s wB))
    have hle : |B| ≤ max |grainLo (s wB)| |grainHi (s wB)| := by
      obtain ⟨q, ws, hws⟩ := exists_pay ((tok_payload wB).trans hΩ')
      have h1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hrad_pay q) hws.symm)
      have h2 := evalPay (finsetTok (fixedTok ℝ q.stage)) (payAt hss.symm q) hws.symm
      -- `B = ieval radArr wB` is achieved at either `min'` or `max'`, both elements of `(s wB).points`!
      have hge0 : 0 ≤ B := by
        obtain ⟨x0, hx0⟩ := (s wB).nonempty
        exact (abs_nonneg x0).trans (hrad_val wB x0 hx0)
      rw [abs_of_nonneg hge0]
      obtain ⟨q1, l1, hl1⟩ := exists_pay ((tok_payload (I := fixed ℝ) (grainLo (s wB))).trans (fixedTok ℝ q.stage))
      obtain ⟨q2, h2s, hh2⟩ := exists_pay ((tok_payload (I := fixed ℝ) (grainHi (s wB))).trans (fixedTok ℝ q1.stage))
      have hmlo := (memPay (x := (grainLo (s wB) : fixed ℝ)) (payAt hl1.symm q2)
        (by rw [congrFun hus wB]; exact payAt h2 (q1.comp q2))).mp (grainLo_mem (s wB))
      have hmhi := (memPay (x := (grainHi (s wB) : fixed ℝ)) hh2.symm
        (by rw [congrFun hus wB]; exact payAt h2 (q1.comp q2))).mp (grainHi_mem (s wB))
      have hall_lo : ∀ᶠ k in base q2.stage, ∀ y ∈ ss (q (q1 (q2 k))) (ws (q1 (q2 k))), l1 (q2 k) ≤ y := by
        by_contra hnot
        have hbad : ∀ᶠ k in base q2.stage, ∃ y ∈ ss (q (q1 (q2 k))) (ws (q1 (q2 k))), y < l1 (q2 k) := by
          have hor := (Ultrafilter.eventually_or (f := uf.map (trim q2.stage))).mp
            (Eventually.of_forall fun k => Classical.em (∀ y ∈ ss (q (q1 (q2 k))) (ws (q1 (q2 k))), l1 (q2 k) ≤ y))
          exact (hor.resolve_left hnot).mono fun k hk => by push Not at hk; exact hk
        obtain ⟨q3, _, hq3⟩ := reindex_of_eventually hbad
        let y0 : Hy ℝ := germ q3.stage (fun k => (hq3 k).choose)
        have hy0_mem : HFinset.mem y0 (s wB).points :=
          (memPay (x := (y0 : fixed ℝ)) (payFixed y0 rfl)
            (by rw [congrFun hus wB]; exact payAt h2 ((q1.comp q2).comp q3))).mpr
            (Eventually.of_forall fun k => (hq3 k).choose_spec.1)
        have hgle := grainLo_le hy0_mem
        rw [fixedPay (x := (grainLo (s wB) : fixed ℝ)) (payAt (payAt hl1.symm q2) q3)] at hgle
        have hle_ev := (hyPred₂_iff (· ≤ ·)).mp hgle
        obtain ⟨k, hk⟩ := hle_ev.exists
        linarith [(hq3 k).choose_spec.2]
      have hall_hi : ∀ᶠ k in base q2.stage, ∀ y ∈ ss (q (q1 (q2 k))) (ws (q1 (q2 k))), y ≤ h2s k := by
        by_contra hnot
        have hbad : ∀ᶠ k in base q2.stage, ∃ y ∈ ss (q (q1 (q2 k))) (ws (q1 (q2 k))), h2s k < y := by
          have hor := (Ultrafilter.eventually_or (f := uf.map (trim q2.stage))).mp
            (Eventually.of_forall fun k => Classical.em (∀ y ∈ ss (q (q1 (q2 k))) (ws (q1 (q2 k))), y ≤ h2s k))
          exact (hor.resolve_left hnot).mono fun k hk => by push Not at hk; exact hk
        obtain ⟨q3, _, hq3⟩ := reindex_of_eventually hbad
        let y0 : Hy ℝ := germ q3.stage (fun k => (hq3 k).choose)
        have hy0_mem : HFinset.mem y0 (s wB).points :=
          (memPay (x := (y0 : fixed ℝ)) (payFixed y0 rfl)
            (by rw [congrFun hus wB]; exact payAt h2 ((q1.comp q2).comp q3))).mpr
            (Eventually.of_forall fun k => (hq3 k).choose_spec.1)
        have hgle := le_grainHi hy0_mem
        rw [fixedPay (x := (grainHi (s wB) : fixed ℝ)) (payAt hh2.symm q3)] at hgle
        have hle_ev := (hyPred₂_iff (· ≤ ·)).mp hgle
        obtain ⟨k, hk⟩ := hle_ev.exists
        linarith [(hq3 k).choose_spec.2]
      change ieval radArr wB ≤ _
      rw [reindexGerm_M05a h1 (q1.comp q2),
        fixedPay (x := (grainLo (s wB) : fixed ℝ)) (payAt hl1.symm q2),
        fixedPay (x := (grainHi (s wB) : fixed ℝ)) hh2.symm, abs_germ, abs_germ]
      change hyPred₂ (· ≤ ·) _ (hyMap₂ max _ _)
      rw [hyMap₂_germ]
      refine (hyPred₂_iff (· ≤ ·)).mpr ?_
      filter_upwards [hmlo, hmhi, hall_lo, hall_hi] with k hlo_m hhi_m hlo_all hhi_all
      have hne : (ss (q ((q1.comp q2) k)) (ws ((q1.comp q2) k))).Nonempty := ⟨_, hlo_m⟩
      rw [dif_pos hne]
      have hmin_eq : (ss _ _).min' hne = l1 (q2 k) :=
        le_antisymm (Finset.min'_le _ _ hlo_m) (hlo_all _ (Finset.min'_mem _ hne))
      have hmax_eq : (ss _ _).max' hne = h2s k :=
        le_antisymm (hhi_all _ (Finset.max'_mem _ hne)) (Finset.le_max' _ _ hhi_m)
      rw [hmin_eq, hmax_eq]
    have hmod_max : G.Mod (max |grainLo (s wB)| |grainHi (s wB)|) :=
      mod_max_M05a (mod_iff.mpr (by simpa only [abs_abs] using mod_iff.mp hlo))
        (mod_iff.mpr (by simpa only [abs_abs] using mod_iff.mp hhi))
    obtain ⟨n, hn⟩ := mod_iff.mp hmod_max
    exact mod_iff.mpr ⟨n, hle.trans ((le_abs_self _).trans hn)⟩
  have hBnn : 0 ≤ B := by
    obtain ⟨x0, hx0⟩ := (s wB).nonempty
    exact (abs_nonneg x0).trans (hrad_val wB x0 hx0)
  -- Enumerate every `(s w).points` via `HFin N`!
  obtain ⟨rN, ns, hns⟩ := exists_pay ((tok_payload (I := fixed ℕ) N).trans (fixedTok ℕ r.stage))
  let hΩN := atStage hΩ' rN
  have hN_ge : ∀ᶠ k in base rN.stage, ∀ w : α (r (rN k)), (ss (rN k) w).card ≤ ns k := by
    by_contra hnot
    have hbad : ∀ᶠ k in base rN.stage, ∃ w : α (r (rN k)), ns k < (ss (rN k) w).card := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim rN.stage))).mp
        (Eventually.of_forall fun k => Classical.em (∀ w : α (r (rN k)), (ss (rN k) w).card ≤ ns k))
      exact (hor.resolve_left hnot).mono fun k hk => by push Not at hk; exact hk
    obtain ⟨q, _, hq⟩ := reindex_of_eventually hbad
    let w0 : E.Ω := pack (atStage hΩN q) (fun k => (hq k).choose)
    have hw0_pay : payload w0 = pay q.stage (fun k => (hq k).choose) := payPack _ _
    have hle := hwN w0
    rw [hcard_eq w0, hcard_eq wN] at hle
    have hev1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt hcard_pay rN) q) hw0_pay)
    have hN_eq : N = germ q.stage (fun k => ns (q k)) := reindexNat (fixedPay (x := (N : fixed ℕ)) hns.symm) q
    rw [← hcard_eq w0, hev1, show hnatToReal N = germ q.stage (fun k => (ns (q k) : ℝ)) by
      rw [hN_eq, hnatToReal, hyMap_germ]] at hle
    obtain ⟨k, hk⟩ := ((hyPred₂_iff (· ≤ ·)).mp hle).exists
    have hlt := (hq k).choose_spec
    have : (ns (q k) : ℝ) < ((ss (rN (q k)) (hq k).choose).card : ℝ) := by exact_mod_cast hlt
    linarith
  have hN_pos : ∀ᶠ k in base rN.stage, 0 < ns k := by
    obtain ⟨w0⟩ := E.ne
    obtain ⟨q, ws, hws⟩ := exists_pay ((tok_payload w0).trans hΩN)
    have h1 : ∀ᶠ k in base q.stage, 0 < ns (q k) := by
      filter_upwards [reidx_mono_M05a q (reidx_mono_M05a rN hne_ev), reidx_mono_M05a q hN_ge] with k hne hge
      exact lt_of_lt_of_le (Finset.card_pos.mpr (hne (ws k))) (hge (ws k))
    exact (reidx_iff q).mpr h1
  let eFn : ∀ k, α (r (rN k)) × Fin (ns k) → ℝ := fun k p =>
    let l := (ss (rN k) p.1).toList
    if h : p.2.val < l.length then l.get ⟨p.2.val, h⟩
    else if h0 : 0 < l.length then l.get ⟨0, h0⟩ else 0
  have hN_tok : (HFin N).token = GermKit.g rN.stage (fun k => Fin (ns k)) :=
    fin_token (fixedPay (x := (N : fixed ℕ)) hns.symm)
  obtain ⟨rE, e, he_ev⟩ := pack_prod_arr hΩN hN_tok eFn
  refine ⟨s, N, B, e, hmN, hmB, hBnn, ⟨us, hus⟩, hs_gr', ?_, ?_, fun w x hx => (hrad_val w x hx).trans (hwB w)⟩
  · intro w idx
    obtain ⟨q, ws, hws⟩ := exists_pay ((tok_payload w).trans (atStage hΩN rE))
    obtain ⟨q2, is, his⟩ := exists_pay ((tok_payload idx).trans (atStage (atStage hN_tok rE) q))
    have hev := he_ev (q := q.comp q2) (payAt hws.symm q2) his.symm
    have hss_w := evalPay (finsetTok (fixedTok ℝ q2.stage))
      (payAt (payAt (payAt hss.symm rN) rE) (q.comp q2)) (payAt hws.symm q2)
    rw [congrFun hus w]
    refine (memPay (x := (ieval e (zip w idx) : fixed ℝ)) (payFixed (ieval e (zip w idx)) hev) hss_w).mpr ?_
    filter_upwards [reidx_mono_M05a (q.comp q2) (reidx_mono_M05a rE (reidx_mono_M05a rN hne_ev))] with k hne
    dsimp only [eFn]
    split_ifs with h1 h2
    · exact Finset.mem_toList.mp (List.get_mem _ _)
    · exact Finset.mem_toList.mp (List.get_mem _ _)
    · exact (h2 (by rw [Finset.length_toList]; exact Finset.card_pos.mpr (hne _))).elim
  · intro w x hx
    obtain ⟨q, ws, hws⟩ := exists_pay ((tok_payload w).trans (atStage hΩN rE))
    obtain ⟨q2, xs, hxs⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ q.stage))
    have hss_w := evalPay (finsetTok (fixedTok ℝ q2.stage))
      (payAt (payAt (payAt hss.symm rN) rE) (q.comp q2)) (payAt hws.symm q2)
    have hmem := (memPay (x := (x : fixed ℝ)) hxs.symm (by rw [congrFun hus w]; exact hss_w)).mp hx
    obtain ⟨q3, _, hq3⟩ := reindex_of_eventually (hmem.and ((reidx_mono_M05a (q.comp q2) (reidx_mono_M05a rE hN_ge)).and
      (reidx_mono_M05a (q.comp q2) (reidx_mono_M05a rE hN_pos))))
    let pickIdx : ∀ k, Fin (ns (rE (q (q2 (q3 k))))) := fun k =>
      let l := (ss (rN (rE (q (q2 (q3 k))))) (ws (q2 (q3 k)))).toList
      have hx_l : xs (q3 k) ∈ l := Finset.mem_toList.mpr (hq3 k).1
      have hidx := List.mem_iff_get.mp hx_l
      ⟨hidx.choose.val, lt_of_lt_of_le hidx.choose.isLt
        (by rw [Finset.length_toList]; exact (hq3 k).2.1 (ws (q2 (q3 k))))⟩
    let idx : HFin N := pack (atStage (atStage (atStage hN_tok rE) q) (q2.comp q3)) pickIdx
    have hidx_pay : payload idx = pay q3.stage pickIdx := payPack _ _
    refine ⟨idx, ?_⟩
    have hev := he_ev (q := (q.comp q2).comp q3) (payAt hws.symm (q2.comp q3)) hidx_pay
    rw [hev, fixedPay (x := (x : fixed ℝ)) (payAt hxs.symm q3)]
    apply germ_eq.mpr
    refine Eventually.of_forall fun k => ?_
    dsimp only [eFn, pickIdx, Reidx.comp]
    have hx_l : xs (q3 k) ∈ (ss (rN (rE (q (q2 (q3 k))))) (ws (q2 (q3 k)))).toList := Finset.mem_toList.mpr (hq3 k).1
    have hidx := List.mem_iff_get.mp hx_l
    rw [dite_eq_left hidx.choose.isLt]
    exact hidx.choose_spec

theorem legal_ray_cut (X : E.Ray) (t : Hy ℝ) : LegalFam (fun w => (X w).cut t) := by
  intro Q u
  have h : C.zoneSpace.plot (I := Q) (fun j => Law.code ((X (ieval u (ieval (iid Q.obj) j))).cut t).zone) :=
    (X.legal Q u).1 Q (iid Q.obj) (fun _ => t) (internalConst Q.obj (B := fixed ℝ) t)
  exact cut_plot_congr_M05a E (fun j => by rw [idEval Q.obj j]) X h

theorem legal_ray_shift (X : E.Ray) (a : Hy ℝ) (ma : G.Mod a) :
    ∀ (Q : Probe) (u : Arr Q.obj E.Ω),
      Plot (I := Q) (fun q => fun t : fixed ℝ => (flagShift (X (ieval u q)) a ma).cut t) ∧
      ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
        (fun q => (s q).points) ∧ ∀ q, Grained (flagShift (X (ieval u q)) a ma).cut (s q) := by
  intro Q u
  obtain ⟨hplot, s, hs_int, hs_gr⟩ := X.legal Q u
  refine ⟨fun P v t ht => ?_, ?_⟩
  · obtain ⟨t', ht'⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y) ht
      (internalConst P.obj (B := fixed ℝ) a)
    have h1 := hplot P v (fun p => t p - a) ⟨t', ht'⟩
    exact h1
  · obtain ⟨us, hus⟩ := hs_int
    obtain ⟨j0, α, hQ⟩ := obj_single_tok Q.obj
    obtain ⟨r1, ss, hss⟩ := exists_pay ((tok_payload us).trans (arrTok hQ (finsetTok (fixedTok ℝ j0))))
    obtain ⟨r2, as, has⟩ := exists_pay ((tok_payload (I := fixed ℝ) a).trans (fixedTok ℝ r1.stage))
    let hQ' := atStage (atStage hQ r1) r2
    let us' : Arr Q.obj (HFinset (fixed ℝ)) := pack (arrTok hQ' (finsetTok (fixedTok ℝ r2.stage)))
      (fun k q => (ss (r2 k) q).image (fun x => x + as k))
    have hus'_pay : payload us' = pay r2.stage (fun k q => (ss (r2 k) q).image (fun x => x + as k)) := payPack _ _
    have hs'_grain (q : Q) : ∃ g : W3.Grain G, g.points = ieval us' q ∧ Grained (flagShift (X (ieval u q)) a ma).cut g := by
      have ha_eq : a = germ r2.stage as := fixedPay (x := (a : fixed ℝ)) has.symm
      have hmem : ∀ y : Hy ℝ, HFinset.mem y (ieval us' q) ↔ HFinset.mem (y - a) (s q).points := fun y => by
        obtain ⟨t1, qs, hqs⟩ := exists_pay ((tok_payload q).trans hQ')
        obtain ⟨t2, ys, hys⟩ := exists_pay ((tok_payload (I := fixed ℝ) y).trans (fixedTok ℝ t1.stage))
        have hy_eq : y = germ t2.stage ys := fixedPay (x := (y : fixed ℝ)) hys.symm
        have hsub : y - a = germ t2.stage (fun k => ys k - as (t1 (t2 k))) := by
          rw [hy_eq, reindexGerm_M05a ha_eq (t1.comp t2)]
          change hyMap₂ (fun u v : ℝ => u - v) (germ t2.stage ys) (germ t2.stage (fun k => as (t1 (t2 k)))) = _
          rw [hyMap₂_germ]
        have he1 := evalPay (finsetTok (fixedTok ℝ t2.stage)) (payAt (payAt hus'_pay t1) t2) (payAt hqs.symm t2)
        have he2 := evalPay (finsetTok (fixedTok ℝ t2.stage)) (payAt (payAt (payAt hss.symm r2) t1) t2) (payAt hqs.symm t2)
        rw [memPay (x := (y : fixed ℝ)) hys.symm he1,
          congrFun hus q, memPay (x := (show fixed ℝ from (y : Hy ℝ) - a)) (payFixed ((y : Hy ℝ) - a) hsub) he2]
        constructor
        · intro h; refine h.mono fun k hk => ?_
          obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hk
          have : ys k - as (t1 (t2 k)) = z := by linarith
          rwa [this]
        · intro h; refine h.mono fun k hk => Finset.mem_image.mpr ⟨ys k - as (t1 (t2 k)), hk, by ring⟩
      have hne : ∃ x, HFinset.mem x (ieval us' q) := by
        obtain ⟨x0, hx0⟩ := (s q).nonempty
        exact ⟨x0 + a, (hmem (x0 + a)).mpr (by simpa only [add_sub_cancel_right] using hx0)⟩
      have hmod : ∀ {y}, HFinset.mem y (ieval us' q) → G.Mod y := fun {y} hy => by
        have hm := (s q).mod ((hmem y).mp hy)
        have hadd := mod_add hm ma; rwa [sub_add_cancel] at hadd
      have hlight : Light G (ieval us' q) := by
        refine ⟨?_⟩
        have hle : hnatToReal (HFinset.card (ieval us' q)) ≤ hnatToReal (HFinset.card (s q).points) := by
          obtain ⟨t1, qs, hqs⟩ := exists_pay ((tok_payload q).trans hQ')
          have he1 := evalPay (finsetTok (fixedTok ℝ t1.stage)) (payAt hus'_pay t1) hqs.symm
          have he2 := evalPay (finsetTok (fixedTok ℝ t1.stage)) (payAt (payAt hss.symm r2) t1) hqs.symm
          rw [cardPay (fixedTok ℝ t1.stage) he1, congrFun hus q, cardPay (fixedTok ℝ t1.stage) he2,
            hnatToReal, hnatToReal, hyMap_germ, hyMap_germ]
          exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by exact_mod_cast Finset.card_image_le)
        obtain ⟨n, hn⟩ := mod_iff.mp (s q).light.1
        exact mod_iff.mpr ⟨n, by rw [abs_of_nonneg (hnatToReal_nonneg_aux _)]; exact hle.trans ((le_abs_self _).trans hn)⟩
      let g : W3.Grain G := ⟨ieval us' q, hlight, hne, hmod⟩
      refine ⟨g, rfl, ?_, ?_, ?_⟩
      · intro x y hxy
        exact (hs_gr q).le fun z hz h => by
          have hz' := hxy (z + a) ((hmem (z + a)).mpr (by simpa only [add_sub_cancel_right] using hz)) (by linarith)
          linarith
      · intro x hx
        exact (hs_gr q).full fun z hz => by linarith [hx (z + a) ((hmem (z + a)).mpr (by simpa only [add_sub_cancel_right] using hz))]
      · intro x hx
        exact (hs_gr q).empty fun z hz => by linarith [hx (z + a) ((hmem (z + a)).mpr (by simpa only [add_sub_cancel_right] using hz))]
    exact ⟨fun q => (hs'_grain q).choose, ⟨us', funext fun q => (hs'_grain q).choose_spec.1⟩,
      fun q => (hs'_grain q).choose_spec.2⟩

theorem legal_ray_sup (X Y : E.Ray) :
    ∀ (Q : Probe) (u : Arr Q.obj E.Ω),
      Plot (I := Q) (fun q => fun t : fixed ℝ => (flagSup (X (ieval u q)) (Y (ieval u q))).cut t) ∧
      ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
        (fun q => (s q).points) ∧ ∀ q, Grained (flagSup (X (ieval u q)) (Y (ieval u q))).cut (s q) := by
  intro Q u
  obtain ⟨hpX, sX, hsX_int, hsX_gr⟩ := X.legal Q u
  obtain ⟨hpY, sY, hsY_int, hsY_gr⟩ := Y.legal Q u
  refine ⟨fun P v t ht => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := internalComp ⟨u, rfl⟩ ⟨v, rfl⟩
    have hwire : Plot (I := P) (fun p => (E.V (ieval u (ieval v p))).wire) := by
      have h1 := E.legal_wire P w; convert h1 using 1; funext p; rw [← congrFun hw p]
    have hprod := EnginePlot.Coherent.legal_prod hwire hwire
    have hfst := EnginePlot.Coherent.legal_fst hwire hwire
    have hsnd := EnginePlot.Coherent.legal_snd hwire hwire
    have hadd : Plot (I := P) (fun p => Knobs.add (E.V (ieval u (ieval v p))).wire) :=
      EnginePlot.Coherent.legal_hadd hprod hwire hfst hsnd
    have hpx := hpX P v t ht
    have hpy := hpY P v t ht
    have hp := C.legal_prodZone _ _ _ _ hwire hwire hpx hpy
    exact C.legal_imageZone _ _ _ _ hprod hwire hp hadd
  · obtain ⟨uX, huX⟩ := hsX_int; obtain ⟨uY, huY⟩ := hsY_int
    obtain ⟨j0, α, hQ⟩ := obj_single_tok Q.obj
    obtain ⟨r1, sx, hsx⟩ := exists_pay ((tok_payload uX).trans (arrTok hQ (finsetTok (fixedTok ℝ j0))))
    obtain ⟨r2, sy, hsy⟩ := exists_pay ((tok_payload uY).trans (arrTok (atStage hQ r1) (finsetTok (fixedTok ℝ r1.stage))))
    let hQ' := atStage (atStage hQ r1) r2
    let us : Arr Q.obj (HFinset (fixed ℝ)) := pack (arrTok hQ' (finsetTok (fixedTok ℝ r2.stage)))
      (fun k q => sx (r2 k) q ∪ sy k q)
    have hus_pay : payload us = pay r2.stage (fun k q => sx (r2 k) q ∪ sy k q) := payPack _ _
    have hgr (q : Q) : ∃ g : W3.Grain G, g.points = ieval us q ∧ Grained (flagSup (X (ieval u q)) (Y (ieval u q))).cut g := by
      have hmem : ∀ y : Hy ℝ, HFinset.mem y (ieval us q) ↔ HFinset.mem y (sX q).points ∨ HFinset.mem y (sY q).points := fun y => by
        obtain ⟨t1, qs, hqs⟩ := exists_pay ((tok_payload q).trans hQ')
        obtain ⟨t2, ys, hys⟩ := exists_pay ((tok_payload (I := fixed ℝ) y).trans (fixedTok ℝ t1.stage))
        have he := evalPay (finsetTok (fixedTok ℝ t2.stage)) (payAt (payAt hus_pay t1) t2) (payAt hqs.symm t2)
        have hex := evalPay (finsetTok (fixedTok ℝ t2.stage)) (payAt (payAt (payAt hsx.symm r2) t1) t2) (payAt hqs.symm t2)
        have hey := evalPay (finsetTok (fixedTok ℝ t2.stage)) (payAt (payAt hsy.symm t1) t2) (payAt hqs.symm t2)
        rw [memPay (x := (y : fixed ℝ)) hys.symm he, congrFun huX q, congrFun huY q,
          memPay (x := (y : fixed ℝ)) hys.symm hex, memPay (x := (y : fixed ℝ)) hys.symm hey]
        exact ⟨fun h => (Ultrafilter.eventually_or (f := uf.map (trim t2.stage))).mp (h.mono fun k hk => Finset.mem_union.mp hk),
          fun h => h.elim (fun h1 => h1.mono fun k hk => Finset.mem_union_left _ hk)
            (fun h2 => h2.mono fun k hk => Finset.mem_union_right _ hk)⟩
      have hne : ∃ x, HFinset.mem x (ieval us q) := by
        obtain ⟨x0, hx0⟩ := (sX q).nonempty; exact ⟨x0, (hmem x0).mpr (Or.inl hx0)⟩
      have hmod : ∀ {y}, HFinset.mem y (ieval us q) → G.Mod y := fun {y} hy =>
        ((hmem y).mp hy).elim ((sX q).mod) ((sY q).mod)
      have hlight : Light G (ieval us q) := by
        refine ⟨?_⟩
        have hle : hnatToReal (HFinset.card (ieval us q)) ≤
            hnatToReal (HFinset.card (sX q).points) + hnatToReal (HFinset.card (sY q).points) := by
          obtain ⟨t1, qs, hqs⟩ := exists_pay ((tok_payload q).trans hQ')
          have he := evalPay (finsetTok (fixedTok ℝ t1.stage)) (payAt hus_pay t1) hqs.symm
          have hex := evalPay (finsetTok (fixedTok ℝ t1.stage)) (payAt (payAt hsx.symm r2) t1) hqs.symm
          have hey := evalPay (finsetTok (fixedTok ℝ t1.stage)) (payAt hsy.symm t1) hqs.symm
          rw [cardPay (fixedTok ℝ t1.stage) he, congrFun huX q, congrFun huY q,
            cardPay (fixedTok ℝ t1.stage) hex, cardPay (fixedTok ℝ t1.stage) hey,
            hnatToReal, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ, hyMap_germ]
          change hyPred₂ (· ≤ ·) _ (hyMap₂ (· + ·) _ _)
          rw [hyMap₂_germ]
          exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by exact_mod_cast Finset.card_union_le _ _)
        obtain ⟨n, hn⟩ := mod_iff.mp (mod_add (sX q).light.1 (sY q).light.1)
        exact mod_iff.mpr ⟨n, by rw [abs_of_nonneg (hnatToReal_nonneg_aux _)]; exact hle.trans ((le_abs_self _).trans hn)⟩
      let g : W3.Grain G := ⟨ieval us q, hlight, hne, hmod⟩
      refine ⟨g, rfl, ?_, ?_, ?_⟩
      · intro x y hxy
        exact sup_le_sup ((hsX_gr q).le fun z hz => hxy z ((hmem z).mpr (Or.inl hz)))
          ((hsY_gr q).le fun z hz => hxy z ((hmem z).mpr (Or.inr hz)))
      · intro x hx
        change (X (ieval u q)).cut x ⊔ (Y (ieval u q)).cut x = ⊤
        rw [(hsX_gr q).full fun z hz => hx z ((hmem z).mpr (Or.inl hz)), top_sup_eq]
      · intro x hx
        change (X (ieval u q)).cut x ⊔ (Y (ieval u q)).cut x = ⊥
        rw [(hsX_gr q).empty fun z hz => hx z ((hmem z).mpr (Or.inl hz)),
          (hsY_gr q).empty fun z hz => hx z ((hmem z).mpr (Or.inr hz)), bot_sup_eq]
    exact ⟨fun q => (hgr q).choose, ⟨us, funext fun q => (hgr q).choose_spec.1⟩,
      fun q => (hgr q).choose_spec.2⟩

private theorem subJoin_zone_eq_aux {K : Obj.{0}} (smK : G.Small K) (V : C.Obj)
    (Uf : K → V.Sub) (hUf : LegalFam (fun k => (Uf k).zone)) :
    (subJoin smK Uf hUf).zone =
      C.zoneSup V.den (C.imageZone (C.piZone smK (fun k => (Uf k).zone))
        (Knobs.codiag K V.wire)) := by
  letI : κ.Ar K := κ.arity smK
  apply C.ext; ext y
  rw [C.repr_zoneSup]
  constructor
  · intro hy
    have hy_num : y ∈ C.repr ⊤ V.num := (subJoin smK Uf hUf).hi ⊤ hy
    have hmem := (Sub.view_mem (subJoin smK Uf hUf) hy_num).mpr hy
    obtain ⟨x, hx_pi, hxeq⟩ := (Hom.mem_image (codiagHom smK V) _ _).mp hmem
    obtain ⟨px, hpx_num, rfl⟩ := view_exists x
    have hpx_pi : px ∈ C.repr ⊤ (C.piZone smK (fun k => (Uf k).zone)) :=
      (Sub.view_mem (subPi smK (HXSysGlobal.Obj.legal_const V) Uf hUf) hpx_num).mp hx_pi
    have hdiff : C.act (Knobs.codiag K V.wire) px - y ∈ C.repr ⊤ V.den := view_eq_iff.mp hxeq
    refine ⟨y - C.act (Knobs.codiag K V.wire) px, ?_, C.act (Knobs.codiag K V.wire) px,
      (C.repr_image _ _ _).mpr ⟨px, hpx_pi, rfl⟩, sub_add_cancel _ _⟩
    have hneg : y - C.act (Knobs.codiag K V.wire) px = -(C.act (Knobs.codiag K V.wire) px - y) := by abel
    rw [hneg]; exact (C.repr ⊤ V.den).neg_mem hdiff
  · rintro ⟨d, hd, z, hz, rfl⟩
    obtain ⟨px, hpx_pi, rfl⟩ := (C.repr_image _ _ z).mp hz
    have hpx_num : px ∈ C.repr ⊤ (objPow smK V).num :=
      (subPi smK (HXSysGlobal.Obj.legal_const V) Uf hUf).hi ⊤ hpx_pi
    let x : (objPow smK V).El ⊤ := (objPow smK V).view px hpx_num
    have hx_pi : (subPi smK (HXSysGlobal.Obj.legal_const V) Uf hUf).contains x :=
      (Sub.view_mem _ hpx_num).mpr hpx_pi
    have him_mem : (subJoin smK Uf hUf).contains (codiagHom smK V x) :=
      (Hom.mem_image (codiagHom smK V) _ _).mpr ⟨x, hx_pi, rfl⟩
    have hact_mem : C.act (Knobs.codiag K V.wire) px ∈ C.repr ⊤ (subJoin smK Uf hUf).zone :=
      (Sub.view_mem (subJoin smK Uf hUf) _).mp him_mem
    exact (C.repr ⊤ (subJoin smK Uf hUf).zone).add_mem ((subJoin smK Uf hUf).lo ⊤ hd) hact_mem

set_option maxHeartbeats 600000 in
theorem legal_ray_combine (X Y : E.Ray) (f : Hy ℝ → Hy ℝ → Hy ℝ) (hf : CanCombine G f) :
    ∀ (Q : Probe) (u : Arr Q.obj E.Ω),
      Plot (I := Q) (fun q => fun t : fixed ℝ => (flagCombine (X (ieval u q)) (Y (ieval u q)) f hf).cut t) ∧
      ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
        (fun q => (s q).points) ∧ ∀ q, Grained (flagCombine (X (ieval u q)) (Y (ieval u q)) f hf).cut (s q) := by
  obtain ⟨sX, NX, BX, eX, hmNX, _, _, _, hsX_gr, heX_mem, heX_surj, _⟩ := E.ray_uniform_grain X
  obtain ⟨sY, NY, BY, eY, hmNY, _, _, _, hsY_gr, heY_mem, heY_surj, _⟩ := E.ray_uniform_grain Y
  let K : Obj.{0} := ProdObj (HFin NX) (HFin NY)
  have smK : G.Small K := small_prodObj ⟨(finite_fin NX).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact hmNX⟩
    ⟨(finite_fin NY).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact hmNY⟩
  have hcut_eq (w : E.Ω) (t : Hy ℝ) :
      (flagCombine (X w) (Y w) f hf).cut t =
        subJoin smK (fun p : K =>
          if t ≤ f (ieval eX (zip w (left p))) (ieval eY (zip w (right p)))
          then (X w).cut (ieval eX (zip w (left p))) ⊓ (Y w).cut (ieval eY (zip w (right p)))
          else ⊥) (by
            have hle : ∃ q : Arr K (fixed Prop), ∀ p : K,
                Truth (ieval q p) ↔ t ≤ f (ieval eX (zip w (left p))) (ieval eY (zip w (right p))) := by
              have hfx : IsInternal (A := K) (B := fixed ℝ) (fun p => ieval eX (zip w (left p))) :=
                internalComp ⟨eX, rfl⟩ (zip_internal (internalConst K w) in_left)
              have hfy : IsInternal (A := K) (B := fixed ℝ) (fun p => ieval eY (zip w (right p))) :=
                internalComp ⟨eY, rfl⟩ (zip_internal (internalConst K w) in_right)
              have hff := hf.internal ⟨K, small_testable smK⟩ _ _ hfx hfy
              exact internal_real_le (internalConst K (B := fixed ℝ) t) hff
            have hX : LegalFam (fun p : K => ((X w).cut (ieval eX (zip w (left p)))).zone) :=
              legalFam_comp (fun Q r => ErXtrClean.legal_iff.mp (X w).legal Q r)
                (internalComp ⟨eX, rfl⟩ (zip_internal (internalConst K w) in_left))
            have hY : LegalFam (fun p : K => ((Y w).cut (ieval eY (zip w (right p)))).zone) :=
              legalFam_comp (fun Q r => ErXtrClean.legal_iff.mp (Y w).legal Q r)
                (internalComp ⟨eY, rfl⟩ (zip_internal (internalConst K w) in_right))
            exact legalFam_ite_sub hle (legalFam_inf_sub hX hY) (legalFam_const_sub ⊥)) := by
    apply le_antisymm
    · apply cut_flagCombine_le.mpr; intro a b ht
      rcases lt_or_ge (grainHi (sX w)) a with h1 | h1
      · rw [(hsX_gr w).empty (fun x hxm => (le_grainHi hxm).trans_lt h1), bot_inf_eq]; exact bot_le
      rcases lt_or_ge (grainHi (sY w)) b with h2 | h2
      · rw [(hsY_gr w).empty (fun y hym => (le_grainHi hym).trans_lt h2), inf_bot_eq]; exact bot_le
      rw [← grained_ceil (hsX_gr w) h1, ← grained_ceil (hsY_gr w) h2]
      obtain ⟨ha_mem, ha_le, _⟩ := grainCeil_spec (sX w) h1
      obtain ⟨hb_mem, hb_le, _⟩ := grainCeil_spec (sY w) h2
      obtain ⟨kx, hkx⟩ := heX_surj w _ ha_mem
      obtain ⟨ky, hky⟩ := heY_surj w _ hb_mem
      refine le_trans ?_ (le_subJoin smK _ _ (zip kx ky))
      simp only [left_zip, right_zip, hkx, hky, ite_eq_left (ht.trans (hf.mono ha_le hb_le))]
      exact le_rfl
    · apply subJoin_le smK; intro p
      split_ifs with h
      · exact le_cut_flagCombine h
      · exact bot_le
  intro Q u
  refine ⟨fun P v t ht => ?_, ?_⟩
  · -- Show `C.zoneSpace.plot` via `C.legal_piZone` + `C.legal_imageZone` of `Knobs.copi` over fixed small `K`!
    letI : κ.Ar K := κ.arity smK
    obtain ⟨wArr, hwArr⟩ := internalComp ⟨u, rfl⟩ ⟨v, rfl⟩
    let PK : Probe := ⟨ProdObj P.obj K, prod_testable_M05a P.test (small_testable smK)⟩
    have hwireP : Plot (I := P) (fun p => (E.V (ieval u (ieval v p))).wire) := by
      have h1 := E.legal_wire P wArr; convert h1 using 1; funext p; rw [← congrFun hwArr p]
    have hwirePK : Plot (I := PK) (fun pk => (E.V (ieval u (ieval v (left pk)))).wire) := by
      obtain ⟨w2, hw2⟩ := internalComp ⟨wArr, rfl⟩ in_left
      have h1 := E.legal_wire PK w2; convert h1 using 1; funext pk; rw [← congrFun hw2 pk, ← congrFun hwArr (left pk)]
    have hfx : IsInternal (A := PK.obj) (B := fixed ℝ) (fun pk => ieval eX (zip (ieval wArr (left pk)) (left (right pk)))) :=
      internalComp ⟨eX, rfl⟩ (zip_internal (internalComp ⟨wArr, rfl⟩ in_left) (internalComp in_left in_right))
    have hfy : IsInternal (A := PK.obj) (B := fixed ℝ) (fun pk => ieval eY (zip (ieval wArr (left pk)) (right (right pk)))) :=
      internalComp ⟨eY, rfl⟩ (zip_internal (internalComp ⟨wArr, rfl⟩ in_left) (internalComp in_right in_right))
    have hff := hf.internal PK _ _ hfx hfy
    have htPK : IsInternal (A := PK.obj) (B := fixed ℝ) (fun pk => t (left pk)) := internalComp ht in_left
    obtain ⟨qle, hqle⟩ := internal_real_le htPK hff
    obtain ⟨vPK, hvPK⟩ := internalComp ⟨v, rfl⟩ in_left
    have hpX : C.zoneSpace.plot (I := PK) (fun pk => Law.code ((X (ieval u (ieval v (left pk)))).cut
        (ieval eX (zip (ieval wArr (left pk)) (left (right pk))))).zone) := by
      have h1 : C.zoneSpace.plot (I := PK) (fun pk => Law.code ((X (ieval u (ieval vPK pk))).cut
          (ieval eX (zip (ieval wArr (left pk)) (left (right pk))))).zone) :=
        (X.legal Q u).1 PK vPK _ hfx
      exact cut_plot_congr_M05a E (fun pk => by rw [← congrFun hvPK pk]) X h1
    have hpY : C.zoneSpace.plot (I := PK) (fun pk => Law.code ((Y (ieval u (ieval v (left pk)))).cut
        (ieval eY (zip (ieval wArr (left pk)) (right (right pk))))).zone) := by
      have h1 : C.zoneSpace.plot (I := PK) (fun pk => Law.code ((Y (ieval u (ieval vPK pk))).cut
          (ieval eY (zip (ieval wArr (left pk)) (right (right pk))))).zone) :=
        (Y.legal Q u).1 PK vPK _ hfy
      exact cut_plot_congr_M05a E (fun pk => by rw [← congrFun hvPK pk]) Y h1
    have hpInf : C.zoneSpace.plot (I := PK) (fun pk => Law.code ((X (ieval u (ieval v (left pk)))).cut
        (ieval eX (zip (ieval wArr (left pk)) (left (right pk)))) ⊓
        (Y (ieval u (ieval v (left pk)))).cut (ieval eY (zip (ieval wArr (left pk)) (right (right pk))))).zone) := by
      have hprodPK := EnginePlot.Coherent.legal_prod hwirePK hwirePK
      have hfstPK := EnginePlot.Coherent.legal_fst hwirePK hwirePK
      have hsndPK := EnginePlot.Coherent.legal_snd hwirePK hwirePK
      have hsubPK : Plot (I := PK) (fun pk => Knobs.sub (E.V (ieval u (ieval v (left pk)))).wire) :=
        EnginePlot.Coherent.legal_hsub hprodPK hwirePK hfstPK hsndPK
      have hp := C.legal_prodZone _ _ _ _ hwirePK hwirePK hpX hpY
      have hc := C.legal_cutZone _ _ _ _ hprodPK hwirePK hp hsubPK
      exact C.legal_imageZone _ _ _ _ hprodPK hwirePK hc hfstPK
    have hpDen : C.zoneSpace.plot (I := PK) (fun pk => Law.code (E.V (ieval u (ieval v (left pk)))).den) := by
      obtain ⟨w2, hw2⟩ := internalComp ⟨wArr, rfl⟩ in_left
      have h1 := E.legal_den PK w2; convert h1 using 1; funext pk; rw [← congrFun hw2 pk, ← congrFun hwArr (left pk)]
    have hpTerm : C.zoneSpace.plot (I := PK) (fun pk => Law.code
        (if t (left pk) ≤ f (ieval eX (zip (ieval wArr (left pk)) (left (right pk))))
            (ieval eY (zip (ieval wArr (left pk)) (right (right pk))))
         then ((X (ieval u (ieval v (left pk)))).cut (ieval eX (zip (ieval wArr (left pk)) (left (right pk)))) ⊓
               (Y (ieval u (ieval v (left pk)))).cut (ieval eY (zip (ieval wArr (left pk)) (right (right pk))))).zone
         else (E.V (ieval u (ieval v (left pk)))).den)) :=
      C.zoneSpace.patch qle hpInf hpDen
        (fun pk h => by rw [ite_eq_left ((hqle pk).mp h)])
        (fun pk h => by rw [ite_eq_right (fun h' => h ((hqle pk).mpr h'))])
    have hpPi : C.zoneSpace.plot (I := P) (fun p => Law.code (C.piZone smK (fun k : K =>
        if t p ≤ f (ieval eX (zip (ieval wArr p) (left k))) (ieval eY (zip (ieval wArr p) (right k)))
        then ((X (ieval u (ieval v p))).cut (ieval eX (zip (ieval wArr p) (left k))) ⊓
              (Y (ieval u (ieval v p))).cut (ieval eY (zip (ieval wArr p) (right k)))).zone
        else (E.V (ieval u (ieval v p))).den))) :=
      C.legal_piZone (indexPlot_const_rc P K) (fun _ => smK)
        (fun Q' r' _ _ => by
          obtain ⟨w3, hw3⟩ := internalComp ⟨wArr, rfl⟩ ⟨r', rfl⟩
          have h1 : κ.wireSpace.plot (I := Q') (fun q => Law.code (E.V (ieval w3 q)).wire) := E.legal_wire Q' w3
          convert h1 using 1; funext q; rw [← congrFun hw3 q, ← congrFun hwArr (ieval r' q)])
        (fun Q' r' k' hk' => by
          by_cases hne : Nonempty Q'
          · obtain ⟨q0⟩ := hne
            obtain ⟨a, ha⟩ := hk'.2 q0 (fun _ => rfl)
            have hka : ∀ q : Q', k' q = ieval a q := fun q => payload_inj (ha q)
            obtain ⟨zArr, hzArr⟩ := zip_internal ⟨r', rfl⟩ ⟨a, rfl⟩
            have h1 := C.zoneSpace.reindex hpTerm zArr
            convert h1 using 1; funext q; rw [← congrFun hzArr q, left_zip, right_zip, hka q]
          · exact C.zoneSpace.empty hne _)
    have hpiW : Plot (I := P) (fun p => Knobs.pi (fun _ : K => (E.V (ieval u (ieval v p))).wire)) :=
      EnginePlot.Coherent.legal_pi (L := κ.toKnobs) (P := P) (I := fun _ => K)
        (indexPlot_const P K) (fun _ => κ.arity smK)
        (fun Q' r' _ _ => by
          obtain ⟨w3, hw3⟩ := internalComp ⟨wArr, rfl⟩ ⟨r', rfl⟩
          have h1 : κ.wireSpace.plot (I := Q') (fun q => Law.code (E.V (ieval w3 q)).wire) := E.legal_wire Q' w3
          convert h1 using 1; funext q; rw [← congrFun hw3 q, ← congrFun hwArr (ieval r' q)])
    have hcodiag : Plot (I := P) (fun p => Knobs.codiag K (E.V (ieval u (ieval v p))).wire) :=
      EnginePlot.Coherent.legal_subtotal (L := κ.toKnobs) (P := P) (I := fun _ => K)
        (indexPlot_const P K) (fun _ => κ.arity smK) hwireP
        (boxedU_of_internal (internalConst P.obj (B := IPred K) (Knobs.fullIPred K)))
    have himg := C.legal_imageZone _ _ _ _ hpiW hwireP hpPi hcodiag
    have hdenP : C.zoneSpace.plot (I := P) (fun p => Law.code (E.V (ieval u (ieval v p))).den) := by
      have h1 := E.legal_den P wArr; convert h1 using 1; funext p; rw [← congrFun hwArr p]
    have hprodP := EnginePlot.Coherent.legal_prod hwireP hwireP
    have hfstP := EnginePlot.Coherent.legal_fst hwireP hwireP
    have hsndP := EnginePlot.Coherent.legal_snd hwireP hwireP
    have haddP : Plot (I := P) (fun p => Knobs.add (E.V (ieval u (ieval v p))).wire) :=
      EnginePlot.Coherent.legal_hadd hprodP hwireP hfstP hsndP
    have hsup : C.zoneSpace.plot (I := P) (fun p => Law.code (C.zoneSup (E.V (ieval u (ieval v p))).den
        (C.imageZone (C.piZone smK (fun k : K =>
          if t p ≤ f (ieval eX (zip (ieval wArr p) (left k))) (ieval eY (zip (ieval wArr p) (right k)))
          then ((X (ieval u (ieval v p))).cut (ieval eX (zip (ieval wArr p) (left k))) ⊓
                (Y (ieval u (ieval v p))).cut (ieval eY (zip (ieval wArr p) (right k)))).zone
          else (E.V (ieval u (ieval v p))).den)) (Knobs.codiag K (E.V (ieval u (ieval v p))).wire)))) := by
      have hp := C.legal_prodZone _ _ _ _ hwireP hwireP hdenP himg
      exact C.legal_imageZone _ _ _ _ hprodP hwireP hp haddP
    convert hsup using 1; funext p
    change Law.code ((flagCombine (X (ieval u (ieval v p))) (Y (ieval u (ieval v p))) f hf).cut (t p)).zone = _
    rw [hcut_eq (ieval u (ieval v p)) (t p)]
    congr 1
    let V := E.V (ieval u (ieval v p))
    let Uf : K → V.Sub := fun k =>
      if t p ≤ f (ieval eX (zip (ieval u (ieval v p)) (left k))) (ieval eY (zip (ieval u (ieval v p)) (right k)))
      then (X (ieval u (ieval v p))).cut (ieval eX (zip (ieval u (ieval v p)) (left k))) ⊓
           (Y (ieval u (ieval v p))).cut (ieval eY (zip (ieval u (ieval v p)) (right k)))
      else ⊥
    have hUf_eq : (fun k : K => (Uf k).zone) = (fun k : K =>
        if t p ≤ f (ieval eX (zip (ieval wArr p) (left k))) (ieval eY (zip (ieval wArr p) (right k)))
        then ((X (ieval u (ieval v p))).cut (ieval eX (zip (ieval wArr p) (left k))) ⊓
              (Y (ieval u (ieval v p))).cut (ieval eY (zip (ieval wArr p) (right k)))).zone
        else V.den) := by
      funext k; dsimp only [Uf]; rw [← congrFun hwArr p]; split_ifs <;> rfl
    rw [← hUf_eq]
    exact subJoin_zone_eq_aux smK V Uf _
  · -- Internal grain `q ↦ { f(eX(u q, kx), eY(u q, ky)) | (kx, ky) ∈ K }`!
    have hfx : IsInternal (A := ProdObj Q.obj K) (B := fixed ℝ) (fun qk => ieval eX (zip (ieval u (left qk)) (left (right qk)))) :=
      internalComp ⟨eX, rfl⟩ (zip_internal (internalComp ⟨u, rfl⟩ in_left) (internalComp in_left in_right))
    have hfy : IsInternal (A := ProdObj Q.obj K) (B := fixed ℝ) (fun qk => ieval eY (zip (ieval u (left qk)) (right (right qk)))) :=
      internalComp ⟨eY, rfl⟩ (zip_internal (internalComp ⟨u, rfl⟩ in_left) (internalComp in_right in_right))
    obtain ⟨uf, huf⟩ := hf.internal ⟨ProdObj Q.obj K, prod_testable_M05a Q.test (small_testable smK)⟩ _ _ hfx hfy
    obtain ⟨j0, α, β, hQ, hK⟩ := obj_pair_tok Q.obj K
    obtain ⟨r, fs, hfs⟩ := prod_eval_repr_M05a hQ hK uf
    have hQ' := atStage hQ r; have hK' := atStage hK r
    let gs : Arr Q.obj (HFinset (fixed ℝ)) := pack (arrTok hQ' (finsetTok (fixedTok ℝ r.stage)))
      (fun k q => if hfin : Finite (β (r k)) then
        letI := Fintype.ofFinite (β (r k))
        Finset.univ.image (fun p => fs k (q, p))
       else ∅)
    have hgs_pay : payload gs = pay r.stage
      (fun k q => if hfin : Finite (β (r k)) then
        letI := Fintype.ofFinite (β (r k))
        Finset.univ.image (fun p => fs k (q, p))
       else ∅) := payPack _ _
    have hgrain (q : Q) : ∃ g : W3.Grain G, g.points = ieval gs q ∧
        Grained (flagCombine (X (ieval u q)) (Y (ieval u q)) f hf).cut g := by
      have hmem : ∀ y : Hy ℝ, HFinset.mem y (ieval gs q) ↔
          ∃ p : K, y = f (ieval eX (zip (ieval u q) (left p))) (ieval eY (zip (ieval u q) (right p))) := fun y => by
        obtain ⟨t1, qs, hqs⟩ := exists_pay ((tok_payload q).trans hQ')
        obtain ⟨t2, ys, hys⟩ := exists_pay ((tok_payload (I := fixed ℝ) y).trans (fixedTok ℝ t1.stage))
        have he := evalPay (finsetTok (fixedTok ℝ t2.stage)) (payAt (payAt hgs_pay t1) t2) (payAt hqs.symm t2)
        rw [memPay (x := (y : fixed ℝ)) hys.symm he]
        constructor
        · intro h
          have hfin := reidx_mono_M05a (t1.comp t2) ((finiteAt hK').mp smK.1)
          have hboth : ∀ᶠ k in base t2.stage, ∃ p : β (r (t1 (t2 k))), fs (t1 (t2 k)) (qs (t2 k), p) = ys k := by
            filter_upwards [h, hfin] with k hk hf_k
            dsimp only [Reidx.comp] at hf_k
            rw [dite_eq_left hf_k] at hk
            obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hk
            exact ⟨p, hp⟩
          obtain ⟨t3, _, ht3⟩ := reindex_of_eventually hboth
          let p : K := pack (atStage hK' ((t1.comp t2).comp t3)) (fun k => (ht3 k).choose)
          have hp_pay : payload p = pay t3.stage (fun k => (ht3 k).choose) := payPack _ _
          refine ⟨p, ?_⟩
          have hev := hfs (q := (t1.comp t2).comp t3) (payAt hqs.symm (t2.comp t3)) hp_pay
          rw [fixedPay (x := (y : fixed ℝ)) (payAt hys.symm t3),
            show f (ieval eX (zip (ieval u q) (left p))) (ieval eY (zip (ieval u q) (right p))) = ieval uf (zip q p) by
              simpa only [left_zip, right_zip] using congrFun huf (zip q p), hev]
          exact germ_eq.mpr (Eventually.of_forall fun k => (ht3 k).choose_spec.symm)
        · rintro ⟨p, rfl⟩
          obtain ⟨t3, ps, hps⟩ := exists_pay ((tok_payload p).trans (atStage hK' (t1.comp t2)))
          have hev := hfs (q := (t1.comp t2).comp t3) (payAt hqs.symm (t2.comp t3)) hps.symm
          have hy_eq : f (ieval eX (zip (ieval u q) (left p))) (ieval eY (zip (ieval u q) (right p))) = ieval uf (zip q p) := by
            simpa only [left_zip, right_zip] using congrFun huf (zip q p)
          have hys_eq := germ_eq.mp ((fixedPay (x := (f _ _ : fixed ℝ)) (payAt hys.symm t3)).symm.trans (hy_eq.trans hev))
          have hfin := reidx_mono_M05a ((t1.comp t2).comp t3) ((finiteAt hK').mp smK.1)
          have hok : ∀ᶠ k in base t3.stage, ys (t3 k) ∈ (if hfin : Finite (β (r (t1 (t2 (t3 k))))) then
              letI := Fintype.ofFinite (β (r (t1 (t2 (t3 k)))))
              Finset.univ.image (fun p' => fs (t1 (t2 (t3 k))) (qs (t2 (t3 k)), p')) else ∅) := by
            filter_upwards [hys_eq, hfin] with k heq hf_k
            dsimp only [Reidx.comp] at hf_k
            rw [dite_eq_left hf_k]
            letI := Fintype.ofFinite (β (r (t1 (t2 (t3 k)))))
            exact Finset.mem_image.mpr ⟨ps k, Finset.mem_univ _, heq.symm⟩
          exact (reidx_iff t3).mpr hok
      have hne : ∃ x, HFinset.mem x (ieval gs q) := by
        obtain ⟨x0, hx0⟩ := (sX (ieval u q)).nonempty
        obtain ⟨y0, hy0⟩ := (sY (ieval u q)).nonempty
        obtain ⟨kx, _⟩ := heX_surj (ieval u q) x0 hx0
        obtain ⟨ky, _⟩ := heY_surj (ieval u q) y0 hy0
        exact ⟨_, (hmem _).mpr ⟨zip kx ky, rfl⟩⟩
      have hmod : ∀ {y}, HFinset.mem y (ieval gs q) → G.Mod y := fun {y} hy => by
        obtain ⟨p, rfl⟩ := (hmem y).mp hy
        exact hf.mod ((sX (ieval u q)).mod (heX_mem _ _)) ((sY (ieval u q)).mod (heY_mem _ _))
      have hlight : Light G (ieval gs q) := by
        refine ⟨?_⟩
        have hle : hnatToReal (HFinset.card (ieval gs q)) ≤ hnatToReal (hcard K) := by
          obtain ⟨t1, qs, hqs⟩ := exists_pay ((tok_payload q).trans hQ')
          have he := evalPay (finsetTok (fixedTok ℝ t1.stage)) (payAt hgs_pay t1) hqs.symm
          rw [cardPay (fixedTok ℝ t1.stage) he, cardAt (atStage hK' t1), hnatToReal, hnatToReal, hyMap_germ, hyMap_germ]
          refine (hyPred₂_iff (· ≤ ·)).mpr ?_
          filter_upwards [reidx_mono_M05a t1 ((finiteAt hK').mp smK.1)] with k hfk
          rw [dite_eq_left hfk]
          letI := Fintype.ofFinite (β (r (t1 k)))
          have h1 : (Finset.univ.image (fun p => fs (t1 k) (qs k, p))).card ≤ (Finset.univ : Finset (β (r (t1 k)))).card :=
            Finset.card_image_le
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
          exact_mod_cast h1
        obtain ⟨n, hn⟩ := mod_iff.mp smK.2
        exact mod_iff.mpr ⟨n, by rw [abs_of_nonneg (hnatToReal_nonneg_aux _)]; exact hle.trans ((le_abs_self _).trans hn)⟩
      let g : W3.Grain G := ⟨ieval gs q, hlight, hne, hmod⟩
      refine ⟨g, rfl, ?_, ?_, ?_⟩
      · intro x y hxy
        rw [hcut_eq, hcut_eq]
        apply subJoin_le smK; intro p
        refine le_trans ?_ (le_subJoin smK _ _ p)
        have hiff := hxy _ ((hmem _).mpr ⟨p, rfl⟩)
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact (h2 (hiff h1)).elim
        · exact bot_le
        · exact le_rfl
      · intro x hx
        rw [hcut_eq]
        apply top_unique
        obtain ⟨kx, hkx⟩ := heX_surj (ieval u q) _ (grainLo_mem (sX (ieval u q)))
        obtain ⟨ky, hky⟩ := heY_surj (ieval u q) _ (grainLo_mem (sY (ieval u q)))
        refine le_trans ?_ (le_subJoin smK _ _ (zip kx ky))
        simp only [left_zip, right_zip]
        have hle' : x ≤ f (ieval eX (zip (ieval u q) kx)) (ieval eY (zip (ieval u q) ky)) := by
          simpa only [left_zip, right_zip] using hx _ ((hmem _).mpr ⟨zip kx ky, rfl⟩)
        rw [ite_eq_left hle', hkx, hky,
          (hsX_gr _).full (fun z hz => grainLo_le hz), (hsY_gr _).full (fun z hz => grainLo_le hz), top_inf_eq]
      · intro x hx
        rw [hcut_eq]
        apply bot_unique; apply subJoin_le smK; intro p
        rw [ite_eq_right (not_le.mpr (hx _ ((hmem _).mpr ⟨p, rfl⟩)))]
    exact ⟨fun q => (hgrain q).choose, ⟨gs, funext fun q => (hgrain q).choose_spec.1⟩,
      fun q => (hgrain q).choose_spec.2⟩

theorem legal_ray_add (X Y : E.Ray) :
    ∀ (Q : Probe) (u : Arr Q.obj E.Ω),
      Plot (I := Q) (fun q => fun t : fixed ℝ => (flagAdd (X (ieval u q)) (Y (ieval u q))).cut t) ∧
      ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
        (fun q => (s q).points) ∧ ∀ q, Grained (flagAdd (X (ieval u q)) (Y (ieval u q))).cut (s q) :=
  E.legal_ray_combine X Y (fun x y => x + y) (canCombine_add G)

theorem legal_ray_bend (X : E.Ray) (f : Curve G) :
    ∀ (Q : Probe) (u : Arr Q.obj E.Ω),
      Plot (I := Q) (fun q => fun t : fixed ℝ => (flagRescore (X (ieval u q)) f.run f.mono (fun hx => f.mod hx) f.internal).cut t) ∧
      ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
        (fun q => (s q).points) ∧ ∀ q, Grained (flagRescore (X (ieval u q)) f.run f.mono (fun hx => f.mod hx) f.internal).cut (s q) :=
  E.legal_ray_combine X X (fun x _ => f.run x) ⟨fun hx _ => f.mono hx, fun hx _ => f.mod hx, fun P a _ ha _ => f.internal P a ha⟩

theorem legal_ray_scale (X : E.Ray) (a : Hy ℝ) (ma : G.Mod a) :
    ∀ (Q : Probe) (u : Arr Q.obj E.Ω),
      Plot (I := Q) (fun q => fun t : fixed ℝ => (flagScale (X (ieval u q)) a ma).cut t) ∧
      ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
        (fun q => (s q).points) ∧ ∀ q, Grained (flagScale (X (ieval u q)) a ma).cut (s q) :=
  E.legal_ray_combine X X (fun x _ => max a 0 * x)
    ⟨fun hx _ => mul_le_mul_of_nonneg_left hx (le_max_right _ _),
     fun hx _ => mod_mul (mod_max_M05a ma (mod_zero G)) hx,
     fun P u _ hu _ => ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => p * q)
       (internalConst P.obj (B := fixed ℝ) (max a 0)) hu⟩

theorem testable_zseg_ticks_M05a {G : Scale} {B : Hy ℝ} (mB : G.Mod B) (Bnn : 0 ≤ B) :
    let N : Hy ℤ := hyMap (fun r : ℝ => ⌈r⌉) (B * W1.horizonH) + 1
    Testable (ZSeg (-N) N) := by
  intro N
  refine ⟨(finite_fin (zsegLen (-N) N)).out, 3, ?_⟩
  rw [underN]
  apply real_le_iff.mp
  have h5 : |(5 : Hy ℝ)| < W1.horizonH :=
    ErXtrClean.XTR.Lab.mod_horizon (by
      have h1 := mod_one G
      have h2 := mod_add h1 h1
      have h4 := mod_add h2 h2
      have h5' := mod_add h4 h1
      convert h5' using 1; norm_num)
  have hB : |B| < W1.horizonH := ErXtrClean.XTR.Lab.mod_horizon mB
  obtain ⟨j, bs, hs, hbs, hhs⟩ := hy_pair_germ B W1.horizonH
  have hbs' : B = germ j bs := hbs.symm
  have hhs' : W1.horizonH = germ j hs := hhs.symm
  have h5_ev : ∀ᶠ k in base j, (5 : ℝ) < hs k := by
    rw [hhs', show (5 : Hy ℝ) = germ j (fun _ => 5) from (germ_const _ _).symm, abs_germ] at h5
    exact ((hyPred₂_iff (· < ·)).mp h5).mono fun k hk => by simpa using hk
  have hB_ev : ∀ᶠ k in base j, bs k < hs k := by
    rw [hbs', hhs', abs_germ] at hB
    exact ((hyPred₂_iff (· < ·)).mp hB).mono fun k hk => (le_abs_self _).trans_lt hk
  have hnn_ev : ∀ᶠ k in base j, 0 ≤ bs k := by
    rw [hbs', show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm] at Bnn
    exact (hyPred₂_iff (· ≤ ·)).mp Bnn
  have hN_eq : N = germ j (fun k => ⌈bs k * hs k⌉ + 1) := by
    show hyMap (fun r : ℝ => ⌈r⌉) (B * W1.horizonH) + 1 = _
    rw [hbs', hhs', show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
    change hyMap₂ (· + ·) (hyMap (fun r : ℝ => ⌈r⌉) (hyMap₂ (· * ·) _ _)) _ = _
    rw [hyMap₂_germ, hyMap_germ, hyMap₂_germ]
  have hlen : zsegLen (-N) N = germ j (fun k => (⌈bs k * hs k⌉ + 1 - -(⌈bs k * hs k⌉ + 1) + 1).toNat) := by
    rw [hN_eq, zsegLen]
    change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun a : ℤ => -a) _) _ = _
    rw [hyMap_germ, hyMap₂_germ]
  have hcard_eq : hcard (ZSeg (-N) N) = zsegLen (-N) N := card_fin _
  rw [hcard_eq, hlen, hnatToReal, hyMap_germ, pow_succ, pow_succ, pow_one, real_mul_nat, real_mul_nat]
  change (germ j fun k => ((⌈bs k * hs k⌉ + 1 - -(⌈bs k * hs k⌉ + 1) + 1).toNat : ℝ)) ≤
      (W1.horizonH * W1.horizonH) * W1.horizonH
  rw [hhs',
    show (germ j hs * germ j hs) * germ j hs = germ j (fun k => hs k ^ 3) from by
      change hyMap₂ (· * ·) (hyMap₂ (· * ·) _ _) _ = _
      rw [hyMap₂_germ, hyMap₂_germ]
      exact germ_eq.mpr (Eventually.of_forall fun k => by ring)]
  refine (hyPred₂_iff (· ≤ ·)).mpr ?_
  filter_upwards [h5_ev, hB_ev, hnn_ev] with k h5k hBk hnnk
  have hceil_nn : (0 : ℤ) ≤ ⌈bs k * hs k⌉ := Int.ceil_nonneg (mul_nonneg hnnk (by linarith))
  have hcast : (((⌈bs k * hs k⌉ + 1 - -(⌈bs k * hs k⌉ + 1) + 1).toNat : ℕ) : ℝ) =
      2 * (⌈bs k * hs k⌉ : ℝ) + 3 := by
    have hz : ((⌈bs k * hs k⌉ + 1 - -(⌈bs k * hs k⌉ + 1) + 1).toNat : ℤ) =
        2 * ⌈bs k * hs k⌉ + 3 := by rw [Int.toNat_of_nonneg (by omega)]; omega
    exact_mod_cast hz
  rw [hcast]
  have hceil_lt : (⌈bs k * hs k⌉ : ℝ) < bs k * hs k + 1 := Int.ceil_lt_add_one _
  have hsq : 5 * hs k < hs k * hs k := by nlinarith
  have hcb : 3 * (hs k * hs k) < hs k ^ 3 := by
    have : hs k ^ 3 = hs k * (hs k * hs k) := by ring
    nlinarith
  nlinarith

end Lab
end LabCore
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
