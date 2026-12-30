import Conjectures.Bsd.S1P751XtrLiveScores.M07bPlayBuild

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Shared scale/permutation/flag utilities, chord metric (`Lab/Chord`),
   binary melt (`Play/Melt`), and clipped-square tap (`Play/Tap`). -/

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
open W3.XTR (Bit hpermApply)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject
open PlayerDials PlayDeck PlayBuild
open scoped Classical

namespace PlayBand

/-! ## 0. Shared Scale, Payload, Permutation, and Legal-Family Helpers -/

section SharedOps

theorem much_of_tiny_mod {G : Scale} {p x : Hy ℝ} (mp : G.Mod p) (hx : G.Tiny x) :
    W1.Much p x 1 := much_change mp hx

theorem mod_half (G : Scale) : G.Mod ((1 : Hy ℝ) / 2) := by
  refine mod_of_abs_le (mod_one G) ?_
  rw [abs_of_nonneg (by norm_num : (0 : Hy ℝ) ≤ 1 / 2), abs_one]; norm_num

theorem res_half (G : Scale) : res G ((1 : Hy ℝ) / 2) = (1 / 2 : G.R) := by
  have h2 : (2 : G.R) * res G ((1 : Hy ℝ) / 2) = 1 := by
    rw [← res_two G, ← res_mul_of_mod (mod_two G) (mod_half G)]
    have : (2 : Hy ℝ) * (1 / 2) = 1 := by norm_num
    rw [this, res_one G]
  have h2ne : (2 : G.R) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h2ne
  rw [h2]; norm_num

theorem almostEq_mul_left_PB {p c a b : Hy ℝ} (hc : W1.Grow p c 1) (hab : W1.AlmostEq p a b) :
    W1.AlmostEq p (c * a) (c * b) := by
  change W1.Much p (c * a - c * b) 1
  rw [← mul_sub, mul_comm]
  exact much_mul_grow hab hc

theorem almostEq_add_PB {p a b c d : Hy ℝ} (h1 : W1.AlmostEq p a b) (h2 : W1.AlmostEq p c d) :
    W1.AlmostEq p (a + c) (b + d) := by
  change W1.Much p ((a + c) - (b + d)) 1
  rw [show (a + c) - (b + d) = (a - b) + (c - d) by ring]
  exact much_add h1 h2

theorem almostEq_sub_PB {p a b c d : Hy ℝ} (h1 : W1.AlmostEq p a b) (h2 : W1.AlmostEq p c d) :
    W1.AlmostEq p (a - c) (b - d) := by
  change W1.Much p ((a - c) - (b - d)) 1
  rw [show (a - c) - (b - d) = (a - b) + -(c - d) by ring]
  exact much_add h1 (much_neg h2)

theorem grow_res_of_mod_PB {G : Scale} {p : G.R} {x : Hy ℝ} (mx : G.Mod x)
    (h : W1.Grow p.val x 1) : W1.Grow p.val (res G x).val 1 := by
  have ht := tiny_neg (res_approx mx)
  have h1 : W1.Grow p.val ((res G x).val - x) 1 :=
    grow_of_much (much_of_tiny_mod (mod_mem p.property) (by simpa only [neg_sub] using ht))
  have hs := grow_add h1 h
  simpa only [sub_add_cancel] using hs

theorem grow_res_base_PB {G : Scale} {x : Hy ℝ} (mx : G.Mod x) :
    W1.Grow (res G x).val x 1 := by
  have hle1 : |x - (res G x).val| ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact res_approx mx ⟨0, by rw [pow_zero, one_mul, abs_one]; exact hgt.le⟩
  have habs : |x| ≤ |(res G x).val| + 1 := by
    have htri := abs_sub_abs_le_abs_sub x (res G x).val
    linarith only [htri, hle1]
  refine ⟨2, ?_⟩
  rw [abs_one, mul_one]
  have h2 : (2 : Hy ℝ) ≤ max 2 |(res G x).val| := le_max_left _ _
  have ha : |(res G x).val| ≤ max 2 |(res G x).val| := le_max_right _ _
  nlinarith only [habs, h2, ha]

theorem q_grow_of_le_PB {i j : ℕ} (hij : i ≤ j) : W1.Grow (Q j) (Q i) 1 := by
  refine ⟨1, ?_⟩
  rw [pow_one, abs_one, mul_one]
  have hi_nn : (0 : Hy ℝ) ≤ Q i := le_trans (by norm_num : (0 : Hy ℝ) ≤ 2) (q_ge_two i)
  have hj_nn : (0 : Hy ℝ) ≤ Q j := le_trans (by norm_num : (0 : Hy ℝ) ≤ 2) (q_ge_two j)
  rw [abs_of_nonneg hi_nn, abs_of_nonneg hj_nn]
  have hle : Q i ≤ Q j := by
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · simpa only [pow_one] using q_separate hlt 1
  exact hle.trans (le_max_right _ _)

theorem q_grow_res_PB {G : Scale} [PlayerDials.Deep G] {i j : ℕ} (hij : i ≤ j)
    (hi : i ≤ 510000000) (hj : j ≤ 510000000) :
    W1.Grow (res G (Q j)).val (res G (Q i)).val 1 :=
  grow_res_of_mod_PB (q_mod_deep (G := G) hi)
    (grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) hj)) (q_grow_of_le_PB hij))

theorem much_abs_of {p x : Hy ℝ} (h : W1.Much p x 1) : W1.Much p |x| 1 :=
  fun ⟨k, hk⟩ => h ⟨k, by rwa [abs_abs] at hk⟩

theorem approx_const_PB {G : Scale} (I : Obj.{0}) (c : G.R) :
    ∃ u, Approx (I := I) (fun _ => c) u := by
  obtain ⟨u, hu⟩ := internalConst I (B := fixed ℝ) c.val
  exact ⟨u, fun i => by rw [← congrFun hu i]; exact eqMod_refl c.val⟩

theorem frame_code_tr_approx {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {V : C.Obj} {F : Frame V} {X : Flag V} (a : F.Code X) :
    ∃ u, Approx (I := F.index) (fun i => a.res i * F.mass i) u :=
  frame_res_mul_mass_approx F a.val a.internal a.mod

theorem code_val_within_PB {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {V : C.Obj} {X : Flag V} {a b : Hy ℝ} (hw : X.Within a b)
    {F : Frame V} (x : F.Code X) {k : F.index} (hm : 0 < F.mass k) :
    a ≤ x.val k ∧ x.val k ≤ b := by
  constructor
  · by_contra hlt
    have h1 := x.high (lt_of_not_ge hlt)
    rw [hw.low le_rfl] at h1
    have hm0 : F.mass k = 0 := F.cross_zero (le_top.trans h1)
    linarith
  · by_contra hlt
    have h1 := x.low k
    rw [hw.high (lt_of_not_ge hlt)] at h1
    have hm0 : F.mass k = 0 := F.cross_zero (h1.trans bot_le)
    linarith

theorem reidx_ev {j : Stage} (r : Reidx j) {p : Sample → Prop} :
    (∀ᶠ i in base r.stage, p (r i)) ↔ ∀ᶠ i in base j, p i :=
  eventually_congr (r.eqv.mono fun _ h => iff_of_eq (congrArg p h))

theorem fstPay {A B : Obj.{0}} {j : Stage} {α β : Sample → Type}
    (hA : A.token = GermKit.g j α) (hB : B.token = GermKit.g j β)
    {p : ProdObj A B} {ps : ∀ k, α k × β k} (hp : payload p = pay j ps) :
    payload (ifst p) = pay j (fun k => (ps k).1) := by
  obtain ⟨q1, as, has⟩ := exists_pay ((tok_payload (ifst p)).trans hA)
  obtain ⟨q2, bs, hbs⟩ := exists_pay ((tok_payload (isnd p)).trans (atStage hB q1))
  let q := q1.comp q2
  have hp' : payload p = pay q.stage (fun k => (as (q2 k), bs k)) := by
    rw [← ipair_eta p]
    exact NSA.Rep.pair (payAt (x := ifst p) has.symm q2) hbs.symm
  have hev := pay_eq.mp (hp'.symm.trans (payAt hp q))
  have h1 : ∀ᶠ k in base q.stage, as (q2 k) = (ps (q k)).1 :=
    hev.mono fun k hk => congrArg Prod.fst hk
  exact (payAt (x := ifst p) has.symm q2).trans ((pay_eq.mpr h1).trans (pay_reidx q (fun k => (ps k).1)))

theorem sndPay {A B : Obj.{0}} {j : Stage} {α β : Sample → Type}
    (hA : A.token = GermKit.g j α) (hB : B.token = GermKit.g j β)
    {p : ProdObj A B} {ps : ∀ k, α k × β k} (hp : payload p = pay j ps) :
    payload (isnd p) = pay j (fun k => (ps k).2) := by
  obtain ⟨q1, as, has⟩ := exists_pay ((tok_payload (ifst p)).trans hA)
  obtain ⟨q2, bs, hbs⟩ := exists_pay ((tok_payload (isnd p)).trans (atStage hB q1))
  let q := q1.comp q2
  have hp' : payload p = pay q.stage (fun k => (as (q2 k), bs k)) := by
    rw [← ipair_eta p]
    exact NSA.Rep.pair (payAt (x := ifst p) has.symm q2) hbs.symm
  have hev := pay_eq.mp (hp'.symm.trans (payAt hp q))
  have h2 : ∀ᶠ k in base q.stage, bs k = (ps (q k)).2 :=
    hev.mono fun k hk => congrArg Prod.snd hk
  exact hbs.symm.trans ((pay_eq.mpr h2).trans (pay_reidx q (fun k => (ps k).2)))

theorem ipair_pay {A B : Obj.{0}} {j : Stage} {α β : Sample → Type}
    {a : A} {as : ∀ k, α k} (ha : payload a = pay j as)
    {b : B} {bs : ∀ k, β k} (hb : payload b = pay j bs) :
    payload (ipair a b) = pay j (fun k => (as k, bs k)) :=
  NSA.Rep.pair ha hb

private def applyEquivD_PB (d1 d2 : GermKit.D.{0}) : GermKit.D.{0} :=
  if h : d1.1 = Equiv d2.1 d2.1 then ⟨d2.1, (h ▸ d1.2) d2.2⟩ else d2

private theorem applyEquivD_mk_PB {α : Type} (e : Equiv α α) (x : α) :
    applyEquivD_PB ⟨Equiv α α, e⟩ ⟨α, x⟩ = ⟨α, e x⟩ := by
  simp [applyEquivD_PB]

theorem hpermApply_map₂_PB {A : Obj.{0}} (g : HPerm A) (x : A) :
    payload (hpermApply g x) = GermKit.G.map₂ applyEquivD_PB (payload g) (payload x) := by
  unfold hpermApply
  rw [show ∀ (d : GermKit.G GermKit.D.{0}) (h : GermKit.tok d = A.token),
    payload (fromPayload A d h) = d from fun d h => congrArg Subtype.val (A.store.apply_symm_apply ⟨d, h⟩)]
  let st := obj_single_tok A
  let j := st.choose
  let α := st.choose_spec.choose
  have hA : A.token = GermKit.g j α := st.choose_spec.choose_spec
  have hG : (HPerm A).token = GermKit.g j (fun k => Equiv (α k) (α k)) := permTok hA
  let pg := exists_pay ((tok_payload g).trans hG)
  let rg := pg.choose
  let gv := pg.choose_spec.choose
  let px := exists_pay ((tok_payload x).trans (hA.trans (g_reidx rg α).symm))
  let rx := px.choose
  let xv := px.choose_spec.choose
  have hg : payload g = pay rx.stage (fun k => gv (rx k)) := payAt pg.choose_spec.choose_spec.symm rx
  have hx : payload x = pay rx.stage xv := px.choose_spec.choose_spec.symm
  have hlhs : pay rx.stage (fun k => gv (rx k) (xv k)) =
      GermKit.G.map₂ applyEquivD_PB (pay rx.stage (fun k => gv (rx k))) (pay rx.stage xv) := by
    simp only [pay, GermKit.G.map₂_g]
    exact congrArg (GermKit.g rx.stage) (funext fun k => (applyEquivD_mk_PB (gv (rx k)) (xv k)).symm)
  rw [← hg, ← hx] at hlhs
  exact hlhs

theorem permPay {A : Obj.{0}} {s : Stage} {γ : Sample → Type}
    {p : HPerm A} {ps : ∀ k, Equiv (γ k) (γ k)} (hp : payload p = pay s ps)
    {v : A} {vs : ∀ k, γ k} (hv : payload v = pay s vs) :
    payload (hpermApply p v) = pay s (fun k => ps k (vs k)) := by
  rw [hpermApply_map₂_PB, hp, hv]
  simp only [pay, GermKit.G.map₂_g, applyEquivD_mk_PB]

def hpermOne (A : Obj.{0}) : HPerm A := by
  let st := obj_single_tok A
  exact pack (permTok st.choose_spec.choose_spec) (fun k => Equiv.refl (st.choose_spec.choose k))

def hpermMul {A : Obj.{0}} (g h : HPerm A) : HPerm A := by
  let st := obj_single_tok A
  have hG := permTok st.choose_spec.choose_spec
  let pg := exists_pay ((tok_payload g).trans hG)
  let ph := exists_pay ((tok_payload h).trans (atStage hG pg.choose))
  let r := pg.choose.comp ph.choose
  exact pack (atStage hG r) (fun k => (ph.choose_spec.choose k).trans (pg.choose_spec.choose (ph.choose k)))

def hpermInv {A : Obj.{0}} (g : HPerm A) : HPerm A := by
  let st := obj_single_tok A
  have hG := permTok st.choose_spec.choose_spec
  let pg := exists_pay ((tok_payload g).trans hG)
  exact pack (atStage hG pg.choose) (fun k => (pg.choose_spec.choose k).symm)

theorem hpermApply_one {A : Obj.{0}} (x : A) : hpermApply (hpermOne A) x = x := by
  unfold hpermOne; dsimp only
  let st := obj_single_tok A
  obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload x).trans st.choose_spec.choose_spec)
  apply payload_inj
  exact (permPay (payAt (payPack _ _) q) hxs.symm).trans hxs

theorem hpermApply_mul {A : Obj.{0}} (g h : HPerm A) (x : A) :
    hpermApply (hpermMul g h) x = hpermApply g (hpermApply h x) := by
  unfold hpermMul; dsimp only
  let st := obj_single_tok A
  have hA := st.choose_spec.choose_spec
  have hG := permTok hA
  let pg := exists_pay ((tok_payload g).trans hG)
  let ph := exists_pay ((tok_payload h).trans (atStage hG pg.choose))
  let r := pg.choose.comp ph.choose
  obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload x).trans (atStage hA r))
  apply payload_inj
  have hpack := payPack (atStage hG r) (fun k => (ph.choose_spec.choose k).trans (pg.choose_spec.choose (ph.choose k)))
  have hl := permPay (payAt hpack q) hxs.symm
  have hr1 := permPay (payAt ph.choose_spec.choose_spec.symm q) hxs.symm
  have hr2 := permPay (payAt (payAt pg.choose_spec.choose_spec.symm ph.choose) q) hr1
  exact hl.trans hr2.symm

theorem hperm_ext {A : Obj.{0}} {g h : HPerm A} (heq : ∀ x : A, hpermApply g x = hpermApply h x) :
    g = h := by
  let st := obj_single_tok A
  have hA := st.choose_spec.choose_spec
  have hG := permTok hA
  obtain ⟨rg, gs, hgs⟩ := exists_pay ((tok_payload g).trans hG)
  obtain ⟨rh, hs, hhs⟩ := exists_pay ((tok_payload h).trans (atStage hG rg))
  let r := rg.comp rh
  have hgev : ∀ᶠ k in base r.stage, gs (rh k) = hs k := by
    have hor := (Ultrafilter.eventually_or (f := uf.map (trim r.stage))).mp
      (Eventually.of_forall fun k => Classical.em (gs (rh k) = hs k))
    apply hor.resolve_right
    intro hbad
    obtain ⟨q, _, hq⟩ := reindex_of_eventually hbad
    have hex (k : Sample) : ∃ a : st.choose_spec.choose (r (q k)), gs (rh (q k)) a ≠ hs (q k) a := by
      by_contra hall; push Not at hall
      exact hq k (Equiv.ext hall)
    choose as has using hex
    let x : A := pack (atStage (atStage hA r) q) as
    have hx_pay : payload x = pay q.stage as := payPack _ _
    have h1 := permPay (payAt (payAt hgs.symm rh) q) hx_pay
    have h2 := permPay (payAt hhs.symm q) hx_pay
    have hsame := pay_eq.mp (h1.symm.trans ((congrArg payload (heq x)).trans h2))
    obtain ⟨k, hk⟩ := hsame.exists
    exact has k hk
  apply payload_inj
  exact (payAt hgs.symm rh).trans ((pay_eq.mpr hgev).trans hhs)

theorem hperm_mul_inv {A : Obj.{0}} (g : HPerm A) : hpermMul g (hpermInv g) = hpermOne A := by
  apply hperm_ext; intro x; rw [hpermApply_mul, hpermApply_one]
  unfold hpermInv; dsimp only
  let st := obj_single_tok A
  have hA := st.choose_spec.choose_spec
  have hG := permTok hA
  let pg := exists_pay ((tok_payload g).trans hG)
  obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload x).trans (atStage hA pg.choose))
  apply payload_inj
  have hpack := payPack (atStage hG pg.choose) (fun k => (pg.choose_spec.choose k).symm)
  have h1 := permPay (payAt hpack q) hxs.symm
  have h2 := permPay (payAt pg.choose_spec.choose_spec.symm q) h1
  exact h2.trans ((pay_eq.mpr (Eventually.of_forall fun k => Equiv.apply_symm_apply _ _)).trans hxs)

theorem hperm_inv_mul {A : Obj.{0}} (g : HPerm A) : hpermMul (hpermInv g) g = hpermOne A := by
  apply hperm_ext; intro x; rw [hpermApply_mul, hpermApply_one]
  unfold hpermInv; dsimp only
  let st := obj_single_tok A
  have hA := st.choose_spec.choose_spec
  have hG := permTok hA
  let pg := exists_pay ((tok_payload g).trans hG)
  obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload x).trans (atStage hA pg.choose))
  apply payload_inj
  have hpack := payPack (atStage hG pg.choose) (fun k => (pg.choose_spec.choose k).symm)
  have h1 := permPay (payAt pg.choose_spec.choose_spec.symm q) hxs.symm
  have h2 := permPay (payAt hpack q) h1
  exact h2.trans ((pay_eq.mpr (Eventually.of_forall fun k => Equiv.symm_apply_apply _ _)).trans hxs)

theorem hperm_mul_one {A : Obj.{0}} (g : HPerm A) : hpermMul g (hpermOne A) = g :=
  hperm_ext fun x => by rw [hpermApply_mul, hpermApply_one]

theorem hperm_one_mul {A : Obj.{0}} (g : HPerm A) : hpermMul (hpermOne A) g = g :=
  hperm_ext fun x => by rw [hpermApply_mul, hpermApply_one]

theorem hperm_mul_assoc {A : Obj.{0}} (a b c : HPerm A) :
    hpermMul (hpermMul a b) c = hpermMul a (hpermMul b c) :=
  hperm_ext fun x => by simp only [hpermApply_mul]

theorem exists_max_approx {G : Scale} {I : Obj.{0}} [HFinite I]
    {f : I → G.R} (hf : ∃ u, Approx (I := I) f u) (hne : Nonempty I) :
    ∃ i0 : I, ∀ i : I, f i ≤ f i0 := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨i0, hi0⟩ := internal_max_attained u
  refine ⟨i0, fun i => ?_⟩
  have h1 : res G (ieval u i) = f i := res_of_eqMod (hu i)
  have h2 : res G (ieval u i0) = f i0 := res_of_eqMod (hu i0)
  have hm (k : I) : G.Mod (ieval u k) := by
    have h : G.Mod ((ieval u k - (f k).val) + (f k).val) :=
      mod_add (mod_of_tiny (hu k)) (mod_mem (f k).property)
    rwa [sub_add_cancel] at h
  rw [← h1, ← h2]
  exact res_mono (hm i) (hm i0) (hi0 i)

theorem ravg_const {G : Scale} {I : Obj.{0}} [HFinite I] [Nonempty I] (c : G.R) :
    ErXtrClean.ravg (fun _ : I => c) = c := by
  obtain ⟨u, hu⟩ := internalConst I (B := fixed ℝ) c.val
  have ha : Approx (I := I) (fun _ => c) u := fun i => by
    rw [← congrFun hu i]; exact eqMod_refl c.val
  rw [approx_ravg_eq ha]
  obtain ⟨i0, i1, hlo, hhi⟩ := meanInternal_bounds u
  rw [← congrFun hu i0] at hlo
  rw [← congrFun hu i1] at hhi
  rw [le_antisymm hhi hlo, res_val]

theorem almostEq_ravg {G : Scale} {I : Obj.{0}} [HFinite I] [ne : Nonempty I]
    {p : G.R} {f g : I → G.R}
    (hf : ∃ u, Approx (I := I) f u) (hg : ∃ v, Approx (I := I) g v)
    (h : ∀ i : I, W1.AlmostEq p.val (f i).val (g i).val) :
    W1.AlmostEq p.val (ErXtrClean.ravg f).val (ErXtrClean.ravg g).val := by
  have hsub : ErXtrClean.ravg f - ErXtrClean.ravg g = ErXtrClean.ravg (fun i => f i - g i) :=
    (ravg_sub hf hg).symm
  obtain ⟨i0, hi0⟩ := exists_max_approx (approx_sub hf hg) ne
  obtain ⟨i1, hi1⟩ := exists_max_approx (approx_sub hg hf) ne
  have hhi : ErXtrClean.ravg f - ErXtrClean.ravg g ≤ f i0 - g i0 := by
    rw [hsub, ← ravg_const (I := I) (f i0 - g i0)]
    exact ravg_mono (approx_sub hf hg) (approx_const_PB I _) hi0
  have hlo : -(g i1 - f i1) ≤ ErXtrClean.ravg f - ErXtrClean.ravg g := by
    have h1 : ErXtrClean.ravg g - ErXtrClean.ravg f ≤ g i1 - f i1 := by
      rw [← ravg_sub hg hf, ← ravg_const (I := I) (g i1 - f i1)]
      exact ravg_mono (approx_sub hg hf) (approx_const_PB I _) hi1
    linarith
  have hle : |(ErXtrClean.ravg f).val - (ErXtrClean.ravg g).val| ≤
      |(f i0).val - (g i0).val| + |(f i1).val - (g i1).val| := by
    have hhi' : (ErXtrClean.ravg f).val - (ErXtrClean.ravg g).val ≤ (f i0).val - (g i0).val := hhi
    have hlo' : -((g i1).val - (f i1).val) ≤ (ErXtrClean.ravg f).val - (ErXtrClean.ravg g).val := hlo
    rw [abs_le]
    constructor
    · linarith [neg_abs_le ((f i1).val - (g i1).val), abs_nonneg ((f i0).val - (g i0).val)]
    · linarith [le_abs_self ((f i0).val - (g i0).val), abs_nonneg ((f i1).val - (g i1).val)]
  exact much_of_abs_le (much_add (much_abs_of (h i0)) (much_abs_of (h i1)))
    (hle.trans (le_abs_self _))

theorem hsum_much_of_pointwise {G : Scale} {I : Obj.{0}} (sm : G.Small I)
    {p : G.R} (hc_gr : W1.Grow p.val (res G (hnatToReal (hcard I))).val 1)
    {f : I → G.R} (hf : ∃ u, Approx (I := I) f u)
    (h : ∀ i : I, W1.Much p.val (f i).val 1) :
    W1.Much p.val (hsum (I := I) f).val 1 := by
  let _ : HFinite I := ⟨sm.1⟩
  by_cases ne : Nonempty I
  · obtain ⟨i0, hi0⟩ := exists_max_approx hf ne
    obtain ⟨i1, hi1⟩ := exists_max_approx (approx_neg hf) ne
    have hhi : hsum (I := I) f ≤ res G (hnatToReal (hcard I)) * f i0 := by
      rw [← hsum_const sm (f i0)]
      exact hsum_le sm hf (approx_const_PB I _) hi0
    have hlo : -(res G (hnatToReal (hcard I)) * (-f i1)) ≤ hsum (I := I) f := by
      have hneg : hsum (I := I) (fun i => -f i) ≤ res G (hnatToReal (hcard I)) * (-f i1) := by
        rw [← hsum_const sm (-f i1)]
        exact hsum_le sm (approx_neg hf) (approx_const_PB I _) hi1
      have hsum_neg : hsum (I := I) (fun i => -f i) = -hsum (I := I) f := by
        have h0 := hsum_add sm hf (approx_neg hf)
        simp only [add_neg_cancel, hsum_zero sm] at h0
        linarith only [h0]
      rw [hsum_neg] at hneg; linarith only [hneg]
    have hc_nn : (0 : Hy ℝ) ≤ (res G (hnatToReal (hcard I))).val :=
      res_nonneg_of_mod sm.2 (real_nat_nn _)
    have hle : |(hsum (I := I) f).val| ≤
        (res G (hnatToReal (hcard I))).val * (|(f i0).val| + |(f i1).val|) := by
      have hhi' : (hsum (I := I) f).val ≤ (res G (hnatToReal (hcard I))).val * (f i0).val := hhi
      have hlo' : -((res G (hnatToReal (hcard I))).val * (-(f i1).val)) ≤ (hsum (I := I) f).val := hlo
      rw [abs_le]
      constructor
      · have h1 : -(f i1).val ≤ |(f i1).val| := neg_le_abs _
        nlinarith only [hlo', h1, hc_nn, abs_nonneg (f i0).val]
      · have h1 : (f i0).val ≤ |(f i0).val| := le_abs_self _
        nlinarith only [hhi', h1, hc_nn, abs_nonneg (f i1).val]
    have hm := much_mul_grow (much_add (much_abs_of (h i0)) (much_abs_of (h i1))) hc_gr
    rw [mul_comm] at hm
    exact much_of_abs_le hm (hle.trans (le_abs_self _))
  · rw [hsum_empty sm ne]; exact much_zero p.val

theorem almostEq_hsum {G : Scale} {I : Obj.{0}} (sm : G.Small I)
    {p : G.R} (hc_gr : W1.Grow p.val (res G (hnatToReal (hcard I))).val 1)
    {f g : I → G.R}
    (hf : ∃ u, Approx (I := I) f u) (hg : ∃ v, Approx (I := I) g v)
    (h : ∀ i : I, W1.AlmostEq p.val (f i).val (g i).val) :
    W1.AlmostEq p.val (hsum (I := I) f).val (hsum (I := I) g).val := by
  have hsub : hsum (I := I) f - hsum (I := I) g = hsum (I := I) (fun i => f i - g i) :=
    (hsum_sub sm hf hg).symm
  change W1.Much p.val (hsum (I := I) f - hsum (I := I) g).val 1
  rw [hsub]
  exact hsum_much_of_pointwise sm hc_gr (approx_sub hf hg) h

theorem flagConst_within {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {V : C.Obj} {a lo hi : Hy ℝ} (ma : G.Mod a) (hlo : lo ≤ a) (hhi : a ≤ hi) :
    (flagConst V a ma).Within lo hi := by
  constructor
  · intro t ht
    change (if t ≤ a then (⊤ : V.Sub) else ⊥) = ⊤
    exact ite_eq_left (ht.trans hlo)
  · intro t ht
    change (if t ≤ a then (⊤ : V.Sub) else ⊥) = ⊥
    exact ite_eq_right (not_le_of_gt (hhi.trans_lt ht))

end SharedOps

end PlayBand

/-! ## 1. `Ray.pull` Group Laws & `Lab/Chord` (in `LabCore.Lab` for dot projection) -/

namespace LabCore.Lab
open PlayBand

section RayPullLaws
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}

@[simp] theorem Ray.pull_mul (X : (room Ω pos).Ray) (g h : HPerm Ω) :
    X.pull (hpermMul g h) = (X.pull g).pull h :=
  Ray.ext (room Ω pos) fun w =>
    @Eq.rec Ω (hpermApply (hpermMul g h) w)
      (fun y _ => (X.val (hpermApply (hpermMul g h) w) : Flag V) = X.val y)
      rfl (hpermApply g (hpermApply h w)) (hpermApply_mul g h w)

@[simp] theorem Ray.pull_one (X : (room Ω pos).Ray) :
    X.pull (hpermOne Ω) = X :=
  Ray.ext (room Ω pos) fun w =>
    @Eq.rec Ω (hpermApply (hpermOne Ω) w)
      (fun y _ => (X.val (hpermApply (hpermOne Ω) w) : Flag V) = X.val y)
      rfl w (hpermApply_one w)

@[simp] theorem Ray.bend_pull (X : (room Ω pos).Ray) (f : Curve G) (g : HPerm Ω) :
    (X.bend f).pull g = (X.pull g).bend f := rfl

@[simp] theorem Ray.zero_pull (g : HPerm Ω) :
    ((0 : (room Ω pos).Ray)).pull g = 0 := rfl

end RayPullLaws

section LabChord

private theorem abs_germ_B (j : Stage) (f : Sample → ℝ) :
    |germ j f| = germ j (fun k => |f k|) := by
  change hyMap₂ max (germ j f) (hyMap Neg.neg (germ j f)) = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)

private theorem hsqrt_nonneg_B (x : Hy ℝ) : 0 ≤ hsqrt x := by
  obtain ⟨j, fx, rfl⟩ := hy_single_germ x
  rw [show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
  change germ j (fun _ => (0 : ℝ)) ≤ hyMap Real.sqrt (germ j fx)
  rw [hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => Real.sqrt_nonneg (fx k))

private theorem hsqrt_sq_B {x : Hy ℝ} (hx : 0 ≤ x) : hsqrt x ^ 2 = x := by
  obtain ⟨j, fx, rfl⟩ := hy_single_germ x
  have hnn : ∀ᶠ k in base j, 0 ≤ fx k := by
    rw [show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm] at hx
    exact (hyPred₂_iff (· ≤ ·)).mp hx
  rw [sq]; change hyMap₂ (· * ·) (hyMap Real.sqrt _) (hyMap Real.sqrt _) = _
  rw [hyMap_germ, hyMap₂_germ (· * ·)]
  exact germ_eq.mpr (hnn.mono fun k hk => Real.mul_self_sqrt hk)

private theorem hsqrt_le_max_one (x : Hy ℝ) : hsqrt x ≤ max 1 x := by
  obtain ⟨j, fx, rfl⟩ := hy_single_germ x
  rw [show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
  change hyMap Real.sqrt (germ j fx) ≤ hyMap₂ max (germ j (fun _ => (1 : ℝ))) (germ j fx)
  rw [hyMap_germ, hyMap₂_germ max]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by
    rcases le_total (fx k) 1 with h | h
    · exact (Real.sqrt_le_one.mpr h).trans (le_max_left _ _)
    · have hs : Real.sqrt (fx k) ≤ fx k :=
        le_of_sq_le_sq (by rw [Real.sq_sqrt (by linarith)]; nlinarith) (by linarith)
      exact hs.trans (le_max_right _ _))

private theorem mod_hsqrt_B {G : Scale} {x : Hy ℝ} (mx : G.Mod x) : G.Mod (hsqrt x) := by
  refine mod_of_abs_le (mod_max_B (mod_one G) mx) ?_
  rw [abs_of_nonneg (hsqrt_nonneg_B x)]
  exact (hsqrt_le_max_one x).trans (le_abs_self _)
where
  mod_max_B {a b : Hy ℝ} (ha : G.Mod a) (hb : G.Mod b) : G.Mod (max a b) := by
    rcases le_total a b with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]

private theorem tiny_hsqrt_abs {G : Scale} {t : Hy ℝ} (ht : G.Tiny t) : G.Tiny (hsqrt |t|) := by
  intro ⟨n, hn⟩
  have hsq : |(hsqrt |t|)| ^ 2 = |t| := by
    rw [abs_of_nonneg (hsqrt_nonneg_B _), hsqrt_sq_B (abs_nonneg t)]
  have hn' : (1 : Hy ℝ) ≤ max 2 |G.v| ^ n * |(hsqrt |t|)| := by
    simpa only [abs_one, one_mul, mul_one] using hn
  have hsq2 : (1 : Hy ℝ) ≤ (max 2 |G.v| ^ n * |(hsqrt |t|)|) ^ 2 := by nlinarith
  rw [mul_pow, hsq, ← pow_mul, mul_comm n 2] at hsq2
  exact ht ⟨2 * n, by simpa only [abs_one, one_mul, mul_one] using hsq2⟩

private theorem abs_hsqrt_max_sub (a b : Hy ℝ) :
    |hsqrt (max 0 a) - hsqrt (max 0 b)| ≤ hsqrt |a - b| := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  have h0 : (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) := (germ_const _ _).symm
  rw [h0]
  have hm1 : max (germ j (fun _ => (0 : ℝ))) (germ j fa) = germ j (fun k => max 0 (fa k)) :=
    hyMap₂_germ max _ _ _
  have hm2 : max (germ j (fun _ => (0 : ℝ))) (germ j fb) = germ j (fun k => max 0 (fb k)) :=
    hyMap₂_germ max _ _ _
  have hs1 : hsqrt (germ j (fun k => max 0 (fa k))) = germ j (fun k => Real.sqrt (max 0 (fa k))) :=
    hyMap_germ Real.sqrt _ _
  have hs2 : hsqrt (germ j (fun k => max 0 (fb k))) = germ j (fun k => Real.sqrt (max 0 (fb k))) :=
    hyMap_germ Real.sqrt _ _
  have hsub1 : germ j (fun k => Real.sqrt (max 0 (fa k))) - germ j (fun k => Real.sqrt (max 0 (fb k))) =
      germ j (fun k => Real.sqrt (max 0 (fa k)) - Real.sqrt (max 0 (fb k))) :=
    hyMap₂_germ (· - ·) _ _ _
  have hsub2 : germ j fa - germ j fb = germ j (fun k => fa k - fb k) :=
    hyMap₂_germ (· - ·) _ _ _
  rw [hm1, hm2, hs1, hs2, hsub1, abs_germ_B, hsub2, abs_germ_B,
    show hsqrt (germ j fun k => |fa k - fb k|) = germ j (fun k => Real.sqrt |fa k - fb k|) from hyMap_germ Real.sqrt _ _]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by
    have hdiff : |max 0 (fa k) - max 0 (fb k)| ≤ |fa k - fb k| := by
      rcases le_total 0 (fa k) with ha | ha <;> rcases le_total 0 (fb k) with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    have hsq : |Real.sqrt (max 0 (fa k)) - Real.sqrt (max 0 (fb k))| ^ 2 ≤ |max 0 (fa k) - max 0 (fb k)| := by
      rw [sq_abs]
      have h1 := Real.sqrt_nonneg (max 0 (fa k))
      have h2 := Real.sqrt_nonneg (max 0 (fb k))
      have s1 := Real.sq_sqrt (le_max_left 0 (fa k))
      have s2 := Real.sq_sqrt (le_max_left 0 (fb k))
      rcases le_total (Real.sqrt (max 0 (fa k))) (Real.sqrt (max 0 (fb k))) with h | h
      · rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · rw [abs_of_nonneg (by nlinarith)]; nlinarith
    exact Real.le_sqrt_of_sq_le (hsq.trans hdiff))

def resSqrt {G : Scale} (x : G.R) : G.R := res G (hsqrt (max 0 x.val))

theorem resSqrt_nonneg {G : Scale} (x : G.R) : 0 ≤ resSqrt x := by
  rw [← res_zero G]
  exact res_mono (mod_zero G) (mod_hsqrt_B (by
    rcases le_total 0 x.val with h | h
    · rw [max_eq_right h]; exact mod_mem x.property
    · rw [max_eq_left h]; exact mod_zero G)) (hsqrt_nonneg_B _)

theorem resSqrt_sq {G : Scale} {x : G.R} (hx : 0 ≤ x) : resSqrt x ^ 2 = x := by
  have hm : G.Mod (max 0 x.val) := by
    rcases le_total 0 x.val with h | h
    · rw [max_eq_right h]; exact mod_mem x.property
    · rw [max_eq_left h]; exact mod_zero G
  unfold resSqrt
  rw [← res_pow2_of_mod (mod_hsqrt_B hm), hsqrt_sq_B (le_max_left 0 x.val)]
  have hmax : res G (max 0 x.val) = x := by
    have hx' : (0 : Hy ℝ) ≤ x.val := hx
    rw [max_eq_right hx', res_val]
  exact hmax

theorem approx_resSqrt {G : Scale} {I : Obj.{0}} {f : I → G.R}
    (hf : ∃ u, Approx (I := I) f u) :
    ∃ v, Approx (I := I) (fun i => resSqrt (f i)) v := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := unaryInternal (fun r : ℝ => Real.sqrt (max 0 r)) ⟨u, rfl⟩
  refine ⟨v, fun i => ?_⟩
  have hvi : ieval v i = hsqrt (max 0 (ieval u i)) := by
    rw [← congrFun hv i]
    obtain ⟨j, fx, hx⟩ := hy_single_germ (ieval u i)
    rw [← hx, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
    change hyMap (fun r : ℝ => Real.sqrt (max 0 r)) (germ j fx) =
      hyMap Real.sqrt (hyMap₂ max (germ j (fun _ => (0 : ℝ))) (germ j fx))
    rw [hyMap_germ, hyMap₂_germ max, hyMap_germ]
  have hm : G.Mod (max 0 (f i).val) := by
    rcases le_total 0 (f i).val with h | h
    · rw [max_eq_right h]; exact mod_mem (f i).property
    · rw [max_eq_left h]; exact mod_zero G
  change G.Tiny (ieval v i - (res G (hsqrt (max 0 (f i).val))).val)
  rw [hvi, show hsqrt (max 0 (ieval u i)) - (res G (hsqrt (max 0 (f i).val))).val =
    (hsqrt (max 0 (ieval u i)) - hsqrt (max 0 (f i).val)) +
    (hsqrt (max 0 (f i).val) - (res G (hsqrt (max 0 (f i).val))).val) by ring]
  refine tiny_add ?_ (res_approx (mod_hsqrt_B hm))
  exact tiny_of_abs_le (tiny_hsqrt_abs (hu i))
    ((abs_hsqrt_max_sub (ieval u i) (f i).val).trans (le_abs_self _))

variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

def Ray.chord (X Y : E.Ray) : G.R := resSqrt (X.d2 Y)

theorem Ray.chord_nonneg (X Y : E.Ray) : 0 ≤ X.chord Y := resSqrt_nonneg _

theorem Ray.chord_sq (X Y : E.Ray) : X.chord Y ^ 2 = X.d2 Y :=
  resSqrt_sq (X.d2_nonneg Y)

theorem Ray.chord_comm (X Y : E.Ray) : X.chord Y = Y.chord X := by
  unfold Ray.chord; rw [Ray.d2_comm]

theorem Ray.chord_triangle (X Y Z : E.Ray) : X.chord Z ≤ X.chord Y + Y.chord Z := by
  have h1 : X.pair Y + Y.pair Z - X.pair Z - Y.pair Y ≤ X.chord Y * Y.chord Z := by
    have hq := X.quad_cs Y Y Z
    rw [← X.chord_sq Y, ← Y.chord_sq Z, ← mul_pow] at hq
    exact le_of_sq_le_sq hq (mul_nonneg (X.chord_nonneg Y) (Y.chord_nonneg Z))
  have hsq : X.chord Z ^ 2 ≤ (X.chord Y + Y.chord Z) ^ 2 := by
    rw [add_sq, X.chord_sq Y, Y.chord_sq Z, X.chord_sq Z,
      Ray.d2_formula, Ray.d2_formula, Ray.d2_formula]
    unfold Ray.energy; linarith
  exact le_of_sq_le_sq hsq (add_nonneg (X.chord_nonneg Y) (Y.chord_nonneg Z))

theorem Ray.chord_zip (X Y Z : E.Ray) : (X + Z).chord (Y + Z) ≤ X.chord Y := by
  have hd : (X + Z).d2 (Y + Z) ≤ X.d2 Y := by
    unfold Ray.d2
    refine E.mean_mono (E.ray_d2_approx (X + Z) (Y + Z)) (E.ray_d2_approx X Y) fun w => ?_
    have h := flag_d_add (X w) (Y w) (Z w) (Z w)
    have h0 : (Z w).d (Z w) = 0 := by
      have hnn := flag_d_nonneg (Z w) (Z w)
      have hsq : (Z w).d (Z w) ^ 2 = 0 := by rw [flag_d_sq_pair]; ring
      nlinarith
    rw [h0, add_zero] at h
    exact pow_le_pow_left₀ (flag_d_nonneg _ _) h 2
  exact le_of_sq_le_sq (by rw [Ray.chord_sq, Ray.chord_sq]; exact hd) (X.chord_nonneg Y)

theorem Ray.near_iff_chord {p : G.R} {X Y : E.Ray} :
    Ray.Near p X Y ↔ W1.Much p.val (X.chord Y).val 1 := by
  have hsq : (X.chord Y).val ^ 2 = (X.d2 Y).val := by
    rw [sq]
    exact congrArg Subtype.val (by rw [← sq]; exact X.chord_sq Y : X.chord Y * X.chord Y = X.d2 Y)
  constructor
  · intro h ⟨n, hn⟩
    have hn' : (1 : Hy ℝ) ≤ max 2 |p.val| ^ n * |(X.chord Y).val| := by
      simpa only [abs_one, one_mul, mul_one] using hn
    have hsq2 : (1 : Hy ℝ) ≤ (max 2 |p.val| ^ n * |(X.chord Y).val|) ^ 2 := by nlinarith only [hn']
    rw [mul_pow, sq_abs, hsq, ← pow_mul, mul_comm n 2] at hsq2
    exact h ⟨2 * n, by
      have hnn : (0 : Hy ℝ) ≤ (X.d2 Y).val := X.d2_nonneg Y
      rw [abs_one, abs_of_nonneg hnn]; exact hsq2⟩
  · intro h
    change W1.Much p.val (X.d2 Y).val 1
    rw [← hsq, sq]
    exact much_mul_grow h (grow_of_much h)

private theorem hFin_step_much_PB {p : G.R} {n : Hy ℕ} (mn : G.Mod (hnatToReal n))
    (card : W1.Grow p.val (res G (hnatToReal n)).val 1)
    {c : Hy ℕ → G.R} {u : Arr (fixed ℕ) (fixed ℝ)}
    (hu : ∀ k : Hy ℕ, k ≤ n → G.EqMod (ieval u k) (c k).val)
    (hstep : ∀ i : HFin n, W1.Much p.val (max 0 (c (hval i + 1) - c (hval i)).val) 1) :
    W1.Much p.val (max 0 (c n - c 0).val) 1 := by
  have smn : G.Small (HFin n) := small_hFin mn
  have htele : hsum (I := HFin n) (fun i => c (hval i + 1) - c (hval i)) = c n - c 0 :=
    hsum_hFin_step mn hu
  have hdiff_app : ∃ v, Approx (I := HFin n) (fun i => c (hval i + 1) - c (hval i)) v := by
    obtain ⟨u1, hu1⟩ := internalComp ⟨u, rfl⟩
      (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) (hval_internal n) (internalConst (HFin n) (B := fixed ℕ) 1))
    obtain ⟨u0, hu0⟩ := internalComp ⟨u, rfl⟩ (hval_internal n)
    exact approx_sub ⟨u1, fun i => by rw [← congrFun hu1 i]; exact hu _ (nat_succ_le_of_lt (hFin_val_lt i))⟩
      ⟨u0, fun i => by rw [← congrFun hu0 i]; exact hu _ (hFin_val_lt i).le⟩
  have : HFinite (HFin n) := ⟨smn.1⟩
  by_cases hne : Nonempty (HFin n)
  · obtain ⟨i0, hi0⟩ := exists_max_approx hdiff_app hne
    have hle_sum : c n - c 0 ≤ res G (hnatToReal n) * (c (hval i0 + 1) - c (hval i0)) := by
      rw [← htele]
      exact (hsum_le smn hdiff_app (approx_const_PB _ _) hi0).trans_eq (by rw [hsum_const smn, card_fin])
    have hnn_n : (0 : Hy ℝ) ≤ (res G (hnatToReal n)).val := res_nonneg_of_mod mn (real_nat_nn n)
    rcases le_total 0 (c n - c 0).val with h0 | h0
    · rw [max_eq_right h0]
      have h1 : (c n - c 0).val ≤ (res G (hnatToReal n)).val * (c (hval i0 + 1) - c (hval i0)).val := hle_sum
      have hle_val := h1.trans (mul_le_mul_of_nonneg_left (le_max_right 0 _) hnn_n)
      have hprod_m := much_mul_grow (hstep i0) card
      rw [mul_comm] at hprod_m
      exact much_of_abs_le hprod_m (by rw [abs_of_nonneg h0]; exact hle_val.trans (le_abs_self _))
    · rw [max_eq_left h0]; exact much_zero p.val
  · rw [hsum_empty smn hne] at htele
    have heq : (c n - c 0).val = 0 := congrArg Subtype.val htele.symm
    rw [heq, max_self]; exact much_zero p.val

theorem Ray.near_end {p : G.R} {n : Hy ℕ} (mn : G.Mod (hnatToReal n))
    (card : W1.Grow p.val (res G (hnatToReal n)).val 1)
    {f g : Hy ℕ → E.Ray}
    (hf : LegalRayFam (I := HFin (n + 1)) (fun i => f (hval i)))
    (hg : LegalRayFam (I := HFin (n + 1)) (fun i => g (hval i)))
    (start : Ray.Near p (f 0) (g 0))
    (step : ∀ i : HFin n, ∃ A : E.Ray,
      Ray.Near p (f (hval i + 1)) (f (hval i) + A) ∧
      Ray.Near p (g (hval i + 1)) (g (hval i) + A)) :
    Ray.Near p (f n) (g n) := by
  have : HFinite (HFin (n + 1)) := finite_fin (n + 1)
  have sm1 : G.Small (HFin (n + 1)) := small_hFin (by rw [real_add_nat, real_one_nat]; exact mod_add mn (mod_one G))
  have : Testable (HFin (n + 1)) := small_testable sm1
  have : Nonempty (HFin (n + 1)) := ⟨hFinZero n⟩
  obtain ⟨ud, hud⟩ := hf.d2_approx hg
  obtain ⟨uc, huc⟩ := approx_resSqrt ⟨ud, hud⟩
  obtain ⟨u, hu⟩ := internalComp ⟨uc, rfl⟩ (internal_hFinOfClamp n)
  have hu_app (k : Hy ℕ) (hk : k ≤ n) : G.EqMod (ieval u k) ((f k).chord (g k)).val := by
    rw [← congrFun hu k]
    have h := huc (hFinOfClamp n k)
    dsimp only at h
    rwa [hFinOfClamp_val, min_eq_left hk] at h
  have hstep_le (i : HFin n) :
      W1.Much p.val (max 0 ((f (hval i + 1)).chord (g (hval i + 1)) - (f (hval i)).chord (g (hval i))).val) 1 := by
    obtain ⟨A, hx, hy⟩ := step i
    have htri : (f (hval i + 1)).chord (g (hval i + 1)) - (f (hval i)).chord (g (hval i)) ≤
        (f (hval i + 1)).chord (f (hval i) + A) + (g (hval i) + A).chord (g (hval i + 1)) := by
      have t1 := (f (hval i + 1)).chord_triangle (f (hval i) + A) (g (hval i + 1))
      have t2 := (f (hval i) + A).chord_triangle (g (hval i) + A) (g (hval i + 1))
      have t3 := (f (hval i)).chord_zip (g (hval i)) A
      linarith only [t1, t2, t3]
    have hsum_m := much_add (Ray.near_iff_chord.mp hx) (Ray.near_iff_chord.mp hy.symm)
    rcases le_total 0 ((f (hval i + 1)).chord (g (hval i + 1)) - (f (hval i)).chord (g (hval i))).val with h0 | h0
    · rw [max_eq_right h0]
      have htri' : ((f (hval i + 1)).chord (g (hval i + 1)) - (f (hval i)).chord (g (hval i))).val ≤
          ((f (hval i + 1)).chord (f (hval i) + A)).val + ((g (hval i) + A).chord (g (hval i + 1))).val := htri
      exact much_of_abs_le hsum_m (by rw [abs_of_nonneg h0]; exact htri'.trans (le_abs_self _))
    · rw [max_eq_left h0]; exact much_zero p.val
  have hdiff_m := hFin_step_much_PB (c := fun k => (f k).chord (g k)) mn card hu_app hstep_le
  rw [Ray.near_iff_chord]
  have h0m : W1.Much p.val ((f 0).chord (g 0)).val 1 := Ray.near_iff_chord.mp start
  have hnn : (0 : Hy ℝ) ≤ ((f n).chord (g n)).val := (f n).chord_nonneg (g n)
  have hval_le : ((f n).chord (g n)).val ≤
      ((f 0).chord (g 0)).val + max 0 ((f n).chord (g n) - (f 0).chord (g 0)).val := by
    change ((f n).chord (g n)).val ≤ ((f 0).chord (g 0)).val + max 0 (((f n).chord (g n)).val - ((f 0).chord (g 0)).val)
    linarith only [le_max_right (0 : Hy ℝ) (((f n).chord (g n)).val - ((f 0).chord (g 0)).val)]
  exact much_of_abs_le (much_add h0m hdiff_m) (by rw [abs_of_nonneg hnn]; exact hval_le.trans (le_abs_self _))

end LabChord
end LabCore.Lab

/-! ## 2. `Play/Melt`: Binary Programs and Subset Sum Agreement -/

namespace PlayBand

section PlayMelt
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

def Binary (v : Weights) : Prop := ∀ i : Bank, ieval v i = 0 ∨ ieval v i = 1

theorem binary_ones : Binary ones := fun _ => Or.inr (ones_apply _)

/-- Subset of `Pairing` active at `b` where `v i = 1` and `hval i < n`. -/
def marks (b : Bit) (v : Weights) (n : Hy ℕ) : Reads := by
  let hN := hy_single_germ bankSize
  have hBank : Bank.token = GermKit.g hN.choose (fun k => Fin (hN.choose_spec.choose k)) :=
    fin_token hN.choose_spec.choose_spec.symm
  let tb := exists_pay ((tok_payload b).trans (fixedTok Bool hN.choose))
  let hBank1 := atStage hBank tb.choose
  let tv := exists_pay ((tok_payload v).trans (arrTok hBank1 (fixedTok ℤ tb.choose.stage)))
  let tn := exists_pay ((tok_payload (I := fixed ℕ) n).trans (fixedTok ℕ tv.choose.stage))
  let r := (tb.choose.comp tv.choose).comp tn.choose
  let hPair := prodTok (fixedTok Bool r.stage) (atStage hBank r)
  exact pack (finsetTok hPair) (fun k =>
    Finset.univ.filter fun (p : Bool × Fin (hN.choose_spec.choose (r k))) =>
      p.1 = tb.choose_spec.choose (tv.choose (tn.choose k)) ∧
      tv.choose_spec.choose (tn.choose k) p.2 = 1 ∧
      p.2.val < tn.choose_spec.choose k)

theorem marks_mem (b : Bit) (v : Weights) (n : Hy ℕ) (u : Pairing) :
    HFinset.mem u (marks b v n) ↔
    ifst u = b ∧ ieval v (isnd u) = 1 ∧ hval (isnd u) < n := by
  unfold marks; dsimp only
  set hN := hy_single_germ bankSize
  have hBank : Bank.token = GermKit.g hN.choose (fun k => Fin (hN.choose_spec.choose k)) :=
    fin_token hN.choose_spec.choose_spec.symm
  set tb := exists_pay ((tok_payload b).trans (fixedTok Bool hN.choose))
  set tv := exists_pay ((tok_payload v).trans (arrTok (atStage hBank tb.choose) (fixedTok ℤ tb.choose.stage)))
  set tn := exists_pay ((tok_payload (I := fixed ℕ) n).trans (fixedTok ℕ tv.choose.stage))
  let r := (tb.choose.comp tv.choose).comp tn.choose
  let hPair := prodTok (fixedTok Bool r.stage) (atStage hBank r)
  have hm_pay : payload (pack (finsetTok hPair) (fun k =>
      Finset.univ.filter fun (p : Bool × Fin (hN.choose_spec.choose (r k))) =>
        p.1 = tb.choose_spec.choose (tv.choose (tn.choose k)) ∧
        tv.choose_spec.choose (tn.choose k) p.2 = 1 ∧
        p.2.val < tn.choose_spec.choose k)) =
      pay r.stage (fun k =>
        Finset.univ.filter fun (p : Bool × Fin (hN.choose_spec.choose (r k))) =>
          p.1 = tb.choose_spec.choose (tv.choose (tn.choose k)) ∧
          tv.choose_spec.choose (tn.choose k) p.2 = 1 ∧
          p.2.val < tn.choose_spec.choose k) := payPack _ _
  obtain ⟨q1, us1, hus1⟩ := exists_pay ((tok_payload (ifst u)).trans (fixedTok Bool r.stage))
  obtain ⟨q2, us2, hus2⟩ := exists_pay ((tok_payload (isnd u)).trans (atStage (atStage hBank r) q1))
  let q := q1.comp q2
  have hu_pay : payload u = pay q.stage (fun k => (us1 (q2 k), us2 k)) := by
    rw [← ipair_eta u]
    exact ipair_pay (payAt (x := ifst u) hus1.symm q2) hus2.symm
  rw [memPay hu_pay (payAt hm_pay q)]
  have h1 : ifst u = b ↔ ∀ᶠ k in base q.stage, us1 (q2 k) = tb.choose_spec.choose (tv.choose (tn.choose (q k))) := by
    have hb_pay : payload b = pay q.stage (fun k => tb.choose_spec.choose (tv.choose (tn.choose (q k)))) :=
      payAt (payAt (payAt tb.choose_spec.choose_spec.symm tv.choose) tn.choose) q
    have hu1_pay : payload (ifst u) = pay q.stage (fun k => us1 (q2 k)) := payAt hus1.symm q2
    exact ⟨fun heq => pay_eq.mp (hu1_pay.symm.trans ((congrArg payload heq).trans hb_pay)),
      fun hev => payload_inj (hu1_pay.trans ((pay_eq.mpr hev).trans hb_pay.symm))⟩
  have h2 : ieval v (isnd u) = 1 ↔ ∀ᶠ k in base q.stage, tv.choose_spec.choose (tn.choose (q k)) (us2 k) = 1 := by
    have hev := fixedPay (evalPay (fixedTok ℤ q.stage)
      (payAt (payAt tv.choose_spec.choose_spec.symm tn.choose) q) hus2.symm)
    rw [hev, show (1 : Hy ℤ) = germ q.stage (fun _ => (1 : ℤ)) from (germ_const _ _).symm, germ_eq]
    rfl
  have h3 : hval (isnd u) < n ↔ ∀ᶠ k in base q.stage, (us2 k).val < tn.choose_spec.choose (q k) := by
    have hNrq : bankSize = germ q.stage (fun k => hN.choose_spec.choose (r (q k))) :=
      reindexNat hN.choose_spec.choose_spec.symm (r.comp q)
    have hvu := valPay hNrq hus2.symm
    have hn_eq : n = germ q.stage (fun k => tn.choose_spec.choose (q k)) :=
      fixedPay (x := (n : fixed ℕ)) (payAt tn.choose_spec.choose_spec.symm q)
    conv_lhs => rw [hvu, hn_eq]
    exact hyPred₂_iff (· < ·)
  rw [h1, h2, h3]
  have hfilt : (∀ᶠ k in base q.stage,
      (us1 (q2 k), us2 k) ∈ Finset.univ.filter (fun p : Bool × Fin (hN.choose_spec.choose (r (q1 (q2 k)))) =>
        p.1 = tb.choose_spec.choose (tv.choose (tn.choose (q1 (q2 k)))) ∧
        tv.choose_spec.choose (tn.choose (q1 (q2 k))) p.2 = 1 ∧
        p.2.val < tn.choose_spec.choose (q1 (q2 k)))) ↔
      (∀ᶠ k in base q.stage,
        us1 (q2 k) = tb.choose_spec.choose (tv.choose (tn.choose (q1 (q2 k)))) ∧
        tv.choose_spec.choose (tn.choose (q1 (q2 k))) (us2 k) = 1 ∧
        (us2 k).val < tn.choose_spec.choose (q1 (q2 k))) :=
    eventually_congr (Eventually.of_forall fun k => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  exact hfilt.trans (Filter.eventually_and.trans (and_congr Iff.rfl Filter.eventually_and))

theorem internal_marks (b : Bit) (v : Weights) :
    IsInternal (A := fixed ℕ) (B := Reads) (marks b v) := by
  obtain ⟨j0, fn, hfn⟩ := hy_single_germ bankSize
  have hBank : Bank.token = GermKit.g j0 (fun k => Fin (fn k)) := fin_token hfn.symm
  obtain ⟨tb, bs, hbs⟩ := exists_pay ((tok_payload b).trans (fixedTok Bool j0))
  obtain ⟨tv, vs, hvs⟩ := exists_pay ((tok_payload v).trans (arrTok (atStage hBank tb) (fixedTok ℤ tb.stage)))
  let r := tb.comp tv
  let hPair := prodTok (fixedTok Bool r.stage) (atStage hBank r)
  let u : Arr (fixed ℕ) Reads :=
    pack (arrTok (fixedTok ℕ r.stage) (finsetTok hPair))
      (fun k (m : ℕ) => Finset.univ.filter fun (p : Bool × Fin (fn (r k))) =>
        p.1 = bs (tv k) ∧ vs k p.2 = 1 ∧ p.2.val < m)
  have hu_pay : payload u = pay r.stage (fun k (m : ℕ) => Finset.univ.filter fun (p : Bool × Fin (fn (r k))) =>
      p.1 = bs (tv k) ∧ vs k p.2 = 1 ∧ p.2.val < m) := payPack _ _
  refine ⟨u, funext fun n => ?_⟩
  apply hfinset_ext (I := Pairing) (ipair b nonempty_bank.some); intro x
  rw [marks_mem]
  obtain ⟨qn, ns, hns⟩ := exists_pay ((tok_payload (I := fixed ℕ) n).trans (fixedTok ℕ r.stage))
  have hev := evalPay (finsetTok (atStage hPair qn)) (payAt hu_pay qn) hns.symm
  obtain ⟨q1, xs1, hxs1⟩ := exists_pay ((tok_payload (ifst x)).trans (fixedTok Bool qn.stage))
  obtain ⟨q2, xs2, hxs2⟩ := exists_pay ((tok_payload (isnd x)).trans (atStage (atStage (atStage hBank r) qn) q1))
  let q := q1.comp q2
  have hx_pay : payload x = pay q.stage (fun k => (xs1 (q2 k), xs2 k)) := by
    rw [← ipair_eta x]
    exact ipair_pay (payAt (x := ifst x) hxs1.symm q2) hxs2.symm
  rw [memPay hx_pay (payAt hev q)]
  have h1 : ifst x = b ↔ ∀ᶠ k in base q.stage, xs1 (q2 k) = bs (tv (qn (q k))) := by
    have hb_pay : payload b = pay q.stage (fun k => bs (tv (qn (q k)))) :=
      payAt (payAt (payAt hbs.symm tv) qn) q
    have hx1_pay : payload (ifst x) = pay q.stage (fun k => xs1 (q2 k)) := payAt hxs1.symm q2
    exact ⟨fun heq => pay_eq.mp (hx1_pay.symm.trans ((congrArg payload heq).trans hb_pay)),
      fun hev' => payload_inj (hx1_pay.trans ((pay_eq.mpr hev').trans hb_pay.symm))⟩
  have h2 : ieval v (isnd x) = 1 ↔ ∀ᶠ k in base q.stage, vs (qn (q k)) (xs2 k) = 1 := by
    have hev_v := fixedPay (evalPay (fixedTok ℤ q.stage) (payAt (payAt hvs.symm qn) q) hxs2.symm)
    rw [hev_v, show (1 : Hy ℤ) = germ q.stage (fun _ => (1 : ℤ)) from (germ_const _ _).symm, germ_eq]
    rfl
  have h3 : hval (isnd x) < n ↔ ∀ᶠ k in base q.stage, (xs2 k).val < ns (q k) := by
    have hNrq : bankSize = germ q.stage (fun k => fn (r (qn (q k)))) :=
      reindexNat hfn.symm ((r.comp qn).comp q)
    have hvu := valPay hNrq hxs2.symm
    have hn_eq : n = germ q.stage (fun k => ns (q k)) := fixedPay (x := (n : fixed ℕ)) (payAt hns.symm q)
    conv_lhs => rw [hvu, hn_eq]
    exact hyPred₂_iff (· < ·)
  rw [h1, h2, h3]
  have hfilt : (∀ᶠ k in base q.stage,
      (xs1 (q2 k), xs2 k) ∈ Finset.univ.filter (fun p : Bool × Fin (fn (r (qn (q1 (q2 k))))) =>
        p.1 = bs (tv (qn (q1 (q2 k)))) ∧ vs (qn (q1 (q2 k))) p.2 = 1 ∧ p.2.val < ns (q1 (q2 k)))) ↔
      (∀ᶠ k in base q.stage,
        xs1 (q2 k) = bs (tv (qn (q1 (q2 k)))) ∧ vs (qn (q1 (q2 k))) (xs2 k) = 1 ∧ (xs2 k).val < ns (q1 (q2 k))) :=
    eventually_congr (Eventually.of_forall fun k => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  exact (hfilt.trans (Filter.eventually_and.trans (and_congr Iff.rfl Filter.eventually_and))).symm

private theorem mem_emptySet_PB {U : Obj.{0}} (u : U) : ¬ HFinset.mem u (emptySet U) := by
  unfold emptySet; dsimp only
  let a := obj_single_tok U
  obtain ⟨q, us, hus⟩ := exists_pay ((tok_payload u).trans a.choose_spec.choose_spec)
  intro hm
  have h := (memPay hus.symm (payAt (payPack _ _) q)).mp hm
  obtain ⟨k, hk⟩ := h.exists
  exact Finset.notMem_empty _ hk

theorem marks_zero (b : Bit) (v : Weights) : marks b v 0 = emptySet Pairing := by
  apply hfinset_ext (I := Pairing) (ipair b nonempty_bank.some); intro u
  rw [marks_mem]
  constructor
  · rintro ⟨_, _, hlt⟩; exact (not_lt_of_ge (nat_zero_le _) hlt).elim
  · intro h; exact (mem_emptySet_PB u h).elim

theorem marks_step (b : Bit) (v : Weights) (i : Bank) :
    marks b v (hval i + 1) =
      if ieval v i = 1 then markMore (marks b v (hval i)) (ipair b i) else marks b v (hval i) := by
  apply hfinset_ext (I := Pairing) (ipair b nonempty_bank.some); intro u
  by_cases hv : ieval v i = 1
  · rw [ite_eq_left hv, mem_markMore, marks_mem, marks_mem]
    constructor
    · rintro ⟨hb, huv, hlt⟩
      rcases eq_or_lt_of_le (nat_le_of_lt_succ hlt) with heq | hlt'
      · left
        have hi : isnd u = i := hFin_val_inj heq
        rw [← ipair_eta u, hb, hi]
      · exact Or.inr ⟨hb, huv, hlt'⟩
    · rintro (rfl | ⟨hb, huv, hlt⟩)
      · rw [ifst_ipair, isnd_ipair]; exact ⟨rfl, hv, nat_lt_succ _⟩
      · exact ⟨hb, huv, lt_trans hlt (nat_lt_succ _)⟩
  · rw [ite_eq_right hv, marks_mem, marks_mem]
    constructor
    · rintro ⟨hb, huv, hlt⟩
      refine ⟨hb, huv, ?_⟩
      rcases eq_or_lt_of_le (nat_le_of_lt_succ hlt) with heq | hlt'
      · exfalso; have hi : isnd u = i := hFin_val_inj heq; rw [hi] at huv; exact hv huv
      · exact hlt'
    · rintro ⟨hb, huv, hlt⟩
      exact ⟨hb, huv, lt_trans hlt (nat_lt_succ _)⟩

omit [PlayerDials.Deep G] in
theorem opposite_distance {F : Bay E (peak G)} {X Y X' Y' : E.Ray}
    (x : F.Beam X X') (y : F.Beam Y Y') :
    W1.AlmostEq (peak G).val (X'.d2 Y').val (X.d2 Y).val := by
  rw [Ray.d2_formula, Ray.d2_formula]
  have hx : W1.AlmostEq (peak G).val X'.energy.val X.energy.val := by
    have h := much_neg x.opp.energy; rwa [neg_sub] at h
  have hy : W1.AlmostEq (peak G).val Y'.energy.val Y.energy.val := by
    have h := much_neg y.opp.energy; rwa [neg_sub] at h
  have h1 := x.splits y.fst
  have h2 := y.splits x.snd
  unfold Ray.Splits at h1 h2
  rw [Ray.pair_comm Y X, Ray.pair_comm Y X'] at h1
  have hxy : W1.AlmostEq (peak G).val (X'.pair Y').val (X.pair Y).val := by
    have hs := much_add h2 (much_neg h1)
    have heq : ((X'.pair Y + X'.pair Y').val - 0) + -((X.pair Y + X'.pair Y).val - 0) =
        (X'.pair Y').val - (X.pair Y).val := by
      change (((X'.pair Y).val + (X'.pair Y').val) - 0) + -(((X.pair Y).val + (X'.pair Y).val) - 0) = _
      ring
    rwa [heq] at hs
  have h2xy : W1.AlmostEq (peak G).val (2 * (X'.pair Y').val) (2 * (X.pair Y).val) :=
    almostEq_mul_left_PB (by simpa using grow_nat (peak G).val 2) hxy
  exact almostEq_sub_PB (almostEq_add_PB hx hy) h2xy

end PlayMelt
end PlayBand

namespace PlayDeck.Deck
open PlayBand

section MeltDeck
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
variable {d : Deck E}

/-- Subset and computed run agree (`Play/Melt`). -/
def Melt (d : Deck E) : Prop :=
  ∀ (b : Bit) (v : Weights), Binary v →
    Ray.Near (nGoal G) (d.run b v plus N) (d.Y (marks b v N) plus)

set_option maxHeartbeats 800000 in
theorem First.melt (h : d.First) (p : d.Plays) : d.Melt := by
  intro b v binary
  have fold := cool.fold (p.fold b (linear v) plus)
  have hgp : W1.Grow (peak G).val (nGoal G).val 1 :=
    grow_res_of_mod_PB (q_mod_deep (G := G) (i := 506000000) (by omega)) (q_grow_peak (G := G) (i := 506000000) (by omega))
  have hcardN : W1.Grow (nGoal G).val (res G (hnatToReal N)).val 1 :=
    ⟨1, by rw [pow_one, abs_one, mul_one]; exact le_max_right _ _⟩
  have hf_leg : LegalRayFam (I := EndPos) (fun e => d.run b v plus (hval e)) :=
    cool.legal_on (d.legal_path_end b (linear v) plus)
  have hg_leg : LegalRayFam (I := EndPos) (fun e => d.Y (marks b v (hval e)) plus) :=
    cool.legal_on ((d.legal_base_s plus).comp (internalComp (internal_marks b v) (hval_internal (bankSize + 1))))
  refine Ray.near_end (f := d.run b v plus) (g := fun j => d.Y (marks b v j) plus)
    (bank_mod_deep G) hcardN hf_leg hg_leg ?_ ?_
  · rw [marks_zero]
    exact Ray.Near.trans (much_change hgp fold.zero) h.zero.symm
  · intro i
    refine ⟨cool.on (d.atom b (linear v) plus i), much_change hgp (fold.step i), ?_⟩
    rw [marks_step]
    rcases binary i with k | k
    · have hne : ¬ ieval v i = 1 := by
        rw [k]; intro h01
        rw [show (0 : Hy ℤ) = germ Stage.first (fun _ => 0) from (germ_const _ _).symm,
          show (1 : Hy ℤ) = germ Stage.first (fun _ => 1) from (germ_const _ _).symm, germ_eq] at h01
        obtain ⟨_, hk⟩ := h01.exists
        exact zero_ne_one hk
      rw [ite_eq_right hne]
      have hat : d.atom b (linear v) plus i = 0 := by
        unfold atom; rw [linear_apply, k]; exact d.a_zero _ _
      rw [hat, Gain.on_zero, Ray.plus_zero]
      exact Ray.Near.refl _
    · rw [ite_eq_left k]
      have hat : cool.on (d.atom b (linear v) plus i) = d.X (ipair b i) plus := by
        unfold atom X; rw [linear_apply, k, d.a_one]
      rw [hat]
      exact h.add (marks b v (hval i)) (ipair b i) (fun hm => by
        have hlt := ((marks_mem b v (hval i) (ipair b i)).mp hm).2.2
        rw [isnd_ipair] at hlt; exact lt_irrefl _ hlt)

theorem Melt.eq (m : d.Melt) (b : Bit) (v : Weights) (s : Bit) (k : Binary v) :
    Ray.Near (nGoal G) (d.run b v s N) (d.Y (marks b v N) s) := by
  rcases signs s with rfl | rfl
  · exact m b v k
  · have e := opposite_distance (d.run_beam b v plus N) (d.Y_beam (marks b v N) plus)
    rw [rev_plus] at e
    have hgp : W1.Grow (peak G).val (nGoal G).val 1 :=
      grow_res_of_mod_PB (q_mod_deep (G := G) (i := 506000000) (by omega)) (q_grow_peak (G := G) (i := 506000000) (by omega))
    have e' := much_change hgp e
    have hs := much_add e' (m b v k)
    change W1.Much (nGoal G).val ((d.run b v minus N).d2 (d.Y (marks b v N) minus)).val 1
    simpa only [sub_add_cancel] using hs

theorem First.mean (h : d.First) (p : d.Plays) (b s : Bit) :
    Ray.Near (jGoal G) (d.M b s) 0 := by
  have plusM : Ray.Near (jGoal G) (d.M b plus) 0 := by
    refine Ray.Near.trans ?_ (h.short (marks b ones N))
    rw [M, Gain.mul_on]
    change Ray.Near (jGoal G) (pool.on (d.run b ones plus N)) (pool.on (d.Y (marks b ones N) plus))
    have hm := h.melt p b ones binary_ones
    have hgj : W1.Grow (nGoal G).val (jGoal G).val 1 :=
      q_grow_res_PB (G := G) (i := 505000000) (j := 506000000) (by omega) (by omega) (by omega)
    have hpool_gr : W1.Grow (jGoal G).val (pool.cash G).val 1 := by
      have hp1 : |pool.val| ≤ 1 := by
        have hN2 : (2 : Hy ℝ) ≤ hnatToReal N := q_ge_two 506000000
        rw [pool_val, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) hN2))]
        exact inv_le_one_of_one_le₀ (le_trans (by norm_num : (1 : Hy ℝ) ≤ 2) hN2)
      exact grow_res_of_mod_PB (pool.mod G) (grow_of_abs_le (grow_one _) (by rw [abs_one]; exact hp1))
    exact pool.near hpool_gr (much_change hgj hm)
  have e := (d.M_beam b plus).opp.energy
  rw [rev_plus] at e
  rcases signs s with rfl | rfl
  · exact plusM
  · rw [Ray.near_zero] at plusM ⊢
    have hgp : W1.Grow (peak G).val (jGoal G).val 1 :=
      grow_res_of_mod_PB (q_mod_deep (G := G) (i := 505000000) (by omega)) (q_grow_peak (G := G) (i := 505000000) (by omega))
    have e' := much_change hgp e
    have hs := much_add (much_neg e') plusM
    simpa only [neg_sub, sub_add_cancel] using hs

end MeltDeck
end PlayDeck.Deck

/-! ## 3. `Play/Tap`: Unit Positive Tests and Clipped-Square Response -/

namespace PlayBand
section PlayTap
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

/-- Unit positive tests (`Play/Tap`). -/
def Pale (Z : E.Ray) : Prop := ∀ w, (Z w).Within 0 1

omit [PlayerDials.Deep G] in
theorem Pale.value {Z : E.Ray} (h : Pale Z) : Z.energy ≤ Z.tr ∧ Z.tr ≤ 1 := by
  constructor
  · unfold Ray.energy Ray.pair Ray.tr
    refine E.mean_mono (E.ray_pair_approx Z Z) (E.ray_tr_approx Z) fun w => ?_
    obtain ⟨F, z, _, _⟩ := flagFrame (Z w) (Z w)
    unfold flagTr
    rw [z.pair z, z.tr]
    refine hsum_le F.small (frame_code_pair_approx z z) (frame_code_tr_approx z) fun i => ?_
    rcases (F.mass_nonneg i).eq_or_lt with hm0 | hmpos
    · rw [← hm0, mul_zero, mul_zero]
    · have hz : 0 ≤ z.val i ∧ z.val i ≤ 1 := code_val_within_PB (h w) z hmpos
      have hsq : z.val i * z.val i ≤ z.val i := mul_le_of_le_one_right hz.1 hz.2
      have hres : z.res i * z.res i ≤ z.res i := by
        change res G (z.val i) * res G (z.val i) ≤ res G (z.val i)
        rw [← res_mul_of_mod (z.mod i) (z.mod i)]
        exact res_mono (mod_mul (z.mod i) (z.mod i)) (z.mod i) hsq
      exact mul_le_mul_of_nonneg_right hres hmpos.le
  · unfold Ray.tr
    rw [← E.mean_const_dim (1 : G.R)]
    refine E.mean_mono (E.ray_tr_approx Z) (approx_mul 1 E.dim_approx) fun w => ?_
    obtain ⟨F, z, _, _⟩ := flagFrame (Z w) (Z w)
    unfold flagTr
    rw [z.tr, ← F.sum_mass, one_mul]
    refine hsum_le F.small (frame_code_tr_approx z) (frame_mass_approx F) fun i => ?_
    rcases (F.mass_nonneg i).eq_or_lt with hm0 | hmpos
    · rw [← hm0, mul_zero]
    · have hz := (code_val_within_PB (h w) z hmpos).2
      have hres : z.res i ≤ 1 := by rw [← res_one G]; exact res_mono (z.mod i) (mod_one G) hz
      have hmul := mul_le_mul_of_nonneg_right hres hmpos.le
      rwa [one_mul] at hmul

end PlayTap
end PlayBand

namespace PlayDeck.Deck
open PlayBand

section TapDeck
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
variable (d : Deck E)

/-- Response of clipped square to tester `Z` (`Play/Tap`). -/
def tap (u : Pairing) (s : Bit) (Z : E.Ray) : G.R :=
  (d.Wind u s).pair Z - punch G * (d.X u s).pair Z

theorem tap_flip (u : Pairing) (s : Bit) {Z : E.Ray} (z : d.bay.Cal Z) :
    W1.AlmostEq (peak G).val (d.tap u s Z + d.tap u (rev s) Z).val 0 := by
  unfold tap
  have h := (d.X_beam u s).splits z
  have k := (d.Wind_beam u s).splits z
  unfold Ray.Splits at h k
  rw [Ray.pair_comm Z, Ray.pair_comm Z] at h k
  have hp : W1.Grow (peak G).val (punch G).val 1 :=
    grow_res_of_mod_PB (mod_mul (mod_two G) (q_mod_deep (i := 504000000) (by omega)))
      (grow_mul_one (by simpa using grow_nat (peak G).val 2) (q_grow_peak (i := 504000000) (by omega)))
  have hph : W1.AlmostEq (peak G).val (punch G * ((d.X u s).pair Z + (d.X u (rev s)).pair Z)).val 0 := by
    have hm := almostEq_mul_left_PB hp h
    rwa [mul_zero] at hm
  have heq : ((d.Wind u s).pair Z - punch G * (d.X u s).pair Z) +
      ((d.Wind u (rev s)).pair Z - punch G * (d.X u (rev s)).pair Z) =
      ((d.Wind u s).pair Z + (d.Wind u (rev s)).pair Z) -
      punch G * ((d.X u s).pair Z + (d.X u (rev s)).pair Z) := by ring
  rw [heq]
  have hsub := almostEq_sub_PB k hph
  rwa [sub_zero] at hsub
where
  grow_mul_one {p a b : Hy ℝ} (ha : W1.Grow p a 1) (hb : W1.Grow p b 1) : W1.Grow p (a * b) 1 := by
    simpa only [mul_one] using grow_mul ha hb

theorem tap_one (u : Pairing) :
    (d.X u plus).energy ≤ d.tap u plus (Ray.const E 1 (mod_one G)) + 4 * burn (d.X u plus) clip := by
  unfold tap burn; rw [d.wind]
  have hpair_one (R : E.Ray) : R.pair (Ray.const E 1 (mod_one G)) = R.tr := by
    unfold Ray.pair Ray.tr; congr 1; funext w
    obtain ⟨F, r, _, _⟩ := flagFrame (R w) (R w)
    change R12EngineLift.Flag.pairCuts (R w).cut (flagConst (E.V w) 1 (mod_one G)).cut =
      R12EngineLift.Flag.liftCuts (R w).cut (fun U => U.dim)
    rw [r.pair (Frame.Code.const F 1 (mod_one G)), r.tr]
    congr 1; funext i; change r.res i * res G 1 * F.mass i = r.res i * F.mass i
    rw [res_one G, mul_one]
  rw [hpair_one, hpair_one]
  unfold Ray.energy Ray.pair Ray.tr
  have hrhs : E.mean (fun w => flagTr (((d.X u plus).bend (wallop G plus)) w)) -
      punch G * E.mean (fun w => flagTr (d.X u plus w)) +
      4 * E.mean (fun w => R12EngineLift.Flag.pairCuts (((d.X u plus).bend (peeling G clip)) w).cut (((d.X u plus).bend (peeling G clip)) w).cut) =
      E.mean (fun w => flagTr (((d.X u plus).bend (wallop G plus)) w) - punch G * flagTr (d.X u plus w) +
        4 * R12EngineLift.Flag.pairCuts (((d.X u plus).bend (peeling G clip)) w).cut (((d.X u plus).bend (peeling G clip)) w).cut) := by
    rw [E.mean_add (approx_sub (E.ray_tr_approx _) (approx_mul _ (E.ray_tr_approx _)))
        (approx_mul 4 (E.ray_pair_approx _ _)),
      E.mean_sub (E.ray_tr_approx _) (approx_mul _ (E.ray_tr_approx _)),
      E.mean_mul _ (E.ray_tr_approx _), E.mean_mul 4 (E.ray_pair_approx _ _)]
  rw [hrhs]
  refine E.mean_mono (E.ray_pair_approx _ _)
    (approx_add (approx_sub (E.ray_tr_approx _) (approx_mul _ (E.ray_tr_approx _)))
      (approx_mul 4 (E.ray_pair_approx _ _))) fun w => ?_
  obtain ⟨F, x, _, _⟩ := flagFrame (d.X u plus w) (d.X u plus w)
  let wx : F.Code (((d.X u plus).bend (wallop G plus)) w) := x.combine x (fun t _ => (wallop G plus).run t)
    ⟨fun hk _ => (wallop G plus).mono hk, fun hk _ => (wallop G plus).mod hk, fun P a _ ha _ => (wallop G plus).internal P a ha⟩
  let px : F.Code (((d.X u plus).bend (peeling G clip)) w) := x.combine x (fun t _ => (peeling G clip).run t)
    ⟨fun hk _ => (peeling G clip).mono hk, fun hk _ => (peeling G clip).mod hk, fun P a _ ha _ => (peeling G clip).internal P a ha⟩
  unfold flagTr
  rw [x.pair x, wx.tr, x.tr, px.pair px,
    ← hsum_mul_left F.small (punch G) (frame_code_tr_approx x),
    ← hsum_sub F.small (frame_code_tr_approx wx) (approx_mul _ (frame_code_tr_approx x)),
    ← hsum_mul_left F.small 4 (frame_code_pair_approx px px),
    ← hsum_add F.small (approx_sub (frame_code_tr_approx wx) (approx_mul _ (frame_code_tr_approx x)))
      (approx_mul 4 (frame_code_pair_approx px px))]
  refine hsum_le F.small (frame_code_pair_approx x x)
    (approx_add (approx_sub (frame_code_tr_approx wx) (approx_mul _ (frame_code_tr_approx x)))
      (approx_mul 4 (frame_code_pair_approx px px))) fun i => ?_
  have hpt : x.val i ^ 2 ≤ ((wallop G plus).run (x.val i) - (2 * clip) * x.val i) + 4 * peel clip (x.val i) ^ 2 := by
    rw [wallop_eq, signVal_plus, one_mul, add_sub_cancel_right]
    by_cases hc : clip ≤ |x.val i|
    · have h1 : x.val i ^ 2 ≤ 4 * peel clip (x.val i) ^ 2 :=
        peel_square (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 504000000)).le hc
      have hsq_nn : 0 ≤ squareVal (x.val i) := sq_nonneg _
      linarith only [h1, hsq_nn]
    · push Not at hc
      unfold squareVal; rw [min_eq_left hc.le, sq_abs]
      linarith only [sq_nonneg (peel clip (x.val i))]
  have mclip : G.Mod clip := q_mod_deep (i := 504000000) (by omega)
  have m2c : G.Mod (2 * clip) := mod_mul (mod_two G) mclip
  have m4 : G.Mod (4 : Hy ℝ) := by rw [show (4 : Hy ℝ) = 2 * 2 by norm_num]; exact mod_mul (mod_two G) (mod_two G)
  have mwx := (wallop G plus).mod (x.mod i)
  have mpx := (peeling G clip).mod (x.mod i)
  have hres := res_mono (mod_pow2 (x.mod i))
    (mod_add (mod_sub mwx (mod_mul m2c (x.mod i))) (mod_mul m4 (mod_pow2 mpx))) hpt
  rw [res_pow2_of_mod (x.mod i),
    res_add_of_mod (mod_sub mwx (mod_mul m2c (x.mod i))) (mod_mul m4 (mod_pow2 mpx)),
    res_sub_of_mod mwx (mod_mul m2c (x.mod i)),
    res_mul_of_mod m2c (x.mod i),
    res_mul_of_mod m4 (mod_pow2 mpx),
    res_pow2_of_mod mpx,
    show res G (4 : Hy ℝ) = 4 from by rw [show (4 : Hy ℝ) = 2 * 2 by norm_num, res_mul_of_mod (mod_two G) (mod_two G), res_two G]; norm_num] at hres
  have hm := mul_le_mul_of_nonneg_right hres (F.mass_nonneg i)
  change x.res i * x.res i * F.mass i ≤
    wx.res i * F.mass i - punch G * (x.res i * F.mass i) + 4 * (px.res i * px.res i * F.mass i)
  have hwx : wx.res i = res G ((wallop G plus).run (x.val i)) := rfl
  have hpx : px.res i = res G ((peeling G clip).run (x.val i)) := rfl
  have hx' : x.res i = res G (x.val i) := rfl
  rw [hwx, hpx, hx']; unfold punch; rw [sq, sq] at hm; linarith only [hm]

theorem tap_le (u : Pairing) {Z : E.Ray} (z : Pale Z) :
    d.tap u plus Z ≤ res G (warm ^ 2) * Z.tr + 4 * burn (d.X u plus) warm := by
  unfold tap burn; rw [d.wind]
  unfold Ray.energy Ray.pair Ray.tr
  have hrhs : res G (warm ^ 2) * E.mean (fun w => flagTr (Z w)) +
      4 * E.mean (fun w => R12EngineLift.Flag.pairCuts (((d.X u plus).bend (peeling G warm)) w).cut (((d.X u plus).bend (peeling G warm)) w).cut) =
      E.mean (fun w => res G (warm ^ 2) * flagTr (Z w) +
        4 * R12EngineLift.Flag.pairCuts (((d.X u plus).bend (peeling G warm)) w).cut (((d.X u plus).bend (peeling G warm)) w).cut) := by
    rw [E.mean_add (approx_mul _ (E.ray_tr_approx Z)) (approx_mul 4 (E.ray_pair_approx _ _)),
      E.mean_mul _ (E.ray_tr_approx Z), E.mean_mul 4 (E.ray_pair_approx _ _)]
  have hlhs : E.mean (fun w => R12EngineLift.Flag.pairCuts (((d.X u plus).bend (wallop G plus)) w).cut (Z w).cut) -
      punch G * E.mean (fun w => R12EngineLift.Flag.pairCuts (d.X u plus w).cut (Z w).cut) =
      E.mean (fun w => R12EngineLift.Flag.pairCuts (((d.X u plus).bend (wallop G plus)) w).cut (Z w).cut -
        punch G * R12EngineLift.Flag.pairCuts (d.X u plus w).cut (Z w).cut) := by
    rw [E.mean_sub (E.ray_pair_approx _ Z) (approx_mul _ (E.ray_pair_approx _ Z)), E.mean_mul _ (E.ray_pair_approx _ Z)]
  rw [hlhs, hrhs]
  refine E.mean_mono (approx_sub (E.ray_pair_approx _ Z) (approx_mul _ (E.ray_pair_approx _ Z)))
    (approx_add (approx_mul _ (E.ray_tr_approx Z)) (approx_mul 4 (E.ray_pair_approx _ _))) fun w => ?_
  obtain ⟨F, x, y, _⟩ := flagFrame (d.X u plus w) (Z w)
  let wx : F.Code (((d.X u plus).bend (wallop G plus)) w) := x.combine x (fun t _ => (wallop G plus).run t)
    ⟨fun hk _ => (wallop G plus).mono hk, fun hk _ => (wallop G plus).mod hk, fun P a _ ha _ => (wallop G plus).internal P a ha⟩
  let px : F.Code (((d.X u plus).bend (peeling G warm)) w) := x.combine x (fun t _ => (peeling G warm).run t)
    ⟨fun hk _ => (peeling G warm).mono hk, fun hk _ => (peeling G warm).mod hk, fun P a _ ha _ => (peeling G warm).internal P a ha⟩
  unfold flagTr
  rw [wx.pair y, x.pair y, y.tr, px.pair px,
    ← hsum_mul_left F.small (punch G) (frame_code_pair_approx x y),
    ← hsum_sub F.small (frame_code_pair_approx wx y) (approx_mul _ (frame_code_pair_approx x y)),
    ← hsum_mul_left F.small (res G (warm ^ 2)) (frame_code_tr_approx y),
    ← hsum_mul_left F.small 4 (frame_code_pair_approx px px),
    ← hsum_add F.small (approx_mul _ (frame_code_tr_approx y)) (approx_mul 4 (frame_code_pair_approx px px))]
  refine hsum_le F.small (approx_sub (frame_code_pair_approx wx y) (approx_mul _ (frame_code_pair_approx x y)))
    (approx_add (approx_mul _ (frame_code_tr_approx y)) (approx_mul 4 (frame_code_pair_approx px px))) fun i => ?_
  rcases (F.mass_nonneg i).eq_or_lt with hm0 | hmpos
  · rw [← hm0]; simp only [mul_zero, sub_self, add_zero, le_rfl]
  · have hy : 0 ≤ y.val i ∧ y.val i ≤ 1 := code_val_within_PB (z w) y hmpos
    have hpt : ((wallop G plus).run (x.val i) - (2 * clip) * x.val i) * y.val i ≤
        warm ^ 2 * y.val i + 4 * peel warm (x.val i) ^ 2 := by
      rw [wallop_eq, signVal_plus, one_mul, add_sub_cancel_right]
      have hsq_nn : 0 ≤ squareVal (x.val i) := sq_nonneg _
      by_cases hw : warm ≤ |x.val i|
      · have hsq_le : squareVal (x.val i) ≤ x.val i ^ 2 := by
          unfold squareVal; rw [← sq_abs (x.val i)]
          exact pow_le_pow_left₀ (le_min (abs_nonneg _) (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 504000000)).le) (min_le_left _ _) 2
        have hp : x.val i ^ 2 ≤ 4 * peel warm (x.val i) ^ 2 :=
          peel_square (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 501000000)).le hw
        have h1 : squareVal (x.val i) * y.val i ≤ x.val i ^ 2 :=
          (mul_le_of_le_one_right hsq_nn hy.2).trans hsq_le
        have h2 : 0 ≤ warm ^ 2 * y.val i := mul_nonneg (sq_nonneg warm) hy.1
        linarith only [hp, h1, h2]
      · push Not at hw
        have hsq_le : squareVal (x.val i) ≤ warm ^ 2 := by
          unfold squareVal
          have hmin : min |x.val i| clip ≤ warm := (min_le_left _ _).trans hw.le
          exact pow_le_pow_left₀ (le_min (abs_nonneg _) (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 504000000)).le) hmin 2
        have h1 : squareVal (x.val i) * y.val i ≤ warm ^ 2 * y.val i :=
          mul_le_mul_of_nonneg_right hsq_le hy.1
        linarith only [h1, sq_nonneg (peel warm (x.val i))]
    have mclip : G.Mod clip := q_mod_deep (i := 504000000) (by omega)
    have mwarm : G.Mod warm := q_mod_deep (i := 501000000) (by omega)
    have m2c : G.Mod (2 * clip) := mod_mul (mod_two G) mclip
    have m4 : G.Mod (4 : Hy ℝ) := by rw [show (4 : Hy ℝ) = 2 * 2 by norm_num]; exact mod_mul (mod_two G) (mod_two G)
    have mwx := (wallop G plus).mod (x.mod i)
    have mpx := (peeling G warm).mod (x.mod i)
    have hres := res_mono (mod_mul (mod_sub mwx (mod_mul m2c (x.mod i))) (y.mod i))
      (mod_add (mod_mul (mod_pow2 mwarm) (y.mod i)) (mod_mul m4 (mod_pow2 mpx))) hpt
    rw [res_mul_of_mod (mod_sub mwx (mod_mul m2c (x.mod i))) (y.mod i),
      res_sub_of_mod mwx (mod_mul m2c (x.mod i)),
      res_mul_of_mod m2c (x.mod i),
      res_add_of_mod (mod_mul (mod_pow2 mwarm) (y.mod i)) (mod_mul m4 (mod_pow2 mpx)),
      res_mul_of_mod (mod_pow2 mwarm) (y.mod i),
      res_mul_of_mod m4 (mod_pow2 mpx),
      res_pow2_of_mod mpx,
      show res G (4 : Hy ℝ) = 4 from by rw [show (4 : Hy ℝ) = 2 * 2 by norm_num, res_mul_of_mod (mod_two G) (mod_two G), res_two G]; norm_num] at hres
    have hm := mul_le_mul_of_nonneg_right hres hmpos.le
    change wx.res i * y.res i * F.mass i - punch G * (x.res i * y.res i * F.mass i) ≤
      res G (warm ^ 2) * (y.res i * F.mass i) + 4 * (px.res i * px.res i * F.mass i)
    have hwx : wx.res i = res G ((wallop G plus).run (x.val i)) := rfl
    have hpx : px.res i = res G ((peeling G warm).run (x.val i)) := rfl
    have hx' : x.res i = res G (x.val i) := rfl
    have hy' : y.res i = res G (y.val i) := rfl
    rw [hwx, hpx, hx', hy']; unfold punch; rw [sq (res G ((peeling G warm).run (x.val i)))] at hm; linarith only [hm]

variable {d}

set_option maxHeartbeats 600000 in
theorem Plays.tap_avg (p : d.Plays) (b : Bit)
    (mean : Ray.Near (jGoal G) (d.M b plus) 0)
    {Z : E.Ray} (cal : d.bay.Cal Z) (z : Pale Z) :
    let _ : HFinite Bank := finite_fin bankSize
    W1.AlmostEq (jGoal G).val (ErXtrClean.ravg (fun i : Bank => d.tap (ipair b i) plus Z)).val
      ((d.Vane b plus).pair Z).val := by
  dsimp only
  have : HFinite Bank := finite_fin bankSize
  have : Testable Bank := small_testable (small_bank G)
  have : Nonempty Bank := nonempty_bank
  have hW_app : ∃ u, Approx (I := Bank) (fun i => (d.Wind (ipair b i) plus).pair Z) u := by
    have heq : (fun i : Bank => (d.Wind (ipair b i) plus).pair Z) =
        fun i => (dry.on (d.atom b spread plus i)).pair Z :=
      funext fun i => by unfold Deck.Wind Deck.atom; rw [spread_apply]
    rw [heq]
    exact (dry.legal_on (d.legal_atom_bank b spread plus)).pair_approx Z
  have hX_app : ∃ u, Approx (I := Bank) (fun i => (d.X (ipair b i) plus).pair Z) u :=
    (cool.legal_on ((d.legal_x_s plus).comp (StackOps.internal_ipair (internalConst Bank b) (internalId Bank)))).pair_approx Z
  unfold tap
  rw [ravg_sub hW_app (approx_mul (punch G) hX_app), ravg_mul (punch G) hX_app]
  have hmZ : Z.Mild (jGoal G) := by
    unfold Ray.Mild
    have hle : Z.energy ≤ 1 := z.value.1.trans z.value.2
    have hnn : 0 ≤ Z.energy := Ray.energy_nonneg Z
    exact grow_of_le hnn hle (by change W1.Grow (jGoal G).val 1 1; exact grow_one _)
  have hv := mean.pair_l hmZ
  rw [Ray.zero_pair] at hv
  have hgj : W1.Grow (peak G).val (jGoal G).val 1 :=
    grow_res_of_mod_PB (q_mod_deep (G := G) (i := 505000000) (by omega)) (q_grow_peak (G := G) (i := 505000000) (by omega))
  have hV := much_change hgj (p.V_pair b plus cal)
  have hM := much_change hgj (p.M_pair b plus cal)
  have hMx : W1.AlmostEq (jGoal G).val (ErXtrClean.ravg (fun i : Bank => (d.X (ipair b i) plus).pair Z)).val 0 := by
    have h1 := much_add (much_neg hM) hv
    change W1.Much (jGoal G).val
      (-(((d.M b plus).pair Z).val - (ErXtrClean.ravg (fun i : Bank => (d.X (ipair b i) plus).pair Z)).val) +
        (((d.M b plus).pair Z).val - 0)) 1 at h1
    have heq : -(((d.M b plus).pair Z).val - (ErXtrClean.ravg (fun i : Bank => (d.X (ipair b i) plus).pair Z)).val) +
        (((d.M b plus).pair Z).val - 0) =
        (ErXtrClean.ravg (fun i : Bank => (d.X (ipair b i) plus).pair Z)).val - 0 := by ring
    rwa [heq] at h1
  have hp_gr : W1.Grow (jGoal G).val (punch G).val 1 := by
    have h1 : W1.Grow (Q 505000000) (2 * clip) 1 := by
      simpa only [mul_one] using grow_mul (by simpa using grow_nat (Q 505000000) 2)
        (q_grow_of_le_PB (i := 504000000) (j := 505000000) (by omega))
    exact grow_res_of_mod_PB (mod_mul (mod_two G) (q_mod_deep (G := G) (i := 504000000) (by omega)))
      (grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) (i := 505000000) (by omega))) h1)
  have hPM := almostEq_mul_left_PB hp_gr hMx
  rw [mul_zero] at hPM
  have hV' : W1.AlmostEq (jGoal G).val
      (ErXtrClean.ravg (fun i : Bank => (d.Wind (ipair b i) plus).pair Z)).val
      ((d.Vane b plus).pair Z).val := by
    have h := much_neg hV; rwa [neg_sub] at h
  have hsub := almostEq_sub_PB hV' hPM
  change W1.AlmostEq (jGoal G).val
    ((ErXtrClean.ravg fun i => (d.Wind (ipair b i) plus).pair Z).val -
      (punch G).val * (ErXtrClean.ravg fun i => (d.X (ipair b i) plus).pair Z).val)
    ((d.Vane b plus).pair Z).val
  simpa only [sub_zero] using hsub

theorem cal_one (d : Deck E) : d.bay.Cal (Ray.const E 1 (mod_one G)) := by
  let f : Curve G := ⟨fun _ => 1, fun _ _ _ => le_rfl, fun _ _ => mod_one G,
    fun P _ _ => internalConst P.obj (B := fixed ℝ) 1⟩
  have heq : Ray.const E 1 (mod_one G) = (0 : E.Ray).bend f := by
    apply Ray.ext; intro w; apply R12EngineLift.Flag.ext; intro t
    change (if t ≤ 1 then (⊤ : (E.V w).Sub) else ⊥) =
      (flagRescore (flagZero (E.V w)) f.run f.mono (fun hm => f.mod hm) f.internal).cut t
    by_cases ht : t ≤ 1
    · rw [ite_eq_left ht]
      symm; apply top_unique
      have h0 : (flagZero (E.V w)).cut 0 = ⊤ := ite_eq_left le_rfl
      rw [← h0]
      exact le_cut_flagRescore (X := flagZero (E.V w)) (f := f.run) (hf_mono := f.mono)
        (hf_mod := fun hm => f.mod hm) (hf_int := f.internal) ht
    · rw [ite_eq_right ht]
      symm; apply bot_unique
      rw [cut_flagRescore_le (X := flagZero (E.V w)) (f := f.run) (hf_mono := f.mono)
        (hf_mod := fun hm => f.mod hm) (hf_int := f.internal)]
      intro a ha; exact (ht ha).elim
  rw [heq]
  exact Bay.Cal.bendZ (fun _ _ => grow_one (peak G).val) Ray.Whole.zero Bay.Cal.zero

end TapDeck
end PlayDeck.Deck

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
