import Conjectures.Bsd.S1P751XtrLiveScores.M03aMeshAndFlags

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Mesh integral linearity/Fubini, Grain combinators, Flag cone operations
   (inf, sup, span, combine, add, rescore, shift, scale, clamp, clip, mid),
   and Frame / Code / CAT(0) Flag metric inequalities. -/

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

/-! ## 1. Mesh integral linearity, monotonicity, and sum exchange -/

section MeshMore

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

theorem mesh_supported_mono {G : Scale} {f : Hy ℝ → G.R} {a b : Hy ℝ}
    (hs : Mesh.Supported f a) (mb : G.Mod b) (hle : a ≤ b) :
    Mesh.Supported f b :=
  ⟨mb, fun t ht => hs.2 t fun h => ht ⟨(neg_le_neg hle).trans_lt h.1, h.2.trans hle⟩⟩

theorem mesh_represents_of_supported {G : Scale} {f : Hy ℝ → G.R} {a b : Hy ℝ}
    {u : Arr (fixed ℝ) (fixed ℝ)} (hs : Mesh.Supported f a) (hr : Mesh.Represents a f u) :
    ∃ v : Arr (fixed ℝ) (fixed ℝ), Mesh.Represents b f v := by
  obtain ⟨j1, as, ha⟩ := hy_single_germ a
  obtain ⟨r, us, hu⟩ := exists_pay ((tok_payload u).trans (arrTok (fixedTok ℝ j1) (fixedTok ℝ j1)))
  have har := reindexGerm ha.symm r
  let vs : Sample → ℝ → ℝ := fun k x => if -as (r k) < x ∧ x ≤ as (r k) then us k x else 0
  let v : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ r.stage) (fixedTok ℝ r.stage)) vs
  have hv_pay : payload v = pay r.stage vs := payPack _ _
  refine ⟨v, fun i _ _ => ?_⟩
  by_cases hi : -a < Mesh.tick i ∧ Mesh.tick i ≤ a
  · have hev : (ieval v (Mesh.tick i) : Hy ℝ) = ieval u (Mesh.tick i) := by
      obtain ⟨q, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick i)).trans (fixedTok ℝ r.stage))
      have hte : Mesh.tick i = germ q.stage ts := fixedPay (x := (Mesh.tick i : fixed ℝ)) hts.symm
      have h1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hv_pay q) hts.symm)
      have h2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hu.symm q) hts.symm)
      rw [h1, h2]
      have hneg : -a = germ q.stage (fun k => -as (r (q k))) := by
        rw [reindexGerm har q]; exact hyMap_germ (fun x : ℝ => -x) _ _
      have h1' := hi.1; have h2' := hi.2
      rw [hneg, hte] at h1'; rw [reindexGerm har q, hte] at h2'
      exact germ_eq.mpr ((((hyPred₂_iff (· < ·)).mp h1').and ((hyPred₂_iff (· ≤ ·)).mp h2')).mono
        fun k hk => ite_eq_left hk)
    rw [hev]; exact hr i hi.1 hi.2
  · have hf0 : f (Mesh.tick i) = 0 := hs.2 _ hi
    have hev0 : (ieval v (Mesh.tick i) : Hy ℝ) = 0 := by
      obtain ⟨q, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick i)).trans (fixedTok ℝ r.stage))
      have hte : Mesh.tick i = germ q.stage ts := fixedPay (x := (Mesh.tick i : fixed ℝ)) hts.symm
      have h1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hv_pay q) hts.symm)
      rw [h1, show (0 : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm]
      have hneg : -a = germ q.stage (fun k => -as (r (q k))) := by
        rw [reindexGerm har q]; exact hyMap_germ (fun x : ℝ => -x) _ _
      have hc : (∀ᶠ k in base q.stage, -as (r (q k)) < ts k ∧ ts k ≤ as (r (q k))) ∨
          (∀ᶠ k in base q.stage, ¬ (-as (r (q k)) < ts k ∧ ts k ≤ as (r (q k)))) :=
        (Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp (Eventually.of_forall fun _ => Classical.em _)
      have hno := hc.resolve_left fun hpos => hi (by
        rw [hneg, reindexGerm har q, hte]
        exact ⟨(hyPred₂_iff (· < ·)).mpr (hpos.mono fun _ h => h.1),
          (hyPred₂_iff (· ≤ ·)).mpr (hpos.mono fun _ h => h.2)⟩)
      exact germ_eq.mpr (hno.mono fun k hk => ite_eq_right hk)
    rw [hev0, hf0]; exact eqMod_refl 0

theorem mesh_integral_zero (G : Scale) : Mesh.integral (H := G) (fun _ => 0) = 0 := by
  have hs : Mesh.Supported (H := G) (fun _ => 0) 0 := ⟨mod_zero G, fun _ _ => rfl⟩
  let u : Arr (fixed ℝ) (fixed ℝ) := iconst (fixed ℝ) (0 : Hy ℝ)
  have hr : Mesh.Represents (H := G) 0 (fun _ => 0) u := fun i _ _ => by
    rw [const_eval]; exact eqMod_refl 0
  rw [mesh_integral_eq hs hr]
  obtain ⟨j, es, he⟩ := hy_single_germ Mesh.mesh
  obtain ⟨r, us, hu⟩ := exists_pay ((tok_payload u).trans (arrTok (fixedTok ℝ j) (fixedTok ℝ j)))
  have h0 : (0 : Hy ℝ) = germ r.stage (fun _ => 0) := (germ_const _ _).symm
  rw [lineSum_at (reindexGerm he.symm r) h0 hu.symm]
  have hpos_ev : ∀ᶠ k in base r.stage, 0 < es (r k) := by
    have hp := mesh_pos; rw [reindexGerm he.symm r, h0] at hp; exact (hyPred₂_iff (· < ·)).mp hp
  have hzero : germ r.stage (fun k => Mesh.integralAt (es (r k)) 0 (us k)) = 0 := by
    rw [h0]; apply germ_eq.mpr
    filter_upwards [hpos_ev] with k hpos
    unfold Mesh.integralAt Mesh.ticks
    have he : Finset.Ioc ⌊(-0 : ℝ) / es (r k)⌋ ⌊(0 : ℝ) / es (r k)⌋ = ∅ := by simp
    rw [he, Finset.sum_empty]
  rw [hzero, res_zero]

theorem mesh_integral_add {G : Scale} {f g : Hy ℝ → G.R} {b : Hy ℝ}
    {u v : Arr (fixed ℝ) (fixed ℝ)}
    (hsf : Mesh.Supported f b) (hsg : Mesh.Supported g b)
    (hrf : Mesh.Represents b f u) (hrg : Mesh.Represents b g v) :
    Mesh.integral (fun t => f t + g t) = Mesh.integral f + Mesh.integral g := by
  have hfg : Mesh.Supported (fun t => f t + g t) b :=
    ⟨hsf.1, fun t ht => by dsimp only; rw [hsf.2 t ht, hsg.2 t ht, zero_add]⟩
  obtain ⟨j, es, bs, he, hb⟩ := hy_pair_germ Mesh.mesh b
  obtain ⟨r1, f1, hf1⟩ := exists_pay ((tok_payload u).trans (arrTok (fixedTok ℝ j) (fixedTok ℝ j)))
  obtain ⟨r2, f2, hf2⟩ := exists_pay ((tok_payload v).trans (arrTok (fixedTok ℝ r1.stage) (fixedTok ℝ r1.stage)))
  let ws : Sample → ℝ → ℝ := fun k x => f1 (r2 k) x + f2 k x
  let w : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ r2.stage) (fixedTok ℝ r2.stage)) ws
  have hw_pay : payload w = pay r2.stage ws := payPack _ _
  have hrw : Mesh.Represents b (fun t => f t + g t) w := by
    intro i h1 h2
    obtain ⟨q, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick i)).trans (fixedTok ℝ r2.stage))
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hw_pay q) hts.symm)
    have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt hf1.symm r2) q) hts.symm)
    have e3 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hf2.symm q) hts.symm)
    have ew : (ieval w (Mesh.tick i) : Hy ℝ) = ieval u (Mesh.tick i) + ieval v (Mesh.tick i) := by
      rw [e1, e2, e3]; exact (hyMap₂_germ (· + ·) _ _ _).symm
    change G.Tiny (ieval w (Mesh.tick i) - ((f (Mesh.tick i)).val + (g (Mesh.tick i)).val))
    rw [ew, show (ieval u (Mesh.tick i) : Hy ℝ) + ieval v (Mesh.tick i) -
      ((f (Mesh.tick i)).val + (g (Mesh.tick i)).val) =
      (ieval u (Mesh.tick i) - (f (Mesh.tick i)).val) + (ieval v (Mesh.tick i) - (g (Mesh.tick i)).val) by ring]
    exact tiny_add (hrf i h1 h2) (hrg i h1 h2)
  rw [mesh_integral_eq hfg hrw, mesh_integral_eq hsf hrf, mesh_integral_eq hsg hrg]
  have he' := reindexGerm (reindexGerm he.symm r1) r2
  have hb' := reindexGerm (reindexGerm hb.symm r1) r2
  have hsum_ls : Mesh.lineSum b w = Mesh.lineSum b u + Mesh.lineSum b v := by
    rw [lineSum_at he' hb' hw_pay, lineSum_at he' hb' (payAt hf1.symm r2), lineSum_at he' hb' hf2.symm]
    change _ = hyMap₂ (· + ·) _ _
    rw [hyMap₂_germ]
    exact germ_eq.mpr (Eventually.of_forall fun k => integralAt_add _ _ _ _)
  rw [hsum_ls, res_add_of_mod (lineSum_mod hsf hrf) (lineSum_mod hsg hrg)]

theorem mesh_integral_mul_left {G : Scale} (c : G.R) {f : Hy ℝ → G.R} {b : Hy ℝ}
    {u : Arr (fixed ℝ) (fixed ℝ)} (hsf : Mesh.Supported f b) (hrf : Mesh.Represents b f u) :
    Mesh.integral (fun t => c * f t) = c * Mesh.integral f := by
  have hcf : Mesh.Supported (fun t => c * f t) b :=
    ⟨hsf.1, fun t ht => by dsimp only; rw [hsf.2 t ht, mul_zero]⟩
  obtain ⟨j, es, bs, he, hb⟩ := hy_pair_germ Mesh.mesh b
  obtain ⟨r1, cs, hcs⟩ := exists_pay ((tok_payload (I := fixed ℝ) c.val).trans (fixedTok ℝ j))
  obtain ⟨r2, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok (fixedTok ℝ r1.stage) (fixedTok ℝ r1.stage)))
  let ws : Sample → ℝ → ℝ := fun k x => cs (r2 k) * us k x
  let w : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ r2.stage) (fixedTok ℝ r2.stage)) ws
  have hw_pay : payload w = pay r2.stage ws := payPack _ _
  have hrw : Mesh.Represents b (fun t => c * f t) w := by
    intro i h1 h2
    obtain ⟨q, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick i)).trans (fixedTok ℝ r2.stage))
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hw_pay q) hts.symm)
    have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hus.symm q) hts.symm)
    have hc_eq : c.val = germ q.stage (fun k => cs (r2 (q k))) :=
      reindexGerm (reindexGerm (fixedPay (x := (c.val : fixed ℝ)) hcs.symm) r2) q
    have ew : (ieval w (Mesh.tick i) : Hy ℝ) = c.val * ieval u (Mesh.tick i) := by
      rw [e1, e2, hc_eq]; exact (hyMap₂_germ (· * ·) _ _ _).symm
    change G.Tiny (ieval w (Mesh.tick i) - c.val * (f (Mesh.tick i)).val)
    rw [ew, ← mul_sub, mul_comm]
    exact tiny_mul_mod (hrf i h1 h2) (mod_mem c.property)
  rw [mesh_integral_eq hcf hrw, mesh_integral_eq hsf hrf]
  have he' := reindexGerm (reindexGerm he.symm r1) r2
  have hb' := reindexGerm (reindexGerm hb.symm r1) r2
  have hc_eq : c.val = germ r2.stage (fun k => cs (r2 k)) :=
    reindexGerm (fixedPay (x := (c.val : fixed ℝ)) hcs.symm) r2
  have hmul_ls : Mesh.lineSum b w = c.val * Mesh.lineSum b u := by
    rw [lineSum_at he' hb' hw_pay, lineSum_at he' hb' hus.symm, hc_eq]
    change _ = hyMap₂ (· * ·) _ _
    rw [hyMap₂_germ]
    exact germ_eq.mpr (Eventually.of_forall fun k => integralAt_const_mul _ _ _ _)
  have hc_mod : G.Mod c.val := mod_mem c.property
  rw [hmul_ls, res_mul_of_mod hc_mod (lineSum_mod hsf hrf), res_val]

theorem mesh_integral_sub {G : Scale} {f g : Hy ℝ → G.R} {b : Hy ℝ}
    {u v : Arr (fixed ℝ) (fixed ℝ)}
    (hsf : Mesh.Supported f b) (hsg : Mesh.Supported g b)
    (hrf : Mesh.Represents b f u) (hrg : Mesh.Represents b g v) :
    Mesh.integral (fun t => f t - g t) = Mesh.integral f - Mesh.integral g := by
  have hneg_s : Mesh.Supported (fun t => (-1 : G.R) * g t) b :=
    ⟨hsg.1, fun t ht => by dsimp only; rw [hsg.2 t ht, mul_zero]⟩
  obtain ⟨j, vs, hvs⟩ := exists_pay ((tok_payload v).trans (arrTok (fixedTok ℝ Stage.first) (fixedTok ℝ Stage.first)))
  let nv : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ j.stage) (fixedTok ℝ j.stage)) (fun k x => -vs k x)
  have hnv_pay : payload nv = pay j.stage (fun k x => -vs k x) := payPack _ _
  have hnv : Mesh.Represents b (fun t => (-1 : G.R) * g t) nv := by
    intro i h1 h2
    obtain ⟨q, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick i)).trans (fixedTok ℝ j.stage))
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hnv_pay q) hts.symm)
    have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hvs.symm q) hts.symm)
    have en : (ieval nv (Mesh.tick i) : Hy ℝ) = -(ieval v (Mesh.tick i)) := by
      rw [e1, e2]; exact (hyMap_germ (fun x : ℝ => -x) _ _).symm
    change G.Tiny (ieval nv (Mesh.tick i) - ((-1 : G.R) * g (Mesh.tick i)).val)
    rw [en, show ((-1 : G.R) * g (Mesh.tick i)).val = -(g (Mesh.tick i)).val by
      change (-1 : Hy ℝ) * (g (Mesh.tick i)).val = _; ring]
    rw [show -(ieval v (Mesh.tick i) : Hy ℝ) - -(g (Mesh.tick i)).val =
      -(ieval v (Mesh.tick i) - (g (Mesh.tick i)).val) by ring]
    exact tiny_neg (hrg i h1 h2)
  have heq : (fun t => f t - g t) = fun t => f t + (-1 : G.R) * g t := funext fun t => by ring
  rw [heq, mesh_integral_add hsf hneg_s hrf hnv, mesh_integral_mul_left (-1) hsg hrg]
  ring

theorem mesh_integral_nonneg {G : Scale} {f : Hy ℝ → G.R} {b : Hy ℝ}
    {u : Arr (fixed ℝ) (fixed ℝ)} (hsf : Mesh.Supported f b) (hrf : Mesh.Represents b f u)
    (hnn : ∀ t, 0 ≤ f t) : 0 ≤ Mesh.integral f := by
  rw [mesh_integral_eq hsf hrf]
  obtain ⟨j, es, bs, he, hb⟩ := hy_pair_germ Mesh.mesh b
  obtain ⟨r, us, hu⟩ := exists_pay ((tok_payload u).trans (arrTok (fixedTok ℝ j) (fixedTok ℝ j)))
  have he' := reindexGerm he.symm r
  have hb' := reindexGerm hb.symm r
  let us_pos : Sample → ℝ → ℝ := fun k x => max (us k x) 0
  let up : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ r.stage) (fixedTok ℝ r.stage)) us_pos
  have hup_pay : payload up = pay r.stage us_pos := payPack _ _
  have hrup : Mesh.Represents b f up := by
    intro i h1 h2
    obtain ⟨q, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick i)).trans (fixedTok ℝ r.stage))
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hup_pay q) hts.symm)
    have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hu.symm q) hts.symm)
    have eup : (ieval up (Mesh.tick i) : Hy ℝ) = max (ieval u (Mesh.tick i)) 0 := by
      rw [e1, e2, show (0 : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm]
      exact (hyMap₂_germ max _ _ _).symm
    change G.Tiny (ieval up (Mesh.tick i) - (f (Mesh.tick i)).val)
    rw [eup]
    have hfnn : (0 : Hy ℝ) ≤ (f (Mesh.tick i)).val := hnn (Mesh.tick i)
    have hle : |max (ieval u (Mesh.tick i) : Hy ℝ) 0 - (f (Mesh.tick i)).val| ≤
        |(ieval u (Mesh.tick i) : Hy ℝ) - (f (Mesh.tick i)).val| := by
      rcases le_total (ieval u (Mesh.tick i) : Hy ℝ) 0 with h | h
      · rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonneg hfnn]
        rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left h]
    exact tiny_of_abs_le (hrf i h1 h2) hle
  have heqm := lineSum_eqMod_of_represents hsf hsf hrf hrup
  have hnn_ls : 0 ≤ Mesh.lineSum b up := by
    rw [lineSum_at he' hb' hup_pay,
      show (0 : Hy ℝ) = germ r.stage (fun _ => 0) from (germ_const _ _).symm]
    have hpos_ev : ∀ᶠ k in base r.stage, 0 < es (r k) := by
      have hp := mesh_pos; rw [he', show (0 : Hy ℝ) = germ r.stage (fun _ => 0) from (germ_const _ _).symm] at hp
      exact (hyPred₂_iff (· < ·)).mp hp
    apply (hyPred₂_iff (· ≤ ·)).mpr
    filter_upwards [hpos_ev] with k hpos
    exact Finset.sum_nonneg fun _ _ => mul_nonneg hpos.le (le_max_right _ _)
  rw [show res G (Mesh.lineSum b u) = res G (Mesh.lineSum b up) from
    res_of_eqMod (eqMod_trans heqm (res_approx (lineSum_mod hsf hrup)))]
  exact res_nonneg_of_mod (lineSum_mod hsf hrup) hnn_ls

theorem mesh_integral_le {G : Scale} {f g : Hy ℝ → G.R} {b : Hy ℝ}
    {u v : Arr (fixed ℝ) (fixed ℝ)}
    (hsf : Mesh.Supported f b) (hsg : Mesh.Supported g b)
    (hrf : Mesh.Represents b f u) (hrg : Mesh.Represents b g v)
    (hle : ∀ t, f t ≤ g t) : Mesh.integral f ≤ Mesh.integral g := by
  have hsub := mesh_integral_sub hsg hsf hrg hrf
  have hnn : 0 ≤ Mesh.integral (fun t => g t - f t) := by
    have hss : Mesh.Supported (fun t => g t - f t) b :=
      ⟨hsg.1, fun t ht => by dsimp only; rw [hsg.2 t ht, hsf.2 t ht, sub_zero]⟩
    obtain ⟨j, us, hu⟩ := exists_pay ((tok_payload u).trans (arrTok (fixedTok ℝ Stage.first) (fixedTok ℝ Stage.first)))
    obtain ⟨r, vs, hv⟩ := exists_pay ((tok_payload v).trans (arrTok (fixedTok ℝ j.stage) (fixedTok ℝ j.stage)))
    let w : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ r.stage) (fixedTok ℝ r.stage))
      (fun k x => vs k x - us (r k) x)
    have hw_pay : payload w = pay r.stage (fun k x => vs k x - us (r k) x) := payPack _ _
    have hrw : Mesh.Represents b (fun t => g t - f t) w := by
      intro i h1 h2
      obtain ⟨q, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick i)).trans (fixedTok ℝ r.stage))
      have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hw_pay q) hts.symm)
      have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hv.symm q) hts.symm)
      have e3 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt hu.symm r) q) hts.symm)
      have ew : (ieval w (Mesh.tick i) : Hy ℝ) = ieval v (Mesh.tick i) - ieval u (Mesh.tick i) := by
        rw [e1, e2, e3]; exact (hyMap₂_germ (· - ·) _ _ _).symm
      change G.Tiny (ieval w (Mesh.tick i) - ((g (Mesh.tick i)).val - (f (Mesh.tick i)).val))
      rw [ew, show (ieval v (Mesh.tick i) : Hy ℝ) - ieval u (Mesh.tick i) -
        ((g (Mesh.tick i)).val - (f (Mesh.tick i)).val) =
        (ieval v (Mesh.tick i) - (g (Mesh.tick i)).val) + -(ieval u (Mesh.tick i) - (f (Mesh.tick i)).val) by ring]
      exact tiny_add (hrg i h1 h2) (tiny_neg (hrf i h1 h2))
    exact mesh_integral_nonneg hss hrw (fun t => sub_nonneg.mpr (hle t))
  linarith

end MeshMore

/-! ## 2. Grain combinators and Flag lattice / cone operations -/

section GrainAndFlagOps
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}

def grainLo (s : W3.Grain G) : Hy ℝ := by
  let t := exists_pay ((tok_payload s.points).trans (finsetTok (fixedTok ℝ Stage.first)))
  exact germ t.choose.stage (fun k => if h : (t.choose_spec.choose k).Nonempty
    then (t.choose_spec.choose k).min' h else 0)

def grainHi (s : W3.Grain G) : Hy ℝ := by
  let t := exists_pay ((tok_payload s.points).trans (finsetTok (fixedTok ℝ Stage.first)))
  exact germ t.choose.stage (fun k => if h : (t.choose_spec.choose k).Nonempty
    then (t.choose_spec.choose k).max' h else 0)

theorem grainLo_mem (s : W3.Grain G) : HFinset.mem (grainLo s) s.points := by
  let t := exists_pay ((tok_payload s.points).trans (finsetTok (fixedTok ℝ Stage.first)))
  obtain ⟨x0, hx0⟩ := s.nonempty
  obtain ⟨q, xs, hx⟩ := exists_pay ((tok_payload (I := fixed ℝ) x0).trans (fixedTok ℝ t.choose.stage))
  have hmem := (memPay (x := (x0 : fixed ℝ)) hx.symm (payAt t.choose_spec.choose_spec.symm q)).mp hx0
  have hlo : grainLo s = germ q.stage (fun k => if h : (t.choose_spec.choose (q k)).Nonempty
      then (t.choose_spec.choose (q k)).min' h else 0) := reindexGerm rfl q
  rw [memPay (x := (grainLo s : fixed ℝ)) (payFixed (grainLo s) hlo) (payAt t.choose_spec.choose_spec.symm q)]
  filter_upwards [hmem] with k hk
  rw [dite_eq_left ⟨xs k, hk⟩]
  exact Finset.min'_mem _ _

theorem grainHi_mem (s : W3.Grain G) : HFinset.mem (grainHi s) s.points := by
  let t := exists_pay ((tok_payload s.points).trans (finsetTok (fixedTok ℝ Stage.first)))
  obtain ⟨x0, hx0⟩ := s.nonempty
  obtain ⟨q, xs, hx⟩ := exists_pay ((tok_payload (I := fixed ℝ) x0).trans (fixedTok ℝ t.choose.stage))
  have hmem := (memPay (x := (x0 : fixed ℝ)) hx.symm (payAt t.choose_spec.choose_spec.symm q)).mp hx0
  have hhi : grainHi s = germ q.stage (fun k => if h : (t.choose_spec.choose (q k)).Nonempty
      then (t.choose_spec.choose (q k)).max' h else 0) := reindexGerm rfl q
  rw [memPay (x := (grainHi s : fixed ℝ)) (payFixed (grainHi s) hhi) (payAt t.choose_spec.choose_spec.symm q)]
  filter_upwards [hmem] with k hk
  rw [dite_eq_left ⟨xs k, hk⟩]
  exact Finset.max'_mem _ _

theorem grainLo_le {s : W3.Grain G} {x : Hy ℝ} (hx : HFinset.mem x s.points) : grainLo s ≤ x := by
  let t := exists_pay ((tok_payload s.points).trans (finsetTok (fixedTok ℝ Stage.first)))
  obtain ⟨q, xs, hxp⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ t.choose.stage))
  have hmem := (memPay (x := (x : fixed ℝ)) hxp.symm (payAt t.choose_spec.choose_spec.symm q)).mp hx
  have hlo : grainLo s = germ q.stage (fun k => if h : (t.choose_spec.choose (q k)).Nonempty
      then (t.choose_spec.choose (q k)).min' h else 0) := reindexGerm rfl q
  rw [hlo, fixedPay (x := (x : fixed ℝ)) hxp.symm]
  exact (hyPred₂_iff (· ≤ ·)).mpr (hmem.mono fun k hk => by rw [dite_eq_left ⟨xs k, hk⟩]; exact Finset.min'_le _ _ hk)

theorem le_grainHi {s : W3.Grain G} {x : Hy ℝ} (hx : HFinset.mem x s.points) : x ≤ grainHi s := by
  let t := exists_pay ((tok_payload s.points).trans (finsetTok (fixedTok ℝ Stage.first)))
  obtain ⟨q, xs, hxp⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ t.choose.stage))
  have hmem := (memPay (x := (x : fixed ℝ)) hxp.symm (payAt t.choose_spec.choose_spec.symm q)).mp hx
  have hhi : grainHi s = germ q.stage (fun k => if h : (t.choose_spec.choose (q k)).Nonempty
      then (t.choose_spec.choose (q k)).max' h else 0) := reindexGerm rfl q
  rw [hhi, fixedPay (x := (x : fixed ℝ)) hxp.symm]
  exact (hyPred₂_iff (· ≤ ·)).mpr (hmem.mono fun k hk => by rw [dite_eq_left ⟨xs k, hk⟩]; exact Finset.le_max' _ _ hk)

def grainUnion (s r : W3.Grain G) : W3.Grain G := by
  let t1 := exists_pay ((tok_payload s.points).trans (finsetTok (fixedTok ℝ Stage.first)))
  let t2 := exists_pay ((tok_payload r.points).trans (finsetTok (fixedTok ℝ t1.choose.stage)))
  let pts : HFinset (fixed ℝ) := pack (finsetTok (fixedTok ℝ t2.choose.stage))
    (fun k => t1.choose_spec.choose (t2.choose k) ∪ t2.choose_spec.choose k)
  have hpts : payload pts = pay t2.choose.stage
      (fun k => t1.choose_spec.choose (t2.choose k) ∪ t2.choose_spec.choose k) := payPack _ _
  have hmem : ∀ x : Hy ℝ, HFinset.mem x pts ↔ HFinset.mem x s.points ∨ HFinset.mem x r.points := by
    intro x
    obtain ⟨q, xs, hx⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ t2.choose.stage))
    rw [memPay (x := (show fixed ℝ from x)) hx.symm (payAt hpts q),
      memPay (x := (show fixed ℝ from x)) hx.symm (payAt (payAt t1.choose_spec.choose_spec.symm t2.choose) q),
      memPay (x := (show fixed ℝ from x)) hx.symm (payAt t2.choose_spec.choose_spec.symm q)]
    simp only [Finset.mem_union]
    exact Ultrafilter.eventually_or (f := uf.map (trim q.stage))
  have hlight : Light G pts := by
    refine ⟨?_⟩
    have hc : hnatToReal (HFinset.card pts) ≤ hnatToReal (HFinset.card s.points) + hnatToReal (HFinset.card r.points) := by
      rw [cardPay (fixedTok ℝ t2.choose.stage) hpts,
        cardPay (fixedTok ℝ t2.choose.stage) (payAt t1.choose_spec.choose_spec.symm t2.choose),
        cardPay (fixedTok ℝ t2.choose.stage) t2.choose_spec.choose_spec.symm]
      simp only [hnatToReal, hyMap_germ]
      change _ ≤ hyMap₂ (· + ·) _ _
      rw [hyMap₂_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by
        exact_mod_cast Finset.card_union_le (t1.choose_spec.choose (t2.choose k)) (t2.choose_spec.choose k))
    have hmod := mod_add s.light.1 r.light.1
    obtain ⟨n, hn⟩ := mod_iff.mp hmod
    refine mod_iff.mpr ⟨n, le_trans ?_ hn⟩
    rw [abs_of_nonneg (real_nat_nn _)]
    exact hc.trans (le_abs_self _)
  exact ⟨pts, hlight, ⟨grainLo s, (hmem _).mpr (.inl (grainLo_mem s))⟩,
    fun {x} hx => ((hmem x).mp hx).elim s.mod r.mod⟩

theorem grained_mono {f : Hy ℝ → V.Sub} {s r : W3.Grain G} (hg : Grained f s)
    (hsub : ∀ x, HFinset.mem x s.points → HFinset.mem x r.points) : Grained f r where
  le h := hg.le fun x hx => h x (hsub x hx)
  full h := hg.full fun x hx => h x (hsub x hx)
  empty h := hg.empty fun x hx => h x (hsub x hx)

theorem flag_common_grain (X Y : Flag V) :
    ∃ s : W3.Grain G, Grained X.cut s ∧ Grained Y.cut s := by
  obtain ⟨s, hs⟩ := X.support
  obtain ⟨r, hr⟩ := Y.support
  refine ⟨grainUnion s r, ?_, ?_⟩
  · apply grained_mono hs; intro x hx
    unfold grainUnion
    dsimp only
    let t1 := exists_pay ((tok_payload s.points).trans (finsetTok (fixedTok ℝ Stage.first)))
    let t2 := exists_pay ((tok_payload r.points).trans (finsetTok (fixedTok ℝ t1.choose.stage)))
    let pts : HFinset (fixed ℝ) := pack (finsetTok (fixedTok ℝ t2.choose.stage))
      (fun k => t1.choose_spec.choose (t2.choose k) ∪ t2.choose_spec.choose k)
    have hpts : payload pts = pay t2.choose.stage
        (fun k => t1.choose_spec.choose (t2.choose k) ∪ t2.choose_spec.choose k) := payPack _ _
    obtain ⟨q, xs, hxp⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ t2.choose.stage))
    have hm := (memPay (x := (x : fixed ℝ)) hxp.symm
      (payAt (payAt t1.choose_spec.choose_spec.symm t2.choose) q)).mp hx
    exact (memPay (x := (x : fixed ℝ)) hxp.symm (payAt hpts q)).mpr
      (hm.mono fun _ h => Finset.mem_union_left _ h)
  · apply grained_mono hr; intro x hx
    unfold grainUnion
    dsimp only
    let t1 := exists_pay ((tok_payload s.points).trans (finsetTok (fixedTok ℝ Stage.first)))
    let t2 := exists_pay ((tok_payload r.points).trans (finsetTok (fixedTok ℝ t1.choose.stage)))
    let pts : HFinset (fixed ℝ) := pack (finsetTok (fixedTok ℝ t2.choose.stage))
      (fun k => t1.choose_spec.choose (t2.choose k) ∪ t2.choose_spec.choose k)
    have hpts : payload pts = pay t2.choose.stage
        (fun k => t1.choose_spec.choose (t2.choose k) ∪ t2.choose_spec.choose k) := payPack _ _
    obtain ⟨q, xs, hxp⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ t2.choose.stage))
    have hm := (memPay (x := (x : fixed ℝ)) hxp.symm
      (payAt t2.choose_spec.choose_spec.symm q)).mp hx
    exact (memPay (x := (x : fixed ℝ)) hxp.symm (payAt hpts q)).mpr
      (hm.mono fun _ h => Finset.mem_union_right _ h)

/-- Infimum of two flags (pointwise cut intersection). -/
def flagInf (X Y : Flag V) : Flag V where
  cut t := X.cut t ⊓ Y.cut t
  legal := by
    apply ErXtrClean.legal_iff.mpr
    intro Q u
    have hx := ErXtrClean.legal_iff.mp X.legal Q u
    have hy := ErXtrClean.legal_iff.mp Y.legal Q u
    have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hx hy
    have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
      ((κ.allArr _ _).legal_all _ Q)
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
      ((κ.allArr _ _).legal_all _ Q)
  support := by
    obtain ⟨s, hx, hy⟩ := flag_common_grain X Y
    exact ⟨s, fun h => inf_le_inf (hx.le h) (hy.le h),
      fun h => by rw [hx.full h, hy.full h, top_inf_eq],
      fun h => by rw [hx.empty h, hy.empty h, bot_inf_eq]⟩

/-- Supremum of two flags (pointwise cut sum). -/
def flagSup (X Y : Flag V) : Flag V where
  cut t := X.cut t ⊔ Y.cut t
  legal := by
    apply ErXtrClean.legal_iff.mpr
    intro Q u
    have hx := ErXtrClean.legal_iff.mp X.legal Q u
    have hy := ErXtrClean.legal_iff.mp Y.legal Q u
    have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hx hy
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
      ((κ.allArr _ _).legal_all _ Q)
  support := by
    obtain ⟨s, hx, hy⟩ := flag_common_grain X Y
    exact ⟨s, fun h => sup_le_sup (hx.le h) (hy.le h),
      fun h => by rw [hx.full h, hy.full h, top_sup_eq],
      fun h => by rw [hx.empty h, hy.empty h, bot_sup_eq]⟩

/-- Shift a flag by a moderate real `a`: `(flagShift X a ma).cut t = X.cut (t - a)`. -/
def flagShift (X : Flag V) (a : Hy ℝ) (ma : G.Mod a) : Flag V where
  cut t := X.cut (t - a)
  legal := by
    apply ErXtrClean.legal_iff.mpr
    intro Q u
    obtain ⟨v, hv⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y) ⟨u, rfl⟩
      (internalConst Q.obj (B := fixed ℝ) a)
    have hX := ErXtrClean.legal_iff.mp X.legal Q v
    convert hX using 1
    funext q
    rw [← congrFun hv q]
    rfl
  support := by
    obtain ⟨s, hs⟩ := X.support
    obtain ⟨t0, xs, hxs⟩ := exists_pay ((tok_payload s.points).trans (finsetTok (fixedTok ℝ Stage.first)))
    obtain ⟨r, as, has⟩ := exists_pay ((tok_payload (I := fixed ℝ) a).trans (fixedTok ℝ t0.stage))
    let pts : HFinset (fixed ℝ) := pack (finsetTok (fixedTok ℝ r.stage))
      (fun k => (xs (r k)).image (fun y => y + as k))
    have hpts : payload pts = pay r.stage (fun k => (xs (r k)).image (fun y => y + as k)) := payPack _ _
    have ha_eq : a = germ r.stage as := fixedPay (x := (a : fixed ℝ)) has.symm
    have hmem : ∀ y : Hy ℝ, HFinset.mem y pts ↔ HFinset.mem (y - a) s.points := by
      intro y
      obtain ⟨q, ys, hy⟩ := exists_pay ((tok_payload (I := fixed ℝ) y).trans (fixedTok ℝ r.stage))
      have hy_eq : y = germ q.stage ys := fixedPay (x := (y : fixed ℝ)) hy.symm
      let ya : Hy ℝ := y - a
      have hsub_eq : ya = germ q.stage (fun k => ys k - as (q k)) := by
        change y - a = _
        rw [hy_eq, reindexGerm ha_eq q]; exact hyMap₂_germ (fun x y : ℝ => x - y) _ _ _
      rw [memPay (x := (y : fixed ℝ)) hy.symm (payAt hpts q),
        memPay (x := (ya : fixed ℝ)) (payFixed ya hsub_eq)
          (payAt (payAt hxs.symm r) q)]
      constructor
      · intro h; refine h.mono fun k hk => ?_
        obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hk
        have : ys k - as (q k) = z := by linarith
        rwa [this]
      · intro h; refine h.mono fun k hk => Finset.mem_image.mpr ⟨ys k - as (q k), hk, by ring⟩
    have hlight : Light G pts := by
      refine ⟨?_⟩
      have hc : hnatToReal (HFinset.card pts) ≤ hnatToReal (HFinset.card s.points) := by
        rw [cardPay (fixedTok ℝ r.stage) hpts, cardPay (fixedTok ℝ r.stage) (payAt hxs.symm r)]
        simp only [hnatToReal, hyMap_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by
          exact_mod_cast Finset.card_image_le)
      obtain ⟨n, hn⟩ := mod_iff.mp s.light.1
      refine mod_iff.mpr ⟨n, le_trans ?_ hn⟩
      rw [abs_of_nonneg (real_nat_nn _)]; exact hc.trans (le_abs_self _)
    let g' : W3.Grain G := ⟨pts, hlight, ⟨grainLo s + a, (hmem _).mpr (by simpa using grainLo_mem s)⟩,
      fun {y} hy => by
        have hm := s.mod ((hmem y).mp hy)
        have := mod_add hm ma
        change G.Mod (y - a + a) at this; rwa [sub_add_cancel] at this⟩
    refine ⟨g', ?_, ?_, ?_⟩
    · intro t u h
      exact hs.le fun x hx ht => by
        have h1 := h (x + a) ((hmem (x + a)).mpr (by simpa using hx)) (by linarith)
        linarith
    · intro t h
      exact hs.full fun x hx => by
        have h1 := h (x + a) ((hmem (x + a)).mpr (by simpa using hx))
        linarith
    · intro t h
      exact hs.empty fun x hx => by
        have h1 := h (x + a) ((hmem (x + a)).mpr (by simpa using hx))
        linarith

/-- Scale a flag by `max a 0` (for positive `a`, `(flagScalePos X a pa ma).cut t = X.cut (t / a)`). -/
def flagScalePos (X : Flag V) (a : Hy ℝ) (pa : 0 < a) (ma : G.Mod a) : Flag V where
  cut t := X.cut (t / a)
  legal := by
    apply ErXtrClean.legal_iff.mpr
    intro Q u
    obtain ⟨v, hv⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x / y) ⟨u, rfl⟩
      (internalConst Q.obj (B := fixed ℝ) a)
    have hX := ErXtrClean.legal_iff.mp X.legal Q v
    convert hX using 1
    funext q
    rw [← congrFun hv q]
    rfl
  support := by
    obtain ⟨s, hs⟩ := X.support
    obtain ⟨d, hd⟩ := scaled_points s pa ma
    refine ⟨d, ?_, ?_, ?_⟩
    · intro t u h
      exact hs.le fun x hx ht => (div_le_iff₀ pa).mpr (h (x * a) (hd x hx) ((div_le_iff₀ pa).mp ht))
    · intro t h
      exact hs.full fun x hx => (div_le_iff₀ pa).mpr (h (x * a) (hd x hx))
    · intro t h
      exact hs.empty fun x hx => (lt_div_iff₀ pa).mpr (h (x * a) (hd x hx))

end GrainAndFlagOps

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
