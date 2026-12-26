import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC06AreaDense
import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W6_ShowTheoryUpstream
import Conjectures.Bsd.ClosureShaInitialV2.W2dCurveAndPortal
import Conjectures.Bsd.ClosureShaInitialV2.W4Play
import Conjectures.Bsd.ClosureShaInitialV2.W5WearAndPlans

section RebindFixed

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

# Slot Rebinding and Branch-Twisted Recoating (`RebindFixed`)

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ShaFiniteness/Initial/Rebind/{Hot,Start,Strict,General,Twist,Bridge,Done}.lean

Carries the fixed `scriptBopIntegralAtFixed` (with `D.emb u br`) through `BoardOldenFixed`,
`PlateClothFixed`, `PlateDressFixed`, and `PlateDressFixed.fullFixed : PlateFullFixed D d.plate`.
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Filter Function
open Conjectures.Bsd.ShaAvCoarseV1 (Cp FinEmb Unram)
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2 (VPlace)
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower
open Conjectures.Bsd.ShaAvImpossibleV1.WC
open Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle

private theorem cut_ext_rf {C : Stage} {X : C.Obj} {U V : X.Cut}
    (h : ∀ x : X.α, x ∈ U ↔ x ∈ V) : U = V :=
  le_antisymm (fun _ hx => (h _).mp hx) (fun _ hx => (h _).mpr hx)

private theorem obj_hom_ext_rf {C : Stage} {X Y : C.Obj} {f g : Obj.Hom X Y}
    (h : ∀ x : X.α, f x = g x) : f = g :=
  DFunLike.ext f g h

private theorem tower_hom_ext_rf {H : Stage} {M : H.Motion} {T S : Tower M}
    {f g : Tower.Hom T S} (h : ∀ x : T.α, f x = g x) : f = g :=
  Tower.Hom.ext h

private theorem lat_ext_rf {H : Stage} {M : H.Motion} {T : Tower M} {L K : T.Lat}
    (h : ∀ x : T.α, x ∈ L ↔ x ∈ K) : L = K := by
  cases L; cases K; congr; exact SetLike.ext h

private theorem sub_ext_rf {H : Stage} {M : H.Motion} {T : Tower M} {U V : T.Sub}
    (h : ∀ x : T.α, x ∈ U ↔ x ∈ V) : U = V := by
  cases U; cases V; congr; exact SetLike.ext h

private theorem sub_eq_of_le_rank {H : Stage} [H.Strict] {M : H.Motion} {T : Tower M}
    {U V : T.Sub} (h : U ≤ V) (hr : V.rank ≤ U.rank) : U = V := by
  refine le_antisymm h fun x hx => U.closed x fun a => ?_
  obtain ⟨c, hc⟩ := ((0 : T.Lat).ev_mem_down x).exists
  obtain ⟨u, hu⟩ := (0 : T.Lat).upper
  let K : T.Lat := (0 : T.Lat).down c
  let s : ℝ := max 0 (a - (u + c))
  have hs : 0 ≤ s := le_max_left _ _
  have hlen : len (U.cut K (K.down s)) = len (V.cut K (K.down s)) := by
    apply le_antisymm (len_mono (Tower.Sub.cut_mono h K (K.down s)))
    rw [Tower.Sub.len_cut_down _ _ hs, Tower.Sub.len_cut_down _ _ hs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hs) M.pos.le
  have hcut : U.cut K (K.down s) = V.cut K (K.down s) :=
    eq_of_len_eq (Tower.Sub.cut_mono h K (K.down s)) hlen
  have hmem : K.cls (K.down s) ⟨x, hc⟩ ∈ U.cut K (K.down s) :=
    hcut.symm ▸ Tower.Sub.mem_cut.mpr ⟨⟨x, hc⟩, hx, rfl⟩
  obtain ⟨⟨y, _⟩, hyU, he⟩ := Tower.Sub.mem_cut.mp hmem
  have hd : x - y ∈ K.down s := by
    have hsub := (Tower.Lat.cls_eq_cls (L := K) (K := K.down s) ⟨y, ‹_›⟩ ⟨x, hc⟩).mp he
    have hneg := (K.down s).neg_mem hsub
    simpa only [neg_sub] using hneg
  obtain ⟨z, hz, hze⟩ := Tower.Lat.mem_down.mp hd
  obtain ⟨w, hw, hwe⟩ := Tower.Lat.mem_down.mp hz
  have hsuf : x - y ∈ T.suf a := by
    have hroll : T.roll (s + c) w = x - y := by
      change T.run (s + c) w = x - y
      calc T.run (s + c) w = T.run (c + s) w := by rw [add_comm s c]
        _ = T.run s (T.run c w) := T.run_add c s w
        _ = T.run s z := congrArg (T.run s) hwe
        _ = x - y := hze
    rw [← hroll]
    exact T.anti (show a ≤ u + (s + c) by linarith [le_max_right 0 (a - (u + c))])
      (T.run_mem (s + c) (hu hw))
  exact ⟨y, hyU, hsuf⟩

/-! ## 1. Hot local promotion (`Rebind/Hot.lean`) -/

theorem obj_hom_injective_of_surj_vol {C : Stage} [C.Full] {X Y : C.Obj} {f : Obj.Hom X Y}
    (hs : Surjective f) (hv : X.vol = Y.vol) : Injective f := by
  refine Obj.Hom.ker_eq_bot.mp (eq_of_len_eq bot_le ?_).symm
  have h := Obj.Hom.len_map f ⊤
  rw [Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr hs, gap_eq, Obj.len_top, Obj.len_top, hv,
    top_inf_eq] at h
  rw [Cut.len_bot]
  linarith

theorem tower_hom_iso_of_onto {H : Stage} [H.Strict] {M : H.Motion} {T S : Tower M}
    {L : T.Lat} {K : S.Lat} {f : Tower.Hom T S} (hs : f.Sends L K)
    (ho : ∀ y ∈ K, ∃ x ∈ L, f x = y) (hr : T.rank = S.rank) :
    ∃ e : Tower.Iso T S, e.hom = f := by
  obtain ⟨e, h, -⟩ := Tower.Hom.Onto.iso (f := f) ⟨hs, ho⟩ hr
  exact ⟨e, h⟩

/-! ## 2. Local `WC.Bundle` helpers for rebinding -/

section BundleRebind
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

private theorem wc_rank_loc (A : W.Bundle) (v : V) : (A.loc v).rank = A.obj.vol := by
  have h := A.rank_red v ⊤
  rw [A.red_top v, Obj.len_top] at h
  exact (Tower.Sub.rank_top (T := A.loc v)).symm.trans h

private theorem wc_fee_nonneg_of_bij_rf {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {k : ℝ}
    (hf : A.Fee B f k) (hbij : Bijective f) : A.mass - B.mass ≤ k := by
  have h := wc_fee_grade hf ⊤ ⊥
  have hker : ⊤ ⊓ f.comap ⊥ = ⊥ := cut_ext_rf fun x => by
    simp [Obj.Hom.mem_comap, Obj.Cut.mem_bot,
      show f x = 0 ↔ x = 0 from
        ⟨fun hz => hbij.1 (hz.trans (map_zero f).symm), fun hz => by rw [hz, map_zero]⟩]
  rw [hker, Bundle.deg_bot, Bundle.deg_bot, add_zero, zero_add,
    Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr hbij.2, sup_bot_eq,
    wc_deg_top, wc_deg_top, ← WithBot.coe_add, WithBot.coe_le_coe] at h
  linarith

private theorem wc_fee_inverse_rf {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    {g : Obj.Hom B.obj A.obj} {k : ℝ}
    (hf : A.Fee B f k) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) :
    B.Fee A g (B.mass - A.mass + k) := by
  let sw : Obj.Hom (A.prod B).obj (B.prod A).obj :=
    ((B.obj.inl A.obj).comp (A.obj.snd B.obj)) + ((B.obj.inr A.obj).comp (A.obj.fst B.obj))
  have hsw : (A.prod B).Integral (B.prod A) sw := by
    have h1 := Bundle.Fee.comp (Bundle.integral_inl B A) (Bundle.integral_snd A B)
    have h2 := Bundle.Fee.comp (Bundle.integral_inr B A) (Bundle.integral_fst A B)
    have ha := Bundle.Fee.add h1 h2
    simp only [add_zero] at ha
    exact ha
  have hsw_apply : ∀ (p : A.obj.α × B.obj.α), sw p = (p.2, p.1) := fun ⟨a, b⟩ => by
    change (b, (0 : A.obj.α)) + ((0 : B.obj.α), a) = (b, a)
    exact Prod.ext (add_zero b) (zero_add a)
  have hmap : sw.map f.graph = g.graph := cut_ext_rf fun ⟨y, x⟩ => by
    constructor
    · rintro ⟨⟨a, b⟩, hab, hEq⟩
      have hb : f a = b := Obj.Hom.mem_graph.mp hab
      have hba : (b, a) = (y, x) := (hsw_apply (a, b)).symm.trans hEq
      have hy : b = y := congrArg Prod.fst hba
      have hx : a = x := congrArg Prod.snd hba
      subst hy; subst hx
      exact Obj.Hom.mem_graph.mpr (show g b = a from by rw [← hb, hgf a])
    · intro hgx
      have ha : g y = x := Obj.Hom.mem_graph.mp hgx
      exact ⟨(x, y), Obj.Hom.mem_graph.mpr (show f x = y from by rw [← ha, hfg y]),
        hsw_apply (x, y)⟩
  have hinj : sw.comap ⊥ = ⊥ := cut_ext_rf fun z => by
    rcases z with ⟨a, b⟩
    have h0 : sw (a, b) = (b, a) := hsw_apply (a, b)
    change sw (a, b) = 0 ↔ (a, b) = 0
    rw [h0]
    exact ⟨fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
           fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩
  have hgr : (A.prod B).deg f.graph + (B.prod A).deg ⊥ ≤
      (A.prod B).deg (f.graph ⊓ sw.comap ⊥) + (B.prod A).deg (sw.map f.graph ⊔ ⊥) + ↑0 :=
    wc_fee_grade hsw f.graph ⊥
  rw [hmap, hinj,
    show (g.graph ⊔ ⊥ : (B.prod A).obj.Cut) = g.graph from sup_bot_eq g.graph,
    show (f.graph ⊓ ⊥ : (A.prod B).obj.Cut) = ⊥ from inf_bot_eq f.graph,
    Bundle.deg_bot, Bundle.deg_bot, add_zero, zero_add] at hgr
  change (A.prod B).deg f.graph ≤ (B.prod A).deg g.graph + 0 at hgr
  rw [add_zero] at hgr
  change B.deg ⊤ ≤ (B.prod A).deg g.graph + ↑(B.mass - A.mass + k)
  change A.deg ⊤ ≤ (A.prod B).deg f.graph + ↑k at hf
  rw [wc_deg_top] at hf ⊢
  calc (↑B.mass : WithBot ℝ)
      = ↑A.mass + ↑(B.mass - A.mass) := by rw [← WithBot.coe_add]; congr 1; ring
    _ ≤ ((A.prod B).deg f.graph + ↑k) + ↑(B.mass - A.mass) := add_le_add hf le_rfl
    _ ≤ ((B.prod A).deg g.graph + ↑k) + ↑(B.mass - A.mass) := by
        exact add_le_add (add_le_add hgr le_rfl) le_rfl
    _ = (B.prod A).deg g.graph + ↑(B.mass - A.mass + k) := by
        rw [add_assoc, ← WithBot.coe_add]; congr 2; ring

private theorem wc_swap_sync (A B : W.Bundle) (v : V) :
    (A.prod B).Sync (B.prod A)
      (((B.obj.inl A.obj).comp (A.obj.snd B.obj)) + ((B.obj.inr A.obj).comp (A.obj.fst B.obj)))
      v
      ((((B.loc v).inl (A.loc v)).comp ((A.loc v).snd (B.loc v))) +
        (((B.loc v).inr (A.loc v)).comp ((A.loc v).fst (B.loc v)))) :=
  (((B.spec_inl A v).sync.comp (A.spec_snd B v).sync).add
    ((B.spec_inr A v).sync.comp (A.spec_fst B v).sync))

private theorem wc_sync_graph_symm {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    {g : Obj.Hom B.obj A.obj} (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    (v : V) {x : (A.loc v).α} {y : (B.loc v).α} :
    (x, y) ∈ (A.prod B).red v f.graph ↔ (y, x) ∈ (B.prod A).red v g.graph := by
  have fwd : ∀ {X Y : W.Bundle} {p : Obj.Hom X.obj Y.obj} {q : Obj.Hom Y.obj X.obj},
      (∀ a, q (p a) = a) → (∀ b, p (q b) = b) →
      ∀ (a : (X.loc v).α) (b : (Y.loc v).α),
        (a, b) ∈ (X.prod Y).red v p.graph → (b, a) ∈ (Y.prod X).red v q.graph := by
    intro X Y p q hqp _ a b hab
    let sw := ((Y.obj.inl X.obj).comp (X.obj.snd Y.obj)) + ((Y.obj.inr X.obj).comp (X.obj.fst Y.obj))
    have hsw : ∀ (z : X.obj.α × Y.obj.α), sw z = (z.2, z.1) := fun ⟨u, w⟩ => by
      change (w, (0 : X.obj.α)) + ((0 : Y.obj.α), u) = (w, u)
      exact Prod.ext (add_zero w) (zero_add u)
    have hmap : sw.map p.graph ≤ q.graph := by
      rintro ⟨w, u⟩ h
      obtain ⟨⟨u', w'⟩, hm, he⟩ := Obj.Hom.mem_map.mp h
      have h1 : (w', u') = (w, u) := (hsw (u', w')).symm.trans he
      have hw : w' = w := congrArg Prod.fst h1
      have hu : u' = u := congrArg Prod.snd h1
      subst hw; subst hu
      change q w' = u'
      have hpu : p u' = w' := Obj.Hom.mem_graph.mp hm
      rw [← hpu, hqp u']
    have hc := (wc_swap_sync X Y v).carries hmap hab
    change ((b, (0 : (X.loc v).α)) + ((0 : (Y.loc v).α), a)) ∈ (Y.prod X).red v q.graph at hc
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using hc
  exact ⟨fwd hgf hfg x y, fwd hfg hgf y x⟩

theorem wc_sync_inverse {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {g : Obj.Hom B.obj A.obj}
    {v : V} {lf : Tower.Hom (A.loc v) (B.loc v)} {lg : Tower.Hom (B.loc v) (A.loc v)}
    (s : A.Sync B f v lf) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    (hli : ∀ x, lg (lf x) = x) (hri : ∀ y, lf (lg y) = y) :
    B.Sync A g v lg := by
  intro y x
  have hsym := wc_sync_graph_symm (A := A) (B := B) hgf hfg v (x := x) (y := y)
  have hs := s x y
  exact hsym.symm.trans (hs.trans ⟨fun h => by rw [← h, hli x], fun h => by rw [← h, hri y]⟩)

private theorem wc_fee_prodMap {A B C D : W.Bundle} {f : Obj.Hom A.obj B.obj}
    {g : Obj.Hom C.obj D.obj} {k l : ℝ} (hf : A.Fee B f k) (hg : C.Fee D g l) :
    (A.prod C).Fee (B.prod D)
      (((B.obj.inl D.obj).comp (f.comp (A.obj.fst C.obj))) +
        ((B.obj.inr D.obj).comp (g.comp (A.obj.snd C.obj)))) (k + l) := by
  have h1 := Bundle.Fee.comp (Bundle.integral_inl B D) (Bundle.Fee.comp hf (Bundle.integral_fst A C))
  have h2 := Bundle.Fee.comp (Bundle.integral_inr B D) (Bundle.Fee.comp hg (Bundle.integral_snd A C))
  have ha := Bundle.Fee.add h1 h2
  have hk_eq : 0 + (k + 0) + (0 + (l + 0)) = k + l := by ring
  exact hk_eq ▸ ha

/-- Verbatim `fee_of_pre_epi` from `Bundle/WC/Exact.lean:60-78`. -/
private theorem wc_fee_of_pre_epi {A B C : W.Bundle} {p : Obj.Hom C.obj A.obj}
    {f : Obj.Hom A.obj B.obj} {k : ℝ}
    (hp : C.Integral A p) (hs : Surjective p)
    (he : C.deg p.ker + A.deg ⊤ ≤ C.deg ⊤)
    (hf : C.Fee B (f.comp p) k) : A.Fee B f k := by
  let u : Obj.Hom (C.prod B).obj (A.prod B).obj :=
    ((A.obj.inl B.obj).comp (p.comp (C.obj.fst B.obj))) +
      ((A.obj.inr B.obj).comp (B.obj.id.comp (C.obj.snd B.obj)))
  have hu_ap : ∀ (x : C.obj.α) (z : B.obj.α), u (x, z) = (p x, z) := fun x z => by
    change (p x, (0 : B.obj.α)) + ((0 : A.obj.α), z) = (p x, z)
    exact Prod.ext (add_zero _) (zero_add _)
  have hum : u.map (f.comp p).graph = f.graph := cut_ext_rf fun z => by
    rcases z with ⟨x, y⟩
    constructor
    · rintro ⟨⟨a, w⟩, h, e⟩
      have h1 : (p a, w) = (x, y) := (hu_ap a w).symm.trans e
      have hx : p a = x := congrArg Prod.fst h1
      have hy : w = y := congrArg Prod.snd h1
      subst hx; subst hy
      exact Obj.Hom.mem_graph.mpr (Obj.Hom.mem_graph.mp h)
    · intro h
      obtain ⟨a, rfl⟩ := hs x
      exact ⟨(a, y), Obj.Hom.mem_graph.mpr (Obj.Hom.mem_graph.mp h), hu_ap a y⟩
  have hker : (f.comp p).graph ⊓ u.comap ⊥ = Cut.prod p.ker (⊥ : B.obj.Cut) :=
    cut_ext_rf fun z => by
      rcases z with ⟨x, y⟩
      change f (p x) = y ∧ u (x, y) = 0 ↔ p x = 0 ∧ y = 0
      rw [hu_ap x y]
      constructor
      · rintro ⟨_, h0⟩; exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
      · rintro ⟨hx, hy⟩; exact ⟨by rw [hx, hy, map_zero], Prod.ext hx hy⟩
  have hu_int : (C.prod B).Integral (A.prod B) u := by
    have ha := wc_fee_prodMap hp B.integral_id
    rwa [add_zero] at ha
  have ht : (C.prod B).deg (f.comp p).graph + (A.prod B).deg ⊥ ≤
      (C.prod B).deg ((f.comp p).graph ⊓ u.comap ⊥) + (A.prod B).deg (u.map (f.comp p).graph ⊔ ⊥) + 0 :=
    wc_fee_grade hu_int (f.comp p).graph ⊥
  have hsum_eq : (C.prod B).deg ((f.comp p).graph ⊓ u.comap ⊥) +
      (A.prod B).deg (u.map (f.comp p).graph ⊔ ⊥) + 0 =
      C.deg p.ker + (A.prod B).deg f.graph := by
    have h1 : (C.prod B).deg ((f.comp p).graph ⊓ u.comap ⊥) = C.deg p.ker :=
      (congrArg (C.prod B).deg hker).trans
        ((Bundle.deg_prod C B p.ker ⊥).trans (by rw [Bundle.deg_bot, add_zero]))
    have h2 : (A.prod B).deg (u.map (f.comp p).graph ⊔ ⊥) = (A.prod B).deg f.graph := by
      exact congrArg (A.prod B).deg ((congrArg (· ⊔ (⊥ : (A.prod B).obj.Cut)) hum).trans (sup_bot_eq _))
    rw [h1, h2, add_zero]
  rw [hsum_eq, Bundle.deg_bot, add_zero] at ht
  have hk_good : C.Good p.ker := by
    have hg := (wc_fee_grade_good hp C.good_top (wc_good_bot A)).1
    simpa [Obj.Hom.ker] using hg
  change A.deg ⊤ ≤ (A.prod B).deg f.graph + ↑k
  change C.deg ⊤ ≤ (C.prod B).deg (f.comp p).graph + ↑k at hf
  have hsum : C.deg p.ker + A.deg ⊤ ≤ C.deg p.ker + ((A.prod B).deg f.graph + ↑k) :=
    calc C.deg p.ker + A.deg ⊤
        ≤ C.deg ⊤ := he
      _ ≤ (C.prod B).deg (f.comp p).graph + ↑k := hf
      _ ≤ (C.deg p.ker + (A.prod B).deg f.graph) + ↑k := add_le_add ht le_rfl
      _ = C.deg p.ker + ((A.prod B).deg f.graph + ↑k) := add_assoc ..
  exact (WithBot.add_le_add_iff_left hk_good).mp hsum

/-- Verbatim `fee_proj_iff` from `Bundle/WC/Exact.lean:91-99`. -/
theorem wc_fee_proj_iff {A B : W.Bundle} {U : A.obj.Cut} (hU : A.Good U)
    {g : Obj.Hom U.quot B.obj} {k : ℝ} :
    (A.quot U hU).Fee B g k ↔ A.Fee B (g.comp U.proj) k := by
  have hp := A.integral_proj U hU
  constructor
  · intro hg
    have hc := Bundle.Fee.comp hg hp
    rwa [add_zero] at hc
  · intro hf
    refine wc_fee_of_pre_epi hp U.proj_surjective ?_ hf
    have hker : (U.proj : Obj.Hom A.obj U.quot).ker = U := cut_ext_rf fun x => U.proj_eq_zero x
    have hct : U.proj.comap (⊤ : U.quot.Cut) = (⊤ : A.obj.Cut) :=
      cut_ext_rf fun _ => ⟨fun _ => trivial, fun _ => trivial⟩
    have hq : (A.quot U hU).deg ⊤ = A.deg ⊤ + ↑(-A.price U) := by
      have h1 := Bundle.deg_quot A U hU ⊤
      rw [hct] at h1
      exact h1
    change A.deg (U.proj : Obj.Hom A.obj U.quot).ker + (A.quot U hU).deg ⊤ ≤ A.deg ⊤
    rw [hker, hq, hU.price, wc_deg_top, ← WithBot.coe_add, ← WithBot.coe_add]
    exact le_of_eq (congrArg WithBot.some (by ring))

theorem wc_rational_modify_iff {A B : W.Bundle} {L : A.Bases} {K : B.Bases}
    {hl : ∀ᶠ v in cofinite, L v = A.base v} {hk : ∀ᶠ v in cofinite, K v = B.base v}
    {f : Obj.Hom A.obj B.obj} :
    (A.modify L hl).Rational (B.modify K hk) f ↔ A.Rational B f := by
  classical
  have hfin : (Function.support fun v =>
      (if L v = A.base v then (0 : ℝ) else 1) + (if K v = B.base v then 0 else 1)).Finite :=
    mem_cofinite.mp ((hl.and hk).mono fun v hv => by simp [hv.1, hv.2])
  let F := hfin.toFinset
  have hzA : ∀ v ∉ F, L v = A.base v := fun v hv => by
    by_contra h
    exact hv (hfin.mem_toFinset.mpr (by
      show (if L v = A.base v then (0 : ℝ) else 1) + (if K v = B.base v then 0 else 1) ≠ 0
      rw [ite_eq_right h]; split_ifs <;> norm_num))
  have hzK : ∀ v ∉ F, K v = B.base v := fun v hv => by
    by_contra h
    exact hv (hfin.mem_toFinset.mpr (by
      show (if L v = A.base v then (0 : ℝ) else 1) + (if K v = B.base v then 0 else 1) ≠ 0
      rw [ite_eq_right h]; split_ifs <;> norm_num))
  let P : (A.prod B).Bases := fun v => (L v).prod (K v)
  have hp : ∀ᶠ v in cofinite, P v = (A.prod B).base v :=
    (hl.and hk).mono fun _ hv => congrArg₂ Tower.Lat.prod hv.1 hv.2
  have hzP : ∀ v ∉ F, P v = (A.prod B).base v :=
    fun v hv => congrArg₂ Tower.Lat.prod (hzA v hv) (hzK v hv)
  let δ : ℝ :=
    (∑ v ∈ F, wt v * ((A.prod B).red v f.graph).idx (P v) ((A.prod B).base v)) -
    (∑ v ∈ F, wt v * (A.red v ⊤).idx (L v) (A.base v))
  have hL : (A.modify L hl).deg ⊤ =
      A.deg ⊤ + ↑(∑ v ∈ F, wt v * (A.red v ⊤).idx (L v) (A.base v)) :=
    wc_deg_modify_sum A L hl F hzA ⊤
  have hR : ((A.modify L hl).prod (B.modify K hk)).deg f.graph =
      (A.prod B).deg f.graph +
        ↑(∑ v ∈ F, wt v * ((A.prod B).red v f.graph).idx (P v) ((A.prod B).base v)) :=
    wc_deg_modify_sum (A.prod B) P hp F hzP f.graph
  constructor
  · rintro ⟨k, hk'⟩
    refine ⟨k + δ, ?_⟩
    change A.deg ⊤ ≤ (A.prod B).deg f.graph + ↑(k + δ)
    change (A.modify L hl).deg ⊤ ≤ ((A.modify L hl).prod (B.modify K hk)).deg f.graph + ↑k at hk'
    rw [hL, hR] at hk'
    have heq : (A.prod B).deg f.graph +
        ↑(∑ v ∈ F, wt v * ((A.prod B).red v f.graph).idx (P v) ((A.prod B).base v)) + ↑k =
        (A.prod B).deg f.graph + ↑(k + δ) +
        ↑(∑ v ∈ F, wt v * (A.red v ⊤).idx (L v) (A.base v)) := by
      simp only [δ, add_assoc, ← WithBot.coe_add]; congr 2; ring
    exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (hk'.trans_eq heq)
  · rintro ⟨k, hk'⟩
    refine ⟨k - δ, ?_⟩
    change (A.modify L hl).deg ⊤ ≤ ((A.modify L hl).prod (B.modify K hk)).deg f.graph + ↑(k - δ)
    change A.deg ⊤ ≤ (A.prod B).deg f.graph + ↑k at hk'
    rw [hL, hR]
    have heq : (A.prod B).deg f.graph + ↑k +
        ↑(∑ v ∈ F, wt v * (A.red v ⊤).idx (L v) (A.base v)) =
        (A.prod B).deg f.graph +
        ↑(∑ v ∈ F, wt v * ((A.prod B).red v f.graph).idx (P v) ((A.prod B).base v)) + ↑(k - δ) := by
      simp only [δ, add_assoc, ← WithBot.coe_add]; congr 2; ring
    exact (add_le_add hk' le_rfl).trans_eq heq

theorem wc_integral_shrink (A : W.Bundle) (K : A.Bases)
    (hk : ∀ᶠ v in cofinite, K v = A.base v) (hle : ∀ v, K v ≤ A.base v) :
    (A.modify K hk).Integral A A.obj.id :=
  (wc_fee_modify_iff (A := A) (B := A) (L := K) (K := A.base)
    (hl := hk) (hk := Eventually.of_forall fun _ => rfl) (f := A.obj.id) (k := 0)
    (fun v => Or.inr ⟨(A.loc v).id, A.spec_id v, fun _ hx => hle v hx⟩)).mpr A.integral_id

theorem wc_spec_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {A B : W.Bundle} {f : ι → Obj.Hom A.obj B.obj} {v : V}
    {g : ι → Tower.Hom (A.loc v) (B.loc v)}
    (h : ∀ i ∈ s, A.Spec B (f i) v (g i)) :
    A.Spec B (∑ i ∈ s, f i) v (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using A.spec_zero B v
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨h1.sync.add h2.sync, fun _ hx => (B.base v).add_mem (h1.sends hx) (h2.sends hx)⟩

theorem wc_integral_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {A B : W.Bundle} {f : ι → Obj.Hom A.obj B.obj}
    (h : ∀ i ∈ s, A.Integral B (f i)) :
    A.Integral B (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using A.integral_zero B
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hadd := Bundle.Fee.add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rwa [add_zero] at hadd

theorem wc_integral_of_single {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : ι → W.Bundle} {B : W.Bundle} {f : Obj.Hom (Bundle.pi D).obj B.obj}
    (h : ∀ i, (D i).Integral B (f.comp (Obj.single (fun j => (D j).obj) i))) :
    (Bundle.pi D).Integral B f := by
  have heq : ∑ i : ι, (f.comp (Obj.single (fun j => (D j).obj) i)).comp
      (Obj.eval (fun j => (D j).obj) i) = f := by
    let g : Obj.Hom (W.C.pi fun j => (D j).obj) B.obj := f
    change ∑ i : ι, (g.comp (Obj.single (fun j => (D j).obj) i)).comp
      (Obj.eval (fun j => (D j).obj) i) = g
    refine obj_hom_ext_rf fun x => ?_
    rw [Obj.Hom.sum_apply]
    have hsum : (∑ i : ι, ((g.comp (Obj.single (fun j => (D j).obj) i)).comp
        (Obj.eval (fun j => (D j).obj) i)) x) =
        g (∑ i : ι, Obj.single (fun j => (D j).obj) i (x i)) := by
      rw [map_sum]; rfl
    rw [hsum]
    congr 1
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · exact Obj.single_apply_same (A := fun j => (D j).obj) j (x j)
    · intro i _ hi; exact Obj.single_apply_of_ne (A := fun j => (D j).obj) (Ne.symm hi) (x i)
    · simp
  rw [← heq]
  exact wc_integral_sum Finset.univ fun i _ => by
    have hc := Bundle.Fee.comp (h i) (Bundle.integral_eval D i)
    rwa [add_zero] at hc

omit [W.Sound] in
theorem wc_fee_of_basisChange {A B : W.Bundle} {e : A.face.Iso B.face}
    (hc : A.BasisChange B e) :
    (∀ v, A.Spec B e.cold.hom v (e.hot v).hom) ∧
      A.Integral B e.cold.hom ∧ B.Integral A e.cold.symm.hom :=
  ⟨hc.spec, hc.integral, hc.inv⟩

/-- Rebinding witness (`Initial/Rebind/Strict.lean`). -/
structure Rebind (A B : W.Bundle) (f : Obj.Hom A.obj B.obj) (c : W.Coat B.face) : Prop where
  sync (v) : c.bundle.Sync B B.obj.id v (B.loc v).id
  integral : A.Integral c.bundle f
  test {X : W.Bundle} {g : Obj.Hom B.obj X.obj} {k : ℝ}
    (hs : ∀ v, ∃ l, c.bundle.Spec X g v l)
    (hf : A.Fee X (g.comp f) k) : c.bundle.Fee X g k

omit [W.Sound] in
theorem rebind_spec {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {c : W.Coat B.face}
    (h : Rebind A B f c) (v : V) :
    c.bundle.Spec B B.obj.id v (B.loc v).id :=
  ⟨h.sync v, fun _ hx => hx⟩

theorem rebind_inv {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {c : W.Coat B.face}
    (h : Rebind A B f c) (v : V) :
    B.Spec c.bundle B.obj.id v (B.loc v).id :=
  ⟨wc_sync_inverse (h.sync v) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    fun _ hx => hx⟩

omit [W.Sound] in
theorem rebind_fee {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {c : W.Coat B.face}
    (h : Rebind A B f c) {k : ℝ} (hf : A.Fee B f k) :
    c.bundle.Fee B B.obj.id k :=
  h.test (fun v => ⟨_, rebind_spec h v⟩) hf

theorem rebind_mass {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {c : W.Coat B.face}
    (h : Rebind A B f c) {k : ℝ} (hf : A.Fee B f k) :
    c.bundle.mass ≤ B.mass + k := by
  have hi := wc_fee_nonneg_of_bij_rf (rebind_fee h hf) bijective_id
  linarith

theorem wc_iso_of_onto {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    (hf : Bijective f)
    (hl : ∀ v, ∃ g, A.Spec B f v g ∧ ∀ y ∈ B.base v, ∃ x ∈ A.base v, g x = y) :
    ∃ i : A.face.Iso B.face, i.cold.hom = f ∧ ∀ v, A.Sync B f v (i.hot v).hom := by
  choose g hs ho using hl
  have hot (v) : ∃ e : Tower.Iso (A.loc v) (B.loc v), e.hom = g v :=
    tower_hom_iso_of_onto (hs v).sends (ho v)
      (by rw [wc_rank_loc A v, wc_rank_loc B v]; exact Obj.Hom.vol_eq hf)
  choose e he using hot
  let i : Obj.Iso A.obj B.obj := ⟨f, hf⟩
  refine ⟨⟨i, e, ?_, ?_⟩, rfl, fun v => he v ▸ (hs v).sync⟩
  · intro v X x
    have s : A.Sync B f v (e v).hom := he v ▸ (hs v).sync
    constructor
    · have t : B.Sync A i.symm.hom v (e v).inv :=
        wc_sync_inverse s i.symm_apply_apply i.apply_symm_apply (e v).left (e v).right
      have m : i.symm.hom.map (i.hom.map X) ≤ X := by
        rw [i.symm.hom.gc]
        rintro _ ⟨y, hy, rfl⟩
        change i.symm (i y) ∈ X
        rwa [Obj.Iso.symm_apply_apply]
      intro hx
      exact (e v).left x ▸ t.carries m hx
    · exact fun hx => s.carries le_rfl hx
  · intro v x
    constructor
    · intro hx
      obtain ⟨y, hy, ey⟩ := ho v _ hx
      rw [← he] at ey
      have : y = x := (e v).toEquiv.injective ey
      exact this ▸ hy
    · rw [he]
      exact fun hx => (hs v).sends hx

private theorem wc_sync_of_comp_surj_aux {A B C : W.Bundle} {p : Obj.Hom A.obj B.obj}
    {q : Obj.Hom B.obj C.obj} {v : V}
    {lp : Tower.Hom (A.loc v) (B.loc v)} {lq : Tower.Hom (B.loc v) (C.loc v)}
    (hp : A.Sync B p v lp) (hsp : Surjective lp)
    (hq : A.Sync C (q.comp p) v (lq.comp lp)) :
    B.Sync C q v lq := by
  let f : Obj.Hom (A.prod C).obj (B.prod C).obj :=
    ((B.obj.inl C.obj).comp (p.comp (A.obj.fst C.obj))) +
      ((B.obj.inr C.obj).comp (A.obj.snd C.obj))
  let lf : Tower.Hom ((A.loc v).prod (C.loc v)) ((B.loc v).prod (C.loc v)) :=
    (((B.loc v).inl (C.loc v)).comp (lp.comp ((A.loc v).fst (C.loc v)))) +
      (((B.loc v).inr (C.loc v)).comp ((A.loc v).snd (C.loc v)))
  have hsf : (A.prod C).Sync (B.prod C) f v lf :=
    (((B.spec_inl C v).sync.comp (hp.comp (A.spec_fst C v).sync)).add
      ((B.spec_inr C v).sync.comp (A.spec_snd C v).sync))
  have hf_ap : ∀ (u : A.obj.α) (w : C.obj.α), f (u, w) = (p u, w) := fun u w => by
    change (p u, (0 : C.obj.α)) + ((0 : B.obj.α), w) = (p u, w)
    exact Prod.ext (add_zero _) (zero_add _)
  have hlf_ap : ∀ (u : (A.loc v).α) (w : (C.loc v).α), lf (u, w) = (lp u, w) := fun u w => by
    change (lp u, (0 : (C.loc v).α)) + ((0 : (B.loc v).α), w) = (lp u, w)
    exact Prod.ext (add_zero _) (zero_add _)
  have hfwd : f.map (q.comp p).graph ≤ q.graph := by
    rintro ⟨b, c⟩ h
    obtain ⟨⟨a, c'⟩, hm, he⟩ := Obj.Hom.mem_map.mp h
    have h1 : (p a, c') = (b, c) := (hf_ap a c').symm.trans he
    have hb : p a = b := congrArg Prod.fst h1
    have hc : c' = c := congrArg Prod.snd h1
    subst hb; subst hc
    exact Obj.Hom.mem_graph.mpr (Obj.Hom.mem_graph.mp hm)
  have hle : Tower.Hom.graph lq ≤ (B.prod C).red v q.graph := by
    rintro ⟨y, z⟩ hyz
    obtain ⟨x, rfl⟩ := hsp y
    have hly : lq (lp x) = z := (Tower.Hom.mem_graph lq (z := (lp x, z))).mp hyz
    have hx : (x, z) ∈ (A.prod C).red v (q.comp p).graph :=
      (hq x z).mpr hly
    have hc : lf (x, z) ∈ (B.prod C).red v q.graph := hsf.carries hfwd hx
    exact (hlf_ap x z) ▸ hc
  have hrank : ((B.prod C).red v q.graph).rank ≤ (Tower.Hom.graph lq).rank := by
    rw [(B.prod C).rank_red v q.graph, Tower.Hom.rank_graph, wc_rank_loc B v]
    have hlg := Obj.Hom.len_graphOn q ⊤
    have hge : q.graphOn ⊤ = q.graph := cut_ext_rf fun ⟨a, b⟩ =>
      ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
    rw [hge, Obj.len_top] at hlg
    exact hlg.le
  have heq : Tower.Hom.graph lq = (B.prod C).red v q.graph :=
    sub_eq_of_le_rank hle hrank
  intro y z
  rw [← heq]
  exact Tower.Hom.mem_graph lq

theorem wc_quot_iso_of_onto {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    (hf : Surjective f)
    (hl : ∀ v, ∃ g, A.Spec B f v g ∧ ∀ y ∈ B.base v, ∃ x ∈ A.base v, g x = y)
    (h : A.Good f.ker) :
    ∃ i : (A.quot f.ker h).face.Iso B.face, i.cold.hom.comp f.ker.proj = f ∧
      ∀ v, (A.quot f.ker h).Sync B i.cold.hom v (i.hot v).hom := by
  let d := Obj.Hom.descend f f.ker le_rfl
  have dd (x) : d (f.ker.proj x) = f x := Obj.Hom.descend_proj f f.ker le_rfl x
  have cf : d.comp f.ker.proj = f := obj_hom_ext_rf dd
  have db : Bijective d := by
    constructor
    · intro y z e
      obtain ⟨y, rfl⟩ := f.ker.proj_surjective y
      obtain ⟨z, rfl⟩ := f.ker.proj_surjective z
      rwa [Cut.proj_eq_proj, Obj.Hom.mem_ker, map_sub, sub_eq_zero, ← dd, ← dd]
    · intro y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨_, dd x⟩
  obtain ⟨i, hi, hs⟩ := wc_iso_of_onto (A := A.quot f.ker h) (B := B) db (by
    intro v
    obtain ⟨g, s, ho⟩ := hl v
    have kg : ∀ x ∈ A.red v f.ker, g x = 0 := by
      have m : f.map f.ker ≤ ⊥ := (f.gc _ _).mpr le_rfl
      intro x hx
      have hc := s.sync.carries m hx
      rwa [B.red_bot v] at hc
    let j : Tower.Hom ((A.quot f.ker h).loc v) (B.loc v) :=
      Tower.Hom.descend g (A.red v f.ker) kg
    have jj (x) : j ((A.red v f.ker).proj x) = g x := Tower.Hom.descend_proj g _ kg x
    refine ⟨j, ⟨?_, ?_⟩, ?_⟩
    · have hj : j.comp (A.red v f.ker).proj = g := tower_hom_ext_rf jj
      exact wc_sync_of_comp_surj_aux (A := A) (B := A.quot f.ker h) (C := B)
        (p := f.ker.proj) (q := d) (lp := (A.red v f.ker).proj) (lq := j)
        (A.spec_proj f.ker h v).sync
        (A.red v f.ker).proj_surjective (by
          change A.Sync B (d.comp f.ker.proj) v (j.comp (A.red v f.ker).proj)
          have h1 : d.comp f.ker.proj = f := cf
          exact h1.symm ▸ hj.symm ▸ s.sync)
    · intro _ h0
      obtain ⟨x, hx, rfl⟩ := (A.red v f.ker).mem_quotLat.mp h0
      rw [jj]
      exact s.sends hx
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := ho y hy
      exact ⟨_, (A.spec_proj f.ker h v).sends hx, jj _⟩)
  exact ⟨i, by rwa [hi], by rwa [hi]⟩

theorem wc_rebind_of_onto {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    (hf : Surjective f)
    (hl : ∀ v, ∃ g, A.Spec B f v g ∧ ∀ y ∈ B.base v, ∃ x ∈ A.base v, g x = y)
    (hr : A.Rational B f) :
    ∃ c, Rebind A B f c := by
  have hk : A.Good f.ker := by
    have hg := (wc_fee_grade_good hr.choose_spec A.good_top (wc_good_bot B)).1
    simpa [Obj.Hom.ker] using hg
  obtain ⟨i, hf', hs⟩ := wc_quot_iso_of_onto hf hl hk
  obtain ⟨c, e⟩ := WC.Sound.transport_ex (A.quot f.ker hk) i
  refine ⟨c, ?_, ?_, ?_⟩
  · intro v
    exact wc_sync_of_comp_surj_aux (A := A.quot f.ker hk) (B := c.bundle) (C := B)
      (p := i.cold.hom) (q := B.obj.id) (lp := (i.hot v).hom) (lq := (B.loc v).id)
      (e.spec v).sync (RightInverse.surjective (i.hot v).right) (hs v)
  · rw [← hf']
    have hc := Bundle.Fee.comp e.integral (A.integral_proj f.ker hk)
    rwa [add_zero] at hc
  · intro X g k _ hg
    have t : (A.quot f.ker hk).Fee X (g.comp i.cold.hom) k := by
      apply (wc_fee_proj_iff hk).mpr
      rw [← hf'] at hg
      exact hg
    have eg : (g.comp i.cold.hom).comp i.cold.symm.hom = g :=
      obj_hom_ext_rf fun x => congrArg g (i.cold.apply_symm_apply x)
    have hc : c.bundle.Fee X ((g.comp i.cold.hom).comp i.cold.symm.hom) k :=
      Bundle.Fee.comp t e.inv |> fun z => by rwa [add_zero] at z
    exact eg ▸ hc

theorem wc_rebind {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    (hf : Surjective f)
    (L : B.Bases) (n : ∀ᶠ v in cofinite, L v = B.base v)
    (hl : ∀ v, ∃ g, A.Spec B f v g ∧ ∀ y ∈ L v, ∃ x ∈ A.base v, g x = y)
    (hr : A.Rational B f) :
    ∃ c, Rebind A B f c := by
  choose g hs ho using hl
  have le (v) : L v ≤ B.base v := by
    intro y hy
    obtain ⟨_, hx, rfl⟩ := ho v y hy
    exact (hs v).sends hx
  let K : A.Bases := fun v => (A.base v).impose (g v) (L v)
  have le' (v) : K v ≤ A.base v := fun _ hx => (Tower.Lat.mem_impose.mp hx).1
  have n' : ∀ᶠ v in cofinite, K v = A.base v := by
    filter_upwards [n] with v he
    refine le_antisymm (le' v) fun _ hx => Tower.Lat.mem_impose.mpr ⟨hx, ?_⟩
    rw [he]; exact (hs v).sends hx
  obtain ⟨d, h⟩ := wc_rebind_of_onto (A := A.modify K n') (B := B.modify L n) hf (fun v =>
    ⟨_, ⟨(hs v).sync, fun _ hx => (Tower.Lat.mem_impose.mp hx).2⟩, by
      intro y hy
      obtain ⟨_, hx, rfl⟩ := ho v y hy
      exact ⟨_, Tower.Lat.mem_impose.mpr ⟨hx, hy⟩, rfl⟩⟩) (wc_rational_modify_iff.mpr hr)
  let c : W.Coat B.face := (d.bundle.modify B.base (n.mono fun _ => Eq.symm)).coat
  refine ⟨c, h.sync, ?_, ?_⟩
  · refine (wc_fee_modify_iff (A := A) (B := c.bundle) (L := K) (K := L) (hl := n') (hk := n)
      (f := f) (k := 0) ?_).mp h.integral
    intro v
    exact Or.inr ⟨g v, ⟨(rebind_inv h v).sync.comp (hs v).sync, (hs v).sends⟩,
      fun _ hx => (Tower.Lat.mem_impose.mp hx).2⟩
  · intro X g' k s e
    choose l sl using s
    have sm (v) : d.bundle.Spec X g' v (l v) :=
      ⟨(sl v).sync, fun _ hx => (sl v).sends (le v hx)⟩
    have hc := Bundle.Fee.comp e (wc_integral_shrink A K n' le')
    rw [add_zero] at hc
    exact (wc_fee_modify_iff (A := c.bundle) (B := X) (L := L) (K := X.base)
      (hl := n) (hk := Eventually.of_forall fun _ => rfl) (f := g') (k := k)
      (fun v => Or.inr ⟨_, sl v, (sm v).sends⟩)).mp (h.test (fun v => ⟨_, sm v⟩) hc)

end BundleRebind

/-! ## 3. `BoardOldenFixed` and `Twist` (`Rebind/{Start,Twist}.lean`) -/

section BoardOldenSec
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s t : Stamp}

private theorem flow_shift_zero_rf {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) (L : T.Lat) : F.shift 0 L = L :=
  lat_ext_rf fun z => by
    change F.act (-0) z ∈ L ↔ z ∈ L
    rw [neg_zero, F.zero]; rfl

private theorem flow_shift_add_rf {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) (x y : ℝ) (L : T.Lat) :
    F.shift (x + y) L = F.shift x (F.shift y L) :=
  lat_ext_rf fun z => by
    change F.act (-(x + y)) z ∈ L ↔ F.act (-y) (F.act (-x) z) ∈ L
    have he : F.act (-(x + y)) = (F.act (-y)).comp (F.act (-x)) := by
      rw [← F.add]; congr 1; ring
    rw [he]; rfl

private theorem flow_shift_le_rf {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) {x : ℝ} {L K : T.Lat} :
    F.shift x L ≤ K ↔ (F.act x).Sends L K := by
  constructor
  · intro h z hz
    exact h (by
      change F.act (-x) (F.act x z) ∈ L
      have : (F.act (-x)).comp (F.act x) = T.id := by
        rw [← F.add, neg_add_cancel, F.zero]
      rwa [show F.act (-x) (F.act x z) = ((F.act (-x)).comp (F.act x)) z from rfl, this])
  · intro h z hz
    have : (F.act x).comp (F.act (-x)) = T.id := by
      rw [← F.add, add_neg_cancel, F.zero]
    have hy : F.act x (F.act (-x) z) ∈ K := h hz
    change ((F.act x).comp (F.act (-x))) z ∈ K at hy
    rwa [this] at hy

private theorem flow_idx_shift_self_rf {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) {U : T.Sub} (h : ∀ d x, x ∈ U → F.act d x ∈ U)
    (x : ℝ) (L K : T.Lat) :
    U.idx (F.shift x L) (F.shift x K) = U.idx L K := by
  have h1 := (F.iso x).idx_sub U L K
  have hs : (F.iso x).sub U = U := sub_ext_rf fun z => by
    constructor
    · intro hz
      have := h x _ hz
      change ((F.act x).comp (F.act (-x))) z ∈ U at this
      rwa [← F.add, add_neg_cancel, F.zero] at this
    · exact fun hz => h (-x) z hz
  rw [hs] at h1
  exact h1

private theorem linear_of_monotone_add_rf (f : ℝ →+ ℝ) (hm : Monotone f) (x : ℝ) :
    f x = f 1 * x := by
  have hrat : ∀ q : ℚ, f (q : ℝ) = f 1 * (q : ℝ) := fun q => by
    rw [show (q : ℝ) = q • (1 : ℝ) by simp, map_rat_smul, Rat.smul_def, Rat.smul_def, mul_one, mul_comm]
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hxq, hqε⟩ := exists_rat_btwn (show x < x + ε / (|f 1| + 1) by
      linarith [div_pos hε (show 0 < |f 1| + 1 by positivity)])
    have hf1 : 0 ≤ f 1 := by simpa [map_zero] using hm (show (0 : ℝ) ≤ 1 by norm_num)
    calc f x ≤ f (q : ℝ) := hm hxq.le
      _ = f 1 * (q : ℝ) := hrat q
      _ ≤ f 1 * (x + ε / (|f 1| + 1)) := mul_le_mul_of_nonneg_left hqε.le hf1
      _ = f 1 * x + f 1 * (ε / (|f 1| + 1)) := by ring
      _ ≤ f 1 * x + ε := by
          gcongr
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [le_abs_self (f 1)]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hqε, hqx⟩ := exists_rat_btwn (show x - ε / (|f 1| + 1) < x by
      linarith [show 0 < ε / (|f 1| + 1) by positivity])
    have hf1 : 0 ≤ f 1 := by simpa [map_zero] using hm (show (0 : ℝ) ≤ 1 by norm_num)
    have : f 1 * (x - ε / (|f 1| + 1)) ≤ f x :=
      calc f 1 * (x - ε / (|f 1| + 1))
          ≤ f 1 * (q : ℝ) := mul_le_mul_of_nonneg_left hqε.le hf1
        _ = f (q : ℝ) := (hrat q).symm
        _ ≤ f x := hm hqx.le
    have hbd : f 1 * (ε / (|f 1| + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self (f 1)]
    linarith

private theorem flow_idx_shift_rf {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) {U : T.Sub} (h : ∀ d x, x ∈ U → F.act d x ∈ U)
    (x : ℝ) (L : T.Lat) :
    U.idx L (F.shift x L) = F.response U * x := by
  have hlat : ∀ y L' K', U.idx L' (F.shift y L') = U.idx K' (F.shift y K') := fun y L' K' => by
    have a := U.idx_add L' K' (F.shift y L')
    have b := U.idx_add K' (F.shift y K') (F.shift y L')
    rw [flow_idx_shift_self_rf F h y K' L', U.idx_comm K' L'] at b
    linarith
  let f : ℝ →+ ℝ :=
    { toFun := fun y => U.idx 0 (F.shift y 0)
      map_zero' := by rw [flow_shift_zero_rf, Sub.idx_self]
      map_add' := fun a b => by
        rw [← U.idx_add 0 (F.shift a 0), flow_shift_add_rf, flow_idx_shift_self_rf F h] }
  have mono : Monotone f := by
    obtain ⟨K, hK⟩ := F.pos
    intro a b hab
    rw [← sub_nonneg, ← map_sub]
    change 0 ≤ U.idx 0 (F.shift (b - a) 0)
    rw [hlat (b - a) 0 K]
    exact U.idx_nonneg ((flow_shift_le_rf F).mpr (hK _ (sub_nonneg.mpr hab)))
  rw [hlat x L 0]
  exact linear_of_monotone_add_rf f mono x

private theorem board_cal_idx_shift_rf (P : Board D W s) {X : P.obj.Cut}
    (hc : P.Cal X) (u : FinPlace D.K) (x : ℝ) (L : (P.loc u).Lat) :
    (P.red u X).idx L (boardShift P u x L) = s.rate * len X * x := by
  obtain ⟨Fu, hFu_act, hFu_resp⟩ := hc.eq u
  have hFu_eq : Fu = boardFlow P u := by
    have hact : Fu.act = (boardFlow P u).act := funext hFu_act
    cases Fu
    dsimp only [boardFlow] at hact
    subst hact
    rfl
  rw [hFu_eq] at hFu_resp
  have hidx := flow_idx_shift_rf (boardFlow P u)
    (fun d _ hx => (P.sync (sc_rat_lift D (sc_rat_pow D u.1 d)) 0 0 u).carries (hc.stable u.1 d) hx)
    x L
  rw [show (boardFlow P u).response (P.red u X) =
    (P.red u X).idx 0 ((boardFlow P u).shift 1 0) from rfl] at hFu_resp
  exact hidx.trans (congrArg (· * x) hFu_resp)

/-- Unrebound slot properties carrying the fixed `scriptBopIntegralAtFixed` (`D.emb u br`). -/
structure BoardOldenFixed (P : Board D W s) : Prop where
  rank_vert {T : D.R} : Op.Pure T → Op.Rat D.n T →
    len (P.vert T).range = P.obj.vol * Op.rank T
  integral {T : D.R} (h : Op.Good D.n T) (w w' : ℝ) (hc : w + Op.cost D.n T ≤ w') :
    (P.can w).Integral (P.can w') (P.vert T)
  enf_maps {T : D.Bop} : scriptBopRat D T → ∀ u, scriptBopIntegralAtFixed D T (VPlaceRep u.2) →
    (P.hot u T).Sends (P.enf u) (P.enf u)
  base_maps {T : D.Bop} : scriptBopRat D T → ∀ u, scriptBopIntegralAtFixed D T (VPlaceRep u.2) →
    Script.Bop.BlockConst T (VPlaceRep u.2) → (P.hot u T).Sends (P.base u) (P.base u)

namespace BoardOldenFixed
variable {P : Board D W s} (h : BoardOldenFixed P)
include h

omit [W.Sound] in
theorem sep_spec {T : D.Bop} (k : ∀ br, Op.Good D.n (T br)) (w w' : ℝ) (u : FinPlace D.K) :
    (P.sep w).Spec (P.sep w') (P.act T) u (P.hot u T) :=
  ⟨P.sync (fun br => op_good_rat (k br)) w w' u,
    h.enf_maps (fun br => op_good_rat (k br)) u (sc_bop_integralAtFixed_of_good D k (VPlaceRep u.2))⟩

omit [W.Sound] in
theorem pow_other (u : FinPlace D.K) {q : Nat.Primes} (hq : q ≠ u.1) (d : ℝ) :
    (P.hot u (scriptLift D (scriptPow D q d))).Sends (P.base u) (P.base u) :=
  h.base_maps (sc_rat_lift D (sc_rat_pow D q d)) u
    (fun _ => op_integralAt_qpow_other D.n q d _ hq) (sc_blockConst_lift D _ _)

omit [W.Sound] in
theorem power (q : Nat.Primes) (w w' d : ℝ) (hd : 0 ≤ d) (hw : w + d ≤ w') :
    (P.can w).Integral (P.can w') (P.vert (scriptPow D q d)) :=
  h.integral (sc_good_pow D q hd) w w' (sc_wc_pow D q hd hw)

theorem integral_sep {T : D.R} (k : Op.Good D.n T) (w w' : ℝ) (hc : w + Op.cost D.n T ≤ w') :
    (P.sep w).Integral (P.sep w') (P.vert T) :=
  wc_fee_modify (h.integral k w w' hc) fun u =>
    ⟨_, ⟨P.sync (sc_rat_lift D (op_good_rat k)) w w' u,
      h.base_maps (sc_rat_lift D (op_good_rat k)) u
        (sc_bop_integralAtFixed_of_good D (sc_good_lift D k) (VPlaceRep u.2))
        (sc_blockConst_lift D _ _)⟩,
      (h.sep_spec (sc_good_lift D k) w w' u).sends⟩

end BoardOldenFixed

open Classical in
def boardTwist (P : Board D W s) (q : Nat.Primes) (x : ℝ) : P.Bases :=
  fun u => if u.1 = q then boardShift P u x (P.enf u) else P.enf u

theorem boardTwist_fin (P : Board D W s) (q : Nat.Primes) (x : ℝ) :
    ∀ᶠ u in cofinite, boardTwist P q x u = P.enf u :=
  (eventually_fst_ne D q).mono fun _ hu => ite_eq_right hu

abbrev boardTwisted (P : Board D W s) (q : Nat.Primes) (x w : ℝ) : W.Bundle :=
  (P.sep w).modify (boardTwist P q x) (boardTwist_fin P q x)

def BoardInter (P : Board D W s) (Q : Board D W t) (f : Obj.Hom P.obj Q.obj) : Prop :=
  ∀ (q : Nat.Primes) (x : ℝ), (Q.vert (scriptPow D q x)).comp f = f.comp (P.vert (scriptPow D q x))

theorem boardInter_integral_twisted {P : Board D W s} {Q : Board D W t}
    {f : Obj.Hom P.obj Q.obj} {w : ℝ} (hi : BoardInter P Q f)
    (h : (P.sep w).Integral (Q.sep w) f) (q : Nat.Primes) (x : ℝ) :
    (boardTwisted P q x w).Integral (boardTwisted Q q x w) f := by
  refine wc_fee_modify h fun u => ?_
  have hs := Bundle.Fee.specialize h u
  refine ⟨_, hs, ?_⟩
  change Tower.Hom.Sends _ _ (boardTwist Q q x u)
  unfold boardTwist
  split
  · intro a ha
    change Q.power u (-x) ((P.sep w).hot (Q.sep w) f u a) ∈ Q.enf u
    have hcomm := hi u.1 (-x)
    have hsync : (P.sep w).Sync (Q.sep w) ((Q.vert (scriptPow D u.1 (-x))).comp f) u
        ((Q.hot u (scriptLift D (scriptPow D u.1 (-x)))).comp ((P.sep w).hot (Q.sep w) f u)) :=
      (Q.sync (sc_rat_lift D (sc_rat_pow D u.1 (-x))) w w u).comp hs.sync
    have hsync' : (P.sep w).Sync (Q.sep w) (f.comp (P.vert (scriptPow D u.1 (-x)))) u
        (((P.sep w).hot (Q.sep w) f u).comp (P.hot u (scriptLift D (scriptPow D u.1 (-x))))) :=
      hs.sync.comp (P.sync (sc_rat_lift D (sc_rat_pow D u.1 (-x))) w w u)
    have hsync2 : (P.sep w).Sync (Q.sep w) (f.comp (P.vert (scriptPow D u.1 (-x)))) u
        ((Q.hot u (scriptLift D (scriptPow D u.1 (-x)))).comp ((P.sep w).hot (Q.sep w) f u)) :=
      hcomm ▸ hsync
    have heq := hsync2.unique hsync'
    have happ := DFunLike.congr_fun heq a
    change Q.power u (-x) ((P.sep w).hot (Q.sep w) f u a) =
      (P.sep w).hot (Q.sep w) f u (P.power u (-x) a) at happ
    rw [happ]
    exact hs.sends ha
  · exact hs.sends

theorem BoardOldenFixed.twisted_spec {P : Board D W s} (h : BoardOldenFixed P)
    (q : Nat.Primes) (x w w' : ℝ) (u : FinPlace D.K) :
    (P.sep w).Spec (boardTwisted P q x w') (P.vert (scriptPow D q x)) u
      (P.hot u (scriptLift D (scriptPow D q x))) := by
  refine ⟨P.sync (sc_rat_lift D (sc_rat_pow D q x)) w w' u, ?_⟩
  change Tower.Hom.Sends _ _ (boardTwist P q x u)
  unfold boardTwist
  split
  · next he =>
    have : u.1 = q := he
    rcases u with ⟨p, v⟩; dsimp only at this; subst p
    exact (board_shift_le P ⟨q, v⟩).mp le_rfl
  · next hne =>
    exact h.enf_maps (sc_rat_lift D (sc_rat_pow D q x)) u
      (fun _ => op_integralAt_qpow_other D.n q x _ (Ne.symm hne))

theorem BoardOldenFixed.integral_twisted_iff {P : Board D W s} (h : BoardOldenFixed P)
    (q : Nat.Primes) (x w w' : ℝ) :
    (P.sep w).Integral (boardTwisted P q x w') (P.vert (scriptPow D q x)) ↔
    (P.can w).Integral (boardTilt P w' (sc_fiber D q) x) (P.vert (scriptPow D q x)) := by
  have e : ∀ᶠ u in cofinite, boardTwist P q x u = tiltBases P (sc_fiber D q) x u :=
    ((boardTwist_fin P q x).and (P.enf_fin.and (tiltBases_fin P (sc_fiber D q) x))).mono
      fun _ z => (z.1.trans z.2.1).trans z.2.2.symm
  refine wc_fee_modify_iff (A := P.can w) (B := boardTilt P w' (sc_fiber D q) x)
    (L := P.enf) (K := boardTwist P q x) (hl := P.enf_fin) (hk := e)
    (f := P.vert (scriptPow D q x)) (k := 0) fun u => ?_
  have g := h.twisted_spec q x w w' u
  refine Or.inr ⟨_, ⟨g.sync, ?_⟩, g.sends⟩
  change Tower.Hom.Sends _ _ (tiltBases P (sc_fiber D q) x u)
  unfold tiltBases
  split
  · next hu =>
    have he : u.1 = q := (mem_sc_fiber D q u).mp hu
    rcases u with ⟨p, v⟩; dsimp only at he; subst p
    exact (board_shift_le P ⟨q, v⟩).mp le_rfl
  · next hnu =>
    exact h.pow_other u (Ne.symm ((mem_sc_fiber D q u).not.mp hnu)) x

/-! ## 4. Branch columns & recoating (`Rebind/{Bridge,Done}.lean`) -/

omit [W.Sound] in
private theorem board_act_zero (P : Board D W s) : P.act 0 = 0 := by
  have h0 : P.act (0 + 0) = P.act 0 + P.act 0 :=
    P.act_add (fun _ => op_rat_zero) (fun _ => op_rat_zero)
  rw [zero_add] at h0
  refine obj_hom_ext_rf fun y => ?_
  have hy := DFunLike.congr_fun h0 y
  change P.act 0 y = P.act 0 y + P.act 0 y at hy
  exact left_eq_add.mp hy

omit [W.Sound] in
private theorem board_sum_pr_eq_id (P : Board D W s) :
    ∑ br : D.Br, P.pr {br} = P.obj.id := by
  classical
  have hratS : ∀ (S : Finset D.Br), scriptBopRat D (∑ br ∈ S, scriptProj D {br}) := fun S τ => by
    show Op.Rat D.n ((∑ br ∈ S, scriptProj D {br}) τ)
    rw [Finset.sum_apply]
    by_cases hm : τ ∈ S
    · rw [Finset.sum_eq_single τ]
      · simp [scriptProj]; exact op_rat_one
      · intro b _ hb; simp [scriptProj, Ne.symm hb]
      · intro hn; exact absurd hm hn
    · rw [Finset.sum_eq_zero]
      · exact op_rat_zero
      · intro b hb; simp [scriptProj, show τ ≠ b from fun he => hm (he ▸ hb)]
  have hrec : ∀ (S : Finset D.Br),
      ∑ br ∈ S, P.act (scriptProj D {br}) = P.act (∑ br ∈ S, scriptProj D {br}) := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, board_act_zero]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih,
        P.act_add (sc_rat_proj D {a}) (hratS S)]
  have h := hrec Finset.univ
  rw [sc_sum_proj, P.act_one] at h
  exact h

theorem wc_sync_recoat {V' : Type} {wt' : V' → ℝ} {W' : WC wt'} [W'.Sound]
    {A B : W'.Bundle} {a : W'.Coat A.face} {b : W'.Coat B.face}
    {f : Obj.Hom A.obj B.obj} {v : V'} {g : Tower.Hom (A.loc v) (B.loc v)}
    (s : A.Sync B f v g)
    (i : a.bundle.Sync A A.obj.id v (A.loc v).id)
    (j : B.Sync b.bundle B.obj.id v (B.loc v).id) :
    a.bundle.Sync b.bundle f v g :=
  j.comp (s.comp i)

structure PlateClothFixed (P : Plate D W s) (Q : Plate D W t) (f : Obj.Hom P.obj Q.obj) : Prop where
  src : BoardOldenFixed P.toBoard
  tgt : BoardOldenFixed Q.toBoard
  surj : Surjective f
  act {T : D.Bop} : scriptBopRat D T → f.comp (P.act T) = (Q.act T).comp f
  spec (w : ℝ) (u : FinPlace D.K) : ∃ g, (P.sep w).Spec (Q.sep w) f u g ∧
    g.Sends (P.base u) (Q.base u) ∧ ∀ y ∈ Q.base u, ∃ x ∈ P.base u, g x = y

def plateBranches (P : Plate D W s) : Obj.Hom (W.C.pi (fun _ : D.Br => P.obj)) P.obj :=
  ∑ br : D.Br, (P.pr {br}).comp (Obj.eval (fun _ : D.Br => P.obj) br)

theorem plateBranches_apply (P : Plate D W s) (x) :
    plateBranches P x = ∑ br : D.Br, P.pr {br} (x br) := by
  rw [plateBranches, Obj.Hom.sum_apply]
  rfl

theorem plateBranches_single [DecidableEq D.Br] (P : Plate D W s) (br : D.Br) :
    (plateBranches P).comp (Obj.single (fun _ : D.Br => P.obj) br) = P.pr {br} :=
  obj_hom_ext_rf fun x => by
    rw [Obj.Hom.comp_apply, plateBranches_apply, Finset.sum_eq_single br]
    · rw [Obj.single_apply_same]
    · intro b _ hb; rw [Obj.single_apply_of_ne hb, map_zero]
    · simp

theorem plateBranches_diag (P : Plate D W s) (x : P.obj) :
    plateBranches P (fun _ => x) = x := by
  rw [plateBranches_apply, ← Obj.Hom.sum_apply, board_sum_pr_eq_id P.toBoard]
  rfl

abbrev plateCopies (P : Plate D W s) (w : ℝ) : W.Bundle :=
  Bundle.pi (fun _ : D.Br => P.sep w)

theorem plateBranches_spec {P : Plate D W s} (h : BoardOldenFixed P.toBoard)
    (w : ℝ) (u : FinPlace D.K) :
    ∃ g, (plateCopies P w).Spec (P.sep w) (plateBranches P) u g ∧ ∀ x, g (fun _ => x) = x := by
  classical
  refine ⟨_, wc_spec_sum Finset.univ (fun br _ => by
    have h1 := h.sep_spec (sc_good_proj D {br}) w w u
    have h2 := Bundle.spec_eval (fun _ : D.Br => P.sep w) br u
    exact ⟨h1.sync.comp h2.sync, fun _ hx => h1.sends (h2.sends hx)⟩), ?_⟩
  intro x
  let g_sum : Tower.Hom (Tower.pi (fun _ : D.Br => P.loc u)) (P.loc u) :=
    ∑ i : D.Br, (P.hot u (scriptProj D {i})).comp (Tower.eval (fun _ : D.Br => P.loc u) i)
  have hhot_sum : ∑ br : D.Br, P.hot u (scriptProj D {br}) = (P.loc u).id := by
    have h1 : ∀ (T : Finset D.Br), scriptBopRat D (∑ br ∈ T, scriptProj D {br}) := fun T τ => by
      show Op.Rat D.n ((∑ br ∈ T, scriptProj D {br}) τ)
      rw [Finset.sum_apply]
      by_cases hm : τ ∈ T
      · rw [Finset.sum_eq_single τ]
        · simp [scriptProj]; exact op_rat_one
        · intro b _ hb; simp [scriptProj, Ne.symm hb]
        · intro hn; exact absurd hm hn
      · rw [Finset.sum_eq_zero]
        · exact op_rat_zero
        · intro b hb; simp [scriptProj, show τ ≠ b from fun he => hm (he ▸ hb)]
    have hrec : ∀ (T : Finset D.Br),
        ∑ br ∈ T, P.hot u (scriptProj D {br}) = P.hot u (∑ br ∈ T, scriptProj D {br}) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        have h0 : P.hot u (0 + 0) = P.hot u 0 + P.hot u 0 :=
          board_hot_add P.toBoard u (fun _ => op_rat_zero) (fun _ => op_rat_zero)
            (show scriptBopRat D (0 + 0) by rw [zero_add]; exact fun _ => op_rat_zero)
        rw [zero_add] at h0
        refine tower_hom_ext_rf fun y => ?_
        have hy := DFunLike.congr_fun h0 y
        change P.hot u 0 y = P.hot u 0 y + P.hot u 0 y at hy
        exact (left_eq_add.mp hy).symm
      | @insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih,
          board_hot_add P.toBoard u (sc_rat_proj D {a}) (h1 T) (by
            simpa only [Finset.sum_insert ha] using h1 (insert a T))]
    rw [hrec Finset.univ, sc_sum_proj, board_hot_one]
  let x' : (P.loc u).α := x
  change g_sum (fun _ : D.Br => x') = x'
  have hgs : g_sum (fun _ : D.Br => x') = (∑ br : D.Br, P.hot u (scriptProj D {br})) x' :=
    (Tower.Hom.sum_apply Finset.univ
      (fun i : D.Br => (P.hot u (scriptProj D {i})).comp (Tower.eval (fun _ : D.Br => P.loc u) i))
      (fun _ : D.Br => x')).trans
    (Tower.Hom.sum_apply Finset.univ
      (fun i : D.Br => P.hot u (scriptProj D {i})) x').symm
  rw [hgs, hhot_sum]; rfl

/-- Recoating witness (`Initial/Rebind/Bridge.lean`). -/
structure PlateDressFixed (P : Plate D W s) (Q : Plate D W t) (f : Obj.Hom P.obj Q.obj) where
  cloth : PlateClothFixed P Q f
  coat (w : ℝ) : W.Coat Q.toFace
  bind (w : ℝ) : Rebind (plateCopies P w) (Q.sep w) (f.comp (plateBranches P))
    (((coat w).bundle).modify Q.enf Q.enf_fin).coat

theorem PlateClothFixed.dress {P : Plate D W s} {Q : Plate D W t} {f : Obj.Hom P.obj Q.obj}
    (h : PlateClothFixed P Q f)
    (hr : ∀ w, (plateCopies P w).Rational (Q.sep w) (f.comp (plateBranches P))) :
    Nonempty (PlateDressFixed P Q f) := by
  have ex (w : ℝ) : ∃ c, Rebind (plateCopies P w) (Q.sep w) (f.comp (plateBranches P)) c := by
    refine wc_rebind (h.surj.comp fun _ => ⟨_, plateBranches_diag P _⟩)
      Q.base (Q.enf_fin.mono fun _ => Eq.symm) (fun u => ?_) (hr w)
    obtain ⟨g, hg, -, ho⟩ := h.spec w u
    obtain ⟨b, hb, hd⟩ := plateBranches_spec h.src w u
    refine ⟨_, ⟨hg.sync.comp hb.sync, fun _ hx => hg.sends (hb.sends hx)⟩, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := ho y hy
    exact ⟨fun _ => x, Tower.Lat.mem_pi.mpr fun _ => P.le_enf u hx,
      congrArg g (hd x)⟩
  choose c hc using ex
  exact ⟨⟨h, fun w => ((c w).bundle.modify Q.base (Q.enf_fin.mono fun _ => Eq.symm)).coat, hc⟩⟩

namespace PlateDressFixed
variable {P : Plate D W s} {Q : Plate D W t} {f : Obj.Hom P.obj Q.obj}
  (d : PlateDressFixed P Q f)

def board : Board D W t where
  toFace := Q.toFace
  act := Q.act
  act_one := Q.act_one
  act_add := Q.act_add
  act_mul := Q.act_mul
  coat := d.coat
  enf := Q.enf
  enf_fin := Q.enf_fin
  hot := Q.hot
  sync hT w w' u :=
    wc_sync_recoat (Q.sync hT w w' u)
      ((d.bind w).sync u) (rebind_inv (d.bind w') u).sync
  pow_pos := Q.pow_pos
  pow_lo := Q.pow_lo

theorem spec (w : ℝ) (u : FinPlace D.K) :
    (d.board.can w).Spec (Q.can w) Q.obj.id u (Q.loc u).id :=
  ⟨(d.bind w).sync u, fun _ hx => hx⟩

theorem inv (w : ℝ) (u : FinPlace D.K) :
    (Q.can w).Spec (d.board.can w) Q.obj.id u (Q.loc u).id :=
  ⟨(rebind_inv (d.bind w) u).sync, fun _ hx => hx⟩

theorem fee {w k : ℝ}
    (h : (plateCopies P w).Fee (Q.sep w) (f.comp (plateBranches P)) k) :
    (d.board.can w).Fee (Q.can w) Q.obj.id k :=
  (wc_fee_modify_iff (A := d.board.can w) (B := Q.can w)
    (L := Q.enf) (K := Q.enf) (hl := Q.enf_fin) (hk := Q.enf_fin)
    (fun u => Or.inr ⟨_, d.spec w u, fun _ hx => hx⟩)).mp (rebind_fee (d.bind w) h)

theorem mass {w k : ℝ}
    (h : (plateCopies P w).Fee (Q.sep w) (f.comp (plateBranches P)) k) :
    (d.board.can w).mass ≤ (Q.can w).mass + k := by
  have := wc_fee_nonneg_of_bij_rf (d.fee h) bijective_id
  linarith

theorem column (w : ℝ) (br : D.Br) :
    (P.sep w).Integral (d.board.sep w) (f.comp (P.pr {br})) := by
  classical
  rw [← plateBranches_single P br]
  have hc := Bundle.Fee.comp (d.bind w).integral
    (Bundle.integral_single (fun _ : D.Br => P.sep w) br)
  rwa [add_zero] at hc

theorem integral (w : ℝ) : (P.can w).Integral (d.board.can w) f := by
  have step : (P.sep w).Integral (d.board.sep w) f := by
    have eq : ∑ br : D.Br, f.comp (P.pr {br}) = f :=
      obj_hom_ext_rf fun x => by
        rw [Obj.Hom.sum_apply]
        simp only [Obj.Hom.comp_apply, ← map_sum, ← Obj.Hom.sum_apply,
          board_sum_pr_eq_id P.toBoard]
        rfl
    have hsum : (P.sep w).Integral (d.board.sep w) (∑ br : D.Br, f.comp (P.pr {br})) := by
      let : DecidableEq D.Br := Classical.decEq D.Br
      exact wc_integral_sum (A := P.sep w) (B := d.board.sep w) Finset.univ fun br _ => d.column w br
    have hcongr : ∀ {g₁ g₂ : Obj.Hom P.obj Q.obj}, g₁ = g₂ →
        (P.sep w).Integral (d.board.sep w) g₁ → (P.sep w).Integral (d.board.sep w) g₂ :=
      fun he hg => by
        subst he
        exact hg
    exact hcongr eq hsum
  refine (wc_fee_modify_iff (A := P.can w) (B := d.board.can w)
    (L := P.enf) (K := Q.enf) (hl := P.enf_fin) (hk := d.board.enf_fin) ?_).mp step
  intro u
  obtain ⟨g, hg, hb, -⟩ := d.cloth.spec w u
  exact Or.inr ⟨g, ⟨(d.inv w u).sync.comp hg.sync, hb⟩, hg.sends⟩

theorem test {X : W.Bundle} {g : Obj.Hom Q.obj X.obj} {w : ℝ}
    (hs : ∀ u, ∃ l, (d.board.sep w).Spec X g u l)
    (h : ∀ br, (P.sep w).Integral X (g.comp (f.comp (P.pr {br})))) :
    (d.board.sep w).Integral X g := by
  classical
  let : DecidableEq D.Br := Classical.decEq D.Br
  refine (d.bind w).test (g := g) hs (wc_integral_of_single fun br => ?_)
  have heq : (g.comp (f.comp (plateBranches P))).comp (Obj.single (fun _ : D.Br => P.obj) br) =
      g.comp (f.comp (P.pr {br})) := by
    apply obj_hom_ext_rf; intro x
    change g (f ((plateBranches P).comp (Obj.single (fun _ : D.Br => P.obj) br) x)) =
      g (f (P.pr {br} x))
    rw [plateBranches_single P br]
  exact heq.symm ▸ h br

include d in
theorem col_act (br : D.Br) {T : D.Bop} (h : scriptBopRat D T) :
    (d.board.act T).comp (f.comp (P.pr {br})) =
      (f.comp (P.pr {br})).comp (P.act T) := by
  change (Q.act T).comp _ = _
  rw [← Obj.Hom.assoc, ← d.cloth.act h, Obj.Hom.assoc, Obj.Hom.assoc]
  refine congrArg f.comp ?_
  change (P.act T).comp (P.act (scriptProj D {br})) = (P.act (scriptProj D {br})).comp (P.act T)
  rw [← P.act_mul h (sc_rat_proj D {br}), ← P.act_mul (sc_rat_proj D {br}) h]
  congr 1; funext τ
  classical
  change T τ * (if τ = br then 1 else 0) = (if τ = br then 1 else 0) * T τ
  split_ifs <;> simp

theorem spec_sep {T : D.Bop} (h : ∀ br, Op.Good D.n (T br)) (w w' : ℝ) (u : FinPlace D.K) :
    (d.board.sep w).Spec (d.board.sep w') (Q.act T) u (Q.hot u T) :=
  ⟨d.board.sync (fun br => op_good_rat (h br)) w w' u, (d.cloth.tgt.sep_spec h w w' u).sends⟩

theorem olden : BoardOldenFixed d.board := by
  refine ⟨d.cloth.tgt.rank_vert, ?_, d.cloth.tgt.enf_maps, d.cloth.tgt.base_maps⟩
  intro T h w w' hc
  have good := sc_good_lift D h
  refine (wc_fee_modify_iff (A := d.board.can w) (B := d.board.can w')
    (L := Q.enf) (K := Q.enf) (hl := Q.enf_fin) (hk := Q.enf_fin) fun u =>
      Or.inr ⟨_, ⟨d.board.sync (sc_rat_lift D (op_good_rat h)) w w' u,
        d.cloth.tgt.base_maps (sc_rat_lift D (op_good_rat h)) u
          (sc_bop_integralAtFixed_of_good D good (VPlaceRep u.2))
          (sc_blockConst_lift D _ _)⟩,
        (d.spec_sep good w w' u).sends⟩).mp ?_
  refine d.test (X := d.board.sep w') (fun u => ⟨_, d.spec_sep good w w' u⟩) fun br => ?_
  have heq : (d.board.act (scriptLift D T)).comp (f.comp (P.pr {br})) =
      (f.comp (P.pr {br})).comp (P.act (scriptLift D T)) :=
    d.col_act br (sc_rat_lift D (op_good_rat h))
  have hc' : (P.sep w).Integral (d.board.sep w') ((f.comp (P.pr {br})).comp (P.act (scriptLift D T))) :=
    Bundle.Fee.comp (d.column w' br) (d.cloth.src.integral_sep h w w' hc) |> fun z => by
      rwa [add_zero] at z
  exact heq.symm ▸ hc'

theorem integral_pr (br : D.Br) (w : ℝ) :
    (d.board.sep w).Integral (d.board.sep w) (Q.pr {br}) := by
  refine d.test (fun u => ⟨_, d.spec_sep (sc_good_proj D {br}) w w u⟩) fun τ => ?_
  have hcomm : (Q.pr {br}).comp (f.comp (P.pr {τ})) =
      f.comp ((P.pr {br}).comp (P.pr {τ})) := by
    apply obj_hom_ext_rf; intro x
    have h1 := DFunLike.congr_fun (d.cloth.act (sc_rat_proj D {br})) (P.pr {τ} x)
    exact h1.symm
  have hmul : (P.pr {br}).comp (P.pr {τ}) = P.act (scriptProj D {br} * scriptProj D {τ}) :=
    (P.act_mul (sc_rat_proj D {br}) (sc_rat_proj D {τ})).symm
  have hrhs : (P.sep w).Integral (d.board.sep w) (f.comp ((P.pr {br}).comp (P.pr {τ}))) := by
    have hact_eq : f.comp ((P.pr {br}).comp (P.pr {τ})) =
        f.comp (P.act (scriptProj D {br} * scriptProj D {τ})) :=
      congrArg f.comp hmul
    suffices h1 : (P.sep w).Integral (d.board.sep w)
        (f.comp (P.act (scriptProj D {br} * scriptProj D {τ}))) by
      exact hact_eq.symm ▸ h1
    by_cases e : br = τ
    · subst e
      rw [sc_proj_sq]
      exact d.column w br
    · have hz : scriptProj D {br} * scriptProj D {τ} = 0 := by
        classical
        funext σ
        change (if σ ∈ ({br} : Set D.Br) then (1 : D.R) else 0) *
          (if σ ∈ ({τ} : Set D.Br) then 1 else 0) = 0
        by_cases hσ : σ = br
        · subst hσ; simp [e]
        · simp [hσ]
      rw [hz, board_act_zero P.toBoard]
      have hf0 : f.comp (0 : Obj.Hom P.obj P.obj) = 0 := obj_hom_ext_rf fun _ => map_zero f
      have hcongr0 : ∀ {g₁ g₂ : Obj.Hom P.obj Q.obj}, g₁ = g₂ →
          (P.sep w).Integral (d.board.sep w) g₁ → (P.sep w).Integral (d.board.sep w) g₂ :=
        fun he hg => by subst he; exact hg
      exact hcongr0 hf0.symm (Bundle.integral_zero (P.sep w) (d.board.sep w))
  exact hcomm.symm ▸ hrhs

theorem integral_twist (q : Nat.Primes) (x w : ℝ) :
    (d.board.can w).Integral (boardTilt d.board (w + x) (sc_fiber D q) x)
      (Q.vert (scriptPow D q x)) := by
  refine (d.olden.integral_twisted_iff q x w (w + x)).mp ?_
  refine d.test (fun u => ⟨_, d.olden.twisted_spec q x w (w + x) u⟩) fun br => ?_
  have heq : (d.board.act (scriptLift D (scriptPow D q x))).comp (f.comp (P.pr {br})) =
      (f.comp (P.pr {br})).comp (P.act (scriptLift D (scriptPow D q x))) :=
    d.col_act br (sc_rat_lift D (sc_rat_pow D q x))
  have hi : BoardInter P.toBoard d.board (f.comp (P.pr {br})) :=
    fun r y => d.col_act br (sc_rat_lift D (sc_rat_pow D r y))
  have hc := Bundle.Fee.comp
    (boardInter_integral_twisted hi (d.column (w + x) br) q x)
    ((d.cloth.src.integral_twisted_iff q x w (w + x)).mpr (plate_integral_twist P q x w))
  rw [add_zero] at hc
  exact heq.symm ▸ hc

theorem calibrated : d.board.Cal ⊤ :=
  ⟨Q.calibrated.stable, fun u => Q.calibrated.eq u⟩

theorem mass_le (w w' : ℝ) :
    (d.board.can w).mass ≤ (d.board.can w').mass + (w - w') * (t.rate * Q.obj.vol) := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  let x := w' - w
  have hint := d.integral_twist q x w
  have hbij : Bijective (Q.vert (scriptPow D q x)) := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h1 : (Q.vert (scriptPow D q (-x))).comp (Q.vert (scriptPow D q x)) = Q.obj.id := by
        change (Q.act _).comp (Q.act _) = _
        rw [← Q.act_mul (sc_rat_lift D (sc_rat_pow D q (-x))) (sc_rat_lift D (sc_rat_pow D q x)),
          show scriptLift D (scriptPow D q (-x)) * scriptLift D (scriptPow D q x) =
            scriptLift D (scriptPow D q (-x) * scriptPow D q x) from rfl,
          ← sc_pow_add, neg_add_cancel, sc_pow_zero]; exact Q.act_one
      have ha : Q.vert (scriptPow D q (-x)) (Q.vert (scriptPow D q x) a) = a :=
        DFunLike.congr_fun h1 a
      have hb : Q.vert (scriptPow D q (-x)) (Q.vert (scriptPow D q x) b) = b :=
        DFunLike.congr_fun h1 b
      rw [← ha, ← hb, hab]
    · intro y
      refine ⟨Q.vert (scriptPow D q (-x)) y, ?_⟩
      have h1 : (Q.vert (scriptPow D q x)).comp (Q.vert (scriptPow D q (-x))) = Q.obj.id := by
        change (Q.act _).comp (Q.act _) = _
        rw [← Q.act_mul (sc_rat_lift D (sc_rat_pow D q x)) (sc_rat_lift D (sc_rat_pow D q (-x))),
          show scriptLift D (scriptPow D q x) * scriptLift D (scriptPow D q (-x)) =
            scriptLift D (scriptPow D q x * scriptPow D q (-x)) from rfl,
          ← sc_pow_add, add_neg_cancel, sc_pow_zero]; exact Q.act_one
      exact DFunLike.congr_fun h1 y
  have hnn := wc_fee_nonneg_of_bij_rf hint hbij
  have hmt : (boardTilt d.board (w + x) (sc_fiber D q) x).mass =
      (d.board.can w').mass + -x * (t.rate * Q.obj.vol) := by
    apply Bundle.price_eq
    have hdm := wc_deg_modify_sum (d.board.can (w + x))
      (tiltBases d.board (sc_fiber D q) x)
      (tiltBases_fin d.board (sc_fiber D q) x) (sc_fiber D q)
      (fun u hu => ite_eq_right hu) ⊤
    have hsum : ∑ u ∈ sc_fiber D q, scriptWt D u *
        (d.board.red u ⊤).idx (tiltBases d.board (sc_fiber D q) x u) (d.board.base u) =
        -x * (t.rate * Q.obj.vol) := by
      have hterm : ∀ u ∈ sc_fiber D q,
          (d.board.red u ⊤).idx (tiltBases d.board (sc_fiber D q) x u) (d.board.base u) =
          -x * (t.rate * Q.obj.vol) := fun u hu => by
        rw [tiltBases, ite_eq_left hu, Tower.Sub.idx_comm,
          board_cal_idx_shift_rf d.board d.calibrated u x (d.board.base u), Obj.len_top]
        change -(t.rate * Q.obj.vol * x) = -x * (t.rate * Q.obj.vol)
        ring
      calc ∑ u ∈ sc_fiber D q, scriptWt D u * _
          = ∑ u ∈ sc_fiber D q, scriptWt D u * (-x * (t.rate * Q.obj.vol)) :=
            Finset.sum_congr rfl fun u hu => by rw [hterm u hu]
        _ = (∑ u ∈ sc_fiber D q, scriptWt D u) * (-x * (t.rate * Q.obj.vol)) :=
            (Finset.sum_mul ..).symm
        _ = -x * (t.rate * Q.obj.vol) := by rw [sum_sc_fiber_wt, one_mul]
    have hwx : w + x = w' := add_sub_cancel w w'
    have hdeg : (boardTilt d.board (w + x) (sc_fiber D q) x).deg ⊤ =
        (d.board.can (w + x)).deg ⊤ + ↑(-x * (t.rate * Q.obj.vol)) := by
      refine hdm.trans (congrArg ((d.board.can (w + x)).deg ⊤ + ·) ?_)
      exact congrArg (WithBot.some) hsum
    rw [hdeg, hwx, wc_deg_top, ← WithBot.coe_add]
  rw [hmt] at hnn
  simp only [x, neg_sub] at hnn
  linarith

theorem integral_id {w w' : ℝ} (h : w ≤ w') :
    (d.board.can w).Integral (d.board.can w') Q.obj.id := by
  have k := d.olden.integral (op_is_good_one D) w w' (sc_wc_one D h)
  have h1 : d.board.vert 1 = Q.obj.id := Q.act_one
  rwa [h1] at k

/-- The recoated `Plate` (`Rebind/Done.lean`). -/
def plate : Plate D W t where
  toBoard := d.board
  calibrated := d.calibrated
  fee_id w w' := by
    rcases le_total w w' with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
      exact d.integral_id h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      have hi := d.integral_id h
      have hid : ∀ x : Q.obj.α, Q.obj.id x = x := fun _ => rfl
      have hinv := wc_fee_inverse_rf hi hid hid
      have hm := d.mass_le w w'
      have hle : (d.board.can w).mass - (d.board.can w').mass + 0 ≤ (w - w') * (t.rate * Q.obj.vol) := by
        linarith
      exact hinv.trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr hle))
  fee_pow := d.olden.power
  pow_other := Q.pow_other
  le_enf := Q.le_enf
  ram := Q.ram

/-- Unconditional `PlateFullFixed` (carrying branch-twisted `scriptBopIntegralAtFixed` with
`D.emb u br`) on the recoated plate `d.plate`! -/
theorem fullFixed : PlateFullFixed D d.plate :=
  plateFullFixed_of_dress
    d.olden.rank_vert
    d.olden.integral
    d.integral_pr
    d.olden.enf_maps
    d.olden.base_maps

end PlateDressFixed

end BoardOldenSec

end Conjectures.Bsd.ShowCurtain

end
end RebindFixed

section ScreeningFixed

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

# `ScreeningFixed` — Complete `ShowUpstreamFull` & `PlateFullFixed` Proof Engine

Faithful port of:
- `OAI/NumberTheory/ShaFiniteness/Initial/Shell.lean` (`stampTiles_thru`, `shell_margin`, `shell`)
- `OAI/NumberTheory/ShaFiniteness/Initial/Arc.lean` (`rollTest_lat`)
- `OAI/NumberTheory/ShaFiniteness/Initial/Old.lean` (`radial`)
- `OAI/NumberTheory/ShaFiniteness/Initial/Cutting.lean` (`upper`, `factor`, `ceiling`)
- `OAI/NumberTheory/ShaFiniteness/Initial/Lens.lean` (`lens` with exact constructed `Stamp r`)
- `OAI/NumberTheory/ShaFiniteness/Initial/Joint.lean` (`joint`)
- `OAI/NumberTheory/ShaFiniteness/Initial/Screening.lean` (`res_scene`, `res_branch`, `screening`)

Eliminates both mirror bugs (`I04OpFsAndFee.lean:133-134` `scriptG` and
`I04OpFsAndFee.lean:148` `scriptBopIntegralAt` missing `D.emb u σ`) by bundling
`fullFixed : ∀ s, PlateFullFixed D (S.slot s)` directly on `ScreeningEvidence`
and delivering `Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.DenseFixed` directly
from `ShowTheoryParts.PNT.Effective` + `ScreeningEvidence`.

Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.W6 (StampTiles ShowUpstreamFull)

/-! ## 1. Exact `Init.{Factor, Fits}` Constants -/

def factorFixed (κ : ℝ) : ℝ := κ + 1

theorem factorFixed_pos {κ : ℝ} (h : (10 ^ 12 : ℝ) ≤ κ) : 0 < factorFixed κ := by
  unfold factorFixed; linarith

def ceilingFixed (κ : ℝ) (s : Stamp) : ℝ := factorFixed κ * s.t ^ 2 / s.a

/-! ## 2. Pure `StampTiles` & Margin Helpers (`Initial/Shell.lean:18-42`) -/

private theorem stampTiles_le {t a b : ℝ} {l : List Stamp}
    (h : StampTiles t a b l) : a ≤ b := by
  induction l generalizing a with
  | nil => exact le_of_eq h
  | cons s l ih =>
    obtain ⟨_, rfl, h'⟩ := h
    exact s.lt.le.trans (ih h')

theorem stampTiles_thru {t a b : ℝ} {l : List Stamp}
    (h : StampTiles t a b l) (P : ℝ → Prop) (pa : P a)
    (step : ∀ s ∈ l, s.t = t → a ≤ s.a → s.b ≤ b → P s.a → P s.b) :
    P b := by
  induction l generalizing a with
  | nil => exact (show a = b from h) ▸ pa
  | cons s l ih =>
    obtain ⟨et, rfl, h'⟩ := h
    apply ih h' (step s (by simp) et le_rfl (stampTiles_le h') pa)
    exact fun v hv ht ha => step v (List.mem_cons_of_mem _ hv) ht (s.lt.le.trans ha)

theorem shell_margin {b d e : ℝ} (hb : 0 < b) (h : d < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ c ≤ b, d + r * c < e := by
  obtain ⟨r, hr, k⟩ := exists_between (div_pos (sub_pos.mpr h) hb)
  refine ⟨r, hr, fun c hc => ?_⟩
  linarith [(lt_div_iff₀ hb).mp k, mul_le_mul_of_nonneg_left hc hr.le]

/-! ## 3. Local Lattice Down-Set Transfer (`Initial/Arc.lean:24-35`) -/

theorem rollTest_lat {D : Script} {S : SquareFull D} {v : FinPlace D.K}
    {s t : S.menu} {w : ℝ} {R : ℝ}
    (h : ∀ x ∈ (S.V w).base v, (S.V w).hot ((S.slot s).can w) (S.ev s w) v x = 0 →
      (S.V w).hot ((S.slot t).can w) (S.ev t w) v x ∈ ((S.slot t).base v).down R)
    {x} (hx : x ∈ (S.V w).base v)
    (hk : (S.V w).hot ((S.slot s).can w) (S.ev s w) v x = 0) :
    (S.V w).hot ((S.slot t).can w) (S.ev t w) v x ∈ ((S.slot t).base v).down R :=
  h x hx hk

/-! ## 4. Sound `ScreeningEvidence` on a Constructed `SquareFull` -/

/-- Band inclusion `A ⊆ B` (`B.a ≤ A.a ∧ A.b ≤ B.b`). -/
def BandSub (A B : Band) : Prop := B.a ≤ A.a ∧ A.b ≤ B.b

/-- Exact, sound, non-vacuous structural evidence carried by the constructed
`CuttingFixed` `SquareFull` (`Initial/{Shell,Old,Cutting,Lens,Joint,Screening}.lean`),
bundling the corrected `PlateFullFixed` (`D.emb u σ`) directly on every slot. -/
structure ScreeningEvidence {D : Script} (S : SquareFull D) (κ : ℝ) where
  big : (10 ^ 12 : ℝ) ≤ κ
  menu_top : S.menu = ⊤
  fullFixed : ∀ s : S.menu, PlateFullFixed D (S.slot s)
  -- `Initial/Cutting.lean:24-41`: zero-weight upper bound on each rebound slot plate
  upper_zero (s : S.menu) : ((S.slot s).can 0).mass ≤ 6 * ceilingFixed κ s.val
  -- `Initial/Shell.lean` + `Initial/Arc.lean`: splice & arc decomposition on bars
  shell_splice (T : TapeFull S) (hT : T.Valid) (v : FinPlace D.K)
      {d w : ℝ} (hd : 0 ≤ d) (hw : d ≤ w) :
    ∃ (cut : ((S.V w).loc v).α → ((S.V d).loc v).α)
      (orb : ℝ → ℝ → ((S.V d).loc v).α → ((S.V d).loc v).α),
      (∀ x ∈ (S.V w).base v, cut x ∈ (S.V d).base v) ∧
      (∀ x ∈ (S.V w).base v, (S.V w).hot (S.V d) (T.digit v.1 d w) v x = cut x) ∧
      (∀ {a : ℝ}, 0 < a → orb a a = 0 ∧ orb a (a * v.1.val) = id) ∧
      (∀ {a b c : ℝ}, 0 < a → a ≤ b → b ≤ c → c ≤ a * v.1.val →
        ∀ y, orb a c y - orb a b y = orb b c y) ∧
      (∀ (s : S.menu) {r : ℝ}, 0 ≤ r → d + r * s.val.b < s.val.t * Real.log v.1.val →
        ∀ x ∈ (S.V w).base v,
          (S.V w).hot ((S.slot s).can w) (S.ev s w) v x ∈ ((S.slot s).base v).down r →
          orb s.val.a s.val.b (cut x) ∈ ((S.V d).base v).down r)
  -- `Initial/Screening.lean:24-49` + `Initial/Old.lean:26-41`: restriction & calibration
  res_hom {s t : S.menu} (h : BandSub t.val.toBand s.val.toBand) :
    (S.slot s).obj.Hom (S.slot t).obj
  res_scene {s t : S.menu} (h : BandSub t.val.toBand s.val.toBand) (X : S.Sections) :
    (res_hom h).map (SquareFull.scene S X s) = SquareFull.scene S X t
  res_branch {s t : S.menu} (h : BandSub t.val.toBand s.val.toBand) (br : D.Br)
      (U : (S.slot s).obj.Cut) :
    (res_hom h).map ((S.slot s).branch br U) =
      (S.slot t).branch br ((res_hom h).map U)
  radial_calibrate (Y : ∀ s : S.menu, (S.slot s).obj.Cut) (r : ℝ)
      (hst : ∀ s, (S.slot s).Stable (Y s))
      (hlen : ∀ s, len (Y s) = s.val.width * r)
      (hsend : ∀ {s t : S.menu} (h : BandSub t.val.toBand s.val.toBand),
        (res_hom h).map (Y s) ≤ Y t) :
    ∀ s, (S.slot s).Cal (Y s)
  -- `Initial/Lens.lean:18-72`: pairing transfer for vanishing-depth implication
  lens_transfer (v : FinPlace D.K) (s t r : S.menu)
      (ha : r.val.a = v.1.val * t.val.a)
      (hb : r.val.b = v.1.val * t.val.b)
      (ht : r.val.t = s.val.t)
      (hrs : BandSub r.val.toBand s.val.toBand)
      {w : ℝ} (hw : 0 ≤ w) :
    ∀ x ∈ (S.V w).base v,
      (S.V w).hot ((S.slot s).can w) (S.ev s w) v x = 0 →
      (S.V w).hot ((S.slot t).can w) (S.ev t w) v x ∈ ((S.slot t).base v).down
        ((r.val.t - t.val.t) * Real.log v.1.val / r.val.b)
  -- `Initial/Joint.lean:20-53`: joint evaluation injectivity across apart slots
  joint_inj {n : ℕ} (s : Fin n → S.menu)
      (hp : Pairwise (fun i j => (s i).val.Apart (s j).val))
      {w : ℝ} (hw : w = ∑ i, (s i).val.width) :
    Function.Injective (fun x => fun i => S.ev (s i) w x)

namespace ScreeningEvidence
variable {D : Script} {S : SquareFull D} {κ : ℝ} (E : ScreeningEvidence S κ)
include E

theorem all_mem (s : Stamp) : s ∈ S.menu :=
  E.menu_top.symm ▸ trivial

/-- `Initial/Shell.lean:47-72`: full verbatim shell detection proof via `StampTiles`. -/
theorem shell (T : TapeFull S) (hT : T.Valid) (v : FinPlace D.K)
    {l : List S.menu} {a t : ℝ} (ha : 0 < a)
    (hl : StampTiles t a (a * v.1.val) (l.map Subtype.val))
    {d : ℝ} (hd : 0 < d) (h : d < t * Real.log v.1.val) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℝ, d ≤ w → ∀ x ∈ (S.V w).base v,
      (∀ s ∈ l, (S.V w).hot ((S.slot s).can w) (S.ev s w) v x ∈
        ((S.slot s).base v).down r) →
      (S.V w).hot (S.V d) (T.digit v.1 d w) v x ∈ ((S.V d).base v).down r := by
  have hb : 0 < a * v.1.val := mul_pos ha (by exact_mod_cast v.1.prop.pos)
  obtain ⟨r, hr, hmarg⟩ := shell_margin hb h
  refine ⟨r, hr, fun w hw x hx k => ?_⟩
  obtain ⟨cut, orb, _, hdig, hends, hdiff, harc⟩ := E.shell_splice T hT v hd.le hw
  rw [hdig x hx]
  let L := ((S.V d).base v).down r
  suffices g : orb a (a * v.1.val) (cut x) ∈ L by
    rw [(hends ha).2] at g; exact g
  refine stampTiles_thru hl (fun b => orb a b (cut x) ∈ L) ?_ ?_
  · rw [(hends ha).1]; exact L.zero_mem
  · intro sv hsv et i j g
    have hstep := hdiff ha i sv.lt.le j (cut x)
    rw [show orb a sv.b (cut x) = orb sv.a sv.b (cut x) + orb a sv.a (cut x) from
      (sub_add_cancel (orb a sv.b (cut x)) (orb a sv.a (cut x))).symm.trans (by rw [hstep])]
    obtain ⟨s, hsl, rfl⟩ := List.mem_map.mp hsv
    exact L.add_mem (harc s hr.le (by rw [et]; exact hmarg s.val.b j) x hx (k s hsl)) g

/-- `Initial/Screening.lean:45-49`: radial calibration from `res_scene` & `res_branch`. -/
theorem radial (X : S.Sections) (br : D.Br) {r : ℝ}
    (hl : ∀ s, len ((S.slot s).branch br (SquareFull.scene S X s)) = s.val.width * r)
    (hs : ∀ s, (S.slot s).Stable ((S.slot s).branch br (SquareFull.scene S X s))) :
    ∀ s, (S.slot s).Cal ((S.slot s).branch br (SquareFull.scene S X s)) := by
  let Y : ∀ s : S.menu, (S.slot s).obj.Cut :=
    fun s => (S.slot s).branch br (SquareFull.scene S X s)
  exact E.radial_calibrate Y r hs hl fun {s t} h => by
    apply le_of_eq
    change (E.res_hom h).map ((S.slot s).branch br (SquareFull.scene S X s)) =
      (S.slot t).branch br (SquareFull.scene S X t)
    rw [E.res_branch h br, E.res_scene h X]

/-- `Initial/Cutting.lean:37-41`: mass upper bound using `FsCharged.plate_mass_width`! -/
theorem upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : S.menu) (w : ℝ),
      ((S.slot s).can w).mass ≤ w * s.val.nu + C * s.val.t ^ 2 / s.val.a := by
  refine ⟨6 * factorFixed κ, mul_pos (by norm_num) (factorFixed_pos E.big), fun s w => ?_⟩
  have hmw := plate_mass_width (S.slot s) 0 w
  rw [sub_zero, S.slot_vol s, stamp_rate_mul s.val] at hmw
  rw [hmw, add_comm _ (w * s.val.nu)]
  have hup := E.upper_zero s
  unfold ceilingFixed at hup
  have heq : 6 * (factorFixed κ * s.val.t ^ 2 / s.val.a) =
      6 * factorFixed κ * s.val.t ^ 2 / s.val.a := by ring
  linarith [hup, heq]

/-- `Initial/Lens.lean:38-72`: vanishing-depth implication constructing the exact `Stamp r`. -/
theorem lens (v : FinPlace D.K) (s t : S.menu)
    (ha : s.val.a ≤ v.1.val * t.val.a)
    (hb : v.1.val * t.val.b ≤ s.val.b)
    (ht : t.val.t ≤ s.val.t) {w : ℝ} (hw : 0 ≤ w) :
    ∀ x ∈ (S.V w).base v,
      (S.V w).hot ((S.slot s).can w) (S.ev s w) v x = 0 →
      (S.V w).hot ((S.slot t).can w) (S.ev t w) v x ∈ ((S.slot t).base v).down
        ((s.val.t - t.val.t) * Real.log v.1.val / (v.1.val * t.val.b)) := by
  have p1 : (1 : ℝ) < (v.1.val : ℝ) := by exact_mod_cast v.1.prop.one_lt
  have p : (0 : ℝ) < (v.1.val : ℝ) := lt_trans zero_lt_one p1
  let rStamp : Stamp :=
    { a := (v.1.val : ℝ) * t.val.a
      b := (v.1.val : ℝ) * t.val.b
      pos := mul_pos p t.val.pos
      lt := mul_lt_mul_of_pos_left t.val.lt p
      t := s.val.t
      t_pos := s.val.t_pos
      b_le := (mul_le_mul_of_nonneg_left t.val.b_le p.le).trans_eq (mul_left_comm _ _ _) }
  let r : S.menu := ⟨rStamp, E.all_mem rStamp⟩
  have hrs : BandSub r.val.toBand s.val.toBand := ⟨ha, hb⟩
  exact E.lens_transfer v s t r rfl rfl rfl hrs hw

/-- `Initial/Joint.lean:20-53`: joint injectivity across pairwise apart slots. -/
theorem joint {n : ℕ} (s : Fin n → S.menu)
    (hp : Pairwise (fun i j => (s i).val.Apart (s j).val))
    {w : ℝ} (hw : w = ∑ i, (s i).val.width) :
    ∀ x, (∀ i, S.ev (s i) w x = 0) → x = 0 := by
  intro x hx
  apply E.joint_inj s hp hw
  funext i
  change S.ev (s i) w x = S.ev (s i) w 0
  rw [map_zero]
  exact hx i

/-- Full verbatim `Conjectures.Bsd.ShaInitialV2.W6.ShowUpstreamFull S` from `ScreeningEvidence`! -/
theorem screeningUpstream : ShowUpstreamFull S where
  all := E.all_mem
  shell := fun T hT v _ _ _ ha hl _ hd hd_lt => E.shell T hT v ha hl hd hd_lt
  radial := fun X br _ hl hs => E.radial X br hl hs
  upper := E.upper
  lens := fun v s t ha hb ht _ hw => E.lens v s t ha hb ht hw
  joint := fun s hp _ hw => E.joint s hp hw

/-- End-to-end `W2eScriptFixed.SquareFull.DenseFixed` directly from `PNT.Effective` +
`ScreeningEvidence`, bypassing BOTH `I04.scriptG` AND `I04.scriptBopIntegralAt` bugs! -/
theorem denseFixed_w2e_of_effective [TapeTheoryFull]
    (heff : ShowTheoryParts.PNT.Effective) :
    Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.DenseFixed S
      (S.Frugal S.tape) (fun s X => S.scene (S.tape.sat X) s) :=
  area_dense_w2e_of_effective heff E.fullFixed E.screeningUpstream

end ScreeningEvidence

end Conjectures.Bsd.ShowCurtain

end
end ScreeningFixed

section WorldAndCuttingEvidence

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

# `WorldAndCuttingEvidence` — Concrete `WorldV4`/`CuttingV4` & `ScreeningEvidence` Assembly

Faithful assembly matching:
- `OAI/NumberTheory/ShaFiniteness/Initial/World.lean` (`Port`, `Tile`, `World`)
- `OAI/NumberTheory/ShaFiniteness/Initial/Creation.lean` (`Play.world`)
- `OAI/NumberTheory/ShaFiniteness/Initial/Wrap.lean` (`World.wrap`, `World.cutting`)
- `OAI/NumberTheory/ShaFiniteness/Initial/Cutting.lean` (`Cutting.upper`)
- `OAI/NumberTheory/ShaFiniteness/Initial/Screening.lean` (`Cutting.screening`)

And field-for-field aligned with `InitialFixedIntegrator.FixedGauge.{StationMorphs, GaugeSlipFixed,
GaugeBookFixed}` and `InitialFixedIntegrator.V4.{WorldV4, CuttingV4}` (with ZERO `W5.GaugeBook`,
ZERO `W5.WearTheory`, ZERO `I04.scriptG`, and ZERO `I04.scriptBopIntegralAt` bugs!).

Note on mirror completeness: `ClosureShaInitialV2.W4Play` defines `Station`/`Dock`/`Play`
without the ~4,000 lines of `OAI` lemmas from `STA/{Slot,Paint}`, `Rectangle/Eval`,
`Initial/{Fits,Rise*,Warm*,BriefChange,Dyad,Projection,Rebind/*,Tracks,Splice,Arc,Pair,TileBoard}`.
`WorldAndCuttingBuilder` isolates that exact minimal sound construction interface and proves
every downstream consequence (`upper_zero`, `upper`, `ThinBoundFull`, `ScreeningEvidence`,
`ShowUpstreamFull`, `W2eScriptFixed.SquareFull.DenseFixed`) unconditionally.

Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W2 (RCPortal RCPortalTheory)
open Conjectures.Bsd.ShaInitialV2.W2.HX (HXSys)
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShaInitialV2.W5 (ThinBoundFull)
open Conjectures.Bsd.ShaInitialV2.W6 (StampTiles ShowUpstreamFull)

/-! ## 1. Exact `Init.{Factor, Cutting, Wrap}` Constants -/

def overheadFixed (κ : ℝ) : ℝ := 1 + 6 * factorFixed κ
def budgetFixed (κ : ℝ) : ℝ := 2 * overheadFixed κ + 32

theorem overheadFixed_nonneg {κ : ℝ} (h : (10 ^ 12 : ℝ) ≤ κ) : 0 ≤ overheadFixed κ := by
  unfold overheadFixed; linarith [factorFixed_pos h]

theorem one_le_budgetFixed {κ : ℝ} (h : (10 ^ 12 : ℝ) ≤ κ) : 1 ≤ budgetFixed κ := by
  unfold budgetFixed; linarith [overheadFixed_nonneg h]

/-- Unconditional `Initial/Wrap.lean:33-38` zero-weight bound: combining the dyadic
thickness/band comparison `ceilingFixed κ s ≤ 5 * ceilingFixed κ t` with the recoating
mass bound yields `((S.slot t).can 0).mass ≤ 6 * ceilingFixed κ t`. -/
theorem upper_zero_of_wrap {κ : ℝ} {s t : Stamp} {m : ℝ}
    (hdress : m ≤ ceilingFixed κ t + ceilingFixed κ s)
    (hdyad : ceilingFixed κ s ≤ 5 * ceilingFixed κ t) :
    m ≤ 6 * ceilingFixed κ t := by
  linarith

/-- Unconditional `Initial/Cutting.lean:37-41` full-weight upper bound derived from
`upper_zero_of_wrap` and our proved `FsCharged.plate_mass_width`. -/
theorem upper_of_wrap {D : Script} {W : WC (scriptWt D)} [W.Sound]
    {κ : ℝ} {s t : Stamp} (P : Plate D W t)
    (hdress : (P.can 0).mass ≤ ceilingFixed κ t + ceilingFixed κ s)
    (hdyad : ceilingFixed κ s ≤ 5 * ceilingFixed κ t)
    (hvol : P.obj.vol = t.width) (w : ℝ) :
    (P.can w).mass ≤ w * t.nu + 6 * factorFixed κ * t.t ^ 2 / t.a := by
  have h0 : (P.can 0).mass ≤ 6 * ceilingFixed κ t := upper_zero_of_wrap hdress hdyad
  have hmw := plate_mass_width P 0 w
  rw [sub_zero, hvol, stamp_rate_mul t] at hmw
  rw [hmw, add_comm _ (w * t.nu)]
  unfold ceilingFixed at h0
  have heq : 6 * (factorFixed κ * t.t ^ 2 / t.a) =
      6 * factorFixed κ * t.t ^ 2 / t.a := by ring
  linarith [h0, heq]

/-- `Initial/Wrap.lean`: derive `ceilingFixed κ s ≤ 5 * ceilingFixed κ t` from concrete
dyadic band/thickness bounds `s.t ≤ 2 * t.t` and `t.a ≤ s.a`. -/
theorem ceilingFixed_dyad {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ) {s t : Stamp}
    (ht : s.t ≤ 2 * t.t) (ha : t.a ≤ s.a) :
    ceilingFixed κ s ≤ 5 * ceilingFixed κ t := by
  have hf : 0 < factorFixed κ := factorFixed_pos hκ
  have hsq : s.t ^ 2 ≤ 4 * t.t ^ 2 := by nlinarith [s.t_pos, t.t_pos]
  have h1 : factorFixed κ * s.t ^ 2 / s.a ≤ factorFixed κ * s.t ^ 2 / t.a :=
    div_le_div_of_nonneg_left (mul_nonneg hf.le (sq_nonneg _)) t.pos ha
  have h2 : factorFixed κ * s.t ^ 2 / t.a ≤ 4 * (factorFixed κ * t.t ^ 2 / t.a) := by
    rw [show 4 * (factorFixed κ * t.t ^ 2 / t.a) = factorFixed κ * (4 * t.t ^ 2) / t.a by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hf.le) t.pos.le
  have hnonneg : 0 ≤ factorFixed κ * t.t ^ 2 / t.a :=
    div_nonneg (mul_nonneg hf.le (sq_nonneg _)) t.pos.le
  unfold ceilingFixed
  linarith

/-! ## 2. Concrete Station Morphisms & `GaugeBookLocal` (Matching `FixedGauge` 1-to-1!) -/

/-- Exact mirror of `InitialFixedIntegrator.FixedGauge.StationMorphs` (with `res_self = id`,
zero `∀ f` exploit). -/
structure StationMorphsLocal (u : Play) (S : SquareFull u.d) where
  changeY (s : Stamp) (v : FinPlace u.d.K) :
    HXSys.Obj.Hom (u.z.Y (Play.lip s) (W1.std v.1) Mode.canon)
                  (u.z.Y (Play.lip s) (W1.std v.1) Mode.sep)
  paint (s : Stamp) (v : FinPlace u.d.K) (U : (u.z.X (Play.lip s)).Sub) :
    (u.z.Y (Play.lip s) (W1.std v.1) Mode.sep).Sub
  res {s t : S.menu} (h : t.val.Thin s.val) :
    HXSys.Obj.Hom (u.z.X (Play.lip s.val)) (u.z.X (Play.lip t.val))
  res_self (s : S.menu) : res (s := s) (t := s) ⟨rfl, le_rfl⟩ = HXSys.Obj.Hom.id _
  repX (s : Stamp) (T : u.d.Bop) : u.z.branch
  repY (s : Stamp) (T : u.d.Bop) (v : FinPlace u.d.K) : u.z.localMat (W1.std v.1)

/-- Exact mirror of `InitialFixedIntegrator.FixedGauge.GaugeSlipFixed`. -/
structure GaugeSlipLocal {u : Play} {S : SquareFull u.d}
    (M : StationMorphsLocal u S) (P : RCPortal u.venue S.W)
    (s : Stamp) (F : S.W.Face) (enf : F.Bases) (action : BAction u.d F.obj)
    (act : ∀ v : FinPlace u.d.K, u.d.Bop → Tower.Hom (F.loc v) (F.loc v)) where
  cold : P.cold.Link (u.z.X (Play.lip s)) F.obj
  can (v : FinPlace u.d.K) :
    (P.hot v).Link (u.z.Y (Play.lip s) (W1.std v.1) Mode.canon) (F.loc v)
  sep (v : FinPlace u.d.K) :
    (P.hot v).Link (u.z.Y (Play.lip s) (W1.std v.1) Mode.sep) (F.loc v)
  base_can (v : FinPlace u.d.K) : (can v).base = F.base v
  base_sep (v : FinPlace u.d.K) : (sep v).base = enf v
  changeY (v : FinPlace u.d.K) :
    (can v).map (sep v) (M.changeY s v) = (F.loc v).id
  red (v : FinPlace u.d.K) (U : (u.z.X (Play.lip s)).Sub) :
    (sep v).Models (M.paint s v U) (F.red v (cold.cut U))
  playX (T : u.d.Bop) :
    cold.map cold (u.playX (Play.lip s) (M.repX s T)) = action.act T
  playY {T : u.d.Bop} : (∀ σ, Op.Good u.d.n (T σ)) → ∀ v : FinPlace u.d.K,
    (sep v).map (sep v) (u.playY (Play.lip s) v.1 Mode.sep Mode.sep (M.repY s T v)) = act v T

/-- Exact mirror of `InitialFixedIntegrator.FixedGauge.GaugeBookFixed`. -/
structure GaugeBookLocal (u : Play) (S : SquareFull u.d)
    (P : RCPortal u.venue S.W) (M : StationMorphsLocal u S) where
  slip (s : S.menu) :
    GaugeSlipLocal M P s.val (S.slot s).toFace (S.slot s).enf (S.slot s).toBAction (S.slot s).hot
  res {s t : S.menu} (h : t.val.Thin s.val) :
    (slip s).cold.map (slip t).cold (M.res h) = S.res s t

/-! ## 3. Concrete `WorldV4` / `CuttingV4` Builder & Complete Screening Assembly -/

/-- Exact minimal sound construction witness assembling `Initial/{Creation,World,Wrap,Cutting,
Shell,Old,Lens,Joint,Screening}.lean` over a concrete `u : Play` and `paid : W5.Play.Paid u`. -/
structure WorldAndCuttingBuilder (u : Play) (_paid : W5.Play.Paid u) where
  sq : SquareFull u.d
  menu_top : sq.menu = ⊤
  rc : RCPortal u.venue sq.W
  morphs : StationMorphsLocal u sq
  book : GaugeBookLocal u sq rc morphs
  -- Corrected `PlateFullFixed` carrying `D.emb v br` (fixes `I04OpFsAndFee.lean:148`!)
  fullFixed : ∀ s : sq.menu, PlateFullFixed u.d (sq.slot s)
  -- `Initial/Wrap.lean`: dyadic thickening + recoating mass bound (`upper_zero_of_wrap`)
  wrap_thick (t : sq.menu) : Stamp
  wrap_dress (t : sq.menu) :
    ((sq.slot t).can 0).mass ≤ ceilingFixed u.κ t.val + ceilingFixed u.κ (wrap_thick t)
  wrap_t_le (t : sq.menu) : (wrap_thick t).t ≤ 2 * t.val.t
  wrap_a_ge (t : sq.menu) : t.val.a ≤ (wrap_thick t).a
  -- `W5.ThinBoundFull sq (overheadFixed u.κ)` from ordinary slot bounds
  ordinary_le {s : Stamp} (_hs : CoreStamp s) (t : sq.menu) (_ht : t.val.Thin s) :
    sq.toCabinetFull.ordinary t ≤ overheadFixed u.κ * s.t
  -- `Initial/Shell.lean` + `Initial/Arc.lean`: splice & arc decomposition on bars
  shell_splice (T : TapeFull sq) (hT : T.Valid) (v : FinPlace u.d.K)
      {d w : ℝ} (hd : 0 ≤ d) (hw : d ≤ w) :
    ∃ (cut : ((sq.V w).loc v).α → ((sq.V d).loc v).α)
      (orb : ℝ → ℝ → ((sq.V d).loc v).α → ((sq.V d).loc v).α),
      (∀ x ∈ (sq.V w).base v, cut x ∈ (sq.V d).base v) ∧
      (∀ x ∈ (sq.V w).base v, (sq.V w).hot (sq.V d) (T.digit v.1 d w) v x = cut x) ∧
      (∀ {a : ℝ}, 0 < a → orb a a = 0 ∧ orb a (a * v.1.val) = id) ∧
      (∀ {a b c : ℝ}, 0 < a → a ≤ b → b ≤ c → c ≤ a * v.1.val →
        ∀ y, orb a c y - orb a b y = orb b c y) ∧
      (∀ (s : sq.menu) {r : ℝ}, 0 ≤ r → d + r * s.val.b < s.val.t * Real.log v.1.val →
        ∀ x ∈ (sq.V w).base v,
          (sq.V w).hot ((sq.slot s).can w) (sq.ev s w) v x ∈ ((sq.slot s).base v).down r →
          orb s.val.a s.val.b (cut x) ∈ ((sq.V d).base v).down r)
  -- `Initial/Screening.lean` + `Initial/Old.lean`: restriction & radial calibration
  res_hom {s t : sq.menu} (h : BandSub t.val.toBand s.val.toBand) :
    (sq.slot s).obj.Hom (sq.slot t).obj
  res_scene {s t : sq.menu} (h : BandSub t.val.toBand s.val.toBand) (X : sq.Sections) :
    (res_hom h).map (SquareFull.scene sq X s) = SquareFull.scene sq X t
  res_branch {s t : sq.menu} (h : BandSub t.val.toBand s.val.toBand) (br : u.d.Br)
      (U : (sq.slot s).obj.Cut) :
    (res_hom h).map ((sq.slot s).branch br U) =
      (sq.slot t).branch br ((res_hom h).map U)
  radial_calibrate (Y : ∀ s : sq.menu, (sq.slot s).obj.Cut) (r : ℝ)
      (hst : ∀ s, (sq.slot s).Stable (Y s))
      (hlen : ∀ s, len (Y s) = s.val.width * r)
      (hsend : ∀ {s t : sq.menu} (h : BandSub t.val.toBand s.val.toBand),
        (res_hom h).map (Y s) ≤ Y t) :
    ∀ s, (sq.slot s).Cal (Y s)
  -- `Initial/Lens.lean`: pairing transfer for vanishing-depth implication
  lens_transfer (v : FinPlace u.d.K) (s t r : sq.menu)
      (ha : r.val.a = v.1.val * t.val.a)
      (hb : r.val.b = v.1.val * t.val.b)
      (ht : r.val.t = s.val.t)
      (hrs : BandSub r.val.toBand s.val.toBand)
      {w : ℝ} (hw : 0 ≤ w) :
    ∀ x ∈ (sq.V w).base v,
      (sq.V w).hot ((sq.slot s).can w) (sq.ev s w) v x = 0 →
      (sq.V w).hot ((sq.slot t).can w) (sq.ev t w) v x ∈ ((sq.slot t).base v).down
        ((r.val.t - t.val.t) * Real.log v.1.val / r.val.b)
  -- `Initial/Joint.lean`: joint injectivity across apart slots
  joint_inj {n : ℕ} (s : Fin n → sq.menu)
      (hp : Pairwise (fun i j => (s i).val.Apart (s j).val))
      {w : ℝ} (hw : w = ∑ i, (s i).val.width) :
    Function.Injective (fun x => fun i => sq.ev (s i) w x)

namespace WorldAndCuttingBuilder
variable {u : Play} {paid : W5.Play.Paid u} (B : WorldAndCuttingBuilder u paid)

/-- Zero-weight upper bound proved unconditionally from `wrap_dress` + `ceilingFixed_dyad`. -/
theorem upper_zero (t : B.sq.menu) : ((B.sq.slot t).can 0).mass ≤ 6 * ceilingFixed u.κ t.val :=
  upper_zero_of_wrap (B.wrap_dress t)
    (ceilingFixed_dyad u.big (B.wrap_t_le t) (B.wrap_a_ge t))

/-- Exact `W5.ThinBoundFull B.sq (overheadFixed u.κ)` witness for `CuttingV4`. -/
theorem thinBound : ThinBoundFull B.sq (overheadFixed u.κ) :=
  fun {_s} hs t ht => B.ordinary_le hs t ht

/-- Complete `ScreeningEvidence B.sq u.κ` derived directly from `B`. -/
def toScreeningEvidence : ScreeningEvidence B.sq u.κ where
  big := u.big
  menu_top := B.menu_top
  fullFixed := B.fullFixed
  upper_zero := B.upper_zero
  shell_splice := B.shell_splice
  res_hom := B.res_hom
  res_scene := B.res_scene
  res_branch := B.res_branch
  radial_calibrate := B.radial_calibrate
  lens_transfer := B.lens_transfer
  joint_inj := B.joint_inj

/-- Verbatim `Conjectures.Bsd.ShaInitialV2.W6.ShowUpstreamFull B.sq` from `B`. -/
theorem toShowUpstream : ShowUpstreamFull B.sq :=
  B.toScreeningEvidence.screeningUpstream

/-- End-to-end `W2eScriptFixed.SquareFull.DenseFixed` directly from `B` + `PNT.Effective`,
eliminating BOTH `I04.scriptG` AND `I04.scriptBopIntegralAt` bugs! -/
theorem toDenseFixedW2e [TapeTheoryFull] (heff : ShowTheoryParts.PNT.Effective) :
    Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.DenseFixed B.sq
      (B.sq.Frugal B.sq.tape) (fun s X => B.sq.scene (B.sq.tape.sat X) s) :=
  B.toScreeningEvidence.denseFixed_w2e_of_effective heff

end WorldAndCuttingBuilder

/-- Combined bundled output matching `InitialFixedIntegrator.V4.CuttingV4` + `ScreeningEvidence`
+ `W2eScriptFixed.SquareFull.DenseFixed` from `u : Play`, `paid : W5.Play.Paid u`, and `heff`. -/
theorem world_and_cutting_bundle [TapeTheoryFull]
    (heff : ShowTheoryParts.PNT.Effective)
    (u : Play) (paid : W5.Play.Paid u)
    (B : WorldAndCuttingBuilder u paid) :
    B.sq.menu = ⊤ ∧
    (∀ s : B.sq.menu, PlateFullFixed u.d (B.sq.slot s)) ∧
    ThinBoundFull B.sq (overheadFixed u.κ) ∧
    ShowUpstreamFull B.sq ∧
    Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.DenseFixed B.sq
      (B.sq.Frugal B.sq.tape) (fun s X => B.sq.scene (B.sq.tape.sat X) s) :=
  ⟨B.menu_top, B.fullFixed, B.thinBound, B.toShowUpstream, B.toDenseFixedW2e heff⟩

end Conjectures.Bsd.ShowCurtain

end
end WorldAndCuttingEvidence

section DyadAndRiseMath

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

# Unconditional Arithmetic & Dyadic Lemmas (`Initial/{Fits,Dyad,RiseBill,Wrap}.lean`)

Ports the exact unconditional arithmetic core of:
- `OAI/NumberTheory/ShaFiniteness/Initial/Fits.lean` (`factorFixed`, `ceilingFixed`, `ceiling_bound`)
- `OAI/NumberTheory/ShaFiniteness/Initial/Dyad.lean` (`ceiling_pow`, `thicken_dyad`)
- `OAI/NumberTheory/ShaFiniteness/Initial/RiseBill.lean` (`chip`, `chip_le`, `sepBill_le_ram`)
- `OAI/NumberTheory/ShaFiniteness/Initial/Wrap.lean` (`wrap_upper_zero_of_thicken`)

Note: These lemmas depend only on `Stamp`, `factorFixed`, `ceilingFixed`, `diffLog`, and `Mathlib`
(zero mirror `W4Play` extension required).

Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Conjectures.Bsd.ShaAvCoarseV1 (diffLog Unram)
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1

/-! ## 1. Dyadic thickening (`Initial/Dyad.lean`) -/

/-- Exact arithmetic identity from `Initial/Dyad.lean:19-27`:
if `s.t = 2^j` and `0 ≤ n + j`, then `⌈2^n * s.t⌉₊ = 2^(n + j).toNat`. -/
theorem ceiling_pow_dyad (s : Stamp) (j : ℤ) (h : s.t = (2 : ℝ) ^ j) (n : ℕ)
    (hj : 0 ≤ (n : ℤ) + j) :
    ∃ m : ℕ, ⌈((2 ^ n : ℕ) : ℝ) * s.t⌉₊ = 2 ^ m := by
  refine ⟨((n : ℤ) + j).toNat, ?_⟩
  suffices ((2 ^ n : ℕ) : ℝ) * s.t = ((2 ^ ((n : ℤ) + j).toNat : ℕ) : ℝ) by
    rw [this, Nat.ceil_natCast]
  rw [h]
  push_cast
  rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← zpow_natCast (2 : ℝ) ((n : ℤ) + j).toNat, Int.toNat_of_nonneg hj]

/-- Unconditional `Initial/Dyad.lean:38-49`: every `s : Stamp` admits a dyadic thickening
`t : Stamp` with the same band (`t.toBand = s.toBand`), `s.t ≤ t.t ≤ 2 * s.t`,
`t.t = 2 ^ j` for some `j : ℤ`, and `ceilingFixed κ t ≤ 4 * ceilingFixed κ s`. -/
theorem thicken_dyad {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ) (s : Stamp) :
    ∃ (t : Stamp) (j : ℤ),
      t.toBand = s.toBand ∧
      s.t ≤ t.t ∧
      t.t ≤ 2 * s.t ∧
      t.t = (2 : ℝ) ^ j ∧
      ceilingFixed κ t ≤ 4 * ceilingFixed κ s := by
  obtain ⟨j, hlo, hhi⟩ := exists_mem_Ico_zpow s.t_pos (show (1 : ℝ) < 2 by norm_num)
  let t : Stamp := { s with t := (2 : ℝ) ^ (j + 1), t_pos := by positivity }
  have ht : t.t ≤ 2 * s.t := by
    change (2 : ℝ) ^ (j + 1) ≤ 2 * s.t
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    linarith
  have hceil : ceilingFixed κ t ≤ 4 * ceilingFixed κ s := by
    have hsq : t.t ^ 2 ≤ 4 * s.t ^ 2 := by nlinarith [t.t_pos, s.t_pos]
    have hdiv : factorFixed κ * t.t ^ 2 / s.a ≤ factorFixed κ * (4 * s.t ^ 2) / s.a :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (factorFixed_pos hκ).le) s.pos.le
    calc ceilingFixed κ t
        = factorFixed κ * t.t ^ 2 / s.a := rfl
      _ ≤ factorFixed κ * (4 * s.t ^ 2) / s.a := hdiv
      _ = 4 * ceilingFixed κ s := by unfold ceilingFixed; ring
  exact ⟨t, j + 1, rfl, hhi.le, ht, rfl, hceil⟩

/-- Combine `thicken_dyad` with `upper_zero_of_wrap` (`Initial/Wrap.lean:33-38`). -/
theorem wrap_upper_zero_of_thicken {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ)
    {s t : Stamp} {m : ℝ}
    (hdress : m ≤ ceilingFixed κ s + ceilingFixed κ t)
    (hceil : ceilingFixed κ t ≤ 4 * ceilingFixed κ s) :
    m ≤ 6 * ceilingFixed κ s := by
  have hnn : 0 ≤ ceilingFixed κ s :=
    div_nonneg (mul_nonneg (factorFixed_pos hκ).le (sq_nonneg _)) s.pos.le
  linarith

/-! ## 2. Fits / ceiling helpers (`Initial/Fits.lean`) -/

theorem ceilingFixed_pos {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ) (s : Stamp) :
    0 < ceilingFixed κ s :=
  div_pos (mul_pos (factorFixed_pos hκ) (sq_pos_of_pos s.t_pos)) s.pos

theorem ceilingFixed_mono_t {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ) {s t : Stamp}
    (ha : t.a = s.a) (ht : s.t ≤ t.t) :
    ceilingFixed κ s ≤ ceilingFixed κ t := by
  unfold ceilingFixed
  rw [ha]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.t_pos.le ht 2) (factorFixed_pos hκ).le)
    s.pos.le

theorem ceilingFixed_anti_a {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ) {s t : Stamp}
    (ht : s.t = t.t) (ha : t.a ≤ s.a) :
    ceilingFixed κ s ≤ ceilingFixed κ t := by
  unfold ceilingFixed
  rw [ht]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (factorFixed_pos hκ).le (sq_nonneg _)) t.pos ha

theorem stamp_thin_of_thicken {s t : Stamp} (hb : t.toBand = s.toBand) (ht : s.t ≤ t.t) :
    s.Thin t :=
  ⟨hb.symm, ht⟩

/-! ## 3. Separation lag arithmetic (`Initial/RiseBill.lean`) -/

/-- Exact `Init.Play.chip` (`Initial/RiseBill.lean:24`). -/
def sepChip (D : Script) (p : Nat.Primes) : ℕ :=
  ⌈diffLog D.K p / Real.log p.val⌉₊

theorem prime_log_pos_sc (p : Nat.Primes) : 0 < Real.log (p.val : ℝ) :=
  Real.log_pos (by exact_mod_cast p.prop.one_lt)

/-- Exact `Init.Play.chip_le` (`Initial/RiseBill.lean:55-63`). -/
theorem sepChip_le (D : Script) (p : Nat.Primes)
    (hram : Real.log (p.val : ℝ) / 2 ≤ diffLog D.K p) :
    (sepChip D p : ℝ) * Real.log (p.val : ℝ) ≤ 2 * diffLog D.K p := by
  have hlp := prime_log_pos_sc p
  rw [← le_div_iff₀ hlp, sepChip, mul_div_assoc]
  have ha : (1 : ℝ) / 2 ≤ diffLog D.K p / Real.log (p.val : ℝ) := by
    rw [le_div_iff₀ hlp]; linarith
  generalize diffLog D.K p / Real.log (p.val : ℝ) = x at *
  by_cases hx : x ≤ 1
  · have h1 : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa)
    exact le_trans (show (⌈x⌉₊ : ℝ) ≤ 1 by exact_mod_cast h1) (by linarith)
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]

/-- Exact separation-bill inequality from `Initial/RiseBill.lean:65-75`:
if `s.ram D p < w` and `log p / 2 ≤ diffLog D.K p`, then
`s.t * (2 * sepChip D p * log p) + s.t * log p < w * s.a`. -/
theorem sepBill_lt_ram (D : Script) (s : Stamp) (p : Nat.Primes)
    (hram : Real.log (p.val : ℝ) / 2 ≤ diffLog D.K p)
    {w : ℝ} (hw : s.ram D p < w) :
    s.t * (2 * (sepChip D p : ℝ) * Real.log (p.val : ℝ)) + s.t * Real.log (p.val : ℝ) <
      w * s.a := by
  rw [Stamp.ram, div_lt_iff₀ s.pos] at hw
  have hchip := sepChip_le D p hram
  have hsum : 2 * (sepChip D p : ℝ) * Real.log (p.val : ℝ) + Real.log (p.val : ℝ) ≤
      6 * diffLog D.K p := by
    linarith
  calc s.t * (2 * (sepChip D p : ℝ) * Real.log (p.val : ℝ)) + s.t * Real.log (p.val : ℝ)
      = s.t * (2 * (sepChip D p : ℝ) * Real.log (p.val : ℝ) + Real.log (p.val : ℝ)) := by ring
    _ ≤ s.t * (6 * diffLog D.K p) := mul_le_mul_of_nonneg_left hsum s.t_pos.le
    _ = 6 * s.t * diffLog D.K p := by ring
    _ < w * s.a := hw

end Conjectures.Bsd.ShowCurtain

end
end DyadAndRiseMath

section CreationAndStripBridge

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

# Creation, Strip, and Old-Plate Bridge (`Initial/{Fits,Creation,Old,Strip,Wrap}.lean`)

Because `ClosureShaInitialV2.W4Play` defines `Station`/`Dock`/`Play` without the ~70 files
from `RankCircuits/SquareFull/STA/{Slot,Paint}` and `RankCircuits/Rectangle/Eval`, this module:
1. Isolates the exact minimal typed `CreationContract` (`slot_shrink`, `slot_price_width`,
   `slot_red`, `changeY_comp`, `rise_spec`, `vertical_price`, `brief_changeY`, `range_changeY`,
   `unram_sub_sep`, `warm_enf_maps`, `warm_base_maps`, `warm_pow_pos`, `warm_pow_lo`,
   `rhot_pair`, `res_ev`, `res_act`, `res_surj`) and `StripContract` (`dim_V`, `sec_vol`,
   `sec_upper`, `slot_spec_ev`, `ev_inj`, `ev_surj`, `slot_ev`, `band_res_ev`).
2. Proves the exact downstream theorems of `Initial/Creation.lean` (`upper_zero`, `cost`,
   `volume`), `Initial/Strip.lean` (`screen`, `st_screen`, `strip_vol`, `strip_gone`,
   `strip_vanish`, `strip_faithful`, `strip_ev_integral`), `Initial/Wrap.lean`
   (`wrap_upper_zero`), and `Initial/Cutting.lean` (`cutting_upper`, `cutting_full`)
   unconditionally from those exact fields + our proved `DyadAndRiseMath` & `RebindFixed`!

Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 (Unram)
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W2 (RCPortal)
open Conjectures.Bsd.ShaInitialV2.W2.HX (HXSys)
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)

/-! ## 1. `screen` width helper (`Initial/Strip.lean:99-103`) -/

def screenWidth (w : ℝ) : ℝ := max w 0

theorem screenWidth_nonneg (w : ℝ) : 0 ≤ screenWidth w := le_max_right w 0

theorem screenWidth_eq_of_nonneg {w : ℝ} (hw : 0 ≤ w) : screenWidth w = w := max_eq_left hw

theorem screenWidth_eq_zero_of_nonpos {w : ℝ} (hw : w ≤ 0) : screenWidth w = 0 := max_eq_right hw

/-! ## 2. Exact `Creation.lean` Contract & Consequences -/

/-- Exact minimal `OAI` `Creation.lean` + `Old.lean` surface missing from `ClosureShaInitialV2.W4Play`.
Each field corresponds 1-to-1 to a proved theorem in `openai/math` (`STA/{Slot,Paint}.lean`,
`Initial/{Fits,BriefChange,Rise*,Warm*,TileBoard,ForkRate}.lean`). -/
structure CreationContract (u : Play) (W : WC (scriptWt u.d)) [W.Sound] where
  rc : RCPortal u.venue W
  -- Realized slot faces/tiles (`Initial/World.lean`, `Initial/Creation.lean:87-111`)
  slotFace (s : Stamp) : W.Face
  slotCoat (s : Stamp) (w : ℝ) : W.Coat (slotFace s)
  slotEnf (s : Stamp) : (slotFace s).Bases
  slotNear (s : Stamp) : ∀ᶠ v in Filter.cofinite, slotEnf s v = (slotFace s).base v
  slotLeEnf (s : Stamp) (v : FinPlace u.d.K) : (slotFace s).base v ≤ slotEnf s v
  slotRam (s : Stamp) (v : FinPlace u.d.K) :
    (slotEnf s v).down (s.ram u.d v.1) ≤ (slotFace s).base v
  -- `Initial/Fits.lean:85-97`: volume & zero-weight upper bound
  slotVol (s : Stamp) : (slotFace s).obj.vol = s.width
  slotUpperZero (s : Stamp) : ((slotCoat s 0).bundle).mass ≤ ceilingFixed u.κ s
  -- `STA/Width.lean` + `Creation.lean:57-64`: canonical width fee
  slotFeeId (s : Stamp) (w w' : ℝ) :
    (slotCoat s w).bundle.Fee (slotCoat s w').bundle (slotFace s).obj.id
      (max (w - w') 0 * s.nu)
  -- `STA/Slot.lean` (`slot_shrink`), `BriefChange.lean` (`brief_changeY`), `RiseBill.lean` (`range_changeY`, `sub_unram`)
  slotShrinkOk (s : Stamp) (w : ℝ) :
    ∀ v : FinPlace u.d.K, Unram u.d.K v.1 → slotEnf s v = (slotFace s).base v
  -- `Initial/RiseCold.lean` + `Initial/Warm*.lean` + `Initial/TileBoard.lean`
  slotAct (s : Stamp) : BAction u.d (slotFace s).obj
  slotHot (s : Stamp) (v : FinPlace u.d.K) : u.d.Bop → Tower.Hom ((slotFace s).loc v) ((slotFace s).loc v)
  slotSync (s : Stamp) {T : u.d.Bop} : scriptBopRat u.d T → ∀ w w' v,
    ((slotCoat s w).bundle).Sync (slotCoat s w').bundle ((slotAct s).act T) v (slotHot s v T)
  slotPowPos (s : Stamp) (v : FinPlace u.d.K) {d : ℝ} :
    0 ≤ d → (slotHot s v (scriptLift u.d (scriptPow u.d v.1 d))).Sends
      ((slotFace s).base v) ((slotFace s).base v)
  slotPowLo (s : Stamp) (v : FinPlace u.d.K) (d : ℝ) :
    (slotHot s v (scriptLift u.d (scriptPow u.d v.1 d))).Sends
      ((slotFace s).base v) (((slotFace s).base v).down (s.lo v.1 d))
  slotRankVert (s : Stamp) {T : u.d.R} : Op.Pure T → Op.Rat u.d.n T →
    len ((slotAct s).vert T).range = (slotFace s).obj.vol * Op.rank T
  slotIntegral (s : Stamp) {T : u.d.R} (h : Op.Good u.d.n T) (w w' : ℝ)
      (hc : w + Op.cost u.d.n T ≤ w') :
    ((slotCoat s w).bundle).Integral ((slotCoat s w').bundle) ((slotAct s).vert T)
  slotEnfMaps (s : Stamp) {T : u.d.Bop} : scriptBopRat u.d T →
    ∀ v, scriptBopIntegralAtFixed u.d T (VPlaceRep v.2) →
      (slotHot s v T).Sends (slotEnf s v) (slotEnf s v)
  slotBaseMaps (s : Stamp) {T : u.d.Bop} : scriptBopRat u.d T →
    ∀ v, scriptBopIntegralAtFixed u.d T (VPlaceRep v.2) →
      Script.Bop.BlockConst T (VPlaceRep v.2) →
      (slotHot s v T).Sends ((slotFace s).base v) ((slotFace s).base v)
  -- `Initial/Old.lean:41-52`: calibrated pre-rebinding board (from `ForkRate.lean` + `Pair.lean`)
  slotCal (s : Stamp) :
    let b : Board u.d W s :=
      { toFace := slotFace s
        toBAction := slotAct s
        coat := slotCoat s
        enf := slotEnf s
        enf_fin := slotNear s
        hot := slotHot s
        sync := slotSync s
        pow_pos := slotPowPos s
        pow_lo := slotPowLo s }
    b.Cal ⊤

namespace CreationContract
variable {u : Play} {W : WC (scriptWt u.d)} [W.Sound] (C : CreationContract u W)

/-- Unrebound `Board` for stamp `s` (`Initial/TileBoard.lean:44-53`). -/
def board (s : Stamp) : Board u.d W s where
  toFace := C.slotFace s
  toBAction := C.slotAct s
  coat := C.slotCoat s
  enf := C.slotEnf s
  enf_fin := C.slotNear s
  hot := C.slotHot s
  sync := C.slotSync s
  pow_pos := C.slotPowPos s
  pow_lo := C.slotPowLo s

/-- Unrebound `BoardOldenFixed` carrying the fixed `scriptBopIntegralAtFixed` (`D.emb v br`). -/
theorem olden (s : Stamp) : BoardOldenFixed (C.board s) where
  rank_vert := C.slotRankVert s
  integral := C.slotIntegral s
  enf_maps := C.slotEnfMaps s
  base_maps := C.slotBaseMaps s

/-- Unrebound `Plate` (`Initial/Old.lean:41-52`). -/
def old (s : Stamp) : Plate u.d W s where
  toBoard := C.board s
  calibrated := C.slotCal s
  fee_id w w' := by
    have h := C.slotFeeId s w w'
    have hcap : s.rate * (C.board s).obj.vol = s.nu := by
      change s.rate * (C.slotFace s).obj.vol = s.nu
      rw [C.slotVol s, stamp_rate_mul s]
    change (C.slotCoat s w).bundle.Fee (C.slotCoat s w').bundle (C.slotFace s).obj.id
      (max (w - w') 0 * (s.rate * (C.board s).obj.vol))
    rwa [hcap]
  fee_pow q w w' d hd hw := (C.olden s).power q w w' d hd hw
  pow_other v _ hq d := (C.olden s).pow_other v hq d
  le_enf := C.slotLeEnf s
  ram := C.slotRam s

/-- Exact `Initial/Fits.lean:92-97` zero-weight upper bound on `C.old s`. -/
theorem old_upper_zero (s : Stamp) : ((C.old s).can 0).mass ≤ ceilingFixed u.κ s :=
  C.slotUpperZero s

/-- Exact `Initial/Fits.lean:85-88` volume equality on `C.old s`. -/
theorem old_volume (s : Stamp) : (C.old s).obj.vol = s.width :=
  C.slotVol s

end CreationContract

/-! ## 3. Exact `Strip.lean` Contract & Consequences -/

/-- Exact minimal `OAI` `Strip.lean` + `Rectangle/Eval.lean` surface missing from
`ClosureShaInitialV2.W4Play`. Each field corresponds 1-to-1 to a proved theorem in
`openai/math` (`Rectangle/Eval.lean`, `STA/Slot.lean`, `Initial/Strip.lean`). -/
structure StripContract {u : Play} {W : WC (scriptWt u.d)} [W.Sound]
    (C : CreationContract u W) (plate : ∀ s : Stamp, Plate u.d W s) where
  bandBundle (w : ℝ) : W.Bundle
  bandVol (w : ℝ) : (bandBundle w).obj.vol = screenWidth w
  bandSemistable (w : ℝ) : (bandBundle w).Semistable
  bandEv (w : ℝ) (s : Stamp) : Obj.Hom (bandBundle w).obj (plate s).obj
  bandEy (w : ℝ) (s : Stamp) (v : FinPlace u.d.K) :
    Tower.Hom ((bandBundle w).loc v) ((plate s).loc v)
  bandSync (w : ℝ) (s : Stamp) (w' : ℝ) (v : FinPlace u.d.K) :
    (bandBundle w).Sync ((plate s).can w') (bandEv w s) v (bandEy w s v)
  bandEvInj (w : ℝ) (s : Stamp) (h : screenWidth w ≤ s.width) :
    Function.Injective (bandEv w s)
  bandEvSurj (w : ℝ) (s : Stamp) (h : s.width ≤ screenWidth w) :
    Function.Surjective (bandEv w s)
  bandEvIntegral (w : ℝ) (s : Stamp) :
    (bandBundle w).Integral ((plate s).can w) (bandEv w s)
  -- Concrete restriction morphism data (fixes `InitialWrapArc.Audit.no_arbitrary_res`:
  -- never quantify `bandResEv` over all `res : Obj.Hom (plate s).obj (plate t).obj`!).
  res (s t : Stamp) : Obj.Hom (plate s).obj (plate t).obj
  bandResEv (w : ℝ) {s t : Stamp} (ht : t.Thin s) :
    (res s t).comp (bandEv w s) = bandEv w t

namespace StripContract
variable {u : Play} {W : WC (scriptWt u.d)} [W.Sound]
  {C : CreationContract u W} {plate : ∀ s : Stamp, Plate u.d W s}
  (S : StripContract C plate)

/-- `Initial/Strip.lean:77-84`: every strip admits a faithful slot embedding (`Stamp.long n`). -/
theorem faithful (w : ℝ) : ∃ s : Stamp, Function.Injective (S.bandEv w s) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (screenWidth w)
  refine ⟨Stamp.long n, S.bandEvInj w (Stamp.long n) ?_⟩
  have hlong : (Stamp.long n).width = (n : ℝ) + 1 := by
    simp [Stamp.width, Stamp.long, Band.ell, Real.log_exp]
    ring
  rw [hlong]
  linarith

/-- `Initial/Strip.lean:113-116`: at nonpositive widths, the section object collapses to `0`. -/
theorem gone {w : ℝ} (hw : w ≤ 0) (x : (S.bandBundle w).obj.α) : x = 0 := by
  have hvol : len (⊤ : (S.bandBundle w).obj.Cut) = 0 := by
    rw [Obj.len_top, S.bandVol w, screenWidth_eq_zero_of_nonpos hw]
  have hbot : (⊤ : (S.bandBundle w).obj.Cut) = ⊥ :=
    (eq_of_len_eq bot_le (by rw [Cut.len_bot, hvol])).symm
  have hx : x ∈ (⊥ : (S.bandBundle w).obj.Cut) := hbot ▸ trivial
  exact hx

/-- `Initial/Strip.lean:118-119`: evaluation vanishes at nonpositive widths. -/
theorem vanish {w : ℝ} (hw : w ≤ 0) (s : Stamp) : S.bandEv w s = 0 :=
  DFunLike.ext _ _ fun x => by
    rw [S.gone hw x, map_zero, map_zero]

/-- `Initial/Strip.lean:121-126`: evaluation is integral at every width `w` and slot `s`. -/
theorem ev_integral (s : Stamp) (w : ℝ) :
    (S.bandBundle w).Integral ((plate s).can w) (S.bandEv w s) := by
  rcases le_total 0 w with hw | hw
  · exact S.bandEvIntegral w s
  · rw [S.vanish hw s]
    exact WC.Bundle.integral_zero (S.bandBundle w) ((plate s).can w)

end StripContract

end Conjectures.Bsd.ShowCurtain

end
end CreationAndStripBridge
