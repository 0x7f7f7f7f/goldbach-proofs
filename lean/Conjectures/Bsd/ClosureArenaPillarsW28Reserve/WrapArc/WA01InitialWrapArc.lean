import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC07CreationAndStripBridge
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.InitialSpecs.IS04C07Graph
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.InitialSpecs.IS06C07Delta
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section Audit

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain

/-! Scope check on the read-only December 26 signatures.
These negative results are independent of the construction modules. -/
namespace Audit
open Stage
variable {D : Script}

theorem scene_top (S : SquareFull D) (s : S.menu) :
    SquareFull.scene S (fun _ => ⊤) s = ⊤ := by
  obtain ⟨w,hw⟩ := S.surj s
  refine top_unique (le_iSup_of_le w ?_)
  rw [Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr hw]

theorem width_mono (S : SquareFull D) (s t : S.menu)
    (f : Obj.Hom (S.slot s).obj (S.slot t).obj)
    (h : ∀ X : S.Sections, f.map (SquareFull.scene S X s) = SquareFull.scene S X t) :
    t.val.width ≤ s.val.width := by
  have he := h (fun _ => ⊤)
  rw [scene_top, scene_top] at he
  have hl := f.len_map_le ⊤
  rw [he, Obj.len_top, Obj.len_top, S.slot_vol, S.slot_vol] at hl
  exact hl

theorem no_band_only_scene (S : SquareFull D) (all : S.menu = ⊤)
    (res : ∀ {s t : S.menu}, BandSub t.val.toBand s.val.toBand →
      Obj.Hom (S.slot s).obj (S.slot t).obj)
    (hs : ∀ {s t : S.menu} (h : BandSub t.val.toBand s.val.toBand) (X : S.Sections),
      (res h).map (SquareFull.scene S X s) = SquareFull.scene S X t) : False := by
  let s := S.long 0
  let r : Stamp := { s.val with t := 2 * s.val.t, t_pos := mul_pos zero_lt_two s.val.t_pos }
  have hr : r ∈ S.menu := by rw [all]; trivial
  let t : S.menu := ⟨r,hr⟩
  have h : BandSub t.val.toBand s.val.toBand := ⟨le_rfl,le_rfl⟩
  have hl := width_mono S s t (res h) (hs h)
  have e : t.val.width = 2 * s.val.width := mul_assoc _ _ _
  linarith [stamp_width_pos s.val]

theorem no_legacy_builder {u : Play} {paid : W5.Play.Paid u}
    (B : WorldAndCuttingBuilder u paid) : False :=
  no_band_only_scene B.sq B.menu_top B.res_hom B.res_scene

theorem no_legacy_screening {S : SquareFull D} {κ : ℝ}
    (E : ScreeningEvidence S κ) : False :=
  no_band_only_scene S E.menu_top E.res_hom E.res_scene

end Audit
end Conjectures.Bsd.InitialWrapArc

end
end Audit

section Heat

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain

open W2
open W2.HX (HXSys Obs Sig)
open W2.HX.HXSys.Obj
open W2.HX.HXSys.Obj.Sub

namespace Bar
variable {G : W1.Scale} {κ : Sig G} {H : HXSys G κ} [HXSys.Rolls H]
  {X Y Z : H.Obj} {o : Obs G}

open W2.HX.HXSys (Rolls)

/-- A functional description of the quotient roll. -/
def turn (t : G.R) (x : X.El o) : X.El o :=
  Quotient.liftOn' x (fun p : H.repr o X.num =>
    X.view (Rolls.run p.val t) (Rolls.run_mem p.val t _ p.property)) (by
      intro p q hpq
      have h : p.val - q.val ∈ H.repr o X.den :=
        view_eq_iff.mp (show X.view p.val p.property = X.view q.val q.property from
          Quotient.sound' hpq)
      rw [view_eq_iff]
      have e : Rolls.run (p.val - q.val) t =
          Rolls.run p.val t - Rolls.run q.val t := by
        rw [eq_sub_iff_add_eq, ← Rolls.run_add, sub_add_cancel]
      rw [← e]
      exact Rolls.run_mem _ _ _ h)

theorem turn_view (t : G.R) (p : H.Pin o X.wire) (hp : p ∈ H.repr o X.num) :
    turn t (X.view p hp) = X.view (Rolls.run p t) (Rolls.run_mem p t _ hp) := rfl

theorem roll_iff (t : G.R) (x : X.El o) :
    (X.rollIm t).contains x ↔ ∃ y, turn t y = x := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := (H.repr_zoneSup _ _ o p).mp hp
    obtain ⟨q,hq,rfl⟩ := (Rolls.mem_push a t X.num).mp ha
    refine ⟨X.view q hq, ?_⟩
    rw [turn_view, view_eq_iff, show ∀ a b : H.Pin o X.wire, a - (a+b) = -b
      from fun _ _ => by abel]
    exact (H.repr o X.den).neg_mem hb
  · rintro ⟨y,rfl⟩
    obtain ⟨p,hp,rfl⟩ := c07_represent y
    rw [turn_view]
    exact c07_view.mpr (H.le_zoneSup_left _ _ o ((Rolls.mem_push _ t X.num).mpr ⟨_,hp,rfl⟩))

theorem comm (f : Hom X Y) (t : G.R) (x : X.El o) :
    f (turn t x) = turn t (f x) := by
  let z := pairEl x (f x)
  have hz : f.graph.contains z :=
    (f.mem_graph _).mpr (by rw [c07_fst_pair, c07_snd_pair])
  have hr : f.graph.contains (turn t z) := by
    obtain ⟨p,hp,he,hm⟩ := c07_rep_sub f.graph hz
    rw [← he, turn_view]
    exact c07_view.mpr (Rolls.run_mem _ _ _ hm)
  have hf (a : (X.prod Y).El o) : pairFst (turn t a) = turn t (pairFst a) := by
    obtain ⟨p,hp,rfl⟩ := c07_represent a
    change X.view (H.act (W2.HX.Knobs.fst X.wire Y.wire) (Rolls.run p t)) _ =
      X.view (Rolls.run (H.act (W2.HX.Knobs.fst X.wire Y.wire) p) t) _
    rw [view_eq_iff, Rolls.act_run, sub_self]
    exact (H.repr o X.den).zero_mem
  have hg (a : (X.prod Y).El o) : pairSnd (turn t a) = turn t (pairSnd a) := by
    obtain ⟨p,hp,rfl⟩ := c07_represent a
    change Y.view (H.act (W2.HX.Knobs.snd X.wire Y.wire) (Rolls.run p t)) _ =
      Y.view (Rolls.run (H.act (W2.HX.Knobs.snd X.wire Y.wire) p) t) _
    rw [view_eq_iff, Rolls.act_run, sub_self]
    exact (H.repr o Y.den).zero_mem
  have h := (f.mem_graph _).mp hr
  rw [hf, hg, c07_fst_pair, c07_snd_pair] at h
  exact h

theorem apply_mem_rollIm (f : Hom X Y) {t : G.R} {x : X.El o}
    (hx : (X.rollIm t).contains x) : (Y.rollIm t).contains (f x) := by
  obtain ⟨y,rfl⟩ := (roll_iff t x).mp hx
  exact (roll_iff _ _).mpr ⟨_, (comm f t y).symm⟩

theorem roll_sub {t : G.R} {x y : X.El o} (hx : (X.rollIm t).contains x)
    (hy : (X.rollIm t).contains y) : (X.rollIm t).contains (x - y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a-b,(H.repr o (X.rollIm t).zone).sub_mem ha hb,rfl⟩

/-- Map a kernel estimate back through a surjective morphism. -/
theorem lift_roll (f : Hom X Y) {t : G.R} (hs : ∀ {i}, Function.Surjective (@f.fn i))
    (hk : f.ker ≤ X.rollIm t) {x : X.El o} (h : (Y.rollIm t).contains (f x)) :
    (X.rollIm t).contains x := by
  obtain ⟨y,hy⟩ := (roll_iff _ _).mp h
  obtain ⟨z,rfl⟩ := hs y
  have he : f (turn t z) = f x := (comm f t z).trans hy
  have hp : f.ker.contains (turn t z - x) := Hom.c07_preimage_iff.mpr
    ((c07_contains_bot _).mpr (by exact (map_sub f.fn (turn t z) x).trans (sub_eq_zero.mpr he)))
  have hh := roll_sub ((roll_iff t (turn t z)).mpr ⟨z,rfl⟩) (hk hp)
  rwa [sub_sub_cancel] at hh

private def embed : ℝ →+* NSA.Hy ℝ where
  toFun := NSA.std
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := (NSA.hyMap₂_std (· + ·) a b).symm
  map_mul' a b := (NSA.hyMap₂_std (· * ·) a b).symm

theorem brief_rollIm (X : H.Obj) {r : ℝ} (hr : 0 ≤ r) :
    RC.Brief (X.rollIm (G.ofReal r)) := by
  refine ⟨G.ofReal r, show (0 : NSA.Hy ℝ) ≤ NSA.std r from NSA.std_strictMono.monotone hr,
    ?_, le_rfl⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r (by norm_num : (1:ℝ) < 2)
  refine ⟨n, ?_⟩
  change |NSA.std r| ≤ max 2 |(2 : NSA.Hy ℝ)| ^ n * |1|
  rw [abs_one, mul_one, abs_of_nonneg (NSA.std_strictMono.monotone hr),
    abs_of_pos (by norm_num : (0:NSA.Hy ℝ) < 2), max_self]
  exact (NSA.std_strictMono.monotone hn.le).trans_eq (map_pow embed (2:ℝ) n)

theorem brief_top (X : H.Obj) : RC.Brief (⊤ : X.Sub) := by
  obtain ⟨d,h,k,_⟩ := brief_rollIm X (show (0:ℝ) ≤ 0 from le_rfl)
  exact ⟨d,h,k,c07_top _⟩

theorem brief_preimage (f : Hom X Y) {U : Y.Sub} (h : RC.Brief U) :
    RC.Brief (f.preimage U) := by
  obtain ⟨d,hd,b,k⟩ := h
  exact ⟨d,hd,b, fun _ _ hx => Hom.c07_preimage_iff.mpr (k (apply_mem_rollIm f hx))⟩

variable {B : G.R} {read : ∀ A : H.Obj, A.Sub → A.Sub → G.R}
  {D : Stage} {M : D.Motion} {P : RC.Heat H B read M}
  {x y z : Tower M}

theorem lat_le (l : P.Link X x) {U V : X.Sub} (hu : RC.Brief U) (hv : RC.Brief V)
    (h : U ≤ V) : l.lat U ≤ l.lat V := by
  apply l.iso.lat_mono
  exact inf_eq_left.mp ((P.inf l.bar hu hv).symm.trans
    (congrArg (P.lat l.bar) (c07_inf_of_le h)))

theorem mem_preimage (l : P.Link X x) (m : P.Link Y y) (f : Hom X Y) {U : Y.Sub}
    (h : RC.Brief U) (a : x) :
    a ∈ l.lat (f.preimage U) ↔ a ∈ l.base ∧ l.map m f a ∈ m.lat U := by
  change l.iso.symm a ∈ P.lat l.bar (f.preimage U) ↔
    l.iso.symm a ∈ P.lat l.bar ⊤ ∧ m.iso (P.map l.bar m.bar f (l.iso.symm a)) ∈
      m.iso.lat (P.lat m.bar U)
  rw [Tower.Iso.apply_mem_lat, P.preimage l.bar m.bar f h]

theorem lat_rollIm (l : P.Link X x) {r : ℝ} (hr : 0 ≤ r) :
    l.lat (X.rollIm (G.ofReal r)) = l.base.down r := by
  unfold RC.Heat.Link.base RC.Heat.Link.lat HXSys.Obj.rollIm
  rw [P.roll l.bar r (brief_top X) hr, Tower.Iso.lat_down]

theorem rollTest (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {f : Hom X Y} {g : Hom X Z}
    (h : f.preimage (Y.rollIm (G.ofReal r)) ≤ g.preimage (Z.rollIm (G.ofReal s)))
    {a} (ha : a ∈ l.base) (hfa : l.map m f a ∈ m.base.down r) :
    l.map n g a ∈ n.base.down s := by
  have b := brief_rollIm Y hr
  have c := brief_rollIm Z hs
  rw [← lat_rollIm m hr] at hfa
  rw [← lat_rollIm n hs]
  exact ((mem_preimage l n g c a).mp
    (lat_le l (brief_preimage f b) (brief_preimage g c) h
      ((mem_preimage l m f b a).mpr ⟨ha,hfa⟩))).2

end Bar
end Conjectures.Bsd.InitialWrapArc

end
end Heat

section Joint

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain

open W2
open W2.HX (HXSys Obs Sig)
open W2.HX.HXSys.Obj
open W2.HX.HXSys.Obj.Sub

section
variable {G : W1.Scale} {κ : Sig G} {C : HXSys G κ} {X Y : C.Obj}

/-- Rectangle/Eval.ev_pi_inj via rank-nullity, valid at every observation. -/
theorem ev_pi_inj (f : Hom X Y) (h : X.dim ≤ f.range.dim)
    {o : Obs G} : Function.Injective (@f.fn o) := by
  have hk : f.ker = ⊥ := by
    have e := f.dim_stop_pass ⊤ ⊥
    have hs : f.stop ⊤ ⊥ = f.ker := by
      unfold Hom.stop Hom.ker
      rw [c07_inf_comm, c07_inf_of_le (c07_top _)]
    rw [hs, Hom.pass_bot, c07_dim_bot, add_zero] at e
    apply c07_dim_zero.mp
    refine le_antisymm ?_ (c07_dim_nonneg _)
    change f.ker.dim + f.range.dim = X.dim at e
    exact (add_le_iff_nonpos_left).mp (e.le.trans h)
  intro a b hab
  have hz : f.ker.contains (a-b) := Hom.c07_preimage_iff.mpr
    ((c07_contains_bot _).mpr ((map_sub f.fn a b).trans (sub_eq_zero.mpr hab)))
  rw [hk, c07_contains_bot] at hz
  exact sub_eq_zero.mp hz

end

/-- Standard stamp specialization of the cold finite product page.
Only the dimension formula is needed for disjoint families. -/
structure EvalPage (u : Play) where
  target {n : ℕ} (s : Fin n → Stamp) : u.z.C.Obj
  pi {n : ℕ} (s : Fin n → Stamp) (w : ℝ) :
    Hom (u.z.V (W1.std (max w 0))) (target s)
  proj {n : ℕ} (s : Fin n → Stamp) (i : Fin n) :
    Hom (target s) (u.z.X (Play.lip (s i)))
  ext {n : ℕ} (s : Fin n → Stamp) {o} (x y : (target s).El o) :
    (∀ i, proj s i x = proj s i y) → x = y
  eval_pi {n : ℕ} (s : Fin n → Stamp) (w : ℝ) {o}
      (x : (u.z.V (W1.std (max w 0))).El o) (i : Fin n) :
    proj s i (pi s w x) = u.z.ev (Play.lip (s i)) (W1.std (max w 0)) x
  dim_V (w : ℝ) : (u.z.V (W1.std (max w 0))).dim = u.z.G.ofReal (max w 0)
  ev_pi_dim_mass {n : ℕ} (s : Fin n → Stamp) (w : ℝ)
      (hp : Pairwise (fun i j => (s i).Apart (s j))) :
    (pi s w).range.dim = u.z.G.ofReal (min (max w 0) (∑ i, (s i).width))

variable {u : Play} {S : SquareFull u.d} {P : RCPortal u.venue S.W}
  {M : StationMorphsLocal u S}

/-- Only the evaluation map on a realized strip, with no joint hypothesis. -/
structure ColdStrip (B : GaugeBookLocal u S P M) (w : ℝ) where
  cold : P.cold.Link (u.z.V (W1.std (max w 0))) (S.V w).obj
  ev (s : S.menu) :
    S.ev s w = cold.map (B.slip s).cold (u.z.ev (Play.lip s.val) (W1.std (max w 0)))

theorem joint_inj {B : GaugeBookLocal u S P M} (E : EvalPage u)
    (L : ∀ w, ColdStrip B w) {n : ℕ} (s : Fin n → S.menu)
    (hp : Pairwise (fun i j => (s i).val.Apart (s j).val))
    {w : ℝ} (hw : w = ∑ i, (s i).val.width) :
    Function.Injective (fun x => fun i => S.ev (s i) w x) := by
  let a (i : Fin n) := (s i).val
  have h0 : 0 ≤ w := hw.symm ▸ Finset.sum_nonneg (fun i _ => (stamp_width_pos (a i)).le)
  have rk : (u.z.V (W1.std (max w 0))).dim ≤ (E.pi a w).range.dim := by
    rw [E.dim_V, E.ev_pi_dim_mass a w hp, max_eq_left h0,
      show ∑ i, (a i).width = w from hw.symm, min_self]
  intro x y h
  let l := (L w).cold
  obtain ⟨x,rfl⟩ := l.pin.surjective x
  obtain ⟨y,rfl⟩ := l.pin.surjective y
  apply congrArg l.pin
  apply ev_pi_inj (E.pi a w) rk
  apply E.ext a
  intro i
  rw [E.eval_pi, E.eval_pi]
  apply (B.slip (s i)).cold.pin.injective
  have he (z : (u.z.V (W1.std (max w 0))).El (RC.here u.z.G)) :
      S.ev (s i) w (l.pin z) =
        (B.slip (s i)).cold.pin (u.z.ev (Play.lip (a i)) (W1.std (max w 0)) z) := by
    rw [(L w).ev (s i)]
    exact congrArg (fun t => (B.slip (s i)).cold.pin
      (u.z.ev (Play.lip (a i)) (W1.std (max w 0)) t)) (l.iso.symm_apply_apply z)
  exact (he x).symm.trans ((congrFun h i).trans (he y))

end Conjectures.Bsd.InitialWrapArc

end
end Joint

section Pair

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain

open Stage

/-- Slot order keeps the thickness inequality from Initial/Restriction. -/
def Restricts (t s : Stamp) : Prop := BandSub t.toBand s.toBand ∧ t.t ≤ s.t

structure Bifurcates (s t u : Stamp) : Prop where
  left : s.a = t.a
  mid : t.b = u.a
  right : u.b = s.b
  thick_l : t.t = s.t
  thick_r : u.t = s.t

namespace Bifurcates
variable {s t u : Stamp} (h : Bifurcates s t u)
include h

theorem lower : Restricts t s :=
  ⟨⟨h.left.le, by rw [h.mid, ← h.right]; exact u.lt.le⟩, h.thick_l.le⟩

theorem upper : Restricts u s :=
  ⟨⟨by rw [h.left, ← h.mid]; exact t.lt.le, h.right.le⟩, h.thick_r.le⟩

theorem width : s.width = t.width + u.width := by
  unfold Stamp.width Band.ell
  rw [Real.log_div s.pos'.ne' s.pos.ne', Real.log_div t.pos'.ne' t.pos.ne',
    Real.log_div u.pos'.ne' u.pos.ne', h.left,h.mid,h.right,h.thick_l,h.thick_r]
  ring

theorem nu : s.nu = t.nu + u.nu := by
  unfold Stamp.nu
  rw [h.left,h.mid,h.right,h.thick_l,h.thick_r]
  ring

end Bifurcates

theorem bisect (s : Stamp) :
    ∃ t u : Stamp, Bifurcates s t u ∧ t.toBand.mu = s.toBand.mu/2 ∧ u.toBand.mu = s.toBand.mu/2 := by
  let r := (s.a⁻¹ + s.b⁻¹) / 2
  have a := s.pos
  have b := s.pos'
  have h : s.b⁻¹ < s.a⁻¹ := (inv_lt_inv₀ b a).mpr s.lt
  have r0 : 0 < r := by unfold r; positivity
  have v : 0 < r⁻¹ := inv_pos.mpr r0
  have lo : s.a < r⁻¹ := (inv_lt_inv₀ v a).mp (by rw [inv_inv]; unfold r; linarith)
  have hi : r⁻¹ < s.b := (inv_lt_inv₀ b v).mp (by rw [inv_inv]; unfold r; linarith)
  refine ⟨⟨⟨s.a,r⁻¹,a,lo⟩, s.t,s.t_pos, hi.le.trans s.b_le⟩,
    ⟨⟨r⁻¹,s.b,v,hi⟩, s.t,s.t_pos, s.b_le.trans (mul_le_mul_of_nonneg_left lo.le (by norm_num))⟩,
    ⟨rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩ <;> simp [Band.mu,r] <;> ring

variable {D : Script} {S : SquareFull D}

/-- Only a distinguished restriction commutes with evaluation. The hot
projection is the real image of the radial map at a cut position. -/
structure Restriction (S : SquareFull D) where
  res {s t : S.menu} (h : Restricts t.val s.val) :
    Obj.Hom (S.slot s).obj (S.slot t).obj
  res_ev {s t : S.menu} (h : Restricts t.val s.val) (w : ℝ) :
    (res h).comp (S.ev s w) = S.ev t w
  res_act {s t : S.menu} (h : Restricts t.val s.val) {T : D.Bop} :
    scriptBopRat D T → (res h).comp ((S.slot s).act T) = ((S.slot t).act T).comp (res h)
  rhot {s t : S.menu} (h : Restricts t.val s.val) (v : FinPlace D.K) :
    Tower.Hom ((S.slot s).loc v) ((S.slot t).loc v)
  spec {s t : S.menu} (h : Restricts t.val s.val) (v : FinPlace D.K) :
    ((S.slot s).can 0).Spec ((S.slot t).can 0) (res h) v (rhot h v)
  onto {s t : S.menu} (h : Restricts t.val s.val) (v : FinPlace D.K) :
    ∀ y ∈ (S.slot t).base v, ∃ x ∈ (S.slot s).base v, rhot h v x = y
  radius (s : S.menu) (v : FinPlace D.K) (c : ℝ) :
    Tower.Hom ((S.slot s).loc v) ((S.slot s).loc v)
  sends_radius (s : S.menu) (v : FinPlace D.K) (c : ℝ) :
    (radius s v c).Sends ((S.slot s).base v) ((S.slot s).base v)
  through {s t : S.menu} (h : Restricts t.val s.val) (v : FinPlace D.K) (c : ℝ) (x) :
    rhot h v (radius s v c x) = radius t v c (rhot h v x)
  rad_ge (s : S.menu) (v : FinPlace D.K) {c : ℝ} :
    s.val.b ≤ c → radius s v c = ((S.slot s).loc v).id
  rad_le (s : S.menu) (v : FinPlace D.K) {c : ℝ} :
    c ≤ s.val.a → radius s v c = 0

namespace Restriction
variable (R : Restriction S) {s l r : S.menu}

/-- Pair.lean, with the two radial endpoint equations on the halves. -/
theorem rhot_pair (h : Bifurcates s.val l.val r.val) (v : FinPlace D.K) :
    ∀ y ∈ (S.slot l).base v, ∀ z ∈ (S.slot r).base v,
      ∃ x ∈ (S.slot s).base v, R.rhot h.lower v x = y ∧ R.rhot h.upper v x = z := by
  let c := l.val.b
  have left : R.radius l v c = ((S.slot l).loc v).id := R.rad_ge l v le_rfl
  have right : R.radius r v c = 0 := R.rad_le r v h.mid.le
  intro y hy z hz
  obtain ⟨a,ha,rfl⟩ := R.onto h.upper v z hz
  obtain ⟨b,hb,eb⟩ := R.onto h.lower v _
    (((S.slot l).base v).sg.sub_mem hy ((R.spec h.lower v).sends ha))
  refine ⟨_, ((S.slot s).base v).sg.add_mem (R.sends_radius s v c hb) ha, ?_, ?_⟩
  · rw [map_add,R.through h.lower,left,Tower.id_apply,eb]
    exact sub_add_cancel y (R.rhot h.lower v a)
  · rw [map_add,R.through h.upper,right,Tower.Hom.zero_apply,zero_add]

theorem res_scene {s t : S.menu} (h : Restricts t.val s.val) (X : S.Sections) :
    (R.res h).map (SquareFull.scene S X s) = SquareFull.scene S X t := by
  unfold SquareFull.scene
  rw [Obj.Hom.map_iSup]
  exact iSup_congr fun w => by rw [← Obj.Hom.comp_map, R.res_ev h]

theorem res_branch {s t : S.menu} (h : Restricts t.val s.val)
    (br : D.Br) (U : (S.slot s).obj.Cut) :
    (R.res h).map ((S.slot s).branch br U) =
      (S.slot t).branch br ((R.res h).map U) := by
  unfold BAction.branch BAction.pr
  rw [← Obj.Hom.comp_map, R.res_act h (sc_rat_proj D {br}), Obj.Hom.comp_map]
end Restriction

abbrev rateAt (S : SquareFull D) (s : S.menu) (v : FinPlace D.K) (U : (S.slot s).obj.Cut) :=
  (boardFlow (S.slot s).toBoard v).response ((S.slot s).red v U)

/-- Board rate estimates and the local response addition rule of ForkRate.
The latter takes a simultaneous lift, the two length identities, and stability. -/
structure FlowLaws (R : Restriction S) : Prop where
  bounds (s : S.menu) (v : FinPlace D.K) {X : (S.slot s).obj.Cut} :
    (S.slot s).Stable X →
    len X / s.val.b ≤ rateAt S s v X ∧ rateAt S s v X ≤ len X / s.val.a
  pair {s l r : S.menu} (hl : Restricts l.val s.val) (hr : Restricts r.val s.val)
      (v : FinPlace D.K) {X : (S.slot s).obj.Cut}
      {Y : (S.slot l).obj.Cut} {Z : (S.slot r).obj.Cut} :
    (∀ y ∈ (S.slot l).base v, ∀ z ∈ (S.slot r).base v,
      ∃ x ∈ (S.slot s).base v, R.rhot hl v x = y ∧ R.rhot hr v x = z) →
    (S.slot s).obj.vol = (S.slot l).obj.vol + (S.slot r).obj.vol →
    (R.res hl).map X ≤ Y → (R.res hr).map X ≤ Z → len X = len Y + len Z →
    (S.slot s).Stable X → (S.slot l).Stable Y → (S.slot r).Stable Z →
    rateAt S s v X = rateAt S l v Y + rateAt S r v Z

theorem radial_calibrate (R : Restriction S) (F : FlowLaws R) (all : S.menu = ⊤)
    (X : ∀ s : S.menu, (S.slot s).obj.Cut) (r : ℝ)
    (st : ∀ s, (S.slot s).Stable (X s)) (l : ∀ s, len (X s) = s.val.width * r)
    (send : ∀ {s t : S.menu} (h : Restricts t.val s.val), (R.res h).map (X s) ≤ X t)
    (s : S.menu) : (S.slot s).Cal (X s) := by
  refine ⟨st s, ?_⟩
  intro v
  refine ⟨boardFlow (S.slot s).toBoard v, fun _ => rfl, ?_⟩
  let f (s : S.menu) := |rateAt S s v (X s) - s.val.nu * r|
  have estimate (s : S.menu) (n : ℕ) : f s * 2^n ≤ s.val.toBand.mu * (s.val.width * r) := by
    induction n generalizing s with
    | zero =>
      rw [pow_zero,mul_one, ← l s]
      obtain ⟨a,b⟩ := F.bounds s v (st s)
      unfold f Band.mu
      rw [← stamp_rate_mul, mul_assoc, ← l s, abs_le]
      rw [div_eq_mul_inv] at a b
      have lo : s.val.b⁻¹ ≤ s.val.rate := (stampToParts s.val).inv_b_le_rate
      constructor
      · linarith [mul_le_mul_of_nonneg_right (stamp_rate_le_inv_a s.val) (len_nonneg (X s))]
      · linarith [mul_le_mul_of_nonneg_right lo (len_nonneg (X s))]
    | succ n ih =>
      obtain ⟨t₀,u₀,h₀,i₀,j₀⟩ := bisect s.val
      let t : S.menu := ⟨t₀, by rw [all]; trivial⟩
      let u : S.menu := ⟨u₀, by rw [all]; trivial⟩
      have h : Bifurcates s.val t.val u.val := h₀
      have i : t.val.toBand.mu = s.val.toBand.mu / 2 := i₀
      have j : u.val.toBand.mu = s.val.toBand.mu / 2 := j₀
      have pair := F.pair h.lower h.upper v (R.rhot_pair h v)
        (by rw [S.slot_vol, S.slot_vol, S.slot_vol, h.width]) (send h.lower) (send h.upper)
        (by rw [l,l,l,h.width,add_mul]) (st s) (st t) (st u)
      have e : f s ≤ f t + f u := by
        unfold f
        rw [pair,h.nu,add_mul,add_sub_add_comm]
        exact abs_add_le _ _
      have b := add_le_add (ih t) (ih u)
      rw [i,j] at b
      apply (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (2:ℝ)^(n+1))).trans
      rw [pow_succ,h.width]
      linarith
  change rateAt S s v (X s) = _
  rw [l, ← mul_assoc, stamp_rate_mul, ← sub_eq_zero, ← abs_eq_zero]
  by_contra h
  have p : 0 < f s := (abs_nonneg _).lt_of_ne (Ne.symm h)
  obtain ⟨n,b⟩ := pow_unbounded_of_one_lt (s.val.toBand.mu * (s.val.width * r) / f s) one_lt_two
  exact ((div_lt_iff₀' p).mp b).not_ge (estimate s n)

end Conjectures.Bsd.InitialWrapArc

end
end Pair

section TileBoard

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain

open W2 (RCPortal)
open W4.Play (lip)

/-- The positive and negative parts of Initial/TileBoard.warm_lo. -/
theorem warm_lo {H : Stage} {M : H.Motion} {X : Tower M}
    (L : X.Lat) (s : Stamp) (p : Nat.Primes) (warm : ℝ → Tower.Hom X X)
    (spanLat : ℝ → X.Lat)
    (onto : ∀ {d}, 0 ≤ d → (warm d).Onto L (spanLat d))
    (low : ∀ {d}, 0 ≤ d → spanLat d ≤ L.down (s.lo p d))
    (high : ∀ {d}, 0 ≤ d → L.down (-(s.lo p (-d))) ≤ spanLat d)
    (cancel : ∀ d x, warm d (warm (-d) x) = x) (d : ℝ) :
    (warm d).Sends L (L.down (s.lo p d)) := by
  rcases le_total 0 d with h|h
  · exact fun _ hx => low h ((onto h).sends hx)
  have z := neg_nonneg.mpr h
  have r : L ≤ (spanLat (-d)).down (s.lo p d) := by
    simpa [Tower.Lat.down_down, Tower.Lat.down_zero] using
      Tower.Lat.down_mono (s.lo p d) (high z)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := ((onto z).down (s.lo p d)).lift x (r hx)
  rw [cancel]
  exact hy

variable {u : Play} {S : SquareFull u.d} {P : RCPortal u.venue S.W}
  {M : StationMorphsLocal u S} {s : S.menu}

/-- The face and its reset have the same cold and reduction data.
Seeds use the original coats, independently of subsequent rebinding. -/
structure Tile (M : StationMorphsLocal u S) (P : RCPortal u.venue S.W) (s : S.menu) where
  label (m : Mode) : u.z.curve.Bundle (u.z.X (lip s.val)) (fun p => u.z.Y (lip s.val) p m)
  can : P.toDeck.Seed (label Mode.canon) (S.slot s).toFace
  sep : P.toDeck.Seed (label Mode.sep) ((S.slot s).toFace.reset (S.slot s).enf)
  same : sep.cold = can.cold
  slot_red (v : FinPlace u.d.K) (U : (u.z.X (lip s.val)).Sub) :
    (label Mode.sep).red (W1.std v.1) U = M.paint s.val v U
  change (v : FinPlace u.d.K) :
    (can.hot v).map (sep.hot v) (M.changeY s.val v) = ((S.slot s).loc v).id
  cold_act (T : u.d.Bop) :
    can.cold.map can.cold (u.playX (lip s.val) (M.repX s.val T)) = (S.slot s).act T
  flies {T : u.d.Bop} : (∀ σ, Op.Good u.d.n (T σ)) → ∀ v : FinPlace u.d.K,
    (label Mode.sep).Spec (label Mode.sep) (W1.std v.1)
      (u.playX (lip s.val) (M.repX s.val T))
      (u.playY (lip s.val) v.1 Mode.sep Mode.sep (M.repY s.val T v))
  agrees {T : u.d.Bop} : scriptBopRat u.d T → ∀ v : FinPlace u.d.K,
    (P.coat sep).bundle.Sync (P.coat sep).bundle ((S.slot s).act T) v ((S.slot s).hot v T)

namespace Tile
variable (t : Tile M P s)

theorem footprint (v : FinPlace u.d.K) (U : (u.z.X (lip s.val)).Sub) :
    (t.sep.hot v).Models (M.paint s.val v U) ((S.slot s).red v (t.can.cold.cut U)) := by
  intro _ _ a b
  have h := t.sep.red v U a b
  erw [t.slot_red, t.same] at h
  exact h

theorem playY {T : u.d.Bop} (h : ∀ σ, Op.Good u.d.n (T σ)) (v : FinPlace u.d.K) :
    (t.sep.hot v).map (t.sep.hot v) (u.playY (lip s.val) v.1 Mode.sep Mode.sep
      (M.repY s.val T v)) = (S.slot s).hot v T := by
  have g := P.sync₀ t.sep t.sep v (t.flies h v)
  erw [t.same, t.cold_act] at g
  exact g.unique (t.agrees (fun br => op_good_rat (h br)) v)

def slip : GaugeSlipLocal M P s.val (S.slot s).toFace (S.slot s).enf
    (S.slot s).toBAction (S.slot s).hot where
  cold := t.can.cold
  can := t.can.hot
  sep := t.sep.hot
  base_can := t.can.base
  base_sep := t.sep.base
  changeY := t.change
  red := t.footprint
  playX := t.cold_act
  playY := fun h v => t.playY h v

def book (T : ∀ s : S.menu, Tile M P s)
    (e : ∀ {s t : S.menu} (h : t.val.Thin s.val),
      (T s).can.cold.map (T t).can.cold (M.res h) = S.res s t) :
    GaugeBookLocal u S P M where
  slip i := (T i).slip
  res h := e h

end Tile
end Conjectures.Bsd.InitialWrapArc

end
end TileBoard

section Tracks

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain

open Stage Function

/-! Initial/Tracks. A strip may have an internal width different from its
standard width. The proofs below need only its volume, semistability,
and one faithful evaluation. They do not require a tape or a radix law. -/

variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {M : Menu}
  {P : ∀ s : M, Plate D W s.val}

structure Strip (P : ∀ s : M, Plate D W s.val) where
  B : W.Bundle
  ev (s : M) : Obj.Hom B.obj (P s).obj
  semistable : B.Semistable
  faithful : ∃ s, Injective (ev s)

namespace Strip
variable (X Y : Strip P) {T : D.R}

structure Align where
  iso : Obj.Iso X.B.obj Y.B.obj
  integral : X.B.Integral Y.B iso.hom
  eval (s : M) (a : X.B.obj) : Y.ev s (iso.hom a) = X.ev s a

structure Track (T : D.R) (f : Obj.Hom X.B.obj Y.B.obj) : Prop where
  integral : X.B.Integral Y.B f
  eval (s : M) : (Y.ev s).comp f = ((P s).vert T).comp (X.ev s)

theorem aligned_of_le {f : Obj.Hom X.B.obj Y.B.obj} (g : X.Track Y 1 f)
    (k : X.B.obj.vol = Y.B.obj.vol) : Nonempty (X.Align Y) := by
  have e (s a) : Y.ev s (f a) = X.ev s a := by
    have j := g.eval s
    rw [baction_vert_one (P s).toBAction] at j
    exact DFunLike.congr_fun j a
  have inj : Injective f := by
    obtain ⟨s,hs⟩ := X.faithful
    exact fun a b h => hs (by rw [← e, ← e, h])
  exact ⟨⟨⟨_, inj, hom_surjective_of_injective inj k⟩, g.integral, e⟩⟩

def Align.refl : X.Align X :=
  ⟨⟨X.B.obj.id, injective_id, surjective_id⟩, X.B.integral_id, fun _ _ => rfl⟩

def Align.flip {X Y : Strip P} (i : X.Align Y) : Y.Align X where
  iso := i.iso.symm
  integral := wc_fee_integral_inverse X.semistable Y.semistable i.integral
    i.iso.symm_apply_apply i.iso.apply_symm_apply
  eval s a := (i.eval s _).symm.trans (congrArg (Y.ev s) (i.iso.apply_symm_apply a))

theorem aligned (k : X.B.obj.vol = Y.B.obj.vol)
    (prefixMap : (∃ f, X.Track Y 1 f) ∨ (∃ f, Y.Track X 1 f)) : Nonempty (X.Align Y) := by
  rcases prefixMap with ⟨f,h⟩ | ⟨f,h⟩
  · exact X.aligned_of_le Y h k
  · exact (Y.aligned_of_le X h k.symm).map Align.flip

namespace Track
variable {X Y} {X' Y' : Strip P} {f : Obj.Hom X.B.obj Y.B.obj}

theorem ev_apply (h : X.Track Y T f) (s a) :
    Y.ev s (f a) = (P s).vert T (X.ev s a) :=
  DFunLike.congr_fun (h.eval s) a

theorem post (h : X.Track Y T f) (i : Y.Align Y') : X.Track Y' T (i.iso.hom.comp f) := by
  refine ⟨?_, fun s => Obj.Hom.ext fun a => (i.eval s _).trans (h.ev_apply s a)⟩
  have j := WC.Bundle.Fee.comp i.integral h.integral
  rw [zero_add] at j
  exact j

theorem sq {g : Obj.Hom X'.B.obj Y'.B.obj} (h : X.Track Y T f) (k : X'.Track Y' T g)
    (i : X.Align X') (j : Y.Align Y') (a) :
    j.iso.hom (f a) = g (i.iso.hom a) := by
  obtain ⟨s,b⟩ := Y'.faithful
  apply b
  rw [j.eval, h.ev_apply, k.ev_apply, i.eval]

end Track

theorem tracking (T : D.R) (h : ∃ Z : Strip P, (∃ f, X.Track Z T f) ∧
    Z.B.obj.vol = Y.B.obj.vol ∧ ((∃ g, Z.Track Y 1 g) ∨ (∃ g, Y.Track Z 1 g))) :
    ∃ f, X.Track Y T f := by
  obtain ⟨Z, ⟨f,hf⟩, k, p⟩ := h
  obtain ⟨i⟩ := Z.aligned Y k p
  exact ⟨_, hf.post i⟩

def band (S : SquareFull D) (w : ℝ) : Strip S.slot where
  B := S.V w
  ev s := S.ev s w
  semistable := S.neutral w
  faithful := by
    obtain ⟨s,h⟩ := cab_exists_long S.toCabinetFull w
    exact ⟨s, S.inj s h⟩

theorem scroll (S : SquareFull D) {w w' : ℝ} (h : Op.Good D.n T)
    (k : w + Op.cost D.n T ≤ w') :
    (band S w).Track (band S w') T (S.send T w w') :=
  ⟨S.send_integral h k, fun s => S.ev_send s h k⟩

end Strip
end Conjectures.Bsd.InitialWrapArc

end
end Tracks

section Wrap

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain

/-- Initial/Dyad.thicken, keeping the inequalities needed by WorldAndCuttingBuilder. -/
theorem thicken (s : Stamp) :
    ∃ t : Stamp, s.Thin t ∧ (∃ j : ℤ, t.t = 2 ^ j) ∧ t.t ≤ 2 * s.t ∧ s.a ≤ t.a := by
  obtain ⟨j,h,k⟩ := exists_mem_Ico_zpow s.t_pos (show (1:ℝ) < 2 by norm_num)
  let t := { s with t := 2^(j+1), t_pos := by positivity }
  have ht : t.t ≤ 2 * s.t := by
    change (2:ℝ)^(j+1) ≤ _
    rw [zpow_add₀ (by norm_num), zpow_one]
    linarith
  exact ⟨t, ⟨rfl, k.le⟩, ⟨j+1, rfl⟩, ht, le_rfl⟩

/-- The cost in SquareFull/STA/Width at a standard stamp, before rounding. -/
def tax (κ : ℝ) (s : Stamp) : ℝ :=
  (κ + 2) * (s.t * s.nu * Real.log (2 / s.toBand.ell))

/-- The broad upper bound in Fits has insufficient slack for the fixed ceiling.
Use the tangent to log at 10/3 and exp(-x) = exp(-x/2)^2 instead. -/
theorem self_bound {x : ℝ} (hx : 0 < x) (hl : x ≤ 1) :
    (1 - Real.exp (-x)) * Real.log (2 / x) ≤ 16 / 25 := by
  have h₀ : Real.log (10 / 3) ≤ 5 / 4 := by
    have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5 / 6)
    rw [show (10:ℝ) / 3 = 2 * 2 * (5 / 6) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have h₁ : Real.log (2 / x) ≤ 1 / 4 + (3 / 5) / x := by
    rw [show (2:ℝ) / x = 10 / 3 * ((3 / 5) / x) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < (3 / 5) / x by positivity)]
  have h₂ : 1 - Real.exp (-x) ≤ (1 - x / 4) * x := by
    have h := pow_le_pow_left₀ (show 0 ≤ -x / 2 + 1 by linarith)
      (Real.add_one_le_exp (-x / 2)) 2
    rw [sq (Real.exp _), ← Real.exp_add, show -x / 2 + -x / 2 = -x by ring] at h
    nlinarith
  have h₃ : 0 ≤ Real.log (2 / x) :=
    Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
  calc
    _ ≤ (1 - x / 4) * x * (1 / 4 + (3 / 5) / x) :=
      mul_le_mul h₂ h₁ h₃ (mul_nonneg (by linarith) hx.le)
    _ = (1 - x / 4) * (x / 4 + 3 / 5) := by field_simp
    _ ≤ 16 / 25 := by nlinarith [sq_nonneg (x - 4 / 5)]

theorem tax_le {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ) (s : Stamp) :
    tax κ s ≤ 2 / 3 * ceilingFixed κ s := by
  have ha := s.pos
  have hb := s.pos'
  have hl : s.toBand.ell ≤ 1 := by
    apply (Real.log_le_sub_one_of_pos (div_pos hb ha)).trans
    linarith [(div_le_iff₀ ha).mpr s.b_le]
  have hl' := self_bound s.toBand.ell_pos hl
  rw [Real.exp_neg, Band.ell, Real.exp_log (div_pos hb ha)] at hl'
  calc
    _ = (κ + 2) * (s.t ^ 2 / s.a) *
        ((1 - (s.b / s.a)⁻¹) * Real.log (2 / Real.log (s.b / s.a))) := by
      unfold tax Stamp.nu Band.ell
      field_simp
    _ ≤ (κ + 2) * (s.t ^ 2 / s.a) * (16 / 25) :=
      mul_le_mul_of_nonneg_left hl' (mul_nonneg (by linarith) (by positivity))
    _ = ((κ + 2) * (16 / 25)) * (s.t ^ 2 / s.a) := by ring
    _ ≤ (2 / 3 * (κ + 1)) * (s.t ^ 2 / s.a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 / 3 * ceilingFixed κ s := by unfold ceilingFixed factorFixed; ring

theorem ceiling_mono {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ) {s t : Stamp}
    (h : t.Thin s) : ceilingFixed κ t ≤ ceilingFixed κ s := by
  have ha : t.a = s.a := congrArg Band.a h.1
  unfold ceilingFixed
  rw [ha]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.t_pos.le h.2 2) (factorFixed_pos hκ).le)
    s.pos.le

/-- Old mass, restriction and row are three separate charges. -/
theorem dress_bound {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ) {s t : Stamp}
    (h : t.Thin s) {old m : ℝ} (hOld : old ≤ tax κ t)
    (hd : m ≤ old + (tax κ t + tax κ s)) :
    m ≤ ceilingFixed κ t + ceilingFixed κ s := by
  linarith [tax_le hκ s, tax_le hκ t, ceiling_mono hκ h]

theorem ordinary_le {D : Script} {S : SquareFull D} {κ : ℝ} (hκ : (10 ^ 12 : ℝ) ≤ κ)
    {s : Stamp} (hs : CoreStamp s) (t : S.menu) (ht : t.val.Thin s)
    (hu : ((S.slot t).can 0).mass ≤ 6 * ceilingFixed κ t.val) :
    S.toCabinetFull.ordinary t ≤ overheadFixed κ * s.t := by
  have ha : t.val.a = s.t := (congrArg Band.a ht.1).trans hs.1
  have hℓ : t.val.toBand.ell = 1 / 10 := (congrArg Band.ell ht.1).trans hs.2
  have hw : t.val.width ≤ s.t := by
    rw [Stamp.width, hℓ]
    linarith [ht.2, t.val.t_pos]
  have hn : t.val.nu ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left
      (sub_le_self (t.val.a⁻¹) (inv_nonneg.mpr t.val.pos'.le)) t.val.t_pos.le
    exact h.trans (by rw [ha, ← div_eq_mul_inv]; exact (div_le_one s.t_pos).mpr ht.2)
  have hc := (ceiling_mono hκ ht).trans_eq
    (show ceilingFixed κ s = factorFixed κ * s.t by
      rw [ceilingFixed, hs.1]; have := s.t_pos; field_simp)
  have he := plate_mass_width (S.slot t) 0 t.val.width
  rw [sub_zero, S.slot_vol, stamp_rate_mul t.val] at he
  unfold CabinetFull.ordinary overheadFixed
  linarith [mul_le_mul_of_nonneg_left hn (stamp_width_pos t.val).le]


open W2 (RCPortal HPrime)
open Stage
variable {u : Play} {W : WC (scriptWt u.d)} [W.Sound] {P : RCPortal u.venue W}
  {s t : Stamp}

/-- Pole data on the resident curve. No WC charge is supplied by the caller. -/
structure PoleData (P : RCPortal u.venue W) (A B : W.Bundle)
    (f : Obj.Hom A.obj B.obj) (k : ℝ) where
  X : u.z.C.Obj
  Y : u.z.C.Obj
  X' : HPrime → u.z.H.Obj
  Y' : HPrime → u.z.H.Obj
  a : u.z.curve.Bundle X X'
  b : u.z.curve.Bundle Y Y'
  src : P.Link a A
  tgt : P.Link b B
  arrow : W2.HX.HXSys.Obj.Hom X Y
  map_eq : src.cold.map tgt.cold arrow = f
  pole : W1.AlmostLE 2 (a.pole b arrow).val (u.z.G.ofReal k).val

theorem PoleData.fee {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {k : ℝ}
    (q : PoleData P A B f k) : A.Fee B f k := by
  have h := P.fee₀ q.src.toSeed q.tgt.toSeed q.arrow q.pole
  have e := WC.Bundle.Fee.comp q.tgt.matchCoat.inv
    (WC.Bundle.Fee.comp h q.src.matchCoat.integral)
  rw [zero_add, add_zero] at e
  rw [← q.map_eq]
  exact e

/-- The initial canonical page only has to control the standard part of degrees. -/
structure Canonical (P : RCPortal u.venue W) (Q : Plate u.d W t) where
  X : u.z.C.Obj
  X' : HPrime → u.z.H.Obj
  a : u.z.curve.Bundle X X'
  l : P.Link a (Q.can 0)
  bias_nonneg : 0 ≤ P.bias₀ l.toSeed
  can_upper : ∀ U r, NSA.HasSt (a.d U) r → r ≤ tax u.κ t

theorem upper_zero_old {Q : Plate u.d W t} (c : Canonical P Q) :
    (Q.can 0).mass ≤ tax u.κ t := by
  let A := (P.coat c.l.toSeed).bundle
  obtain ⟨U, -, h⟩ := P.attain₀ c.l.toSeed (wc_deg_top A)
  have ha := (le_add_of_nonneg_right c.bias_nonneg).trans (c.can_upper U _ h)
  have g := wc_fee_grade c.l.matchCoat.integral ⊤ ⊥
  erw [Obj.Hom.id_comap, Obj.Hom.id_map, inf_bot_eq, sup_bot_eq,
    WC.Bundle.deg_bot, WC.Bundle.deg_bot, wc_deg_top, wc_deg_top,
    zero_add, add_zero, WithBot.coe_zero, add_zero, WithBot.coe_le_coe] at g
  exact g.trans ha

theorem res_fee {Q : Plate u.d W t} {A : Plate u.d W s} {f : Obj.Hom A.obj Q.obj}
    {w : ℝ} (q : PoleData P (A.sep w) (Q.sep w) f (tax u.κ t)) :
    (A.sep w).Fee (Q.sep w) f (tax u.κ t) := q.fee

/-- The labelled product in Port.fee_blocks can be a different realization
from WC.pi. Its columns, one per branch, are integral. -/
structure Stripe (P : RCPortal u.venue W) (Q : Plate u.d W s) (w : ℝ) where
  target : W.Bundle
  row : Obj.Hom target.obj Q.obj
  stripe_pole : PoleData P target (Q.sep w) row (tax u.κ s)
  col (i : u.d.Br) : Obj.Hom Q.obj target.obj
  integral (i : u.d.Br) : (Q.sep w).Integral target (col i)
  proj (i : u.d.Br) : row.comp (col i) = Q.pr {i}

theorem fee_row {Q : Plate u.d W s} {w : ℝ} (q : Stripe P Q w) :
    (plateCopies Q w).Fee (Q.sep w) (plateBranches Q) (tax u.κ s) := by
  classical
  let e := fun i => (q.col i).comp (Obj.eval (fun _ : u.d.Br => Q.obj) i)
  have h : (plateCopies Q w).Integral q.target (∑ i, e i) := by
    refine wc_integral_sum Finset.univ fun i _ => ?_
    have hi := WC.Bundle.Fee.comp (q.integral i)
      (WC.Bundle.integral_eval (fun _ : u.d.Br => Q.sep w) i)
    rw [add_zero] at hi
    exact hi
  have he : q.row.comp (∑ i, e i) = plateBranches Q := by
    refine Obj.Hom.ext fun x => ?_
    rw [Obj.Hom.comp_apply, Obj.Hom.sum_apply, map_sum, plateBranches_apply]
    exact Finset.sum_congr rfl (fun i _ => DFunLike.congr_fun (q.proj i) (x i))
  have k := WC.Bundle.Fee.comp q.stripe_pole.fee h
  rw [add_zero] at k
  rw [← he]
  exact k

/-- Inputs are pre-rebinding plates. The restriction data are needed only
on equal bands, and the row calculation only at dyadic thickness. -/
structure Loom (P : RCPortal u.venue W) where
  old (s : Stamp) : Plate u.d W s
  can (s : Stamp) : Canonical P (old s)
  res {s t : Stamp} (h : t.Thin s) : Obj.Hom (old s).obj (old t).obj
  cloth {s t : Stamp} (h : t.Thin s) : PlateClothFixed (old s) (old t) (res h)
  slot_res {s t : Stamp} (h : t.Thin s) (w : ℝ) :
    PoleData P ((old s).sep w) ((old t).sep w) (res h) (tax u.κ t)
  stripes : W5.Play.Paid u → ∀ s : Stamp, (∃ j : ℤ, s.t = 2 ^ j) → ∀ w, Stripe P (old s) w

structure Wrap (L : Loom P) (t : Stamp) where
  thick : Stamp
  thin : t.Thin thick
  dyad : ∃ j : ℤ, thick.t = 2 ^ j
  t_le : thick.t ≤ 2 * t.t
  a_ge : t.a ≤ thick.a
  dress : PlateDressFixed (L.old thick) (L.old t) (L.res thin)

namespace Loom
variable (L : Loom P)

set_option maxHeartbeats 700000 in
theorem bill (p : W5.Play.Paid u) (h : t.Thin s) (hd : ∃ j : ℤ, s.t = 2 ^ j) (w : ℝ) :
    (plateCopies (L.old s) w).Fee ((L.old t).sep w)
      ((L.res h).comp (plateBranches (L.old s))) (tax u.κ t + tax u.κ s) :=
  WC.Bundle.Fee.comp (res_fee (A := L.old s) (Q := L.old t) (w := w) (f := L.res h)
    (L.slot_res h w)) (fee_row (Q := L.old s) (w := w) (L.stripes p s hd w))

theorem wrap (p : W5.Play.Paid u) (t : Stamp) : Nonempty (Wrap L t) := by
  obtain ⟨s, h, dyad, bound, a⟩ := thicken t
  obtain ⟨d⟩ := (L.cloth h).dress (fun w => ⟨_, L.bill p h dyad w⟩)
  exact ⟨⟨s,h,dyad,bound,a,d⟩⟩

end Loom

namespace Wrap
variable {L : Loom P} (x : Wrap L t)

theorem wrap_dress (p : W5.Play.Paid u) :
    (x.dress.plate.can 0).mass ≤ ceilingFixed u.κ t + ceilingFixed u.κ x.thick :=
  dress_bound u.big x.thin (upper_zero_old (L.can t))
    (x.dress.mass (L.bill p x.thin x.dyad 0))

theorem upper_zero (p : W5.Play.Paid u) :
    (x.dress.plate.can 0).mass ≤ 6 * ceilingFixed u.κ t :=
  upper_zero_of_wrap (x.wrap_dress p) (ceilingFixed_dyad u.big x.t_le x.a_ge)

theorem fullFixed : PlateFullFixed u.d x.dress.plate := x.dress.fullFixed

end Wrap
end Conjectures.Bsd.InitialWrapArc

end
end Wrap

section Screening

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain


open W2 (RCPortal)
open W5 (ThinBoundFull)
open W6 (StampTiles ShowUpstreamFull)

/-! ShowCurtain.WorldAndCuttingEvidence and ScreeningFixed with the
restriction order of Initial/Restriction. Only the four occurrences governing
restriction maps need the thickness premise. The lens keeps BandSub. -/
structure Builder (u : Play) (_paid : W5.Play.Paid u) where
  sq : SquareFull u.d
  menu_top : sq.menu = ⊤
  rc : RCPortal u.venue sq.W
  morphs : StationMorphsLocal u sq
  book : GaugeBookLocal u sq rc morphs
  -- Use the fixed embedding index on each branch.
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
  res_hom {s t : sq.menu} (h : Restricts t.val s.val) :
    (sq.slot s).obj.Hom (sq.slot t).obj
  res_scene {s t : sq.menu} (h : Restricts t.val s.val) (X : sq.Sections) :
    (res_hom h).map (SquareFull.scene sq X s) = SquareFull.scene sq X t
  res_branch {s t : sq.menu} (h : Restricts t.val s.val) (br : u.d.Br)
      (U : (sq.slot s).obj.Cut) :
    (res_hom h).map ((sq.slot s).branch br U) =
      (sq.slot t).branch br ((res_hom h).map U)
  radial_calibrate (Y : ∀ s : sq.menu, (sq.slot s).obj.Cut) (r : ℝ)
      (hst : ∀ s, (sq.slot s).Stable (Y s))
      (hlen : ∀ s, len (Y s) = s.val.width * r)
      (hsend : ∀ {s t : sq.menu} (h : Restricts t.val s.val),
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

namespace Builder
variable {u : Play} {paid : W5.Play.Paid u} (B : Builder u paid)

/-- Zero-weight upper bound proved unconditionally from `wrap_dress` + `ceilingFixed_dyad`. -/
theorem upper_zero (t : B.sq.menu) : ((B.sq.slot t).can 0).mass ≤ 6 * ceilingFixed u.κ t.val :=
  upper_zero_of_wrap (B.wrap_dress t)
    (ceilingFixed_dyad u.big (B.wrap_t_le t) (B.wrap_a_ge t))

/-- Exact `W5.ThinBoundFull B.sq (overheadFixed u.κ)` witness for `CuttingV4`. -/
theorem thinBound : ThinBoundFull B.sq (overheadFixed u.κ) :=
  fun {_s} hs t ht => B.ordinary_le hs t ht

theorem all_mem (s : Stamp) : s ∈ B.sq.menu :=
  B.menu_top.symm ▸ trivial

/-- `Initial/Shell.lean:47-72`: full verbatim shell detection proof via `StampTiles`. -/
theorem shell (T : TapeFull B.sq) (hT : T.Valid) (v : FinPlace u.d.K)
    {l : List B.sq.menu} {a t : ℝ} (ha : 0 < a)
    (hl : StampTiles t a (a * v.1.val) (l.map Subtype.val))
    {d : ℝ} (hd : 0 < d) (h : d < t * Real.log v.1.val) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℝ, d ≤ w → ∀ x ∈ (B.sq.V w).base v,
      (∀ s ∈ l, (B.sq.V w).hot ((B.sq.slot s).can w) (B.sq.ev s w) v x ∈
        ((B.sq.slot s).base v).down r) →
      (B.sq.V w).hot (B.sq.V d) (T.digit v.1 d w) v x ∈ ((B.sq.V d).base v).down r := by
  have hb : 0 < a * v.1.val := mul_pos ha (by exact_mod_cast v.1.prop.pos)
  obtain ⟨r, hr, hmarg⟩ := shell_margin hb h
  refine ⟨r, hr, fun w hw x hx k => ?_⟩
  obtain ⟨cut, orb, _, hdig, hends, hdiff, harc⟩ := B.shell_splice T hT v hd.le hw
  rw [hdig x hx]
  let L := ((B.sq.V d).base v).down r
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
theorem radial (X : B.sq.Sections) (br : u.d.Br) {r : ℝ}
    (hl : ∀ s, len ((B.sq.slot s).branch br (SquareFull.scene B.sq X s)) = s.val.width * r)
    (hs : ∀ s, (B.sq.slot s).Stable ((B.sq.slot s).branch br (SquareFull.scene B.sq X s))) :
    ∀ s, (B.sq.slot s).Cal ((B.sq.slot s).branch br (SquareFull.scene B.sq X s)) := by
  let Y : ∀ s : B.sq.menu, (B.sq.slot s).obj.Cut :=
    fun s => (B.sq.slot s).branch br (SquareFull.scene B.sq X s)
  exact B.radial_calibrate Y r hs hl fun {s t} h => by
    apply le_of_eq
    change (B.res_hom h).map ((B.sq.slot s).branch br (SquareFull.scene B.sq X s)) =
      (B.sq.slot t).branch br (SquareFull.scene B.sq X t)
    rw [B.res_branch h br, B.res_scene h X]

/-- `Initial/Cutting.lean:37-41`: mass upper bound using `FsCharged.plate_mass_width`! -/
theorem upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : B.sq.menu) (w : ℝ),
      ((B.sq.slot s).can w).mass ≤ w * s.val.nu + C * s.val.t ^ 2 / s.val.a := by
  refine ⟨6 * factorFixed u.κ, mul_pos (by norm_num) (factorFixed_pos u.big), fun s w => ?_⟩
  have hmw := plate_mass_width (B.sq.slot s) 0 w
  rw [sub_zero, B.sq.slot_vol s, stamp_rate_mul s.val] at hmw
  rw [hmw, add_comm _ (w * s.val.nu)]
  have hup := B.upper_zero s
  unfold ceilingFixed at hup
  have heq : 6 * (factorFixed u.κ * s.val.t ^ 2 / s.val.a) =
      6 * factorFixed u.κ * s.val.t ^ 2 / s.val.a := by ring
  linarith [hup, heq]

/-- `Initial/Lens.lean:38-72`: vanishing-depth implication constructing the exact `Stamp r`. -/
theorem lens (v : FinPlace u.d.K) (s t : B.sq.menu)
    (ha : s.val.a ≤ v.1.val * t.val.a)
    (hb : v.1.val * t.val.b ≤ s.val.b)
    (ht : t.val.t ≤ s.val.t) {w : ℝ} (hw : 0 ≤ w) :
    ∀ x ∈ (B.sq.V w).base v,
      (B.sq.V w).hot ((B.sq.slot s).can w) (B.sq.ev s w) v x = 0 →
      (B.sq.V w).hot ((B.sq.slot t).can w) (B.sq.ev t w) v x ∈ ((B.sq.slot t).base v).down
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
  let r : B.sq.menu := ⟨rStamp, B.all_mem rStamp⟩
  have hrs : BandSub r.val.toBand s.val.toBand := ⟨ha, hb⟩
  exact B.lens_transfer v s t r rfl rfl rfl hrs hw

/-- `Initial/Joint.lean:20-53`: joint injectivity across pairwise apart slots. -/
theorem joint {n : ℕ} (s : Fin n → B.sq.menu)
    (hp : Pairwise (fun i j => (s i).val.Apart (s j).val))
    {w : ℝ} (hw : w = ∑ i, (s i).val.width) :
    ∀ x, (∀ i, B.sq.ev (s i) w x = 0) → x = 0 := by
  intro x hx
  apply B.joint_inj s hp hw
  funext i
  change B.sq.ev (s i) w x = B.sq.ev (s i) w 0
  rw [map_zero]
  exact hx i

/-- Full verbatim `Conjectures.Bsd.ShaInitialV2.W6.ShowUpstreamFull B.sq` from `Builder`! -/
theorem screeningUpstream : ShowUpstreamFull B.sq where
  all := B.all_mem
  shell := fun T hT v _ _ _ ha hl _ hd hd_lt => B.shell T hT v ha hl hd hd_lt
  radial := fun X br _ hl hs => B.radial X br hl hs
  upper := B.upper
  lens := fun v s t ha hb ht _ hw => B.lens v s t ha hb ht hw
  joint := fun s hp _ hw => B.joint s hp hw

/-- End-to-end `W2eScriptFixed.SquareFull.DenseFixed` directly from `PNT.Effective` +
`Builder`, bypassing BOTH `I04.scriptG` AND `I04.scriptBopIntegralAt` bugs! -/
theorem denseFixed_w2e_of_effective [TapeTheoryFull]
    (heff : ShowTheoryParts.PNT.Effective) :
    Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.DenseFixed B.sq
      (B.sq.Frugal B.sq.tape) (fun s X => B.sq.scene (B.sq.tape.sat X) s) :=
  area_dense_w2e_of_effective heff B.fullFixed B.screeningUpstream

end Builder

theorem world_and_cutting_bundle [TapeTheoryFull]
    (heff : ShowTheoryParts.PNT.Effective)
    (u : Play) (paid : W5.Play.Paid u)
    (B : Builder u paid) :
    B.sq.menu = ⊤ ∧
    (∀ s : B.sq.menu, PlateFullFixed u.d (B.sq.slot s)) ∧
    ThinBoundFull B.sq (overheadFixed u.κ) ∧
    ShowUpstreamFull B.sq ∧
    Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.DenseFixed B.sq
      (B.sq.Frugal B.sq.tape) (fun s X => B.sq.scene (B.sq.tape.sat X) s) :=
  ⟨B.menu_top, B.fullFixed, B.thinBound, B.screeningUpstream, B.denseFixed_w2e_of_effective heff⟩

end Conjectures.Bsd.InitialWrapArc

end
end Screening

section Splice

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain


open Function Stage
open W2
open W2.HX (HXSys Sig)

section Transport
variable {G : W1.Scale} {κ : Sig G} {C : HXSys G κ} {D : Stage}
  {P : RC.Cold C D} {X Y Z : C.Obj} {A B F : D.Obj}

theorem map_pin (l : P.Link X A) (m : P.Link Y B) (f : HXSys.Obj.Hom X Y)
    (a : X.El (RC.here G)) : l.map m f (l.pin a) = m.pin (f a) := by
  change m.iso.hom (f (l.iso.symm.hom (l.iso.hom a))) = m.iso.hom (f a)
  exact congrArg (fun y : X.El (RC.here G) => m.iso.hom (f y)) (l.iso.symm_apply_apply a)

/-- SectionPage.vx_radix, transported from the two internal maps at the
actual observation. This lemma is independent of CabinetFull.radix. -/
theorem vx_radix (l : P.Link X A) (m : P.Link Y B) (n : P.Link Z F)
    (f : HXSys.Obj.Hom X Z) (g : HXSys.Obj.Hom Y Z)
    (h : Bijective (fun a : X.El (RC.here G) × Y.El (RC.here G) => f a.1 + g a.2)) :
    Bijective (fun a : A.α × B.α => l.map n f a.1 + m.map n g a.2) := by
  have he (a : X.El (RC.here G)) (b : Y.El (RC.here G)) :
      l.map n f (l.pin a) + m.map n g (m.pin b) = n.pin (f a + g b) := by
    rw [map_pin, map_pin, map_add]
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    obtain ⟨a,rfl⟩ := l.pin.surjective a
    obtain ⟨b,rfl⟩ := m.pin.surjective b
    obtain ⟨c,rfl⟩ := l.pin.surjective c
    obtain ⟨d,rfl⟩ := m.pin.surjective d
    have hh : (a,b) = (c,d) := h.1 (n.pin.injective ((he a b).symm.trans (e.trans (he c d))))
    cases hh
    rfl
  · intro z
    obtain ⟨z,rfl⟩ := n.pin.surjective z
    obtain ⟨⟨a,b⟩,rfl⟩ := h.2 z
    exact ⟨(l.pin a,m.pin b), he a b⟩
end Transport

section Span
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
  {A B C : W.Bundle} {v : V}

theorem sync_rightInverse {f : Obj.Hom A.obj B.obj} {g : Obj.Hom B.obj A.obj}
    {f' : Tower.Hom (A.loc v) (B.loc v)} {g' : Tower.Hom (B.loc v) (A.loc v)}
    (a : A.Sync B f v f') (b : B.Sync A g v g') (k : RightInverse g f) :
    RightInverse g' f' := by
  have e : f.comp g = B.obj.id := Obj.Hom.ext k
  have h := a.comp b
  rw [e] at h
  exact fun x => DFunLike.congr_fun (h.unique (B.spec_id v).sync) x

/-- Initial/Spanning, including the integral inverse on the product. -/
theorem spanning (ha : A.Semistable) (hb : B.Semistable) (hc : C.Semistable)
    {f : Obj.Hom A.obj C.obj} {g : Obj.Hom B.obj C.obj}
    {f' : Tower.Hom (A.loc v) (C.loc v)} {g' : Tower.Hom (B.loc v) (C.loc v)}
    (i : A.Integral C f) (j : B.Integral C g)
    (h : A.Sync C f v f') (k : B.Sync C g v g')
    (bij : Bijective (fun a : A.obj.α × B.obj.α => f a.1 + g a.2)) (c : C.loc v) :
    ∃ a b, f' a + g' b = c := by
  let r : Obj.Iso (A.prod B).obj C.obj :=
    ⟨f.comp (Obj.fst A.obj B.obj) + g.comp (Obj.snd A.obj B.obj), bij.1, bij.2⟩
  let s := f'.comp (Tower.fst (A.loc v) (B.loc v)) + g'.comp (Tower.snd (A.loc v) (B.loc v))
  have rs : (A.prod B).Sync C r.hom v s :=
    (h.comp (A.spec_fst B v).sync).add (k.comp (A.spec_snd B v).sync)
  have m : (A.prod B).Integral C r.hom := by
    have h₀ := WC.Bundle.Fee.add (WC.Bundle.Fee.comp i (A.integral_fst B))
      (WC.Bundle.Fee.comp j (A.integral_snd B))
    simp only [zero_add] at h₀
    exact h₀
  have n : C.Integral (A.prod B) r.symm.hom :=
    wc_fee_integral_inverse (wc_semistable_prod ha hb) hc m r.symm_apply_apply r.apply_symm_apply
  obtain ⟨x,hx⟩ := (sync_rightInverse rs (WC.Bundle.Fee.specialize n v).sync
    r.apply_symm_apply).surjective c
  exact ⟨x.1,x.2,hx⟩
end Span

namespace Splice
variable {D : Script} {S : SquareFull D} {d w : ℝ}

/-- The cold direct sum for canonical strips. The separate vx_radix lemma
above can establish the radix condition before a square has been built. -/
theorem bijective (S : SquareFull D) (q : Nat.Primes) (hd : 0 ≤ d) (hw : d ≤ w) :
    Bijective (fun a : (S.V d).obj.α × (S.V (w-d)).obj.α =>
      S.send 1 d w a.1 + S.send (scriptPow D q d) (w-d) w a.2) := by
  let f := S.send 1 d w
  let g := S.send (scriptPow D q d) (w-d) w
  let F : Obj.Hom (Obj.prod (S.V d).obj (S.V (w-d)).obj) (S.V w).obj :=
    f.comp (Obj.fst _ _) + g.comp (Obj.snd _ _)
  have hs : Surjective F := by
    intro x
    have e : f.range ⊔ g.range = ⊤ :=
      sq_radix_sup S q hd (sub_nonneg.mpr hw) (add_sub_cancel d w).symm
    have hx : x ∈ (⊤ : (S.V w).obj.Cut) := Obj.Cut.mem_top
    rw [← e] at hx
    obtain ⟨_,ha,_,hb,h⟩ := Obj.Cut.mem_sup.mp hx
    obtain ⟨a,rfl⟩ := Obj.Hom.mem_range.mp ha
    obtain ⟨b,rfl⟩ := Obj.Hom.mem_range.mp hb
    exact ⟨(a,b),h⟩
  have hj : Injective F := by
    have h := F.len_map ⊤
    rw [Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr hs, AR.gap_eq,
      top_inf_eq, Obj.len_top, Obj.len_top, Obj.vol_prod, sq_V_vol_eq S hd,
      sq_V_vol_eq S (sub_nonneg.mpr hw), sq_V_vol_eq S (hd.trans hw)] at h
    exact Obj.Hom.ker_eq_bot.mp (eq_of_len_eq bot_le (by rw [Obj.Cut.len_bot]; linarith)).symm
  exact ⟨hj,hs⟩

theorem radix {A : Stage} {X Y Z : A.Obj}
    {f : Obj.Hom X Z} {g : Obj.Hom Y Z}
    (h : Injective (fun a : X.α × Y.α => f a.1 + g a.2)) :
    f.range ⊓ g.range = ⊥ := by
  refine le_bot_iff.mp (fun a ha => ?_)
  obtain ⟨l,r⟩ := Obj.Cut.mem_inf.mp ha
  obtain ⟨x,rfl⟩ := Obj.Hom.mem_range.mp l
  obtain ⟨y,hy⟩ := Obj.Hom.mem_range.mp r
  have e : ((x,0) : X.α × Y.α) = (0,y) :=
    h (show f x + g 0 = f 0 + g y by simp [hy])
  have x0 := congrArg Prod.fst e
  exact Obj.Cut.mem_bot.mpr (by rw [show x = 0 from x0, map_zero])

/-- The digit is determined on all hot elements by its values on both pieces. -/
theorem digit (T : TapeFull S) (hT : T.Valid) (v : FinPlace D.K)
    (hd : 0 ≤ d) (hw : d ≤ w)
    (cut : Tower.Hom ((S.V w).loc v) ((S.V d).loc v))
    (pre : Tower.Hom ((S.V d).loc v) ((S.V w).loc v))
    (hop : Tower.Hom ((S.V (w-d)).loc v) ((S.V w).loc v))
    (hp : (S.V d).Sync (S.V w) (S.send 1 d w) v pre)
    (hq : (S.V (w-d)).Sync (S.V w) (S.send (scriptPow D v.1 d) (w-d) w) v hop)
    (cp : ∀ a, cut (pre a) = a) (cq : ∀ b, cut (hop b) = 0)
    (c : (S.V w).loc v) :
    (S.V w).hot (S.V d) (T.digit v.1 d w) v c = cut c := by
  have dg := (WC.Bundle.Fee.specialize (hT.digit_integral v.1 d w) v).sync
  have p := dg.comp hp
  rw [hT.digit_prefix v.1 d hw, hT.digit_self] at p
  have p' := p.unique ((S.V d).spec_id v).sync
  have q := dg.comp hq
  have eq : (T.digit v.1 d w).comp (S.send (scriptPow D v.1 d) (w-d) w) = 0 := by
    refine Obj.Hom.ext fun b => ?_
    change T.digit v.1 d w (S.send (scriptPow D v.1 d) (w-d) w b) = 0
    rw [← Obj.Hom.mem_ker]
    rw [hT.digit_ker _ hd]
    exact Obj.Hom.mem_range.mpr ⟨b,rfl⟩
  rw [eq] at q
  have q' := q.unique (WC.Bundle.spec_zero _ _ _).sync
  have ip := (Strip.scroll S (op_is_good_one D) (sc_wc_one D hw)).integral
  have iq := (Strip.scroll S (op_good_qpow v.1 hd).1
    (script_wc_pow v.1 hd (sub_add_cancel w d).le)).integral
  obtain ⟨a,b,rfl⟩ := spanning (S.neutral d) (S.neutral (w-d)) (S.neutral w) ip iq hp hq
    (bijective S v.1 hd hw) c
  rw [map_add, map_add cut, cp, cq, ← Tower.Hom.comp_apply, p',
    ← Tower.Hom.comp_apply, q']
  rfl

end Splice
end Conjectures.Bsd.InitialWrapArc

end
end Splice

section Lens

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain

open W2
open W2.HX (HXSys Obs Sig)
open W2.HX.HXSys.Obj
open W2.HX.HXSys.Obj.Sub

open W4 (Slot HB)
open W4.Play (lip)

variable {u : Play} {S : SquareFull u.d} {P : RCPortal u.venue S.W}
  {M : StationMorphsLocal u S} {B : GaugeBookLocal u S P M}

/-- The standard k-th prime shift of Rectangle/Symbols. -/
structure Pairing (u : Play) (t r : Stamp) (p : Nat.Primes) (k : ℕ) : Prop where
  low : u.z.Live (lip t)
  high : u.z.Live (lip r)
  has : u.z.Has (W1.std p)
  pos : 0 < k
  left : r.a = (p.val : ℝ) ^ k * t.a
  right : r.b = (p.val : ℝ) ^ k * t.b

theorem lip_live (u : Play) (t : Stamp) : u.z.Live (lip t) := by
  unfold W4.Params.Live Slot.a Slot.I HB.a Slot.t lip
  simp only [W1.std, NSA.hyMap_std]
  exact ⟨ScaleExt.mod_mem (ScaleExt.std_mem _ _),
    ScaleExt.mod_mem (inv_mem (ScaleExt.std_mem _ _)), ScaleExt.mod_mem (ScaleExt.std_mem _ _)⟩

theorem lip_mono {s r : Stamp} (h : BandSub r.toBand s.toBand) (k : r.t ≤ s.t) :
    lip r ≤ lip s := by
  rw [Slot.le_def, HB.subset_iff]
  unfold Slot.I Slot.t HB.a HB.b lip
  simp only [W1.std, NSA.hyMap_std]
  exact ⟨⟨NSA.std_strictMono.monotone h.1, NSA.std_strictMono.monotone h.2⟩,
    NSA.std_strictMono.monotone k⟩

theorem pair_one (u : Play) {t r : Stamp} {p : Nat.Primes}
    (ha : r.a = p.val * t.a) (hb : r.b = p.val * t.b) :
    Pairing u t r p 1 := by
  refine ⟨lip_live u t, lip_live u r, ?_, one_pos, by rwa [pow_one], by rwa [pow_one]⟩
  change W1.std p ∈ u.big_params.primes
  rw [u.params_primes]
  exact u.has p

/-- The section's hot link, with the canonical evaluation sync of Strip. -/
structure HotStrip (B : GaugeBookLocal u S P M) (w : ℝ) (v : FinPlace u.d.K) where
  X : u.z.H.Obj
  link : (P.hot v).Link X ((S.V w).loc v)
  base : link.base = (S.V w).base v
  ey (s : S.menu) : Hom X (u.z.Y (lip s.val) (W1.std v.1) Mode.canon)
  sync (s : S.menu) : (S.V w).Sync ((S.slot s).can w) (S.ev s w) v
    (link.map ((B.slip s).can v) (ey s))

def depth (p : Nat.Primes) (t r : Stamp) : ℝ :=
  (r.t - t.t) * Real.log p.val / r.b

/-- The fields of LensPage and HotPage used by the original transfer.
All conditions are on HX maps before applying the heat link. -/
structure LensPage {w : ℝ} {v : FinPlace u.d.K} (X : HotStrip B w v) where
  Lens (t r : S.menu) : u.z.H.Obj
  lo (t r : S.menu) :
    Hom (u.z.Y (lip t.val) (W1.std v.1) Mode.canon) (Lens t r)
  hi (t r : S.menu) :
    Hom (u.z.Y (lip r.val) (W1.std v.1) Mode.canon) (Lens t r)
  lo_surj {t r : S.menu} : Pairing u t.val r.val v.1 1 →
    ∀ {o}, Function.Surjective (@(lo t r).fn o)
  lo_ker_le {t r : S.menu} : Pairing u t.val r.val v.1 1 →
    (lo t r).ker ≤ (u.z.Y (lip t.val) (W1.std v.1) Mode.canon).rollIm
      (u.z.G.ofReal (depth v.1 t.val r.val))
  lo_ey {t r : S.menu} : Pairing u t.val r.val v.1 1 →
    ∀ {o} (a : X.X.El o), lo t r (X.ey t a) = hi t r (X.ey r a)
  resY_ey {s r : S.menu} : lip r.val ≤ lip s.val →
    ∀ {o} (a : X.X.El o),
      u.z.resY (lip s.val) (lip r.val) (W1.std v.1) Mode.canon (X.ey s a) = X.ey r a

theorem transfer {w : ℝ} {v : FinPlace u.d.K} {X : HotStrip B w v}
    (L : LensPage X) {s t r : S.menu} (h : Pairing u t.val r.val v.1 1)
    (hrs : lip r.val ≤ lip s.val) :
    (X.ey s).preimage ((u.z.Y (lip s.val) (W1.std v.1) Mode.canon).rollIm
        (u.z.G.ofReal (depth v.1 t.val r.val))) ≤
    (X.ey t).preimage ((u.z.Y (lip t.val) (W1.std v.1) Mode.canon).rollIm
        (u.z.G.ofReal (depth v.1 t.val r.val))) := by
  intro o a ha
  apply Hom.c07_preimage_iff.mpr
  apply Bar.lift_roll (L.lo t r) (L.lo_surj h) (L.lo_ker_le h)
  rw [L.lo_ey h a, ← L.resY_ey hrs a]
  exact Bar.apply_mem_rollIm _ (Bar.apply_mem_rollIm _ (Hom.c07_preimage_iff.mp ha))

theorem lens_transfer (X : ∀ (w : ℝ) (_ : 0 ≤ w) (v : FinPlace u.d.K), HotStrip B w v)
    (L : ∀ w hw v, LensPage (X w hw v)) (v : FinPlace u.d.K) (s t r : S.menu)
    (ha : r.val.a = v.1.val * t.val.a) (hb : r.val.b = v.1.val * t.val.b)
    (ht : r.val.t = s.val.t) (hrs : BandSub r.val.toBand s.val.toBand)
    {w : ℝ} (hw : 0 ≤ w) :
    ∀ x ∈ (S.V w).base v,
      (S.V w).hot ((S.slot s).can w) (S.ev s w) v x = 0 →
      (S.V w).hot ((S.slot t).can w) (S.ev t w) v x ∈ ((S.slot t).base v).down
        ((r.val.t - t.val.t) * Real.log v.1.val / r.val.b) := by
  intro x hx k
  let R := depth v.1 t.val r.val
  rcases le_total 0 R with hr | hr
  · let Z := X w hw v
    have g := transfer (L w hw v) (pair_one u ha hb)
      (s := s) (t := t) (r := r) (lip_mono hrs ht.le)
    rw [← Z.base] at hx
    rw [(Z.sync t).hot, ← (B.slip t).base_can v]
    rw [(Z.sync s).hot] at k
    refine Bar.rollTest Z.link ((B.slip s).can v) ((B.slip t).can v) hr hr g hx ?_
    erw [k]
    exact Tower.Lat.zero_mem _
  · have hg := (WC.Bundle.Fee.specialize (S.ev_integral t w) v).sends hx
    have he : (S.slot t).base v ≤ ((S.slot t).base v).down R :=
      (Tower.Lat.down_zero _).ge.trans (Tower.Lat.down_anti _ hr)
    exact he hg

end Conjectures.Bsd.InitialWrapArc

end
end Lens

section StripAudit

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain


open Stage

namespace Audit
variable {u : Play} {W : WC (scriptWt u.d)} [W.Sound]
  {C : CreationContract u W} {p : ∀ s : Stamp, Plate u.d W s}

/-- Regression test of the former binder. The current StripContract has a designated map. -/
theorem no_arbitrary_res (R : StripContract C p)
    (arb : ∀ (w : ℝ) {s t : Stamp}, t.Thin s → ∀ f : Obj.Hom (p s).obj (p t).obj,
      f.comp (R.bandEv w s) = R.bandEv w t) : False := by
  obtain ⟨s, h⟩ := R.faithful 1
  have k := arb 1 (s := s) (t := s) ⟨rfl,le_rfl⟩ 0
  have z (x : (R.bandBundle 1).obj) : R.bandEv 1 s x = 0 :=
    (DFunLike.congr_fun k x).symm
  have e : (⊤ : (R.bandBundle 1).obj.Cut) = ⊥ :=
    le_bot_iff.mp fun x _ => Obj.Cut.mem_bot.mpr (h ((z x).trans (z 0).symm))
  have a := congrArg len e
  rw [Obj.len_top, Obj.Cut.len_bot, R.bandVol, screenWidth_eq_of_nonneg zero_le_one] at a
  exact one_ne_zero a

end Audit
end Conjectures.Bsd.InitialWrapArc

end
end StripAudit

section Bands

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain


open Stage Function
open W2
open W2.HX (HXSys)

variable {u : Play} {W : WC (scriptWt u.d)} [W.Sound]
  {p : ∀ s : Stamp, Plate u.d W s} {P : RCPortal u.venue W}

/-- Evaluation data over the chosen plates, before forming the cabinet.
The map res is a piece of data. No condition quantifies over all maps. -/
structure Bands (p : ∀ s : Stamp, Plate u.d W s) where
  V (w : ℝ) : W.Bundle
  vol (w : ℝ) : (V w).obj.vol = max w 0
  neutral (w : ℝ) : (V w).Semistable
  ev (w : ℝ) (s : Stamp) : Obj.Hom (V w).obj (p s).obj
  inj (w : ℝ) (s : Stamp) : max w 0 ≤ s.width → Injective (ev w s)
  surj (w : ℝ) (s : Stamp) : s.width ≤ max w 0 → Surjective (ev w s)
  integral (w : ℝ) (s : Stamp) : (V w).Integral ((p s).can w) (ev w s)
  res (s t : Stamp) : Obj.Hom (p s).obj (p t).obj
  rhot (s t : Stamp) (v : FinPlace u.d.K) : Tower.Hom ((p s).loc v) ((p t).loc v)
  res_ev {s t : Stamp} : t.Thin s → ∀ w, (res s t).comp (ev w s) = ev w t
  res_act {s t : Stamp} : t.Thin s → ∀ {T : u.d.Bop}, scriptBopRat u.d T →
    (res s t).comp ((p s).act T) = ((p t).act T).comp (res s t)
  rsync {s t : Stamp} : t.Thin s → ∀ w w' v,
    ((p s).can w).Sync ((p t).can w') (res s t) v (rhot s t v)
  rhot_base {s t : Stamp} : t.Thin s → ∀ v, (rhot s t v).Sends ((p s).base v) ((p t).base v)
  rhot_enf {s t : Stamp} : t.Thin s → ∀ v, (rhot s t v).Sends ((p s).enf v) ((p t).enf v)

namespace Bands
variable (B : Bands (u := u) p)

def strip (w : ℝ) : Strip (M := ⊤) (fun s => p s.val) where
  B := B.V w
  ev s := B.ev w s.val
  semistable := B.neutral w
  faithful := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max w 0)
    have hl : (Stamp.long n).width = (n : ℝ) + 1 := by
      simp [Stamp.width, Stamp.long, Band.ell, Real.log_exp]
      ring
    exact ⟨⟨Stamp.long n, trivial⟩, B.inj w (Stamp.long n) (by rw [hl]; linarith)⟩

/-- The two internal arrows have complementary images, expressed by a
bijection at the actual observation. This does not use CabinetFull.radix. -/
structure RadixData (P : RCPortal u.venue W) {d w z : ℝ}
    (f : Obj.Hom (B.V d).obj (B.V z).obj) (g : Obj.Hom (B.V w).obj (B.V z).obj) where
  X : u.z.C.Obj
  Y : u.z.C.Obj
  Z : u.z.C.Obj
  x : P.cold.Link X (B.V d).obj
  y : P.cold.Link Y (B.V w).obj
  target : P.cold.Link Z (B.V z).obj
  left : HXSys.Obj.Hom X Z
  right : HXSys.Obj.Hom Y Z
  lf : x.map target left = f
  rg : y.map target right = g
  split : Bijective (fun a : X.El (RC.here u.z.G) × Y.El (RC.here u.z.G) =>
    left a.1 + right a.2)

theorem disjoint {d w z : ℝ} {f : Obj.Hom (B.V d).obj (B.V z).obj}
    {g : Obj.Hom (B.V w).obj (B.V z).obj} (r : B.RadixData P f g) :
    f.range ⊓ g.range = ⊥ := by
  have h := vx_radix r.x r.y r.target r.left r.right r.split
  rw [r.lf, r.rg] at h
  exact Splice.radix h.1

structure Moves (P : RCPortal u.venue W) where
  send (T : u.d.R) (w w' : ℝ) : Obj.Hom (B.V w).obj (B.V w').obj
  track {T : u.d.R} : Op.Good u.d.n T → ∀ {w w'}, w + Op.cost u.d.n T ≤ w' →
    (B.strip w).Track (B.strip w') T (send T w w')
  split (q : Nat.Primes) {d w z : ℝ} : 0 ≤ d → 0 ≤ w → z = d + w →
    B.RadixData P (send 1 d z) (send (scriptPow u.d q d) w z)

def square (m : B.Moves P) (full : ∀ s, PlateFullFixed u.d (p s))
    (vol : ∀ s, (p s).obj.vol = s.width) : SquareFull u.d where
  W := W
  sound := inferInstance
  menu := ⊤
  slot s := p s.val
  full s := full s.val
  V := B.V
  neutral := B.neutral
  ev s w := B.ev w s.val
  ev_integral s w := B.integral w s.val
  surj s := ⟨s.val.width, B.surj _ _ (le_max_left _ _)⟩
  inj s _ h := B.inj _ _ (max_le h (stamp_width_pos s.val).le)
  send := m.send
  send_integral h _ _ k := (m.track h k).integral
  ev_send s _ h _ _ k := (m.track h k).eval s
  radix q _ _ _ hd hw e := B.disjoint (m.split q hd hw e)
  res s t := B.res s.val t.val
  rhot s t := B.rhot s.val t.val
  res_ev h := B.res_ev h
  res_act h := B.res_act h
  rsync h := B.rsync h
  rhot_base h := B.rhot_base h
  rhot_enf h := B.rhot_enf h
  V_vol := B.vol
  slot_vol s := vol s.val

end Bands
end Conjectures.Bsd.InitialWrapArc

end
end Bands

section Digit

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain

open W2
open W2.HX (HXSys Obs Sig)
open W2.HX.HXSys.Obj
open W2.HX.HXSys.Obj.Sub

/-! Initial/Digit. Transport the initial and shifted pieces through the
same links as the cut. No equation with a tape digit is assumed. -/
namespace Bar
variable {G : W1.Scale} {κ : Sig G} {H : HXSys G κ} [HXSys.Rolls H]
  {X Y Z : H.Obj} {B : G.R} {read : ∀ A : H.Obj, A.Sub → A.Sub → G.R}
  {D : Stage} {M : D.Motion} {P : RC.Heat H B read M}
  {x y z : Tower M}

theorem map_id (l : P.Link X x) (a : x) :
    l.map l (Hom.id X) a = a := by
  change l.iso (P.map l.bar l.bar (Hom.id X) (l.iso.symm a)) = a
  rw [P.map_id]
  exact l.iso.apply_symm_apply a

theorem map_add_of (l : P.Link X x) (m : P.Link Y y) (f g h : Hom X Y)
    (e : ∀ {o} (a : X.El o), h a = f a + g a) (a : x) :
    l.map m h a = l.map m f a + l.map m g a := by
  change m.iso.hom (P.map l.bar m.bar h (l.iso.symm a)) =
    m.iso.hom (P.map l.bar m.bar f (l.iso.symm a)) +
      m.iso.hom (P.map l.bar m.bar g (l.iso.symm a))
  rw [P.map_add _ _ f g h e, ← map_add]
  rfl

theorem map_zero (l : P.Link X x) (m : P.Link Y y) (a : x) :
    l.map m (Hom.zero X Y) a = 0 := by
  let f := Hom.zero X Y
  have e := map_add_of l m f f f (fun {_} _ => (zero_add (0 : Y.El _)).symm) a
  exact (add_left_cancel (e.symm.trans (add_zero _).symm))

theorem map_comp (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)
    (g : Hom Y Z) (f : Hom X Y) (h : Hom X Z)
    (e : ∀ {o} (a : X.El o), h a = g (f a)) (a : x) :
    l.map n h a = m.map n g (l.map m f a) := by
  change n.iso (P.map l.bar n.bar h (l.iso.symm a)) =
    n.iso (P.map m.bar n.bar g (m.iso.symm (m.iso (P.map l.bar m.bar f (l.iso.symm a)))))
  rw [P.map_comp _ m.bar _ g f h e, m.iso.symm_apply_apply]
  rfl

theorem map_id_of (l : P.Link X x) (f : Hom X X)
    (e : ∀ {o} (a : X.El o), f a = a) (a : x) : l.map l f a = a := by
  exact (map_add_of l l (Hom.id X) (Hom.zero X X) f
    (fun {_} b => (e b).trans (add_zero b).symm) a).trans
    (by rw [map_id, map_zero, add_zero])

theorem map_zero_of (l : P.Link X x) (m : P.Link Y y) (f : Hom X Y)
    (e : ∀ {o} (a : X.El o), f a = 0) (a : x) : l.map m f a = 0 := by
  exact (map_add_of l m (Hom.zero X Y) (Hom.zero X Y) f
    (fun {_} b => (e b).trans (add_zero _).symm) a).trans
    (by rw [map_zero, add_zero])

theorem cut_pre (l : P.Link X x) (m : P.Link Y y)
    (cut : Hom Y X) (pre : Hom X Y) (e : ∀ {o} (a : X.El o), cut (pre a) = a)
    (a : x) : m.map l cut (l.map m pre a) = a :=
  (map_comp l m l cut pre (Hom.id X) (fun {_} b => (e b).symm) a).symm.trans (map_id l a)

theorem cut_hop (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)
    (cut : Hom Y X) (hop : Hom Z Y) (e : ∀ {o} (b : Z.El o), cut (hop b) = 0)
    (b : z) : m.map l cut (n.map m hop b) = 0 :=
  (map_comp n m l cut hop (Hom.zero Z X) (fun {_} a => (e a).symm) b).symm.trans (map_zero n l b)

end Bar
end Conjectures.Bsd.InitialWrapArc

end
end Digit

section Arc

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain

open W2
open W2.HX (HXSys Obs Sig)
open W2.HX.HXSys.Obj
open W2.HX.HXSys.Obj.Sub

open W4.Play (lip)
open W6 (StampTiles)

variable {u : Play} {S : SquareFull u.d} {P : RCPortal u.venue S.W}
  {M : StationMorphsLocal u S} {B : GaugeBookLocal u S P M}

/-- Standard parameter instances of Rectangle/Digit, before applying any heat link.
The width-d strip and shifted complement may depend on the splice. -/
structure DigitPage (B : GaugeBookLocal u S P M) (v : FinPlace u.d.K) (d w : ℝ) where
  X : HotStrip B d v
  N : HotStrip B (w-d) v
  Z : HotStrip B w v
  pre : Hom X.X Z.X
  hop : Hom N.X Z.X
  cut : Hom Z.X X.X
  pre_sync : (S.V d).Sync (S.V w) (S.send 1 d w) v (X.link.map Z.link pre)
  hop_sync : (S.V (w-d)).Sync (S.V w) (S.send (scriptPow u.d v.1 d) (w-d) w) v
    (N.link.map Z.link hop)
  cut_vy : ∀ {o} (a : X.X.El o), cut (pre a) = a
  cut_shift_zero : ∀ {o} (b : N.X.El o), cut (hop b) = 0
  arc (a b : ℝ) : Hom X.X X.X
  arc_on {a : ℝ} : 0 < a →
    (∀ {o} (x : X.X.El o), arc a a x = 0) ∧
    (∀ {o} (x : X.X.El o), arc a (a * v.1.val) x = x)
  arc_step {a b c : ℝ} : 0 < a → a ≤ b → b ≤ c → c ≤ a * v.1.val →
    ∀ {o} (x : X.X.El o), arc a c x = arc b c x + arc a b x
  window (s : S.menu) : Hom Z.X X.X
  window_eq (s : S.menu) : ∀ {o} (x : Z.X.El o), window s x = arc s.val.a s.val.b (cut x)
  powY (s : S.menu) : Hom (u.z.Y (lip s.val) (W1.std v.1) Mode.canon)
    (u.z.Y (lip s.val) (W1.std v.1) Mode.canon)
  ey_prefix_eq (s : S.menu) {r : ℝ} : 0 ≤ r → d + r * s.val.b < s.val.t * Real.log v.1.val →
    (Z.ey s).preimage ((powY s).range.sup
        ((u.z.Y (lip s.val) (W1.std v.1) Mode.canon).rollIm (u.z.G.ofReal r))) =
      (window s).preimage (X.X.rollIm (u.z.G.ofReal r))

abbrev ArcData (B : GaugeBookLocal u S P M) :=
  ∀ (v : FinPlace u.d.K) {d w : ℝ}, 0 ≤ d → d ≤ w → DigitPage B v d w

namespace DigitPage
variable {v : FinPlace u.d.K} {d w : ℝ} (A : DigitPage B v d w)

def orb (a b : ℝ) : ((S.V d).loc v).α → ((S.V d).loc v).α :=
  A.X.link.map A.X.link (A.arc a b)

theorem ends {a : ℝ} (ha : 0 < a) :
    A.orb a a = 0 ∧ A.orb a (a * v.1.val) = id :=
  ⟨funext (Bar.map_zero_of _ _ _ (A.arc_on ha).1),
    funext (Bar.map_id_of _ _ (A.arc_on ha).2)⟩

theorem diff {a b c : ℝ} (h : 0 < a) (i : a ≤ b) (j : b ≤ c) (k : c ≤ a*v.1.val)
    (x : (S.V d).loc v) : A.orb a c x - A.orb a b x = A.orb b c x :=
  sub_eq_of_eq_add (Bar.map_add_of A.X.link A.X.link _ _ _ (A.arc_step h i j k) x)

theorem test (s : S.menu) {r : ℝ} (hr : 0 ≤ r)
    (h : d + r * s.val.b < s.val.t * Real.log v.1.val)
    (x : (S.V w).loc v) (hx : x ∈ (S.V w).base v)
    (k : (S.V w).hot ((S.slot s).can w) (S.ev s w) v x ∈ ((S.slot s).base v).down r) :
    A.orb s.val.a s.val.b (A.Z.link.map A.X.link A.cut x) ∈ ((S.V d).base v).down r := by
  unfold orb
  rw [← Bar.map_comp A.Z.link A.X.link A.X.link _ _ (A.window s) (A.window_eq s),
    ← A.X.base]
  rw [← A.Z.base] at hx
  rw [(A.Z.sync s).hot, ← (B.slip s).base_can v] at k
  refine Bar.rollTest A.Z.link ((B.slip s).can v) A.X.link hr hr ?_ hx k
  rw [← A.ey_prefix_eq s hr h]
  intro o a ha
  exact Hom.c07_preimage_iff.mpr (c07_sup_right _ _ (Hom.c07_preimage_iff.mp ha))

end DigitPage

theorem shell_splice (A : ArcData B) (T : TapeFull S) (hT : T.Valid) (v : FinPlace u.d.K)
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
          orb s.val.a s.val.b (cut x) ∈ ((S.V d).base v).down r) := by
  let p := A v hd hw
  have g := Splice.digit T hT v hd hw (p.Z.link.map p.X.link p.cut)
    (p.X.link.map p.Z.link p.pre) (p.N.link.map p.Z.link p.hop) p.pre_sync p.hop_sync
    (Bar.cut_pre p.X.link p.Z.link p.cut p.pre p.cut_vy)
    (Bar.cut_hop p.X.link p.Z.link p.N.link p.cut p.hop p.cut_shift_zero)
  refine ⟨_, p.orb, ?_, fun x _ => g x, fun {_} ha => p.ends ha,
    fun {_ _ _} => p.diff, fun s {_} => p.test s⟩
  intro x hx
  rw [← g]
  exact (WC.Bundle.Fee.specialize (hT.digit_integral v.1 d w) v).sends hx

theorem shell (A : ArcData B) (T : TapeFull S) (hT : T.Valid) (v : FinPlace u.d.K)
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
  obtain ⟨cut, orb, _, hdig, hends, hdiff, harc⟩ := shell_splice A T hT v hd.le hw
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

end Conjectures.Bsd.InitialWrapArc

end
end Arc

section Assembly

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain


open Stage
open W2 (RCPortal)
variable {u : Play} {W : WC (scriptWt u.d)} [W.Sound]

/-- Additional data for the fees, with the old plates and both olden proofs
taken directly from the bottom-half CreationContract. -/
structure Charges (C : CreationContract u W) where
  canonical (s : Stamp) : Canonical C.rc (C.old s)
  res {s t : Stamp} (h : t.Thin s) : Obj.Hom (C.old s).obj (C.old t).obj
  surj {s t : Stamp} (h : t.Thin s) : Function.Surjective (res h)
  act {s t : Stamp} (h : t.Thin s) {T : u.d.Bop} : scriptBopRat u.d T →
    (res h).comp ((C.old s).act T) = ((C.old t).act T).comp (res h)
  spec {s t : Stamp} (h : t.Thin s) (w : ℝ) (v : FinPlace u.d.K) :
    ∃ g, ((C.old s).sep w).Spec ((C.old t).sep w) (res h) v g ∧
      g.Sends ((C.old s).base v) ((C.old t).base v) ∧
      ∀ y ∈ (C.old t).base v, ∃ x ∈ (C.old s).base v, g x = y
  slot_res {s t : Stamp} (h : t.Thin s) (w : ℝ) :
    PoleData C.rc ((C.old s).sep w) ((C.old t).sep w) (res h) (tax u.κ t)
  stripes : W5.Play.Paid u → ∀ s : Stamp, (∃ j : ℤ, s.t = 2 ^ j) → ∀ w, Stripe C.rc (C.old s) w

namespace Charges
variable {C : CreationContract u W} (q : Charges C)

def loom : Loom C.rc where
  old := C.old
  can := q.canonical
  res := q.res
  cloth h := ⟨C.olden _, C.olden _, q.surj h, q.act h, q.spec h⟩
  slot_res := q.slot_res
  stripes := q.stripes

def cutting (paid : W5.Play.Paid u) (t : Stamp) : Wrap q.loom t :=
  Classical.choice (q.loom.wrap paid t)

def plate (paid : W5.Play.Paid u) (t : Stamp) : Plate u.d W t := (q.cutting paid t).dress.plate

theorem volume (paid : W5.Play.Paid u) (t : Stamp) : (q.plate paid t).obj.vol = t.width :=
  C.old_volume t

end Charges

variable {S : SquareFull u.d} {P : RCPortal u.venue S.W}
  {M : StationMorphsLocal u S} {B : GaugeBookLocal u S P M}

/-- Inputs below the level of shell detection, lens transfer and joint
injectivity. All three use the same local book and the same square. -/
structure Pages (B : GaugeBookLocal u S P M) where
  cuts : ArcData B
  hot : ∀ w : ℝ, 0 ≤ w → ∀ v : FinPlace u.d.K, HotStrip B w v
  lens : ∀ w hw v, LensPage (hot w hw v)
  eval : EvalPage u
  cold : ∀ w, ColdStrip B w

/-- Assemble all the builder fields over a square already supplied by the
bottom half. Restriction uses the original order for the radial proof. -/
def assemble (paid : W5.Play.Paid u) (all : S.menu = ⊤) {L : Loom P}
    (x : ∀ s : S.menu, Wrap L s.val)
    (e : ∀ s, S.slot s = (x s).dress.plate)
    (R : Restriction S) (F : FlowLaws R) (A : Pages B) : Builder u paid where
  sq := S
  menu_top := all
  rc := P
  morphs := M
  book := B
  fullFixed s := by rw [e s]; exact (x s).fullFixed
  wrap_thick s := (x s).thick
  wrap_dress s := by rw [e s]; exact (x s).wrap_dress paid
  wrap_t_le s := (x s).t_le
  wrap_a_ge s := (x s).a_ge
  ordinary_le h t k := ordinary_le (S := S) u.big h t k (by rw [e t]; exact (x t).upper_zero paid)
  shell_splice := shell_splice A.cuts
  res_hom := R.res
  res_scene := R.res_scene
  res_branch := R.res_branch
  radial_calibrate := radial_calibrate R F all
  lens_transfer := lens_transfer A.hot A.lens
  joint_inj := joint_inj A.eval A.cold

theorem assembled_bundle [TapeTheoryFull] (heff : ShowTheoryParts.PNT.Effective)
    (paid : W5.Play.Paid u) (all : S.menu = ⊤) {L : Loom P}
    (x : ∀ s : S.menu, Wrap L s.val) (e : ∀ s, S.slot s = (x s).dress.plate)
    (R : Restriction S) (F : FlowLaws R) (A : Pages B) :
    S.menu = ⊤ ∧ (∀ s : S.menu, PlateFullFixed u.d (S.slot s)) ∧
    W5.ThinBoundFull S (overheadFixed u.κ) ∧ W6.ShowUpstreamFull S ∧
    Fixed.SquareFull.DenseFixed S (S.Frugal S.tape) (fun s X => S.scene (S.tape.sat X) s) :=
  world_and_cutting_bundle heff u paid (assemble paid all x e R F A)

end Conjectures.Bsd.InitialWrapArc

end
end Assembly

section Bridge

/-!
Port of openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Released under the Apache License, Version 2.0.
-/

noncomputable section
namespace Conjectures.Bsd.InitialWrapArc

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W4 (Play Mode)
open Conjectures.Bsd.ShowCurtain


variable {u : Play} {W : WC (scriptWt u.d)} [W.Sound] {C : CreationContract u W}
  {q : Charges C} {paid : W5.Play.Paid u}

/-- The input from the bottom half before the square is assembled. -/
structure Realization (q : Charges C) (paid : W5.Play.Paid u) where
  bands : Bands (u := u) (q.plate paid)
  moves : bands.Moves C.rc


/-- Only the extra compatibility conditions for the designated restriction
are needed beyond ShowCurtain's updated StripContract. -/
structure RestrictionData {p : ∀ s : Stamp, Plate u.d W s} (b : StripContract C p) where
  rhot (s t : Stamp) (v : FinPlace u.d.K) : Tower.Hom ((p s).loc v) ((p t).loc v)
  res_act {s t : Stamp} : t.Thin s → ∀ {T : u.d.Bop}, scriptBopRat u.d T →
    (b.res s t).comp ((p s).act T) = ((p t).act T).comp (b.res s t)
  rsync {s t : Stamp} : t.Thin s → ∀ w w' v,
    ((p s).can w).Sync ((p t).can w') (b.res s t) v (rhot s t v)
  rhot_base {s t : Stamp} : t.Thin s → ∀ v, (rhot s t v).Sends ((p s).base v) ((p t).base v)
  rhot_enf {s t : Stamp} : t.Thin s → ∀ v, (rhot s t v).Sends ((p s).enf v) ((p t).enf v)

def RestrictionData.bands {p : ∀ s : Stamp, Plate u.d W s}
    {b : StripContract C p} (r : RestrictionData b) : Bands (u := u) p where
  V := b.bandBundle
  vol := b.bandVol
  neutral := b.bandSemistable
  ev := b.bandEv
  inj := b.bandEvInj
  surj := b.bandEvSurj
  integral w s := b.ev_integral s w
  res := b.res
  rhot := r.rhot
  res_ev h w := b.bandResEv w h
  res_act := r.res_act
  rsync := r.rsync
  rhot_base := r.rhot_base
  rhot_enf := r.rhot_enf

/-- Direct entry point using both of the bottom-half contracts. -/
def fromStrip (b : StripContract C (q.plate paid)) (r : RestrictionData b)
    (m : r.bands.Moves C.rc) :
    Realization q paid :=
  ⟨r.bands, m⟩

namespace Realization
variable (R : Realization q paid)

def square : SquareFull u.d :=
  R.bands.square R.moves (fun s => (q.cutting paid s).fullFixed) (q.volume paid)

variable {M : StationMorphsLocal u R.square} {B : GaugeBookLocal u R.square C.rc M}

/-- Direct join of the paid Creation/Strip data to the four page families. -/
def join (r : Restriction R.square) (f : FlowLaws r) (a : Pages B) : Builder u paid :=
  assemble (S := R.square) (P := C.rc) (L := q.loom) paid rfl
    (fun s => q.cutting paid s.val) (fun _ => rfl) r f a

theorem showUpstream (r : Restriction R.square) (f : FlowLaws r) (a : Pages B) :
    W6.ShowUpstreamFull R.square :=
  (R.join r f a).screeningUpstream

theorem denseFixed [TapeTheoryFull] (heff : ShowTheoryParts.PNT.Effective)
    (r : Restriction R.square) (f : FlowLaws r) (a : Pages B) :
    Fixed.SquareFull.DenseFixed R.square (R.square.Frugal R.square.tape)
      (fun s X => R.square.scene (R.square.tape.sat X) s) :=
  (R.join r f a).denseFixed_w2e_of_effective heff

end Realization
end Conjectures.Bsd.InitialWrapArc

end
end Bridge
