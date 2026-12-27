import Conjectures.Bsd.W28P709RoomTask.RoomLift.Labels

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM, realization over a complete free generic sheet. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13 (UPBundleExists)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra (Const idCohStrong)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Limit (DiagTheory)
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta pullCharge_apply pp_cut_full pp_cut_im)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow (widenArr)
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC07

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
open Conjectures.Bsd.SeedC03.Sheet

variable {U : Ultrafilter ℕ} [FreeUl U] {W : Coh} [W.Core] [W.Scaled]
    (u : UPBundle U (fun _ => W.G))

/-- The source retains every distinct positive scale even when all their ranks
    converge to zero. This family will be identified by zero normalization. -/
theorem vanishing_scales :
    ∃ X : ℕ → u.D.Ob, Function.Injective X ∧ ∀ k, X k ≠ 0 ∧ (X k).full = ⊥ := by
  obtain ⟨f,hf⟩ := FreeUl.exists_tendsto (U := U)
  let c (k _n : ℕ) : ℝ := (k : ℝ) + 1
  let v (k n : ℕ) : ℝ := c k n / ((f n : ℝ) + 1)
  have vpos (k n) : 0 < v k n := by unfold v c; positivity
  choose A B t na nb hr ht using fun k n => Coh.Scaled.exists_scale (W := W) _ (vpos k n)
  let Y (k n : ℕ) := W.η.ob (A k n)
  have hY (k n) : (Y k n).rk = v k n := hr k n
  have lim (k : ℕ) : Tendsto (fun n => (Y k n).rk) U (𝓝 0) := by
    simp only [hY, v, c]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun n => (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) : (f n : ℝ) ≤ (f n : ℝ) + 1))
        (tendsto_natCast_atTop_atTop.comp hf))
  have fit (k) : UP.Fits U (C := fun _ => W.G) (Y k) :=
    ⟨1, ((lim k).eventually (eventually_lt_nhds zero_lt_one)).mono fun _ h => h.le⟩
  refine ⟨fun k => u.data.ob (Y k), ?_, fun k => ⟨?_, ?_⟩⟩
  · intro k l h
    obtain ⟨n,hn⟩ := (u.data.ob_reflect (fit k) (fit l) h).exists
    have e := congrArg Ob.rk hn
    rw [hY, hY] at e
    have e' := (div_left_inj' (show (f n : ℝ) + 1 ≠ 0 by positivity)).mp e
    unfold c at e'
    exact_mod_cast add_right_cancel e'
  · intro h
    obtain ⟨n,hn⟩ := (u.data.ob_reflect (fit k) u.fits_zero (h.trans u.data.ob_zero.symm)).exists
    have e := congrArg Ob.rk hn
    rw [hY, Ob.rk_zero] at e
    exact (vpos k n).ne' e
  · exact Ob.rk_eq_zero.mp (tendsto_nhds_unique (u.rk (fit k)) (lim k))

theorem normalized_fiber {V : Coh} [V.Core]
    (F : u.D.Map V.G) [F.Total] [F.PP] [F.LengthPreserving] :
    ∃ X : ℕ ↪ u.D.Ob, ∀ k, X k ≠ 0 ∧ F.ob (X k) = 0 := by
  obtain ⟨X,hi,h⟩ := vanishing_scales u
  refine ⟨⟨X,hi⟩,fun k => ⟨(h k).1, ?_⟩⟩
  apply Ob.full_eq_bot.mp
  apply Ob.rk_eq_zero.mp
  rw [F.rk_ob (F.dom_all _)]
  exact Ob.rk_eq_zero.mpr (h k).2

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Arr Ob
variable {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D)
variable [F.PP] [F.Sym] [F.Total]

section
variable [F.Reflects]

theorem Link.flat_of_tgt {F : C.Map D} [F.PP] [F.Sym] [F.Total] [F.Reflects]
    (l : F.Link) (h : l.tgt.Flat) : l.src.Flat := by
  intro f g ex
  have m := ex.mid
  focus (rewrite [← Link.exact_arr_iff (F.link f.src * l) (F.link f.tgt * l) (F.link g.tgt * l),
    Link.arr_mul, Link.arr_mul, Link.arr_id]; all_goals
      try first | rfl | assumption | exact ⟨rfl,rfl⟩ | exact le_rfl | exact F.dom_all _ | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  exact h (Link.exact_arr (F.link f.src) (F.link f.tgt) (F.link g.tgt) (by simp [Arr.on_iff]) (by simp [Arr.on_iff,m]) ex)

theorem flat_of_ob {X : C.Ob} (h : (F.ob X).Flat) : X.Flat := by
  simpa using (F.link X).flat_of_tgt (by simpa using h)

include F
theorem reflect_biexact [D.Biexact] : C.Biexact where
  flat _ := F.flat_of_ob (Biexact.flat _)

end

/-! ## Lifting rectangles -/

variable [D.Rectangle]

/-- On each pair of hosts, prescribed rectangle product lifts. -/
class RectLiftable : Prop where
  lift {X Y : C.Ob} {U V : C.Cut} : U ≤ X.full → V ≤ Y.full →
    ∃ W, W ≤ (X * Y).full ∧ F.cut W = (F.split X Y).comap (F.cut U * F.cut V)

instance [F.CutSurj] : F.RectLiftable where
  lift {X Y U V} _ _ := F.cut_surjT (by rw [← (F.split_on X Y).src]; exact Arr.comap_le_full ..)

variable {X Y : C.Ob} {U V : C.Cut}

namespace RectLiftable

def product (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  F.liftCut (X * Y) ((F.split X Y).comap (F.cut U * F.cut V))

omit [F.Total] in
theorem product_le_full (X Y : C.Ob) (U V : C.Cut) :
    product F X Y U V ≤ (X * Y).full := F.liftCut_le_full ..

variable [F.RectLiftable]

theorem split_product (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.split X Y).map (F.cut (product F X Y U V)) = F.cut U * F.cut V := by
  rw [product, F.cut_liftCut_of_exists (RectLiftable.lift u v)]
  exact (F.iso_split (F.dom_all _) (F.dom_all _)).epi.map_comap
    (by rw [(F.split_on X Y).tgt]; exact Cut.mul_le_full (F.cut_le_fullT u) (F.cut_le_fullT v))

theorem link_product (l m : F.Link) (x : X = l.src) (y : Y = m.src)
    (u : U ≤ X.full) (v : V ≤ Y.full) :
    (l * m).cut (product F X Y U V) = l.cut U * m.cut V := by
  subst X Y
  rw [Link.cut_eq, Link.cut_eq, Link.cut_eq, Link.iso_mul, Arr.map_comp, split_product _ u v]
  exact map_mul_cut (by rw [l.src_iso]; exact F.cut_le_fullT u)
    (by rw [m.src_iso]; exact F.cut_le_fullT v)
  · exact v
  · exact u
  · exact product_le_full ..

variable [F.Reflects]

def template : C.RectTemplate where
  op := product F
  unit {X U} _ := by
    focus (rewrite [← (F.link X * 1).cut_inj, link_product, Link.cut_full_of, Link.tgt_one,
      full_one, mul_one, mul_one]; all_goals
      try first | rfl | assumption | exact ⟨rfl,rfl⟩ | exact le_rfl | exact F.dom_all _ | (simp_all [Arr.on_iff, Arr.par_iff]; done) | exact Link.cut_le_full .. | (rw [Link.src_arr]; exact Link.cut_le_full ..) | (simp; exact product_le_full ..) | exact product_le_full .. | (simp; exact sup_le (product_le_full ..) (product_le_full ..)))
    simpa only [Link.src_mul, Link.src_one, F.src_link (F.dom_all X)] using product_le_full F X 1 U (1 : C.Ob).full
  assoc {X Y Z _ _ _} _ _ _ := by
    focus (rewrite [← (F.link X * F.link Y * F.link Z).cut_inj,
      link_product, link_product, mul_assoc (F.link X), link_product, link_product, mul_assoc]; all_goals
      try first | rfl | assumption | exact ⟨rfl,rfl⟩ | exact le_rfl | exact F.dom_all _ | (simp_all [Arr.on_iff, Arr.par_iff]; done) | exact Link.cut_le_full .. | (rw [Link.src_arr]; exact Link.cut_le_full ..) | (simp; exact product_le_full ..) | exact product_le_full .. | (simp; exact sup_le (product_le_full ..) (product_le_full ..)))
    simp only [Link.src_mul, F.src_link (F.dom_all _), mul_assoc]
    exact product_le_full ..
  full X Y := by
    focus (rewrite [← (F.link X * F.link Y).cut_inj, link_product, Link.cut_full_of,
      Link.cut_full_of, Link.cut_full_of, Link.tgt_mul, full_mul]; all_goals
      try first | rfl | assumption | exact ⟨rfl,rfl⟩ | exact le_rfl | exact F.dom_all _ | (simp_all [Arr.on_iff, Arr.par_iff]; done) | exact Link.cut_le_full .. | (rw [Link.src_arr]; exact Link.cut_le_full ..) | (simp; exact product_le_full ..) | exact product_le_full .. | (simp; exact sup_le (product_le_full ..) (product_le_full ..)))
  sup {X Y _ _ _} _ _ _ := by
    focus (rewrite [← (F.link X * F.link Y).cut_inj, link_product, Link.cut_sup,
      Link.cut_sup, link_product, link_product, Cut.sup_mul_cut]; all_goals
      try first | rfl | assumption | exact ⟨rfl,rfl⟩ | exact le_rfl | exact F.dom_all _ | (simp_all [Arr.on_iff, Arr.par_iff]; done) | exact Link.cut_le_full .. | (rw [Link.src_arr]; exact Link.cut_le_full ..) | (simp; exact product_le_full ..) | exact product_le_full .. | (simp; exact sup_le (product_le_full ..) (product_le_full ..)))
    simp only [Link.src_mul, F.src_link (F.dom_all _)]
    exact sup_le (product_le_full ..) (product_le_full ..)
  map {f g _ _} _ _ := by
    focus (rewrite [← (F.link f.tgt * F.link g.tgt).cut_inj,
      Link.cut_map (F.link f.src * F.link g.src), link_product, link_product,
      Link.arr_mul, map_mul_cut, Link.cut_map (F.link f.src), Link.cut_map (F.link g.src)]; all_goals
      try first | rfl | assumption | exact ⟨rfl,rfl⟩ | exact le_rfl | exact F.dom_all _ | (simp_all [Arr.on_iff, Arr.par_iff]; done) | exact Link.cut_le_full .. | (rw [Link.src_arr]; exact Link.cut_le_full ..) | (simp; exact product_le_full ..) | exact product_le_full .. | (simp; exact sup_le (product_le_full ..) (product_le_full ..)))
  swap {X Y _ _} _ _ := by
    focus (rewrite [← (F.link Y * F.link X).cut_inj, Link.cut_map (F.link X * F.link Y),
      link_product, link_product, Link.arr_swap_of, map_swap_mul]; all_goals
      try first | rfl | assumption | exact ⟨rfl,rfl⟩ | exact le_rfl | exact F.dom_all _ | (simp_all [Arr.on_iff, Arr.par_iff]; done) | exact Link.cut_le_full .. | (rw [Link.src_arr]; exact Link.cut_le_full ..) | (simp; exact product_le_full ..) | exact product_le_full .. | (simp; exact sup_le (product_le_full ..) (product_le_full ..)))

end RectLiftable

variable [F.Reflects]

abbrev liftRectangle [F.RectLiftable] : C.Rectangle :=
  (RectLiftable.template F).rectangle

theorem liftRect [F.RectLiftable] : let := F.liftRectangle; F.Rect := by
  let := F.liftRectangle
  constructor
  intro X Y _ _ U V u v
  rw [(RectLiftable.template F).mul_eq u v]
  exact RectLiftable.split_product F u v

end Conjectures.Bsd.SeedC03.Sheet.Map

namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Arr
variable {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]

variable [D.Length] [C.Length] [F.LengthPreserving]

include F

section
variable [F.Reflects]

theorem reflect_ranked [D.Ranked] : C.Ranked := by
  apply Ranked.ofFiber
  intro X U V h v
  have u := h.le.trans v
  rw [← F.len_cut (F.dom_all _) u, ← F.len_cut (F.dom_all _) v]
  exact Ranked.strict (lt_of_le_of_ne (F.cut_mono h.le)
    (fun e => h.ne ((F.cut_inj (F.dom_all _) u v).mp e)))

variable [F.CutSurj]

def fiberIsometry (X : C.Ob) : Set.Iic X.full ≃ᵢ Set.Iic (F.ob X).full where
  toFun U := ⟨F.cut U, F.cut_le_full (F.dom_all _) U.2⟩
  invFun V := ⟨F.liftCut X V, F.liftCut_le_full ..⟩
  left_inv U := Subtype.ext (F.liftCut_cut (F.dom_all _) U.2)
  right_inv V := Subtype.ext (F.cut_liftCut (F.dom_all _) V.2)
  isometry_toFun := Isometry.of_dist_eq fun U V => F.dist_cut (F.dom_all _) U.2 V.2

theorem reflect_complete [D.Complete] : C.Complete := by
  have := F.reflect_ranked
  apply Complete.ofFiber
  exact fun X => completeSpace_coe_iff_isComplete.mp
    ((F.fiberIsometry X).completeSpace_iff.mpr (Complete.complete _))
end

theorem reflect_productLength [C.Tensor] [D.Tensor] [C.Rectangle] [D.Rectangle]
    [F.Sym] [F.Rect] [D.ProductLength] : C.ProductLength where
  len_one := by
    focus (rewrite [← Link.len_cut (1 : F.Link), Link.cut_one, ProductLength.len_one]; all_goals
      try first | rfl | assumption | exact ⟨rfl,rfl⟩ | exact le_rfl | exact F.dom_all _ | (simp_all [Arr.on_iff, Arr.par_iff]; done) | exact Link.cut_le_full .. | (rw [Link.src_one,Ob.full_one]; exact le_rfl))
    change (1 : C.Cut) ≤ (1 : C.Ob).full
    exact Ob.full_one.ge
  len_mul {X Y U V} u v := by
    focus (rewrite [← Link.len_cut (F.link X * F.link Y), Link.cut_mul, ProductLength.len_mul
      (X := (F.link X).tgt) (Y := (F.link Y).tgt), Link.len_cut, Link.len_cut]; all_goals
      try first | rfl | assumption | exact ⟨rfl,rfl⟩ | exact le_rfl | exact F.dom_all _ | (simp_all [Arr.on_iff, Arr.par_iff]; done) | exact Link.cut_le_full .. | (rw [Link.src_one,Ob.full_one]; exact le_rfl))

end Conjectures.Bsd.SeedC03.Sheet.Map

namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Arr Ob

variable {C D : Sheet} [C.Ab] [D.Ab] [C.Tensor] [D.Tensor] [D.Rectangle] [D.Length]
    (F : C.Map D) [F.Total] [F.PP] [F.Sym] [F.IsEquiv]

/-- The lifted identity goes back in the direction needed for a pass law. -/
theorem reverse_length [C.Length] [F.LengthPreserving] :
    ∃ (g : D.Map C) (_ : g.Total) (_ : g.PP) (_ : g.Sym) (_ : g.IsEquiv),
      g.LengthPreserving := by
  let q : D.idMap.LiftData F := LiftData.ofExists fun X _ => EssSurj.ess_surj X
  refine ⟨q.lift, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  apply LengthPreserving.of_rk
  intro Y _
  rw [← F.rk_ob (F.dom_all _)]
  have e := (q.l Y).isIso.rk_eq
  rw [(q.l Y).iso_on.src,(q.l Y).iso_on.tgt,q.tgt (D.idMap.dom_all Y)] at e
  exact e

end Conjectures.Bsd.SeedC03.Sheet.Map

namespace Conjectures.Bsd.RadcomC09C10.UPBundle
open Conjectures.Bsd.DiagFirst
open Conjectures.Bsd.RadcomMegaC07C08.UPP (upSheet instUPTensor)
open Conjectures.Bsd.SpineP677.C10.Canonical (completed)

/-- A free, complete, ranked model of the generic part of a constant power. -/
theorem free_rank (U : Ultrafilter ℕ) [FreeUl U] (W : Coh) [W.Core] [UPTheory] :
    ∃ (G : Sheet) (_ : G.Ab) (_ : G.Tensor) (_ : G.Biexact) (_ : G.Rectangle)
      (_ : G.StrictZero) (_ : G.Tag) (_ : G.Length) (_ : G.Complete)
      (_ : G.ProductLength) (_ : G.FreeShape)
      (g : (source U W.G).D.Map G) (_ : g.Total) (_ : g.PP) (_ : g.Sym) (_ : g.IsEquiv),
      g.LengthPreserving := by
  have : (source U W.G).D.Complete :=
    completed U (fun _ => W.G) (FreeUl.exists_tendsto (U := U))
  have : (source U W.G).D.ProductLength := instUPProductLength
  have : (source U W.G).D.Biexact := instUPBiexact
  obtain ⟨G,a,t,tg,z,f,F,ft,fp,fs,fe⟩ := free_source U W
  let r := F.liftRectangle
  have : F.Rect := F.liftRect
  let l := F.pullLength
  have : F.LengthPreserving := F.pullLength_lengthPreserving
  exact ⟨G,a,t,F.reflect_biexact,r,z,tg,l,F.reflect_complete,F.reflect_productLength,
    f,F.reverse_length⟩

end Conjectures.Bsd.RadcomC09C10.UPBundle

namespace Conjectures.Bsd.RadcomC09C10.Ultra

variable {U : Ultrafilter ℕ} [UPTheory] {W V : Coh} [W.Core] [V.Core]
    (L : Ultra U (fun _ => W) V (UPBundle.source U W.G))

/-- A constant place passes with its exact weight. The same link serves
    every real parameter and the additive law on lines is preserved. -/
theorem constant_place (v : W.Place) :
    ∃ w : V.Place, L.Lines (fun _ => v) w ∧ w.weight = v.weight := by
  have : Coh.Strong.BuildTheory := Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed.build_strong
  obtain ⟨δ⟩ := L.diagonal_of_source
  let w : V.Place := Coh.Place.basic v.weight (fun t => δ.c.ob (v.line t)) v.pos
    (by rw [v.zero, δ.c.ob_one])
    (fun s t => by rw [v.add, δ.c.ob_mulT])
    (fun t => δ.toStrong.toMap.line (v.isLine t))
    (fun h => δ.toStrong.toMap.below (v.mono h))
    (fun t => by rw [δ.d, v.d_line])
  refine ⟨w,⟨.of_forall fun _ => rfl,δ.l 1,δ.law.one,fun t => ?_⟩,rfl⟩
  have h := δ.passes (v.bundle_line (t := t))
  rw [v.eta_line] at h
  exact h

/-- In the arithmetic case the generic unit has a full real family of
    distinct integral lifts. In particular the object map cannot be injective. -/
theorem unit_family {Z : Coh} [Z.Here] {T : Coh} [T.Core]
    (K : Ultra U (fun _ => Z) T (UPBundle.source U Z.G)) :
    ∃ b : ℝ ↪ T.C.Ob, ∀ t, T.Line (b t) ∧ T.d (b t) = t := by
  obtain ⟨w,_,h⟩ := K.constant_place (Z.place none)
  have d (t) : T.d (w.line t) = t := by rw [w.d_line,h,Z.place_weight,one_mul]
  have i : Function.Injective w.line := by
    intro a b e
    exact (d a).symm.trans ((congrArg T.d e).trans (d b))
  exact ⟨⟨w.line,i⟩, fun t => ⟨w.isLine t,d t⟩⟩

theorem unit_fiber {Z : Coh} [Z.Here] {T : Coh} [T.Core]
    (K : Ultra U (fun _ => Z) T (UPBundle.source U Z.G)) :
    ¬ Function.Injective T.η.ob := by
  obtain ⟨b,h⟩ := K.unit_family
  intro inj
  exact zero_ne_one (b.injective (inj ((h 0).1.eta.trans (h 1).1.eta.symm)))

end Conjectures.Bsd.RadcomC09C10.Ultra

namespace Conjectures.Bsd.RadcomC09C10.UPBundle

/-- The generic comparison can be chosen in advance. Every realization
    over it must carry all real degrees in the fiber above its unit. -/
theorem free_unit_family (U : Ultrafilter ℕ) [FreeUl U] (W : Coh) [W.Here] [UPTheory] :
    ∃ (G : Sheet) (_ : G.Ab) (_ : G.Tensor) (_ : G.Biexact) (_ : G.Rectangle)
      (_ : G.StrictZero) (_ : G.Tag) (_ : G.Length) (_ : G.Complete)
      (_ : G.ProductLength) (_ : G.FreeShape)
      (g : (source U W.G).D.Map G) (_ : g.Total) (_ : g.PP) (_ : g.Sym)
      (_ : g.IsEquiv) (_ : g.LengthPreserving),
      ∀ (O : Coh.Over G) [O.coh.Core], ∀ P,
        PassLaw U (fun _ => W) O.coh (source U W.G) g P →
        ∃ b : ℝ ↪ O.C.Ob, ∀ t, O.η.ob (b t) = 1 ∧ O.coh.d (b t) = t := by
  obtain ⟨G,a,t,b,r,z,tg,l,c,p,f,g,gt,gp,gs,ge,gl⟩ := free_rank U W
  refine ⟨G,a,t,b,r,z,tg,l,c,p,f,g,gt,gp,gs,ge,gl,?_⟩
  intro O o P h
  let K : Ultra U (fun _ => W) O.coh (source U W.G) := ⟨g,gt,gp,gs,ge,gl,P,h⟩
  obtain ⟨x,hx⟩ := K.unit_family
  exact ⟨x, fun u => ⟨(hx u).1.eta,(hx u).2⟩⟩

end Conjectures.Bsd.RadcomC09C10.UPBundle

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

/-- Apply the pass construction only to the complete generic part of the
    constant family over a countable free ultrafilter. -/
theorem roomTask_of_realization
    (realize : ∀ [UPTheory] (U : Ultrafilter ℕ) [FreeUl U] (W : Coh) [W.Core] [Monster W]
      {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
      [G.Tag] [G.Length] [G.Complete] [G.ProductLength] [G.FreeShape]
      (g : (UPBundle.source U W.G).D.Map G) [g.Total] [g.PP] [g.Sym] [g.IsEquiv]
      [g.LengthPreserving],
      ∃ (O : Coh.Over G) (_ : O.coh.Core), ∃ P,
        PassLaw U (fun _ => W) O.coh (UPBundle.source U W.G) g P) :
    SpineP677.RoomTask := by
  apply roomTask_of_raw_power
  intro _ U _ W _ _
  obtain ⟨G,a,t,b,r,z,tg,l,c,p,f,g,gt,gp,gs,ge,gl⟩ := UPBundle.free_rank U W
  obtain ⟨O,o,P,h⟩ := realize U W g
  exact ⟨O.coh,o,⟨⟨g,gt,gp,gs,ge,gl,P,h⟩⟩⟩

/-- The existence-over field alone suffices, with no invocation of the
    completed limit or of an independent diagonal construction. -/
theorem roomTask_via_over [LimitTheory.{0}] : SpineP677.RoomTask := by
  apply roomTask_of_realization
  intro _ U _ W _ _ G _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _
  exact LimitTheory.exists_over U (fun _ => W) (UPBundle.source U W.G) g

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

end
