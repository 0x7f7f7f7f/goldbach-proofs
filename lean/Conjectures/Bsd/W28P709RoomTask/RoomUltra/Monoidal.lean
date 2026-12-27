import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Rectangles

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Filter Topology
open scoped Classical


open Conjectures.Bsd.SeedC10C13b

namespace Conjectures.Bsd.RadcomC09C10.UPBundle

open Conjectures.Bsd.RadcomMegaC07C08.UPP (model)

theorem source_swap_all {ι : Type} [UPTheory] {U : Ultrafilter ι} {C : Sheet}
    [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked] [C.ProductLength]
    {X Y : ι → C.Ob} (h : UP.Fits U (C := fun _ => C) X) (k : UP.Fits U (C := fun _ => C) Y) :
    (source U C).data.arr (fun i => (X i).swap (Y i)) =
      ((source U C).data.ob X).swap ((source U C).data.ob Y) := by
  let d := (model U (fun _ => C)).data
  let r (T : ι → C.Ob) := (d.ob_lift (d.ob T)).choose
  have eq {T : ι → C.Ob} (t : UP.Fits U (C := fun _ => C) T) : ∀ᶠ i in U, r T i = T i :=
    d.ob_reflect (d.ob_lift (d.ob T)).choose_spec.1 t (d.ob_lift (d.ob T)).choose_spec.2
  change d.arr (fun i => (X i).swap (Y i)) = d.arr (fun i => (r X i).swap (r Y i))
  exact d.arr_congr (((eq h).and (eq k)).mono fun _ u => by rw [u.1,u.2])

end Conjectures.Bsd.RadcomC09C10.UPBundle

namespace Conjectures.Bsd.RadcomC09C10.UPLink

variable {ι : Type} {U : Ultrafilter ι} {W : Coh} [W.Core]
    {u : UPBundle U (fun _ => W.G)} {G : Sheet} [G.Tensor]
    {g : u.D.Map G} [g.Total] [g.PP] [g.Sym]
    {l m n k : UPLink u g}
    {f p : ι → W.G.Arr} {a b : G.Arr}

theorem toLink_tensor (l m : UPLink u g) :
    (l.tensorLink m).toLink = l.toLink * m.toLink :=
  Map.Link.ext (u.ob_mul l.fits m.fits) rfl

theorem toLink_unit : (unitLink u g).toLink = 1 :=
  Map.Link.ext u.ob_one rfl

theorem Arr.mul (h : l.Arr m f a) (j : n.Arr k p b) :
    (l.tensorLink n).Arr (m.tensorLink k) (fun i => f i * p i) (a * b) := by
  refine Arr.of_link ?_ ?_
  · exact (h.host.and j.host).mono fun _ z => z.1.mul z.2
  rw [toLink_tensor,toLink_tensor,u.arr_mul h.fitted j.fitted,
    Map.Link.arr_mul _ _ _ _ h.typed j.typed,h.rep,j.rep]

theorem arr_distrib_right (l m n : UPLink u g) :
    ((l.sumLink m).tensorLink n).Arr ((l.tensorLink n).sumLink (m.tensorLink n))
      (fun i => (l.src i).plusMul (m.src i) (n.src i)) (l.tgt.plusMul m.tgt n.tgt) :=
  ((l.arr_fst m).mul n.arr_id).pair ((l.arr_snd m).mul n.arr_id)

theorem arr_distrib_left (l m n : UPLink u g) :
    (l.tensorLink (m.sumLink n)).Arr ((l.tensorLink m).sumLink (l.tensorLink n))
      (fun i => (l.src i).mulPlus (m.src i) (n.src i)) (l.tgt.mulPlus m.tgt n.tgt) :=
  (l.arr_id.mul (m.arr_fst n)).pair (l.arr_id.mul (m.arr_snd n))

end Conjectures.Bsd.RadcomC09C10.UPLink

namespace Conjectures.Bsd.RadcomC09C10.Ultra.Raw.Frame
open UPLink
variable {ι : Type} {U : Ultrafilter ι} {W : Coh} [W.Core]
    {u : UPBundle U (fun _ => W.G)} {G : Sheet} [G.Tensor]
    {g : u.D.Map G} [g.Total] [g.PP] [g.Sym]
    [G.Length] [G.Complete] [FreeUl U] [g.LengthPreserving]

theorem distr_right (x y z : Frame g) :
    Edge ((x.plus y).mul z) ((x.mul z).plus (y.mul z))
      (fun i => (x.a i).plusMul (y.a i) (z.a i)) (x.l.tgt.plusMul y.l.tgt z.l.tgt) := by
  refine ⟨.of_forall fun _ => Ob.plusMul_on ..,(x.l.arr_distrib_right y.l z.l).congr_src ?_⟩
  filter_upwards [x.eta,y.eta,z.eta] with i e h k
  rw [Ob.plusMul,Ob.plusMul,W.η.arr_pairT]
  · simp only [W.η.arr_mulT,W.η.arr_idT,W.η.arr_fstT,W.η.arr_sndT,e,h,k]
  · rw [Arr.src_mul,Arr.src_mul]
    rfl

theorem distr_left (x y z : Frame g) :
    Edge (x.mul (y.plus z)) ((x.mul y).plus (x.mul z))
      (fun i => (x.a i).mulPlus (y.a i) (z.a i)) (x.l.tgt.mulPlus y.l.tgt z.l.tgt) := by
  refine ⟨.of_forall fun _ => Ob.mulPlus_on ..,(x.l.arr_distrib_left y.l z.l).congr_src ?_⟩
  filter_upwards [x.eta,y.eta,z.eta] with i e h k
  rw [Ob.mulPlus,Ob.mulPlus,W.η.arr_pairT]
  · simp only [W.η.arr_mulT,W.η.arr_idT,W.η.arr_fstT,W.η.arr_sndT,e,h,k]
  · rw [Arr.src_mul,Arr.src_mul]
    rfl

theorem identical (x y : Frame g) (e : ∀ i, x.a i = y.a i) (l : x.l.toLink = y.l.toLink) :
    (c g).Isom x y x.l.tgt.id := by
  have h : Edge x y (fun i => (x.a i).id) x.l.tgt.id := by
    refine ⟨.of_forall fun i => ⟨rfl,e i⟩,UPLink.Arr.of_link ?_ ?_⟩
    · filter_upwards [x.eta,y.eta] with i u v
      rw [W.η.arr_idT,← u,← v, e i]
      exact ⟨rfl,rfl⟩
    · rw [← l]
      exact (ident x).link.rep
  exact h.isom (Ob.iso_id _) (.of_forall fun _ => Ob.iso_id _)

theorem left (x : Frame g) : (c g).Isom (one.mul x) x x.l.tgt.id := by
  have h := identical (one.mul x) x (fun i => one_mul _) (by
    change ((unitLink u g).tensorLink x.l).toLink = _
    rw [toLink_tensor,toLink_unit,one_mul])
  change (c g).Isom (one.mul x) x (1 * x.l.tgt).id at h
  rwa [one_mul] at h

theorem right (x : Frame g) : (c g).Isom (x.mul one) x x.l.tgt.id := by
  have h := identical (x.mul one) x (fun i => mul_one _) (by
    change (x.l.tensorLink (unitLink u g)).toLink = _
    rw [toLink_tensor,toLink_unit,mul_one])
  change (c g).Isom (x.mul one) x (x.l.tgt * 1).id at h
  rwa [mul_one] at h

theorem assoc (x y z : Frame g) :
    (c g).Isom ((x.mul y).mul z) (x.mul (y.mul z)) (x.l.tgt * y.l.tgt * z.l.tgt).id :=
  identical _ _ (fun _ => mul_assoc ..) (by
    change ((x.l.tensorLink y.l).tensorLink z.l).toLink =
      (x.l.tensorLink (y.l.tensorLink z.l)).toLink
    rw [toLink_tensor,toLink_tensor,toLink_tensor,toLink_tensor,mul_assoc])

theorem swap (x y : Frame g)
    (s : u.data.arr (fun i => (x.l.src i).swap (y.l.src i)) =
      (u.data.ob x.l.src).swap (u.data.ob y.l.src)) :
    (c g).Isom (x.mul y) (y.mul x) (x.l.tgt.swap y.l.tgt) := by
  have p : (x.l.tensorLink y.l).Arr (y.l.tensorLink x.l)
      (fun i => (x.l.src i).swap (y.l.src i)) (x.l.tgt.swap y.l.tgt) := by
    refine UPLink.Arr.of_link (.of_forall fun _ => Ob.swap_on ..) ?_
    rw [toLink_tensor,toLink_tensor,s]
    exact Map.Link.arr_swap x.l.toLink y.l.toLink
  have h : Edge (x.mul y) (y.mul x) (fun i => (x.a i).swap (y.a i))
      (x.l.tgt.swap y.l.tgt) := by
    refine ⟨.of_forall fun _ => Ob.swap_on ..,p.congr_src ?_⟩
    filter_upwards [x.eta,y.eta] with i u v
    rw [W.η.arr_swapT,u,v]
  exact h.isom (Ob.iso_swap ..) (.of_forall fun _ => Ob.iso_swap ..)

variable [G.Ab] [G.Rectangle] [g.Rect]

theorem monoidal
    (s : ∀ {X Y : ι → W.G.Ob}, UP.Fits U (C := fun _ => W.G) X →
      UP.Fits U (C := fun _ => W.G) Y →
      u.data.arr (fun i => (X i).swap (Y i)) = (u.data.ob X).swap (u.data.ob Y)) :
    (c g).Monoidal (P g) one where
  reg_mul {x y _ _} h k := (rectangle (x := x) (y := y) h k).1
  deg_mul {x y _ _} h k := (rectangle (x := x) (y := y) h k).2
  strips {x y _ _ _ _} := strips (x := x) (y := y)
  plusMul {x y z} _ _ _ := (distr_right x y z).matching
    (Ob.iso_plusMul ..) (.of_forall fun _ => Ob.iso_plusMul ..)
  mulPlus {x y z} _ _ _ := (distr_left x y z).matching
    (Ob.iso_mulPlus ..) (.of_forall fun _ => Ob.iso_mulPlus ..)
  ok := trivial
  eta := rfl
  left {x} _ := left x
  right {x} _ := right x
  assoc {x y z} _ _ _ := assoc x y z
  swap {x y} _ _ := swap x y (s (Frame.l x).fits (Frame.l y).fits)

end Conjectures.Bsd.RadcomC09C10.Ultra.Raw.Frame
end