import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Separation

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
namespace Conjectures.Bsd.RadcomC09C10.Ultra.Raw.Frame

variable {ι : Type} {U : Ultrafilter ι} {W : Coh} [W.Core]
    {u : UPBundle U (fun _ => W.G)} {G : Sheet} [G.Tensor]
    {g : u.D.Map G} [g.Total] [g.PP] [g.Sym]
    [G.Length] [G.Complete] [FreeUl U] [g.LengthPreserving]

theorem ident (x : Frame g) : Edge x x (fun i => (x.a i).id) x.l.tgt.id :=
  ⟨.of_forall fun _ => ⟨rfl,rfl⟩,x.l.arr_id.congr_src (by
    filter_upwards [x.eta] with i e
    rw [W.η.arr_idT,e])⟩

theorem exchange (x y : Frame g) :
    Edge (x.plus y) (y.plus x) (fun i => (x.a i).plusSwap (y.a i))
      (x.l.tgt.plusSwap y.l.tgt) := by
  refine ⟨.of_forall fun _ => ⟨rfl,rfl⟩,(x.l.arr_plusSwap y.l).congr_src ?_⟩
  filter_upwards [x.eta,y.eta] with i e h
  rw [Ob.plusSwap,Ob.plusSwap,W.η.arr_pairT,W.η.arr_sndT,W.η.arr_fstT,e,h] <;> rfl

theorem associate (x y z : Frame g) :
    Edge ((x.plus y).plus z) (x.plus (y.plus z))
      (fun i => (x.a i).plusAssoc (y.a i) (z.a i)) (x.l.tgt.plusAssoc y.l.tgt z.l.tgt) := by
  refine ⟨.of_forall fun _ => ⟨rfl,rfl⟩,(x.l.arr_plusAssoc y.l z.l).congr_src ?_⟩
  filter_upwards [x.eta,y.eta,z.eta] with i e h k
  rw [Ob.plusAssoc,Ob.plusAssoc,W.η.arr_pairT,W.η.arr_pairT,
    W.η.arr_compT,W.η.arr_compT] <;> try rfl
  simp only [W.η.arr_sndT,W.η.arr_fstT,W.η.ob_plusT,e,h,k]

theorem Edge.plus {x y v w : Frame g} {f p : ι → W.C.Arr} {a b : G.Arr}
    (h : Edge x y f a) (e : Edge v w p b) :
    Edge (x.plus v) (y.plus w) (fun i => HasPlus.plus (f i) (p i)) (HasPlus.plus a b) :=
  ⟨(h.typed.and e.typed).mono fun _ z => z.1.plus z.2,
    (h.link.plus e.link).congr_src (.of_forall fun i => (W.η.arr_plusT (f i) (p i)).symm)⟩

theorem law : (c g).Law where
  ok _ := trivial
  le {x} := host g x
  full {x} _ := (fullOn x).top
  law {x} _ := (fullOn x).toLaw
  reg_box_iff {x y _ _} _ _ h k :=
    ⟨fun e => ⟨(split_box (x := x) (y := y) h k e).1,
      (split_box (x := x) (y := y) h k e).2.1⟩,fun e => (box (x := x) (y := y) e.1 e.2).1⟩
  deg_box {x y _ _} h k := (box (x := x) (y := y) h k).2
  match_swap {x y} _ _ :=
    (exchange x y).matching (Ob.iso_plusSwap ..) (.of_forall fun _ => Ob.iso_plusSwap ..)
  match_assoc {x y z} _ _ _ :=
    (associate x y z).matching (Ob.iso_plusAssoc ..) (.of_forall fun _ => Ob.iso_plusAssoc ..)
  match_swap23 {x y z} _ _ _ :=
    ((ident x).plus (exchange y z)).matching ((Ob.iso_id _).plus (Ob.iso_plusSwap ..))
      (.of_forall fun _ => (Ob.iso_id _).plus (Ob.iso_plusSwap ..))
  integral_id {x} _ := (ident x).integral

end Conjectures.Bsd.RadcomC09C10.Ultra.Raw.Frame
end