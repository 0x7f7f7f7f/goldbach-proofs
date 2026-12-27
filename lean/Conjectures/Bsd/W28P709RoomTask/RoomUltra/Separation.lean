import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Arrows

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

variable {x y : Frame g} {a b z : G.Cut}

/-- Arithmetic projection and intersection bound the degree of every direct-sum cut. -/
theorem split (h : (c g).Reg (x.plus y) z) :
    (c g).Reg x ((x.l.tgt.fst y.l.tgt).map z) ∧
    (c g).Reg y ((x.l.tgt.inr y.l.tgt).comap z) ∧
    (c g).deg (x.plus y) z ≤ (c g).deg x ((x.l.tgt.fst y.l.tgt).map z) +
      (c g).deg y ((x.l.tgt.inr y.l.tgt).comap z) := by
  obtain ⟨Z,hz⟩ := (relax g (x.plus y)).upper h
  have ev : ∀ᶠ i in U, W.Reg (Ob.plus (x.a i) (y.a i)) (Z i) := hz.ev
  have p := (x.l.arr_fst y.l).map hz.rep
  have q := (x.l.arr_inr y.l).comap hz.rep
  obtain ⟨r,s,t,_⟩ := (relax g x).lower_two (relax g y) p q (by
    filter_upwards [ev,x.eta,y.eta] with i hi u v
    rw [← u,← v]
    exact hi.map_fst) (by
    filter_upwards [ev,x.eta,y.eta] with i hi u v
    rw [← u,← v]
    exact hi.comap_inr) hz.lim (by
    filter_upwards [ev,x.eta,y.eta] with i hi u v
    rw [← u,← v,add_comm]
    exact hi.deg_le_inr_fst)
  exact ⟨r,s,t⟩

theorem split_box (p : a ≤ x.l.tgt.full) (q : b ≤ y.l.tgt.full)
    (h : (c g).Reg (x.plus y) (x.l.tgt.box y.l.tgt a b)) :
    (c g).Reg x a ∧ (c g).Reg y b ∧
    (c g).deg (x.plus y) (x.l.tgt.box y.l.tgt a b) ≤ (c g).deg x a + (c g).deg y b := by
  have k := split h
  rwa [Ob.map_fst_box,Ob.comap_inr_box,inf_eq_left.mpr p,inf_eq_left.mpr q] at k

theorem box (p : (c g).Reg x a) (q : (c g).Reg y b) :
    (c g).Reg (x.plus y) (x.l.tgt.box y.l.tgt a b) ∧
    (c g).deg (x.plus y) (x.l.tgt.box y.l.tgt a b) = (c g).deg x a + (c g).deg y b := by
  obtain ⟨A,r⟩ := (relax g x).upper p
  obtain ⟨B,s⟩ := (relax g y).upper q
  have ex : ∀ᶠ i in U, W.Reg (x.a i) (A i) := r.ev
  have ey : ∀ᶠ i in U, W.Reg (y.a i) (B i) := s.ev
  obtain ⟨h,l⟩ := (relax g (x.plus y)).lower (r.rep.box s.rep) (by
    filter_upwards [ex,ey,x.eta,y.eta] with i hi ki u v
    rw [← u,← v]
    exact hi.box ki) ((r.lim.add s.lim).congr' (by
    filter_upwards [ex,ey,x.eta,y.eta] with i hi ki u v
    rw [← u,← v]
    exact (hi.deg_box ki).symm))
  exact ⟨h, le_antisymm (split_box (host g x p) (host g y q) h).2.2 l⟩

section
variable {f : ι → W.C.Arr} {a : G.Arr}

structure Edge (x y : Frame g) (f : ι → W.C.Arr) (a : G.Arr) : Prop where
  typed : ∀ᶠ i in U, Arr.On (f i) (x.a i) (y.a i)
  link : x.l.Arr y.l (fun i => W.η.arr (f i)) a

theorem Edge.integral (h : Edge x y f a) : (c g).Integral x y a := by
  have ev : ∀ᶠ i in U, W.Reg (Ob.plus (x.a i) (y.a i)) (W.η.arr (f i)).graph := by
    filter_upwards [h.typed,x.adm.bundle,y.adm.bundle] with i hi u v
    exact W.reg_graph hi u v
  obtain ⟨r,l⟩ := (relax g (x.plus y)).lower h.link.graph ev
    (x.d_lim.congr' (by
      filter_upwards [h.typed,y.adm.bundle] with i hi v using (W.deg_graph hi v).symm))
  have b := (split (x := x) (y := y) r).2.2
  erw [h.link.on.isGraph.total,h.link.on.isGraph.single,show (c g).deg y ⊥ = 0 from y.fullOn.deg_bot,add_zero] at b
  exact ⟨⟨trivial,trivial,h.link.on,r⟩, sub_eq_zero.mpr (le_antisymm l b)⟩

theorem Edge.isom (h : Edge x y f a) (hi : a.Iso) (hf : ∀ᶠ i in U, (f i).Iso) :
    (c g).Isom x y a := by
  have d : (c g).d x = (c g).d y :=
    tendsto_nhds_unique (x.d_lim.congr' ((h.typed.and hf).mono fun _ z => W.d_iso z.1 z.2)) y.d_lim
  refine ⟨⟨h.integral,?_⟩,hi⟩
  erw [hi.mono.ker,hi.epi.im,h.link.on.tgt,show (c g).deg x ⊥ = 0 from x.fullOn.deg_bot,zero_add]
  exact d.symm

theorem Edge.matching (h : Edge x y f a) (hi : a.Iso) (hf : ∀ᶠ i in U, (f i).Iso) :
    (c g).Match x y a := by
  have left {z} (r : (c g).Reg x z) :
      (c g).Reg y (a.map z) ∧ (c g).deg x z ≤ (c g).deg y (a.map z) := by
    obtain ⟨Z,p⟩ := (relax g x).upper r
    have ev : ∀ᶠ i in U, W.Reg (x.a i) (Z i) := p.ev
    refine (relax g y).lower (h.link.map p.rep) ?_ (p.lim.congr' ?_)
    · filter_upwards [ev,h.typed,y.adm.bundle] with i e k b using e.map b k
    · filter_upwards [ev,h.typed,hf] with i e k j using (e.deg_map_of_iso k j).symm
  have right {z} (r : (c g).Reg y z) :
      (c g).Reg x (a.comap z) ∧ (c g).deg y z ≤ (c g).deg x (a.comap z) := by
    obtain ⟨Z,p⟩ := (relax g y).upper r
    have ev : ∀ᶠ i in U, W.Reg (y.a i) (Z i) := p.ev
    refine (relax g x).lower (h.link.comap p.rep) ?_ (p.lim.congr' ?_)
    · filter_upwards [ev,h.typed,x.adm.bundle] with i e k b using e.comap b k
    · filter_upwards [ev,h.typed,hf,x.adm.bundle] with i e k j b
      have t := (e.comap b k).deg_map_of_iso k j
      rw [(W.η.iso_arrT j).epi.map_comap (by rw [W.η.tgt_arr,k.tgt]; exact e.le)] at t
      exact t
  refine ⟨trivial,trivial,h.link.on,hi,?_,?_⟩
  · intro z e
    refine ⟨fun r => (left r).1,fun r => ?_⟩
    have v := (right r).1
    rwa [hi.mono.comap_map (by rw [h.link.on.src]; exact e)] at v
  · intro z r
    have v := (right (left r).1).2
    rw [hi.mono.comap_map (by rw [h.link.on.src]; exact host g x r)] at v
    exact le_antisymm v (left r).2

end
end Conjectures.Bsd.RadcomC09C10.Ultra.Raw.Frame
end