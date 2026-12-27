import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Relabel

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
    [G.Ab]

def base (g : u.D.Map G) [g.Total] [g.PP] [g.Sym] {A : ι → W.C.Ob}
    (h : Adm U (fun _ => W) A) : Frame g :=
  ⟨A,⟨_,_,h.fits,g.dom_all _,(g.ob (u.data.ob (fun i => W.η.ob (A i)))).id,
    ⟨rfl,rfl⟩,Ob.iso_id _⟩,h,.of_forall fun _ => rfl⟩

theorem arrow (x y : Frame g) {p : ι → W.C.Arr}
    (t : ∀ᶠ i in U, Arr.On (p i) (x.a i) (y.a i)) :
    ∃ f, x.l.Arr y.l (fun i => W.η.arr (p i)) f := by
  refine ⟨_,?_,rfl⟩
  filter_upwards [x.eta,y.eta,t] with i u v z
  rw [← u,← v]
  exact W.η.arr_on z

variable {x : Frame g} {X : ι → W.G.Cut} {z : G.Cut}

theorem sub_frame (p : x.Rec X z) :
    ∃ y, (c g).Tight y x (x.l.tgt.incl z) := by
  let b := base g (adm_pre p)
  let j := fun i => W.inc (x.a i) (X i)
  have t : ∀ᶠ i in U, Arr.On (j i) (b.a i) (x.a i) := .of_forall fun _ => W.inc_on ..
  have r : ∀ᶠ i in U, W.Reg (x.a i) (X i) := p.ev
  obtain ⟨f,h⟩ := arrow b x t
  obtain ⟨l,e,v,k⟩ := h.into (by
    filter_upwards [r] with i a
    dsimp only [j]
    rw [a.eta_inc]
    exact Ob.mono_incl ..) (z := z) (p.rep.congr_src (by
      filter_upwards [r] with i a
      dsimp only [j]
      rw [a.eta_inc,Ob.im_incl a.le]))
  let y : Frame g := ⟨b.a,l,b.adm,by rw [e]; exact b.eta⟩
  have w : Edge y x j (x.l.tgt.incl z) := ⟨t,k⟩
  have d : (c g).deg x z = (c g).d y :=
    tendsto_nhds_unique (p.lim.congr' (r.mono fun _ a => a.d_pre.symm)) y.d_lim
  refine ⟨y,w.integral,?_⟩
  rw [(Ob.mono_incl ..).ker,Ob.im_incl p.rep.le_full,
    show (c g).deg y ⊥ = 0 from y.fullOn.deg_bot,zero_add]
  exact d

theorem quot_frame (p : x.Rec X z) :
    ∃ y, (c g).Tight x y (x.l.tgt.proj z) := by
  let b := base g (adm_post p)
  let j := fun i => W.proj (x.a i) (X i)
  have t : ∀ᶠ i in U, Arr.On (j i) (x.a i) (b.a i) := .of_forall fun _ => W.proj_on ..
  have r : ∀ᶠ i in U, W.Reg (x.a i) (X i) := p.ev
  obtain ⟨f,h⟩ := arrow x b t
  obtain ⟨l,e,v,k⟩ := h.outOf (by
    filter_upwards [r] with i a
    dsimp only [j]
    rw [a.eta_proj]
    exact Ob.epi_proj ..) (z := z) (p.rep.congr_src (by
      filter_upwards [r] with i a
      dsimp only [j]
      rw [a.eta_proj,Ob.ker_proj a.le]))
  let y : Frame g := ⟨b.a,l,b.adm,by rw [e]; exact b.eta⟩
  have w : Edge x y j (x.l.tgt.proj z) := ⟨t,k⟩
  have d : (c g).d x - (c g).deg x z = (c g).d y :=
    tendsto_nhds_unique ((x.d_lim.sub p.lim).congr' (r.mono fun _ a => a.d_post.symm)) y.d_lim
  refine ⟨y,w.integral,?_⟩
  rw [Ob.ker_proj p.rep.le_full,(Ob.epi_proj ..).im,w.link.on.tgt]
  change (c g).deg x z + (c g).d y = (c g).d x
  rw [← d,add_sub_cancel]

theorem move (x : Frame g) {a : G.Arr} (s : a.src = x.l.tgt) (i : a.Iso) :
    ∃ y, (c g).Isom x y a := by
  let t : Arr.On a x.l.tgt a.tgt := ⟨s,rfl⟩
  let y : Frame g := ⟨x.a,x.l.rename t i,x.adm,x.eta⟩
  have w : Edge x y (fun i => (x.a i).id) a := by
    refine ⟨.of_forall fun _ => ⟨rfl,rfl⟩,(x.l.arr_rename t i).congr_src ?_⟩
    filter_upwards [x.eta] with j e
    rw [W.η.arr_idT,e]
  exact ⟨y,w.isom i (.of_forall fun _ => Ob.iso_id _)⟩

theorem full : ∃ q, (c g).Full q := by
  have pre (x : Frame g) (z : G.Cut) :
      ∃ y, (c g).Reg x z → (c g).Tight y x (x.l.tgt.incl z) := by
    by_cases r : (c g).Reg x z
    · obtain ⟨_,p⟩ := (relax g x).upper r
      obtain ⟨y,h⟩ := sub_frame (x := x) p
      exact ⟨y,fun _ => h⟩
    · exact ⟨x,fun h => (r h).elim⟩
  have post (x : Frame g) (z : G.Cut) :
      ∃ y, (c g).Reg x z → (c g).Tight x y (x.l.tgt.proj z) := by
    by_cases r : (c g).Reg x z
    · obtain ⟨_,p⟩ := (relax g x).upper r
      obtain ⟨y,h⟩ := quot_frame (x := x) p
      exact ⟨y,fun _ => h⟩
    · exact ⟨x,fun h => (r h).elim⟩
  have rename (x : Frame g) (a : G.Arr) :
      ∃ y, a.src = x.l.tgt → a.Iso → (c g).Isom x y a := by
    by_cases r : a.src = x.l.tgt ∧ a.Iso
    · obtain ⟨y,h⟩ := move x r.1 r.2
      exact ⟨y,fun _ _ => h⟩
    · exact ⟨x,fun h k => (r ⟨h,k⟩).elim⟩
  choose i hi using pre
  choose p hp using post
  choose m hm using rename
  exact ⟨⟨i,p,m⟩,⟨fun {x z} => hi x z,fun {x z} => hp x z,fun {x a} _ => hm x a⟩⟩

end Conjectures.Bsd.RadcomC09C10.Ultra.Raw.Frame
end