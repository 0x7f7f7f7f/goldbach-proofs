import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Shapes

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


namespace Conjectures.Bsd.RadcomC09C10.Ultra.Raw.Frame

variable {ι : Type} {U : Ultrafilter ι} {W : Coh} [W.Core]
    {u : UPBundle U (fun _ => W.G)} {G : Sheet} [G.Tensor]
    {g : u.D.Map G} [g.Total] [g.PP] [g.Sym]
    [G.Length] [G.Complete] [FreeUl U] [g.LengthPreserving]

variable {x y z : Frame g} {X Y Z : ι → W.G.Cut} {a b : G.Cut}

/-- The indicated sequence recovers the degree of its own represented cut. -/
def Stable (x : Frame g) (X : ι → W.G.Cut) := ∃ a, x.Rec X a

theorem Stable.congr (p : x.Stable X) (e : ∀ᶠ i in U, X i = Y i) : x.Stable Y := by
  obtain ⟨a,h⟩ := p
  exact ⟨a,h.congr_xs e (h.rep.congr_src e)⟩

theorem stable_bot (x : Frame g) : x.Stable (fun _ => ⊥) := ⟨_,x.recover_bot⟩

theorem stable_top (x : Frame g) : x.Stable (fun i => (W.η.ob (x.a i)).full) :=
  (show x.Stable _ from ⟨_,x.recover_top⟩).congr
    (x.eta.mono fun _ e => congrArg Ob.full e.symm)

theorem Stable.rec (p : x.Stable X) (h : x.l.Cut X a) : x.Rec X a := by
  obtain ⟨b,q⟩ := p
  exact (q.rep.eq.symm.trans h.eq) ▸ q

variable [G.Ab]

theorem stable_exact {j k : ι → W.C.Arr}
    (i : ∀ᶠ n in U, Arr.On (j n) (y.a n) (x.a n))
    (v : ∀ᶠ n in U, Arr.On (k n) (x.a n) (z.a n))
    (s : ∀ᶠ n in U, ShortExact (j n) (k n))
    (r : ∀ᶠ n in U, W.Reg (x.a n) (X n))
    (p : y.Stable Y) (q : z.Stable Z)
    (u₁ : ∀ᶠ n in U, (W.η.arr (j n)).comap (X n) = Y n)
    (u₂ : ∀ᶠ n in U, (W.η.arr (k n)).map (X n) = Z n)
    (d : ∀ᶠ n in U, W.deg (x.a n) (X n) =
      W.deg (y.a n) (Y n) + W.deg (z.a n) (Z n)) : x.Stable X := by
  obtain ⟨f,h⟩ := arrow y x i
  obtain ⟨g',h'⟩ := arrow x z v
  obtain ⟨b,p⟩ := p
  obtain ⟨c',q⟩ := q
  have t : x.l.Cut X (x.l.cut X) :=
    ⟨(x.eta.and r).mono fun _ w => w.1 ▸ w.2.le,rfl⟩
  have e₁ := ((h.comap t).congr_src u₁).eq.symm.trans p.rep.eq
  have e₂ := ((h'.map t).congr_src u₂).eq.symm.trans q.rep.eq
  have lim := (p.lim.add q.lim).congr' (d.mono fun _ w => w.symm)
  obtain ⟨hX,lower⟩ := (relax g x).lower t r lim
  obtain ⟨A,kA⟩ := (relax g x).upper hX
  have ar : ∀ᶠ n in U, W.Reg (x.a n) (A n) := kA.ev
  obtain ⟨_,_,l,_⟩ := (relax g y).lower_two (relax g z)
    (h.comap kA.rep) (h'.map kA.rep) (by
      filter_upwards [ar,y.adm.bundle,i] with n r b n₁ using r.comap b n₁) (by
      filter_upwards [ar,z.adm.bundle,v] with n r b n₂ using r.map b n₂)
    kA.lim (by
      filter_upwards [ar,i,v,s] with n r h k e using W.deg_exact h k e.toExact e.mono r)
  rw [e₁,e₂] at l
  exact ⟨_,t,hX,r,(lower.antisymm l) ▸ lim⟩

def postOf (p : x.Rec X a) := base g (adm_post p)
def preOf (p : x.Rec X a) := base g (adm_pre p)

theorem stable_image (p : x.Rec X a) (q : x.Rec Y b) (l : ∀ᶠ i in U, X i ≤ Y i) :
    (postOf p).Stable (fun i => (W.η.arr (W.proj (x.a i) (X i))).map (Y i)) := by
  let y := postOf p
  let f := fun i => W.proj (x.a i) (X i)
  let Z := fun i => (W.η.arr (f i)).map (Y i)
  have r : ∀ᶠ i in U, W.Reg (x.a i) (X i) := p.ev
  have s : ∀ᶠ i in U, W.Reg (x.a i) (Y i) := q.ev
  obtain ⟨j,h⟩ := arrow x y (p := f) (.of_forall fun _ => W.proj_on ..)
  have ev : ∀ᶠ i in U, W.Reg (y.a i) (Z i) := by
    filter_upwards [r,s] with i hi ki
    dsimp only [Z,f]
    rw [hi.eta_proj]
    exact hi.reg_proj_map ki
  have lim : Tendsto (fun i => W.deg (y.a i) (Z i)) U
      (𝓝 ((c g).deg x b - (c g).deg x a)) := by
    apply (q.lim.sub p.lim).congr'
    filter_upwards [r,s,l] with i hi ki ei
    dsimp only [Z,f]
    rw [hi.eta_proj]
    exact (hi.deg_proj_map ki ei).symm
  obtain ⟨hy,le⟩ := (relax g y).lower (h.map q.rep) ev lim
  obtain ⟨T,t⟩ := (relax g y).upper hy
  have e : j.comap (j.map b) = b := by
    have a₁ := h.comap (h.map q.rep)
    refine (a₁.congr_src ?_).eq.symm.trans q.rep.eq
    filter_upwards [r,s,l] with i hi ki ei
    dsimp only [f]
    rw [hi.eta_proj,Arr.comap_map,Ob.ker_proj hi.le,Ob.src_proj,
      inf_eq_left.mpr ki.le,sup_eq_right.mpr ei]
  have tr : ∀ᶠ i in U, W.Reg (W.post (x.a i) (X i)) (T i) := t.ev
  obtain ⟨_,u⟩ := (relax g x).lower (h.comap t.rep) (by
    filter_upwards [r,tr] with i hi ti
    dsimp only [f]
    rw [hi.eta_proj]
    exact hi.reg_proj_comap ti) ((p.lim.add t.lim).congr' (by
      filter_upwards [r,tr] with i hi ti
      dsimp only [f]
      rw [hi.eta_proj]
      exact (hi.deg_proj_comap ti).symm))
  rw [e] at u
  exact ⟨_,h.map q.rep,hy,ev,(le.antisymm (le_sub_iff_add_le'.mpr u)) ▸ lim⟩

end Conjectures.Bsd.RadcomC09C10.Ultra.Raw.Frame
end