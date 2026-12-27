import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Frames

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
namespace Conjectures.Bsd.RadcomC09C10.Ultra.Raw

variable {ι : Type} {U : Ultrafilter ι} {W V : Coh} [W.Core]
    {u : UPBundle U (fun _ => W.G)}
    {g : u.D.Map V.G} [g.Total] [g.PP] [g.Sym]
    (r : Envelope.Realization V (c g) (P g) Frame.one)

/-- The relation uses the specified link, including its comparison isomorphism. -/
def Pass (A : ι → W.C.Ob) (l : UPLink u g) (B : V.C.Ob) : Prop :=
  ∃ x : Frame g, x.a = A ∧ x.l = l ∧ r.send x = B

theorem typed {A l B} (h : Pass r A l B) :
    Adm U (fun _ => W) A ∧ (∀ᶠ i in U, W.η.ob (A i) = l.src i) ∧
      V.Bundle B ∧ V.η.ob B = l.tgt := by
  obtain ⟨x,rfl,rfl,rfl⟩ := h
  exact ⟨x.adm,x.eta,r.bundle trivial,r.eta trivial⟩

theorem exists_pass {A} (h : Adm U (fun _ => W) A) (l : UPLink u g)
    (e : ∀ᶠ i in U, W.η.ob (A i) = l.src i) : ∃ B, Pass r A l B :=
  ⟨_,⟨A,l,h,e⟩,rfl,rfl,rfl⟩

theorem exists_src (hr : r.Onto) {B} (b : V.Bundle B) : ∃ A l, Pass r A l B := by
  obtain ⟨x,_,e⟩ := hr b
  exact ⟨_,_,x,rfl,rfl,e⟩

theorem pass_mul {A l B C m D} (a : Pass r A l B) (b : Pass r C m D) :
    Pass r (fun i => A i * C i) (l.tensorLink m) (B * D) := by
  obtain ⟨x,rfl,rfl,rfl⟩ := a
  obtain ⟨y,rfl,rfl,rfl⟩ := b
  exact ⟨x.mul y,rfl,rfl,r.box trivial trivial⟩

theorem pass_plus {A l B C m D} (a : Pass r A l B) (b : Pass r C m D) :
    Pass r (fun i => Ob.plus (A i) (C i)) (l.sumLink m) (Ob.plus B D) := by
  obtain ⟨x,rfl,rfl,rfl⟩ := a
  obtain ⟨y,rfl,rfl,rfl⟩ := b
  exact ⟨x.plus y,rfl,rfl,r.plus trivial trivial⟩

variable [g.LengthPreserving] [FreeUl U]

theorem pass_relax {A l B} (a : Pass r A l B) :
    DegRelax U l.Cut (fun i => W.D (A i)) (V.D B) := by
  obtain ⟨x,rfl,rfl,rfl⟩ := a
  exact (relax g x).congr (.of_forall fun _ => ⟨fun _ => Iff.rfl,fun _ => rfl⟩)
    ⟨fun _ => (r.reg trivial).symm,fun h => (r.deg h).symm⟩

theorem pass_law [V.Core] (hr : r.Onto) :
    PassLaw U (fun _ => W) V u g (Pass r) where
  typed := typed r
  exists_pass := exists_pass r
  exists_src := exists_src r hr
  relax := pass_relax r
  pass_zero l h := by
    have e : ∀ᶠ i in U, W.η.ob (0 : W.C.Ob) = l.src i := by
      rw [h.1]
      exact .of_forall fun _ => W.tor_iff_zero.mp W.tor_zero
    obtain ⟨B,a⟩ := exists_pass r (Adm.const U W.bundle_zero) l e
    obtain ⟨_,_,b,f⟩ := typed r a
    exact (b.eq_zero (V.tor_iff_zero.mpr (f.trans h.2))) ▸ a
  pass_one l h := ⟨Frame.one,rfl,h.eq,r.unit⟩
  pass_mul n a b h := h.eq ▸ pass_mul r a b
  pass_plus n a b h := h.eq ▸ pass_plus r a b

theorem core_and_pass [g.IsEquiv] [V.Strict] [V.G.Complete] [V.G.FreeShape]
    (hr : r.Onto) : ∃ _ : V.Core, PassLaw U (fun _ => W) V u g (Pass r) := by
  obtain ⟨v⟩ := Ultra.core (Pass r) (typed r) (exists_src r hr) (pass_relax r) (pass_mul r)
  exact ⟨v,pass_law r hr⟩

end Conjectures.Bsd.RadcomC09C10.Ultra.Raw

namespace Conjectures.Bsd.RadcomC09C10.Ultra
open Raw

theorem over_of_onto {ι : Type} {U : Ultrafilter ι} [FreeUl U] {W : Coh} [W.Core]
    {u : UPBundle U (fun _ => W.G)}
    {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
    [G.Tag] [G.Length] [G.Complete] [G.ProductLength] [G.FreeShape]
    (g : u.D.Map G) [g.Total] [g.PP] [g.Sym] [g.IsEquiv] [g.LengthPreserving]
    (h : ∃ (O : Coh.Over G) (_ : O.coh.Strict),
      ∃ r : Envelope.Realization O.coh (c g) (P g) Frame.one, r.Onto) :
    ∃ (O : Coh.Over G) (_ : O.coh.Core), ∃ Q, PassLaw U (fun _ => W) O.coh u g Q := by
  obtain ⟨O,s,r,hr⟩ := h
  obtain ⟨v,hv⟩ := core_and_pass r hr
  exact ⟨O,v,_,hv⟩

end Conjectures.Bsd.RadcomC09C10.Ultra
end
