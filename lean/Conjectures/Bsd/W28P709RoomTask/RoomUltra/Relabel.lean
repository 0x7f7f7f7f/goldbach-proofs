import Conjectures.Bsd.W28P709RoomTask.RoomUltra.DirectSum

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


namespace Conjectures.Bsd.RadcomC09C10.UPLink
open Sheet.Arr

variable {ι : Type} {U : Ultrafilter ι} {W : Coh} [W.Core]
    {u : UPBundle U (fun _ => W.G)} {G : Sheet}
    {g : u.D.Map G} [g.Total] [g.PP]
    {l m n k : UPLink u g}
    {f p : ι → W.G.Arr} {a b : G.Arr}

theorem Arr.im (h : l.Arr m f a) : m.Cut (fun i => (f i).im) a.im := by
  rw [← Sheet.Arr.map_full h.on.src]
  exact (h.map l.full_rep).congr_src (h.host.mono fun _ t => Sheet.Arr.map_full t.src)

theorem Arr.ker (h : l.Arr m f a) : l.Cut (fun i => (f i).ker) a.ker :=
  h.comap m.bot_rep

theorem Arr.mono (h : l.Arr m f a) (e : ∀ᶠ i in U, (f i).Mono) : a.Mono :=
  (h.ker.congr_src (e.mono fun _ t => t.ker)).eq.symm.trans l.bot_rep.eq

theorem Arr.epi (h : l.Arr m f a) (e : ∀ᶠ i in U, (f i).Epi) : a.Epi := by
  have eq := h.im.congr_src ((e.and h.host).mono fun _ t => t.1.im.trans (congrArg Ob.full t.2.tgt))
  exact (eq.eq.symm.trans m.full_rep.eq).trans (congrArg Ob.full h.on.tgt.symm)

def rename (l : UPLink u g) {Y : G.Ob} {a : G.Arr} (t : Sheet.Arr.On a l.tgt Y) (i : a.Iso) :
    UPLink u g where
  src := l.src
  tgt := Y
  fits := l.fits
  dom := l.dom
  iso := Sheet.Arr.comp a l.iso
  iso_on := ⟨l.iso_on.src,t.tgt⟩
  isIso := i.comp l.isIso (l.iso_on.tgt.trans t.src.symm)

theorem arr_rename (l : UPLink u g) {Y : G.Ob} {a : G.Arr} (t : Sheet.Arr.On a l.tgt Y)
    (i : a.Iso) : l.Arr (l.rename t i) (fun i => (l.src i).id) a := by
  apply Arr.of_link (.of_forall fun _ => ⟨rfl,rfl⟩)
  rw [u.data.arr_id l.fits]
  refine Map.Link.arr_eq l.toLink (l.rename t i).toLink rfl t.src ?_
  rw [g.arr_idT,comp_id (show (l.rename t i).toLink.iso.src = g.ob (u.data.ob l.src) from
    (l.rename t i).iso_on.src)]
  rfl

theorem Arr.into [G.Ab] (h : l.Arr m f a) (e : ∀ᶠ i in U, (f i).Mono)
    {z : G.Cut} (r : m.Cut (fun i => (f i).im) z) :
    ∃ n : UPLink u g, n.src = l.src ∧ n.tgt = m.tgt.sub z ∧ n.Arr m f (m.tgt.incl z) := by
  let j := m.tgt.incl z
  have ij : j.Mono := Ob.mono_incl ..
  have et : a.tgt = j.tgt := h.on.tgt.trans (Ob.tgt_incl ..).symm
  have ei : a.im = j.im := (h.im.eq.symm.trans r.eq).trans (Ob.im_incl r.le_full).symm
  have s := iso_into (h.mono e) ij et ei
  have t : Sheet.Arr.On (a.into j) l.tgt (m.tgt.sub z) :=
    ⟨(src_into ..).trans h.on.src,(tgt_into ..).trans (Ob.src_incl ..)⟩
  let n := l.rename t s
  refine ⟨n,rfl,rfl,Arr.of_link h.host ?_⟩
  refine Map.Link.arr_eq n.toLink m.toLink h.typed.src (Ob.src_incl ..) ?_
  change Sheet.Arr.comp j (Sheet.Arr.comp (a.into j) l.iso) = _
  rw [← Sheet.Arr.comp_assoc,comp_into ij et ei.le,← h.rep]
  exact Map.Link.arr_iso l.toLink m.toLink h.typed.src

theorem Arr.outOf [G.Ab] (h : l.Arr m f a) (e : ∀ᶠ i in U, (f i).Epi)
    {z : G.Cut} (r : l.Cut (fun i => (f i).ker) z) :
    ∃ n : UPLink u g, n.src = m.src ∧ n.tgt = l.tgt.quot z ∧ l.Arr n f (l.tgt.proj z) := by
  let j := l.tgt.proj z
  have ej : j.Epi := Ob.epi_proj ..
  have es : j.src = a.src := (Ob.src_proj ..).trans h.on.src.symm
  have ek : j.ker = a.ker := (Ob.ker_proj r.le_full).trans (r.eq.symm.trans h.ker.eq)
  have s := iso_outOf ej (h.epi e) es ek
  have t : Sheet.Arr.On (j.outOf a) m.tgt (l.tgt.quot z) :=
    ⟨(src_outOf ..).trans h.on.tgt,(tgt_outOf ..).trans (Ob.tgt_proj ..)⟩
  have k := (m.arr_rename t s).comp h
  rw [outOf_comp (h.epi e) es ek.ge] at k
  exact ⟨m.rename t s,rfl,rfl,k.congr_src (h.host.mono fun _ v => id_comp v.tgt)⟩

end Conjectures.Bsd.RadcomC09C10.UPLink
end