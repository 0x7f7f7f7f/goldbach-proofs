import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Intervals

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

variable {ι : Type} {U : Ultrafilter ι} {W : Coh} [W.Core]
    {u : UPBundle U (fun _ => W.G)} {G : Sheet}
    {g : u.D.Map G} [g.Total] [g.PP]
    {l m n k : UPLink u g}
    {f p : ι → W.G.Arr} {a b : G.Arr}

theorem toLink_sum (l m : UPLink u g) :
    (l.sumLink m).toLink = HasPlus.plus l.toLink m.toLink :=
  Map.Link.ext (u.ob_plus l.fits m.fits) rfl

theorem Arr.of_link (h : ∀ᶠ i in U, Sheet.Arr.On (f i) (l.src i) (m.src i))
    (e : l.toLink.arr m.toLink (u.data.arr f) = a) : l.Arr m f a := by
  refine ⟨h,?_⟩
  exact (show l.Arr m f (l.arr m f) from ⟨h,rfl⟩).rep.symm.trans e

theorem Arr.on (h : l.Arr m f a) : Sheet.Arr.On a l.tgt m.tgt := by
  rw [← h.rep]
  exact l.toLink.arr_on m.toLink _

theorem Arr.congr_src (h : l.Arr m f a) (e : ∀ᶠ i in U, f i = p i) : l.Arr m p a :=
  .of_link ((h.host.and e).mono fun _ z => z.2 ▸ z.1) (by rw [← u.data.arr_congr e,h.rep])

theorem Arr.comp (hp : m.Arr n p b) (hf : l.Arr m f a) :
    l.Arr n (fun i => Sheet.Arr.comp (p i) (f i)) (Sheet.Arr.comp b a) := by
  refine Arr.of_link ?_ ?_
  · filter_upwards [hf.host,hp.host] with i h k using ⟨h.src,k.tgt⟩
  rw [u.data.arr_comp hp.fitted hf.fitted, Map.Link.arr_comp _ _ _ hf.typed hp.typed,hf.rep,hp.rep]

theorem arr_id (l : UPLink u g) : l.Arr l (fun i => (l.src i).id) l.tgt.id := by
  apply Arr.of_link (.of_forall fun _ => ⟨rfl,rfl⟩)
  rw [u.data.arr_id l.fits]
  exact l.toLink.arr_id

theorem arr_fst (l m : UPLink u g) :
    (l.sumLink m).Arr l (fun i => (l.src i).fst (m.src i)) (l.tgt.fst m.tgt) := by
  apply Arr.of_link (.of_forall fun _ => ⟨rfl,rfl⟩)
  rw [u.data.arr_fst l.fits m.fits,toLink_sum]
  exact l.toLink.arr_fst m.toLink

theorem arr_snd (l m : UPLink u g) :
    (l.sumLink m).Arr m (fun i => (l.src i).snd (m.src i)) (l.tgt.snd m.tgt) := by
  apply Arr.of_link (.of_forall fun _ => ⟨rfl,rfl⟩)
  rw [u.data.arr_snd l.fits m.fits,toLink_sum]
  exact l.toLink.arr_snd m.toLink

theorem arr_zero (l m : UPLink u g) :
    l.Arr m (fun i => (l.src i).zero (m.src i)) (l.tgt.zero m.tgt) := by
  let z := fun i => (l.src i).zero (m.src i)
  have h : l.Arr m z (l.arr m z) := ⟨.of_forall fun _ => ⟨rfl,rfl⟩,rfl⟩
  have e : l.arr m z = l.arr m z + l.arr m z := by
    rw [← h.rep, ← Map.Link.arr_add _ _ h.typed h.typed, ← u.data.arr_add h.fitted h.fitted]
    exact congrArg (l.toLink.arr m.toLink) (u.data.arr_congr
      (.of_forall fun i => (Sheet.Arr.add_zero_arr (z i) _ _).symm))
  refine ⟨h.host,Sheet.Arr.ext h.on.src h.on.tgt (fun x => ?_)⟩
  have q := Sheet.Arr.congr_apply e x
  rw [Sheet.Arr.add_apply (Sheet.Arr.Par.refl _)] at q
  simpa using q.symm

theorem Arr.pair (h : l.Arr m f a) (j : l.Arr n p b) :
    l.Arr (m.sumLink n) (fun i => (f i).pair (p i)) (a.pair b) := by
  let q := fun i => (f i).pair (p i)
  have r : l.Arr (m.sumLink n) q (l.arr (m.sumLink n) q) :=
    ⟨(h.host.and j.host).mono fun _ z => z.1.pair z.2,rfl⟩
  have e := ((m.arr_fst n).comp r).congr_src (p := f) (by
    filter_upwards [h.host,j.host] with i u v
    rw [← u.tgt,← v.tgt]
    exact Sheet.Arr.fst_comp_pair ..)
  have d := ((m.arr_snd n).comp r).congr_src (p := p) (by
    filter_upwards [h.host,j.host] with i u v using
      Sheet.Arr.snd_comp_pair u.tgt v.tgt (u.src.trans v.src.symm))
  have eq : (l.arr (m.sumLink n) q).tgt = Ob.plus m.tgt n.tgt := r.on.tgt
  exact ⟨r.host,(Sheet.Arr.pair_eta eq).symm.trans
    (congrArg₂ Sheet.Arr.pair (e.eq.symm.trans h.eq) (d.eq.symm.trans j.eq))⟩

theorem arr_inr (l m : UPLink u g) :
    m.Arr (l.sumLink m) (fun i => (l.src i).inr (m.src i)) (l.tgt.inr m.tgt) := by
  have p (X Y : G.Ob) : (Y.zero X).pair Y.id = X.inr Y := by
    simpa only [Ob.fst_inr,Ob.snd_inr] using
      (Sheet.Arr.pair_eta (f := X.inr Y) (X := X) (Y := Y) rfl)
  rw [← p]
  apply ((m.arr_zero l).pair m.arr_id).congr_src
  exact .of_forall fun i => by
    simpa only [Ob.fst_inr,Ob.snd_inr] using
      (Sheet.Arr.pair_eta (f := (l.src i).inr (m.src i)) (X := l.src i) (Y := m.src i) rfl)

theorem arr_plusSwap (l m : UPLink u g) :
    (l.sumLink m).Arr (m.sumLink l) (fun i => (l.src i).plusSwap (m.src i))
      (l.tgt.plusSwap m.tgt) :=
  (l.arr_snd m).pair (l.arr_fst m)

theorem arr_plusAssoc (l m n : UPLink u g) :
    ((l.sumLink m).sumLink n).Arr (l.sumLink (m.sumLink n))
      (fun i => (l.src i).plusAssoc (m.src i) (n.src i)) (l.tgt.plusAssoc m.tgt n.tgt) :=
  ((l.arr_fst m).comp ((l.sumLink m).arr_fst n)).pair
    (((l.arr_snd m).comp ((l.sumLink m).arr_fst n)).pair ((l.sumLink m).arr_snd n))

theorem Arr.plus (h : l.Arr m f a) (j : n.Arr k p b) :
    (l.sumLink n).Arr (m.sumLink k) (fun i => HasPlus.plus (f i) (p i)) (HasPlus.plus a b) := by
  rw [Sheet.Arr.plus_eq_pair,h.on.src,j.on.src]
  apply ((h.comp (l.arr_fst n)).pair (j.comp (l.arr_snd n))).congr_src
  filter_upwards [h.host,j.host] with i u v
  rw [Sheet.Arr.plus_eq_pair,u.src,v.src]

theorem Arr.graph (h : l.Arr m f a) :
    (l.sumLink m).Cut (fun i => (f i).graph) a.graph := by
  apply Cut.mkRep (h.host.mono fun _ z => z.graph_le_full)
  rw [toLink_sum,u.cut_graph h.fitted,Map.Link.cut_graph _ _ h.typed,h.rep]

theorem Cut.box {A B : ι → W.G.Cut} {a b : G.Cut} (h : l.Cut A a) (j : m.Cut B b) :
    (l.sumLink m).Cut (fun i => (l.src i).box (m.src i) (A i) (B i))
      (l.tgt.box m.tgt a b) := by
  rw [Ob.box_eq]
  apply (((l.arr_fst m).comap h).inf ((l.arr_snd m).comap j)).congr_src
  exact .of_forall fun i => (Ob.box_eq _ _).symm

end Conjectures.Bsd.RadcomC09C10.UPLink
end