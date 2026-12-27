import Conjectures.Bsd.W28P709RoomTask.RoomLift.Sections

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM, extension and transport for strong comparisons. -/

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
/- Adapted from Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step10 and Step11. -/
-- Cat.Abel.Fork
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

open Slice
variable {C D E : Sheet}

structure Presentation (j : C.Map D) extends Slice D where
  X : C.Ob
  dom : j.Dom X
  host_eq : host = j.ob X
  valid : toSlice.Valid

namespace Presentation

variable {j : C.Map D}

def gen {X} (d : j.Dom X) : Presentation j :=
  ⟨(j.ob X).whole, X, d, rfl, valid_whole _⟩

lemma exists_obj (j : C.Map D) [j.Spans] (A : D.Ob) :
    ∃ P : Presentation j, P.obj = A := by
  obtain ⟨X,d,U,i,p,hi,mi,hp,ep⟩ := j.presents A
  let s : D.Slice := {host := j.ob X, mid := U, obj := A, i := i, p := p}
  exact ⟨⟨s, X, d, rfl, hi, hp, mi, ep⟩, rfl⟩

def Induced (P Q : Presentation j) (f : D.Arr) : Prop :=
  ∃ a, ((Arr.On (a)  (P.X)  (Q.X))) ∧ Over P.toSlice Q.toSlice (j.arr a) f

private lemma slice_fork [D.Reg] {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
    {f} (hf : (Arr.On (f)  (s.obj)  (t.obj))) :
    ∃ u, Over u s (s.host.fst t.host) s.obj.id ∧ Over u t (s.host.snd t.host) f := by
  let i := s.obj.id.pair f
  have hi : (Arr.On (i)  (s.obj)  ((HasPlus.plus (s.obj)  (t.obj)))) := On.pair (on_self _) hf
  let g : D.Slice := { host := (HasPlus.plus (s.obj)  (t.obj)), obj := s.obj, mid := s.obj, i := i, p := s.obj.id }
  have hg : g.Valid := ⟨hi, on_self _, (mono_id _).pair_left f, epi_id _⟩
  have fl := (hs.plus ht).flatten hg rfl
  refine ⟨_, fl.toOver hs.flatten_whole (hs.over_fst ht) ?_,
    fl.toOver ht.flatten_whole (hs.over_snd ht) ?_⟩
  · refine ⟨hg, valid_whole _, on_self _, on_self _, s.obj.id, on_self _, ?_, rfl⟩
    exact (show Arr.comp (s.obj.fst t.obj) g.i = s.obj.id by
      simpa only [tgt_id,hf.tgt] using Arr.fst_comp_pair s.obj.id f).trans (id_comp (tgt_id _)).symm
  · refine ⟨hg, valid_whole _, on_self _, hf, f, hf, ?_, ?_⟩
    · exact (snd_comp_pair (tgt_id _) hf.tgt hf.src.symm).trans (id_comp hf.tgt).symm
    · exact (comp_id hf.src).trans (id_comp hf.tgt).symm

lemma on_inv {r : D.Arr} {A B} (h : (Arr.On (r)  (A)  (B))) : (Arr.On (r.inv)  (B)  (A)) := by
  simp [h.src, h.tgt]

private lemma rehost {u : D.Slice} (hu : u.Valid)
    {X} (d : j.Dom X) {r} (hr : (Arr.On (r)  (j.ob X)  (u.host))) (ir : r.Iso) :
    ∃ P : Presentation j, P.X = X ∧ Over P.toSlice u r u.obj.id := by
  let v : D.Slice := {u with host := j.ob X, i := (Arr.comp (r.inv)  (u.i))}
  have k := on_inv hr
  have hv : v.Valid := ⟨k.comp hu.i, hu.p,
    ir.inv.mono.comp hu.mono (hu.i.tgt.trans k.src.symm), hu.epi⟩
  refine ⟨⟨v,X,d,rfl,hv⟩, rfl, hv, hu, hr, on_self _, u.mid.id, on_self _, ?_, ?_⟩
  · change (Arr.comp (r)  (((Arr.comp (r.inv)  (u.i))))) = (Arr.comp (u.i)  (_))
    rw [← comp_assoc, ir.comp_inv, hr.tgt, id_comp hu.i.tgt, comp_id hu.i.src]
  · exact (id_comp hu.p.tgt).trans (comp_id hu.p.src).symm

lemma fork [D.Reg] {P Q : Presentation j} {f} (hf : (Arr.On (f)  (P.obj)  (Q.obj))) :
    ∃ R : Presentation j, R.obj = P.obj ∧ R.Induced P P.obj.id ∧ R.Induced Q f := by
  obtain ⟨u,h,k⟩ := slice_fork P.valid Q.valid hf
  rw [P.host_eq, Q.host_eq] at h k
  have e : (HasPlus.plus (j.ob P.X)  (j.ob Q.X)) = u.host := h.arr.src
  have hr : (Arr.On (j.addator P.X Q.X)  (j.ob ((HasPlus.plus (P.X)  (Q.X))))  (u.host)) :=
    ⟨j.src_addator .., (j.tgt_addator ..).trans e⟩
  obtain ⟨R,eq,t⟩ := rehost h.src (j.dom_plus P.dom Q.dom) hr (j.iso_addator P.dom Q.dom)
  have h' := h.comp t
  have k' := k.comp t
  rw [j.fst_addator, comp_id h.obj.src] at h'
  rw [j.snd_addator, comp_id k.obj.src] at k'
  exact ⟨R, h'.obj.src.symm, ⟨_, ⟨eq.symm,rfl⟩, h'⟩, ⟨_, ⟨eq.symm,rfl⟩, k'⟩⟩

end Presentation

lemma over_iso {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
    {f} (hf : (Arr.On (f)  (s.host)  (t.host))) (i : f.Iso)
    (lo : f.map s.lo = t.lo) (hi : f.map s.hi = t.hi) :
    ∃ g, Over s t f g ∧ g.Iso :=
  let h := Span.over ⟨hs,ht,hf,lo.le,hi.le⟩
  ⟨_, h, h.iso i.mono lo hi⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Natural
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr Slice

variable {C D E : Sheet} {j : C.Map D}
variable {H K : D.Map E} [H.Total] [K.Total] [H.PP] [K.PP]

lemma trans_over (η : H.Trans K) {s : D.Slice} (hs : s.Valid) :
    Over (H.slice s) (K.slice s) (η.app s.host) (η.app s.obj) := by
  refine ⟨hs.map H, hs.map K, η.on _, η.on _, η.app s.mid, η.on _, ?_, ?_⟩
  · have e := η.natural' s.i (H.dom_all _) (H.dom_all _)
    rw [hs.i.src, hs.i.tgt] at e
    exact e.symm
  · have e := η.natural' s.p (H.dom_all _) (H.dom_all _)
    rw [hs.p.src, hs.p.tgt] at e
    exact e.symm

lemma trans_ext (j : C.Map D) [j.Spans] {η θ : H.Trans K}
    (h : ∀ X, j.Dom X → η.app (j.ob X) = θ.app (j.ob X)) : η = θ := by
  have e : η.app = θ.app := by
    funext Y
    obtain ⟨P,rfl⟩ := Presentation.exists_obj j Y
    have he : η.app P.host = θ.app P.host := by rw [P.host_eq, h _ P.dom]
    exact (trans_over η P.valid).unique (he ▸ trans_over θ P.valid)
  cases η
  cases θ
  cases e
  rfl

variable {a : C.Ob → E.Arr} (h : j.GeneratorIso H K a)
include h

private lemma local_iso (P : Presentation j) :
    ∃ g, Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) g ∧ g.Iso := by
  apply over_iso (P.valid.map H) (P.valid.map K) _ (h.iso _ P.dom)
  · rw [P.valid.lo_map H, P.valid.lo_map K]
    exact h.cuts _ P.dom _ (P.host_eq ▸ P.valid.lo_le)
  · rw [P.valid.hi_map H, P.valid.hi_map K]
    exact h.cuts _ P.dom _ (P.host_eq ▸ P.valid.hi_le)
  · rw [H.host_slice, K.host_slice, P.host_eq]
    exact h.on _ P.dom

private lemma natural_induced {P Q : Presentation j} {f} (hf : P.Induced Q f) {b c}
    (hb : Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) b)
    (hc : Over (H.slice Q.toSlice) (K.slice Q.toSlice) (a Q.X) c) :
    (Arr.comp (K.arr f)  (b)) = (Arr.comp (c)  (H.arr f)) := by
  obtain ⟨u,hu,o⟩ := hf
  have e := h.natural u (hu.src ▸ P.dom) (hu.tgt ▸ Q.dom)
  rw [hu.src, hu.tgt] at e
  have lhs := (o.map K).comp hb
  rw [e] at lhs
  exact lhs.unique (hc.comp (o.map H))

private lemma natural_local [D.Reg] {P Q : Presentation j} {f} (hf : (Arr.On (f)  (P.obj)  (Q.obj)))
    {b c} (hb : Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) b)
    (hc : Over (H.slice Q.toSlice) (K.slice Q.toSlice) (a Q.X) c) :
    (Arr.comp (K.arr f)  (b)) = (Arr.comp (c)  (H.arr f)) := by
  obtain ⟨R,e,l,r⟩ := Presentation.fork hf
  obtain ⟨g,hg,_⟩ := local_iso h R
  have t : g.tgt = K.ob P.obj := hg.obj.tgt.trans (congrArg K.ob e)
  have eq := natural_induced h l hg hb
  rw [H.arr_idT, K.arr_idT, id_comp t, comp_id (show b.src = H.ob P.obj from hb.obj.src)] at eq
  exact eq ▸ natural_induced h r hg hc

lemma extend_iso [D.Reg] [j.Spans] :
    ∃ η : H.Trans K, η.IsIso ∧ ∀ X, j.Dom X → η.app (j.ob X) = a X := by
  choose P ep using Presentation.exists_obj j
  choose b hb ib using fun Y => local_iso h (P Y)
  have on (Y) : (Arr.On (b Y)  (H.ob Y)  (K.ob Y)) := by
    have e := (hb Y).obj
    rw [H.obj_slice, K.obj_slice, ep] at e
    exact e
  let η : H.Trans K := {
    dom := fun _ => K.dom_all _
    app := b
    on := on
    natural' := fun f _ _ =>
      natural_local h ⟨(ep _).symm,(ep _).symm⟩ (hb f.src) (hb f.tgt) }
  refine ⟨η, fun Y _ => ib Y, ?_⟩
  intro X d
  have ax : Over (H.slice (Presentation.gen d).toSlice) (K.slice (Presentation.gen d).toSlice)
      (a (Presentation.gen d).X) (a X) := by
    change Over (H.slice (j.ob X).whole) (K.slice (j.ob X).whole) (a X) (a X)
    rw [H.slice_whole (H.dom_all _), K.slice_whole (K.dom_all _)]
    exact over_whole (h.on _ d)
  have eq := natural_local h (f := (j.ob X).id) ⟨(ep _).symm,rfl⟩ (hb (j.ob X)) ax
  rw [K.arr_idT, H.arr_idT, id_comp (on _).tgt, comp_id (h.on _ d).src] at eq
  exact eq

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.MonoCheck
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
open Slice

variable {C D E : Sheet}

private lemma over_via_iso {s t : E.Slice} (hs : s.Valid)
    (ti : (Arr.On (t.i)  (t.mid)  (t.host))) (tp : (Arr.On (t.p)  (t.mid)  (t.obj)))
    {f g b} (hf : (Arr.On (f)  (s.host)  (t.host))) (hg : (Arr.On (g)  (s.obj)  (t.obj)))
    (hb : (Arr.On (b)  (s.mid)  (t.mid)))
    (fi : f.Iso) (gi : g.Iso) (bi : b.Iso)
    (l : (Arr.comp (f)  (s.i)) = (Arr.comp (t.i)  (b))) (r : (Arr.comp (g)  (s.p)) = (Arr.comp (t.p)  (b))) :
    Over s t f g := by
  refine ⟨hs, ⟨ti,tp,?_,?_⟩, hf, hg, b, hb, l, r⟩
  · have m := fi.mono.comp hs.mono (hs.i.tgt.trans hf.src.symm)
    rw [l] at m
    have e := m.comp bi.inv.mono (Presentation.on_inv b.on_self).tgt
    rw [comp_assoc, bi.comp_inv, comp_id (ti.src.trans hb.tgt.symm)] at e
    exact e
  · have e := gi.epi.comp hs.epi (hs.p.tgt.trans hg.src.symm)
    rw [r] at e
    exact e.of_comp

variable [D.Tensor] [E.Tensor]

structure Split (H : D.Map E) (s : D.Ob → D.Ob → E.Arr) : Prop where
  on (X Y) : (Arr.On (s X Y)  (H.ob (X*Y))  (H.ob X * H.ob Y))
  iso (X Y) : (s X Y).Iso
  nat {X Y Z W f g} : ((Arr.On (f)  (X)  (Z))) → ((Arr.On (g)  (Y)  (W))) →
    (Arr.comp (H.arr f * H.arr g)  (s X Y)) = (Arr.comp (s Z W)  (H.arr (f*g)))

lemma split_ok (H : D.Map E) [H.Total] [H.Sym] : Split H H.split where
  on := H.split_on
  iso _ _ := H.iso_split (H.dom_all _) (H.dom_all _)
  nat hf hg := H.split_nat_on hf hg (H.dom_all _) (H.dom_all _) (H.dom_all _) (H.dom_all _)

variable {j : C.Map D} {H K : D.Map E} [H.Total] [H.PP]

lemma Split.overH {σ} (h : Split H σ) {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
    (v : (s*t).Valid) :
    Over (H.slice (s*t)) (H.slice s * H.slice t)
      (σ s.host t.host) (σ s.obj t.obj) :=
  over_via_iso (v.map H) ((H.arr_on hs.i).mul (H.arr_on ht.i))
    ((H.arr_on hs.p).mul (H.arr_on ht.p))
    (h.on ..) (h.on ..) (h.on s.mid t.mid) (h.iso ..) (h.iso ..) (h.iso ..)
    (h.nat hs.i ht.i).symm (h.nat hs.p ht.p).symm

lemma flat_ob (j : C.Map D) [j.FlatImage] {X} (d : j.Dom X) : (j.ob X).Flat :=
  Map.FlatImage.flat_sub d (on_self _) (mono_id _)

variable [j.FlatImage]

lemma Presentation.host_flat (P : Presentation j) : P.host.Flat :=
  P.host_eq ▸ flat_ob j P.dom

lemma Presentation.mid_flat (P : Presentation j) : P.mid.Flat :=
  Map.FlatImage.flat_sub P.dom (P.host_eq ▸ P.valid.i) P.valid.mono

variable [D.RightExact]

lemma Presentation.mul_valid (P Q : Presentation j) : (P.toSlice * Q.toSlice).Valid :=
  P.valid.mul_flat Q.valid P.host_flat Q.mid_flat

variable [K.Total] [K.PP] [K.Sym] [H.Sym]

lemma monoidal (j : C.Map D) [j.Spans] [j.FlatImage]
    (η : H.Trans K)
    (unit : (Arr.comp (K.unit)  (η.app 1)) = H.unit)
    (split : ∀ X Y, j.Dom X → j.Dom Y →
      (Arr.comp (K.split (j.ob X) (j.ob Y))  (η.app (j.ob X * j.ob Y))) =
      (Arr.comp (η.app (j.ob X) * η.app (j.ob Y))  (H.split (j.ob X) (j.ob Y)))) :
    η.Monoidal where
  unit := unit
  split A B _ _ := by
    obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
    obtain ⟨Q,rfl⟩ := Presentation.exists_obj j B
    have v := P.mul_valid Q
    have h := (split_ok H).overH P.valid Q.valid v
    have k := (split_ok K).overH P.valid Q.valid v
    have l := k.comp (trans_over η v)
    have r := ((trans_over η P.valid).mul_of_valid
        (trans_over η Q.valid) h.tgt k.tgt).comp h
    rw [host_mul, P.host_eq, Q.host_eq] at l
    rw [P.host_eq, Q.host_eq, ← split _ _ P.dom Q.dom] at r
    exact l.unique r

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Compare
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr Slice

lemma ratio_spec {E : Sheet} {A B C : E.Ob} {a b : E.Arr}
    (ha : (Arr.On (a)  (A)  (B))) (hb : (Arr.On (b)  (A)  (C))) (ia : a.Iso) (ib : b.Iso) :
    let r := (Arr.comp (b)  (a.inv))
    ((Arr.On (r)  (B)  (C))) ∧ r.Iso ∧ (Arr.comp (r)  (a)) = b := by
  have hai := Presentation.on_inv ha
  refine ⟨hb.comp hai, ib.comp ia.inv (hai.tgt.trans hb.src.symm), ?_⟩
  rw [comp_assoc, ia.inv_comp, comp_id (hb.src.trans ha.src.symm)]

variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

omit [H.Total] in
def cmp (_h : H.ExtendsAlong j F) (X Y : C.Ob) : E.Arr :=
  (Arr.comp (F.split X Y)  ((H.arr (j.split X Y)).inv))

lemma cmp_spec {X Y} (dx : j.Dom X) (dy : j.Dom Y) :
    ((Arr.On (cmp h X Y)  (H.ob (j.ob X * j.ob Y))  (H.ob (j.ob X) * H.ob (j.ob Y)))) ∧
    (cmp h X Y).Iso ∧
    (Arr.comp (cmp h X Y)  (H.arr (j.split X Y))) = F.split X Y := by
  rw [h.ob _ dx, h.ob _ dy]
  have hh := H.arr_on (j.split_on X Y)
  rw [h.ob _ (j.dom_mul dx dy)] at hh
  exact ratio_spec hh (F.split_on X Y)
    (H.iso_arrT (j.iso_split dx dy)) (F.iso_split (h.dom dx) (h.dom dy))

include h in
lemma unit_choice :
    ∃ u, ((Arr.On (u)  (H.ob 1)  (1))) ∧ u.Iso ∧ (Arr.comp (u)  (H.arr j.unit)) = F.unit := by
  have hh := H.arr_on j.unit_on
  rw [h.ob _ j.dom_one] at hh
  exact ⟨_, ratio_spec hh F.unit_on (H.iso_arrT j.iso_unit) F.iso_unit⟩

lemma cmp_nat {a b : C.Arr} (d : j.Dom a.src) (e : j.Dom a.tgt)
    (d' : j.Dom b.src) (e' : j.Dom b.tgt) :
    (Arr.comp (H.arr (j.arr a) * H.arr (j.arr b))  (cmp h a.src b.src)) =
    (Arr.comp (cmp h a.tgt b.tgt)  (H.arr (j.arr a * j.arr b))) := by
  obtain ⟨on,_,eq⟩ := cmp_spec h d d'
  obtain ⟨_,_,eq'⟩ := cmp_spec h e e'
  apply (H.iso_arrT (j.iso_split d d')).epi.cancel (by (focus (rename_i auxH11 auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 _ auxH3 _ _ _; exact Eq.trans (Eq.trans (Map.tgt_arr H (Map.split j (src a) (src b))) (congrArg (fun x => H.5 x) (Map.tgt_split j (src a) (src b)))) (Eq.symm (Eq.trans (src_comp (Map.arr H (Map.arr j a) * Map.arr H (Map.arr j b)) (cmp h (src a) (src b))) (And.left (Iff.mp on_iff on))))))) (by (focus (rename_i auxH11 auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 _ auxH3 _ _ _; exact Eq.trans (Eq.trans (Map.tgt_arr H (Map.split j (src a) (src b))) (congrArg (fun x => H.5 x) (Map.tgt_split j (src a) (src b)))) (Eq.symm (Eq.trans (src_comp (cmp h (tgt a) (tgt b)) (Map.arr H (Map.arr j a * Map.arr j b))) (Eq.trans (Map.src_arr H (Map.arr j a * Map.arr j b)) (congrArg (fun x => H.5 x) (Eq.trans (src_mul (Map.arr j a) (Map.arr j b)) (Eq.trans (congrArg (fun x => x * src (Map.arr j b)) (Map.src_arr j a)) (congrArg (fun x => Map.ob j (src a) * x) (Map.src_arr j b)))))))))))
  (focus (rewrite [comp_assoc, eq, h.arr _ d e, h.arr _ d' e', comp_assoc, ← H.arr_compT,
    j.split_nat d e d' e', H.arr_compT, ← comp_assoc (cmp h a.tgt b.tgt), eq',
    h.arr (a*b)]; rotate_left; (focus (rename_i auxH11 auxH10 _ _ auxH7 _ _ _ _ _ _ _; exact Eq.mpr (congrArg (fun x => j.1 x) (src_mul a b)) (Map.dom_mul j d d'))); (focus (rename_i auxH11 auxH10 _ _ auxH7 _ _ _ _ _ _ _; exact Eq.mpr (congrArg (fun x => j.1 x) (tgt_mul a b)) (Map.dom_mul j e e'))); (focus (rename_i auxH11 auxH10 _ _ auxH7 _ _ _ _ _ _ _; exact Eq.trans (Eq.trans (Map.tgt_arr j (a * b)) (congrArg (fun x => j.5 x) (tgt_mul a b))) (Eq.symm (Map.src_split j (tgt a) (tgt b))))); (focus (rename_i auxH11 auxH10 _ _ auxH7 _ _ _ _ _ _ _; exact Eq.trans (Map.tgt_split j (src a) (src b)) (Eq.symm (Eq.trans (src_mul (Map.arr j a) (Map.arr j b)) (Eq.trans (congrArg (fun x => x * src (Map.arr j b)) (Map.src_arr j a)) (congrArg (fun x => Map.ob j (src a) * x) (Map.src_arr j b)))))))))
  exact F.split_nat (h.dom d) (h.dom e) (h.dom d') (h.dom e')

section
variable [F.FlatImage] (P : Presentation j)
include h

omit [C.Tensor] [D.Tensor] [j.Sym] [F.Sym]

omit [H.Total] in
lemma image_host_flat : (H.slice P.toSlice).host.Flat := by
  rw [H.host_slice, P.host_eq, h.ob _ P.dom]
  exact flat_ob F (h.dom P.dom)

lemma image_mid_flat : (H.slice P.toSlice).mid.Flat :=
  Map.FlatImage.flat_sub (h.dom P.dom) (by
    rw [← h.ob _ P.dom, ← P.host_eq]
    exact (P.valid.map H).i) (P.valid.map H).mono

lemma image_mul_valid [E.RightExact] (Q : Presentation j) :
    (H.slice P.toSlice * H.slice Q.toSlice).Valid :=
  (P.valid.map H).mul_flat (Q.valid.map H) (image_host_flat h P) (image_mid_flat h Q)

end

variable [C.Rectangle] [D.Rectangle] [E.Rectangle] [j.CutSurj] [j.Rect] [F.Rect]

lemma cmp_cut {X Y} (dx : j.Dom X) (dy : j.Dom Y) {A B}
    (ha : A ≤ (j.ob X).full) (hb : B ≤ (j.ob Y).full) :
    (cmp h X Y).map (H.cut (A * B)) = H.cut A * H.cut B := by
  obtain ⟨U,hu,rfl⟩ := Map.CutSurj.cut_surj X dx A ha
  obtain ⟨V,hv,rfl⟩ := Map.CutSurj.cut_surj Y dy B hb
  (focus (rewrite [← Map.Rect.split_cut X Y dx dy U V hu hv, H.cut_mapT, ← map_comp,
    (cmp_spec h dx dy).2.2, h.cut _ (j.dom_mul dx dy), h.cut _ dx, h.cut _ dy]; rotate_left; exact hv; exact hu; (focus (rename_i auxH14 _ _ _ _ _ _ _ _ auxH5 _ _ _ _ _; exact Cut.mul_le_full hu hv)); (focus (rename_i auxH14 auxH13 _ auxH11 auxH10 _ _ _ _ auxH5 _ _ _ _ _; exact Eq.mpr (congrArg (fun x => Map.cut j (U * V) ≤ full x) (Map.src_split j X Y)) (Map.cut_le_full j (Map.dom_mul j dx dy) (Cut.mul_le_full hu hv))))))
  exact Map.Rect.split_cut X Y (h.dom dx) (h.dom dy) U V hu hv

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.GeneratorCoherence
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

structure Compatible (_h : H.ExtendsAlong j F) (u : E.Arr) (σ : D.Ob → D.Ob → E.Arr) : Prop
    extends Split H σ where
  unit_on : (Arr.On (u)  (H.ob 1)  (1))
  unit_iso : u.Iso
  unit : (Arr.comp (u)  (H.arr j.unit)) = F.unit
  eq (X Y) : j.Dom X → j.Dom Y →
    (Arr.comp (σ (j.ob X) (j.ob Y))  (H.arr (j.split X Y))) = F.split X Y

private structure Path (_h : H.ExtendsAlong j F) (X : C.Ob) (A : D.Ob) (d : D.Arr) (e a : E.Arr) : Prop where
  dom : j.Dom X
  d_on : (Arr.On (d)  (j.ob X)  (A))
  iso : d.Iso
  src : a.src = H.ob A
  tri : (Arr.comp (a)  (H.arr d)) = e

variable {X Y : C.Ob} {A B : D.Ob}

omit [C.Tensor] [D.Tensor] [E.Tensor] [j.Sym] [F.Sym] in
private lemma path_atom (dx : j.Dom X) :
    Path h X (j.ob X) (j.ob X).id (F.ob X).id (H.ob (j.ob X)).id :=
  ⟨dx, on_self _, iso_id _, rfl, by rw [H.arr_idT, comp_id (src_id _), h.ob _ dx]⟩

variable {h}

omit [C.Tensor] [D.Tensor] [E.Tensor] [j.Sym] [F.Sym] in
private lemma Path.unique {d e a b}
    (p : Path h X A d e a) (q : Path h X A d e b) : a = b := by
  have t := (H.arr_on p.d_on).tgt
  exact (H.iso_arrT p.iso).epi.cancel (t.trans p.src.symm) (t.trans q.src.symm)
    (p.tri.trans q.tri.symm)

namespace Compatible

variable {u σ} (k : Compatible h u σ)

include k

omit [H.Total] in
private lemma path_unit : Path h 1 1 j.unit F.unit u :=
  ⟨j.dom_one, j.unit_on, j.iso_unit, k.unit_on.src, k.unit⟩

omit [H.Total] in
private lemma path_pair (dx : j.Dom X) (dy : j.Dom Y) :
    Path h (X*Y) (j.ob X * j.ob Y)
      (j.split X Y) (F.split X Y) (σ (j.ob X) (j.ob Y)) :=
  ⟨j.dom_mul dx dy, j.split_on X Y, j.iso_split dx dy, (k.on ..).src, k.eq X Y dx dy⟩

private lemma mul {d d' e e' a b} (p : Path h X A d e a) (q : Path h Y B d' e' b) :
    Path h (X*Y) (A*B)
      ((Arr.comp (d*d')  (j.split X Y))) ((Arr.comp (e*e')  (F.split X Y))) ((Arr.comp (a*b)  (σ A B))) := by
  have dd := p.d_on.mul q.d_on
  have mid := (j.tgt_split X Y).trans dd.src.symm
  refine ⟨j.dom_mul p.dom q.dom, dd.comp (j.split_on X Y),
    (p.iso.mul q.iso).comp (j.iso_split p.dom q.dom) mid,
    (k.on A B).src, ?_⟩
  rw [H.arr_compT mid, comp_assoc, ← comp_assoc (σ A B), ← k.nat p.d_on q.d_on,
    comp_assoc _ (σ _ _), k.eq X Y p.dom q.dom,
    ← comp_assoc, ← comp_mul_comp ((H.arr_on p.d_on).tgt.trans p.src.symm)
      ((H.arr_on q.d_on).tgt.trans q.src.symm), p.tri, q.tri]

lemma gen_left (dx : j.Dom X) :
    (Arr.comp (u * (H.ob (j.ob X)).id)  (σ 1 (j.ob X))) = (H.ob (j.ob X)).id := by
  have p := path_atom h dx
  have q := k.mul k.path_unit p
  rw [j.split_one_mul dx, F.split_one_mul (h.dom dx), one_mul, one_mul] at q
  exact q.unique p

lemma gen_right (dx : j.Dom X) :
    (Arr.comp ((H.ob (j.ob X)).id * u)  (σ (j.ob X) 1)) = (H.ob (j.ob X)).id := by
  have p := path_atom h dx
  have q := k.mul p k.path_unit
  rw [j.split_mul_one dx, F.split_mul_one (h.dom dx), mul_one, mul_one] at q
  exact q.unique p

lemma gen_assoc {Z} (dx : j.Dom X) (dy : j.Dom Y) (dz : j.Dom Z) :
    (Arr.comp (σ (j.ob X) (j.ob Y) * (H.ob (j.ob Z)).id)  (σ (j.ob X * j.ob Y) (j.ob Z))) =
    (Arr.comp ((H.ob (j.ob X)).id * σ (j.ob Y) (j.ob Z))  (σ (j.ob X) (j.ob Y * j.ob Z))) := by
  have l := k.mul (k.path_pair dx dy) (path_atom h dz)
  have r := k.mul (path_atom h dx) (k.path_pair dy dz)
  rw [j.split_assoc dx dy dz, F.split_assoc (h.dom dx) (h.dom dy) (h.dom dz),
    mul_assoc X, mul_assoc (j.ob X)] at l
  exact l.unique r

lemma gen_swap (dx : j.Dom X) (dy : j.Dom Y) :
    (Arr.comp ((H.ob (j.ob X)).swap (H.ob (j.ob Y)))  (σ (j.ob X) (j.ob Y))) =
      (Arr.comp (σ (j.ob Y) (j.ob X))  (H.arr ((j.ob X).swap (j.ob Y)))) := by
  have on := k.on (j.ob X) (j.ob Y)
  apply (H.iso_arrT (j.iso_split dx dy)).epi.cancel (by (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 _ _ _ _; exact Eq.trans (Eq.trans (Map.tgt_arr H (Map.split j X Y)) (congrArg (fun x => H.5 x) (Map.tgt_split j X Y))) (Eq.symm (Eq.trans (src_comp (swap (Map.ob H (Map.ob j X)) (Map.ob H (Map.ob j Y))) (σ (Map.ob j X) (Map.ob j Y))) (And.left (Iff.mp on_iff on))))))) (by (focus (rename_i auxH8 auxH7 _ _ auxH4 _ _ _ _; exact Eq.trans (Eq.trans (Map.tgt_arr H (Map.split j X Y)) (congrArg (fun x => H.5 x) (Map.tgt_split j X Y))) (Eq.symm (Eq.trans (src_comp (σ (Map.ob j Y) (Map.ob j X)) (Map.arr H (swap (Map.ob j X) (Map.ob j Y)))) (Eq.trans (Map.src_arr H (swap (Map.ob j X) (Map.ob j Y))) (congrArg (fun x => H.5 x) (src_swap (Map.ob j X) (Map.ob j Y)))))))))
  (focus (rewrite [comp_assoc, k.eq _ _ dx dy, comp_assoc, ← H.arr_compT,
    j.split_swap dx dy, H.arr_compT, ← comp_assoc, k.eq _ _ dy dx, h.arr,
    h.ob _ dx, h.ob _ dy]; rotate_left; (focus (rename_i auxH8 auxH7 _ _ auxH4 _ _ _ _; exact Eq.mpr (congrArg (fun x => j.1 x) (src_swap X Y)) (Map.dom_mul j dx dy))); (focus (rename_i auxH8 auxH7 _ _ auxH4 _ _ _ _; exact Eq.mpr (congrArg (fun x => j.1 x) (tgt_swap X Y)) (Map.dom_mul j dy dx))); (focus (rename_i auxH8 auxH7 _ _ auxH4 _ _ _ _; exact Eq.trans (Eq.trans (Map.tgt_arr j (swap X Y)) (congrArg (fun x => j.5 x) (tgt_swap X Y))) (Eq.symm (Map.src_split j Y X)))); (focus (rename_i auxH8 auxH7 _ _ auxH4 _ _ _ _; exact Eq.trans (Map.tgt_split j X Y) (Eq.symm (src_swap (Map.ob j X) (Map.ob j Y)))))))
  exact F.split_swap (h.dom dx) (h.dom dy)

end Compatible

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.LiftSplit
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr Slice

variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

private def Lift (P Q : Presentation j) (u : E.Arr) : Prop :=
  Over (H.slice (P.toSlice * Q.toSlice)) (H.slice P.toSlice * H.slice Q.toSlice)
    (cmp h P.X Q.X) u

omit [H.Total] in
private lemma Lift.on {h : H.ExtendsAlong j F} {P Q u} (l : Lift h P Q u) :
    (Arr.On (u)  (H.ob (P.obj * Q.obj))  (H.ob P.obj * H.ob Q.obj)) := Over.obj l

private lemma lift_gen {X Y} (dx : j.Dom X) (dy : j.Dom Y) :
    Lift h (.gen dx) (.gen dy) (cmp h X Y) := by
  change Over (H.slice ((j.ob X).whole * (j.ob Y).whole))
    (H.slice (j.ob X).whole * H.slice (j.ob Y).whole) (cmp h X Y) _
  (focus (rewrite [← whole_mul, H.slice_whole, H.slice_whole, H.slice_whole, ← whole_mul]; rotate_left; (focus (rename_i auxH1 _; exact Map.dom_all H (Map.ob j Y))); (focus (rename_i auxH1 _; exact Map.dom_all H (Map.ob j X))); (focus (rename_i auxH7 _ _ _ _ _ auxH1 _; exact Map.dom_all H (Map.ob j X * Map.ob j Y)))))
  exact over_whole (cmp_spec h dx dy).1

variable [D.RightExact] [j.FlatImage]

private lemma natural_induced_pair {P Q R S : Presentation j} {f g : D.Arr}
    (hf : P.Induced R f) (hg : Q.Induced S g)
    {u v} (pu : Lift h P Q u) (pv : Lift h R S v) :
    (Arr.comp (H.arr f * H.arr g)  (u)) = (Arr.comp (v)  (H.arr (f*g))) := by
  obtain ⟨a,ha,t⟩ := hf
  obtain ⟨b,hb,w⟩ := hg
  have e := cmp_nat h (ha.src ▸ P.dom) (ha.tgt ▸ R.dom)
    (hb.src ▸ Q.dom) (hb.tgt ▸ S.dom)
  rw [ha.src, ha.tgt, hb.src, hb.tgt] at e
  unfold Lift at pu pv
  have l := ((t.map H).mul_of_valid (w.map H) pu.tgt pv.tgt).comp pu
  have r := pv.comp ((t.mul_of_valid w (P.mul_valid Q) (R.mul_valid S)).map H)
  rw [e] at l
  exact l.unique r

variable [C.Rectangle] [D.Rectangle] [E.Rectangle]
variable [D.Reg] [E.Reg] [E.RightExact]
variable [j.CutSurj] [j.Rect] [F.Rect] [F.FlatImage]

private lemma has_lift (P Q : Presentation j) :
    ∃ u, Lift h P Q u ∧ u.Iso := by
  have f := cmp_spec h P.dom Q.dom
  have phi : P.hi ≤ (j.ob P.X).full := P.host_eq ▸ P.valid.hi_le
  have qhi : Q.hi ≤ (j.ob Q.X).full := Q.host_eq ▸ Q.valid.hi_le
  have plo : P.lo ≤ (j.ob P.X).full := P.host_eq ▸ P.valid.lo_le
  have qlo : Q.lo ≤ (j.ob Q.X).full := Q.host_eq ▸ Q.valid.lo_le
  have v := P.mul_valid Q
  refine over_iso (v.map H) (image_mul_valid h P Q) ?_ f.2.1 ?_ ?_
  · rw [host_mul, H.host_slice, H.host_slice, H.host_slice, host_mul, P.host_eq, Q.host_eq]
    exact f.1
  · rw [v.lo_map H, P.valid.lo_mul Q.valid, H.cut_sup, Arr.map_sup,
      cmp_cut h P.dom Q.dom plo qhi, cmp_cut h P.dom Q.dom phi qlo,
      (P.valid.map H).lo_mul (Q.valid.map H), P.valid.lo_map H, Q.valid.lo_map H,
      P.valid.hi_map H, Q.valid.hi_map H]
  · rw [v.hi_map H, hi_mul, cmp_cut h P.dom Q.dom phi qhi, hi_mul,
      P.valid.hi_map H, Q.valid.hi_map H]

private lemma natural_pair {P Q R S : Presentation j} {f g : D.Arr}
    (hf : (Arr.On (f)  (P.obj)  (R.obj))) (hg : (Arr.On (g)  (Q.obj)  (S.obj)))
    {u v} (pu : Lift h P Q u) (pv : Lift h R S v) :
    (Arr.comp (H.arr f * H.arr g)  (u)) = (Arr.comp (v)  (H.arr (f*g))) := by
  obtain ⟨T,et,l,r⟩ := Presentation.fork hf
  obtain ⟨U,eu,l',r'⟩ := Presentation.fork hg
  obtain ⟨w,pw,_⟩ := has_lift h T U
  have on := pw.on
  rw [et,eu] at on
  have eq := natural_induced_pair h l l' pw pu
  rw [H.arr_idT, H.arr_idT, ← Ob.id_mul, ← Ob.id_mul, H.arr_idT,
    id_comp on.tgt, comp_id pu.on.src] at eq
  exact eq ▸ natural_induced_pair h r r' pw pv

include h in
lemma build_split [j.Spans] :
    ∃ σ, Split H σ ∧ ∀ X Y, j.Dom X → j.Dom Y →
      (Arr.comp (σ (j.ob X) (j.ob Y))  (H.arr (j.split X Y))) = F.split X Y := by
  choose P e using Presentation.exists_obj j
  choose σ l i using fun A B => has_lift h (P A) (P B)
  have on (A B) : (Arr.On (σ A B)  (H.ob (A*B))  (H.ob A * H.ob B)) := by
    have hz := (l A B).on
    rw [e A, e B] at hz
    exact hz
  refine ⟨σ, ⟨on, i, ?_⟩, ?_⟩
  · intro A B C₀ D₀ f g hf hg
    exact natural_pair h (by rw [e,e]; exact hf) (by rw [e,e]; exact hg)
      (l A B) (l C₀ D₀)
  · intro X Y dx dy
    have hp := cmp_spec h dx dy
    have eq := natural_pair h (f := (j.ob X).id) (g := (j.ob Y).id)
      ⟨(e _).symm,rfl⟩ ⟨(e _).symm,rfl⟩ (l (j.ob X) (j.ob Y)) (lift_gen h dx dy)
    rw [H.arr_idT, H.arr_idT, ← Ob.id_mul, ← Ob.id_mul, H.arr_idT,
      id_comp (on _ _).tgt, comp_id hp.1.src] at eq
    rw [eq, hp.2.2]

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.ExtendSym
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr Slice

variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

namespace Compatible
variable {h} {u σ} (k : Compatible h u σ)
include k

private lemma unit_over : Over (H.slice 1) 1 u u := by
  (focus (rewrite [← whole_one, H.slice_whole, ← whole_one]; rotate_left; (focus (rename_i auxH7 _ _ _ _ _ auxH1 _; exact Map.dom_all H 1))))
  exact over_whole k.unit_on

variable [j.Spans]

lemma left (A) :
    (Arr.comp (u * (H.ob A).id)  (σ 1 A)) = (H.ob A).id := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  have v := P.valid.map H
  have t := k.overH valid_one P.valid (by rw [one_mul]; exact P.valid)
  have l := (k.unit_over.mul_of_valid v.over_id t.tgt (by rw [one_mul]; exact v)).comp t
  have eq : (Arr.comp (u * (H.ob P.host).id)  (σ 1 P.host)) = (H.ob P.host).id := by
    rw [P.host_eq]
    exact k.gen_left P.dom
  rw [one_mul, one_mul, host_one, H.host_slice, eq] at l
  exact l.unique v.over_id

lemma right (A) :
    (Arr.comp ((H.ob A).id * u)  (σ A 1)) = (H.ob A).id := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  have v := P.valid.map H
  have t := k.overH P.valid valid_one (by rw [mul_one]; exact P.valid)
  have l := (v.over_id.mul_of_valid k.unit_over t.tgt (by rw [mul_one]; exact v)).comp t
  have eq : (Arr.comp ((H.ob P.host).id * u)  (σ P.host 1)) = (H.ob P.host).id := by
    rw [P.host_eq]
    exact k.gen_right P.dom
  rw [mul_one, mul_one, host_one, H.host_slice, eq] at l
  exact l.unique v.over_id

variable [D.RightExact] [j.FlatImage]

lemma swap_eq (A B) :
    (Arr.comp ((H.ob A).swap (H.ob B))  (σ A B)) = (Arr.comp (σ B A)  (H.arr (A.swap B))) := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  obtain ⟨Q,rfl⟩ := Presentation.exists_obj j B
  have v := P.mul_valid Q
  have w := Q.mul_valid P
  have lr := k.overH P.valid Q.valid v
  have rl := k.overH Q.valid P.valid w
  have l := ((P.valid.map H).over_swap_of_valid (Q.valid.map H) lr.tgt rl.tgt).comp lr
  have r := rl.comp ((P.valid.over_swap_of_valid Q.valid v w).map H)
  rw [H.host_slice, H.host_slice, P.host_eq, Q.host_eq, k.gen_swap P.dom Q.dom] at l
  rw [P.host_eq, Q.host_eq] at r
  exact l.unique r

lemma assoc [E.RightExact] [F.FlatImage] (A B Z) :
    (Arr.comp (σ A B * (H.ob Z).id)  (σ (A*B) Z)) = (Arr.comp ((H.ob A).id * σ B Z)  (σ A (B*Z))) := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  obtain ⟨Q,rfl⟩ := Presentation.exists_obj j B
  obtain ⟨R,rfl⟩ := Presentation.exists_obj j Z
  have v := P.mul_valid Q
  have w := Q.mul_valid R
  have triple := v.mul_flat R.valid (P.host_flat.mul Q.host_flat) R.mid_flat
  have l1 := k.overH v R.valid triple
  have r1 := k.overH P.valid w (by rw [← mul_assoc]; exact triple)
  have l2 := k.overH P.valid Q.valid v
  have r2 := k.overH Q.valid R.valid w
  have valid := l2.tgt.mul_flat (R.valid.map H)
    ((image_host_flat h P).mul (image_host_flat h Q)) (image_mid_flat h R)
  have l := (l2.mul_of_valid (R.valid.map H).over_id l1.tgt valid).comp l1
  have r := ((P.valid.map H).over_id.mul_of_valid r2 r1.tgt
      (by rw [← mul_assoc]; exact valid)).comp r1
  rw [mul_assoc, mul_assoc, host_mul, H.host_slice, P.host_eq, Q.host_eq, R.host_eq,
    k.gen_assoc P.dom Q.dom R.dom] at l
  rw [host_mul, H.host_slice, P.host_eq, Q.host_eq, R.host_eq] at r
  exact l.unique r

end Compatible

include h in
lemma extend_sym [C.Rectangle] [D.Rectangle] [E.Rectangle]
    [D.Reg] [D.RightExact] [E.Reg] [E.RightExact]
    [j.CutSurj] [j.Spans] [j.FlatImage] [F.FlatImage] [j.Rect] [F.Rect] :
    ∃ (_ : H.Sym), H.ExtendsSymAlong j F := by
  obtain ⟨u,on,iso,r⟩ := unit_choice h
  obtain ⟨σ,s,t⟩ := build_split h
  have k : Compatible h u σ := ⟨s,on,iso,r,t⟩
  let sym : H.Sym := {
    dom_one := H.dom_all _
    dom_mul := fun _ _ => H.dom_all _
    unit := u
    split := σ
    unit_on := on
    split_on := s.on
    unit_iso := iso
    split_iso := fun A B _ _ => s.iso A B
    split_one_mul := fun A _ => k.left A
    split_mul_one := fun A _ => k.right A
    split_assoc := fun A B Z _ _ _ => k.assoc A B Z
    natural := fun a b _ _ _ _ => s.nat a.on_self b.on_self
    swap := fun A B _ _ => k.swap_eq A B }
  exact ⟨sym,r,t⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end

end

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
/- Adapted from Conjectures.Bsd.ClosureRadcomStrongBuildTheory and Steps 6 and 12. -/
-- C03.Envelope.Realization
section
namespace Conjectures.Bsd.SeedC03
open Sheet Sheet.Arr Sheet.Ob

namespace Coh

variable (W : Coh) {A B : W.C.Ob} {f : W.C.Arr}

theorem saturated_im_iff (hf : (Arr.On (f)  (A)  (B))) (b : W.Bundle B) :
    W.Saturated B f.im ↔
    W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im = W.d A := by
  have e := W.η.cut_imT f
  rw [(b.saturated_ker hf).deg_eq (W.η.cut_kerT f)]
  have add : W.charge f.ker + W.charge f.im = W.d A := by
    rw [add_comm, ← hf.src]
    exact W.charge.arr_add_ker f
  rw [← add, add_right_inj]
  refine ⟨fun h => h.deg_eq e, fun h => ?_⟩
  have q : W.Reg B (W.η.arr f).im := ⟨⟨b, by exact le_trans (im_le_full (Map.arr (η W) f)) (Eq.mpr (congrArg (fun x => full x ≤ full (Map.ob (η W) B)) (Eq.trans (Map.tgt_arr (η W) f) (congrArg (fun x => (η W).5 x) (And.right (Iff.mp on_iff hf))))) (le_refl (full ((η W).5 B))))⟩, f.im, by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => full x ≤ full B) (And.right (Iff.mp on_iff hf))) (le_refl (full B))), e⟩
  rw [← W.sat_eq_of_le (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => full x ≤ full B) (And.right (Iff.mp on_iff hf))) (le_refl (full B)))) e h.le]; exact q.saturated

end Coh
end Conjectures.Bsd.SeedC03
end
-- Cat.Maps.Exact
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr

variable {C D : Sheet} (F : C.Map D)

theorem midExact_of_kernel
    (epi : ∀ f : C.Arr, F.Dom f.src → F.Dom f.tgt → f.Epi → (F.arr f).Epi)
    (kernel : ∀ g : C.Arr, F.Dom g.src → F.Dom g.tgt →
      ∃ i : C.Arr, F.Dom i.src ∧ i.Mono ∧ Exact i g ∧ Exact (F.arr i) (F.arr g)) :
    F.MidExact where
  mid {f g} h d e k := by
    obtain ⟨i, s, m, p, q⟩ := kernel g (h.mid ▸ e) k
    have t := p.mid.trans h.mid.symm
    have u : f.im = i.im := h.eq.trans p.eq.symm
    have z := epi (f.into i) (by exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f i)) d) (by exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_into f i)) s) (epi_into m t.symm u)
    (focus (rewrite [← comp_into m t.symm u.le, arr_comp]; rotate_left; exact tgt_into f i; exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f i)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_into f i)) s; exact Eq.mpr (congrArg (fun x => F.1 x) t) e))
    exact Arr.Exact.pre q z (by exact Eq.trans (Eq.trans (tgt_arr F (into f i)) (congrArg (fun x => F.5 x) (tgt_into f i))) (Eq.symm (src_arr F i)))

theorem epi_arr_of_exactOn [C.Reg] [F.ClosedSub] [F.ExactOn] {f : C.Arr}
    (h : f.Epi) (d : F.Dom f.src) (e : F.Dom f.tgt) : (F.arr f).Epi := by
  have p : ShortExact (f.src.incl f.ker) f :=
    ⟨⟨by (focus (rename_i auxH2 _ _; exact tgt_incl (src f) (ker f))), im_incl (by exact ker_le_full f)⟩, by (focus (rename_i auxH2 _ _; exact mono_incl (src f) (ker f))), h⟩
  exact (F.shortExact_arr p (by (focus (rename_i auxH2 auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl (src f) (ker f))) (dom_sub F d (ker f))))) (by (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl (src f) (ker f))) d))) e).epi

theorem mono_arr_of_exactOn [C.Coker] [F.ClosedQuot] [F.ExactOn] {f : C.Arr}
    (h : f.Mono) (d : F.Dom f.src) (e : F.Dom f.tgt) : (F.arr f).Mono := by
  have p : ShortExact f (f.tgt.proj f.im) :=
    ⟨⟨by (focus (rename_i auxH2 _ _; exact Eq.symm (src_proj (tgt f) (im f)))), (ker_proj (by exact im_le_full f)).symm⟩, h, by (focus (rename_i auxH2 _ _; exact epi_proj (tgt f) (im f)))⟩
  exact (F.shortExact_arr p d e (by (focus (rename_i auxH2 auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_proj (tgt f) (im f))) (dom_quot F e (im f)))))).mono

theorem midExact_of_exactOn [C.Ab] [F.ClosedSub] [F.ClosedQuot] [F.ExactOn] :
    F.MidExact := by
  apply F.midExact_of_kernel (fun _ d e h => F.epi_arr_of_exactOn h d e)
  intro g d e
  let p := g.src.proj g.ker
  have r : g.ker = p.ker := (ker_proj (by exact ker_le_full g)).symm
  have q := F.shortExact_arr (g.src.shortExact g.ker) (by (focus (rename_i auxH3 auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_incl (src g) (ker g)) (congrArg (fun x => sub (src g) x) r))) (dom_sub F d (ker p))))) (by (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl (src g) (ker g))) d))) (by (focus (rename_i auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r))) (dom_quot F d (ker p)))))
  unfold p at r
  have m := F.mono_arr_of_exactOn (mono_outOf (by (focus (rename_i auxH3 _ _ _; exact epi_proj (src g) (ker g)))) (by (focus (rename_i auxH3 _ _ _; exact Eq.symm (src_proj (src g) (ker g))))) r) (by (focus (rename_i auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_outOf g (proj (src g) (ker g))) (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r)))) (dom_quot F d (ker (proj (src g) (ker g))))))) (by (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_outOf g (proj (src g) (ker g)))) e)))
  have k := Arr.Exact.post q.toExact m (by (focus (rename_i auxH3 _ _ _; exact Eq.trans (Eq.trans (tgt_arr F (proj (src g) (ker g))) (congrArg (fun x => F.5 x) (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r)))) (Eq.symm (Eq.trans (src_arr F (outOf g (proj (src g) (ker g)))) (congrArg (fun x => F.5 x) (Eq.trans (src_outOf g (proj (src g) (ker g))) (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r)))))))))
  (focus (rewrite [← arr_comp, outOf_comp (by (focus (rename_i auxH3 _ _ _; exact epi_proj (src g) (ker g)))) (by (focus (rename_i auxH3 _ _ _; exact Eq.symm (src_proj (src g) (ker g))))) r.ge] at k; rotate_left; (focus (rename_i auxH3 _ _ _; exact Eq.trans (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r)) (Eq.symm (Eq.trans (src_outOf g (proj (src g) (ker g))) (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r)))))); (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_proj (src g) (ker g))) d)); (focus (rename_i auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r))) (dom_quot F d (ker (proj (src g) (ker g)))))); (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_outOf g (proj (src g) (ker g)))) e))))
  exact ⟨_, by (focus (rename_i auxH3 auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_incl (src g) (ker g)) (congrArg (fun x => sub (src g) x) r))) (dom_sub F d (ker (proj (src g) (ker g)))))), by (focus (rename_i auxH3 _ _ _; exact mono_incl (src g) (ker g))), ⟨by (focus (rename_i auxH3 _ _ _; exact tgt_incl (src g) (ker g))), im_incl (by exact ker_le_full g)⟩, k⟩

private theorem comap_im_formula {f g : C.Arr} (t : f.tgt = g.tgt) :
    f.comap g.im = (f.src.fst g.src).map (f.copair g).ker := by
  apply Cut.ext
  intro x
  rw [Arr.mem_comap, Arr.mem_map]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨y, hy, e⟩ := mem_im.mp h
    refine ⟨f.src.zip g.src x (-y), Arr.mem_ker.mpr ⟨by simp, ?_⟩, by simp [id_apply hx]⟩
    simp [t, e]
  · rintro ⟨z, hz, rfl⟩
    have k := (Arr.mem_ker.mp hz).2
    rw [copair_apply t] at k
    refine ⟨fst_mem .., ?_⟩
    rw [eq_neg_of_add_eq_zero_left k]
    exact Cut.neg_mem _ (g.apply_mem_im _)

variable [C.Reg]

namespace Canonical

def act (X : C.Ob) (U : C.Cut) : D.Cut := (F.arr (X.incl U)).im

variable [F.MidExact] [F.ClosedSub]
variable {X : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem image (d : F.Dom f.src) (e : F.Dom X) (t : f.tgt = X) :
    act F X f.im = (F.arr f).im := by
  have h : f.im = (X.incl f.im).im := (im_incl (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => full x ≤ full X) t) (le_refl (full X))))).symm
  have k := F.epi_arr (epi_into (by (focus (rename_i auxH2 _ _; exact mono_incl X (im f)))) (by (focus (rename_i auxH2 _ _; exact Eq.trans t (Eq.symm (tgt_incl X (im f)))))) h) (by (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f (Ob.incl X (im f)))) d))) (by (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_into f (Ob.incl X (im f))) (Eq.trans (src_incl X (im f)) (congrArg (fun x => sub X x) h)))) (dom_sub F e (im (Ob.incl X (im f)))))))
  (focus (rewrite [act, ← k.im_comp, ← F.arr_comp, comp_into (by (focus (rename_i auxH2 _ _; exact mono_incl X (im f)))) (by (focus (rename_i auxH2 _ _; exact Eq.trans t (Eq.symm (tgt_incl X (im f)))))) h.le]; rotate_left; (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt_into f (Ob.incl X (im f))) (Eq.trans (src_incl X (im f)) (congrArg (fun x => sub X x) h))) (Eq.symm (Eq.trans (src_incl X (im f)) (congrArg (fun x => sub X x) h))))); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f (Ob.incl X (im f)))) d)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_into f (Ob.incl X (im f))) (Eq.trans (src_incl X (im f)) (congrArg (fun x => sub X x) h)))) (dom_sub F e (im (Ob.incl X (im f)))))); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X (im f))) e)); (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt_arr F (into f (Ob.incl X (im f)))) (congrArg (fun x => F.5 x) (Eq.trans (tgt_into f (Ob.incl X (im f))) (Eq.trans (src_incl X (im f)) (congrArg (fun x => sub X x) h))))) (Eq.symm (Eq.trans (src_arr F (Ob.incl X (im f))) (congrArg (fun x => F.5 x) (Eq.trans (src_incl X (im f)) (congrArg (fun x => sub X x) h))))))); with_reducible rfl))

theorem kernel (d : F.Dom f.src) (e : F.Dom f.tgt) (t : f.src = X) :
    act F X f.ker = (F.arr f).ker := by
  subst X
  have p : Exact (f.src.incl f.ker) f := ⟨by (focus (rename_i auxH2 _ _; exact tgt_incl (src f) (ker f))), im_incl (by exact ker_le_full f)⟩
  exact (F.exact_arr p (by (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl (src f) (ker f))) (dom_sub F d (ker f))))) (by (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl (src f) (ker f))) d))) e).eq

theorem map (d : F.Dom f.src) (e : F.Dom X) (t : f.tgt = X) (U : C.Cut) :
    act F X (f.map U) = (F.arr f).map (act F f.src U) := by
  (focus (rewrite [← im_comp_incl (X := f.src), image, arr_comp, im_comp, act]; rotate_left; (focus (rename_i auxH2 _ _; exact tgt_incl (src f) U)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl (src f) U)) (dom_sub F d U))); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl (src f) U)) d)); exact Eq.mpr (congrArg (fun x => F.1 x) t) e; (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_comp f (Ob.incl (src f) U)) (src_incl (src f) U))) (dom_sub F d U))); exact e; (focus (rename_i auxH2 _ _; exact Eq.trans (tgt_comp f (Ob.incl (src f) U)) t)); exact Eq.refl (src f); with_reducible rfl))

theorem comap_im (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (t : g.tgt = f.tgt) :
    act F f.src (f.comap g.im) = (F.arr f).comap (F.arr g).im := by
  (focus (rewrite [comap_im_formula, map, kernel, ← copair_addator, ker_comp, ← fst_addator,
    map_comp, Epi.map_comap, comap_im_formula, src_arr, src_arr]; rotate_left; exact Eq.trans (tgt_arr F f) (Eq.symm (Eq.trans (tgt_arr F g) (congrArg (fun x => F.5 x) t))); exact Iso.epi (iso_addator F d k); exact le_trans (ker_le_full (copair (arr F f) (arr F g))) (Eq.mpr (Eq.trans (congrArg (fun x => full x ≤ full (tgt (addator F (src f) (src g)))) (Eq.trans (src_copair (arr F f) (arr F g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (arr F g))) (src_arr F f)) (congrArg (fun x => HasPlus.plus (ob F (src f)) x) (src_arr F g))))) (congrArg (fun x => full (HasPlus.plus (ob F (src f)) (ob F (src g))) ≤ full x) (tgt_addator F (src f) (src g)))) (le_refl (full (HasPlus.plus (ob F (src f)) (ob F (src g)))))); exact Eq.trans (tgt_addator F (src f) (src g)) (Eq.symm (Eq.trans (src_copair (arr F f) (arr F g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (arr F g))) (src_arr F f)) (congrArg (fun x => HasPlus.plus (ob F (src f)) x) (src_arr F g))))); exact Eq.symm t; exact d; exact k; exact e; exact Eq.mpr (congrArg (fun x => F.1 x) (src_copair f g)) (dom_plus F d k); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_copair f g)) e; exact Eq.trans (src_copair f g) (Eq.symm (src_fst (src f) (src g))); exact Eq.mpr (congrArg (fun x => F.1 x) (src_fst (src f) (src g))) (dom_plus F d k); exact d; exact tgt_fst (src f) (src g); exact Eq.symm t; with_reducible rfl))

theorem inf (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    act F X (U ⊓ V) = act F X U ⊓ act F X V := by
  (focus (rewrite [← im_incl u, ← im_incl v, ← Arr.map_comap, map, comap_im, Arr.map_comap, image, image]; rotate_left; (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V))); exact d; (focus (rename_i auxH2 _ _; exact tgt_incl X V)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); exact d; (focus (rename_i auxH2 _ _; exact tgt_incl X U)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V))); (focus (rename_i auxH2 _ _; exact Eq.trans (tgt_incl X V) (Eq.symm (tgt_incl X U)))); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); exact d; (focus (rename_i auxH2 _ _; exact tgt_incl X U)); with_reducible rfl))

theorem sup (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    act F X (U ⊔ V) = act F X U ⊔ act F X V := by
  (focus (rewrite [← im_incl u, ← im_incl v, ← im_copair, image, ← copair_addator,
    Epi.im_comp, im_copair, image, image]; rotate_left; (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V))); exact d; (focus (rename_i auxH2 _ _; exact tgt_incl X V)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); exact d; (focus (rename_i auxH2 _ _; exact tgt_incl X U)); (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt_arr F (Ob.incl X U)) (congrArg (fun x => F.5 x) (tgt_incl X U))) (Eq.symm (Eq.trans (tgt_arr F (Ob.incl X V)) (congrArg (fun x => F.5 x) (tgt_incl X V)))))); (focus (rename_i auxH2 _ auxH0; exact Iso.epi (iso_addator F (Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U)) (Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V))))); (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt_addator F (src (Ob.incl X U)) (src (Ob.incl X V))) (Eq.trans (congrArg (fun x => HasPlus.plus (F.5 x) (ob F (src (Ob.incl X V)))) (src_incl X U)) (congrArg (fun x => HasPlus.plus (F.5 (sub X U)) (F.5 x)) (src_incl X V)))) (Eq.symm (Eq.trans (src_copair (arr F (Ob.incl X U)) (arr F (Ob.incl X V))) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (arr F (Ob.incl X V)))) (Eq.trans (src_arr F (Ob.incl X U)) (congrArg (fun x => F.5 x) (src_incl X U)))) (congrArg (fun x => HasPlus.plus (F.5 (sub X U)) x) (Eq.trans (src_arr F (Ob.incl X V)) (congrArg (fun x => F.5 x) (src_incl X V))))))))); (focus (rename_i auxH2 _ _; exact Eq.trans (tgt_incl X U) (Eq.symm (tgt_incl X V)))); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V))); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_copair (Ob.incl X U) (Ob.incl X V)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (Ob.incl X V))) (src_incl X U)) (congrArg (fun x => HasPlus.plus (sub X U) x) (src_incl X V))))) (dom_plus F (dom_sub F d U) (dom_sub F d V)))); exact d; (focus (rename_i auxH2 _ _; exact Eq.trans (tgt_copair (Ob.incl X U) (Ob.incl X V)) (tgt_incl X U))); (focus (rename_i auxH2 _ _; exact Eq.trans (tgt_incl X U) (Eq.symm (tgt_incl X V)))); with_reducible rfl))

def data : F.PPData where
  cut := act F
  bot {X} _ := by (focus (rewrite [← im_zero X X, image, arr_zero, im_zero]; rotate_left; (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_zero X X)) auxH0)); (focus (rename_i auxH0; exact auxH0)); exact tgt_zero X X; with_reducible rfl))
  full {X} _ := by (focus (rewrite [← im_id X, image, arr_id, im_id]; rotate_left; (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_id X)) auxH0)); (focus (rename_i auxH0; exact auxH0)); exact tgt_id X; with_reducible rfl))
  inf := inf F
  sup := sup F
  map d e _ := map F d e rfl _
  comap _ _ u := by (focus (rewrite [← im_incl u, comap_im, image]; rotate_left; (focus (rename_i auxH6 _ auxH4 auxH3 auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl (tgt auxH3) auxH2)) (dom_sub F auxH0 auxH2))); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH6 _ _ auxH3 auxH2 _ _; exact tgt_incl (tgt auxH3) auxH2)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH6 _ auxH4 auxH3 auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl (tgt auxH3) auxH2)) (dom_sub F auxH0 auxH2))); (focus (rename_i auxH6 _ _ auxH3 auxH2 _ _; exact tgt_incl (tgt auxH3) auxH2)); with_reducible rfl))

end Canonical


abbrev canonicalPP [F.MidExact] [F.ClosedSub] : F.PP :=
  (Canonical.data F).pp

theorem cut_eq_im [F.PP] {X : C.Ob} {U} (d : F.Dom X) (e : F.Dom (X.sub U))
    (u : U ≤ X.full) :
    F.cut U = (F.arr (X.incl U)).im := by (focus (rewrite [← cut_im, im_incl]; rotate_left; exact u; (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) e)); (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d)); with_reducible rfl))

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Maps.RegPP
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

abbrev regPP {C D : Sheet} [C.Reg]
    (F : C.Map D) [F.MidExact] [F.ClosedSub] : F.PP :=
  F.canonicalPP

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- C03.Envelope.Move
section
namespace Conjectures.Bsd.SeedC03.Envelope
open Sheet Sheet.Arr Sheet.Ob

namespace Move

variable {W V : Coh} [W.Strict] [V.Strict]
  (g : W.G.Map V.G) [g.Total] [g.PP] [g.Sym] [g.Strict]
  {R : W.C.Ob → V.C.Ob → Prop}

structure Route where
  rel : W.C.Ob → V.C.Ob → Prop
  book : Logbook W V g rel
  deg {A B X} : rel A B → W.Reg A X →
    V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X
  total {A} : W.Bundle A → ∃ B, rel A B

variable {g}

theorem enlarge (h : Logbook W V g R)
    (pres : ∀ ⦃A B X⦄, R A B → W.Reg A X →
      V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X) :
    ∃ r : Route g, ∀ ⦃A B⦄, R A B → r.rel A B := by
  let t (A B) := ∃ P Q i, R P Q ∧ W.Isom P A i ∧ V.Isom Q B (g.arr i)
  have incl {A B} (a : R A B) : t A B := by
    refine ⟨_,_,_,a,W.isom_id (h.left a),?_⟩
    rw [g.arr_idT, ← h.eta a]
    exact V.isom_id (h.right a)
  have book : Logbook W V g t := by
    refine ⟨?_, ?_, ?_, incl h.one, ?_, ?_, ?_⟩
    · rintro A B ⟨_,_,_,_,m,_⟩; exact m.right
    · rintro A B ⟨_,_,_,_,_,n⟩; exact n.right
    · rintro A B ⟨_,_,_,_,m,n⟩
      rw [← n.on.tgt, g.tgt_arr, m.on.tgt]
    · rintro A B A' B' ⟨_,_,_,p,m,n⟩ ⟨_,_,_,q,k,l⟩
      exact ⟨_,_,_,h.mul p q,m.mul k, by rw [g.arr_mulT]; exact n.mul l⟩
    · rintro A B A' B' ⟨_,_,_,p,m,n⟩ ⟨_,_,_,q,k,l⟩
      exact ⟨_,_,_,h.plus p q,m.plus k, by rw [g.arr_plusT]; exact n.plus l⟩
    · intro A a
      obtain ⟨P,Q,p,i⟩ := h.covers a
      exact ⟨P,Q,incl p,i⟩
  refine ⟨⟨t,book,?_,?_⟩, fun _ _ => incl⟩
  · rintro A B X ⟨P,Q,i,p,m,n⟩ x
    have u := m.reg_comap x
    have e := m.iso.epi.map_comap (m.on.tgt.symm ▸ x.le)
    obtain ⟨y,d⟩ := pres p u
    have f : (g.arr i).map (g.cut (i.comap X)) = g.cut X := by
      (focus (rewrite [← g.cut_mapT, e]; rotate_left; exact comap_le_full i X; with_reducible rfl))
    refine ⟨f ▸ n.reg_map y, ?_⟩
    rw [← f, n.deg_map y, d, ← m.deg_map u, e]
  · intro A a
    obtain ⟨P,Q,p,f,hf,i⟩ := h.covers a
    have m := (W.isom_eta a hf i).inv
    exact ⟨_, P, Q, _, p, m, V.transport_isom (h.right p)
      (by rw [g.src_arr, m.on.src, h.eta p]) (g.iso_arrT m.iso)⟩

namespace Route

variable (r : Route g)
  {A C : W.C.Ob} {B D : V.C.Ob}

omit [W.Strict] [V.Strict] [g.Sym] [g.Strict] in
theorem d (a : r.rel A B) : V.d B = W.d A := by
  have e := (r.deg a (r.book.left a).reg_full).2
  rwa [g.cut_fullT, ← r.book.eta a, V.deg_full, W.deg_full] at e

theorem integral (a : r.rel A B) (c : r.rel C D) {f} (h : W.Integral A C f) :
    V.Integral B D (g.arr f) := by
  have ⟨x,e⟩ := r.deg (r.book.plus a c) h.rational.graph
  rw [g.cut_graphT] at x e
  have hf := h.on
  have q : V.Rational B D (g.arr f) :=
    ⟨r.book.right a, r.book.right c, by rw [r.book.eta a, r.book.eta c]; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_arr g f) (congrArg (fun x => g.5 x) (And.left (Iff.mp on_iff hf))), Eq.trans (Map.tgt_arr g f) (congrArg (fun x => g.5 x) (And.right (Iff.mp on_iff hf)))⟩, x⟩
  apply q.pole_zero_iff.mp
  rw [Coh.pole, e, r.d a]
  exact h.pole_zero

theorem uniq (a : r.rel A B) (b : r.rel A D) : B = D := by
  have i := r.integral a b (W.integral_id (r.book.left a))
  rw [g.arr_idT, ← r.book.eta a] at i
  exact (i.isom (iso_id _) (by rw [r.d a, r.d b])).eq

def obj (A : W.C.Ob) : V.C.Ob :=
  have : Nonempty V.C.Ob := ⟨0⟩
  Classical.epsilon (r.rel A)

omit [W.Strict] [V.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem graph (a : W.Bundle A) : r.rel A (r.obj A) :=
  Classical.epsilon_spec (r.total a)

omit [W.Strict] [V.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem bundle (a : W.Bundle A) : V.Bundle (r.obj A) :=
  r.book.right (r.graph a)

omit [W.Strict] [V.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem eta (a : W.Bundle A) : V.η.ob (r.obj A) = g.ob (W.η.ob A) :=
  r.book.eta (r.graph a)

theorem eq (a : r.rel A B) : r.obj A = B :=
  r.uniq (r.graph (r.book.left a)) a

theorem mul (a : W.Bundle A) (c : W.Bundle C) :
    r.obj (A * C) = r.obj A * r.obj C :=
  r.eq (r.book.mul (r.graph a) (r.graph c))

def arr (f : W.C.Arr) : V.C.Arr :=
  V.lift (r.obj f.src) (r.obj f.tgt) (g.arr (W.η.arr f))

omit [W.Strict] [V.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem src (f) : (r.arr f).src = r.obj f.src := V.src_lift ..
omit [W.Strict] [V.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem tgt (f) : (r.arr f).tgt = r.obj f.tgt := V.tgt_lift ..

theorem shadow {f : W.C.Arr} (a : W.Bundle f.src) (c : W.Bundle f.tgt) :
    V.η.arr (r.arr f) = g.arr (W.η.arr f) :=
  (r.integral (r.graph a) (r.graph c) (W.integral_eta a c (by exact Iff.mpr on_iff ⟨Eq.refl (Arr.src f), Eq.refl (Arr.tgt f)⟩))).eta_lift

omit [W.Strict] [V.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem arr_eq {f : W.C.Arr} {i : V.C.Arr} (a : W.Bundle f.src) (c : W.Bundle f.tgt)
    (hi : (Arr.On (i)  (r.obj f.src)  (r.obj f.tgt)))
    (e : V.η.arr i = g.arr (W.η.arr f)) :
    r.arr f = i :=
  V.lift_eq (r.bundle a) (r.bundle c) hi e

def F : W.C.Map V.C where
  Dom := W.Bundle
  dom_zero := W.bundle_zero
  dom_plus := Coh.Bundle.plus
  dom_iso i a := a.of_iso (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨Eq.refl (Arr.src auxH0), Eq.refl (Arr.tgt auxH0)⟩))) i
  ob := r.obj
  arr := r.arr
  src_arr := r.src
  tgt_arr := r.tgt
  arr_id' A a := by
    apply r.arr_eq (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (src_id A)) a) (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (tgt_id A)) a) (by (focus (rename_i auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (obj r A)) (Eq.symm (congrArg (fun x => obj r x) (src_id A))), Eq.trans (tgt_id (obj r A)) (Eq.symm (congrArg (fun x => obj r x) (tgt_id A)))⟩)))
    rw [V.η.arr_idT, W.η.arr_idT, g.arr_idT, r.eta a]
  arr_add' f l p a c := by
    apply r.arr_eq (by exact a) (by exact c) (by (focus (rename_i auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_add (arr r f) (arr r l)) (Eq.trans (src r f) (congrArg (fun x => obj r x) (And.left (Iff.mp par_iff p))))) (Eq.symm (congrArg (fun x => obj r x) (Eq.trans (src_add f l) (And.left (Iff.mp par_iff p))))), Eq.trans (Eq.trans (tgt_add (arr r f) (arr r l)) (Eq.trans (tgt r f) (congrArg (fun x => obj r x) (And.right (Iff.mp par_iff p))))) (Eq.symm (congrArg (fun x => obj r x) (Eq.trans (tgt_add f l) (And.right (Iff.mp par_iff p)))))⟩)))
    have la : W.Bundle l.src := p.1 ▸ a
    have lc : W.Bundle l.tgt := p.2 ▸ c
    (focus (rewrite [V.η.arr_addT, r.shadow, r.shadow, W.η.arr_addT, g.arr_addT]; rotate_left; exact Iff.mpr par_iff ⟨Eq.trans (Eq.trans (Map.src_arr (Coh.η W) f) (congrArg (fun x => (Coh.η W).5 x) (And.left (Iff.mp par_iff p)))) (Eq.symm (Map.src_arr (Coh.η W) l)), Eq.trans (Eq.trans (Map.tgt_arr (Coh.η W) f) (congrArg (fun x => (Coh.η W).5 x) (And.right (Iff.mp par_iff p)))) (Eq.symm (Map.tgt_arr (Coh.η W) l))⟩; exact Iff.mpr par_iff ⟨And.left (Iff.mp par_iff p), And.right (Iff.mp par_iff p)⟩; exact la; exact lc; exact a; exact c; (focus (rename_i auxH2 _ _; exact Iff.mpr par_iff ⟨Eq.trans (Eq.trans (src r f) (congrArg (fun x => obj r x) (And.left (Iff.mp par_iff p)))) (Eq.symm (src r l)), Eq.trans (Eq.trans (tgt r f) (congrArg (fun x => obj r x) (And.right (Iff.mp par_iff p)))) (Eq.symm (tgt r l))⟩)); with_reducible rfl))
  arr_comp' f l p a b c := by
    apply r.arr_eq (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (src_comp f l)) a) (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (tgt_comp f l)) c) (by (focus (rename_i auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (arr r f) (arr r l)) (src r l)) (Eq.symm (congrArg (fun x => obj r x) (src_comp f l))), Eq.trans (Eq.trans (tgt_comp (arr r f) (arr r l)) (tgt r f)) (Eq.symm (congrArg (fun x => obj r x) (tgt_comp f l)))⟩)))
    have fb : W.Bundle f.src := p ▸ b
    (focus (rewrite [V.η.arr_compT, r.shadow, r.shadow, W.η.arr_compT, g.arr_compT]; rotate_left; exact Eq.trans (Eq.trans (Map.tgt_arr (Coh.η W) l) (congrArg (fun x => (Coh.η W).5 x) p)) (Eq.symm (Map.src_arr (Coh.η W) f)); exact p; exact a; exact b; exact fb; exact c; (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt r l) (congrArg (fun x => obj r x) p)) (Eq.symm (src r f)))); with_reducible rfl))

theorem strictData : r.F.StrictData where
  dom_one := W.bundle_one
  dom_mul := Coh.Bundle.mul
  ob_one := r.eq r.book.one
  arr_mul f l a b c d := by
    change W.Bundle _ at a b c d
    change r.arr _ = r.arr f * r.arr l
    apply r.arr_eq (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (src_mul f l)) (Coh.Bundle.mul a c)) (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (tgt_mul f l)) (Coh.Bundle.mul b d))
    · rw [src_mul, tgt_mul, r.mul a c, r.mul b d]; (focus (rename_i auxH4 _ auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_mul (arr r f) (arr r l)) (Eq.trans (congrArg (fun x => x * Arr.src (arr r l)) (src r f)) (congrArg (fun x => obj r (Arr.src f) * x) (src r l))), Eq.trans (tgt_mul (arr r f) (arr r l)) (Eq.trans (congrArg (fun x => x * Arr.tgt (arr r l)) (tgt r f)) (congrArg (fun x => obj r (Arr.tgt f) * x) (tgt r l)))⟩))
    (focus (rewrite [V.η.arr_mulT, r.shadow, r.shadow, W.η.arr_mulT, g.arr_mulT]; rotate_left; exact c; exact d; exact a; exact b; with_reducible rfl))
  arr_swap X Y x y := by
    change W.Bundle _ at x y
    change r.arr _ = (r.obj _).swap (r.obj _)
    apply r.arr_eq (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (src_swap X Y)) (Coh.Bundle.mul x y)) (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (tgt_swap X Y)) (Coh.Bundle.mul y x))
    · rw [src_swap, tgt_swap, r.mul x y, r.mul y x]; (focus (rename_i auxH4 _ auxH2 _ _; exact Iff.mpr on_iff ⟨src_swap (obj r X) (obj r Y), tgt_swap (obj r X) (obj r Y)⟩))
    rw [V.η.arr_swapT, W.η.arr_swapT, g.arr_swapT, r.eta x, r.eta y]

local instance : r.F.Sym := r.strictData.sym
local instance : r.F.StrictMul := r.strictData.strictMul

theorem saturated {f : W.C.Arr} (a : W.Bundle f.src) (b : W.Bundle f.tgt)
    (s : W.Saturated f.tgt f.im) :
    V.Saturated (r.obj f.tgt) (r.arr f).im := by
  rw [W.saturated_im_iff (show (Arr.On (f)  (f.src)  (f.tgt)) by exact Iff.mpr on_iff ⟨Eq.refl (Arr.src f), Eq.refl (Arr.tgt f)⟩) b] at s
  rw [V.saturated_im_iff (show (Arr.On (r.arr f)  (r.obj f.src)  (_)) by (focus (rename_i auxH2 _ _; exact Iff.mpr on_iff ⟨src r f, tgt r f⟩))) (r.bundle b),
    r.shadow a b, ← g.cut_kerT, ← g.cut_imT,
    (r.deg (r.graph a) (a.reg_ker rfl)).2, (r.deg (r.graph b) (b.reg_im rfl)).2, r.d (r.graph a)]
  exact s

local instance : r.F.MidExact where
  mid {f l} h a b c := by
    change W.Bundle _ at a b c
    have m := h.mid
    have lb : W.Bundle l.src := m ▸ b
    have s : W.Saturated f.tgt f.im := by
      rw [m, h.eq]; exact c.saturated_ker (by exact Iff.mpr on_iff ⟨Eq.refl (Arr.src l), Eq.refl (Arr.tgt l)⟩)
    change Exact (r.arr f) (r.arr l)
    refine ⟨by (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt r f) (congrArg (fun x => obj r x) m)) (Eq.symm (src r l)))), (r.saturated a b s).eq_of_eta ((r.bundle c).saturated_ker (by (focus (rename_i auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src r l) (Eq.symm (congrArg (fun x => obj r x) m)), tgt r l⟩)))) ?_⟩
    rw [V.η.cut_imT, V.η.cut_kerT, r.shadow a b, r.shadow lb c]
    exact (g.exact_arrT (W.η.exact_arrT h)).eq

local instance : r.F.ClosedSub where
  sub_closed m b := Coh.Bundle.of_mono b (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨Eq.refl (Arr.src auxH0), Eq.refl (Arr.tgt auxH0)⟩))) m

local instance : r.F.PP := r.F.regPP

local instance : r.F.FlatImage where
  flat_sub a hi m := ((r.bundle a).of_mono hi m).flat

local instance : AdditiveDomain W.Bundle :=
  ⟨W.bundle_zero, Coh.Bundle.plus, fun i a => a.of_iso (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨Eq.refl (Arr.src auxH0), Eq.refl (Arr.tgt auxH0)⟩))) i⟩

local instance : TensorDomain W.Bundle := ⟨W.bundle_one, Coh.Bundle.mul⟩

abbrev j (W : Coh) [W.Strict] := Map.inclusion W.Bundle

local instance : (j W).Spans where
  presents A := by
    obtain ⟨p, rfl, a, e⟩ := W.exists_cover A
    exact ⟨p.src, a, p.src, p.src.id, p, ⟨src_id _, tgt_id _⟩, by exact Iso.mono (iso_id (Arr.src p)), by exact Iff.mpr on_iff ⟨Eq.refl (Arr.src p), Eq.refl (Arr.tgt p)⟩, e⟩

local instance : (j W).FlatImage where
  flat_sub a hi m := (Coh.Bundle.of_mono a hi m).flat

structure Good (H : W.C.Map V.C) [H.Sym] : Prop where
  obj {A : W.C.Ob} : W.Bundle A → H.ob A = r.obj A
  arr {f : W.C.Arr} : W.Bundle f.src → W.Bundle f.tgt → H.arr f = r.arr f
  unit : H.unit = 1
  split {A B : W.C.Ob} : W.Bundle A → W.Bundle B → H.split A B = (H.ob A * H.ob B).id



theorem good :
    ∃ (H : W.C.Map V.C) (_ : H.Total) (_ : H.PP) (_ : H.Sym), r.Good H := by
  obtain ⟨H, _, _, h⟩ := Abel.extend_aux (j W) r.F
    (fun _ _ _ _ e => e) (fun _ d => d) (fun H _ _ => ⟨H.regPP⟩)
  obtain ⟨_, k⟩ := Abel.extend_sym h
  have o {A : W.C.Ob} (a : W.Bundle A) : H.ob A = r.F.ob A := h.ob A a
  refine ⟨H, inferInstance, inferInstance, inferInstance,
    ⟨o, fun {f} => h.arr f, ?_, ?_⟩⟩
  · have e := k.unit
    rw [(j W).unit_eq_one, ← id_one] at e
    rwa [H.arr_idT, comp_id (by (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ auxH0; exact Eq.trans (Eq.trans (Map.src_unit H) (Eq.trans (o (Coh.bundle_one W)) (Map.ob_one (F r)))) (Eq.symm (Eq.trans (o (Coh.bundle_one W)) (Map.ob_one (F r))))))), r.F.unit_eq_one] at e
  · intro A B a b
    have e := k.split A B a b
    change (Arr.comp (H.split A B)  (H.arr (A * B).id)) = _ at e
    rw [o a, o b]
    rwa [H.arr_idT, comp_id (by (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ auxH0; exact Eq.trans (Eq.trans (Map.src_split H A B) (o (Coh.Bundle.mul a b))) (Eq.symm (o (Coh.Bundle.mul a b)))))), r.F.split_id a b] at e

namespace Good

variable {r} {H : W.C.Map V.C} [H.Total] [H.PP] [H.Sym] (h : r.Good H)
include h

omit [H.Total] [H.PP] [W.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem bundle (a : W.Bundle A) : V.Bundle (H.ob A) := by
  rw [h.obj a]; exact r.bundle a

omit [H.Total] [H.PP] [W.Strict] [g.Sym] [g.Strict] in
theorem d0 (a : W.Bundle A) : V.d (H.ob A) = W.d A := by
  rw [h.obj a]; exact r.d (r.graph a)

omit [W.Strict] [g.Sym] [g.Strict] in
theorem d (A) : V.d (H.ob A) = W.d A := by
  obtain ⟨p, rfl, b, e⟩ := W.exists_cover A
  let i := p.src.incl p.ker
  have s : ShortExact i p := ⟨⟨tgt_incl .., im_incl p.ker_le_full⟩, mono_incl .., e⟩
  have l := V.d_shortExact (H.shortExact_arrT s)
  have t : W.Bundle i.tgt := s.mid.symm ▸ b
  have x := t.of_mono (show (Arr.On (i)  (i.src)  (i.tgt)) by exact Iff.mpr on_iff ⟨Eq.refl (Arr.src i), Eq.refl (Arr.tgt i)⟩) s.mono
  rw [H.tgt_arr, H.src_arr, H.tgt_arr, h.d0 t, h.d0 x, W.d_shortExact s] at l
  exact add_left_cancel l.symm

omit [H.Total] [H.PP] [W.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem eta (a : W.Bundle A) :
    (V.η.comp H).ob A = (g.comp W.η).ob A := by
  rw [Map.comp_ob, h.obj a]; exact r.eta a

omit [H.Total] [H.PP] in
theorem shadow {f : W.C.Arr} (a : W.Bundle f.src) (b : W.Bundle f.tgt) :
    (V.η.comp H).arr f = (g.comp W.η).arr f := by
  rw [Map.comp_arr, h.arr a b]; exact r.shadow a b

theorem genIso : (j W).GeneratorIso (V.η.comp H) (g.comp W.η)
    (fun X => ((V.η.comp H).ob X).id) where
  on X a := ⟨src_id _, (tgt_id _).trans (h.eta a)⟩
  iso _ _ := iso_id _
  natural f a b := by
    change (Arr.comp ((g.comp W.η).arr f)  (_)) = (Arr.comp (_)  ((V.η.comp H).arr f))
    (focus (rewrite [← h.shadow a b, comp_id, id_comp]; rotate_left; exact Eq.trans (Eq.trans (Map.tgt_arr (Map.comp (Coh.η V) H) f) (Map.comp_ob (Coh.η V) H (Arr.tgt f))) (Eq.symm (Map.comp_ob (Coh.η V) H (Arr.tgt f))); exact Eq.trans (Eq.trans (Map.src_arr (Map.comp (Coh.η V) H) f) (Map.comp_ob (Coh.η V) H (Arr.src f))) (Eq.symm (Map.comp_ob (Coh.η V) H (Arr.src f))); with_reducible rfl))
  cuts X x U u := by
    change U ≤ X.full at u
    change W.Bundle X at x
    have a : W.Bundle (X.incl U).src := (src_incl X U).symm ▸ x.sub U
    have b : W.Bundle (X.incl U).tgt := (tgt_incl X U).symm ▸ x
    rw [Ob.map_id, inf_eq_left.mpr ((V.η.comp H).cut_le_fullT u),
      ← im_incl u, Map.cut_imT, Map.cut_imT, h.shadow a b]

omit h in
omit [W.Strict] [H.Total] [H.PP] in
theorem unit_eta : (V.η.comp H).unit = V.η.arr H.unit := by
  (focus (rewrite [Map.comp_unit, V.η.unit_eq_one, ← id_one, id_comp]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.tgt_arr (Coh.η V) (Map.unit H)) (Eq.trans (congrArg (fun x => (Coh.η V).5 x) (Map.tgt_unit H)) (Map.ob_one (Coh.η V))))); with_reducible rfl))

omit h in
omit [W.Strict] [H.Total] [H.PP] in
theorem split_eta (A B : W.C.Ob) :
    (V.η.comp H).split A B = V.η.arr (H.split A B) := by
  (focus (rewrite [Map.comp_split, V.η.split_idT, id_comp]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.tgt_arr (Coh.η V) (Map.split H A B)) (Eq.trans (congrArg (fun x => (Coh.η V).5 x) (Map.tgt_split H A B)) (Map.ob_mul (Coh.η V) (Map.dom_all (Coh.η V) (Map.ob H A)) (Map.dom_all (Coh.η V) (Map.ob H B)))))); with_reducible rfl))

omit [g.Total] [g.Sym] [g.Strict] [W.Strict] [H.Total] [H.PP] in
theorem unit_one : (V.η.comp H).unit = 1 := by
  rw [unit_eta, h.unit, V.η.arr_one]

omit [g.Total] [g.Sym] [g.Strict] [W.Strict] [H.Total] [H.PP] in
theorem split_id {A B : W.C.Ob} (a : W.Bundle A) (b : W.Bundle B) :
    (V.η.comp H).split A B = ((V.η.comp H).ob A * (V.η.comp H).ob B).id := by
  rw [split_eta, h.split a b, V.η.arr_idT, V.η.ob_mulT]
  rfl

theorem monoidal (n : (V.η.comp H).Trans (g.comp W.η))
    (e : ∀ A, W.Bundle A → n.app A = ((V.η.comp H).ob A).id) :
    n.Monoidal := by
  apply Abel.monoidal (j W) n
  · rw [e _ W.bundle_one, h.eta W.bundle_one, (g.comp W.η).unit_eq_one,
      (g.comp W.η).ob_one, h.unit_one, ← id_one, comp_id (by exact src_id 1)]
  · intro X Y x y
    rw [show (j W).ob X = X from rfl, show (j W).ob Y = Y from rfl]
    change W.Bundle X at x
    change W.Bundle Y at y
    rw [(g.comp W.η).split_idT, h.split_id x y, e _ (x.mul y), e _ x, e _ y,
      h.eta (x.mul y), h.eta x, h.eta y, (g.comp W.η).ob_mulT, ← id_mul]

theorem adjust (rk : ∀ X, (g.ob X).rk = X.rk) :
    ∃ i, Coh.CanAdjust H g i ∧ ∀ A, W.Bundle A → i A = (V.η.ob (H.ob A)).id := by
  obtain ⟨n, iso, e⟩ := Abel.extend_iso h.genIso
  have m := h.monoidal n e
  refine ⟨n.app, ⟨rk, h.bundle, h.d, n.on, fun A => iso _ (by (focus (rename_i auxH2 _ _; exact Iff.mpr (Map.comp_dom (Coh.η V) H A) ⟨Map.dom_all H A, Map.dom_all (Coh.η V) (Map.ob H A)⟩))),
    fun f => (n.natural' f (by (focus (rename_i auxH2 _ _; exact Iff.mpr (Map.comp_dom (Coh.η V) H (Arr.src f)) ⟨Map.dom_all H (Arr.src f), Map.dom_all (Coh.η V) (Map.ob H (Arr.src f))⟩))) (by (focus (rename_i auxH2 _ _; exact Iff.mpr (Map.comp_dom (Coh.η V) H (Arr.tgt f)) ⟨Map.dom_all H (Arr.tgt f), Map.dom_all (Coh.η V) (Map.ob H (Arr.tgt f))⟩)))).symm, ?_, ?_⟩, e⟩
  · rw [← unit_eta, ← m.unit]
    (focus (rewrite [(g.comp W.η).unit_eq_one, ← id_one,
      id_comp ((n.on _).tgt.trans (g.comp W.η).ob_one)]; with_reducible rfl))
  · intro A B
    (focus (rewrite [← split_eta, ← m.split, (g.comp W.η).split_idT,
      id_comp ((n.on _).tgt.trans ((g.comp W.η).ob_mulT _ _))]; rotate_left; (focus (rename_i auxH2 _ _; exact Iff.mpr (Map.comp_dom (Coh.η V) H A) ⟨Map.dom_all H A, Map.dom_all (Coh.η V) (Map.ob H A)⟩)); (focus (rename_i auxH2 _ _; exact Iff.mpr (Map.comp_dom (Coh.η V) H B) ⟨Map.dom_all H B, Map.dom_all (Coh.η V) (Map.ob H B)⟩)); with_reducible rfl))

end Good

theorem move (rk : ∀ X, (g.ob X).rk = X.rk) :
    ∃ K : W.Map V, K.Over g ∧ ∀ ⦃A B⦄, r.rel A B → K.c.ob A = B := by
  obtain ⟨H, _, _, _, h⟩ := r.good
  obtain ⟨i, k, id⟩ := h.adjust rk
  obtain ⟨K, τ, overH, iso, _, e⟩ := Coh.SF.strictifier.adjust k
  refine ⟨K, overH, ?_⟩
  intro A B p
  have a := r.book.left p
  rw [← r.eq p, ← h.obj a]
  exact (V.isom (h.bundle a) (τ.on A) (iso A (by (focus (rename_i auxH3 _ _ _; exact Map.dom_all H A))))
    ((e A).trans (id A a))).eq.symm

end Route
end Move

theorem transports : Transports where
  extend h rk pres := by
    obtain ⟨r, incl⟩ := Move.enlarge h pres
    obtain ⟨K, overH, eq⟩ := r.move rk
    exact ⟨K, overH, fun _ _ p => eq (incl p)⟩

end Conjectures.Bsd.SeedC03.Envelope
end
-- Hub.Compare.PressureIso
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W V : Coh}
variable {A B : W.C.Ob}

namespace Isom
variable {f : W.G.Arr} {ι : Type*} [Fintype ι] {X : W.G.Cut}

lemma loss_map (h : W.Isom A B f) (p : Pens ι W.G.Cut)
    (hx : X ≤ (W.η.ob A).full) :
    (p.map f.map).loss (f.map X) = p.loss X := by
  have le : X ≤ f.src.full := by rwa [h.on.src]
  unfold Pens.loss
  apply Finset.sum_congr rfl
  intro i _
  change p.w i * (len (f.map X) - len (f.map X ⊓ f.map (p.tgt i))) = _
  rw [← h.iso.mono.map_inf, h.iso.mono.len_map le,
    h.iso.mono.len_map (inf_le_left.trans le)]

lemma score_map (h : W.Isom A B f) (p : Pens ι W.G.Cut) (t : ℝ)
    (hx : W.Reg A X) :
    ((W.D B).penalize (p.map f.map)).score t (f.map X) =
      ((W.D A).penalize p).score t X := by
  change W.deg B (f.map X) - (p.map f.map).loss (f.map X) - t * len (f.map X) = _
  rw [h.deg_map hx, h.loss_map p hx.le, h.iso.mono.len_map (by rw [h.on.src]; exact hx.le)]
  rfl

lemma pObj_map (h : W.Isom A B f) (p : Pens ι W.G.Cut) (t : ℝ)
    (hx : W.Reg A X) :
    (W.D B).pObj (p.map f.map) t (f.map X) = (W.D A).pObj p t X := by
  change W.deg B (f.map X) + t * len (f.map X) - (p.map f.map).loss (f.map X) = _
  rw [h.deg_map hx, h.loss_map p hx.le, h.iso.mono.len_map (by rw [h.on.src]; exact hx.le)]
  rfl

lemma P_map (h : W.Isom A B f) (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).P (p.map f.map) t = (W.D A).P p t := by
  unfold Deg.P Deg.H
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro _ ⟨Y, (hy : W.Reg B Y), rfl⟩
    refine ⟨_, h.inv.reg_map hy, ?_⟩
    rw [← h.score_map p _ (h.inv.reg_map hy),
      ← Arr.map_comp, h.iso.comp_inv, Ob.map_id, h.on.tgt, inf_eq_left.mpr hy.le]
  · rintro _ ⟨X,hx,rfl⟩
    exact ⟨_, h.reg_map hx, h.score_map p _ hx⟩

end Isom

lemma Bundle.P_iso {f : W.C.Arr} (a : W.Bundle A)
    (hf : (Arr.On (f)  (A)  (B))) (i : f.Iso)
    {ι : Type*} [Fintype ι] (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).P (p.map (W.η.arr f).map) t = (W.D A).P p t :=
  (W.isom_eta a hf i).P_map p t

variable [W.Strict] [V.Strict]

def Map.Uniform (F : W.Map V) (A : W.C.Ob) : Prop :=
  ∀ {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ),
    p.Nonneg → (∀ i, p.tgt i ≤ (W.η.ob A).full) →
      (V.D (F.c.ob A)).P (p.map F.g.cut) t = (W.D A).P p t

lemma Map.uniform_of_iso (F : W.Map V) {f : W.C.Arr}
    (a : W.Bundle A) (hf : (Arr.On (f)  (A)  (B))) (i : f.Iso)
    (h : F.Uniform B) : F.Uniform A := by
  intro n p t hp le
  let q := p.map (W.η.arr f).map
  have iso := W.isom_eta a hf i
  have eq :
      (p.map F.g.cut).map (V.η.arr (F.c.arr f)).map = q.map F.g.cut := by
    rw [F.eta_arr]
    refine (show ∀ {f g : Fin n → V.G.Cut}, f = g → (Pens.mk p.w f) = Pens.mk p.w g from fun e => congrArg (Pens.mk p.w) e) (funext fun j => ?_)
    exact (F.g.cut_mapT (f := W.η.arr f) (U := p.tgt j)
      (by rw [iso.on.src]; exact le j)).symm
  have qb (j) : q.tgt j ≤ (W.η.ob B).full := by
    rw [← iso.on.tgt]
    exact Arr.map_le_full _ _
  have hf' : (Arr.On (F.c.arr f)  (F.c.ob A)  (F.c.ob B)) := by
    simp [hf.src,hf.tgt]
  rw [← (F.bundle a).P_iso hf' (F.c.iso_arrT i),
      eq, h q _ hp qb, iso.P_map]

end Conjectures.Bsd.SeedC03.Coh
end
namespace Conjectures.Bsd.SeedC03.Coh
open HeckeWeil.AR Sheet

variable {W : Coh} [W.Metric] {A : W.C.Ob}

-- Weight twice the tilt converts the objective into a distance penalty.
def probe (X : W.G.Cut) (t : ℝ) : Pens (Fin 1) W.G.Cut :=
  ⟨fun _ => 2 * t, fun _ => X⟩

omit [W.Metric] in
theorem probeScore (A : W.C.Ob) (X Y : W.G.Cut) (t : ℝ) :
    ((W.D A).penalize (probe X t)).score (-t) Y =
      W.deg A Y + t * len X - t * dist Y X := by
  rw [Cut.dist_eq]
  simp only [Deg.score, Deg.penalize, D, Pens.loss, probe, Fin.sum_univ_one, d1, gap,
    inf_comm X Y]
  ring

theorem probeBound (a : W.Bundle A) (X : W.G.Cut) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (((W.D A).penalize (probe X t)).score (-t) ''
      {y | ((W.D A).penalize (probe X t)).Reg y}) := by
  obtain ⟨c,hc⟩ := Metric.bdd a
  refine ⟨c + t * len X, ?_⟩
  rintro _ ⟨Y,hY,rfl⟩
  rw [probeScore]
  exact (sub_le_self _ (mul_nonneg ht dist_nonneg)).trans (add_le_add_left (hc hY) _)

-- Recover the closed hypograph from all one-target pressure tests.
theorem probeRecover (a : W.Bundle A) (X : W.G.Cut) (d : ℝ) :
    (W.Reg A X ∧ d ≤ W.deg A X) ↔
      ∀ t : ℝ, 0 ≤ t → d + t * len X ≤ (W.D A).P (probe X t) t := by
  constructor
  · rintro ⟨r,l⟩ t ht
    apply le_trans _ (le_csSup (probeBound a X ht) (Set.mem_image_of_mem _ (show X ∈
      {y | ((W.D A).penalize (probe X t)).Reg y} from r)))
    rw [probeScore, dist_self, mul_zero, sub_zero]
    exact add_le_add_left l _
  intro h
  by_contra hn
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (Metric.closed a).isOpen_compl (X,d) hn
  obtain ⟨c,hc⟩ := Metric.bdd a
  obtain ⟨Y,r⟩ : ∃ Y, W.Reg A Y := by
    exact ⟨⊥, ⟨a,bot_le⟩, ⊥,bot_le,Sheet.Map.PP.bot⟩
  -- Outside the ball the penalty dominates the global degree bound.
  let t := max 0 ((c - d + δ)/δ)
  have ht : 0 ≤ t := le_max_left _ _
  have htδ : c - d + δ ≤ t * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  have u : (W.D A).P (probe X t) t ≤ d + t * len X - δ / 2 := by
    refine csSup_le ⟨_, Y, r, rfl⟩ ?_
    rintro _ ⟨Z,hZ,rfl⟩
    rw [probeScore]
    by_cases hz : dist Z X < δ
    · have m : W.deg A Z < d - δ / 2 := by
        by_contra! he
        apply hball (a := (Z,d - δ / 2)) _ ⟨hZ,he⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
        exact ⟨hz, by constructor <;> linarith⟩
      linarith [mul_nonneg ht (dist_nonneg (x := Z) (y := X))]
    · linarith [hc (show W.Reg A Z from hZ), mul_le_mul_of_nonneg_left (le_of_not_gt hz) ht]
  linarith [h t ht]

end Conjectures.Bsd.SeedC03.Coh

namespace Conjectures.Bsd.SeedC03.Coh.Strong.Builder
open Sheet HeckeWeil.AR
variable {W V : Coh} [W.Metric] [V.Metric]
  {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
  {R : W.C.Ob → V.C.Ob → Prop} (h : Builder W V g R)
include h

theorem preserves {A B X} (r : R A B) (hx : W.Reg A X) :
    V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X := by
  have : g.ClosedSub := ⟨fun _ _ => Sheet.Map.Total.all _⟩
  have : g.LengthPreserving := .of_rk (fun _ _ => h.rk _)
  have e := g.len_cut (Sheet.Map.Total.all _) hx.le
  have equiv (d : ℝ) : (V.Reg B (g.cut X) ∧ d ≤ V.deg B (g.cut X)) ↔
      (W.Reg A X ∧ d ≤ W.deg A X) := by
    rw [probeRecover (h.bundle r).2, probeRecover hx.bundle, e]
    refine forall_congr' fun t => forall_congr' fun ht => ?_
    have z := h.P_fin r (probe X t) t (fun _ => mul_nonneg (by norm_num) ht) (fun _ => hx.le)
    exact iff_of_eq (congrArg (fun q => d + t * len X ≤ q) z)
  obtain ⟨hy,u⟩ := (equiv _).mpr ⟨hx,le_rfl⟩
  exact ⟨hy,le_antisymm ((equiv _).mp ⟨hy,le_rfl⟩).2 u⟩

variable [W.Strict] [V.Strict]

theorem construct :
    ∃ F : Strong W V, F.toMap.Over g ∧ ∀ ⦃A B⦄, R A B → F.c.ob A = B := by
  have book : Envelope.Logbook W V g R := by
    refine ⟨fun r => (h.bundle r).1, fun r => (h.bundle r).2, h.η, h.one, h.mul, h.plus, ?_⟩
    intro A ha
    obtain ⟨_,_,f,r,hf,i⟩ := h.ess ha
    exact ⟨_,_,r,f.inv,(by simp [hf.src,hf.tgt]),i.inv⟩
  obtain ⟨F,hF,e⟩ := Envelope.transports.extend book h.rk (fun _ _ _ => h.preserves)
  refine ⟨⟨F,?_⟩,hF,e⟩
  intro A ha
  change F.Uniform A
  obtain ⟨A',B,r,f,hf,i⟩ := book.covers ha
  refine F.uniform_of_iso ha hf i ?_
  intro n p t hp le
  rw [e r, funext hF.cut]
  exact h.P_fin r p t hp le

theorem singleValued {A B C} (hb : R A B) (hc : R A C) : B = C := by
  obtain ⟨_, _, e⟩ := h.construct
  exact (e hb).symm.trans (e hc)

end Conjectures.Bsd.SeedC03.Coh.Strong.Builder

theorem Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed.build_strong : (Conjectures.Bsd.SeedC03.Coh.Strong.BuildTheory) := by
  exact ⟨fun h => h.construct⟩

end
