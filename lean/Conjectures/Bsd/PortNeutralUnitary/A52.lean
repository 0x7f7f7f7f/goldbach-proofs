import Conjectures.Bsd.PortNeutralUnitary.A51

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Abel.Extend.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
variable {C D E : Sheet} [D.Ab] [E.Ab]
variable (j : C.Map D) [j.PP] [j.Embeds] [j.Spans]
variable (F : C.Map E) [F.PP]

omit [D.Ab] in
lemma choose_pair (inj : Set.InjOn j.ob {X | j.Dom X})
    (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X) :
    ∃ P : D.Ob → PairWin j F, (∀ Z, (P Z).src.obj = Z) ∧
      ∀ X (d : j.Dom X), P (j.ob X) = .full d (dom d) := by
  have ij : Function.Injective (fun x : {X // j.Dom X} => j.ob x.val) :=
    fun x y h => Subtype.ext (inj x.property y.property h)
  have exists_pair (Z) : ∃ w : PairWin j F, w.src.obj = Z := by
    obtain ⟨I,A,h⟩ := has_window j Z
    exact ⟨⟨I,A,.canon (dom A.dom)⟩, h⟩
  obtain ⟨P, hP, h⟩ := choose_fixed (Data := fun _ => PairWin j F)
    (fun Z w => w.src.obj = Z) ij (fun x => .full x.property (dom x.property))
    (fun _ => rfl) exists_pair
  exact ⟨P, hP, fun X d => h ⟨X,d⟩⟩

omit [j.Spans] in
lemma make_map (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X)
    (P : D.Ob → PairWin j F) (hP : ∀ Z, (P Z).src.obj = Z) :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.MidExact), (∀ Z, H.ob Z = (P Z).tgt.obj) ∧
      ∀ f, Follows (P f.src) (P f.tgt) f (H.arr f) := by
  choose r hr using fun f : D.Arr =>
    has_follower dom (P f.src) (P f.tgt) (f := f) ⟨(hP _).symm, (hP _).symm⟩
  let H : D.Map E := {
    Dom := fun _ => True
    dom_zero := trivial
    dom_plus := fun _ _ => trivial
    dom_iso := fun _ _ => trivial
    ob := fun Z => (P Z).tgt.obj
    arr := r
    src_arr := fun f => (hr f).tgt.src
    tgt_arr := fun f => (hr f).tgt.tgt
    arr_id' := fun Z _ => Follows.id (by rw [hP]; exact hr Z.id)
    arr_add' := fun f g par _ _ =>
      (hr f).add (by rw [par.src,par.tgt]; exact hr g) (hr (f + g))
    arr_comp' := fun g f mid _ _ _ =>
      (hr f).comp (R := P g.tgt) (by rw [mid]; exact hr g) (hr ((Sheet.Arr.comp g f))) }
  refine ⟨H, ⟨fun _ => trivial⟩, ⟨?_⟩, fun _ => rfl, hr⟩
  intro f g h _ _ _
  exact (hr f).exactPair (R := P g.tgt) (by rw [h.mid]; exact hr g) h

lemma extend_aux (inj : Set.InjOn j.ob {X | j.Dom X})
    (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X)
    (pp : ∀ H : D.Map E, H.Total → H.MidExact → Nonempty H.PP) :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.PP), H.ExtendsAlong j F := by
  obtain ⟨P, hP, full⟩ := choose_pair j F inj dom
  obtain ⟨H, t, m, ob, follows⟩ := make_map j F dom P hP
  obtain ⟨inst⟩ := pp H t m
  refine ⟨H, t, inst, (fun d => dom d), ?_, ?_, ?_⟩
  · intro X d
    rw [ob, full X d]
    rfl
  · intro f d e
    have h := follows (j.arr f)
    rw [j.src_arr, j.tgt_arr, full _ d, full _ e] at h
    exact h.full
  · intro X d U hu
    let i := (j.ob X).incl (j.cut U)
    have im : i.im = j.cut U := im_incl (j.cut_le_full d hu)
    have eq : i.tgt = j.ob X := by unfold i; simp
    have h := follows i
    rw [eq, full _ d] at h
    rw [← im, H.cut_im (H.dom_all _) (H.dom_all _)]
    exact h.full_im hu im
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Fork.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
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
  ∃ a, ((Sheet.Arr.On a P.X Q.X)) ∧ Over P.toSlice Q.toSlice (j.arr a) f

private lemma slice_fork [D.Reg] {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
    {f} (hf : (Sheet.Arr.On f s.obj t.obj)) :
    ∃ u, Over u s (s.host.fst t.host) s.obj.id ∧ Over u t (s.host.snd t.host) f := by
  let i := s.obj.id.pair f
  have hi : (Sheet.Arr.On i s.obj ((Sheet.HasPlus.plus s.obj t.obj))) := On.pair (on_self _) hf
  let g : D.Slice := { host := (Sheet.HasPlus.plus s.obj t.obj), obj := s.obj, mid := s.obj, i := i, p := s.obj.id }
  have hg : g.Valid := ⟨hi, on_self _, (mono_id _).pair_left f, epi_id _⟩
  have fl := (hs.plus ht).flatten hg rfl
  refine ⟨_, fl.passesOver hs.flatten_whole (hs.over_fst ht) ?_,
    fl.passesOver ht.flatten_whole (hs.over_snd ht) ?_⟩
  · refine ⟨hg, valid_whole _, on_self _, on_self _, s.obj.id, on_self _, ?_, rfl⟩
    exact (fst_comp_pairP (tgt_id _) hf.tgt).trans (id_comp (tgt_id _)).symm
  · refine ⟨hg, valid_whole _, on_self _, hf, f, hf, ?_, ?_⟩
    · exact (snd_comp_pair (tgt_id _) hf.tgt hf.src.symm).trans (id_comp hf.tgt).symm
    · exact (comp_id hf.src).trans (id_comp hf.tgt).symm

lemma on_inv {r : D.Arr} {A B} (h : (Sheet.Arr.On r A B)) : (Sheet.Arr.On r.inv B A) := by
  simp [h.src, h.tgt]

private lemma rehost {u : D.Slice} (hu : u.Valid)
    {X} (d : j.Dom X) {r} (hr : (Sheet.Arr.On r (j.ob X) u.host)) (ir : r.Iso) :
    ∃ P : Presentation j, P.X = X ∧ Over P.toSlice u r u.obj.id := by
  let v : D.Slice := {u with host := j.ob X, i := (Sheet.Arr.comp r.inv u.i)}
  have k := on_inv hr
  have hv : v.Valid := ⟨k.comp hu.i, hu.p,
    ir.inv.mono.comp hu.mono (hu.i.tgt.trans k.src.symm), hu.epi⟩
  refine ⟨⟨v,X,d,rfl,hv⟩, rfl, hv, hu, hr, on_self _, u.mid.id, on_self _, ?_, ?_⟩
  · change (Sheet.Arr.comp r (((Sheet.Arr.comp r.inv u.i)))) = (Sheet.Arr.comp u.i _)
    rw [← comp_assoc, ir.comp_inv, hr.tgt, id_comp hu.i.tgt, comp_id hu.i.src]
  · exact (id_comp hu.p.tgt).trans (comp_id hu.p.src).symm

lemma fork [D.Reg] {P Q : Presentation j} {f} (hf : (Sheet.Arr.On f P.obj Q.obj)) :
    ∃ R : Presentation j, R.obj = P.obj ∧ R.Induced P P.obj.id ∧ R.Induced Q f := by
  obtain ⟨u,h,k⟩ := slice_fork P.valid Q.valid hf
  rw [P.host_eq, Q.host_eq] at h k
  have e : (Sheet.HasPlus.plus (j.ob P.X) (j.ob Q.X)) = u.host := h.arr.src
  have hr : (Sheet.Arr.On (j.addator P.X Q.X) (j.ob ((Sheet.HasPlus.plus P.X Q.X))) u.host) :=
    ⟨j.src_addator .., (j.tgt_addator ..).trans e⟩
  obtain ⟨R,eq,t⟩ := rehost h.src (j.dom_plus P.dom Q.dom) hr (j.iso_addator P.dom Q.dom)
  have h' := h.comp t
  have k' := k.comp t
  rw [j.fst_addator, comp_id h.obj.src] at h'
  rw [j.snd_addator, comp_id k.obj.src] at k'
  exact ⟨R, h'.obj.src.symm, ⟨_, ⟨eq.symm,rfl⟩, h'⟩, ⟨_, ⟨eq.symm,rfl⟩, k'⟩⟩
end Presentation

lemma over_iso {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
    {f} (hf : (Sheet.Arr.On f s.host t.host)) (i : f.Iso)
    (lo : f.map s.lo = t.lo) (hi : f.map s.hi = t.hi) :
    ∃ g, Over s t f g ∧ g.Iso :=
  let h := Span.passesOver ⟨hs,ht,hf,lo.le,hi.le⟩
  ⟨_, h, h.iso i.mono lo hi⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Natural.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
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
    (Sheet.Arr.comp (K.arr f) b) = (Sheet.Arr.comp c (H.arr f)) := by
  obtain ⟨u,hu,o⟩ := hf
  have e := h.natural u (hu.src ▸ P.dom) (hu.tgt ▸ Q.dom)
  rw [hu.src, hu.tgt] at e
  have lhs := (o.map K).comp hb
  rw [e] at lhs
  exact lhs.unique (hc.comp (o.map H))

private lemma natural_local [D.Reg] {P Q : Presentation j} {f} (hf : (Sheet.Arr.On f P.obj Q.obj))
    {b c} (hb : Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) b)
    (hc : Over (H.slice Q.toSlice) (K.slice Q.toSlice) (a Q.X) c) :
    (Sheet.Arr.comp (K.arr f) b) = (Sheet.Arr.comp c (H.arr f)) := by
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
  have on (Y) : (Sheet.Arr.On (b Y) (H.ob Y) (K.ob Y)) := by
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
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.MonoCheck.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
open Slice
variable {C D E : Sheet}

private lemma over_via_iso {s t : E.Slice} (hs : s.Valid)
    (ti : (Sheet.Arr.On t.i t.mid t.host)) (tp : (Sheet.Arr.On t.p t.mid t.obj))
    {f g b} (hf : (Sheet.Arr.On f s.host t.host)) (hg : (Sheet.Arr.On g s.obj t.obj))
    (hb : (Sheet.Arr.On b s.mid t.mid))
    (fi : f.Iso) (gi : g.Iso) (bi : b.Iso)
    (l : (Sheet.Arr.comp f s.i) = (Sheet.Arr.comp t.i b)) (r : (Sheet.Arr.comp g s.p) = (Sheet.Arr.comp t.p b)) :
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
  on (X Y) : (Sheet.Arr.On (s X Y) (H.ob (X*Y)) (H.ob X * H.ob Y))
  iso (X Y) : (s X Y).Iso
  nat {X Y Z W f g} : ((Sheet.Arr.On f X Z)) → ((Sheet.Arr.On g Y W)) →
    (Sheet.Arr.comp (H.arr f * H.arr g) (s X Y)) = (Sheet.Arr.comp (s Z W) (H.arr (f*g)))

lemma split_ok (H : D.Map E) [H.Total] [H.Sym] : Split H H.split where
  on := H.split_on
  iso _ _ := H.iso_split (H.dom_all _) (H.dom_all _)
  nat hf hg := H.split_nat_on hf hg (H.dom_all _) (H.dom_all _) (H.dom_all _) (H.dom_all _)
variable {j : C.Map D} {H K : D.Map E} [H.Total] [H.PP]

lemma Split.passesOver {σ} (h : Split H σ) {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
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
    (unit : (Sheet.Arr.comp K.unit (η.app 1)) = H.unit)
    (split : ∀ X Y, j.Dom X → j.Dom Y →
      (Sheet.Arr.comp (K.split (j.ob X) (j.ob Y)) (η.app (j.ob X * j.ob Y))) =
      (Sheet.Arr.comp (η.app (j.ob X) * η.app (j.ob Y)) (H.split (j.ob X) (j.ob Y)))) :
    η.Monoidal where
  unit := unit
  split A B _ _ := by
    obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
    obtain ⟨Q,rfl⟩ := Presentation.exists_obj j B
    have v := P.mul_valid Q
    have h := (split_ok H).passesOver P.valid Q.valid v
    have k := (split_ok K).passesOver P.valid Q.valid v
    have l := k.comp (trans_over η v)
    have r := ((trans_over η P.valid).mul_of_valid
        (trans_over η Q.valid) h.tgt k.tgt).comp h
    rw [host_mul, P.host_eq, Q.host_eq] at l
    rw [P.host_eq, Q.host_eq, ← split _ _ P.dom Q.dom] at r
    exact l.unique r
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Compare.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr Slice

lemma ratio_spec {E : Sheet} {A B C : E.Ob} {a b : E.Arr}
    (ha : (Sheet.Arr.On a A B)) (hb : (Sheet.Arr.On b A C)) (ia : a.Iso) (ib : b.Iso) :
    let r := (Sheet.Arr.comp b a.inv)
    ((Sheet.Arr.On r B C)) ∧ r.Iso ∧ (Sheet.Arr.comp r a) = b := by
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
  (Sheet.Arr.comp (F.split X Y) ((H.arr (j.split X Y)).inv))

lemma cmp_spec {X Y} (dx : j.Dom X) (dy : j.Dom Y) :
    ((Sheet.Arr.On (cmp h X Y) (H.ob (j.ob X * j.ob Y)) (H.ob (j.ob X) * H.ob (j.ob Y)))) ∧
    (cmp h X Y).Iso ∧
    (Sheet.Arr.comp (cmp h X Y) (H.arr (j.split X Y))) = F.split X Y := by
  rw [h.ob _ dx, h.ob _ dy]
  have hh := H.arr_on (j.split_on X Y)
  rw [h.ob _ (j.dom_mul dx dy)] at hh
  exact ratio_spec hh (F.split_on X Y)
    (H.iso_arrT (j.iso_split dx dy)) (F.iso_split (h.dom dx) (h.dom dy))

include h in
lemma unit_choice :
    ∃ u, ((Sheet.Arr.On u (H.ob 1) 1)) ∧ u.Iso ∧ (Sheet.Arr.comp u (H.arr j.unit)) = F.unit := by
  have hh := H.arr_on j.unit_on
  rw [h.ob _ j.dom_one] at hh
  exact ⟨_, ratio_spec hh F.unit_on (H.iso_arrT j.iso_unit) F.iso_unit⟩

lemma cmp_nat {a b : C.Arr} (d : j.Dom a.src) (e : j.Dom a.tgt)
    (d' : j.Dom b.src) (e' : j.Dom b.tgt) :
    (Sheet.Arr.comp (H.arr (j.arr a) * H.arr (j.arr b)) (cmp h a.src b.src)) =
    (Sheet.Arr.comp (cmp h a.tgt b.tgt) (H.arr (j.arr a * j.arr b))) := by
  obtain ⟨on,_,eq⟩ := cmp_spec h d d'
  obtain ⟨_,_,eq'⟩ := cmp_spec h e e'
  apply (H.iso_arrT (j.iso_split d d')).epi.cancel (by exact Eq.trans (Eq.trans (H.tgt_arr (j.split a.src b.src)) (congrArg (fun x => H.5 x) (Map.tgt_split j a.src b.src))) (Eq.symm (Eq.trans (src_comp (H.arr (j.arr a) * H.arr (j.arr b)) (cmp h a.src b.src)) (on_iff.mp on).left))) (by exact Eq.trans (Eq.trans (H.tgt_arr (j.split a.src b.src)) (congrArg (fun x => H.5 x) (Map.tgt_split j a.src b.src))) (Eq.symm (Eq.trans (src_comp (cmp h a.tgt b.tgt) (H.arr (j.arr a * j.arr b))) (Eq.trans (H.src_arr (j.arr a * j.arr b)) (congrArg (fun x => H.5 x) (Eq.trans (src_mul (j.arr a) (j.arr b)) (Eq.trans (congrArg (fun x => x * (j.arr b).src) (j.src_arr a)) (congrArg (fun x => j.ob a.src * x) (j.src_arr b)))))))))
  (focus (rewrite [comp_assoc, eq, h.arr _ d e, h.arr _ d' e', comp_assoc, ← H.arr_compT, j.split_nat d e d' e', H.arr_compT, ← comp_assoc (cmp h a.tgt b.tgt), eq', h.arr (a*b)]; rotate_left; exact Eq.mpr (congrArg (fun x => j.1 x) (src_mul a b)) (Map.dom_mul j d d'); exact Eq.mpr (congrArg (fun x => j.1 x) (tgt_mul a b)) (Map.dom_mul j e e'); exact Eq.trans (Eq.trans (j.tgt_arr (a * b)) (congrArg (fun x => j.5 x) (tgt_mul a b))) (Eq.symm (Map.src_split j a.tgt b.tgt)); exact Eq.trans (Map.tgt_split j a.src b.src) (Eq.symm (Eq.trans (src_mul (j.arr a) (j.arr b)) (Eq.trans (congrArg (fun x => x * (j.arr b).src) (j.src_arr a)) (congrArg (fun x => j.ob a.src * x) (j.src_arr b))))); try with_reducible rfl))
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
  (focus (rewrite [← Map.Rect.split_cut X Y dx dy U V hu hv, H.cut_mapT, ← map_comp, (cmp_spec h dx dy).2.2, h.cut _ (j.dom_mul dx dy), h.cut _ dx, h.cut _ dy]; rotate_left; exact hv; exact hu; exact Cut.mul_le_full hu hv; exact Eq.mpr (congrArg (fun x => j.cut (U * V) ≤ x.full) (Map.src_split j X Y)) (Map.cut_le_full j (Map.dom_mul j dx dy) (Cut.mul_le_full hu hv)); try with_reducible rfl))
  exact Map.Rect.split_cut X Y (h.dom dx) (h.dom dy) U V hu hv
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.GeneratorCoherence.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

structure Compatible (_h : H.ExtendsAlong j F) (u : E.Arr) (σ : D.Ob → D.Ob → E.Arr) : Prop
    extends Split H σ where
  unit_on : (Sheet.Arr.On u (H.ob 1) 1)
  unit_iso : u.Iso
  unit : (Sheet.Arr.comp u (H.arr j.unit)) = F.unit
  eq (X Y) : j.Dom X → j.Dom Y →
    (Sheet.Arr.comp (σ (j.ob X) (j.ob Y)) (H.arr (j.split X Y))) = F.split X Y

private structure Path (_h : H.ExtendsAlong j F) (X : C.Ob) (A : D.Ob) (d : D.Arr) (e a : E.Arr) : Prop where
  dom : j.Dom X
  d_on : (Sheet.Arr.On d (j.ob X) A)
  iso : d.Iso
  src : a.src = H.ob A
  tri : (Sheet.Arr.comp a (H.arr d)) = e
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
      ((Sheet.Arr.comp (d*d') (j.split X Y))) ((Sheet.Arr.comp (e*e') (F.split X Y))) ((Sheet.Arr.comp (a*b) (σ A B))) := by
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
    (Sheet.Arr.comp (u * (H.ob (j.ob X)).id) (σ 1 (j.ob X))) = (H.ob (j.ob X)).id := by
  have p := path_atom h dx
  have q := k.mul k.path_unit p
  rw [j.split_one_mul dx, F.split_one_mul (h.dom dx), one_mul, one_mul] at q
  exact q.unique p

lemma gen_right (dx : j.Dom X) :
    (Sheet.Arr.comp ((H.ob (j.ob X)).id * u) (σ (j.ob X) 1)) = (H.ob (j.ob X)).id := by
  have p := path_atom h dx
  have q := k.mul p k.path_unit
  rw [j.split_mul_one dx, F.split_mul_one (h.dom dx), mul_one, mul_one] at q
  exact q.unique p

lemma gen_assoc {Z} (dx : j.Dom X) (dy : j.Dom Y) (dz : j.Dom Z) :
    (Sheet.Arr.comp (σ (j.ob X) (j.ob Y) * (H.ob (j.ob Z)).id) (σ (j.ob X * j.ob Y) (j.ob Z))) =
    (Sheet.Arr.comp ((H.ob (j.ob X)).id * σ (j.ob Y) (j.ob Z)) (σ (j.ob X) (j.ob Y * j.ob Z))) := by
  have l := k.mul (k.path_pair dx dy) (path_atom h dz)
  have r := k.mul (path_atom h dx) (k.path_pair dy dz)
  rw [j.split_assoc dx dy dz, F.split_assoc (h.dom dx) (h.dom dy) (h.dom dz),
    mul_assoc X, mul_assoc (j.ob X)] at l
  exact l.unique r

lemma gen_swap (dx : j.Dom X) (dy : j.Dom Y) :
    (Sheet.Arr.comp ((H.ob (j.ob X)).swap (H.ob (j.ob Y))) (σ (j.ob X) (j.ob Y))) =
      (Sheet.Arr.comp (σ (j.ob Y) (j.ob X)) (H.arr ((j.ob X).swap (j.ob Y)))) := by
  have on := k.on (j.ob X) (j.ob Y)
  apply (H.iso_arrT (j.iso_split dx dy)).epi.cancel (by exact Eq.trans (Eq.trans (H.tgt_arr (j.split X Y)) (congrArg (fun x => H.5 x) (Map.tgt_split j X Y))) (Eq.symm (Eq.trans (src_comp ((H.ob (j.ob X)).swap (H.ob (j.ob Y))) (σ (j.ob X) (j.ob Y))) (on_iff.mp on).left))) (by exact Eq.trans (Eq.trans (H.tgt_arr (j.split X Y)) (congrArg (fun x => H.5 x) (Map.tgt_split j X Y))) (Eq.symm (Eq.trans (src_comp (σ (j.ob Y) (j.ob X)) (H.arr ((j.ob X).swap (j.ob Y)))) (Eq.trans (H.src_arr ((j.ob X).swap (j.ob Y))) (congrArg (fun x => H.5 x) (src_swap (j.ob X) (j.ob Y)))))))
  (focus (rewrite [comp_assoc, k.eq _ _ dx dy, comp_assoc, ← H.arr_compT, j.split_swap dx dy, H.arr_compT, ← comp_assoc, k.eq _ _ dy dx, h.arr, h.ob _ dx, h.ob _ dy]; rotate_left; exact Eq.mpr (congrArg (fun x => j.1 x) (src_swap X Y)) (Map.dom_mul j dx dy); exact Eq.mpr (congrArg (fun x => j.1 x) (tgt_swap X Y)) (Map.dom_mul j dy dx); exact Eq.trans (Eq.trans (j.tgt_arr (X.swap Y)) (congrArg (fun x => j.5 x) (tgt_swap X Y))) (Eq.symm (Map.src_split j Y X)); exact Eq.trans (Map.tgt_split j X Y) (Eq.symm (src_swap (j.ob X) (j.ob Y))); try with_reducible rfl))
  exact F.split_swap (h.dom dx) (h.dom dy)
end Compatible
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.LiftSplit.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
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
    (Sheet.Arr.On u (H.ob (P.obj * Q.obj)) (H.ob P.obj * H.ob Q.obj)) := Over.obj l

private lemma lift_gen {X Y} (dx : j.Dom X) (dy : j.Dom Y) :
    Lift h (.gen dx) (.gen dy) (cmp h X Y) := by
  change Over (H.slice ((j.ob X).whole * (j.ob Y).whole))
    (H.slice (j.ob X).whole * H.slice (j.ob Y).whole) (cmp h X Y) _
  (focus (rewrite [← whole_mul, H.slice_whole, H.slice_whole, H.slice_whole, ← whole_mul]; rotate_left; exact Map.dom_all H (j.ob Y); exact Map.dom_all H (j.ob X); exact Map.dom_all H (j.ob X * j.ob Y); try with_reducible rfl))
  exact over_whole (cmp_spec h dx dy).1
variable [D.RightExact] [j.FlatImage]

private lemma natural_induced_pair {P Q R S : Presentation j} {f g : D.Arr}
    (hf : P.Induced R f) (hg : Q.Induced S g)
    {u v} (pu : Lift h P Q u) (pv : Lift h R S v) :
    (Sheet.Arr.comp (H.arr f * H.arr g) u) = (Sheet.Arr.comp v (H.arr (f*g))) := by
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
  · rw [v.lo_map H, P.valid.lo_mul Q.valid, H.cut_sup, map_sup,
      cmp_cut h P.dom Q.dom plo qhi, cmp_cut h P.dom Q.dom phi qlo,
      (P.valid.map H).lo_mul (Q.valid.map H), P.valid.lo_map H, Q.valid.lo_map H,
      P.valid.hi_map H, Q.valid.hi_map H]
  · rw [v.hi_map H, hi_mul, cmp_cut h P.dom Q.dom phi qhi, hi_mul,
      P.valid.hi_map H, Q.valid.hi_map H]

private lemma natural_pair {P Q R S : Presentation j} {f g : D.Arr}
    (hf : (Sheet.Arr.On f P.obj R.obj)) (hg : (Sheet.Arr.On g Q.obj S.obj))
    {u v} (pu : Lift h P Q u) (pv : Lift h R S v) :
    (Sheet.Arr.comp (H.arr f * H.arr g) u) = (Sheet.Arr.comp v (H.arr (f*g))) := by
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
      (Sheet.Arr.comp (σ (j.ob X) (j.ob Y)) (H.arr (j.split X Y))) = F.split X Y := by
  choose P e using Presentation.exists_obj j
  choose σ l i using fun A B => has_lift h (P A) (P B)
  have on (A B) : (Sheet.Arr.On (σ A B) (H.ob (A*B)) (H.ob A * H.ob B)) := by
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
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.ExtendSym.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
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
  (focus (rewrite [← whole_one, H.slice_whole, ← whole_one]; rotate_left; exact Map.dom_all H 1; try with_reducible rfl))
  exact over_whole k.unit_on
variable [j.Spans]

lemma left (A) :
    (Sheet.Arr.comp (u * (H.ob A).id) (σ 1 A)) = (H.ob A).id := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  have v := P.valid.map H
  have t := k.passesOver valid_one P.valid (by rw [one_mul]; exact P.valid)
  have l := (k.unit_over.mul_of_valid v.over_id t.tgt (by rw [one_mul]; exact v)).comp t
  have eq : (Sheet.Arr.comp (u * (H.ob P.host).id) (σ 1 P.host)) = (H.ob P.host).id := by
    rw [P.host_eq]
    exact k.gen_left P.dom
  rw [one_mul, one_mul, host_one, H.host_slice, eq] at l
  exact l.unique v.over_id

lemma right (A) :
    (Sheet.Arr.comp ((H.ob A).id * u) (σ A 1)) = (H.ob A).id := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  have v := P.valid.map H
  have t := k.passesOver P.valid valid_one (by rw [mul_one]; exact P.valid)
  have l := (v.over_id.mul_of_valid k.unit_over t.tgt (by rw [mul_one]; exact v)).comp t
  have eq : (Sheet.Arr.comp ((H.ob P.host).id * u) (σ P.host 1)) = (H.ob P.host).id := by
    rw [P.host_eq]
    exact k.gen_right P.dom
  rw [mul_one, mul_one, host_one, H.host_slice, eq] at l
  exact l.unique v.over_id
variable [D.RightExact] [j.FlatImage]

lemma swap_eq (A B) :
    (Sheet.Arr.comp ((H.ob A).swap (H.ob B)) (σ A B)) = (Sheet.Arr.comp (σ B A) (H.arr (A.swap B))) := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  obtain ⟨Q,rfl⟩ := Presentation.exists_obj j B
  have v := P.mul_valid Q
  have w := Q.mul_valid P
  have lr := k.passesOver P.valid Q.valid v
  have rl := k.passesOver Q.valid P.valid w
  have l := ((P.valid.map H).over_swap_of_valid (Q.valid.map H) lr.tgt rl.tgt).comp lr
  have r := rl.comp ((P.valid.over_swap_of_valid Q.valid v w).map H)
  rw [H.host_slice, H.host_slice, P.host_eq, Q.host_eq, k.gen_swap P.dom Q.dom] at l
  rw [P.host_eq, Q.host_eq] at r
  exact l.unique r

lemma assoc [E.RightExact] [F.FlatImage] (A B Z) :
    (Sheet.Arr.comp (σ A B * (H.ob Z).id) (σ (A*B) Z)) = (Sheet.Arr.comp ((H.ob A).id * σ B Z) (σ A (B*Z))) := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  obtain ⟨Q,rfl⟩ := Presentation.exists_obj j B
  obtain ⟨R,rfl⟩ := Presentation.exists_obj j Z
  have v := P.mul_valid Q
  have w := Q.mul_valid R
  have triple := v.mul_flat R.valid (P.host_flat.mul Q.host_flat) R.mid_flat
  have l1 := k.passesOver v R.valid triple
  have r1 := k.passesOver P.valid w (by rw [← mul_assoc]; exact triple)
  have l2 := k.passesOver P.valid Q.valid v
  have r2 := k.passesOver Q.valid R.valid w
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
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Maps.RegPP.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map

abbrev regPP {C D : Sheet} [C.Reg]
    (F : C.Map D) [F.MidExact] [F.ClosedSub] : F.PP :=
  F.canonicalPP
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.Abel.Proof.lean
section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel

theorem theory : AbelTheory where
  abel := abel
  tensor := tensor
  extend := fun j => fun F => fun inj dom => extend_aux j F inj dom (fun H _ _ => ⟨H.regPP⟩)
  extend_sym h := extend_sym h
  extend_iso h := extend_iso h
  trans_ext := fun j => fun h => trans_ext j h
  monoidal := fun j => fun η hu hs => monoidal j η hu hs
  charge := fun j => fun q => charge j q
  length j := length j
  ranked j := ranked j
  complete j := complete j
  product_length j := product_length j
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end

-- Hub.Compare.PressureIso.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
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
    (hf : (Sheet.Arr.On f A B)) (i : f.Iso)
    {ι : Type*} [Fintype ι] (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).P (p.map (W.η.arr f).map) t = (W.D A).P p t :=
  (W.isom_eta a hf i).P_map p t
variable [W.Strict] [V.Strict]

def Map.Uniform (F : W.Map V) (A : W.C.Ob) : Prop :=
  ∀ {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ),
    p.Nonneg → (∀ i, p.tgt i ≤ (W.η.ob A).full) →
      (V.D (F.c.ob A)).P (p.map F.g.cut) t = (W.D A).P p t

lemma Map.uniform_of_iso (F : W.Map V) {f : W.C.Arr}
    (a : W.Bundle A) (hf : (Sheet.Arr.On f A B)) (i : f.Iso)
    (h : F.Uniform B) : F.Uniform A := by
  intro n p t hp le
  let q := p.map (W.η.arr f).map
  have iso := W.isom_eta a hf i
  have eq :
      (p.map F.g.cut).map (V.η.arr (F.c.arr f)).map = q.map F.g.cut := by
    rw [F.eta_arr]
    refine Pens.ext rfl (funext fun j => ?_)
    exact (F.g.cut_mapT (f := W.η.arr f) (U := p.tgt j)
      (by rw [iso.on.src]; exact le j)).symm
  have qb (j) : q.tgt j ≤ (W.η.ob B).full := by
    rw [← iso.on.tgt]
    exact Arr.map_le_full _ _
  have hf' : (Sheet.Arr.On (F.c.arr f) (F.c.ob A) (F.c.ob B)) := by
    simp [hf.src,hf.tgt]
  rw [← (F.bundle a).P_iso hf' (F.c.iso_arrT i),
      eq, h q _ hp qb, iso.P_map]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- Hub.Compare.Lift.lean
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Comparison
open Sheet PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
variable {I : Type 1} {W V : Coh} [W.Strict] [V.Strict]
    {A : W.Anchors I} {B : V.Anchors I}

theorem GenericVia.lift [Envelope.Transports]
    {P : Comparison A B}
    {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
    (v : P.GenericVia g)
    (cover : A.Covers)
    (rk : ∀ X, (g.ob X).rk = X.rk) :
    ∃ F : W.Map V, Nonempty (P.Via F) := by
  let R (X Y) := ∃ x, X = A.bun x ∧ V.Isom Y (B.bun x) (v.iso x)
  have lift (x) : ∃ Y, V.Isom Y (B.bun x) (v.iso x) := by
    have h := (V.transport_isom (B.bundle x) (f := (v.iso x).inv)
      (by rw [Arr.src_inv]; exact (v.on x).tgt) (v.isIso x).inv).inv
    rw [(v.isIso x).inv_inv] at h
    exact ⟨_, h⟩
  have log : Envelope.Logbook W V g R := by
    constructor
    · rintro _ _ ⟨x,rfl,_⟩; exact A.bundle x
    · rintro _ _ ⟨_,_,h⟩; exact h.left
    · rintro _ _ ⟨x,rfl,h⟩; exact h.on.src.symm.trans (v.on x).src
    · refine ⟨1,rfl,?_⟩
      have h := V.isom_id V.bundle_one
      rw [V.η.ob_one, Ob.id_one] at h
      rw [v.one]
      exact h
    · rintro _ _ _ _ ⟨x,rfl,h⟩ ⟨y,rfl,k⟩
      exact ⟨x*y,(A.bun_mul x y).symm,by rw [B.bun_mul,v.mul]; exact h.mul k⟩
    · rintro _ _ _ _ ⟨x,rfl,h⟩ ⟨y,rfl,k⟩
      exact ⟨(Sheet.HasPlus.plus x y),(A.bun_plus x y).symm,by rw [B.bun_plus,v.plus]; exact h.plus k⟩
    · intro X hX
      obtain ⟨x,f,on,i⟩ := cover hX
      obtain ⟨Y,h⟩ := lift x
      exact ⟨_,_,⟨x,rfl,h⟩, f.inv, by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_inv f) (Arr.on_iff.mp on).right, Eq.trans (Arr.tgt_inv f) (Arr.on_iff.mp on).left⟩, i.inv⟩
  refine (Envelope.Transports.extend log rk ?_).elim ?_
  · rintro X Y U ⟨x,rfl,h⟩ hu
    have le : g.cut U ≤ (v.iso x).src.full := by
      rw [(v.on x).src]
      exact g.cut_le_full (by exact Map.dom_all g (A.host x)) hu.le
    have e : g.cut U = (v.iso x).inv.map (P.cut x U) := by
      rw [← v.cut hu.le, ← Arr.map_comp, (v.isIso x).inv_comp, Ob.map_id,
        inf_eq_left.mpr le]
    rw [e]
    exact ⟨h.inv.reg_map (P.reg hu), (h.inv.deg_map (P.reg hu)).trans (P.deg hu)⟩
  · rintro F ⟨passesOver,logF⟩
    have h (x) : V.Isom (F.c.ob (A.bun x)) (B.bun x) (v.iso x) := by
      obtain ⟨Y,hY⟩ := lift x
      rw [logF (show R (A.bun x) Y from ⟨x,rfl,hY⟩)]
      exact hY
    refine ⟨F, ⟨{
      iso x := V.lift (F.c.ob (A.bun x)) (B.bun x) (v.iso x)
      on x := V.lift_on ..
      isIso x := (h x).iso_lift
      one := ?_
      plus := ?_
      mul := ?_
      cut := ?_
    }⟩⟩
    · rw [v.one, A.bun_one, B.bun_one, F.c.ob_one]
      have k := V.lift_id V.bundle_one
      rw [V.η.ob_one, Ob.id_one, Ob.id_one] at k
      exact k
    · intro x y
      (focus (rewrite [v.plus, A.bun_plus, B.bun_plus, F.c.ob_plus]; rotate_left; exact Map.dom_all F.c (A.bun x); exact Map.dom_all F.c (A.bun y); try with_reducible rfl))
      exact (h x).lift_plus (h y).toIntegral
    · intro x y
      (focus (rewrite [v.mul, A.bun_mul, B.bun_mul, F.c.ob_mul]; rotate_left; exact Map.dom_all F.c (A.bun x); exact Map.dom_all F.c (A.bun y); try with_reducible rfl))
      exact (h x).lift_mul (h y).toIntegral
    · intro x U hu
      rw [(h x).eta_lift, passesOver.cut, v.cut hu]

theorem Via.uniform {P : Comparison A B} {F : W.Map V}
    (v : P.Via F) (cover : A.Covers) (deep : P.Deep)
    {X} (hX : W.Bundle X) : F.Uniform X := by
  obtain ⟨x,f,hf,i⟩ := cover hX
  apply F.uniform_of_iso hX (show (Sheet.Arr.On f.inv X (A.bun x)) by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_inv f) (Arr.on_iff.mp hf).right, Eq.trans (Arr.tgt_inv f) (Arr.on_iff.mp hf).left⟩) i.inv
  intro n p t hp le
  have eq :
      (p.map F.g.cut).map (V.η.arr (v.iso x)).map = p.map (P.cut x) :=
    Pens.ext rfl (funext fun j => v.cut (le j))
  rw [← (F.bundle (A.bundle x)).P_iso (v.on x) (v.isIso x), eq, deep x _ _ hp le]

theorem theory [GenericViaTheory] [Envelope.Transports] :
    ComparisonTheory where
  extend P cover := by
    obtain ⟨g,t,p,s,l,rk,⟨v⟩⟩ := GenericViaTheory.generic P cover
    exact v.lift cover rk
  strong P cover deep := by
    obtain ⟨g,t,p,s,l,rk,⟨v⟩⟩ := GenericViaTheory.generic P cover
    obtain ⟨F,⟨w⟩⟩ := v.lift cover rk
    exact ⟨⟨F, fun h => w.uniform cover deep h⟩, ⟨w⟩⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Comparison
end

-- C03.Strong.Pin.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Strong
open Filter Conjectures.Bsd.SeedC03.Coh.Strong.Builder
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Filter Topology
variable {W V : Coh} {A : W.C.Ob} {B : V.C.Ob} {X : W.G.Cut} {Y : V.G.Cut}

theorem Reg.preserve_of_pin [W.Metric] [V.Metric]
    (hx : W.Reg A X) (hb : V.Bundle B)
    (eq : ∀ t, 0 ≤ t → (V.D B).pinCost Y t t = (W.D A).pinCost X t t) :
    V.Reg B Y ∧ V.deg B Y = W.deg A X := by
  have lim := hx.bundle.good.tendsto_pinCost_diag hx
  obtain ⟨hy,he⟩ := hb.good.closedLaw.tendsto_pinCost_diag_iff (x := Y) |>.mp
    (lim.congr' ((eventually_ge_atTop 0).mono fun t ht => (eq t ht).symm))
  exact ⟨hy, neg_injective he⟩
namespace Strong
section
variable [W.Strict] [V.Strict]

theorem reg_iff [W.Metric] [V.Metric] (F : W.Strong V)
    (hx : X ≤ (W.η.ob A).full) :
    V.Reg (F.c.ob A) (F.g.cut X) ↔ W.Reg A X := by
  refine ⟨fun hy => ?_, F.reg⟩
  have ha := F.bundle_iff.mp hy.bundle
  exact (hy.preserve_of_pin ha fun _ ht => (F.pinCost ha hx (add_nonneg ht ht)).symm).1
end
namespace Builder
variable {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
variable {R : W.C.Ob → V.C.Ob → Prop}
variable (h : Builder W V g R)
include h

theorem logbook : Envelope.Logbook W V g R where
  left r := (h.bundle r).1
  right r := (h.bundle r).2
  eta := h.η
  one := h.one
  mul := h.mul
  plus := h.plus
  covers ha := by
    obtain ⟨_,_,f,r,hf,i⟩ := h.ess ha
    exact ⟨_,_,r,f.inv,(by simp [hf.src,hf.tgt]),i.inv⟩

theorem P (r : R A B)
    {ι : Type*} [Fintype ι] (p : Pens ι W.G.Cut) (t : ℝ)
    (hp : p.Nonneg) (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    (V.D B).P (p.map g.cut) t = (W.D A).P p t := by
  let e := (Fintype.equivFin ι).symm
  rw [← Deg.P_reindex_equiv _ (p.map g.cut) t e, ← Deg.P_reindex_equiv _ p t e]
  exact h.P_fin r (p.reindex e) t (fun i => hp (e i)) (fun i => hle (e i))

theorem pinCost (r : R A B) (hx : X ≤ (W.η.ob A).full) {t s : ℝ} (ht : 0 ≤ t+s) :
    (V.D B).pinCost (g.cut X) t s = (W.D A).pinCost X t s := by
  have : g.ClosedSub := ⟨fun _ _ => Sheet.Map.Total.all _⟩
  have : g.LengthPreserving := .of_rk (fun _ _ => h.rk _)
  rw [Deg.pinCost, Deg.pinCost, g.len_cut (Sheet.Map.Total.all _) hx,
    ← h.P r (.single (t+s) X) _ (fun _ => ht) (fun _ => hx)]
  rfl
variable [W.Metric] [V.Metric]

theorem preserves (r : R A B) (hx : W.Reg A X) :
    V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X :=
  hx.preserve_of_pin (h.bundle r).2 fun _ ht => h.pinCost r hx.le (add_nonneg ht ht)
variable [W.Strict] [V.Strict]

theorem build_of_transport [Envelope.Transports] :
    ∃ F : Strong W V, F.toMap.Over g ∧ ∀ ⦃A B⦄, R A B → F.c.ob A = B := by
  obtain ⟨F,hF,e⟩ := Envelope.Transports.extend h.logbook h.rk (fun _ _ _ => h.preserves)
  refine ⟨⟨F,?_⟩,hF,e⟩
  intro A ha
  change F.Uniform A
  obtain ⟨A',B,r,f,hf,i⟩ := h.logbook.covers ha
  refine F.uniform_of_iso ha hf i ?_
  intro n p t hp le
  rw [e r, funext hF.cut]
  exact h.P_fin r p t hp le
end Builder

theorem buildTheory [Envelope.Transports] : BuildTheory where
  build h := h.build_of_transport
end Strong
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C09.Chart.Shapes.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet
variable {G : Sheet} {S : Shell G} {ι : Type*} [Finite ι]
namespace Chart
variable (c : Chart S ℝ)

structure SliceOK (A : S.F) (s : G.Slice) : Prop where
  valid : s.Valid
  host : s.host = S.η A
  lo : c.Reg A s.lo
  hi : c.Reg A s.hi

structure Sliced (A : S.F) (s : G.Slice) (B : S.F) : Prop where
  valid : s.Valid
  tight : ∃ M : S.F, c.Tight M A s.i ∧ c.Tight M B s.p

structure Stable (t : G.Stack ι) (A : ι → S.F) (B : S.F) : Prop where
  ok : S.Ok B
  total : t.total = S.η B
  inc (i) : c.Integral (A i) B (t.inc i)
  pr (i) : c.Integral B (A i) (t.pr i)
end Chart
namespace Shell.Shapes
variable [G.Ab] (q : S.Shapes)

structure Strict : Prop where
  sub (A X) : S.η (q.sub A X) = (S.η A).sub X
  quot (A X) : S.η (q.quot A X) = (S.η A).quot X
  move (A f) : S.η (q.move A f) = f.tgt

def domain (A : S.F) (f : G.Arr) : S.F :=
  q.move (q.sub A f.im) (((S.η A).incl f.im).into f)

def range (A : S.F) (f : G.Arr) : S.F :=
  q.move (q.quot A f.ker) (f.outOf ((S.η A).proj f.ker))

def slice (A : S.F) (s : G.Slice) : S.F :=
  q.range (q.domain A s.i) ((Sheet.Arr.comp s.obj.id s.p))

def TotalSpec (O : S.F) (t : G.Stack ι) (A : ι → S.F) (B : S.F) : Prop :=
  ∀ c : Chart S ℝ, c.Law → c.Full q → S.Ok O →
    (∀ i, S.Ok (A i)) → (∀ i, t.part i = S.η (A i)) →
    c.Stable t A B
def totalChoice (O : S.F) (t : G.Stack ι) (A : ι → S.F) :
    {B // (∃ B, q.TotalSpec O t A B) → q.TotalSpec O t A B} := by
  classical
  exact if h : ∃ B, q.TotalSpec O t A B then ⟨_, fun _ => h.choose_spec⟩
    else ⟨O, fun h' => (h h').elim⟩

def total (O : S.F) (t : G.Stack ι) (A : ι → S.F) : S.F :=
  q.move (q.totalChoice O t A).1 t.total.id

def amp (A : S.F) (t : G.Stack ι) : S.F :=
  q.total A t (fun _ => A)
namespace Strict
variable {q} (h : q.Strict)
include h

theorem domain (A f) : S.η (q.domain A f) = f.src :=
  (h.move ..).trans (Arr.tgt_into ..)

theorem range (A f) : S.η (q.range A f) = f.tgt :=
  (h.move ..).trans (Arr.tgt_outOf ..)

theorem slice (A s) : S.η (q.slice A s) = s.obj :=
  h.range _ _

theorem total (O) (t : G.Stack ι) (A) : S.η (q.total O t A) = t.total :=
  h.move _ _

theorem amp (A) (t : G.Stack ι) : S.η (q.amp A t) = t.total :=
  h.total _ _ _
end Strict
end Shell.Shapes
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C09.Chart.FreeDefs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet
variable {G : Sheet}
namespace Shell
variable (S : Shell G)

structure Free where
  base : S.F
  slice : G.Slice

def embed (A : S.F) : S.Free := ⟨A, (S.η A).whole⟩
namespace Free
variable {S}

theorem ext {a b : S.Free} (h : a.base = b.base) (hs : a.slice = b.slice) : a = b := by
  cases a
  cases b
  congr


abbrev obj (A : S.Free) : G.Ob := A.slice.obj

def plus (A B : S.Free) : S.Free :=
  ⟨S.plus A.base B.base, (Sheet.HasPlus.plus A.slice B.slice)⟩

def sub [G.Reg] (A : S.Free) (X : G.Cut) : S.Free :=
  ⟨A.base, A.slice.thenDo (A.obj.subSlice X)⟩

def quot [G.Coker] (A : S.Free) (X : G.Cut) : S.Free :=
  ⟨A.base, A.slice.thenDo (A.obj.quotSlice X)⟩

def move (A : S.Free) (f : G.Arr) : S.Free :=
  ⟨A.base, A.slice.thenDo ⟨A.obj, A.obj, f.tgt, A.obj.id, f⟩⟩

inductive Ok (reg : S.F → G.Cut → Prop) : S.Free → Prop
| mk {A : S.Free} : A.slice.Valid → A.slice.host = S.η A.base →
    reg A.base A.slice.lo → reg A.base A.slice.hi → Ok reg A
| plus {A B} : Ok reg A → Ok reg B → Ok reg (A.plus B)
end Free
variable (reg : S.F → G.Cut → Prop)

abbrev free : Shell G where
  F := S.Free
  Ok := Free.Ok reg
  η := Free.obj
  plus := Free.plus
  ok_plus := .plus
  eta_plus _ _ := rfl

def freeShapes [G.Ab] : (S.free reg).Shapes where
  sub := Free.sub
  quot := Free.quot
  move := Free.move

lemma freeStrict [G.Ab] : (S.freeShapes reg).Strict :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

@[simp] lemma free_eta (A : S.Free) : (S.free reg).η A = A.obj := rfl

@[simp] lemma free_plus (A B : S.Free) :
    (S.free reg).plus A B = A.plus B := rfl

@[simp] lemma obj_embed (A : S.F) : (S.embed A).obj = S.η A := rfl

@[simp] lemma embed_plus (A B : S.F) :
    S.embed (S.plus A B) = (S.embed A).plus (S.embed B) := by
  refine Free.ext rfl ?_
  change (S.η (S.plus A B)).whole = (Sheet.HasPlus.plus ((S.η A).whole) ((S.η B).whole))
  rw [eta_plus]
  refine Slice.ext rfl rfl rfl ?_ ?_ <;>
    exact (Arr.id_plus_id ..).symm
namespace Box
variable {S} {T R : Shell G} [G.Tensor]
variable (P : S.Box T R)

def freeBox (A : S.Free) (B : T.Free) : R.Free :=
  ⟨P.box A.base B.base, A.slice * B.slice⟩

@[simp] lemma embed_box (A B) :
    R.embed (P.box A B) = P.freeBox (S.embed A) (T.embed B) := by
  refine Free.ext rfl ?_
  change (R.η (P.box A B)).whole = (S.η A).whole * (T.η B).whole
  rw [eta_box]
  refine Slice.ext rfl rfl rfl ?_ ?_ <;> exact Tensor.id_mul ..
variable (s : S.F → G.Cut → Prop) (t : T.F → G.Cut → Prop) (r : R.F → G.Cut → Prop)

def FreeOK : Prop :=
  ∀ {A B}, (S.free s).Ok A → (T.free t).Ok B →
    (R.free r).Ok (P.freeBox A B)
variable {s t r}

def free (h : P.FreeOK s t r) : (S.free s).Box (T.free t) (R.free r) where
  box := P.freeBox
  ok := h
  eta_box _ _ := rfl

@[simp] lemma free_box (h : P.FreeOK s t r) (A B) :
    (P.free h).box A B = P.freeBox A B := rfl
end Box
end Shell
namespace Chart
section Values
variable {S : Shell G} {V : Type*} [Sub V] (c : Chart S V)

def free : Chart (S.free c.Reg) V where
  D A := {
    Reg := fun X => (S.free c.Reg).Ok A ∧ X ≤ A.obj.full ∧
      c.Reg A.base (A.slice.pull X)
    deg := fun X => c.deg A.base (A.slice.pull X) - c.deg A.base A.slice.lo
  }

lemma free_reg (A X) : c.free.Reg A X ↔
    (S.free c.Reg).Ok A ∧ X ≤ A.obj.full ∧
      c.Reg A.base (A.slice.pull X) := Iff.rfl

lemma free_deg (A X) : c.free.deg A X =
    c.deg A.base (A.slice.pull X) - c.deg A.base A.slice.lo := rfl

lemma map_free {W : Type*} [Sub W] (f : V → W)
    (hf : ∀ a b, f (a - b) = f a - f b) :
    c.free.map f = (c.map f).free := by
  refine congrArg Chart.mk ?_
  funext A
  exact congrArg (Deg.mk _) (funext fun X => hf _ _)
end Values

class FreeTheory : Prop where
  ok_iff {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ} :
    c.Law → ∀ A, ((S.free c.Reg).Ok A ↔ c.SliceOK A.base A.slice)
  law {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ} :
    c.Law → c.free.Law
  full {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ} :
    c.Law → c.free.Full (S.freeShapes c.Reg)
  sliced {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ} {A} :
    c.Law → (S.free c.Reg).Ok A →
      c.free.Sliced (S.embed A.base) A.slice A
  embed_ok {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ} {A} :
    c.Law → (S.Ok A ↔ (S.free c.Reg).Ok (S.embed A))
  embed_same {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ} :
    c.Law → ∀ A, (c.free.D (S.embed A)).Same (c.D A)
  closed {G : Sheet} [G.Ab] {S : Shell G} {c : Chart S ℝ}
      [G.Length] [G.Ranked] :
    c.Law → c.Closed → c.free.Closed
  freeOK {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle]
      [G.Length] [G.Ranked] [G.ProductLength] {S T R : Shell G}
      {c : Chart S ℝ} {d : Chart T ℝ} {e : Chart R ℝ} {P : S.Box T R} :
    c.Law → d.Law → e.Law → c.Boxed d e P →
      P.FreeOK c.Reg d.Reg e.Reg
  boxed {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle]
      [G.Length] [G.Ranked] [G.ProductLength] {S T R : Shell G}
      {c : Chart S ℝ} {d : Chart T ℝ} {e : Chart R ℝ} {P : S.Box T R} :
    c.Law → d.Law → e.Law → c.Boxed d e P →
      ∀ h, c.free.Boxed d.free e.free (P.free h)
  monoidal {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle]
      [G.Length] [G.Ranked] [G.ProductLength] {S : Shell G}
      {c : Chart S ℝ} {P : S.Box S S} {I : S.F} :
    c.Law → c.Monoidal P I →
      ∀ h, c.free.Monoidal (P.free h) (S.embed I)
end Chart
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C03.Envelope.Realization.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet Sheet.Arr Sheet.Ob
namespace Coh
variable (W : Coh) {A B : W.C.Ob} {f : W.C.Arr}

theorem saturated_im_iff (hf : (Sheet.Arr.On f A B)) (b : W.Bundle B) :
    W.Saturated B f.im ↔
    W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im = W.d A := by
  have e := W.η.cut_imT f
  rw [(b.saturated_ker hf).deg_eq (W.η.cut_kerT f)]
  have add : W.charge f.ker + W.charge f.im = W.d A := by
    rw [add_comm, ← hf.src]
    exact W.charge.arr_add_ker f
  rw [← add, add_right_inj]
  refine ⟨fun h => h.deg_eq e, fun h => ?_⟩
  have q : W.Reg B (W.η.arr f).im := ⟨⟨b, by exact le_trans (im_le_full (W.η.arr f)) (Eq.mpr (congrArg (fun x => x.full ≤ (W.η.ob B).full) (Eq.trans (W.η.tgt_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp hf).right))) (le_refl (W.η.5 B).full))⟩, f.im, by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (on_iff.mp hf).right) (le_refl B.full)), e⟩
  rw [← W.sat_eq_of_le (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (on_iff.mp hf).right) (le_refl B.full))) e h.le]; exact q.saturated

theorem epi_of_saturated_im (t : f.tgt = B) (s : W.Saturated B f.im)
    (e : (W.η.arr f).Epi) : f.Epi := by
  rw [Epi, ← s.sat_eq (W.η.cut_imT f), e.im,
    show (W.η.arr f).tgt = W.η.ob B by exact Eq.trans (W.η.tgt_arr f) (congrArg (fun x => W.η.5 x) t), W.sat_full, t]
variable {W} {g : W.G.Arr}

theorem Integral.saturated_iff (h : W.Integral A B g) :
    W.Saturated B (W.lift A B g).im ↔
    W.deg A g.ker + W.deg B g.im = W.d A := by
  rw [W.saturated_im_iff (W.lift_on ..) h.right, h.eta_lift]

theorem Integral.epi_lift (h : W.Integral A B g)
    (s : W.Saturated B (W.lift A B g).im) (e : g.Epi) :
    (W.lift A B g).Epi :=
  W.epi_of_saturated_im (by exact tgt_lift W A B g) s (by rwa [h.eta_lift])
end Coh
namespace Envelope.Realization
variable {W : Coh} {S : Shell W.G} {c : Chart S ℝ}
  {P : S.Box S S} {I : S.F} (r : Realization W c P I)
  {A B : S.F} {f : W.G.Arr} {X : W.G.Cut}

theorem d (a : S.Ok A) : W.d (r.send A) = c.d A := by
  rw [← W.deg_full, Chart.d, ← r.eta a]
  exact r.deg ((r.reg a).mp (r.bundle a).reg_full)

theorem rank (a : S.Ok A) : W.r (r.send A) = (S.η A).rk := by
  rw [Coh.r, r.eta a]

theorem same (a : S.Ok A) : (W.D (r.send A)).Same (c.D A) :=
  ⟨fun _ => r.reg a, fun h => r.deg ((r.reg a).mp h)⟩

theorem metric (h : r.Onto) (cm : W.G.Complete) (hc : c.Closed) :
    W.Metric where
  complete := cm
  closed := by
    intro _ b
    obtain ⟨A,a,rfl⟩ := h b
    have e : {p : W.G.Cut × ℝ | W.Reg (r.send A) p.1 ∧ p.2 ≤ W.deg (r.send A) p.1} =
        {p | c.Reg A p.1 ∧ p.2 ≤ c.deg A p.1} := by
      ext p
      rw [Set.mem_ofPred, Set.mem_ofPred, r.reg a]
      exact and_congr_right fun q => by rw [r.deg q]
    rw [e]; exact (hc a).closed
  bdd := by
    intro _ b
    obtain ⟨A,a,rfl⟩ := h b
    obtain ⟨d,hd⟩ := (hc a).bdd
    refine ⟨d, fun X g => ?_⟩
    have q := (r.reg a).mp g
    rw [r.deg q]; exact hd q

theorem rational (h : c.Rational A B f) : W.Rational (r.send A) (r.send B) f :=
  ⟨r.bundle h.ok_src, r.bundle h.ok_tgt,
    by rw [r.eta h.ok_src, r.eta h.ok_tgt]; exact h.on,
    by rw [← r.plus h.ok_src h.ok_tgt, r.reg (S.ok_plus h.ok_src h.ok_tgt)]; exact h.reg⟩

theorem rational_iff (a : S.Ok A) (b : S.Ok B) :
    W.Rational (r.send A) (r.send B) f ↔ c.Rational A B f := by
  refine ⟨fun h => ⟨a, b, ?_, ?_⟩, r.rational⟩
  · rw [← r.eta a, ← r.eta b]; exact h.on
  · rw [← r.reg (S.ok_plus a b), r.plus a b]; exact h.graph

theorem pole (h : c.Rational A B f) :
    W.pole (r.send A) (r.send B) f = c.pole A B f := by
  rw [Coh.pole, Chart.pole, r.d h.ok_src, ← r.plus h.ok_src h.ok_tgt, r.deg h.reg]
variable [W.Strict]

theorem integral (h : c.Integral A B f) : W.Integral (r.send A) (r.send B) f :=
  (r.rational h.toRational).pole_zero_iff.mp ((r.pole h.toRational).trans h.pole_eq)

theorem integral_iff (a : S.Ok A) (b : S.Ok B) :
    W.Integral (r.send A) (r.send B) f ↔ c.Integral A B f := by
  refine ⟨fun h => ?_, r.integral⟩
  have q := (r.rational_iff a b).mp h.rational
  exact ⟨q, (r.pole q).symm.trans h.pole_zero⟩

theorem saturated_iff (h : c.Integral A B f) :
    W.Saturated (r.send B) (W.lift (r.send A) (r.send B) f).im ↔
    c.deg A f.ker + c.deg B f.im = c.d A := by
  have g := r.integral h
  rw [g.saturated_iff, r.deg ((r.reg h.ok_src).mp g.rational.reg_ker),
    r.deg ((r.reg h.ok_tgt).mp g.rational.reg_im), r.d h.ok_src]

theorem saturated (h : c.Tight A B f) :
    W.Saturated (r.send B) (W.lift (r.send A) (r.send B) f).im :=
  (r.saturated_iff h.toIntegral).mpr h.deg_ker_im

theorem epi_lift (h : c.Tight A B f) (e : f.Epi) :
    (W.lift (r.send A) (r.send B) f).Epi :=
  (r.integral h.toIntegral).epi_lift (r.saturated h) e

theorem tight_iff (a : S.Ok A) (b : S.Ok B) :
    c.Tight A B f ↔ W.Integral (r.send A) (r.send B) f ∧
      W.Saturated (r.send B) (W.lift (r.send A) (r.send B) f).im := by
  refine ⟨fun h => ⟨r.integral h.toIntegral, r.saturated h⟩, fun g => ?_⟩
  have h := (r.integral_iff a b).mp g.1
  exact ⟨h, (r.saturated_iff h).mp g.2⟩

theorem isom (h : c.Isom A B f) : W.Isom (r.send A) (r.send B) f :=
  have g := r.integral h.toIntegral
  ⟨g, g.mono_lift.mpr h.iso.mono, r.epi_lift h.toTight h.iso.epi⟩

theorem isom_iff (a : S.Ok A) (b : S.Ok B) :
    W.Isom (r.send A) (r.send B) f ↔ c.Isom A B f := by
  refine ⟨fun h => ⟨(r.tight_iff a b).mpr ⟨h.toIntegral, ?_⟩, h.iso⟩, r.isom⟩
  rw [h.iso_lift.epi.im, W.tgt_lift]; exact W.saturated_full _

theorem isom_eq (h : c.Isom A B (S.η A).id) :
    r.send A = r.send B := by
  have g := r.isom h
  rw [← r.eta h.ok_src] at g
  exact g.eq

theorem eq_iff (a : S.Ok A) (b : S.Ok B) :
    r.send A = r.send B ↔ c.Isom A B (S.η A).id := by
  refine ⟨fun e => ?_, r.isom_eq⟩
  rw [← r.isom_iff a b, ← e, ← r.eta a]
  exact W.isom_id (r.bundle a)

theorem sub_of_tight (h : c.Tight B A ((S.η A).incl X)) (x : c.Reg A X) :
    r.send B = W.pre (r.send A) X := by
  have u := (r.reg h.ok_tgt).mpr x
  rw [← r.eta h.ok_tgt] at h
  have g := r.integral h.toIntegral
  have m := g.mono_lift.mpr (mono_incl ..)
  have k := (r.saturated h).sat_eq (X := X)
    ((W.η.cut_imT _).trans <| by rw [g.eta_lift]; exact im_incl u.le)
  have e := W.force_incl (W.lift_on ..) m k.symm (by rw [u.eta_sat, g.eta_lift])
    (fun n => (n g.left).elim)
  simpa only [W.src_lift, src_incl, Coh.pre] using congrArg Arr.src e

theorem quot_of_tight (h : c.Tight A B ((S.η A).proj X)) (x : c.Reg A X) :
    r.send B = W.post (r.send A) X := by
  have u := (r.reg h.ok_src).mpr x
  rw [← r.eta h.ok_src] at h
  have g := r.integral h.toIntegral
  have ep := r.epi_lift h (epi_proj ..)
  have k := g.right.sat_ker (W.lift_on (r.send A) (r.send B) ((W.η.ob (r.send A)).proj X))
  rw [g.eta_lift, ker_proj u.le] at k
  have e := W.force_proj (W.lift_on ..) ep k.symm (by rw [u.eta_sat, g.eta_lift])
    (fun n => (n g.right).elim)
  simpa only [W.tgt_lift, Ob.tgt_proj, Coh.post] using congrArg Arr.tgt e
variable {q : S.Shapes}

theorem sub (hf : c.Full q) (x : c.Reg A X) :
    r.send (q.sub A X) = W.pre (r.send A) X :=
  r.sub_of_tight (hf.incl x) x

theorem quot (hf : c.Full q) (x : c.Reg A X) :
    r.send (q.quot A X) = W.post (r.send A) X :=
  r.quot_of_tight (hf.proj x) x

theorem move (hf : c.Full q) (a : S.Ok A) (s : f.src = S.η A) (i : f.Iso) :
    r.send (q.move A f) = W.transport (r.send A) f :=
  (r.isom (hf.move a s i)).transport_eq.symm
end Envelope.Realization
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C03.Envelope.Livery.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
open Sheet

structure Livery (G : Sheet) where
  Obj : Type 1
  η : Obj → G.Ob
  plus : Obj → Obj → Obj
  Adm : Obj → Obj → G.Arr → Prop
  Tight : Obj → Obj → G.Arr → Prop
  eta_plus (A B) : η (plus A B) = (Sheet.HasPlus.plus (η A) (η B))
  has_zero : ∃ A, (η A).full = ⊥
  on {A B f} : Adm A B f → (Sheet.Arr.On f (η A) (η B))
  id (A) : Adm A A (η A).id
  comp {A B C g f} : Adm B C g → Adm A B f → Adm A C ((Sheet.Arr.comp g f))
  zero (A B) : Adm A B ((η A).zero (η B))
  neg {A B f} : Adm A B f → Adm A B (-f)
  add {A B f g} : Adm A B f → Adm A B g → Adm A B (f + g)
  inl (A B) : Adm A (plus A B) ((η A).inl (η B))
  inr (A B) : Adm B (plus A B) ((η A).inr (η B))
  fst (A B) : Adm (plus A B) A ((η A).fst (η B))
  snd (A B) : Adm (plus A B) B ((η A).snd (η B))
  adm {A B f} : Tight A B f → Adm A B f
  drop_mono {A B C i} {h : G.Arr} : Tight B C i → i.Mono →
    ((Sheet.Arr.On h (η A) (η B))) → Adm A C ((Sheet.Arr.comp i h)) → Adm A B h
  drop_epi {A B C p} {h : G.Arr} : Tight A B p → p.Epi →
    ((Sheet.Arr.On h (η B) (η C))) → Adm A C ((Sheet.Arr.comp h p)) → Adm B C h
  kernel {A B f} : Adm A B f →
    ∃ K i, Tight K A i ∧ i.Mono ∧ Exact i f
  factor {A B f} : Adm A B f →
    ∃ C e m, Tight A C e ∧ e.Epi ∧ Adm C B m ∧ m.Mono ∧ (Sheet.Arr.comp m e) = f
  base_change {A B C e f} : Tight A B e → e.Epi → Adm C B f →
    ∃ D p q, Tight D C p ∧ p.Epi ∧ Adm D A q ∧ (Sheet.Arr.comp f p) = (Sheet.Arr.comp e q)
  comp_cover {A B C e f} : Tight A B e → e.Epi →
    Adm B C f → f.Iso → Adm C B f.inv → Tight A C ((Sheet.Arr.comp f e))
namespace Livery
variable {G B : Sheet} (L : Livery G) (Q : B.Map G)

structure Model where
  label : B.Ob ≃ L.Obj
  plus (X Y) : label ((Sheet.HasPlus.plus X Y)) = L.plus (label X) (label Y)
  eta (X) : L.η (label X) = Q.ob X
  fst (X Y) : Q.arr (X.fst Y) = (Q.ob X).fst (Q.ob Y)
  snd (X Y) : Q.arr (X.snd Y) = (Q.ob X).snd (Q.ob Y)
  adm (f : B.Arr) : L.Adm (label f.src) (label f.tgt) (Q.arr f)
  lift {X Y g} : L.Adm (label X) (label Y) g →
    ∃ f, ((Sheet.Arr.On f X Y)) ∧ Q.arr f = g
  epi {f : B.Arr} : L.Tight (label f.src) (label f.tgt) (Q.arr f) → (Q.arr f).Epi → f.Epi
end Livery
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
end
end
end

-- C03.Envelope.Pretopology.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder.Preadd
open Sheet
variable {O : Type 1} {Hom : O → O → Type 1}
  [∀ A B, AddCommGroup (Hom A B)] (P : Preadd O Hom)

def LeftCancel {A B} (f : Hom A B) : Prop :=
  ∀ ⦃C⦄ (g : Hom C A), P.comp f g = 0 → g = 0

structure Pretopology where
  Cover {A B} : Hom A B → Prop
  has_zero : ∃ z, P.id z = 0
  cancel {A B X} (e : Hom A B) (f : Hom B X) :
    Cover e → P.comp f e = 0 → f = 0
  descend {A B X} (e : Hom A B) (h : Hom A X) :
    Cover e →
    (∀ ⦃C⦄ (g : Hom C A), P.comp e g = 0 → P.comp h g = 0) →
    ∃ k, P.comp k e = h
  base_change {A B C} (e : Hom A B) (f : Hom C B) :
    Cover e → ∃ (D : O) (p : Hom D C) (q : Hom D A),
      Cover p ∧ P.comp f p = P.comp e q
  factor {A B} (f : Hom A B) :
    ∃ (C : O) (e : Hom A C) (m : Hom C B),
      Cover e ∧ P.LeftCancel m ∧ P.comp m e = f
  weak_pullback {A B X} (f : Hom A X) (g : Hom B X) :
    ∃ (C : O) (p : Hom C A) (q : Hom C B), P.comp f p = P.comp g q ∧
      ∀ ⦃D⦄ (u : Hom D A) (v : Hom D B),
        P.comp f u = P.comp g v →
        ∃ w, P.comp p w = u ∧ P.comp q w = v
namespace Pretopology
variable {P}
variable (T : P.Pretopology)

structure Rep (S : Sheet) where
  obj : O → S.Ob
  arr {A B} : Hom A B → S.Arr
  obj_bij : Function.Bijective obj
  arr_on {A B} (f : Hom A B) : (Sheet.Arr.On (arr f) (obj A) (obj B))
  faithful {A B} : Function.Injective (@arr A B)
  full {A B} (g : S.Arr) :
    (Sheet.Arr.On g (obj A) (obj B)) → ∃ f : Hom A B, arr f = g
  arr_id (A) : arr (P.id A) = (obj A).id
  arr_comp {A B C} (g : Hom B C) (f : Hom A B) :
    arr (P.comp g f) = (Sheet.Arr.comp (arr g) (arr f))
  arr_add {A B} (f g : Hom A B) : arr (f + g) = arr f + arr g
  obj_plus (A B) : obj (P.plus A B) = (Sheet.HasPlus.plus (obj A) (obj B))
  arr_inl (A B) : arr (P.inl A B) = (obj A).inl (obj B)
  arr_inr (A B) : arr (P.inr A B) = (obj A).inr (obj B)
  arr_fst (A B) : arr (P.fst A B) = (obj A).fst (obj B)
  arr_snd (A B) : arr (P.snd A B) = (obj A).snd (obj B)
  epi {A B} (e : Hom A B) : T.Cover e → (arr e).Epi
variable {A B C D X : O}

variable (P) in
def divisors (f : Hom A X) : ∀ B, Hom B X → Prop :=
  fun _ m => P.LeftCancel m ∧ ∃ k, P.comp m k = f

structure Sieve (T : P.Pretopology) (X : O) where
  test : ∀ B, Hom B X → Prop
  principal : ∃ (A : O) (f : Hom A X), divisors P f = test

instance : PartialOrder (T.Sieve X) :=
  PartialOrder.lift (fun U => OrderDual.toDual U.test) (by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)

def image (f : Hom A X) : T.Sieve X :=
  ⟨divisors P f, _, f, rfl⟩

theorem represent (U : T.Sieve X) : ∃ (A : O) (f : Hom A X), T.image f = U := by
  rcases U with ⟨_, A, f, rfl⟩
  exact ⟨_, f, rfl⟩

theorem cancel_eq (e : Hom A B) (he : T.Cover e)
    {f g : Hom B X} (h : P.comp f e = P.comp g e) : f = g := by
  apply sub_eq_zero.mp
  exact T.cancel e _ he (by rw [P.sub_comp, h, sub_self])

theorem image_le (f : Hom A X) (g : Hom B X) :
    T.image f ≤ T.image g ↔
      ∃ (C : O) (e : Hom C A) (h : Hom C B), T.Cover e ∧ P.comp f e = P.comp g h := by
  constructor
  · intro H
    obtain ⟨D, p, m, hp, hm, mp⟩ := T.factor g
    obtain ⟨_, y, my⟩ := H D m ⟨hm, p, mp⟩
    obtain ⟨C, e, h, he, fe⟩ := T.base_change p y hp
    refine ⟨_, e, h, he, ?_⟩
    rw [← mp, ← my, P.comp_assoc, fe, P.comp_assoc]
  · rintro ⟨C, e, h, he, fe⟩ D m ⟨hm, k, mk⟩
    refine ⟨hm, ?_⟩
    have kills : ∀ ⦃Y⦄ (w : Hom Y C), P.comp e w = 0 → P.comp (P.comp k h) w = 0 := by
      intro Y w ew
      apply hm
      rw [← P.comp_assoc, ← P.comp_assoc m, mk, ← fe, P.comp_assoc, ew, P.comp_zero]
    obtain ⟨y, ye⟩ := T.descend e _ he kills
    refine ⟨y, T.cancel_eq e he ?_⟩
    rw [P.comp_assoc, ye, ← P.comp_assoc, mk, fe]

theorem image_comp_le (f : Hom A X) (g : Hom B A) :
    T.image (P.comp f g) ≤ T.image f := by
  rintro D m ⟨hm, k, mk⟩
  exact ⟨hm, P.comp k g, by rw [← P.comp_assoc, mk]⟩

theorem image_comp_cover (f : Hom A X) (e : Hom B A) (he : T.Cover e) :
    T.image (P.comp f e) = T.image f :=
  le_antisymm (T.image_comp_le f e)
    ((T.image_le ..).mpr ⟨_, e, P.id B, he, by rw [P.comp_id]⟩)

theorem image_comp_mono (f : Hom A X) {u : Hom B A} {v : Hom C A}
    (H : T.image u ≤ T.image v) :
    T.image (P.comp f u) ≤ T.image (P.comp f v) := by
  obtain ⟨D, e, h, he, eq⟩ := (T.image_le ..).mp H
  exact (T.image_le ..).mpr ⟨_, e, h, he, by rw [P.comp_assoc, eq, P.comp_assoc]⟩

instance : BoundedOrder (T.Sieve X) where
  bot := T.image (0 : Hom X X)
  top := T.image (P.id X)
  bot_le U := by
    obtain ⟨A, f, rfl⟩ := T.represent U
    simpa only [P.comp_zero] using T.image_comp_le f (0 : Hom X A)
  le_top U := by
    obtain ⟨A, f, rfl⟩ := T.represent U
    simpa only [P.id_comp] using T.image_comp_le (P.id X) f

theorem image_id : T.image (P.id X) = ⊤ := rfl

theorem image_zero : T.image (0 : Hom A X) = ⊥ :=
  le_antisymm
    (by
      change _ ≤ T.image (0 : Hom X X)
      simpa only [P.comp_zero] using T.image_comp_le (0 : Hom X X) (0 : Hom A X))
    bot_le

theorem image_bot {f : Hom A X} (hf : T.image f = ⊥) : f = 0 := by
  obtain ⟨_, e, _, he, h⟩ := (T.image_le f (0 : Hom X X)).mp hf.le
  exact T.cancel e f he (h.trans (P.zero_comp ..))

theorem image_top {f : Hom A X} (hf : T.Cover f) : T.image f = ⊤ := by
  rw [← T.image_id]
  simpa only [P.id_comp] using T.image_comp_cover (P.id X) f hf

theorem pushed (f : Hom A B) (U : T.Sieve A) :
    ∃ V, ∀ ⦃D⦄ (u : Hom D A), U = T.image u → V = T.image (P.comp f u) := by
  obtain ⟨X, x, rfl⟩ := T.represent U
  exact ⟨_, fun _ u e =>
    le_antisymm (T.image_comp_mono f e.le) (T.image_comp_mono f e.ge)⟩

def push (f : Hom A B) (U : T.Sieve A) : T.Sieve B :=
  (T.pushed f U).choose

theorem push_image (f : Hom A B) (u : Hom D A) :
    T.push f (T.image u) = T.image (P.comp f u) :=
  (T.pushed ..).choose_spec u rfl

theorem push_top (f : Hom A B) :
    T.push f ⊤ = T.image f := by
  rw [← T.image_id, T.push_image, P.comp_id]

theorem pulled (f : Hom A X) (V : T.Sieve X) :
    ∃ W, ∀ U, T.push f U ≤ V ↔ U ≤ W := by
  obtain ⟨B, g, rfl⟩ := T.represent V
  obtain ⟨C, p, q, fp, lift⟩ := T.weak_pullback f g
  refine ⟨T.image p, fun U => ?_⟩
  obtain ⟨D, u, rfl⟩ := T.represent U
  rw [T.push_image]
  constructor
  · intro H
    obtain ⟨E, e, h, he, eq⟩ := (T.image_le ..).mp H
    rw [P.comp_assoc] at eq
    obtain ⟨w, pw, _⟩ := lift _ _ eq
    rw [← T.image_comp_cover u e he, ← pw]
    exact T.image_comp_le p w
  · intro H
    apply (T.image_comp_mono f H).trans
    rw [fp]
    exact T.image_comp_le g q

def pull (f : Hom A X) (V : T.Sieve X) : T.Sieve A :=
  (T.pulled f V).choose

theorem adj (f : Hom A X) : GaloisConnection (T.push f) (T.pull f) :=
  fun _ V => (T.pulled f V).choose_spec _

theorem meet (U V : T.Sieve X) :
    ∃ W, W ≤ U ∧ W ≤ V ∧ ∀ R, R ≤ U → R ≤ V → R ≤ W := by
  obtain ⟨A, f, rfl⟩ := T.represent U
  refine ⟨T.push f (T.pull f V), ?_, (T.adj f).l_u_le _, fun R hr hrs => ?_⟩
  · rw [← T.push_top]
    exact (T.adj f).monotone_l le_top
  obtain ⟨D, r, rfl⟩ := T.represent R
  obtain ⟨E, e, h, he, eq⟩ := (T.image_le ..).mp hr
  rw [← T.image_comp_cover r e he, eq, ← T.push_image] at hrs ⊢
  exact (T.adj f).monotone_l ((T.adj f _ _).mp hrs)

theorem join (U V : T.Sieve X) :
    ∃ W, U ≤ W ∧ V ≤ W ∧ ∀ R, U ≤ R → V ≤ R → W ≤ R := by
  obtain ⟨A, f, rfl⟩ := T.represent U
  obtain ⟨B, g, rfl⟩ := T.represent V
  let h := P.comp f (P.fst A B) + P.comp g (P.snd A B)
  refine ⟨T.image h, ?_, ?_, ?_⟩
  · have : P.comp h (P.inl A B) = f := by
      simp [h, P.sumComp, P.comp_assoc]
    rw [← this]
    exact T.image_comp_le _ _
  · have : P.comp h (P.inr A B) = g := by
      simp [h, P.sumComp, P.comp_assoc]
    rw [← this]
    exact T.image_comp_le _ _
  · intro R hf hg D m hm
    obtain ⟨mm, k, mk⟩ := hf D m hm
    obtain ⟨_, l, ml⟩ := hg D m hm
    refine ⟨mm, P.comp k (P.fst ..) + P.comp l (P.snd ..), ?_⟩
    rw [P.comp_add, ← P.comp_assoc, mk, ← P.comp_assoc m, ml]

instance : Lattice (T.Sieve X) where
  inf U V := (T.meet U V).choose
  sup U V := (T.join U V).choose
  inf_le_left U V := (T.meet U V).choose_spec.1
  inf_le_right U V := (T.meet U V).choose_spec.2.1
  le_inf R U V := (T.meet U V).choose_spec.2.2 R
  le_sup_left U V := (T.join U V).choose_spec.1
  le_sup_right U V := (T.join U V).choose_spec.2.1
  sup_le U V R := (T.join U V).choose_spec.2.2 R

theorem image_sub (f g : Hom A X) :
    T.image (f - g) ≤ T.image f ⊔ T.image g := by
  have hf : T.image f ≤ T.image f ⊔ T.image g := le_sup_left
  have hg : T.image g ≤ T.image f ⊔ T.image g := le_sup_right
  intro D m hm
  obtain ⟨mm, k, mk⟩ := hf D m hm
  obtain ⟨_, l, ml⟩ := hg D m hm
  exact ⟨mm, k - l, by rw [P.comp_sub, mk, ml]⟩

def seed : Seed P T.Sieve where
  map := T.push
  comap := T.pull
  gc := T.adj
  map_id U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, P.id_comp]
  map_comp f g U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, T.push_image, T.push_image, P.comp_assoc]
  map_zero _ _ U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, P.zero_comp, T.image_zero]
  map_sub f g U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, P.sub_comp, T.push_image, T.push_image]
    exact T.image_sub _ _

theorem map_top (f : Hom A X) : T.seed.map f ⊤ = T.image f := T.push_top _

theorem seed_weakPB : T.seed.WeakPB := by
  intro A B C f g U V H
  obtain ⟨_, u, rfl⟩ := T.represent U
  obtain ⟨_, v, rfl⟩ := T.represent V
  change T.push f _ ≤ T.push g _ at H
  rw [T.push_image, T.push_image] at H
  obtain ⟨D, e, h, he, eq⟩ := (T.image_le ..).mp H
  refine ⟨D, P.comp u e, P.comp v h, ⊤, ?_⟩
  rw [T.map_top, T.map_top, T.map_top, T.image_comp_cover u e he]
  refine ⟨rfl, T.image_comp_le v h, ?_⟩
  rw [← P.comp_assoc, eq, P.comp_assoc, sub_self, T.image_zero]
end Pretopology
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder.Preadd
end
end
end
