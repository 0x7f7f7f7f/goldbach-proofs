import Conjectures.Bsd.PortNeutralUnitary.A33

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Slice.Changing.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {s t : C.Slice} {f g : C.Arr}

def postHost (s : C.Slice) (f : C.Arr) : C.Slice :=
  { s with host := f.tgt, i := (Sheet.Arr.comp f s.i) }

def postObj (s : C.Slice) (f : C.Arr) : C.Slice :=
  { s with obj := f.tgt, p := (Sheet.Arr.comp f s.p) }

def preMid (s : C.Slice) (f : C.Arr) : C.Slice :=
  { s with mid := f.src, i := (Sheet.Arr.comp s.i f), p := (Sheet.Arr.comp s.p f) }
section
variable (s : C.Slice) (f : C.Arr)

@[simp] theorem host_postHost : (s.postHost f).host = f.tgt := rfl

@[simp] theorem mid_postHost : (s.postHost f).mid = s.mid := rfl

@[simp] theorem obj_postHost : (s.postHost f).obj = s.obj := rfl

@[simp] theorem i_postHost : (s.postHost f).i = (Sheet.Arr.comp f s.i) := rfl

@[simp] theorem p_postHost : (s.postHost f).p = s.p := rfl

@[simp] theorem host_postObj : (s.postObj f).host = s.host := rfl

@[simp] theorem mid_postObj : (s.postObj f).mid = s.mid := rfl

@[simp] theorem obj_postObj : (s.postObj f).obj = f.tgt := rfl

@[simp] theorem i_postObj : (s.postObj f).i = s.i := rfl

@[simp] theorem p_postObj : (s.postObj f).p = (Sheet.Arr.comp f s.p) := rfl

@[simp] theorem host_preMid : (s.preMid f).host = s.host := rfl

@[simp] theorem mid_preMid : (s.preMid f).mid = f.src := rfl

@[simp] theorem obj_preMid : (s.preMid f).obj = s.obj := rfl

@[simp] theorem i_preMid : (s.preMid f).i = (Sheet.Arr.comp s.i f) := rfl

@[simp] theorem p_preMid : (s.preMid f).p = (Sheet.Arr.comp s.p f) := rfl
end
section
variable (s : C.Slice) (f g : C.Arr)

theorem postHost_comp : (s.postHost f).postHost g = s.postHost ((Sheet.Arr.comp g f)) :=
  Slice.ext rfl rfl rfl (Arr.comp_assoc ..).symm rfl

theorem postObj_comp : (s.postObj f).postObj g = s.postObj ((Sheet.Arr.comp g f)) :=
  Slice.ext rfl rfl rfl rfl (Arr.comp_assoc ..).symm

theorem preMid_comp : (s.preMid f).preMid g = s.preMid ((Sheet.Arr.comp f g)) :=
  Slice.ext rfl rfl rfl (Arr.comp_assoc ..) (Arr.comp_assoc ..)

theorem pull_postHost (U : C.Cut) : (s.postHost f).pull U = f.map (s.pull U) :=
  Arr.map_comp ..

theorem lo_postHost : (s.postHost f).lo = f.map s.lo := s.pull_postHost f ⊥

theorem hi_postHost : (s.postHost f).hi = f.map s.hi := Arr.im_comp ..

theorem push_postObj (U : C.Cut) : (s.postObj f).push U = f.map (s.push U) :=
  Arr.map_comp ..

@[simp] theorem hi_postObj : (s.postObj f).hi = s.hi := rfl
end
namespace Valid
variable (h : s.Valid)
include h

theorem postHost_id : s.postHost s.host.id = s :=
  Slice.ext rfl rfl rfl (Arr.id_comp h.i.tgt) rfl

theorem postObj_id : s.postObj s.obj.id = s :=
  Slice.ext rfl rfl rfl rfl (Arr.id_comp h.p.tgt)

theorem preMid_id : s.preMid s.mid.id = s :=
  Slice.ext rfl rfl rfl (Arr.comp_id h.i.src) (Arr.comp_id h.p.src)
section host
variable (a : f.src = s.host)
include a

theorem postHost (m : f.Mono) : (s.postHost f).Valid :=
  ⟨by rw [i_postHost]; exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_comp f s.i) (src_i h)) (Eq.symm (mid_postHost s f)), Eq.trans (Arr.tgt_comp f s.i) (Eq.symm (host_postHost s f))⟩, h.p, m.comp h.mono (by exact Eq.trans (tgt_i h) (Eq.symm a)), h.epi⟩

theorem push_postHost (U : C.Cut) : (s.postHost f).push U = s.push (f.comap U) := by
  (focus (rewrite [push, i_postHost, Arr.comap_comp, p_postHost, push]; rotate_left; exact Eq.trans (tgt_i h) (Eq.symm a); try with_reducible rfl))

theorem over_postHost (m : f.Mono) : Over s (s.postHost f) f s.obj.id :=
  ⟨h,h.postHost a m,by exact Arr.on_iff.mpr ⟨a, Eq.symm (host_postHost s f)⟩,by exact Arr.on_iff.mpr ⟨Ob.src_id s.obj, Eq.trans (Ob.tgt_id s.obj) (Eq.symm (obj_postHost s f))⟩,s.mid.id,by exact Arr.on_iff.mpr ⟨Ob.src_id s.mid, Eq.trans (Ob.tgt_id s.mid) (Eq.symm (mid_postHost s f))⟩,
    by (focus (rewrite [i_postHost, Arr.comp_id]; rotate_left; exact Eq.trans (Arr.src_comp f s.i) (src_i h); try with_reducible rfl)),
    by (focus (rewrite [p_postHost, Arr.id_comp, Arr.comp_id]; rotate_left; exact src_p h; exact tgt_p h; try with_reducible rfl))⟩
end host
section obj
variable (a : f.src = s.obj)
include a

theorem postObj (e : f.Epi) : (s.postObj f).Valid :=
  ⟨h.i, by rw [p_postObj]; exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_comp f s.p) (src_p h)) (Eq.symm (mid_postObj s f)), Eq.trans (Arr.tgt_comp f s.p) (Eq.symm (obj_postObj s f))⟩, h.mono, e.comp h.epi (by exact Eq.trans (tgt_p h) (Eq.symm a))⟩

theorem pull_postObj (U : C.Cut) : (s.postObj f).pull U = s.pull (f.comap U) := by
  (focus (rewrite [pull, p_postObj, Arr.comap_comp, i_postObj, pull]; rotate_left; exact Eq.trans (tgt_p h) (Eq.symm a); try with_reducible rfl))

theorem lo_postObj : (s.postObj f).lo = s.pull f.ker := h.pull_postObj a ⊥

theorem lo_postObj_iso (i : f.Iso) : (s.postObj f).lo = s.lo := by
  rw [h.lo_postObj a, i.mono.ker, pull_bot]

theorem over_postObj (e : f.Epi) : Over s (s.postObj f) s.host.id f :=
  ⟨h,h.postObj a e,by exact Arr.on_iff.mpr ⟨Ob.src_id s.host, Eq.trans (Ob.tgt_id s.host) (Eq.symm (host_postObj s f))⟩,by exact Arr.on_iff.mpr ⟨a, Eq.symm (obj_postObj s f)⟩,s.mid.id,by exact Arr.on_iff.mpr ⟨Ob.src_id s.mid, Eq.trans (Ob.tgt_id s.mid) (Eq.symm (mid_postObj s f))⟩,
    by (focus (rewrite [i_postObj, Arr.id_comp, Arr.comp_id]; rotate_left; exact src_i h; exact tgt_i h; try with_reducible rfl)),
    by (focus (rewrite [p_postObj, Arr.comp_id]; rotate_left; exact Eq.trans (Arr.src_comp f s.p) (src_p h); try with_reducible rfl))⟩
end obj
section mid
variable (a : f.tgt = s.mid)
include a

theorem preMid (i : f.Iso) : (s.preMid f).Valid :=
  ⟨by rw [i_preMid]; exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp s.i f) (Eq.symm (mid_preMid s f)), Eq.trans (Eq.trans (Arr.tgt_comp s.i f) (tgt_i h)) (Eq.symm (host_preMid s f))⟩, by rw [p_preMid]; exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp s.p f) (Eq.symm (mid_preMid s f)), Eq.trans (Eq.trans (Arr.tgt_comp s.p f) (tgt_p h)) (Eq.symm (obj_preMid s f))⟩,
    h.mono.comp i.mono (by exact Eq.trans a (Eq.symm (src_i h))), h.epi.comp i.epi (by exact Eq.trans a (Eq.symm (src_p h)))⟩

theorem same_preMid (i : f.Iso) : Same (s.preMid f) s := by
  refine Over.same (X := s.host) (Y := s.obj) ?_ ?_
  · exact ⟨h.preMid a i, h, by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_id s.host) (Eq.symm (host_preMid s f)), Ob.tgt_id s.host⟩, by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_id s.obj) (Eq.symm (obj_preMid s f)), Ob.tgt_id s.obj⟩, f, by exact Arr.on_iff.mpr ⟨Eq.symm (mid_preMid s f), a⟩,
      by (focus (rewrite [i_preMid, Arr.id_comp]; rotate_left; exact Eq.trans (Arr.tgt_comp s.i f) (tgt_i h); try with_reducible rfl)), by (focus (rewrite [p_preMid, Arr.id_comp]; rotate_left; exact Eq.trans (Arr.tgt_comp s.p f) (tgt_p h); try with_reducible rfl))⟩
  · (focus (rewrite [hi,i_preMid,i.epi.im_comp,hi]; rotate_left; exact Eq.trans a (Eq.symm (src_i h)); try with_reducible rfl))
end mid
end Valid

theorem Same.exists_preMid (h : Same s t) :
    ∃ f : C.Arr, ((Sheet.Arr.On f s.mid t.mid)) ∧ f.Iso ∧ s = t.preMid f := by
  have hs := h.src
  have ht := h.tgt
  obtain ⟨f,a,m,n⟩ := h.passesOver.sq
  (focus (rewrite [Arr.id_comp] at m n; rotate_left; exact Valid.tgt_p hs; exact Valid.tgt_i hs; try with_reducible rfl))
  refine ⟨f,a,⟨?_,?_⟩,Slice.ext h.host a.src.symm h.obj m n⟩
  · apply Arr.Mono.of_comp (g := t.i)
    rw [← m]
    exact hs.mono
  · obtain ⟨g,b,q,-⟩ := h.symm.passesOver.sq
    (focus (rewrite [Arr.id_comp] at q; rotate_left; exact Valid.tgt_i ht; try with_reducible rfl))
    have : (Sheet.Arr.comp f g) = t.mid.id := by
      apply ht.mono.cancel (by exact Eq.trans (Eq.trans (Arr.tgt_comp f g) (Arr.on_iff.mp a).right) (Eq.symm (Valid.src_i ht))) (by exact Eq.trans (Ob.tgt_id t.mid) (Eq.symm (Valid.src_i ht)))
      (focus (rewrite [Arr.comp_id,← Arr.comp_assoc, ← m, ← q]; rotate_left; exact Valid.src_i ht; try with_reducible rfl))
    apply Arr.Epi.of_comp (f := g)
    rw [this]
    exact t.mid.epi_id
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Slice
variable {C D : Sheet} (F : C.Map D) {s : C.Slice} {f : C.Arr}
  (h : s.Valid) (d : F.SliceDom s)
include h d

theorem slice_postHost (a : f.src = s.host) (df : F.Dom f.tgt) :
    F.slice (s.postHost f) = (F.slice s).postHost (F.arr f) :=
  Slice.ext (by simp) rfl rfl (by (focus (rewrite [i_slice,i_postHost,i_postHost,i_slice,arr_comp]; rotate_left; exact Eq.trans (Valid.tgt_i h) (Eq.symm a); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_i h)) ((sliceDom_iff F).mp d).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_i h)) ((sliceDom_iff F).mp d).left; exact df; try with_reducible rfl))) rfl

theorem slice_postObj (a : f.src = s.obj) (df : F.Dom f.tgt) :
    F.slice (s.postObj f) = (F.slice s).postObj (F.arr f) :=
  Slice.ext rfl rfl (by simp) rfl (by (focus (rewrite [p_slice,p_postObj,p_postObj,p_slice,arr_comp]; rotate_left; exact Eq.trans (Valid.tgt_p h) (Eq.symm a); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_p h)) ((sliceDom_iff F).mp d).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_p h)) ((sliceDom_iff F).mp d).right.right; exact df; try with_reducible rfl)))

theorem slice_preMid (a : f.tgt = s.mid) (df : F.Dom f.src) :
    F.slice (s.preMid f) = (F.slice s).preMid (F.arr f) :=
  Slice.ext rfl (by simp) rfl
    (by (focus (rewrite [i_slice,i_preMid,i_preMid,i_slice,arr_comp]; rotate_left; exact Eq.trans a (Eq.symm (Valid.src_i h)); exact df; exact Eq.mpr (congrArg (fun x => F.1 x) a) ((sliceDom_iff F).mp d).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_i h)) ((sliceDom_iff F).mp d).left; try with_reducible rfl)))
    (by (focus (rewrite [p_slice,p_preMid,p_preMid,p_slice,arr_comp]; rotate_left; exact Eq.trans a (Eq.symm (Valid.src_p h)); exact df; exact Eq.mpr (congrArg (fun x => F.1 x) a) ((sliceDom_iff F).mp d).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_p h)) ((sliceDom_iff F).mp d).right.right; try with_reducible rfl)))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- C03.Slice.Lift.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Slice
variable {W : Coh} {s t u : W.C.Slice} {f : W.C.Arr}
namespace Sat
variable (h : W.Sat s)
include h

theorem postHost (a : f.src = s.host) (m : f.Mono) (b : W.Bundle f.tgt)
    (c : W.Saturated f.tgt f.im) : W.Sat (s.postHost f) := by
  refine ⟨h.valid.postHost a m,b,h.obj,?_⟩
  rw [host_postHost,hi_postHost]
  exact h.hi.map_of_mono ⟨a,rfl⟩ m c

theorem postHost_iso (a : f.src = s.host) (i : f.Iso) : W.Sat (s.postHost f) := by
  refine h.postHost a i.mono ?_ ?_
  · exact h.host.of_iso ⟨a,rfl⟩ i
  · rw [i.epi.im]; exact saturated_full W f.tgt

theorem postObj (a : f.src = s.obj) (e : f.Epi) (b : W.Bundle f.tgt) :
    W.Sat (s.postObj f) :=
  ⟨h.valid.postObj a e,h.host,b,h.hi⟩

theorem postObj_iso (a : f.src = s.obj) (i : f.Iso) : W.Sat (s.postObj f) :=
  h.postObj a i.epi (h.obj.of_iso ⟨a,rfl⟩ i)

theorem preMid (a : f.tgt = s.mid) (i : f.Iso) : W.Sat (s.preMid f) :=
  h.same (h.valid.same_preMid a i).symm

theorem eta_postHost (a : f.src = s.host) :
    W.η.slice (s.postHost f) = (W.η.slice s).postHost (W.η.arr f) :=
  W.η.slice_postHost h.valid (by exact (Map.sliceDom_iff W.η).mpr ⟨Map.dom_all W.η s.host, ⟨Map.dom_all W.η s.mid, Map.dom_all W.η s.obj⟩⟩) a (by exact Map.dom_all W.η f.tgt)

theorem eta_postObj (a : f.src = s.obj) :
    W.η.slice (s.postObj f) = (W.η.slice s).postObj (W.η.arr f) :=
  W.η.slice_postObj h.valid (by exact (Map.sliceDom_iff W.η).mpr ⟨Map.dom_all W.η s.host, ⟨Map.dom_all W.η s.mid, Map.dom_all W.η s.obj⟩⟩) a (by exact Map.dom_all W.η f.tgt)

theorem eta_preMid (a : f.tgt = s.mid) :
    W.η.slice (s.preMid f) = (W.η.slice s).preMid (W.η.arr f) :=
  W.η.slice_preMid h.valid (by exact (Map.sliceDom_iff W.η).mpr ⟨Map.dom_all W.η s.host, ⟨Map.dom_all W.η s.mid, Map.dom_all W.η s.obj⟩⟩) a (by exact Map.dom_all W.η f.src)

theorem of_flatten (k : W.Sat u) (e : s.Flatten t u) : W.Sat t := by
  refine ⟨e.snd, e.mid ▸ h.obj, e.obj ▸ k.obj, ?_⟩
  rw [← e.mid, ← h.pull_iff, ← e.hi, ← e.host]
  · exact k.hi
  · rw [e.mid]; exact e.snd.hi_le

theorem exists_flatten (k : W.Sat u) (e : u.host = s.host)
    (lo : (W.η.slice s).lo ≤ (W.η.slice u).lo)
    (hi : (W.η.slice u).hi ≤ (W.η.slice s).hi) :
    ∃ t, W.Sat t ∧ s.Flatten t u := by
  obtain ⟨t,f⟩ := h.valid.exists_flatten k.valid e (h.lo_le k e.symm lo) (k.hi_le h e hi)
  exact ⟨t,h.of_flatten k f,f⟩
variable [W.Strict]

theorem flatten_of_eta (k : W.Sat t) (l : W.Sat u)
    (a : u.host = s.host) (b : s.obj = t.host)
    (e : (W.η.slice s).Flatten (W.η.slice t) (W.η.slice u)) :
    s.Flatten t u := by
  have p := h.valid.flatten k.valid b
  have q := (h.thenDo k b).same_of_eta l a.symm ((p.map W.η).same e)
  exact p.replace h.valid.same k.valid.same q

theorem ext (k : W.Sat t) (a : s.host = t.host) (e : W.η.slice s = W.η.slice t) :
    s = t := by
  obtain ⟨f,b,i,p⟩ := (h.same_of_eta k a (by rw [e]; exact k.eta.same)).exists_preMid
  have m : W.η.arr f = (W.η.ob t.mid).id := by
    have q := congrArg Slice.mid e
    rw [Map.mid_slice,Map.mid_slice] at q
    rw [p,k.eta_preMid b.tgt] at e
    apply k.eta.mono.cancel (by exact Eq.trans (Eq.trans (W.η.tgt_arr f) (congrArg (fun x => W.η.5 x) (Arr.on_iff.mp b).right)) (Eq.symm (Eq.trans (Valid.src_i (Map.valid_slice W.η k.valid ((Map.sliceDom_iff W.η).mpr ⟨Map.dom_all W.η t.host, ⟨Map.dom_all W.η t.mid, Map.dom_all W.η t.obj⟩⟩))) (Map.mid_slice W.η t)))) (by exact Eq.trans (Ob.tgt_id (W.η.ob t.mid)) (Eq.symm (Eq.trans (Valid.src_i (Map.valid_slice W.η k.valid ((Map.sliceDom_iff W.η).mpr ⟨Map.dom_all W.η t.host, ⟨Map.dom_all W.η t.mid, Map.dom_all W.η t.obj⟩⟩))) (Map.mid_slice W.η t))))
    (focus (rewrite [Arr.comp_id]; rotate_left; exact Eq.trans (Valid.src_i (Map.valid_slice W.η k.valid ((Map.sliceDom_iff W.η).mpr ⟨Map.dom_all W.η t.host, ⟨Map.dom_all W.η t.mid, Map.dom_all W.η t.obj⟩⟩))) (Map.mid_slice W.η t); try with_reducible rfl))
    exact congrArg Slice.i e
  have n : f = t.mid.id := by
    have q := congrArg Slice.mid e
    rw [Map.mid_slice,Map.mid_slice] at q
    have r : f = f.src.id :=
      Strict.compare i (by rw [m,b.src,q])
        (by rw [b.src]; exact fun z => (z h.mid).elim)
    have t := congrArg Arr.tgt r
    rw [b.tgt,Ob.tgt_id] at t
    rw [t]; exact r
  rw [p,n,k.valid.preMid_id]
variable {z : W.G.Slice}

theorem retarget_same (e : z.Same (W.η.slice s)) :
    ∃ t, W.Sat t ∧ t.Same s ∧ W.η.slice t = z := by
  obtain ⟨f,b,i,p⟩ := e.exists_preMid
  have a : f.inv.src = W.η.ob s.mid := by exact Eq.trans (Arr.src_inv f) (Eq.trans (Arr.on_iff.mp b).right (Map.mid_slice W.η s))
  have n := (W.transport_isom h.mid a i.inv).inv
  rw [i.inv_inv] at n
  have q := h.valid.same_preMid (W.lift_on ..).tgt n.iso_lift
  refine ⟨_,h.same q.symm,q,?_⟩
  rw [h.eta_preMid (W.lift_on ..).tgt,n.eta_lift]
  exact p.symm

theorem retarget (v : z.Valid) (a : W.η.ob s.host = z.host)
    (l : (W.η.slice s).lo = z.lo) (u : (W.η.slice s).hi = z.hi) :
    ∃ t, W.Sat t ∧ t.host = s.host ∧ W.η.slice t = z := by
  obtain ⟨g,o,i⟩ := h.eta.exists_over_iso v a l u
  have n := W.transport_isom h.obj o.obj.src i
  have p := h.postObj_iso (W.lift_on ..).src n.iso_lift
  have r := (h.eta.over_postObj o.obj.src i.epi).id_comp (o.inv_id i u)
  rw [i.comp_inv] at r
  have e := r.same (by rw [hi_postObj, u])
  rw [← n.eta_lift, ← h.eta_postObj (W.lift_on ..).src] at e
  obtain ⟨t,h₁,h₂,h₃⟩ := p.retarget_same e
  exact ⟨t,h₁,h₂.host,h₃⟩
end Sat
variable {z : W.G.Slice} {A : W.C.Ob} [W.Strict]

theorem exists_sliceLift
    (v : z.Valid) (a : z.host = W.η.ob A)
    (l : W.Reg A z.lo) (u : W.Reg A z.hi) :
    ∃ s, W.Sat s ∧ s.host = A ∧ W.η.slice s = z :=
  (l.slice u z.lo_le_hi).retarget v a.symm
    (l.eta_lo_slice u z.lo_le_hi) (l.eta_hi_slice u z.lo_le_hi)

def sliceLift (W : Coh) (A : W.C.Ob) (z : W.G.Slice) : W.C.Slice :=
  { (have : Nonempty W.C.Slice := ⟨A.whole⟩
     Classical.epsilon fun s => W.Sat s ∧ s.host = A ∧ W.η.slice s = z)
    with host := A }

omit [W.Strict] in
@[simp] theorem host_sliceLift : (W.sliceLift A z).host = A := rfl

theorem sliceLift_spec (v : z.Valid) (a : z.host = W.η.ob A)
    (l : W.Reg A z.lo) (u : W.Reg A z.hi) :
    W.Sat (W.sliceLift A z) ∧ W.η.slice (W.sliceLift A z) = z := by
  have : Nonempty W.C.Slice := ⟨A.whole⟩
  obtain ⟨p,q,e⟩ := Classical.epsilon_spec (exists_sliceLift v a l u)
  unfold sliceLift
  generalize (Classical.epsilon _ : W.C.Slice) = s at *
  rw [← q]; exact ⟨p,e⟩

theorem Sat.sliceLift (h : W.Sat s) :
    W.sliceLift s.host (W.η.slice s) = s := by
  have e := sliceLift_spec h.eta rfl h.reg_lo h.reg_hi
  exact e.1.ext h rfl e.2
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Slice.Cell.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Slice
variable {W : Coh} {s : W.C.Slice} {A B : W.C.Ob} {X Y : W.G.Cut}
namespace Sat
variable (h : W.Sat s)
include h

theorem cell_iso_pull (x : W.Reg s.obj X) (y : W.Reg s.obj Y) (l : X ≤ Y) :
    ∃ g, ((Sheet.Arr.On g (W.cell s.obj X Y) (W.cell s.host ((W.η.slice s).pull X) ((W.η.slice s).pull Y)))) ∧ g.Iso := by
  have t := x.slice y l
  obtain ⟨g,o,i⟩ := (h.thenDo t rfl).over_slice
  have e := (h.valid.flatten t.valid rfl).map W.η
  rw [e.lo,e.hi,x.eta_lo_slice y l,x.eta_hi_slice y l] at o
  exact ⟨g, o.obj, i⟩

theorem cell_iso_push (x : W.Reg s.host X) (y : W.Reg s.host Y)
    (lo : (W.η.slice s).lo ≤ X) (l : X ≤ Y) (hi : Y ≤ (W.η.slice s).hi) :
    ∃ g, ((Sheet.Arr.On g (W.cell s.obj ((W.η.slice s).push X) ((W.η.slice s).push Y)) (W.cell s.host X Y))) ∧ g.Iso := by
  have p := h.cell_iso_pull (h.reg_push x) (h.reg_push y) ((W.η.slice s).push_mono l)
  rwa [h.eta.pull_push lo (l.trans hi),h.eta.pull_push (lo.trans l) hi] at p
end Sat

theorem Reg.cell_iso_span {M} (x : W.Reg A X) (y : W.Reg A Y) (l : X ≤ Y)
    {i p : W.C.Arr} (hi : (Sheet.Arr.On i M B)) (hp : (Sheet.Arr.On p M A)) (m : i.Mono) (e : p.Epi)
    (c : W.Saturated B i.im) (b : W.Bundle B) :
    ∃ g, ((Sheet.Arr.On g (W.cell A X Y) (W.cell B
        ((W.η.arr i).map ((W.η.arr p).comap X))
        ((W.η.arr i).map ((W.η.arr p).comap Y))))) ∧ g.Iso := by
  have h : W.Sat ⟨B,M,A,i,p⟩ := ⟨⟨hi,hp,m,e⟩,b,x.bundle,c⟩
  exact h.cell_iso_pull x y l

theorem Reg.cell_iso_mono (x : W.Reg A X) (y : W.Reg A Y) (l : X ≤ Y)
    {i : W.C.Arr} (hi : (Sheet.Arr.On i A B)) (m : i.Mono) (c : W.Saturated B i.im)
    (b : W.Bundle B) :
    ∃ g, ((Sheet.Arr.On g (W.cell A X Y) (W.cell B ((W.η.arr i).map X) ((W.η.arr i).map Y)))) ∧
      g.Iso := by
  have h := x.cell_iso_span y l hi (by exact Arr.on_iff.mpr ⟨Ob.src_id A, Ob.tgt_id A⟩) m A.epi_id c b
  rwa [Sheet.Map.arr_id, Ob.comap_id, Ob.comap_id, inf_eq_left.mpr x.le,
    inf_eq_left.mpr y.le] at h
  exact Map.dom_all W.η A

theorem Reg.cell_iso_epi (x : W.Reg A X) (y : W.Reg A Y) (l : X ≤ Y)
    {p : W.C.Arr} (hp : (Sheet.Arr.On p B A)) (e : p.Epi) (b : W.Bundle B) :
    ∃ g, ((Sheet.Arr.On g (W.cell A X Y) (W.cell B ((W.η.arr p).comap X) ((W.η.arr p).comap Y)))) ∧
      g.Iso := by
  have h := x.cell_iso_span y l (by exact Arr.on_iff.mpr ⟨Ob.src_id B, Ob.tgt_id B⟩) hp B.mono_id e (by rw [Ob.im_id]; exact saturated_full W B) b
  (focus (rewrite [Sheet.Map.arr_id, Ob.map_id, Ob.map_id, inf_of_le_left, inf_of_le_left] at h; rotate_left; exact le_trans (Arr.comap_le_full (W.η.arr p) Y) (Eq.mpr (congrArg (fun x => x.full ≤ (W.η.ob B).full) (Eq.trans (W.η.src_arr p) (congrArg (fun x => W.η.5 x) (Arr.on_iff.mp hp).left))) (le_refl (W.η.5 B).full)); exact le_trans (Arr.comap_le_full (W.η.arr p) X) (Eq.mpr (congrArg (fun x => x.full ≤ (W.η.ob B).full) (Eq.trans (W.η.src_arr p) (congrArg (fun x => W.η.5 x) (Arr.on_iff.mp hp).left))) (le_refl (W.η.5 B).full)); exact Map.dom_all W.η B; try with_reducible rfl))
  exact h
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C06.Split.CellGame.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Ob Arr Cut Coh Label MeasureTheory Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped NNReal
variable {W : Coh} {A B : W.C.Ob} {x y x' y' : W.G.Cut}
namespace Box

lemma map (b : Box A x y) {f} (i : W.Integral A B f) :
    Box B (f.map x) (f.map y) :=
  ⟨i.reg_map b.left, i.reg_map b.right, map_mono _ b.le⟩

lemma inf (b : Box A x y) (k : W.Reg A x') :
    Box A (x ⊓ x') (y ⊓ x') :=
  ⟨b.left.inf k, b.right.inf k, inf_le_inf_right _ b.le⟩
variable [W.Metric]

lemma map_peak_le {f} (b : Box A x y) (c : Box B x' y')
    (i : W.Integral A B f) (l : f.map x ≤ x') (r : f.map y ≤ y') (t) :
    f.map (peak A x y t) ≤ peak B x' y' t := by
  have a := b.lower t
  have d := c.lower t
  have k := (map_le_iff_le_comap (show x ≤ f.src.full by rw [i.on.src]; exact b.left.le)).mp
    (l.trans d.le)
  apply le_sup_right.trans
  apply c.le_peak (d.right.sup (i.reg_map a.right)) (d.le.trans le_sup_left)
    (sup_le (c.upper t).le ((map_mono _ (b.upper t).le).trans r))
  have g := i.score_le a.right d.right t
  have m := b.score_le t (a.right.inf (i.reg_comap d.right)) (le_inf a.le k)
    (inf_le_left.trans (b.upper t).le)
  linarith

lemma peak_le (b : Box A x y) (c : Box A x' y') (l : x ≤ x') (r : y ≤ y') (t) :
    peak A x y t ≤ peak A x' y' t := by
  have m := b.map_peak_le c (W.integral_id b.left.bundle)
  rw [Ob.map_id, Ob.map_id] at m
  have k := m (inf_le_left.trans l) (inf_le_left.trans r) t
  rwa [map_id, inf_eq_left.mpr (b.lower t).right.le] at k

private lemma ext_tail {u v : SLaw}
    (h : ∀ t, u.μ.real (Set.Ici t) = v.μ.real (Set.Ici t)) :
    u = v :=
  SLaw.ext (Measure.ext_of_Ici _ _ fun t =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h t))

lemma law_isom (b : Box A x y) {f} (i : W.Isom A B f) :
    cellLaw B (f.map x) (f.map y) = cellLaw A x y := by
  have adj {u v} (hu : W.Reg B u) : f.inv.map u ≤ v ↔ u ≤ f.map v := by
    rw [Arr.map_le_iff_le_comap, i.iso.comap_inv]
    rw [i.inv.on.src]; exact hu.le
  have c := b.map i.toIntegral
  apply ext_tail
  intro t
  have e := le_antisymm (b.map_peak_le c i.toIntegral le_rfl le_rfl t)
    ((adj (c.lower t).right).mp (c.map_peak_le b i.inv.toIntegral
      ((adj c.left).mpr le_rfl) ((adj c.right).mpr le_rfl) t))
  rw [← b.tail, ← c.tail, ← e, i.iso.mono.len_map, i.iso.mono.len_map]
  · rw [i.on.src]; exact b.left.le
  · rw [i.on.src]; exact (b.lower t).right.le
section
variable {X : W.G.Ob} {α : Type*} [MeasurableSpace α] {L : Label X.End α}
  (b : Box A x y) (h : L.IntegralOn A) (l : L.Stable x) (r : L.Stable y)
include b h l r

lemma peak_stable (t) : L.Stable (peak A x y t) := by
  refine ⟨by rw [h.obj]; exact (b.lower t).right.le, ?_⟩
  intro s
  exact b.map_peak_le b (h.proj s) (l.map_le s) (r.map_le s) t

lemma peak_event (s t) :
    peak A (x ⊓ L.cut s) (y ⊓ L.cut s) t = peak A x y t ⊓ L.cut s := by
  have k := b.inf (h.reg s)
  apply le_antisymm (le_inf (k.peak_le b inf_le_left inf_le_left t)
    ((k.upper t).le.trans inf_le_right))
  rw [← (b.peak_stable h l r t).map_proj]
  exact b.map_peak_le k (h.proj s) (l.map_proj s).le (r.map_proj s).le t

lemma split {s} (hs : MeasurableSet s) :
    cellLaw A (x ⊓ L.cut s) (y ⊓ L.cut s) + cellLaw A (x ⊓ L.cut sᶜ) (y ⊓ L.cut sᶜ) =
    cellLaw A x y := by
  have v {z} (k : L.Stable z) : len (z ⊓ L.cut s) + len (z ⊓ L.cut sᶜ) = len z := by
    rw [← len_sup ((L.cut_disjoint_compl hs).mono inf_le_right inf_le_right), k.split hs]
  apply ext_tail
  intro t
  rw [SLaw.μ_add, measureReal_add_apply, ← b.tail,
    ← (b.inf (h.reg s)).tail, ← (b.inf (h.reg sᶜ)).tail,
    b.peak_event h l r, b.peak_event h l r,
    sub_add_sub_comm, v (b.peak_stable h l r t), v l]
end

omit [W.Metric] in
lemma sat (b : Box A x y) : W.Sat (W.slice A x y) :=
  b.left.slice b.right b.le

lemma slope (b : Box A x y) : W.slope (W.cell A x y) = cellLaw A x y :=
  b.left.slope_cell b.right b.le

lemma pull {s} (v : W.Sat s) (b : Box s.obj x y) :
    cellLaw s.obj x y =
      cellLaw s.host ((W.η.slice s).pull x) ((W.η.slice s).pull y) := by
  have c : Box s.host ((W.η.slice s).pull x) ((W.η.slice s).pull y) :=
    ⟨v.reg_pull b.left, v.reg_pull b.right, (W.η.slice s).pull_mono b.le⟩
  obtain ⟨g, o, i⟩ := v.cell_iso_pull b.left b.right b.le
  rw [← c.slope, ← b.slope]
  exact W.slope_iso b.sat.obj o i
end Box
variable [W.Metric]

lemma cellLaw_self (h : W.Reg A x) : cellLaw A x x = 0 := by
  rw [← SLaw.mass_eq_zero, Box.mass ⟨h, h, le_rfl⟩, sub_self]

lemma cellLaw_slice {α : Type*} [MeasurableSpace α] {X Y : W.G.Ob}
    {L : Label X.End α} {M : Label Y.End α} {s} (v : W.Sat s)
    (h : L.IntegralOn s.host) (e : OnSlice (W.η.slice s) L M)
    {E} (hE : MeasurableSet E) :
    cellLaw s.obj ⊥ (M.cut E) =
      cellLaw s.host ((W.η.slice s).lo ⊓ L.cut E) ((W.η.slice s).hi ⊓ L.cut E) := by
  rw [(Box.low ((h.slice v e).reg E)).pull v, Slice.pull_bot, e.pull_cut]
  have k := e.stable_hi.inf (L.stable_cut E)
  have b : Box s.host _ _ :=
    ⟨v.reg_lo, v.reg_lo.sup (v.reg_hi.inf (h.reg E)), le_sup_left⟩
  rw [← b.split h e.stable_lo (e.stable_lo.sup k) hE,
    sup_inf_cut e.stable_lo k E, sup_inf_cut e.stable_lo k Eᶜ,
    inf_assoc, inf_idem, inf_assoc, (L.cut_disjoint_compl hE).eq_bot,
    inf_bot_eq, sup_bot_eq,
    sup_eq_right.mpr (inf_le_inf_right _ (W.η.slice s).lo_le_hi),
    cellLaw_self (v.reg_lo.inf (h.reg _)), add_zero]
namespace Box
variable [W.Strict]

omit [W.Metric] in
lemma leftMul (b : Box A x y) (h : W.Bundle B) :
    Box (B*A) ((gen B).full*x) ((gen B).full*y) :=
  ⟨h.reg_full.mul b.left, h.reg_full.mul b.right, mul_le_mul' le_rfl b.le⟩
variable [W.TensorCompat]

lemma law_leftMul (b : Box A x y) (h : W.Bundle B) :
    cellLaw (B*A) ((gen B).full*x) ((gen B).full*y) =
      W.slope B * cellLaw A x y := by
  rw [← b.slope, ← W.slope_mul h (show W.Bundle (W.cell A x y) from b.sat.obj)]
  have e := (h.whole.mul b.sat).slope_eq
  rw [h.whole.eta_mul b.sat, eta_whole, b.sat.eta.lo_whole_mul,
    Slice.hi_mul, hi_whole,
    b.left.eta_lo_slice b.right b.le, b.left.eta_hi_slice b.right b.le] at e
  exact e.symm

lemma law_neutral (b : Box A x y) (h : W.Neutral B) :
    cellLaw (B*A) ((gen B).full*x) ((gen B).full*y) =
      (W.r B).toNNReal • cellLaw A x y := by
  rw [b.law_leftMul h.bundle, h.semi.slope_eq]
  change (W.r B).toNNReal • (1 : SLaw) * _ = _
  rw [smul_mul_assoc, one_mul]

lemma peak_neutral (b : Box A x y) (h : W.Neutral B) (t) :
    peak (B*A) ((gen B).full*x) ((gen B).full*y) t = (gen B).full * peak A x y t :=
  b.peak_smul ((b.lower t).leftMul h.bundle) ((b.upper t).leftMul h.bundle)
    (b.law_neutral h) ((b.lower t).law_neutral h)
end Box
variable {G : Type} [MeasurableSpace G] {o : Root W G} {s : Shore o}

omit [W.Metric] in
lemma Shore.Window.box (i : s.Window x y) : Box s.B x y :=
  ⟨i.lo.reg, i.hi.reg, i.le⟩
variable [Group G] [W.Strict] [W.TensorCompat]

lemma Shore.Valid.inv_peak (h : s.Valid) (i : s.Window x y) (t) :
    s.Inv (peak s.B x y t) := by
  refine ⟨(i.box.lower t).right, ?_⟩
  rw [← i.box.peak_neutral h.root.neutral]
  exact (i.box.leftMul h.root.bundle).peak_stable h.integral i.lo.stable i.hi.stable t
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- C06.Split.GameFinish.lean
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Ob Cut Coh Label MeasureTheory TopologicalSpace Conjectures.Bsd.SeedC03.HeckeWeil.AR Set
variable {W : Coh} {G : Type} [MeasurableSpace G] [Group G] {o : Root W G}
  {d : Duel o} {E : Set G} {s : Shore o} {x x' y y' : W.G.Cut}

omit [Group G] in
lemma Shore.Window.trans {z} (a : s.Window x y) (b : s.Window y z) : s.Window x z :=
  ⟨a.lo, b.hi, a.le.trans b.le⟩

lemma Shore.Valid.low (v : s.Valid) (k : s.Inv x) : s.Window ⊥ x :=
  ⟨v.inv_bot, k, bot_le⟩

lemma Shore.Valid.high (v : s.Valid) (k : s.Inv x) : s.Window x (Ob.full (gen (Shore.B s))) :=
  ⟨k, v.inv_full, k.reg.le⟩
namespace Duel.Valid

omit [Group G] in
lemma cut_le (d : Duel o) (E : Set G) : d.V.cut E ≤ (Ob.full (gen (Shore.B d.l))) * (Ob.full (gen (Shore.B d.r))) := by
  rw [← full_mul]
  exact d.V.cut_le_full E

lemma len_event (d : Duel o) (hE : MeasurableSet E) :
    len (d.V.cut E) = (o.game.law d E : ℝ) :=
  d.V.len_proj hE

lemma law_add {d e f : Duel o}
    (k : ∀ E, MeasurableSet E → (o.game.law d E : ℝ) = o.game.law e E + o.game.law f E) :
    o.game.law d = o.game.law e + o.game.law f := by
  refine FiniteMeasure.eq_of_forall_apply_eq _ _ fun E hE => ?_
  apply NNReal.eq
  change _ = ((o.game.law e : Measure G) + (o.game.law f : Measure G)).real E
  rw [measureReal_add_apply]
  exact k E hE
variable [W.Metric]

lemma part_mass (h : d.Valid) (hE : MeasurableSet E) :
    (o.game.part d E).mass = (o.game.law d E : ℝ) :=
  (mass_low (h.integral.reg E)).trans (len_event d hE)

lemma mass (h : d.Valid) :
    o.game.mass d = (o.game.left d).mass * (o.game.right d).mass := by
  change (o.game.law d univ : ℝ) = (W.slope d.l.B).mass * (W.slope d.r.B).mass
  rw [← len_event d .univ, cut_univ, full_mul, len_mul le_rfl le_rfl, ← cellLaw_full h.left.bundle,
    ← cellLaw_full h.right.bundle, mass_low h.left.bundle.reg_full,
    mass_low h.right.bundle.reg_full]

lemma part_compl [W.TensorCompat] (h : d.Valid) (hE : MeasurableSet E) :
    o.game.part d E + o.game.part d Eᶜ = o.game.total d := by
  have b := Box.full h.integral.bundle
  have l : d.V.Stable (gen (d.l.B*d.r.B)).full := by
    change d.V.Stable (W.η.ob _).full
    rw [← h.integral.obj]
    exact d.V.stable_full
  have r := b.split h.integral d.V.stable_bot l hE
  rw [bot_inf_eq, bot_inf_eq, inf_eq_right.mpr (h.integral.reg E).le,
    inf_eq_right.mpr (h.integral.reg Eᶜ).le, cellLaw_full h.integral.bundle,
    W.slope_mul h.left.bundle h.right.bundle] at r
  exact r

structure Rep (d : Duel o) (x x' y y' : W.G.Cut) where
  state : Duel o
  valid : state.Valid
  left : o.game.left state = cellLaw d.l.B x x'
  right : o.game.right state = cellLaw d.r.B y y'
  part {E : Set G} : MeasurableSet E → o.game.part state E = d.region x x' y y' E

omit [W.Metric] in
lemma region_full (d : Duel o) (E) :
    d.region ⊥ (Ob.full (gen (Shore.B d.l))) ⊥ (Ob.full (gen (Shore.B d.r))) E = o.game.part d E := by
  rw [region, bot_mul_cut, mul_bot_cut, sup_idem, bot_inf_eq, inf_eq_right.mpr (cut_le d E)]
  rfl
variable [W.Strict] [MeasurableMul₂ G] [MeasurableInv G]

noncomputable def rep (h : d.Valid) (i : d.l.Window x x') (j : d.r.Window y y') :
    Rep d x x' y y' := Classical.choice (by
  obtain ⟨e, he, l, r, v⟩ := h.slice i j
  refine ⟨e, he, (congrArg W.slope l).trans i.box.slope, (congrArg W.slope r).trans j.box.slope, ?_⟩
  intro E hE
  have a := cellLaw_slice (i.sat.mul j.sat) h.integral v hE
  rw [windows_low i j, windows_high i j] at a
  change cellLaw (e.l.B * e.r.B) _ _ = _
  rw [congrArg₂ (· * ·) l r]
  exact a)
section Regular
variable [W.TensorCompat]

omit [W.Strict] [MeasurableMul₂ G] [MeasurableInv G] in
lemma mkFork (h : d.Valid) {e f : Duel o} (he : e.Valid) (hf : f.Valid)
    (tot : o.game.total d = o.game.total e + o.game.total f)
    (sub : ∀ E, MeasurableSet E → ∀ t,
      (o.game.part d E).call t ≤ (o.game.part e E).call t + (o.game.part f E).call t) :
    o.game.Fork d e f := by
  have add {E} (hE : MeasurableSet E) : o.game.part d E = o.game.part e E + o.game.part f E := by
    rw [← h.part_compl hE, ← he.part_compl hE, ← hf.part_compl hE] at tot
    apply SLaw.call_ext
    intro t
    rw [SLaw.call_add]
    have a := congrArg (fun u : SLaw => u.call t) tot
    simp only [SLaw.call_add] at a
    exact (sub E hE t).antisymm (by linarith only [a, sub _ hE.compl t])
  refine ⟨he, hf, law_add (fun E hE => ?_), add⟩
  rw [← h.part_mass hE, ← he.part_mass hE, ← hf.part_mass hE, add hE, SLaw.mass_add]

omit [W.TensorCompat] [MeasurableMul₂ G] [MeasurableInv G] in
lemma sub (h : d.Valid) (k : W.Reg (d.l.B*d.r.B) x) (E t) :
    (o.game.part d E).call t ≤
      (cellLaw (d.l.B*d.r.B) ⊥ (x ⊓ d.V.cut E)).call t +
      (cellLaw (d.l.B*d.r.B) (x ⊓ d.V.cut E) ((Ob.full (gen (Shore.B d.l)))*(Ob.full (gen (Shore.B d.r))) ⊓ d.V.cut E)).call t := by
  rw [inf_eq_right.mpr (cut_le d E)]
  have a := h.integral.reg E
  have b := k.inf a
  exact b.leftSeg.call_subadd (b.segment a inf_le_right) t

omit [MeasurableMul₂ G] [MeasurableInv G] in
lemma cutting (h : s.Valid) (t) :
    ∃ x, s.Inv x ∧
      cellLaw s.B ⊥ x = (W.slope s.B).restrict (Ici t) ∧
      cellLaw s.B x (Ob.full (gen (Shore.B s))) = (W.slope s.B).restrict (Iio t) := by
  refine ⟨_, h.inv_peak h.window t, ?_⟩
  rw [← cellLaw_full h.bundle, h.window.box.peak_hi]
  exact h.window.box.seg.split_hi t

lemma regular : o.game.Regular where
  mass := mass
  part_mass := part_mass
  part_compl := part_compl
  cut_left {d} hd t := by
    have h : d.Valid := hd
    obtain ⟨x, k, l, r⟩ := cutting h.left t
    let a := h.rep (h.left.low k) h.right.window
    let b := h.rep (h.left.high k) h.right.window
    have w := cellLaw_full h.right.bundle
    refine ⟨_, _, ?_, a.left.trans l, b.left.trans r, a.right.trans w, b.right.trans w⟩
    apply h.mkFork a.valid b.valid
    · unfold Contest.total
      rw [a.left, a.right, b.left, b.right, l, r, w, ← add_mul,
        ← compl_Ici, SLaw.restrict_add_compl _ measurableSet_Ici]
      rfl
    · intro E hE t
      rw [a.part hE, b.part hE]
      simp only [region, bot_mul_cut, mul_bot_cut, sup_bot_eq, bot_inf_eq]
      exact h.sub (k.reg.mul h.right.bundle.reg_full) E t
  cut_right {d} hd t := by
    have h : d.Valid := hd
    obtain ⟨x, k, l, r⟩ := cutting h.right t
    let a := h.rep h.left.window (h.right.low k)
    let b := h.rep h.left.window (h.right.high k)
    have w := cellLaw_full h.left.bundle
    refine ⟨_, _, ?_, a.right.trans l, b.right.trans r, a.left.trans w, b.left.trans w⟩
    apply h.mkFork a.valid b.valid
    · unfold Contest.total
      rw [a.right, a.left, b.right, b.left, l, r, w, ← mul_add,
        ← compl_Ici, SLaw.restrict_add_compl _ measurableSet_Ici]
      rfl
    · intro E hE t
      rw [a.part hE, b.part hE]
      simp only [region, bot_mul_cut, mul_bot_cut, bot_sup_eq, bot_inf_eq]
      exact h.sub (h.left.bundle.reg_full.mul k.reg) E t
end Regular

lemma law_rep (h : d.Valid) (i : d.l.Window x x') (j : d.r.Window y y')
    (hE : MeasurableSet E) :
    (o.game.law (h.rep i j).state E : ℝ) =
      len (x'*y' ⊓ d.V.cut E) - len (x*y' ⊓ d.V.cut E) -
      len (x'*y ⊓ d.V.cut E) + len (x*y ⊓ d.V.cut E) := by
  have b : Box (d.l.B*d.r.B) (x*y' ⊔ x'*y) (x'*y') :=
    ⟨(i.lo.reg.mul j.hi.reg).sup (i.hi.reg.mul j.lo.reg), i.hi.reg.mul j.hi.reg,
      sup_le (mul_le_mul' i.le le_rfl) (mul_le_mul' le_rfl j.le)⟩
  rw [← (h.rep i j).valid.part_mass hE, (h.rep i j).part hE, region,
    (b.inf (h.integral.reg E)).mass,
    sup_inf_cut (h.stable i.lo j.hi) (h.stable i.hi j.lo)]
  have v := len_val (x*y' ⊓ d.V.cut E) (x'*y ⊓ d.V.cut E)
  rw [inf_inf_inf_comm, inf_idem,
    mul_inf_mul_cut i.lo.reg.le i.hi.reg.le j.hi.reg.le j.lo.reg.le,
    inf_eq_left.mpr i.le, inf_eq_right.mpr j.le] at v
  linarith only [v]

lemma law_rep_full (h : d.Valid) :
    o.game.law (h.rep h.left.window h.right.window).state = o.game.law d := by
  refine FiniteMeasure.eq_of_forall_apply_eq _ _ fun E hE => NNReal.eq ?_
  rw [← (h.rep _ _).valid.part_mass hE, (h.rep _ _).part hE, region_full, h.part_mass hE]
variable [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
  {p : ProbabilityMeasure G}

omit [W.Metric] [W.Strict] [MeasurableMul₂ G] [MeasurableInv G] in
lemma descend (hp : o.game.MaxLaw p) (v : s.Valid)
    (f : {x y : W.G.Cut} → s.Window x y → Duel o)
    (valid : ∀ {x y} (i : s.Window x y), (f i).Valid)
    (add : ∀ {x y z} (i : s.Window x y) (j : s.Window y z),
      o.game.law (f (i.trans j)) = o.game.law (f i) + o.game.law (f j))
    (m : o.game.Matches p (f v.window))
    (i : s.Window x y) :
    o.game.Matches p (f i) :=
  have l := v.low i.lo
  have a := hp.matches_left m (valid _) (valid _) (add (l.trans i) (v.high i.hi))
  (hp.matches_add a (valid _) (valid _) (add l i)).2

lemma matches_rep (hp : o.game.MaxLaw p) (h : d.Valid) (m : o.game.Matches p d)
    (i : d.l.Window x x') (j : d.r.Window y y') :
    o.game.Matches p (h.rep i j).state := by
  refine descend hp h.left (fun a => (h.rep a j).state)
    (fun a => (h.rep a j).valid) ?_ ?_ i
  · intro x y z a b
    refine law_add fun E hE => ?_
    rw [h.law_rep _ _ hE, h.law_rep _ _ hE, h.law_rep _ _ hE]
    ring
  refine descend hp h.right (fun a => (h.rep h.left.window a).state)
    (fun a => (h.rep _ a).valid) ?_ ?_ j
  · intro x y z a b
    refine law_add fun E hE => ?_
    rw [h.law_rep _ _ hE, h.law_rep _ _ hE, h.law_rep _ _ hE]
    ring
  · rw [Contest.Matches, h.law_rep_full]
    exact m

lemma conditioning [W.TensorCompat] (hp : o.game.MaxLaw p)
    (h : d.Valid) (m : o.game.Matches p d)
    (i : d.l.Window x x') (j : d.r.Window y y') (hE : MeasurableSet E) :
    d.region x x' y y' E =
      p E • (cellLaw d.l.B x x' * cellLaw d.r.B y y') := by
  rw [← (h.rep i j).part hE,
    regular.part_eq hp (h.rep i j).valid (h.matches_rep hp m i j) hE,
    Contest.total, (h.rep i j).left, (h.rep i j).right]
end Duel.Valid

theorem gameTheory : GameTheory where
  play _ := {
    regular := Duel.Valid.regular
    pad h p q := ⟨h.pad p q, Duel.law_pad ..⟩
    region hp h m x x' i y y' j := h.conditioning hp m ⟨x, x', i⟩ ⟨y, y', j⟩
  }
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end

-- C06.Split.Scale.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology NNReal

structure Scale where
  mass : ℕ → ℝ≥0
  pos (n) : 0 < mass n
namespace Scale
variable (p : Scale)

def Pre (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ g n + ε * p.mass n

def mul (c : ℝ) (n : ℕ) : ℝ := c * p.mass n

theorem mass_pos (n : ℕ) : 0 < (p.mass n : ℝ) := NNReal.coe_pos.mpr (p.pos n)
variable {p} {f g h : ℕ → ℝ}

theorem Pre.of_le (h : f ≤ g) : p.Pre f g :=
  fun _ he => .of_forall fun n => (h n).trans
    (le_add_of_nonneg_right (mul_nonneg he.le (p.mass_pos n).le))

theorem Pre.refl (p : Scale) (f : ℕ → ℝ) : p.Pre f f := .of_le le_rfl

theorem Pre.trans (h₁ : p.Pre f g) (h₂ : p.Pre g h) : p.Pre f h := by
  intro ε he
  filter_upwards [h₁ _ (half_pos he), h₂ _ (half_pos he)] with n h₁ h₂
  linarith

theorem Pre.trans_of_le (h₁ : p.Pre f g) (h₂ : g ≤ h) : p.Pre f h := h₁.trans (.of_le h₂)

theorem Pre.of_le_trans (h₂ : p.Pre g h) (h₁ : f ≤ g) : p.Pre f h := Pre.trans (.of_le h₁) h₂

theorem Pre.of_sub_le {a b : ℕ → ℝ} (h : p.Pre a b)
    (hle : ∀ n, f n - g n ≤ a n - b n) : p.Pre f g := by
  intro ε he
  filter_upwards [h ε he] with n hn
  linarith [hle n]

theorem Pre.add {a b : ℕ → ℝ} (h : p.Pre f g) (h' : p.Pre a b) :
    p.Pre (fun n => f n + a n) (fun n => g n + b n) := by
  intro ε he
  filter_upwards [h _ (half_pos he), h' _ (half_pos he)] with n h₁ h₂
  linarith

theorem Pre.add_err {a : ℕ → ℝ} (h : p.Pre f g) (h' : p.Pre a (fun _ => 0)) :
    p.Pre (fun n => f n + a n) g := by simpa only [add_zero] using h.add h'

theorem Pre.const_mul (h : p.Pre f g) {c : ℝ} (hc : 0 ≤ c) :
    p.Pre (fun n => c * f n) (fun n => c * g n) := by
  rcases hc.eq_or_lt with rfl|hc
  · simp only [zero_mul]; exact Pre.refl _ _
  intro ε he
  filter_upwards [h _ (div_pos he hc)] with n hn
  refine (mul_le_mul_of_nonneg_left hn hc.le).trans_eq ?_
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hc.ne']

theorem Pre.const_mul_zero (h : p.Pre f (fun _ => 0)) {c : ℝ} (hc : 0 ≤ c) :
    p.Pre (fun n => c * f n) (fun _ => 0) := by simpa only [mul_zero] using h.const_mul hc

theorem Pre.of_const_mul_zero {c : ℝ} (hc : 0 < c)
    (h : p.Pre (fun n => c * f n) (fun _ => 0)) : p.Pre f (fun _ => 0) := by
  simpa only [inv_mul_cancel_left₀ hc.ne'] using h.const_mul_zero (inv_nonneg.mpr hc.le)

theorem Pre.of_forall_add
    (h : ∀ ε : ℝ, 0 < ε → p.Pre f (fun n => g n + ε * p.mass n)) : p.Pre f g := by
  intro ε he
  filter_upwards [h _ (half_pos he) _ (half_pos he)] with n hn
  linarith

theorem Pre.of_forall_pos (h : ∀ ε : ℝ, 0 < ε → p.Pre f (p.mul ε)) :
    p.Pre f (fun _ => 0) := by
  refine of_forall_add fun ε hε => ?_
  simp only [zero_add]
  exact h ε hε

theorem pre_mul_iff {a b : ℝ} : p.Pre (p.mul a) (p.mul b) ↔ a ≤ b := by
  constructor
  · intro h
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := (h ε hε).exists
    exact (mul_le_mul_iff_left₀ (p.mass_pos n)).mp (by rw [add_mul]; exact hn)
  · exact fun h => .of_le (fun n => mul_le_mul_of_nonneg_right h (p.mass_pos n).le)
variable {L : Type*} [ValLat L]

def Below (p : Scale) (x y : ℕ → L) : Prop :=
  p.Pre (fun n => gap (x n) (y n)) (fun _ => 0)

def Near (p : Scale) (x y : ℕ → L) : Prop :=
  p.Below x y ∧ p.Below y x
variable {x y z x' y' : ℕ → L}
namespace Below

theorem gap_pre (h : p.Below x y) : p.Pre (fun n => gap (x n) (y n)) (fun _ => 0) := h

theorem len_pre (h : p.Below x y) : p.Pre (fun n => len (x n)) (fun n => len (y n)) :=
  h.gap_pre.of_sub_le (fun n => by rw [sub_zero]; exact sub_le_gap _ _)

theorem of_le (h : x ≤ y) : p.Below x y :=
  Pre.of_le (fun n => (gap_of_le (h n)).le)

theorem refl (p : Scale) (x : ℕ → L) : p.Below x x := .of_le le_rfl

theorem trans (h : p.Below x y) (g : p.Below y z) : p.Below x z :=
  (h.gap_pre.add_err g.gap_pre).of_le_trans (fun _ => gap_triangle _ _ _)

theorem trans_of_le (h : p.Below x y) (g : y ≤ z) : p.Below x z := h.trans (.of_le g)

theorem of_le_trans (g : p.Below y z) (h : x ≤ y) : p.Below x z := trans (.of_le h) g

theorem inf (h : p.Below x x') (g : p.Below y y') : p.Below (x ⊓ y) (x' ⊓ y') :=
  (h.gap_pre.add_err g.gap_pre).of_le_trans (fun _ => gap_inf_le _ _ _ _)

theorem sup (h : p.Below x x') (g : p.Below y y') : p.Below (x ⊔ y) (x' ⊔ y') :=
  (h.gap_pre.add_err g.gap_pre).of_le_trans (fun _ => gap_sup_le _ _ _ _)

theorem below_inf (h : p.Below x y) (g : p.Below x z) : p.Below x (y ⊓ z) := by
  simpa only [inf_idem] using h.inf g

theorem sup_below (h : p.Below x z) (g : p.Below y z) : p.Below (x ⊔ y) z := by
  simpa only [sup_idem] using h.sup g
end Below
namespace Near

theorem refl (p : Scale) (x : ℕ → L) : p.Near x x := ⟨.refl _ _, .refl _ _⟩

theorem symm (h : p.Near x y) : p.Near y x := ⟨h.2, h.1⟩

theorem trans (h : p.Near x y) (g : p.Near y z) : p.Near x z :=
  ⟨h.1.trans g.1, g.2.trans h.2⟩

theorem inf (h : p.Near x x') (g : p.Near y y') : p.Near (x ⊓ y) (x' ⊓ y') :=
  ⟨h.1.inf g.1, h.2.inf g.2⟩

theorem sup (h : p.Near x x') (g : p.Near y y') : p.Near (x ⊔ y) (x' ⊔ y') :=
  ⟨h.1.sup g.1, h.2.sup g.2⟩

theorem d1_pre (h : p.Near x y) : p.Pre (fun n => d1 (x n) (y n)) (fun _ => 0) :=
  h.1.gap_pre.add_err h.2.gap_pre

theorem of_d1_pre (h : p.Pre (fun n => d1 (x n) (y n)) (fun _ => 0)) : p.Near x y :=
  ⟨h.of_le_trans (fun _ => gap_le_d1 _ _),
   h.of_le_trans (fun _ => (gap_le_d1 _ _).trans_eq (d1_comm _ _))⟩

theorem of_lipschitz {M : Type*} [ValLat M] {u v : ℕ → M} (h : p.Near x y)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ n, d1 (u n) (v n) ≤ C * d1 (x n) (y n)) : p.Near u v :=
  of_d1_pre ((h.d1_pre.const_mul_zero hC).of_le_trans hle)
end Near
end Scale
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C06.Split.Sight.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet
variable {W : Coh} {B C D : W.C.Ob}

structure Domain (B : W.C.Ob) where
  Sees : W.C.Ob → W.G.Cut → Prop

structure Domain.Sound (L : Domain B) : Prop where
  anchor : W.Bundle B
  bundle {P x} : L.Sees P x → W.Bundle P
  reg {P x} : L.Sees P x → W.Reg (P*B) x
  old {P x} : W.Reg P x → L.Sees P (x * (gen B).full)
  inf {P x y} : L.Sees P x → L.Sees P y → L.Sees P (x ⊓ y)
  sup {P x y} : L.Sees P x → L.Sees P y → L.Sees P (x ⊔ y)
  left {P Q x} : W.Bundle P → L.Sees Q x → L.Sees (P*Q) ((gen P).full * x)
  map {P Q g x} : W.Integral P Q g → L.Sees P x → L.Sees Q ((g * (gen B).id).map x)
  closed {P} : W.Bundle P →
    IsClosed {z : W.G.Cut × ℝ | L.Sees P z.1 ∧ z.2 ≤ W.deg (P*B) z.1}
  opt {P x y} : L.Sees P x → L.Sees P y → x ≤ y → ∀ t, L.Sees P (peak (P*B) x y t)

structure Sight (B : W.C.Ob) extends Domain B where
  view : W.C.Ob → W.G.Cut → ℕ → W.G.Cut
namespace Sight
variable (L : Sight B) (R : Sight C)

structure Good (D : W.C.Ob) (u : ℕ → W.G.Cut) : Prop extends L.toDomain.Sound where
  slope : W.slope B = 1
  reg_view {P x} : L.Sees P x → ∀ n, W.Reg (P*D) (L.view P x n)
  old_view {P x} : W.Reg P x → ∀ n, L.view P (x * (gen B).full) n = x * u n
  view_inf {P x y} : L.Sees P x → L.Sees P y →
    L.view P (x ⊓ y) = L.view P x ⊓ L.view P y
  view_sup {P x y} : L.Sees P x → L.Sees P y →
    L.view P (x ⊔ y) = L.view P x ⊔ L.view P y
  view_left {P Q x} : W.Bundle P → L.Sees Q x →
    ∀ n, L.view (P*Q) ((gen P).full * x) n = (gen P).full * L.view Q x n
  view_map {P Q g x} : W.Integral P Q g → L.Sees P x →
    ∀ n, L.view Q ((g * (gen B).id).map x) n = (g * (gen D).id).map (L.view P x n)

def mixed (P Q : W.C.Ob) (x y : W.G.Cut) : ℕ → W.G.Cut :=
  L.view (P*Q) (gcyl B P Q x) ⊓ R.view (P*Q) ((gen P).full * y)

structure Coupled (D : W.C.Ob) (u : ℕ → W.G.Cut) (p : Scale) : Prop where
  cap (n) : W.Reg D (u n)
  left : L.Good D u
  right : R.Good D u
  law {P Q x x' y y'} :
    L.Sees P x → L.Sees P x' → x ≤ x' → R.Sees Q y → R.Sees Q y' → y ≤ y' → ∀ n,
    cellLaw (P*Q*D) (mixed L R P Q x y' n ⊔ mixed L R P Q x' y n) (mixed L R P Q x' y' n) =
      p.mass n • (cellLaw (P*B) x x' * cellLaw (Q*C) y y')

structure Match (p : Scale) (P : W.C.Ob) (x y : W.G.Cut) : Prop where
  left : L.Sees P x
  right : R.Sees P y
  near : p.Near (L.view P x) (R.view P y)

def retain (p : Scale) : Retention B where
  Keep P x := ∃ y, Match L R p P x y
end Sight

def Sight.Scales (L : Sight B) (p : Scale) : Prop :=
  ∀ ⦃P x⦄, L.Sees P x → ∀ n, len (L.view P x n) = len x * p.mass n

class SightTheory : Prop where
  apply {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
    {B C D : W.C.Ob} {L : Sight B} {R : Sight C} {u} {p} (h : L.Coupled R D u p) :
    L.Scales p ∧ R.Scales p ∧ (L.retain R p).Good
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C06.Split.View.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet MeasureTheory TopologicalSpace
variable {W : Coh} {G : Type} [MeasurableSpace G] {o : Root W G} [Group G]

def Shore.domain (s : Shore o) : Domain s.B where
  Sees P x := W.Bundle P ∧ (s.pad P).Inv x
namespace Duel
variable (d : Duel o) (F : ℕ → Set G)

def cap : ℕ → W.G.Cut := fun n => d.V.cut (F n)

def leftSight : Sight d.l.B where
  toDomain := d.l.domain
  view P x n := x * (gen d.r.B).full ⊓ (gen P).full * d.cap F n

def rightSight : Sight d.r.B where
  toDomain := d.r.domain
  view P y n := gcyl d.r.B P d.l.B y ⊓ (gen P).full * d.cap F n
end Duel

class ViewTheory : Prop where
  coupled {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} {d : Duel o} (h : d.Base)
    {F : ℕ → Set G} (hF : ∀ n, MeasurableSet (F n))
    {p : Scale} (hp : ∀ n, p.mass n = o.game.prob d (F n)) :
    (d.leftSight F).Coupled (d.rightSight F) (d.l.B * d.r.B) (d.cap F) p
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C06.Split.Keep.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Keep
open Coh Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter MeasureTheory TopologicalSpace Set Label
open scoped Topology
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G]
  [MeasurableSpace G] [BorelSpace G]

private structure Focus (F : ℕ → Set G) (s : G) : Prop where
  meas (n) : MeasurableSet (F n)
  small (O) : O ∈ 𝓝 s → ∀ᶠ n in atTop, F n ⊆ O

private lemma focus (μ : ProbabilityMeasure G) :
    ∃ F s, Focus F s ∧ ∃ p : Scale, ∀ n, p.mass n = μ (F n) := by
  obtain ⟨s, hs⟩ := μ.toMeasure.nonempty_support (NeZero.ne _)
  obtain ⟨F, h, b⟩ := (nhds_basis_opens s).exists_antitone_subbasis
  refine ⟨F, s, ⟨fun n ↦ (h n).2.measurableSet, ?_⟩, ⟨fun n ↦ μ (F n), ?_⟩, fun n ↦ rfl⟩
  · intro O ho
    obtain ⟨i, hi⟩ := b.mem_iff.mp ho
    filter_upwards [eventually_ge_atTop i] with n e using (b.antitone e).trans hi
  · intro n
    have k := (Measure.mem_support_iff_forall s).mp hs _ ((h n).2.mem_nhds (h n).1)
    exact ENNReal.toNNReal_pos k.ne' (measure_ne_top _ _)

private lemma inner (μ : Measure G) [IsFiniteMeasure μ] {E : Set G} (he : MeasurableSet E)
    {ε : ℝ} (h : 0 < ε) :
    ∃ K ⊆ E, IsClosed K ∧ μ.real (E \ K) ≤ ε := by
  obtain ⟨K, s, k, e⟩ := he.exists_isClosed_sdiff_lt (measure_ne_top μ _)
    (ENNReal.ofReal_pos.mpr h).ne'
  exact ⟨K, s, k, (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr e.le
    |>.trans_eq (ENNReal.toReal_ofReal h.le)⟩

private def region (f : G × G → G) (F E : Set G) :=
  (f ⁻¹' E) ∩ (Prod.snd ⁻¹' F)
variable {F : ℕ → Set G} {s : G} {p : Scale}
section
variable {C : Sheet} [C.Length] [C.Ranked] {A : C.Ob}

private structure Readout (J : Label A.End (G × G)) (F : ℕ → Set G) (p : Scale)
    (f : G × G → G) (X : Set G → ℕ → C.Cut) : Prop where
  cont : Continuous f
  cut (E) : MeasurableSet E → ∀ n, X E n = J.cut (region f (F n) E)
  scale : ∃ μ : Measure G, IsFiniteMeasure μ ∧
    ∀ E, MeasurableSet E → ∀ n, len (X E n) = μ.real E * p.mass n
variable {J : Label A.End (G × G)} {f g : G × G → G}
  {X Y : Set G → ℕ → C.Cut} {E : Set G}

private lemma Readout.meas (a : Readout J F p f X) (h : Focus F s)
    (he : MeasurableSet E) (n) : MeasurableSet (region f (F n) E) :=
  (a.cont.measurable he).inter (measurable_snd (h.meas n))

private lemma Readout.inner_bound (a : Readout J F p f X) (h : Focus F s)
    (he : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ E, IsClosed K ∧ ∀ n, J.law.real (region f (F n) (E \ K)) ≤ ε * p.mass n := by
  obtain ⟨μ, _, e⟩ := a.scale
  obtain ⟨K, sub, k, le⟩ := inner μ he hε
  refine ⟨K, sub, k, fun n ↦ ?_⟩
  have m := he.diff k.measurableSet
  rw [← J.len_proj (a.meas h m n), ← J.len_cut, ← a.cut _ m, e _ m]
  exact mul_le_mul_of_nonneg_right le (p.mass_pos n).le

private lemma below (a : Readout J F p f X) (b : Readout J F p g Y) (h : Focus F s)
    (eq : ∀ x, f (x,s) = g (x,s)) (he : MeasurableSet E) :
    p.Below (X E) (Y E) := by
  intro ε hε
  obtain ⟨K, k, ck, lk⟩ := a.inner_bound h he (half_pos hε)
  obtain ⟨N, t, ct, lt⟩ := b.inner_bound h he.compl (half_pos hε)
  have closed := (((ck.preimage a.cont).inter (ct.preimage b.cont)).isCompact.image
    continuous_snd).isClosed
  have mem : s ∈ (Prod.snd '' ((f ⁻¹' K) ∩ (g ⁻¹' N)))ᶜ := by
    rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, e⟩
    change y = s at e
    subst y
    exact (t hy) (eq x ▸ k hx)
  filter_upwards [h.small _ (closed.isOpen_compl.mem_nhds mem)] with n hn
  rw [zero_add, a.cut _ he, b.cut _ he, J.gap_cut (a.meas h he n) (b.meas h he n)]
  have sub : region f (F n) E \ region g (F n) E ⊆
      region f (F n) (E \ K) ∪ region g (F n) (Eᶜ \ N) := by
    rintro x ⟨⟨hf, u⟩, ng⟩
    by_cases fk : f x ∈ K
    · exact .inr ⟨⟨fun i ↦ ng ⟨i, u⟩, fun i ↦ hn u ⟨x, ⟨fk, i⟩, rfl⟩⟩, u⟩
    · exact .inl ⟨⟨hf, fk⟩, u⟩
  refine (measureReal_mono sub).trans ((measureReal_union_le ..).trans ?_)
  linarith only [lk n, lt n]
end
variable {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
section
variable [Group G] [IsTopologicalGroup G] {o : Root W G} {d : Duel o}

private lemma events [ViewTheory] [SightTheory] (hd : d.Base) : d.l.Kept := by
  obtain ⟨F, s, h, p, hp⟩ := focus (o.game.prob d)
  have g := ViewTheory.coupled hd h.meas hp
  obtain ⟨l, r, good⟩ := SightTheory.apply g
  have L (E) : (d.leftSight F).Sees o.A (d.l.U.cut E) :=
    ⟨hd.root.bundle, hd.left.inv_cut E⟩
  have R (E) : (d.rightSight F).Sees o.A (d.r.U.cut E) :=
    ⟨hd.root.bundle, hd.right.inv_cut E⟩
  obtain ⟨J, jl, jv, jr⟩ := hd.triangle
  have cap (n) : J.cut (Prod.snd ⁻¹' F n) = (gen o.A).full * d.V.cut (F n) := by
    rw [← J.cut_snd (h.meas n), jv, (rehost_same _ (by exact Eq.symm (mul_assoc (gen o.A) (gen d.l.B) (gen d.r.B)))).cut_eq, cut_tensorLeft]
  have a : Readout J F p Prod.fst (fun E ↦ (d.leftSight F).view o.A (d.l.U.cut E)) := by
    refine ⟨continuous_fst, fun E he n ↦ ?_, d.l.U.law, inferInstance, fun E he n ↦ ?_⟩
    · rw [region, cut_inter _ (measurable_fst he) (measurable_snd (h.meas n)), cap,
        ← J.cut_fst he, jl, cut_tensorRight]
      rfl
    · rw [l (L E), len_cut, len_proj _ he]
  let t (x) := x * s⁻¹
  have c : Continuous t := continuous_id.mul continuous_const
  have b : Readout J F p (fun x ↦ t (x.1*x.2))
      (fun E ↦ (d.rightSight F).view o.A (d.r.U.cut (t ⁻¹' E))) := by
    refine ⟨c.comp continuous_mul, fun E he n ↦ ?_, (d.r.U.map t).law, inferInstance,
      fun E he n ↦ ?_⟩
    · change _ = J.cut ((fun x ↦ x.1*x.2) ⁻¹' (t ⁻¹' E) ∩ _)
      rw [cut_inter _ (measurable_mul (c.measurable he)) (measurable_snd (h.meas n)), cap,
        ← J.cut_map measurable_mul (c.measurable he), jr, cut_insertFactor,
        ← cyl_eq (d.r.U.cut_le_full _)]
      rfl
    · rw [r (R _), ← cut_map _ c.measurable he, len_cut, len_proj _ he]
  refine ⟨_, good, fun E ↦ ?_⟩
  by_cases he : MeasurableSet E
  · have i := below a b h (by simp [t]) he
    have j := below b a h (by simp [t]) he
    exact ⟨_, L E, R (t ⁻¹' E), i, j⟩
  · rw [cut_nonmeas _ he]
    simpa using good.old hd.root.bundle.reg_bot
end

private lemma unique_sets (E : Set Unit) : E = ∅ ∨ E = univ := by
  rcases eq_empty_or_nonempty E with e | ⟨⟨⟩, e⟩
  · exact .inl e
  · exact .inr (eq_univ_of_forall fun _ ↦ e)

private lemma prob_eq (μ ν : ProbabilityMeasure Unit) : μ = ν := by
  apply Subtype.ext
  exact Measure.ext fun E _ ↦ by rcases unique_sets E with rfl|rfl <;> simp

private lemma label_eq {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}
    (L M : Label X.End Unit) : L = M := by
  exact ext_cut fun E _ ↦ by rcases unique_sets E with rfl|rfl <;> simp

private lemma stable {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}
    (L : Label X.End Unit) {y} (le : y ≤ X.full) : L.Stable y := by
  refine ⟨le, fun E ↦ ?_⟩
  rcases unique_sets E with rfl|rfl <;> simp
  rw [Ob.map_id]
  exact inf_le_left

private lemma copy [ViewTheory] [SightTheory] : CopyRetained W := by
  intro P B y hp hb hy eq
  let o : Root W Unit := ⟨B, const _ ()⟩
  have v : o.Valid := by
    refine ⟨hb.neutral, ?_, ?_, ?_⟩
    · change 0 < W.r B
      rw [hb.rank]; exact one_pos
    · exact IntegralOn.const (hb.neutral.bundle.mul hb.neutral.bundle) (gen_mul _ _).symm _
    · exact ⟨const _ ((), ()), label_eq .., label_eq .., label_eq ..⟩
  let d := o.initial
  have e : W.slope B = 1 := by
    rw [hb.neutral.semi.slope_eq, hb.rank]
    simp [SLaw.scale] <;> rfl
  have base : d.Base := ⟨v.initial, e, e, fun w _ ↦ by rw [prob_eq (o.game.prob w) (o.game.prob d)]⟩
  let F : ℕ → Set Unit := fun _ ↦ univ
  let p : Scale := ⟨fun _ ↦ 1, fun _ ↦ one_pos⟩
  have h := ViewTheory.coupled base (F := F) (p := p)
    (fun _ ↦ .univ) (fun _ ↦ (ProbabilityMeasure.coeFn_univ _).symm)
  have s : (d.leftSight F).Sees P y := ⟨hp.bundle, hy.reg, stable _ (Cut.mul_le_full le_rfl hy.le)⟩
  refine ⟨_, (SightTheory.apply h).2.2, y, s, s, ?_⟩
  have agree : (d.leftSight F).view P y = (d.rightSight F).view P y :=
    funext fun _ ↦ congrArg (· ⊓ _) eq
  rw [agree]
  exact Scale.Near.refl _ _
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Keep
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split

theorem keepTheory [ViewTheory] [SightTheory] : KeepTheory where
  copy := Keep.copy
  events h := Keep.events h
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- Cat.Builder.Seed.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
universe u v w

structure Preadd (O : Type u) (Hom : O → O → Type v)
    [∀ A B, AddCommGroup (Hom A B)] where
  id (A) : Hom A A
  comp {A B C} : Hom B C → Hom A B → Hom A C
  plus : O → O → O
  inl (A B) : Hom A (plus A B)
  inr (A B) : Hom B (plus A B)
  fst (A B) : Hom (plus A B) A
  snd (A B) : Hom (plus A B) B
  id_comp {A B} (f : Hom A B) : comp (id B) f = f
  comp_id {A B} (f : Hom A B) : comp f (id A) = f
  comp_assoc {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    comp (comp h g) f = comp h (comp g f)
  comp_add {A B C} (h : Hom B C) (f g : Hom A B) :
    comp h (f + g) = comp h f + comp h g
  sumComp {A B C} (f g : Hom B C) (h : Hom A B) :
    comp (f + g) h = comp f h + comp g h
  fst_inl (A B) : comp (fst A B) (inl A B) = id A
  fst_inr (A B) : comp (fst A B) (inr A B) = 0
  snd_inl (A B) : comp (snd A B) (inl A B) = 0
  snd_inr (A B) : comp (snd A B) (inr A B) = id B
  biprod (A B) : comp (inl A B) (fst A B) + comp (inr A B) (snd A B) = id (plus A B)
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]

structure Seed (P : Preadd O Hom) (Cut : O → Type w)
    [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)] where
  map {A B} : Hom A B → Cut A → Cut B
  comap {A B} : Hom A B → Cut B → Cut A
  gc {A B} (f : Hom A B) (u v) : map f u ≤ v ↔ u ≤ comap f v
  map_id {A} (u : Cut A) : map (P.id A) u = u
  map_comp {A B C} (f : Hom B C) (g : Hom A B) (u) :
    map (P.comp f g) u = map f (map g u)
  map_zero (A B) (u) : map (0 : Hom A B) u = ⊥
  map_sub {A B} (f g : Hom A B) (u) : map (f - g) u ≤ map f u ⊔ map g u
namespace Seed
@[simp] alias map_zeroAux := map_zero
@[simp] alias map_idAux := map_id
variable {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

def WeakPB (s : Seed P Cut) : Prop :=
  ∀ ⦃A B C⦄ (f : Hom A C) (g : Hom B C) (u : Cut A) (v : Cut B),
    s.map f u ≤ s.map g v →
      ∃ (D : O) (p : Hom D A) (q : Hom D B) (w : Cut D),
        s.map p w = u ∧ s.map q w ≤ v ∧ s.map (P.comp f p - P.comp g q) w = ⊥
universe x

structure Model (s : Seed P Cut) where
  El : O → Type x
  [group : ∀ A, AddCommGroup (El A)]
  act {A B} : Hom A B → El A →+ El B
  sub {A} : Cut A → AddSubgroup (El A)
  act_id (A) : act (P.id A) = AddMonoidHom.id _
  act_comp {A B C} (f : Hom B C) (g : Hom A B) :
    act (P.comp f g) = (act f).comp (act g)
  act_add {A B} (f g : Hom A B) : act (f + g) = act f + act g
  sub_le {A} (u v : Cut A) : sub u ≤ sub v ↔ u ≤ v
  sub_top (A) : sub (⊤ : Cut A) = ⊤
  sub_bot (A) : sub (⊥ : Cut A) = ⊥
  sub_inf {A} (u v : Cut A) : sub (u ⊓ v) = sub u ⊓ sub v
  sub_map {A B} (f : Hom A B) (u : Cut A) : sub (s.map f u) = (sub u).map (act f)
  sub_comap {A B} (f : Hom A B) (v : Cut B) : sub (s.comap f v) = (sub v).comap (act f)
instance instModelgroupPort {s : Seed P Cut} (z : Model s) (A : O) : AddCommGroup (z.El A) := z.group A

def Model.Intersection {s : Seed P Cut} (m : Model s) : Prop :=
  ∀ ⦃A⦄ (v : Cut A) (S : Set (Cut A)),
    (∀ u, (∀ w ∈ S, u ≤ w) → u ≤ v) →
      ∀ a, (∀ w ∈ S, a ∈ m.sub w) → a ∈ m.sub v
end Seed
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.SeedBasic.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
namespace Preadd
@[simp] alias snd_inrAux := snd_inr
@[simp] alias snd_inlAux := snd_inl
@[simp] alias fst_inrAux := fst_inr
@[simp] alias fst_inlAux := fst_inl
@[simp] alias comp_idAux := comp_id
@[simp] alias id_compAux := id_comp
variable (P : Preadd O Hom) {A B C : O}

def compL (h : Hom B C) : Hom A B →+ Hom A C :=
  AddMonoidHom.mk' _ (P.comp_add h)

def compR (h : Hom A B) : Hom B C →+ Hom A C :=
  AddMonoidHom.mk' (fun f => P.comp f h) (fun f g => P.sumComp f g h)

@[simp] theorem comp_zero (h : Hom B C) (A) :
    P.comp h (0 : Hom A B) = 0 := map_zero (P.compL h)

@[simp] theorem zero_comp (h : Hom A B) (C) :
    P.comp (0 : Hom B C) h = 0 := map_zero (P.compR h)

theorem comp_sub (h : Hom B C) (f g : Hom A B) :
    P.comp h (f - g) = P.comp h f - P.comp h g := map_sub (P.compL h) f g

theorem sub_comp (f g : Hom B C) (h : Hom A B) :
    P.comp (f - g) h = P.comp f h - P.comp g h := map_sub (P.compR h) f g

theorem comp_neg (h : Hom B C) (f : Hom A B) :
    P.comp h (-f) = -P.comp h f := map_neg (P.compL h) f

theorem neg_comp (f : Hom B C) (h : Hom A B) :
    P.comp (-f) h = -P.comp f h := map_neg (P.compR h) f
end Preadd
namespace Seed
variable {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B : O}

theorem galois (f : Hom A B) : GaloisConnection (s.map f) (s.comap f) := fun u v => s.gc f u v

theorem monotone_map (f : Hom A B) : Monotone (s.map f) := (s.galois f).monotone_l

theorem monotone_comap (f : Hom A B) : Monotone (s.comap f) := (s.galois f).monotone_u

@[simp] theorem map_bot (f : Hom A B) : s.map f ⊥ = ⊥ := (s.galois f).l_bot

@[simp] theorem comap_top (f : Hom A B) : s.comap f ⊤ = ⊤ := (s.galois f).u_top

theorem map_sup (f : Hom A B) (u v) : s.map f (u ⊔ v) = s.map f u ⊔ s.map f v :=
  (s.galois f).l_sup

@[simp] theorem map_neg (f : Hom A B) (u) : s.map (-f) u = s.map f u := by
  have a (g : Hom A B) : s.map (-g) u ≤ s.map g u := by
    simpa [s.map_zero] using s.map_sub 0 g u
  exact le_antisymm (a f) (by simpa using a (-f))

theorem map_add (f g : Hom A B) (u) : s.map (f + g) u ≤ s.map f u ⊔ s.map g u := by
  simpa using s.map_sub f (-g) u
end Seed
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.PreaddPlus.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
namespace Preadd
variable (P : Preadd O Hom)
variable {A B C D : O}

def pair (f : Hom C A) (g : Hom C B) : Hom C (P.plus A B) :=
  P.comp (P.inl A B) f + P.comp (P.inr A B) g

def copair (f : Hom A C) (g : Hom B C) : Hom (P.plus A B) C :=
  P.comp f (P.fst A B) + P.comp g (P.snd A B)

@[simp] theorem fst_pair (f : Hom C A) (g : Hom C B) :
    P.comp (P.fst A B) (P.pair f g) = f := by
  simp [pair, comp_add, ← comp_assoc]

@[simp] theorem snd_pair (f : Hom C A) (g : Hom C B) :
    P.comp (P.snd A B) (P.pair f g) = g := by
  simp [pair, comp_add, ← comp_assoc]

@[simp] theorem copair_inl (f : Hom A C) (g : Hom B C) :
    P.comp (P.copair f g) (P.inl A B) = f := by
  simp [copair, sumComp, comp_assoc]

@[simp] theorem copair_inr (f : Hom A C) (g : Hom B C) :
    P.comp (P.copair f g) (P.inr A B) = g := by
  simp [copair, sumComp, comp_assoc]

theorem pair_comp (f : Hom C A) (g : Hom C B) (h : Hom D C) :
    P.comp (P.pair f g) h = P.pair (P.comp f h) (P.comp g h) := by
  simp [pair, sumComp, comp_assoc]

theorem comp_copair (h : Hom C D) (f : Hom A C) (g : Hom B C) :
    P.comp h (P.copair f g) = P.copair (P.comp h f) (P.comp h g) := by
  simp [copair, comp_add, comp_assoc]

theorem copair_pair (f : Hom A D) (g : Hom B D) (i : Hom C A) (j : Hom C B) :
    P.comp (P.copair f g) (P.pair i j) = P.comp f i + P.comp g j := by
  simp [copair, sumComp, comp_assoc]

@[simp] theorem pair_fst_snd (A B) :
    P.pair (P.fst A B) (P.snd A B) = P.id _ := P.biprod A B

@[simp] theorem copair_inl_inr (A B) :
    P.copair (P.inl A B) (P.inr A B) = P.id _ := P.biprod A B

@[simp] theorem pair_eta (f : Hom C (P.plus A B)) :
    P.pair (P.comp (P.fst A B) f) (P.comp (P.snd A B) f) = f := by
  rw [← pair_comp, pair_fst_snd, id_comp]

@[simp] theorem copair_eta (f : Hom (P.plus A B) C) :
    P.copair (P.comp f (P.inl A B)) (P.comp f (P.inr A B)) = f := by
  rw [← comp_copair, copair_inl_inr, comp_id]

theorem pair_ext {f g : Hom C (P.plus A B)}
    (h₁ : P.comp (P.fst A B) f = P.comp (P.fst A B) g)
    (h₂ : P.comp (P.snd A B) f = P.comp (P.snd A B) g) : f = g := by
  rw [← P.pair_eta f, h₁, h₂, pair_eta]

theorem copair_ext {f g : Hom (P.plus A B) C}
    (h₁ : P.comp f (P.inl A B) = P.comp g (P.inl A B))
    (h₂ : P.comp f (P.inr A B) = P.comp g (P.inr A B)) : f = g := by
  rw [← P.copair_eta f, h₁, h₂, copair_eta]

def plusMap (f : Hom A C) (g : Hom B D) : Hom (P.plus A B) (P.plus C D) :=
  P.pair (P.comp f (P.fst A B)) (P.comp g (P.snd A B))

@[simp] theorem fst_plusMap (f : Hom A C) (g : Hom B D) :
    P.comp (P.fst C D) (P.plusMap f g) = P.comp f (P.fst A B) := P.fst_pair ..

@[simp] theorem snd_plusMap (f : Hom A C) (g : Hom B D) :
    P.comp (P.snd C D) (P.plusMap f g) = P.comp g (P.snd A B) := P.snd_pair ..

@[simp] theorem plusMap_inl (f : Hom A C) (g : Hom B D) :
    P.comp (P.plusMap f g) (P.inl A B) = P.comp (P.inl C D) f := by
  simp [plusMap, pair, sumComp, comp_assoc]

@[simp] theorem plusMap_inr (f : Hom A C) (g : Hom B D) :
    P.comp (P.plusMap f g) (P.inr A B) = P.comp (P.inr C D) g := by
  simp [plusMap, pair, sumComp, comp_assoc]

@[simp] theorem plusMap_pair (f : Hom A C) (g : Hom B D)
    {X} (i : Hom X A) (j : Hom X B) :
    P.comp (P.plusMap f g) (P.pair i j) = P.pair (P.comp f i) (P.comp g j) := by
  simp [plusMap, pair_comp, comp_assoc]

@[simp] theorem copair_plusMap {X} (i : Hom C X) (j : Hom D X) (f : Hom A C) (g : Hom B D) :
    P.comp (P.copair i j) (P.plusMap f g) = P.copair (P.comp i f) (P.comp j g) := by
  simp [copair, sumComp, comp_assoc]

@[simp] theorem plusMap_id (A B) :
    P.plusMap (P.id A) (P.id B) = P.id _ := by simp [plusMap]

theorem plusMap_comp {E F} (i : Hom C E) (j : Hom D F) (f : Hom A C) (g : Hom B D) :
    P.plusMap (P.comp i f) (P.comp j g) = P.comp (P.plusMap i j) (P.plusMap f g) := by
  simp [plusMap, pair_comp, comp_assoc]
end Preadd
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- ShaFiniteness.Flags.Interval.lean
noncomputable section

namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.ShaFiniteness

open Set Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {L : Type*} [RankLat L] {a b : L}

lemma interval_len_val (a x y : L) :
    len (x ⊓ y) - len a + (len (x ⊔ y) - len a) = len x - len a + (len y - len a) := by
  rw [sub_add_sub_comm, len_val, ← sub_add_sub_comm]

instance : ValLat (Ici a) where
  len x := len (x : L) - len a
  len_mono _ _ h := sub_le_sub (len_mono h) le_rfl
  len_val x y := interval_len_val a x y

instance : ValLat (Icc a b) where
  len x := len (x : L) - len a
  len_mono _ _ h := sub_le_sub (len_mono h) le_rfl
  len_val x y := interval_len_val a x y

lemma len_Ici (x : Ici a) : len x = len (x : L) - len a := rfl
lemma len_Icc (x : Icc a b) : len x = len (x : L) - len a := rfl

lemma gap_Ici (x y : Ici a) : gap x y = gap (x : L) y :=
  sub_sub_sub_cancel_right ..
lemma gap_Icc (x y : Icc a b) : gap x y = gap (x : L) y :=
  sub_sub_sub_cancel_right ..

instance [Fact (a ≤ b)] : RankLat (Icc a b) where
  len_bot := sub_self _
  dist_eq_d1 x y := by rw [Subtype.dist_eq, dist_eq_d1, d1, d1, gap_Icc, gap_Icc]
  strict := ⟨fun _ _ h => (sub_lt_sub_iff_right _).mpr (strictMono_len (L := L) h)⟩
  complete := isClosed_Icc.completeSpace_coe

lemma total_Icc [Fact (a ≤ b)] : total (Icc a b) = len b - len a := rfl

end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.ShaFiniteness
end

-- C03.Carpet.Defs.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

def Builder.Preadd.transport {O : Type*} {Hom : O → O → Type*}
    [∀ A B, AddCommGroup (Hom A B)] (P : Preadd O Hom)
    {A B : O} (h : A = B) : Hom A B := h ▸ P.id A

structure StudioData where
  Obj : Type 1
  [objMonoid : Monoid Obj]
  Hom : Obj → Obj → Type 1
  [homGroup : ∀ A B, AddCommGroup (Hom A B)]
instance instStudioDataobjMonoidPort (z : StudioData) : Monoid z.Obj := z.objMonoid
instance instStudioDatahomGroupPort (z : StudioData) (A B : z.Obj) : AddCommGroup (z.Hom A B) := z.homGroup A B

structure Studio extends StudioData, Builder.Preadd Obj Hom where
  zero : Obj
  tensor {A B C D} : Hom A C → Hom B D → Hom (A * B) (C * D)
  braid (A B) : Hom (A * B) (B * A)
  id_zero : id zero = 0
  tensor_id (A B) : tensor (id A) (id B) = id (A * B)
  tensor_comp {A B C D E F}
      (f : Hom C E) (g : Hom D F) (h : Hom A C) (k : Hom B D) :
    tensor (comp f h) (comp g k) = comp (tensor f g) (tensor h k)
  tensor_add {A B C D} (f : Hom A C) (g h : Hom B D) :
    tensor f (g + h) = tensor f g + tensor f h
  tensor_one {A B} (f : Hom A B) :
    comp (toPreadd.transport (mul_one B)) (tensor f (id 1)) =
      comp f (toPreadd.transport (mul_one A))
  one_tensor {A B} (f : Hom A B) :
    comp (toPreadd.transport (one_mul B)) (tensor (id 1) f) =
      comp f (toPreadd.transport (one_mul A))
  tensor_assoc {A B C D E F} (f : Hom A D) (g : Hom B E) (h : Hom C F) :
    comp (toPreadd.transport (mul_assoc D E F)) (tensor (tensor f g) h) =
      comp (tensor f (tensor g h)) (toPreadd.transport (mul_assoc A B C))
  braid_braid (A B) : comp (braid B A) (braid A B) = id (A * B)
  braid_nat {A B C D} (f : Hom A C) (g : Hom B D) :
    comp (braid C D) (tensor f g) = comp (tensor g f) (braid A B)
  braid_mul (A B C) :
    braid (A * B) C =
      comp (toPreadd.transport (mul_assoc C A B))
        (comp (tensor (braid A C) (id B))
          (comp (toPreadd.transport (mul_assoc A C B).symm)
            (comp (tensor (id A) (braid B C))
              (toPreadd.transport (mul_assoc A B C)))))
namespace Studio
variable (S : Studio) {A B C : S.Obj}

def whisker (H : S.Obj) (f : S.Hom A B) := S.tensor (S.id H) f

def IsIso (f : S.Hom A B) : Prop :=
  ∃ g, S.comp g f = S.id A ∧ S.comp f g = S.id B
end Studio
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

structure CarpetData (S : Studio) where
  Cut : S.Obj → Type 1
  [rankLat : ∀ A, RankLat (Cut A)]
instance instCarpetDatarankLatPort {S : Studio} (z : CarpetData S) (A : S.Obj) : RankLat (z.Cut A) := z.rankLat A

structure Carpet (S : Studio) extends CarpetData S, Builder.Seed S.toPreadd Cut where
  right {A} (x : Cut A) (B : S.Obj) : Cut (A * B)
  D (A) : Deg (Cut A) ℝ
  full (A) : (D A).Full
  rank_nullity {A B} (f : S.Hom A B) (x y) :
    len x - len (x ⊓ comap f y) = len (map f x) - len (map f x ⊓ y)
  rk_one : len (⊤ : Cut 1) = 1
  len_right {A} (x : Cut A) (B) : len (right x B) = len x * len (⊤ : Cut B)
  right_top (A B) : right (⊤ : Cut A) B = ⊤
  right_sup {A} (x y : Cut A) (B) : right (x ⊔ y) B = right x B ⊔ right y B
  right_one {A} (x : Cut A) : map (S.transport (mul_one A)) (right x 1) = x
  right_mul {A} (x : Cut A) (B C) :
    map (S.transport (mul_assoc A B C)) (right (right x B) C) = right x (B * C)
  right_map {A B} (f : S.Hom A B) (x) (C) :
    right (map f x) C = map (S.tensor f (S.id C)) (right x C)
  map_whisker_right_le {A B C} (x : Cut A) (g : S.Hom B C) :
    map (S.whisker A g) (right x B) ≤ right x C
namespace Carpet
variable {S : Studio} (P : Carpet S)
section
variable {A B C : S.Obj}

abbrev Reg (x : P.Cut A) := (P.D A).Reg x

abbrev deg (x : P.Cut A) := (P.D A).deg x

abbrev rk (A : S.Obj) := len (⊤ : P.Cut A)

abbrev total (A : S.Obj) := P.deg (⊤ : P.Cut A)

def graph (f : S.Hom A B) : P.Cut (S.plus A B) :=
  P.map (S.pair (S.id A) f) ⊤

def block (i : S.Hom A C) (j : S.Hom B C) (x : P.Cut A) (y : P.Cut B) :=
  P.map i x ⊔ P.map j y

def plus (x : P.Cut A) (y : P.Cut B) :=
  P.block (S.inl A B) (S.inr A B) x y

def left (A : S.Obj) (y : P.Cut B) := P.map (S.braid B A) (P.right y A)

def box (x : P.Cut A) (y : P.Cut B) := P.right x B ⊓ P.left A y

def elbow (x x' : P.Cut A) (y y' : P.Cut B) :=
  P.box x y' ⊔ P.box x' y

def prediction (x : P.Cut A) (y : P.Cut B) :=
  P.deg x * len y + len x * P.deg y

structure Split (i : S.Hom A C) (j : S.Hom B C) : Prop where
  reg (x y) : P.Reg (P.block i j x y) ↔ P.Reg x ∧ P.Reg y
  deg {x : P.Cut A} {y : P.Cut B} : P.Reg x → P.Reg y →
    P.deg (P.block i j x y) = P.deg x + P.deg y

structure Move (f : S.Hom A B) (k : ℝ) : Prop where
  reg (x) : P.Reg (P.map f x) ↔ P.Reg x
  lip {x y : P.Cut A} : P.Reg x → P.Reg y →
    |(P.deg (P.map f x) - P.deg x) - (P.deg (P.map f y) - P.deg y)| ≤ k * dist x y

structure Glide (f : S.Hom A B) (k : ℝ) : Prop where
  iso : S.IsIso f
  nonneg : 0 ≤ k
  move_whisker (H) : P.Move (S.whisker H f) k

structure Neutral (A : S.Obj) : Prop where
  total : P.total A = 0
  nonpos {x : P.Cut A} : P.Reg x → P.deg x ≤ 0
end

structure Sym : Prop where
  split_ctx (H A B) :
    P.Split (S.whisker H (S.inl A B)) (S.whisker H (S.inr A B))
  braid_ctx (H A B) : P.Move (S.whisker H (S.braid A B)) 0

structure Pure : Prop where
  len_box {A B} (x : P.Cut A) (y : P.Cut B) :
    len (P.box x y) = len x * len y

structure Grid : Prop where
  reg_box {A B} {x : P.Cut A} {y : P.Cut B} :
    P.Reg x → P.Reg y → P.Reg (P.box x y)
  deg_box {A B} {x : P.Cut A} {y : P.Cut B} :
    P.Reg x → P.Reg y → P.deg (P.box x y) = P.prediction x y
  deg_cylinders {A B} {x : P.Cut A} {y : P.Cut B} :
    P.Reg x → P.Reg y →
    P.deg (P.right x B ⊔ P.left A y) =
      P.deg (P.right x B) + P.deg (P.left A y) - P.deg (P.box x y)

structure Input (N : S.Obj → Prop) : Prop extends P.Sym, P.Pure, P.Grid where
  reg_graph {A B} (f : S.Hom A B) : P.Reg (P.graph f)
  dense (A) : Dense {x : P.Cut A | P.Reg x}
  one : N 1
  mul {A B} : N A → N B → N (A * B)
  neutral {A} : N A → P.Neutral A
  vary (A) : ∃ B, N B ∧ ∃ (f : S.Hom A B) (k : ℝ), P.Glide f k

abbrev slopes {A} (x y : P.Cut A) : SLaw := ((P.D A).interval x y).slope

structure Upper : Prop where
  convol {A B} {x x' : P.Cut A} {y y' : P.Cut B} :
    P.Reg x → P.Reg x' → x ≤ x' → P.Reg y → P.Reg y' → y ≤ y' →
    (P.slopes (P.elbow x x' y y') (P.box x' y')).CallLE
      (P.slopes x x' * P.slopes y y')

structure Emb (Q : Carpet S) where
  cut {A} : P.Cut A → Q.Cut A
  top (A) : cut (⊤ : P.Cut A) = ⊤
  sup {A} (x y : P.Cut A) : cut (x ⊔ y) = cut x ⊔ cut y
  len_cut {A} (x : P.Cut A) : len (cut x) = len x
  map {A B} (f : S.Hom A B) (x) : cut (P.map f x) = Q.map f (cut x)
  right {A} (x : P.Cut A) (B) : cut (P.right x B) = Q.right (cut x) B
variable {P}

structure Emb.Better {Q : Carpet S} (e : P.Emb Q) : Prop where
  total (A) : Q.total A = P.total A
  reg {A} {x : P.Cut A} : P.Reg x → Q.Reg (e.cut x)
  deg {A} {x : P.Cut A} : P.Reg x → P.deg x ≤ Q.deg (e.cut x)
  glide {A B} {f : S.Hom A B} {k} : P.Glide f k → Q.Glide f k
  diff {A B} {f : S.Hom A B} {k} : P.Glide f k → ∀ ⦃x : P.Cut A⦄, P.Reg x →
    Q.deg (e.cut (P.map f x)) - Q.deg (e.cut x) =
      P.deg (P.map f x) - P.deg x

class Theory : Prop where
  extend {S : Studio} {P : Carpet S} {N} : P.Input N →
    ∃ Q : Carpet S, Q.Input N ∧ Q.Upper ∧ ∃ e : P.Emb Q, e.Better
end Carpet
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- Hub.Expr.Defs.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
open Sheet
variable {I J : Type 1}

inductive Term (I : Type 1)
  | atom (i : I)
  | zero
  | one
  | plus (x y : Term I)
  | mul (x y : Term I)
variable {α : Type 1} [Zero α] [HasPlus α] [Monoid α]

def Term.eval (g : I → α) : Term I → α
  | .atom i => g i
  | .zero => 0
  | .one => 1
  | .plus x y => (Sheet.HasPlus.plus (x.eval g) (y.eval g))
  | .mul x y => x.eval g * y.eval g

def Term.eqv (I : Type 1) : Setoid (Term I) where
  r x y := ∀ {D : Type 1} [Zero D] [HasPlus D] [Monoid D] (g : I → D), x.eval g = y.eval g
  iseqv := by
    constructor
    · intros; rfl
    · intro x y h _ _ _ _ g; exact (h g).symm
    · intro x y z h k _ _ _ _ g; exact (h g).trans (k g)

def Expr (I : Type 1) := Quotient (Term.eqv I)

def Term.code : Term I → Expr I := Quotient.mk _
namespace Expr

def eval (g : I → α) : Expr I → α :=
  Quotient.lift (Term.eval g) (fun _ _ h => h g)

lemma ext {x y : Expr I}
    (h : ∀ {D : Type 1} [Zero D] [HasPlus D] [Monoid D] (g : I → D), x.eval g = y.eval g) :
    x = y := by
  induction x, y using Quotient.inductionOn₂
  exact Quotient.sound h

def atom (i : I) : Expr I := (Term.atom i).code

instance : Zero (Expr I) := ⟨Term.zero.code⟩

instance : One (Expr I) := ⟨Term.one.code⟩

instance : HasPlus (Expr I) :=
  ⟨Quotient.map₂ Term.plus (by
    intro x y h z w k _ _ _ _ g
    simp [Term.eval, h g, k g])⟩

instance : Mul (Expr I) :=
  ⟨Quotient.map₂ Term.mul (by
    intro x y h z w k _ _ _ _ g
    simp [Term.eval, h g, k g])⟩

@[simp] lemma eval_atom (g : I → α) (i : I) : (atom i).eval g = g i := rfl

@[simp] lemma eval_zero (g : I → α) : eval g 0 = 0 := rfl

@[simp] lemma eval_one (g : I → α) : eval g 1 = 1 := rfl

@[simp] lemma eval_plus (g : I → α) (x y : Expr I) :
    eval g ((Sheet.HasPlus.plus x y)) = (Sheet.HasPlus.plus (eval g x) (eval g y)) := by
  induction x, y using Quotient.inductionOn₂; rfl

@[simp] lemma eval_mul (g : I → α) (x y : Expr I) :
    eval g (x * y) = eval g x * eval g y := by
  induction x, y using Quotient.inductionOn₂; rfl

instance : Monoid (Expr I) where
  one_mul x := by apply ext; intros; simp
  mul_one x := by apply ext; intros; simp
  mul_assoc x y z := by apply ext; intros; simp [mul_assoc]

lemma induction
    {motive : Expr I → Prop}
    (atom : ∀ i, motive (.atom i))
    (zero : motive 0)
    (one : motive 1)
    (plus : ∀ x y, motive x → motive y → motive ((Sheet.HasPlus.plus x y)))
    (mul : ∀ x y, motive x → motive y → motive (x * y))
    (x : Expr I) : motive x := by
  induction x using Quotient.inductionOn with | _ x =>
  induction x with
  | atom i => exact atom i
  | zero => exact zero
  | one => exact one
  | plus x y h k => exact plus _ _ h k
  | mul x y h k => exact mul _ _ h k

@[simp] lemma eval_eval (f : I → Expr J) (g : J → α) (x : Expr I) :
    eval g (eval f x) = eval (fun i => eval g (f i)) x := by
  induction x using Expr.induction <;> simp [*]

@[simp] lemma eval_self (x : Expr I) : eval atom x = x := by
  induction x using Expr.induction <;> simp [*]
end Expr

inductive Wire (I : Type 1)
  | id (x : Expr I)
  | zero (x y : Expr I)
  | fst (x y : Expr I)
  | snd (x y : Expr I)
  | inl (x y : Expr I)
  | inr (x y : Expr I)
  | add (f g : Wire I)
  | neg (f : Wire I)
  | comp (g f : Wire I)
  | mul (f g : Wire I)
  | swap (x y : Expr I)
namespace Wire

def src : Wire I → Expr I
  | .id x => x
  | .zero x _ => x
  | .fst x y => (Sheet.HasPlus.plus x y)
  | .snd x y => (Sheet.HasPlus.plus x y)
  | .inl x _ => x
  | .inr _ y => y
  | .add f _ => f.src
  | .neg f => f.src
  | .comp _ g => g.src
  | .mul f g => f.src * g.src
  | .swap x y => x * y

def tgt : Wire I → Expr I
  | .id x => x
  | .zero _ y => y
  | .fst x _ => x
  | .snd _ y => y
  | .inl x y => (Sheet.HasPlus.plus x y)
  | .inr x y => (Sheet.HasPlus.plus x y)
  | .add f _ => f.tgt
  | .neg f => f.tgt
  | .comp f _ => f.tgt
  | .mul f g => f.tgt * g.tgt
  | .swap x y => y * x

def Valid : Wire I → Prop
  | .add f g => f.Valid ∧ g.Valid ∧ f.src = g.src ∧ f.tgt = g.tgt
  | .neg f => f.Valid
  | .comp f g => f.Valid ∧ g.Valid ∧ g.tgt = f.src
  | .mul f g => f.Valid ∧ g.Valid
  | .id _ | .zero .. | .fst .. | .snd .. | .inl .. | .inr .. | .swap .. => True

noncomputable def eval {C : Sheet} [C.Tensor] (a : I → C.Ob) : Wire I → C.Arr
  | .id x => (x.eval a).id
  | .zero x y => (x.eval a).zero (y.eval a)
  | .fst x y => (x.eval a).fst (y.eval a)
  | .snd x y => (x.eval a).snd (y.eval a)
  | .inl x y => (x.eval a).inl (y.eval a)
  | .inr x y => (x.eval a).inr (y.eval a)
  | .add f g => f.eval a + g.eval a
  | .neg f => -f.eval a
  | .comp f g => (Sheet.Arr.comp (f.eval a) (g.eval a))
  | .mul f g => f.eval a * g.eval a
  | .swap x y => (x.eval a).swap (y.eval a)
end Wire
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
end
end
