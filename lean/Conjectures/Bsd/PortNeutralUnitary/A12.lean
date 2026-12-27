import Conjectures.Bsd.PortNeutralUnitary.A11

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Slice.Map.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {D : Sheet} (F : C.Map D)
namespace Map

theorem sliceDom_iff : F.SliceDom s ↔ F.Dom s.host ∧ F.Dom s.mid ∧ F.Dom s.obj := by
  constructor <;> exact fun ⟨a,b,c⟩ => ⟨a,b,c⟩

@[simp] theorem sliceDom [F.Total] (s : C.Slice) : F.SliceDom s := by exact (sliceDom_iff F).mpr ⟨dom_all F s.host, ⟨dom_all F s.mid, dom_all F s.obj⟩⟩

theorem slice_whole (h : F.Dom X) : F.slice X.whole = (F.ob X).whole := by
  unfold Ob.whole slice
  simp only [F.arr_id h]

theorem over_slice_of_valid (h : s.Over t f g) (ds : F.SliceDom s) (dt : F.SliceDom t)
    (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) :
    (F.slice s).Over (F.slice t) (F.arr f) (F.arr g) := by
  have ha := h.arr
  have hb := h.obj
  obtain ⟨r,hr,a,b⟩ := h.sq
  refine ⟨vs, vt, by exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (Arr.on_iff.mp ha).left)) (Eq.symm (host_slice F s)), Eq.trans (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (Arr.on_iff.mp ha).right)) (Eq.symm (host_slice F t))⟩, by exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (F.src_arr g) (congrArg (fun x => F.5 x) (Arr.on_iff.mp hb).left)) (Eq.symm (obj_slice F s)), Eq.trans (Eq.trans (F.tgt_arr g) (congrArg (fun x => F.5 x) (Arr.on_iff.mp hb).right)) (Eq.symm (obj_slice F t))⟩, F.arr r, by exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (F.src_arr r) (congrArg (fun x => F.5 x) (Arr.on_iff.mp hr).left)) (Eq.symm (mid_slice F s)), Eq.trans (Eq.trans (F.tgt_arr r) (congrArg (fun x => F.5 x) (Arr.on_iff.mp hr).right)) (Eq.symm (mid_slice F t))⟩, ?_,?_⟩
  · (focus (rewrite [i_slice,i_slice,← arr_comp,a,arr_comp]; rotate_left; exact Eq.trans (Arr.on_iff.mp hr).right (Eq.symm (Slice.Valid.src_i (Slice.over_iff.mp h).left.right)); exact Eq.mpr (congrArg (fun x => F.1 x) (Arr.on_iff.mp hr).left) ((sliceDom_iff F).mp ds).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Arr.on_iff.mp hr).right) ((sliceDom_iff F).mp dt).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_i (Slice.over_iff.mp h).left.right)) ((sliceDom_iff F).mp dt).left; exact Eq.trans (Slice.Valid.tgt_i (Slice.over_iff.mp h).left.left) (Eq.symm (Arr.on_iff.mp ha).left); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_i (Slice.over_iff.mp h).left.left)) ((sliceDom_iff F).mp ds).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_i (Slice.over_iff.mp h).left.left)) ((sliceDom_iff F).mp ds).left; exact Eq.mpr (congrArg (fun x => F.1 x) (Arr.on_iff.mp ha).right) ((sliceDom_iff F).mp dt).left; try with_reducible rfl))
  · (focus (rewrite [p_slice,p_slice,← arr_comp,b,arr_comp]; rotate_left; exact Eq.trans (Arr.on_iff.mp hr).right (Eq.symm (Slice.Valid.src_p (Slice.over_iff.mp h).left.right)); exact Eq.mpr (congrArg (fun x => F.1 x) (Arr.on_iff.mp hr).left) ((sliceDom_iff F).mp ds).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Arr.on_iff.mp hr).right) ((sliceDom_iff F).mp dt).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_p (Slice.over_iff.mp h).left.right)) ((sliceDom_iff F).mp dt).right.right; exact Eq.trans (Slice.Valid.tgt_p (Slice.over_iff.mp h).left.left) (Eq.symm (Arr.on_iff.mp hb).left); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_p (Slice.over_iff.mp h).left.left)) ((sliceDom_iff F).mp ds).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_p (Slice.over_iff.mp h).left.left)) ((sliceDom_iff F).mp ds).right.right; exact Eq.mpr (congrArg (fun x => F.1 x) (Arr.on_iff.mp hb).right) ((sliceDom_iff F).mp dt).right.right; try with_reducible rfl))

theorem same_slice_of_valid (h : s.Same t) (ds : F.SliceDom s) (dt : F.SliceDom t)
    (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) :
    (F.slice s).Same (F.slice t) := by
  have a := F.over_slice_of_valid h.passesOver ds dt vs vt
  have b := F.over_slice_of_valid h.symm.passesOver dt ds vt vs
  rw [F.arr_id ds.host,F.arr_id ds.obj] at a
  rw [F.arr_id dt.host,F.arr_id dt.obj] at b
  exact a.same (le_antisymm a.hi b.hi)

theorem subFlat_slice_of_valid (h : s.SubFlat t u)
    (ds : F.SliceDom s) (dt : F.SliceDom t) (du : F.SliceDom u)
    (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) (vu : (F.slice u).Valid) :
    (F.slice s).SubFlat (F.slice t) (F.slice u) := by
  obtain ⟨g,l,r⟩ := h.witness
  have d : F.SliceDom u.mid.whole := ⟨du.mid,du.mid,du.mid⟩
  have v : (F.slice u.mid.whole).Valid := by rw [slice_whole F du.mid]; exact Ob.valid_whole (F.ob u.mid)
  have a := F.over_slice_of_valid l d ds v vs
  have b := F.over_slice_of_valid r d dt v vt
  rw [slice_whole F du.mid] at a b
  exact Slice.SubFlat.of_witness vu a b
section
variable [F.MidExact]

theorem valid_slice (h : s.Valid) (d : F.SliceDom s) : (F.slice s).Valid :=
  ⟨F.arr_on h.i,F.arr_on h.p,F.mono_arr h.mono (by exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_i h)) ((sliceDom_iff F).mp d).right.left) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_i h)) ((sliceDom_iff F).mp d).left),
    F.epi_arr h.epi (by exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_p h)) ((sliceDom_iff F).mp d).right.left) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_p h)) ((sliceDom_iff F).mp d).right.right)⟩

theorem over_slice (h : s.Over t f g) (ds : F.SliceDom s) (dt : F.SliceDom t) :
    (F.slice s).Over (F.slice t) (F.arr f) (F.arr g) :=
  F.over_slice_of_valid h ds dt (by exact valid_slice F (Slice.over_iff.mp h).left.left ((sliceDom_iff F).mpr ⟨((sliceDom_iff F).mp ds).left, ⟨((sliceDom_iff F).mp ds).right.left, ((sliceDom_iff F).mp ds).right.right⟩⟩)) (by exact valid_slice F (Slice.over_iff.mp h).left.right ((sliceDom_iff F).mpr ⟨((sliceDom_iff F).mp dt).left, ⟨((sliceDom_iff F).mp dt).right.left, ((sliceDom_iff F).mp dt).right.right⟩⟩))

theorem same_slice (h : s.Same t) (ds : F.SliceDom s) (dt : F.SliceDom t) :
    (F.slice s).Same (F.slice t) :=
  F.same_slice_of_valid h ds dt (F.valid_slice h.src ds) (F.valid_slice h.tgt dt)
end
section
variable [F.PP]

theorem cut_pull (h : s.Valid) (d : F.SliceDom s) (hu : U ≤ s.obj.full) :
    F.cut (s.pull U) = (F.slice s).pull (F.cut U) := by
  (focus (rewrite [Slice.pull,Slice.pull,i_slice,p_slice,cut_map,cut_comap]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_p h)) ((sliceDom_iff F).mp d).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_p h)) ((sliceDom_iff F).mp d).right.right; exact le_trans hu (Eq.mpr (congrArg (fun x => s.obj.full ≤ x.full) (Slice.Valid.tgt_p h)) (le_refl s.obj.full)); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_i h)) ((sliceDom_iff F).mp d).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_i h)) ((sliceDom_iff F).mp d).left; exact le_trans (Arr.comap_le_full s.p U) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ s.i.src.full) (Slice.Valid.src_p h)) (congrArg (fun x => s.mid.full ≤ x.full) (Slice.Valid.src_i h))) (le_refl s.mid.full)); try with_reducible rfl))

theorem cut_push (h : s.Valid) (d : F.SliceDom s) (hu : U ≤ s.host.full) :
    F.cut (s.push U) = (F.slice s).push (F.cut U) := by
  (focus (rewrite [Slice.push,Slice.push,i_slice,p_slice,cut_map,cut_comap]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_i h)) ((sliceDom_iff F).mp d).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_i h)) ((sliceDom_iff F).mp d).left; exact le_trans hu (Eq.mpr (congrArg (fun x => s.host.full ≤ x.full) (Slice.Valid.tgt_i h)) (le_refl s.host.full)); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_p h)) ((sliceDom_iff F).mp d).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_p h)) ((sliceDom_iff F).mp d).right.right; exact le_trans (Arr.comap_le_full s.i U) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ s.p.src.full) (Slice.Valid.src_i h)) (congrArg (fun x => s.mid.full ≤ x.full) (Slice.Valid.src_p h))) (le_refl s.mid.full)); try with_reducible rfl))

theorem cut_hi (h : s.Valid) (d : F.SliceDom s) : F.cut s.hi = (F.slice s).hi := by
  (focus (rewrite [Slice.hi,Slice.hi,i_slice,cut_im]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_i h)) ((sliceDom_iff F).mp d).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_i h)) ((sliceDom_iff F).mp d).left; try with_reducible rfl))

theorem cut_lo (h : s.Valid) (d : F.SliceDom s) : F.cut s.lo = (F.slice s).lo := by
  rw [Slice.lo,F.cut_pull h d bot_le,cut_bot,Slice.pull_bot]

theorem flatten_slice (h : s.Flatten t u)
    (ds : F.SliceDom s) (dt : F.SliceDom t) (du : F.SliceDom u) :
    (F.slice s).Flatten (F.slice t) (F.slice u) := by
  apply (F.subFlat_slice_of_valid h.sub ds dt du (F.valid_slice h.fst ds)
    (F.valid_slice h.snd dt) (F.valid_slice h.tot du)).flat
  rw [← F.cut_hi h.snd dt, ← F.cut_hi h.tot du,h.hi,F.cut_pull h.fst ds]
  rw [h.mid]; exact h.snd.hi_le
end
end Map
namespace Slice
variable [F.Total]

theorem Valid.map [F.MidExact] (h : s.Valid) : (F.slice s).Valid := by exact Map.valid_slice F h ((Map.sliceDom_iff F).mpr ⟨Map.dom_all F s.host, ⟨Map.dom_all F s.mid, Map.dom_all F s.obj⟩⟩)

theorem Over.map [F.MidExact] (h : Over s t f g) :
    Over (F.slice s) (F.slice t) (F.arr f) (F.arr g) :=
  F.over_slice h (by exact (Map.sliceDom_iff F).mpr ⟨Map.dom_all F s.host, ⟨Map.dom_all F s.mid, Map.dom_all F s.obj⟩⟩) (by exact (Map.sliceDom_iff F).mpr ⟨Map.dom_all F t.host, ⟨Map.dom_all F t.mid, Map.dom_all F t.obj⟩⟩)

theorem Span.map [F.MidExact] (h : Span s t f) :
    Span (F.slice s) (F.slice t) (F.arr f) :=
  (h.passesOver.map F).span

theorem Same.map [F.MidExact] (h : Same s t) : Same (F.slice s) (F.slice t) :=
  F.same_slice h (by exact (Map.sliceDom_iff F).mpr ⟨Map.dom_all F s.host, ⟨Map.dom_all F s.mid, Map.dom_all F s.obj⟩⟩) (by exact (Map.sliceDom_iff F).mpr ⟨Map.dom_all F t.host, ⟨Map.dom_all F t.mid, Map.dom_all F t.obj⟩⟩)
variable [F.PP]

theorem Flatten.map (h : Flatten s t u) : Flatten (F.slice s) (F.slice t) (F.slice u) :=
  F.flatten_slice h (by exact (Map.sliceDom_iff F).mpr ⟨Map.dom_all F s.host, ⟨Map.dom_all F s.mid, Map.dom_all F s.obj⟩⟩) (by exact (Map.sliceDom_iff F).mpr ⟨Map.dom_all F t.host, ⟨Map.dom_all F t.mid, Map.dom_all F t.obj⟩⟩) (by exact (Map.sliceDom_iff F).mpr ⟨Map.dom_all F u.host, ⟨Map.dom_all F u.mid, Map.dom_all F u.obj⟩⟩)

theorem Valid.pull_map (h : s.Valid) (hu : U ≤ s.obj.full) :
    (F.slice s).pull (F.cut U) = F.cut (s.pull U) :=
  (F.cut_pull h (by exact (Map.sliceDom_iff F).mpr ⟨Map.dom_all F s.host, ⟨Map.dom_all F s.mid, Map.dom_all F s.obj⟩⟩) hu).symm

theorem Valid.push_map (h : s.Valid) (hu : U ≤ s.host.full) :
    (F.slice s).push (F.cut U) = F.cut (s.push U) :=
  (F.cut_push h (by exact (Map.sliceDom_iff F).mpr ⟨Map.dom_all F s.host, ⟨Map.dom_all F s.mid, Map.dom_all F s.obj⟩⟩) hu).symm

theorem Valid.hi_map (h : s.Valid) : (F.slice s).hi = F.cut s.hi := (F.cut_hi h (by exact (Map.sliceDom_iff F).mpr ⟨Map.dom_all F s.host, ⟨Map.dom_all F s.mid, Map.dom_all F s.obj⟩⟩)).symm

theorem Valid.lo_map (h : s.Valid) : (F.slice s).lo = F.cut s.lo := (F.cut_lo h (by exact (Map.sliceDom_iff F).mpr ⟨Map.dom_all F s.host, ⟨Map.dom_all F s.mid, Map.dom_all F s.obj⟩⟩)).symm
end Slice
namespace Map
open Slice

theorem slice_plus [F.StrictAdd] (hs : s.Valid) (ht : t.Valid)
    (ds : F.SliceDom s) (dt : F.SliceDom t) :
    F.slice ((Sheet.HasPlus.plus s t)) = (Sheet.HasPlus.plus (F.slice s) (F.slice t)) := by
  refine Slice.ext (F.ob_plus ds.host dt.host) (F.ob_plus ds.mid dt.mid)
    (F.ob_plus ds.obj dt.obj) ?_ ?_
  · (focus (rewrite [i_slice,i_plus,i_plus,i_slice,i_slice,arr_plusP]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_i hs)) ((sliceDom_iff F).mp ds).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_i hs)) ((sliceDom_iff F).mp ds).left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_i ht)) ((sliceDom_iff F).mp dt).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_i ht)) ((sliceDom_iff F).mp dt).left; try with_reducible rfl))
  · (focus (rewrite [p_slice,p_plus,p_plus,p_slice,p_slice,arr_plusP]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_p hs)) ((sliceDom_iff F).mp ds).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_p hs)) ((sliceDom_iff F).mp ds).right.right; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_p ht)) ((sliceDom_iff F).mp dt).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_p ht)) ((sliceDom_iff F).mp dt).right.right; try with_reducible rfl))

theorem over_addator (hs : s.Valid) (ht : t.Valid)
    (ds : F.SliceDom s) (dt : F.SliceDom t)
    (vst : (F.slice ((Sheet.HasPlus.plus s t))).Valid) (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) :
    Over (F.slice ((Sheet.HasPlus.plus s t))) ((Sheet.HasPlus.plus (F.slice s) (F.slice t)))
      (F.addator s.host t.host) (F.addator s.obj t.obj) := by
  refine ⟨vst, vs.plus vt, by exact Arr.on_iff.mpr ⟨Eq.trans (src_addator F s.host t.host) (Eq.symm (Eq.trans (host_slice F (HasPlus.plus s t)) (congrArg (fun x => F.5 x) (host_plus s t)))), Eq.trans (tgt_addator F s.host t.host) (Eq.symm (Eq.trans (host_plus (slice F s) (slice F t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (slice F t).host) (host_slice F s)) (congrArg (fun x => HasPlus.plus (F.ob s.host) x) (host_slice F t)))))⟩, by exact Arr.on_iff.mpr ⟨Eq.trans (src_addator F s.obj t.obj) (Eq.symm (Eq.trans (obj_slice F (HasPlus.plus s t)) (congrArg (fun x => F.5 x) (obj_plusP s t)))), Eq.trans (tgt_addator F s.obj t.obj) (Eq.symm (Eq.trans (obj_plusP (slice F s) (slice F t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (slice F t).obj) (obj_slice F s)) (congrArg (fun x => HasPlus.plus (F.ob s.obj) x) (obj_slice F t)))))⟩, F.addator s.mid t.mid, by exact Arr.on_iff.mpr ⟨Eq.trans (src_addator F s.mid t.mid) (Eq.symm (Eq.trans (mid_slice F (HasPlus.plus s t)) (congrArg (fun x => F.5 x) (mid_plus s t)))), Eq.trans (tgt_addator F s.mid t.mid) (Eq.symm (Eq.trans (mid_plus (slice F s) (slice F t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (slice F t).mid) (mid_slice F s)) (congrArg (fun x => HasPlus.plus (F.ob s.mid) x) (mid_slice F t)))))⟩, ?_,?_⟩
  · (focus (rewrite [i_slice,i_plus,i_plus,i_slice,i_slice,
      ← hs.i.tgt,← ht.i.tgt, addator_plus,hs.i.src,ht.i.src]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_i hs)) ((sliceDom_iff F).mp ds).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_i hs)) ((sliceDom_iff F).mp ds).left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_i ht)) ((sliceDom_iff F).mp dt).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_i ht)) ((sliceDom_iff F).mp dt).left; try with_reducible rfl))
  · (focus (rewrite [p_slice,p_plus,p_plus,p_slice,p_slice,
      ← hs.p.tgt,← ht.p.tgt, addator_plus,hs.p.src,ht.p.src]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_p hs)) ((sliceDom_iff F).mp ds).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_p hs)) ((sliceDom_iff F).mp ds).right.right; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_p ht)) ((sliceDom_iff F).mp dt).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_p ht)) ((sliceDom_iff F).mp dt).right.right; try with_reducible rfl))
section
variable [F.Total] [F.PP] [C.Ab] [D.Ab]

theorem slice_subSlice [F.StrictSub] (hu : U ≤ X.full) :
    F.slice (X.subSlice U) = (F.ob X).subSlice (F.cut U) := by
  have e := StrictSub.incl (F := F) X U (by exact dom_all F X) (by exact dom_sub F (dom_all F X) U) hu
  have es := congrArg Arr.src e
  rw [src_arr,Ob.src_incl,Ob.src_incl] at es
  refine Slice.ext rfl es es e ?_
  (focus (rewrite [p_slice,Ob.p_subSlice,Ob.p_subSlice,arr_id,es]; rotate_left; exact dom_sub F (dom_all F X) U; try with_reducible rfl))

theorem slice_quotSlice [F.StrictQuot] (hu : U ≤ X.full) :
    F.slice (X.quotSlice U) = (F.ob X).quotSlice (F.cut U) := by
  have e := StrictQuot.proj (F := F) X U (by exact dom_all F X) (by exact dom_quot F (dom_all F X) U) hu
  have et := congrArg Arr.tgt e
  rw [tgt_arr,Ob.tgt_proj,Ob.tgt_proj] at et
  exact Slice.ext rfl rfl et (F.arr_id (by exact dom_all F X)) e

theorem slice_slice [F.StrictSub] [F.StrictQuot] (hu : U ≤ X.full) (hv : V ≤ X.full) :
    F.slice (X.slice U V) = (F.ob X).slice (F.cut U) (F.cut V) := by
  have e := StrictSub.incl (F := F) X V (by exact dom_all F X) (by exact dom_sub F (dom_all F X) V) hv
  have es := congrArg Arr.src e
  rw [src_arr,Ob.src_incl,Ob.src_incl] at es
  have e' : F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) := by
    (focus (rewrite [Ob.cls, StrictQuot.proj, es, cut_comap, e]; rotate_left; exact dom_all F (X.incl V).src; exact dom_all F (X.incl V).tgt; exact le_trans hu (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (Ob.tgt_incl X V)) (le_refl X.full)); exact dom_sub F (dom_all F X) V; exact dom_quot F (dom_sub F (dom_all F X) V) ((X.incl V).comap U); exact le_trans (Arr.comap_le_full (X.incl V) U) (Eq.mpr (congrArg (fun x => x.full ≤ (X.sub V).full) (Ob.src_incl X V)) (le_refl (X.sub V).full)); try with_reducible rfl))
    rfl
  have et := congrArg Arr.tgt e'
  rw [tgt_arr,Ob.tgt_cls,Ob.tgt_cls] at et
  exact Slice.ext rfl es et e e'
end
end Map
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C03.Slice.Basic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Reg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Slice Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} {s t u : W.C.Slice} {A : W.C.Ob}
  {U : W.C.Cut} {X Y : W.G.Cut}
namespace Sat
variable (h : W.Sat s)
include h

theorem mid : W.Bundle s.mid := h.host.of_mono h.valid.i h.valid.mono

theorem im_i : W.Saturated s.host s.i.im := h.hi

theorem ker_p : W.Saturated s.mid s.p.ker :=
  h.obj.saturated_ker h.valid.p

theorem lo : W.Saturated s.host s.lo := by
  rw [lo_eq]
  exact h.ker_p.map_of_mono h.valid.i h.valid.mono h.im_i

theorem pull (hu : W.Saturated s.obj U) : W.Saturated s.host (s.pull U) :=
  (hu.comap h.valid.p).map_of_mono h.valid.i h.valid.mono h.im_i

theorem push (hu : W.Saturated s.host U) (hl : s.lo ≤ U) :
    W.Saturated s.obj (s.push U) :=
  (hu.comap h.valid.i).map_of_epi h.valid.p h.valid.epi
    (by rw [← h.valid.comap_lo]; exact s.i.comap_mono hl)

theorem pull_iff (hle : U ≤ s.obj.full) :
    W.Saturated s.host (s.pull U) ↔ W.Saturated s.obj U :=
  ⟨fun hu => h.valid.push_pull hle ▸ h.push hu (s.lo_le_pull U), h.pull⟩

omit h in
theorem of_endpoints (v : s.Valid) (a : W.Bundle s.host)
    (l : W.Saturated s.host s.lo) (u : W.Saturated s.host s.hi) : W.Sat s :=
  ⟨v, a, (W.saturated_ker v.p v.epi).mp
    (by rw [← v.comap_lo]; exact l.comap v.i), u⟩

theorem eta : (W.η.slice s).Valid := h.valid.map W.η

theorem eta_lo : W.η.cut s.lo = (W.η.slice s).lo := (h.valid.lo_map W.η).symm

theorem eta_hi : W.η.cut s.hi = (W.η.slice s).hi := (h.valid.hi_map W.η).symm

theorem reg_lo : W.Reg s.host (W.η.slice s).lo :=
  h.host.reg_of_eq h.lo.le h.eta_lo

theorem reg_hi : W.Reg s.host (W.η.slice s).hi :=
  h.host.reg_of_eq h.hi.le h.eta_hi

theorem sat_lo : W.sat s.host (W.η.slice s).lo = s.lo := h.lo.sat_eq h.eta_lo

theorem sat_hi : W.sat s.host (W.η.slice s).hi = s.hi := h.hi.sat_eq h.eta_hi

theorem deg_lo : W.deg s.host (W.η.slice s).lo = W.charge s.lo := h.lo.deg_eq h.eta_lo

theorem deg_hi : W.deg s.host (W.η.slice s).hi = W.charge s.hi := h.hi.deg_eq h.eta_hi

theorem eta_pull_sat (x : W.Reg s.obj X) :
    W.η.cut (s.pull (W.sat s.obj X)) = (W.η.slice s).pull X := by
  rw [← h.valid.pull_map W.η x.sat_le, x.eta_sat]

theorem eta_push_sat (x : W.Reg s.host X) :
    W.η.cut (s.push (W.sat s.host X)) = (W.η.slice s).push X := by
  rw [← h.valid.push_map W.η x.sat_le, x.eta_sat]

theorem reg_pull (x : W.Reg s.obj X) : W.Reg s.host ((W.η.slice s).pull X) :=
  h.host.reg_of_eq (h.valid.pull_le _) (h.eta_pull_sat x)

theorem reg_push (x : W.Reg s.host X) : W.Reg s.obj ((W.η.slice s).push X) :=
  h.obj.reg_of_eq (h.valid.push_le _) (h.eta_push_sat x)

theorem reg_pull_iff (x : X ≤ (W.η.ob s.obj).full) :
    W.Reg s.host ((W.η.slice s).pull X) ↔ W.Reg s.obj X :=
  ⟨fun hr => h.eta.push_pull x ▸ h.reg_push hr, h.reg_pull⟩

theorem reg_push_iff (l : (W.η.slice s).lo ≤ X) (u : X ≤ (W.η.slice s).hi) :
    W.Reg s.obj ((W.η.slice s).push X) ↔ W.Reg s.host X :=
  ⟨fun hr => h.eta.pull_push l u ▸ h.reg_pull hr, h.reg_push⟩

theorem sat_pull (x : W.Reg s.obj X) :
    W.sat s.host ((W.η.slice s).pull X) = s.pull (W.sat s.obj X) :=
  (h.pull x.saturated).sat_eq (h.eta_pull_sat x)

theorem sat_push (x : W.Reg s.host X) (l : (W.η.slice s).lo ≤ X) :
    W.sat s.obj ((W.η.slice s).push X) = s.push (W.sat s.host X) :=
  (h.push x.saturated (by rw [← h.sat_lo]; exact h.reg_lo.sat_mono x l)).sat_eq
    (h.eta_push_sat x)

theorem deg_pull (x : W.Reg s.obj X) :
    W.deg s.host ((W.η.slice s).pull X) =
      W.deg s.obj X + W.deg s.host (W.η.slice s).lo := by
  rw [h.deg_lo, deg, h.sat_pull x]
  exact h.valid.charge_pull W.charge x.sat_le

theorem deg_push' (x : W.Reg s.host X) :
    W.deg s.obj ((W.η.slice s).push X) =
      W.deg s.host (X ⊓ (W.η.slice s).hi ⊔ (W.η.slice s).lo) -
        W.deg s.host (W.η.slice s).lo := by
  rw [← h.eta.pull_push', h.deg_pull (h.reg_push x), add_sub_cancel_right]

theorem deg_push (x : W.Reg s.host X) (l : (W.η.slice s).lo ≤ X)
    (u : X ≤ (W.η.slice s).hi) :
    W.deg s.obj ((W.η.slice s).push X) =
      W.deg s.host X - W.deg s.host (W.η.slice s).lo := by
  rw [h.deg_push' x, inf_eq_left.mpr u, sup_eq_left.mpr l]

theorem d_obj : W.d s.obj =
    W.deg s.host (W.η.slice s).hi - W.deg s.host (W.η.slice s).lo := by
  rw [h.deg_hi, h.deg_lo]
  exact h.valid.charge_obj W.charge

theorem d_mid : W.d s.mid = W.deg s.host (W.η.slice s).hi := by
  rw [h.deg_hi]
  exact h.valid.charge_mid W.charge

theorem r_obj : W.r s.obj = len (W.η.slice s).hi - len (W.η.slice s).lo :=
  h.eta.rk_obj

theorem r_mid : W.r s.mid = len (W.η.slice s).hi := h.eta.rk_mid

theorem r_obj_le : W.r s.obj ≤ W.r s.host := h.eta.rk_obj_le

theorem same (e : s.Same t) : W.Sat t := by
  refine ⟨e.tgt, e.host ▸ h.host, e.obj ▸ h.obj, ?_⟩
  rw [← e.host, ← e.hi]
  exact h.hi

theorem flatten (k : W.Sat t) (e : s.Flatten t u) : W.Sat u := by
  refine ⟨e.tot, e.host.symm ▸ h.host, e.obj.symm ▸ k.obj, ?_⟩
  rw [e.host, e.hi]
  apply h.pull
  rw [e.mid]
  exact k.hi

theorem thenDo (k : W.Sat t) (e : s.obj = t.host) : W.Sat (s.thenDo t) :=
  h.flatten k (h.valid.flatten k.valid e)
variable (k : W.Sat t)
include k

theorem lo_eq (e : s.host = t.host)
    (g : (W.η.slice s).lo = (W.η.slice t).lo) : s.lo = t.lo := by
  rw [← h.sat_lo, ← k.sat_lo, e, g]

theorem hi_eq (e : s.host = t.host)
    (g : (W.η.slice s).hi = (W.η.slice t).hi) : s.hi = t.hi := by
  rw [← h.sat_hi, ← k.sat_hi, e, g]

theorem lo_le (e : s.host = t.host)
    (g : (W.η.slice s).lo ≤ (W.η.slice t).lo) : s.lo ≤ t.lo := by
  rw [k.lo.le_iff (by rw [← e]; exact h.lo.le), h.eta_lo, k.eta_lo]
  exact g

theorem hi_le (e : s.host = t.host)
    (g : (W.η.slice s).hi ≤ (W.η.slice t).hi) : s.hi ≤ t.hi := by
  rw [k.hi.le_iff (by rw [← e]; exact h.hi.le), h.eta_hi, k.eta_hi]
  exact g

theorem span_id (e : s.host = t.host)
    (l : (W.η.slice s).lo ≤ (W.η.slice t).lo)
    (u : (W.η.slice s).hi ≤ (W.η.slice t).hi) : s.Span t s.host.id :=
  h.valid.span_id k.valid e (h.lo_le k e l) (h.hi_le k e u)

theorem exists_over_iso (e : s.host = t.host)
    (l : (W.η.slice s).lo = (W.η.slice t).lo)
    (u : (W.η.slice s).hi = (W.η.slice t).hi) :
    ∃ g, s.Over t s.host.id g ∧ g.Iso :=
  h.valid.exists_over_iso k.valid e (h.lo_eq k e l) (h.hi_eq k e u)
variable {f g : W.C.Arr}

theorem span (a : (Sheet.Arr.On f s.host t.host))
    (l : (W.η.arr f).map (W.η.slice s).lo ≤ (W.η.slice t).lo)
    (u : (W.η.arr f).map (W.η.slice s).hi ≤ (W.η.slice t).hi) :
    s.Span t f := by
  refine ⟨h.valid, k.valid, a, ?_, ?_⟩
  · rwa [k.lo.map_le_iff a h.lo.le, h.eta_lo, k.eta_lo]
  · rwa [k.hi.map_le_iff a h.hi.le, h.eta_hi, k.eta_hi]

theorem span_of_eta (a : (Sheet.Arr.On f s.host t.host))
    (e : (W.η.slice s).Span (W.η.slice t) (W.η.arr f)) : s.Span t f :=
  h.span k a e.lo e.hi

theorem over_of_eta (a : (Sheet.Arr.On f s.host t.host)) (b : (Sheet.Arr.On g s.obj t.obj))
    (e : (W.η.slice s).Over (W.η.slice t) (W.η.arr f) (W.η.arr g)) :
    s.Over t f g := by
  have p := (h.span_of_eta k a e.span).passesOver
  rw [k.obj.ext b p.obj (e.unique (p.map W.η))]
  exact p

theorem integral {f g : W.G.Arr} (a : W.Integral s.host t.host f)
    (e : (W.η.slice s).Over (W.η.slice t) f g) :
    W.Integral s.obj t.obj g := by
  obtain ⟨r,b,rfl⟩ := a.lift
  have p := (h.span_of_eta k b e.span).passesOver
  exact ⟨h.obj,k.obj,e.obj,_,p.obj,(p.map W.η).unique e⟩

theorem same_of_eta [W.Strict] (a : s.host = t.host)
    (e : (W.η.slice s).Same (W.η.slice t)) : s.Same t := by
  obtain ⟨g,p,i⟩ := h.exists_over_iso k a e.lo e.hi
  have m := p.map W.η
  (focus (rewrite [Map.arr_id] at m; rotate_left; exact Map.dom_all W.η s.host; try with_reducible rfl))
  have z : g = s.obj.id := by
    rw [← p.obj.1]
    refine Strict.compare i ?_ ?_
    · rw [p.obj.1]
      exact m.unique e.passesOver
    · rw [p.obj.1]
      simp [h.obj]
  rw [z] at p
  exact p.same (h.hi_eq k a e.hi)
end Sat

theorem Bundle.whole (h : W.Bundle A) : W.Sat A.whole :=
  ⟨A.valid_whole,h,h,by simpa using W.saturated_full A⟩

theorem eta_whole (W : Coh) (A : W.C.Ob) : W.η.slice A.whole = (W.η.ob A).whole :=
  W.η.slice_whole (by exact Map.dom_all W.η A)
variable (x : W.Reg A X)

@[simp] theorem preSlice_valid : (W.preSlice A X).Valid := A.valid_subSlice _

@[simp] theorem postSlice_valid : (W.postSlice A X).Valid := A.valid_quotSlice _

@[simp] theorem slice_valid : (W.slice A X Y).Valid := A.valid_slice _ _

@[simp] theorem lo_preSlice : (W.preSlice A X).lo = ⊥ := A.lo_subSlice _

@[simp] theorem hi_postSlice : (W.postSlice A X).hi = A.full := A.hi_quotSlice _
namespace Reg
include x

theorem hi_preSlice : (W.preSlice A X).hi = W.sat A X := Ob.hi_subSlice x.sat_le

theorem lo_postSlice : (W.postSlice A X).lo = W.sat A X := Ob.lo_quotSlice x.sat_le

theorem preSlice : W.Sat (W.preSlice A X) :=
  Sat.of_endpoints preSlice_valid x.bundle
    (by rw [lo_preSlice]; exact x.bundle.saturated_bot)
    (by rw [x.hi_preSlice]; exact x.saturated)

theorem postSlice : W.Sat (W.postSlice A X) :=
  Sat.of_endpoints postSlice_valid x.bundle
    (by rw [x.lo_postSlice]; exact x.saturated)
    (by rw [hi_postSlice]; exact W.saturated_full A)

theorem eta_preSlice [W.Strict] :
    W.η.slice (W.preSlice A X) = (W.η.ob A).subSlice X := by
  rw [Coh.preSlice, W.η.slice_subSlice x.sat_le, x.eta_sat]

theorem eta_postSlice [W.Strict] :
    W.η.slice (W.postSlice A X) = (W.η.ob A).quotSlice X := by
  rw [Coh.postSlice, W.η.slice_quotSlice x.sat_le, x.eta_sat]

theorem hi_slice : (W.slice A Y X).hi = W.sat A X := Ob.hi_slice x.sat_le
variable (y : W.Reg A Y)
include y

theorem eta_slice [W.Strict] :
    W.η.slice (W.slice A X Y) = (W.η.ob A).slice X Y := by
  rw [Coh.slice, W.η.slice_slice x.sat_le y.sat_le, x.eta_sat, y.eta_sat]

theorem eta_cell [W.Strict] :
    W.η.ob (W.cell A X Y) = (W.η.ob A).cell X Y :=
  congrArg Slice.obj (x.eta_slice y)
variable (l : X ≤ Y)
include l

theorem lo_slice : (W.slice A X Y).lo = W.sat A X := Ob.lo_slice (x.sat_mono y l) y.sat_le

theorem slice : W.Sat (W.slice A X Y) :=
  Sat.of_endpoints slice_valid x.bundle
    (by rw [x.lo_slice y l]; exact x.saturated)
    (by rw [y.hi_slice]; exact y.saturated)

theorem eta_lo_slice : (W.η.slice (W.slice A X Y)).lo = X := by
  rw [← (x.slice y l).eta_lo, x.lo_slice y l, x.eta_sat]

theorem eta_hi_slice : (W.η.slice (W.slice A X Y)).hi = Y := by
  rw [← (x.slice y l).eta_hi, y.hi_slice, y.eta_sat]

theorem cell : W.Bundle (W.cell A X Y) := (x.slice y l).obj

theorem r_cell : W.r (W.cell A X Y) = len Y - len X := by
  rw [← obj_slice, (x.slice y l).r_obj, x.eta_hi_slice y l, x.eta_lo_slice y l]

theorem d_cell : W.d (W.cell A X Y) = W.deg A Y - W.deg A X := by
  rw [← obj_slice, (x.slice y l).d_obj, x.eta_hi_slice y l, x.eta_lo_slice y l, host_slice]
end Reg

theorem Sat.over_slice (h : W.Sat s) :
    ∃ g, s.Over (W.slice s.host (W.η.slice s).lo (W.η.slice s).hi) s.host.id g ∧ g.Iso := by
  let l := (W.η.slice s).lo_le_hi
  exact h.exists_over_iso (h.reg_lo.slice h.reg_hi l) rfl
    (h.reg_lo.eta_lo_slice h.reg_hi l).symm (h.reg_lo.eta_hi_slice h.reg_hi l).symm
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- Pressure.Slice.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Reg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Set
variable {W : Coh} {s : W.C.Slice} {A : W.C.Ob} {x y : W.G.Cut}
variable {ι : Type*} [Fintype ι]
namespace Sat
variable (h : W.Sat s)
include h

lemma sliced : (W.D s.host).Sliced (W.η.slice s) (W.D s.obj) where
  valid := h.eta
  lo := h.reg_lo
  hi := h.reg_hi
  reg _ := ⟨fun hx => ⟨(show W.Reg _ _ from hx).le,h.reg_pull hx⟩,
    fun ⟨l,r⟩ => (h.reg_pull_iff l).mp r⟩
  deg hx := (eq_sub_iff_add_eq).mpr (h.deg_pull hx).symm
variable [W.Metric]

lemma H (t : ℝ) :
    (W.D s.obj).H t =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).H t -
        (W.D s.host).score t (W.η.slice s).lo :=
  h.sliced.H h.host.good.feasible t

lemma P (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D s.obj).P (p.map (W.η.slice s).push) t =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).P p t -
        (W.D s.host).pObj p t (W.η.slice s).lo :=
  h.sliced.P h.host.good.feasible p t

lemma P_pull (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D s.obj).P p t =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).P (p.map (W.η.slice s).pull) t -
        (W.D s.host).score (-t) (W.η.slice s).lo :=
  h.sliced.P_pull h.host.good.feasible p t

lemma pull_hi (t : ℝ) :
    (W.η.slice s).pull ((W.D s.obj).hi t) =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).hi t :=
  h.sliced.pull_hi h.host.good.closedLaw t

lemma pull_lo (t : ℝ) :
    (W.η.slice s).pull ((W.D s.obj).lo t) =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).lo t :=
  h.sliced.pull_lo h.host.good.closedLaw t
end Sat
namespace Reg
variable (hx : W.Reg A x)
include hx

lemma eta_lo_preSlice : (W.η.slice (W.preSlice A x)).lo = ⊥ := by
  rw [← hx.preSlice.eta_lo, lo_preSlice, W.η.cut_bot]

lemma eta_hi_preSlice : (W.η.slice (W.preSlice A x)).hi = x := by
  rw [← hx.preSlice.eta_hi, hx.hi_preSlice, hx.eta_sat]

lemma eta_lo_postSlice : (W.η.slice (W.postSlice A x)).lo = x := by
  rw [← hx.postSlice.eta_lo, hx.lo_postSlice, hx.eta_sat]

lemma eta_hi_postSlice :
    (W.η.slice (W.postSlice A x)).hi = (W.η.ob A).full := by
  rw [← hx.postSlice.eta_hi, hi_postSlice, W.η.cut_full (by exact Map.dom_all W.η A)]

lemma eta_pull_preSlice :
    (W.η.slice (W.preSlice A x)).pull = (W.η.arr (W.inc A x)).map := by
  funext z
  have e : (W.η.arr (W.inc A x)).src = W.η.ob (W.pre A x) := hx.preSlice.eta.i.src
  change (W.η.arr (W.inc A x)).map ((W.η.arr (W.pre A x).id).comap z) = _
  rw [W.η.arr_id (by exact Map.dom_all W.η (W.pre A x)), Ob.comap_id, ← e, Arr.map_inf_src]

lemma eta_push_preSlice :
    (W.η.slice (W.preSlice A x)).push = (W.η.arr (W.inc A x)).comap := by
  funext z
  have e : (W.η.arr (W.inc A x)).src = W.η.ob (W.pre A x) := hx.preSlice.eta.i.src
  change (W.η.arr (W.pre A x).id).map ((W.η.arr (W.inc A x)).comap z) = _
  rw [W.η.arr_id (by exact Map.dom_all W.η (W.pre A x)), Ob.map_id, ← e]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

lemma eta_pull_postSlice :
    (W.η.slice (W.postSlice A x)).pull = (W.η.arr (W.proj A x)).comap := by
  funext z
  have e : (W.η.arr (W.proj A x)).src = W.η.ob A := hx.postSlice.eta.p.src
  change (W.η.arr A.id).map ((W.η.arr (W.proj A x)).comap z) = _
  rw [W.η.arr_id (by exact Map.dom_all W.η A), Ob.map_id, ← e]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

lemma eta_push_postSlice :
    (W.η.slice (W.postSlice A x)).push = (W.η.arr (W.proj A x)).map := by
  funext z
  have e : (W.η.arr (W.proj A x)).src = W.η.ob A := hx.postSlice.eta.p.src
  change (W.η.arr (W.proj A x)).map ((W.η.arr A.id).comap z) = _
  rw [W.η.arr_id (by exact Map.dom_all W.η A), Ob.comap_id, ← e, Arr.map_inf_src]
end Reg

lemma restrict_Icc_full (x : W.G.Cut) :
    (W.D A).restrict (· ∈ Icc x (W.η.ob A).full) =
    (W.D A).restrict (x ≤ ·) :=
  Deg.ext (fun _ => ⟨fun ⟨h,l,_⟩ => ⟨h,l⟩, fun ⟨h,l⟩ =>
    ⟨h,l,(show W.Reg _ _ from h).le⟩⟩) (fun _ => rfl)

lemma Bundle.score_bot (hA : W.Bundle A) (t : ℝ) : (W.D A).score t ⊥ = 0 := by
  simp [Deg.score,hA.deg_bot]
namespace Reg
variable [W.Metric] (hx : W.Reg A x)
include hx

lemma H_pre (t : ℝ) :
    (W.D (W.pre A x)).H t =
      ((W.D A).restrict (· ≤ x)).H t := by
  have e := hx.preSlice.H t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.bundle.score_bot, sub_zero] at e
  simpa using e

lemma P_pre (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.pre A x)).P (p.map (W.η.arr (W.inc A x)).comap) t =
      ((W.D A).restrict (· ≤ x)).P p t := by
  have e := hx.preSlice.P p t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.eta_push_preSlice, hx.bundle.law.pObj_bot, sub_zero] at e
  simpa using e

lemma P_pull_pre (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.pre A x)).P p t =
      ((W.D A).restrict (· ≤ x)).P (p.map (W.η.arr (W.inc A x)).map) t := by
  have e := hx.preSlice.P_pull p t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.eta_pull_preSlice, hx.bundle.score_bot, sub_zero] at e
  simpa using e

lemma pull_hi_pre (t : ℝ) :
    (W.η.arr (W.inc A x)).map ((W.D (W.pre A x)).hi t) =
      ((W.D A).restrict (· ≤ x)).hi t := by
  have e := hx.preSlice.pull_hi t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.eta_pull_preSlice] at e
  simpa using e

lemma pull_lo_pre (t : ℝ) :
    (W.η.arr (W.inc A x)).map ((W.D (W.pre A x)).lo t) =
      ((W.D A).restrict (· ≤ x)).lo t := by
  have e := hx.preSlice.pull_lo t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.eta_pull_preSlice] at e
  simpa using e

lemma H_post (t : ℝ) :
    (W.D (W.post A x)).H t =
      ((W.D A).restrict (x ≤ ·)).H t -
        (W.D A).score t x := by
  have e := hx.postSlice.H t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    restrict_Icc_full] at e
  exact e

lemma P_post (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.post A x)).P (p.map (W.η.arr (W.proj A x)).map) t =
      ((W.D A).restrict (x ≤ ·)).P p t -
        (W.D A).pObj p t x := by
  have e := hx.postSlice.P p t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    hx.eta_push_postSlice, restrict_Icc_full] at e
  exact e

lemma P_pull_post (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.post A x)).P p t =
      ((W.D A).restrict (x ≤ ·)).P (p.map (W.η.arr (W.proj A x)).comap) t -
        (W.D A).score (-t) x := by
  have e := hx.postSlice.P_pull p t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    hx.eta_pull_postSlice, restrict_Icc_full] at e
  exact e

lemma pull_hi_post (t : ℝ) :
    (W.η.arr (W.proj A x)).comap ((W.D (W.post A x)).hi t) =
      ((W.D A).restrict (x ≤ ·)).hi t := by
  have e := hx.postSlice.pull_hi t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    hx.eta_pull_postSlice, restrict_Icc_full] at e
  exact e

lemma pull_lo_post (t : ℝ) :
    (W.η.arr (W.proj A x)).comap ((W.D (W.post A x)).lo t) =
      ((W.D A).restrict (x ≤ ·)).lo t := by
  have e := hx.postSlice.pull_lo t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    hx.eta_pull_postSlice, restrict_Icc_full] at e
  exact e
section
variable (hy : W.Reg A y) (l : x ≤ y)
include hy l

lemma H_cell (t : ℝ) :
    (W.D (W.cell A x y)).H t =
      ((W.D A).restrict (· ∈ Icc x y)).H t -
        (W.D A).score t x := by
  have e := (hx.slice hy l).H t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

lemma P_cell (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.cell A x y)).P (p.map (W.η.slice (W.slice A x y)).push) t =
      ((W.D A).restrict (· ∈ Icc x y)).P p t -
        (W.D A).pObj p t x := by
  have e := (hx.slice hy l).P p t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

lemma P_pull_cell (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.cell A x y)).P p t =
      ((W.D A).restrict (· ∈ Icc x y)).P (p.map (W.η.slice (W.slice A x y)).pull) t -
        (W.D A).score (-t) x := by
  have e := (hx.slice hy l).P_pull p t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

lemma pull_hi_cell (t : ℝ) :
    (W.η.slice (W.slice A x y)).pull ((W.D (W.cell A x y)).hi t) =
      ((W.D A).restrict (· ∈ Icc x y)).hi t := by
  have e := (hx.slice hy l).pull_hi t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

lemma pull_lo_cell (t : ℝ) :
    (W.η.slice (W.slice A x y)).pull ((W.D (W.cell A x y)).lo t) =
      ((W.D A).restrict (· ∈ Icc x y)).lo t := by
  have e := (hx.slice hy l).pull_lo t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e
end

lemma cap_eq (t : ℝ) : W.cap A x t = (W.D (W.pre A x)).H (-t) :=
  (hx.H_pre _).symm

lemma cap_pre (y : W.G.Cut) (t : ℝ) :
    W.cap (W.pre A x) y t = W.cap A ((W.η.arr (W.inc A x)).map y) t := by
  have e := hx.preSlice.sliced.H_le hx.bundle.good.feasible y (-t)
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_pull_preSlice,
    hx.bundle.score_bot, sub_zero] at e
  simpa [cap, Deg.cap] using e

lemma cap_post (y : W.G.Cut) (t : ℝ) :
    W.cap (W.post A x) y t =
      ((W.D A).restrict (· ∈ Icc x ((W.η.arr (W.proj A x)).comap y))).H (-t) -
        (W.D A).score (-t) x := by
  have e := hx.postSlice.sliced.H_le hx.bundle.good.feasible y (-t)
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_pull_postSlice] at e
  exact e

lemma cap_post_proj (hy : W.Reg A y) (l : x ≤ y) (t : ℝ) :
    W.cap (W.post A x) ((W.η.arr (W.proj A x)).map y) t =
      (W.D (W.cell A x y)).H (-t) := by
  have e := hx.postSlice.eta.pull_push (U := y) (by rwa [hx.eta_lo_postSlice])
    (by rw [hx.eta_hi_postSlice]; exact hy.le)
  rw [hx.eta_pull_postSlice, hx.eta_push_postSlice] at e
  rw [hx.cap_post, hx.H_cell hy l, e]
end Reg
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Coh.IntMul.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Integral
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob
variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr}
namespace Integral

private theorem mul_both (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A*C) (B*D) (f * g) ∧
      W.lift (A*C) (B*D) (f * g) = (W.lift A B f) * (W.lift C D g) := by
  apply W.integral_and_lift (h.left.mul k.left) (h.right.mul k.right) (by exact on_iff.mpr ⟨Eq.trans (src_mul (W.lift A B f) (W.lift C D g)) (Eq.trans (congrArg (fun x => x * (W.lift C D g).src) (src_lift W A B f)) (congrArg (fun x => A * x) (src_lift W C D g))), Eq.trans (tgt_mul (W.lift A B f) (W.lift C D g)) (Eq.trans (congrArg (fun x => x * (W.lift C D g).tgt) (tgt_lift W A B f)) (congrArg (fun x => B * x) (tgt_lift W C D g)))⟩)
  (focus (rewrite [W.η.arr_mul, h.eta_lift, k.eta_lift]; rotate_left; exact Map.dom_all W.η (W.lift A B f).src; exact Map.dom_all W.η (W.lift A B f).tgt; exact Map.dom_all W.η (W.lift C D g).src; exact Map.dom_all W.η (W.lift C D g).tgt; try with_reducible rfl))

theorem mul (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A*C) (B*D) (f * g) :=
  (mul_both h k).1

theorem lift_mul (h : W.Integral A B f) (k : W.Integral C D g) :
    W.lift (A*C) (B*D) (f * g) = (W.lift A B f) * (W.lift C D g) :=
  (mul_both h k).2
end Integral

theorem Isom.mul (h : W.Isom A B f) (k : W.Isom C D g) :
    W.Isom (A*C) (B*D) (f*g) := by
  refine ⟨h.toIntegral.mul k.toIntegral, ?_⟩
  rw [h.lift_mul k.toIntegral]
  exact h.iso_lift.mul k.iso_lift

theorem Below.mul (h : W.Below A B) (k : W.Below C D) : W.Below (A*C) (B*D) := by
  refine ⟨?_⟩
  (focus (rewrite [W.η.ob_mul, id_mul]; rotate_left; exact Map.dom_all W.η A; exact Map.dom_all W.η C; try with_reducible rfl))
  exact h.toIntegral.mul k.toIntegral

theorem Below.incl_mul (h : W.Below A B) (k : W.Below C D) :
    W.incl (A*C) (B*D) = W.incl A B * W.incl C D := by
  (focus (rewrite [Coh.incl, W.η.ob_mul, id_mul]; rotate_left; exact Map.dom_all W.η A; exact Map.dom_all W.η C; try with_reducible rfl))
  exact h.lift_mul k.toIntegral
variable (W)

theorem isom_swap (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Isom (A*B) (B*A) ((W.η.ob A).swap (W.η.ob B)) :=
  W.isom (ha.mul hb) (by exact on_iff.mpr ⟨src_swap A B, tgt_swap A B⟩) (iso_swap A B) (by (focus (rewrite [W.η.arr_swap]; rotate_left; exact Map.dom_all W.η A; exact Map.dom_all W.η B; try with_reducible rfl)))

theorem lift_swap (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift (A*B) (B*A) ((W.η.ob A).swap (W.η.ob B)) = A.swap B :=
  W.lift_eq (ha.mul hb) (hb.mul ha) (by exact on_iff.mpr ⟨src_swap A B, tgt_swap A B⟩) (by (focus (rewrite [W.η.arr_swap]; rotate_left; exact Map.dom_all W.η A; exact Map.dom_all W.η B; try with_reducible rfl)))

@[simp] theorem bundle_tag (r) :
    W.Bundle (A.tag r) ↔ W.Bundle A :=
  (W.bundle_iso (by exact on_iff.mpr ⟨src_enter A r, tgt_enter A r⟩) (iso_enter A r)).symm

theorem isom_enter (ha : W.Bundle A) (r) :
    W.Isom A (A.tag r) ((W.η.ob A).enter r) :=
  W.isom ha (by exact on_iff.mpr ⟨src_enter A r, tgt_enter A r⟩) (iso_enter A r) (by (focus (rewrite [W.η.arr_enter]; rotate_left; exact Map.dom_all W.η A; try with_reducible rfl)))

theorem lift_enter (ha : W.Bundle A) (r) :
    W.lift A (A.tag r) ((W.η.ob A).enter r) = A.enter r :=
  W.lift_eq ha ((W.bundle_tag r).mpr ha) (by exact on_iff.mpr ⟨src_enter A r, tgt_enter A r⟩) (by (focus (rewrite [W.η.arr_enter]; rotate_left; exact Map.dom_all W.η A; try with_reducible rfl)))
variable {W}

theorem Bundle.tag (h : W.Bundle A) (r) : W.Bundle (A.tag r) :=
  (W.bundle_tag r).mpr h

theorem Below.tag (h : W.Below A B) (r) : W.Below (A.tag r) (B.tag r) := by
  refine ((W.isom_enter h.left r).below_congr ?_).mp h
  rw [h.eta]
  exact W.isom_enter h.right r

theorem Below.tag_incl (h : W.Below A B) (r) :
    (Sheet.Arr.comp (W.incl (A.tag r) (B.tag r)) (A.enter r)) = (Sheet.Arr.comp (B.enter r) (W.incl A B)) := by
  apply (h.right.tag r).ext (A := A) (by exact on_iff.mpr ⟨Eq.trans (src_comp (W.incl (A.tag r) (B.tag r)) (A.enter r)) (src_enter A r), Eq.trans (tgt_comp (W.incl (A.tag r) (B.tag r)) (A.enter r)) (tgt_incl_bundle W (A.tag r) (B.tag r))⟩) (by exact on_iff.mpr ⟨Eq.trans (src_comp (B.enter r) (W.incl A B)) (src_incl_bundle W A B), Eq.trans (tgt_comp (B.enter r) (W.incl A B)) (tgt_enter B r)⟩)
  (focus (rewrite [W.η.arr_compT, W.η.arr_compT, (h.tag r).eta_incl, h.eta_incl,
    id_comp, W.η.arr_enter, W.η.arr_enter, h.eta, comp_id]; rotate_left; exact src_enter (W.η.ob B) r; exact Map.dom_all W.η B; exact Map.dom_all W.η A; exact Eq.trans (Eq.trans (W.η.tgt_arr (A.enter r)) (Eq.trans (congrArg (fun x => W.η.5 x) (tgt_enter A r)) (Map.ob_tag W.η (Map.dom_all W.η A) r))) (Eq.symm (Map.ob_tag W.η (Map.dom_all W.η A) r)); exact Eq.trans (tgt_incl_bundle W A B) (Eq.symm (src_enter B r)); exact Eq.trans (tgt_enter A r) (Eq.symm (src_incl_bundle W (A.tag r) (B.tag r))); try with_reducible rfl))

theorem Bundle.apart (ha : W.Bundle A) (hb : W.Bundle B)
    (h : (W.η.ob A).Apart (W.η.ob B)) : A.Apart B := by
  have i := W.isom_swap ha hb
  (focus (rewrite [h.swap, ← W.η.ob_mul] at i; rotate_left; exact Map.dom_all W.η A; exact Map.dom_all W.η B; try with_reducible rfl))
  (focus (rewrite [Ob.Apart, ← W.lift_swap ha hb, h.swap, ← W.η.ob_mul, ← i.eq]; rotate_left; exact Map.dom_all W.η A; exact Map.dom_all W.η B; try with_reducible rfl))
  exact W.lift_id (ha.mul hb)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Slope.BundleSplit.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Reg
open Conjectures.Bsd.SeedC03.Coh.Bundle
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} [W.Metric] {A B : W.C.Ob} {X Y : W.G.Cut} {s t : ℝ}

lemma Reg.segment (hx : W.Reg A X) (hy : W.Reg A Y) (le : X ≤ Y) :
    (W.D A).Segment X Y :=
  hx.bundle.good.segment hx hy le

lemma Reg.leftSeg (hx : W.Reg A X) : (W.D A).Segment ⊥ X :=
  hx.bundle.good.left hx

lemma Reg.rightSeg (hx : W.Reg A X) : (W.D A).Segment X (W.η.ob A).full :=
  hx.bundle.fullOn.right hx
variable {z : W.C.Slice}

lemma Sat.segment (h : W.Sat z) :
    (W.D z.host).Segment (W.η.slice z).lo (W.η.slice z).hi :=
  h.reg_lo.segment h.reg_hi (W.η.slice z).lo_le_hi

lemma Sat.slope_eq (h : W.Sat z) :
    W.slope z.obj = (W.D z.host).seg (W.η.slice z).lo (W.η.slice z).hi :=
  Deg.slope_congr fun t => (h.H t).trans (h.segment.H_interval t).symm
namespace Reg
variable (hx : W.Reg A X)
include hx

lemma slope_cell (hy : W.Reg A Y) (le : X ≤ Y) :
    W.slope (W.cell A X Y) = (W.D A).seg X Y :=
  Deg.slope_congr fun t => (hx.H_cell hy le t).trans
    ((hx.segment hy le).H_interval t).symm

lemma slope_pre :
    W.slope (W.pre A X) = (W.D A).seg ⊥ X := by
  have h := hx.preSlice.slope_eq
  rwa [hx.eta_lo_preSlice, hx.eta_hi_preSlice] at h

lemma slope_post :
    W.slope (W.post A X) = (W.D A).seg X (W.η.ob A).full := by
  have h := hx.postSlice.slope_eq
  rwa [hx.eta_lo_postSlice, hx.eta_hi_postSlice] at h

lemma opt_iff :
    (W.D A).Opt t X ↔
      (W.slope (W.pre A X)).Lower t ∧ (W.slope (W.post A X)).Upper t := by
  rw [hx.slope_pre, hx.slope_post, hx.bundle.fullOn.split_iff hx]

lemma call_subadd (t) :
    (W.slope A).call t ≤
      (W.slope (W.pre A X)).call t + (W.slope (W.post A X)).call t := by
  rw [hx.slope_pre, hx.slope_post, Coh.slope, ← hx.bundle.fullOn.seg]
  exact hx.leftSeg.call_subadd hx.rightSeg t

lemma put_subadd (t) :
    (W.slope A).put t ≤
      (W.slope (W.pre A X)).put t + (W.slope (W.post A X)).put t := by
  rw [hx.slope_pre, hx.slope_post, Coh.slope, ← hx.bundle.fullOn.seg]
  exact hx.leftSeg.put_subadd hx.rightSeg t

lemma call_post_le_iff {b} :
    (W.slope (W.post A X)).call t ≤ b ↔
      ∀ Y, W.Reg A Y → X ≤ Y → (W.D A).score t Y - (W.D A).score t X ≤ b := by
  rw [hx.slope_post, hx.rightSeg.call, sub_le_iff_le_add, hx.rightSeg.H_le_iff]
  constructor
  · exact fun h Y y le => sub_le_iff_le_add.mpr (h Y ⟨y,le,y.le⟩)
  · exact fun h Y y => sub_le_iff_le_add.mp (h Y y.1 y.2.1)

lemma le_hi (h : (W.slope (W.pre A X)).Lower t) : X ≤ W.hi A t := by
  rw [hx.slope_pre, hx.leftSeg.lower_iff] at h
  exact hx.bundle.good.le_hi_of_score hx (fun y hy le => h y hy ⟨bot_le,le⟩)

lemma lo_le (h : (W.slope (W.post A X)).Upper t) : W.lo A t ≤ X := by
  rw [hx.slope_post, hx.rightSeg.upper_iff] at h
  exact hx.bundle.good.lo_le_of_score hx (fun y hy le => h y hy ⟨le,hx.bundle.fullOn.le hy⟩)
end Reg

lemma split (o : (W.D A).Opt t X) :
    W.slope A = W.slope (W.pre A X) + W.slope (W.post A X) := by
  have x : W.Reg A X := o.1
  rw [x.slope_pre, x.slope_post]
  exact x.bundle.fullOn.split o
namespace Bundle
variable (a : W.Bundle A)
include a

lemma lower_hi (t) : (W.slope (W.pre A (W.hi A t))).Lower t :=
  ((a.reg_hi t).opt_iff.mp (a.good.hi_opt t)).1

lemma upper_hi (t) : (W.slope (W.post A (W.hi A t))).Upper t :=
  ((a.reg_hi t).opt_iff.mp (a.good.hi_opt t)).2

lemma lower_lo (t) : (W.slope (W.pre A (W.lo A t))).Lower t :=
  ((a.reg_lo t).opt_iff.mp (a.good.lo_opt t)).1

lemma upper_lo (t) : (W.slope (W.post A (W.lo A t))).Upper t :=
  ((a.reg_lo t).opt_iff.mp (a.good.lo_opt t)).2
end Bundle

lemma Integral.im_le_hi {f} (i : W.Integral A B f) (l : (W.slope A).Lower t) :
    f.im ≤ W.hi B t := by
  have e := i.map_hi t
  rwa [i.left.lower_iff_hi.mp l, f.map_full i.on.src] at e

lemma Integral.lo_le_ker {f} (i : W.Integral A B f) (h : (W.slope B).Upper t) :
    W.lo A t ≤ f.ker := by
  have e := i.lo_le_comap t
  rwa [i.right.upper_iff_lo.mp h, Arr.comap_bot] at e
variable [W.Strict] [W.TensorCompat]

lemma Reg.mul_le_hi (x : W.Reg A X) (y : W.Reg B Y)
    (hx : (W.slope (W.pre A X)).Lower s) (hy : (W.slope (W.pre B Y)).Lower t) :
    X * Y ≤ W.hi (A*B) (s+t) := by
  have ix := W.integral x.bundle_pre x.bundle (W.inc_on A X) x.eta_inc
  have iy := W.integral y.bundle_pre y.bundle (W.inc_on B Y) y.eta_inc
  rw [← Ob.im_incl x.le, ← Ob.im_incl y.le, ← Arr.im_mul]
  apply (ix.mul iy).im_le_hi
  rw [W.slope_mul x.bundle_pre y.bundle_pre]
  exact hx.mul hy

lemma TensorCompat.hi_mul (ha : W.Bundle A) (hb : W.Bundle B) (s t) :
    W.hi A s * W.hi B t ≤ W.hi (A*B) (s+t) :=
  (ha.reg_hi s).mul_le_hi (hb.reg_hi t) (ha.lower_hi s) (hb.lower_hi t)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Limit.AdmOps.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Filter Topology
section
variable {W : Coh} {A B C : W.C.Ob} {f g : W.C.Arr}
  (hf : (Sheet.Arr.On f A B)) (hg : (Sheet.Arr.On g B C)) (ex : ShortExact f g)
  (a : W.Bundle A) (c : W.Bundle C)
include hf hg a c

theorem shortExact_of_deg
    (e : ShortExact (W.η.arr f) (W.η.arr g))
    (add : W.d B = W.d A + W.d C)
    (deg : W.deg B (W.η.arr f).im = W.d A) :
    ShortExact f g := by
  have m := (a.mono_iff hf.src).mp e.mono
  have eq : f.im = g.ker := by
    rw [← c.sat_ker hg, ← e.eq]
    exact (W.sat_eq_of_le (by exact le_trans (Arr.im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Arr.on_iff.mp hf).right) (le_refl B.full))) (W.η.cut_imT f)
      (deg.trans (W.d_im hf.src m).symm).le).symm
  refine ⟨⟨by exact Eq.trans (Arr.on_iff.mp hf).right (Eq.symm (Arr.on_iff.mp hg).left), eq⟩, m, W.eq_of_charge_le g.im_le_full le_rfl ?_ ?_⟩
  · rw [W.η.cut_imT, W.η.cut_fullT, e.epi.im, W.η.tgt_arr]
  · have h : W.charge g.im + W.charge g.ker = W.d g.src := W.charge.arr_add_ker g
    rw [← eq, W.d_im hf.src m, hg.src, add, add_comm (W.d A), add_left_inj] at h
    rw [h, hg.tgt, charge_full]
include ex

theorem reg_shortExact : W.Reg B (W.η.arr f).im := by
  have b := W.bundle_shortExact ex (hf.src.symm ▸ a) (hg.tgt.symm ▸ c)
  exact (show W.Bundle B from hf.tgt ▸ b).reg_im hf.tgt

omit hf a in
theorem sat_shortExact :
    W.sat B (W.η.arr f).im = f.im := by
  rw [← W.η.cut_imT, ex.eq, W.η.cut_kerT, c.sat_ker hg]

omit a in
theorem deg_shortExact :
    W.deg B (W.η.arr f).im = W.d A := by
  rw [← charge_sat, sat_shortExact hg ex c, W.d_im hf.src ex.mono]

theorem pre_shortExact :
    ∃ i, ((Sheet.Arr.On i A (W.pre B (W.η.arr f).im))) ∧ i.Iso := by
  have x := reg_shortExact hf hg ex a c
  exact ⟨f.into (W.inc B (W.η.arr f).im), by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_into f (W.inc B (W.η.arr f).im)) (Arr.on_iff.mp hf).left, Eq.trans (Arr.tgt_into f (W.inc B (W.η.arr f).im)) (src_inc W B (W.η.arr f).im)⟩,
    Arr.iso_into ex.mono (W.mono_inc ..) (by exact Eq.trans (Arr.on_iff.mp hf).right (Eq.symm (tgt_inc W B (W.η.arr f).im)))
      (by rw [x.im_inc, sat_shortExact hg ex c])⟩

theorem post_shortExact :
    ∃ i, ((Sheet.Arr.On i C (W.post B (W.η.arr f).im))) ∧ i.Iso := by
  have x := reg_shortExact hf hg ex a c
  exact ⟨(W.proj B (W.η.arr f).im).outOf g, by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_outOf (W.proj B (W.η.arr f).im) g) (Arr.on_iff.mp hg).right, Eq.trans (Arr.tgt_outOf (W.proj B (W.η.arr f).im) g) (tgt_proj W B (W.η.arr f).im)⟩,
    Arr.iso_outOf (W.epi_proj ..) ex.epi (by exact Eq.trans (src_proj W B (W.η.arr f).im) (Eq.symm (Arr.on_iff.mp hg).left))
      (by rw [x.ker_proj, sat_shortExact hg ex c, ex.eq])⟩
end
section
variable {W : Coh} [W.Metric] {A B : W.C.Ob}

theorem Below.callLE (h : W.Below A B) : (W.slope A).CallLE (W.slope B) :=
  h.tailLE.callLE

theorem Below.putLE (h : W.Below A B) : (W.slope B).PutLE (W.slope A) :=
  h.tailLE.putLE (by rw [h.left.slope_mass, h.right.slope_mass, h.r])
end
variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Metric]
variable {A B C : ∀ i, (W i).C.Ob} {X : ∀ i, (W i).G.Cut}
namespace Adm

theorem of_iso (a : Adm U W A)
    (h : ∀ᶠ i in U, ∃ f, ((Sheet.Arr.On f (A i) (B i))) ∧ f.Iso) : Adm U W B where
  bundle := (a.bundle.and h).mono fun _ ⟨b,_,on,m⟩ => b.of_iso on m
  ui := a.ui.congr <| (a.bundle.and h).mono fun i ⟨b,_,on,m⟩ => (W i).slope_iso b on m

theorem of_between (a : Adm U W A) (c : Adm U W C)
    (lo : ∀ᶠ i in U, (W i).Below (A i) (B i))
    (hi : ∀ᶠ i in U, (W i).Below (B i) (C i)) : Adm U W B where
  bundle := lo.mono fun _ h => h.right
  ui := c.ui.of_bounds a.ui ((lo.and hi).mono fun _ h => ⟨h.2.callLE,h.1.putLE⟩)

theorem plus [∀ i, (W i).Strict] (a : Adm U W A) (b : Adm U W B) :
    Adm U W (fun i => (Sheet.HasPlus.plus (A i) (B i))) where
  bundle := (a.bundle.and b.bundle).mono fun _ h => h.1.plus h.2
  ui := (a.ui.add b.ui).congr <|
    (a.bundle.and b.bundle).mono fun i h => ((W i).slope_plus h.1 h.2).symm

omit [∀ i, (W i).Metric] in
structure Pieces (U : Ultrafilter ι) (W : ι → Coh)
    (A : ∀ i, (W i).C.Ob) (X : ∀ i, (W i).G.Cut) : Prop where
  reg : ∀ᶠ i in U, (W i).Reg (A i) (X i)
  pre : Adm U W (fun i => (W i).pre (A i) (X i))
  post : Adm U W (fun i => (W i).post (A i) (X i))

omit [∀ i, (W i).Metric] in
theorem Pieces.congr {Y} (h : Pieces U W A X) (e : ∀ᶠ i in U, X i = Y i) :
    Pieces U W A Y where
  reg := (h.reg.and e).mono fun _ j => j.2 ▸ j.1
  pre := h.pre.congr (e.mono fun _ hi => congrArg _ hi)
  post := h.post.congr (e.mono fun _ hi => congrArg _ hi)

theorem Pieces.adm (h : Pieces U W A X) : Adm U W A where
  bundle := h.reg.mono fun _ k => k.bundle
  ui := (h.pre.ui.add h.post.ui).of_dom <| h.reg.mono fun _ k =>
    ⟨fun t => by rw [SLaw.call_add]; exact k.call_subadd t,
     fun t => by rw [SLaw.put_add]; exact k.put_subadd t⟩
section
variable {f g : ∀ i, (W i).C.Arr}
  (a : Adm U W A) (c : Adm U W C)
  (hf : ∀ᶠ i in U, (Sheet.Arr.On (f i) (A i) (B i)))
  (hg : ∀ᶠ i in U, (Sheet.Arr.On (g i) (B i) (C i)))
  (ex : ∀ᶠ i in U, ShortExact (f i) (g i))
include a c hf hg ex

theorem pieces_shortExact : Pieces U W B (fun i => ((W i).η.arr (f i)).im) where
  reg := by
    filter_upwards [hf,hg,ex,a.bundle,c.bundle] using fun _ => reg_shortExact
  pre := a.of_iso (by
    filter_upwards [hf,hg,ex,a.bundle,c.bundle] using fun _ => pre_shortExact)
  post := c.of_iso (by
    filter_upwards [hf,hg,ex,a.bundle,c.bundle] using fun _ => post_shortExact)

theorem of_shortExact : Adm U W B := (a.pieces_shortExact c hf hg ex).adm
end

private theorem graph_short {S : Sheet} [S.Ab] (f : S.Arr) :
    ShortExact (f.src.id.pair f) (f.copair (-f.tgt.id)) := by
  refine ⟨⟨by exact Eq.trans (Eq.trans (Arr.tgt_pairP f.src.id f) (congrArg (fun x => HasPlus.plus x f.tgt) (Ob.tgt_id f.src))) (Eq.symm (Eq.trans (Arr.src_copairP f (-f.tgt.id)) (congrArg (fun x => HasPlus.plus f.src x) (Eq.trans (Arr.src_neg f.tgt.id) (Ob.src_id f.tgt))))), f.graph_eq_ker⟩, ?_, ?_⟩
  · (focus (rewrite [Arr.Mono, Arr.ker_pair]; rotate_left; exact Ob.src_id f.src; try with_reducible rfl))
    simp
  · (focus (rewrite [Arr.Epi, Arr.im_copair]; rotate_left; exact Eq.symm (Eq.trans (Arr.tgt_neg f.tgt.id) (Ob.tgt_id f.tgt)); try with_reducible rfl))
    simp [Arr.im_neg, sup_eq_right.mpr f.im_le_full]

theorem pieces_graph [∀ i, (W i).Strict] (a : Adm U W A) (b : Adm U W B)
    {f : ∀ i, (W i).C.Arr} (hf : ∀ᶠ i in U, (Sheet.Arr.On (f i) (A i) (B i))) :
    Pieces U W (fun i => (Sheet.HasPlus.plus (A i) (B i))) (fun i => ((W i).η.arr (f i)).graph) := by
  refine (a.pieces_shortExact b ?_ ?_ (.of_forall fun i => graph_short (f i))).congr ?_
  · exact hf.mono (fun _ h => by (expose_names; exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_pair (f x).src.id (f x)) (Eq.trans (Ob.src_id (f x).src) (Arr.on_iff.mp h).left), Eq.trans (Arr.tgt_pairP (f x).src.id (f x)) (Eq.trans (congrArg (fun x_1 => HasPlus.plus x_1 (f x).tgt) (Eq.trans (Ob.tgt_id (f x).src) (Arr.on_iff.mp h).left)) (congrArg (fun x_1 => HasPlus.plus (A x) x_1) (Arr.on_iff.mp h).right))⟩))
  · exact hf.mono (fun _ h => by (expose_names; exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_copairP (f x) (-(f x).tgt.id)) (Eq.trans (congrArg (fun x_1 => HasPlus.plus x_1 (-(f x).tgt.id).src) (Arr.on_iff.mp h).left) (congrArg (fun x_1 => HasPlus.plus (A x) x_1) (Eq.trans (Arr.src_neg (f x).tgt.id) (Eq.trans (Ob.src_id (f x).tgt) (Arr.on_iff.mp h).right)))), Eq.trans (Arr.tgt_copair (f x) (-(f x).tgt.id)) (Arr.on_iff.mp h).right⟩))
  · refine .of_forall fun i => ?_
    rw [← (W i).η.cut_imT, ← (W i).η.cut_graphT]
    rfl
end Adm
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Coh.Plus.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Reg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

theorem deg_exact {D : W.C.Ob} (hf : (Sheet.Arr.On f A B)) (hg : (Sheet.Arr.On g B D))
    (e : Exact f g) (m : f.Mono) (h : W.Reg B X) :
    W.deg B X ≤ W.deg A ((W.η.arr f).comap X) + W.deg D ((W.η.arr g).map X) := by
  have le := W.charge_le_deg (show _ ≤ D.full by exact le_trans (Arr.map_le_full g (W.sat B X)) (Eq.mpr (congrArg (fun x => x.full ≤ D.full) (Arr.on_iff.mp hg).right) (le_refl D.full))) (h.eta_map_sat hg.src)
  apply le_trans _ (add_le_add le_rfl le)
  rw [deg, deg, h.sat_comap hf, W.charge.comap_mono_arr m, e.eq, inf_comm, add_comm]
  exact (W.charge.map g (by exact le_trans (Reg.sat_le h) (Eq.mpr (congrArg (fun x => B.full ≤ x.full) (Arr.on_iff.mp hg).left) (le_refl B.full)))).ge
variable {W}

theorem Saturated.box (h : W.Saturated A U) (k : W.Saturated B V) :
    W.Saturated ((Sheet.HasPlus.plus A B)) (A.box B U V) := by
  rw [Ob.box_eq]
  exact (h.comap (by exact Arr.on_iff.mpr ⟨Ob.src_fstP A B, Ob.tgt_fst A B⟩)).inf (k.comap (by exact Arr.on_iff.mpr ⟨Ob.src_sndP A B, Ob.tgt_snd A B⟩))

theorem Bundle.saturated_graph (h : W.Bundle B) (hf : (Sheet.Arr.On f A B)) :
    W.Saturated ((Sheet.HasPlus.plus A B)) f.graph := by
  rw [Arr.graph_eq_ker]; exact h.saturated_ker (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_copairP f (-f.tgt.id)) (Eq.trans (congrArg (fun x => HasPlus.plus x (-f.tgt.id).src) (Arr.on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus A x) (Eq.trans (Arr.src_neg f.tgt.id) (Eq.trans (Ob.src_id f.tgt) (Arr.on_iff.mp hf).right)))), Eq.trans (Arr.tgt_copair f (-f.tgt.id)) (Arr.on_iff.mp hf).right⟩)
namespace Reg

theorem left (h : W.Reg ((Sheet.HasPlus.plus A B)) X) : W.Bundle A := (W.bundle_plus.mp h.bundle).1

theorem right (h : W.Reg ((Sheet.HasPlus.plus A B)) X) : W.Bundle B := (W.bundle_plus.mp h.bundle).2
variable [W.Strict]

theorem le_plus (h : W.Reg ((Sheet.HasPlus.plus A B)) X) :
    X ≤ ((Sheet.HasPlus.plus (W.η.ob A) (W.η.ob B))).full := by
  rw [← W.η.ob_plusT]; exact h.le

theorem eta_box_sat (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (A.box B (W.sat A X) (W.sat B Y)) = (W.η.ob A).box (W.η.ob B) X Y := by
  (focus (rewrite [W.η.cut_boxT, h.eta_sat, k.eta_sat]; rotate_left; exact sat_le h; exact sat_le k; try with_reducible rfl))

theorem box (h : W.Reg A X) (k : W.Reg B Y) :
    W.Reg ((Sheet.HasPlus.plus A B)) ((W.η.ob A).box (W.η.ob B) X Y) :=
  (h.bundle.plus k.bundle).reg_of_eq (by exact le_trans (Ob.box_le_full (W.sat A X) (W.sat B Y)) (le_refl (A.plus B).full)) (h.eta_box_sat k)

theorem sat_box (h : W.Reg A X) (k : W.Reg B Y) :
    W.sat ((Sheet.HasPlus.plus A B)) ((W.η.ob A).box (W.η.ob B) X Y) = A.box B (W.sat A X) (W.sat B Y) :=
  (h.saturated.box k.saturated).sat_eq (h.eta_box_sat k)

theorem deg_box (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg ((Sheet.HasPlus.plus A B)) ((W.η.ob A).box (W.η.ob B) X Y) = W.deg A X + W.deg B Y := by
  (focus (rewrite [deg, h.sat_box k, W.charge.box, W.charge_sat, W.charge_sat]; rotate_left; exact sat_le h; exact sat_le k; try with_reducible rfl))

theorem map_fst (h : W.Reg ((Sheet.HasPlus.plus A B)) X) :
    W.Reg A (((W.η.ob A).fst (W.η.ob B)).map X) := by
  rw [← W.η.arr_fstT]; exact h.map h.left (by exact Arr.on_iff.mpr ⟨Ob.src_fstP A B, Ob.tgt_fst A B⟩)

theorem comap_inl (h : W.Reg ((Sheet.HasPlus.plus A B)) X) :
    W.Reg A (((W.η.ob A).inl (W.η.ob B)).comap X) := by
  rw [← W.η.arr_inlT]; exact h.comap h.left (by exact Arr.on_iff.mpr ⟨Ob.src_inl A B, Ob.tgt_inlP A B⟩)

theorem deg_le_inr_fst (h : W.Reg ((Sheet.HasPlus.plus A B)) X) :
    W.deg ((Sheet.HasPlus.plus A B)) X ≤
      W.deg B (((W.η.ob A).inr (W.η.ob B)).comap X) +
        W.deg A (((W.η.ob A).fst (W.η.ob B)).map X) := by
  rw [← W.η.arr_fstT, ← W.η.arr_inrT]
  exact W.deg_exact (by exact Arr.on_iff.mpr ⟨Ob.src_inr A B, Ob.tgt_inrP A B⟩) (by exact Arr.on_iff.mpr ⟨Ob.src_fstP A B, Ob.tgt_fst A B⟩) (A.shortExact_inr_fstP B).toExact (by exact Ob.mono_inrP A B) h

theorem map_snd (h : W.Reg ((Sheet.HasPlus.plus A B)) X) :
    W.Reg B (((W.η.ob A).snd (W.η.ob B)).map X) := by
  rw [← W.η.arr_sndT]; exact h.map h.right (by exact Arr.on_iff.mpr ⟨Ob.src_sndP A B, Ob.tgt_snd A B⟩)

theorem comap_inr (h : W.Reg ((Sheet.HasPlus.plus A B)) X) :
    W.Reg B (((W.η.ob A).inr (W.η.ob B)).comap X) := by
  rw [← W.η.arr_inrT]; exact h.comap h.right (by exact Arr.on_iff.mpr ⟨Ob.src_inr A B, Ob.tgt_inrP A B⟩)

theorem deg_le_inl_snd (h : W.Reg ((Sheet.HasPlus.plus A B)) X) :
    W.deg ((Sheet.HasPlus.plus A B)) X ≤
      W.deg A (((W.η.ob A).inl (W.η.ob B)).comap X) +
        W.deg B (((W.η.ob A).snd (W.η.ob B)).map X) := by
  rw [← W.η.arr_sndT, ← W.η.arr_inlT]
  exact W.deg_exact (by exact Arr.on_iff.mpr ⟨Ob.src_inl A B, Ob.tgt_inlP A B⟩) (by exact Arr.on_iff.mpr ⟨Ob.src_sndP A B, Ob.tgt_snd A B⟩) (A.shortExact_inl_sndP B).toExact (by exact Ob.mono_inlP A B) h

theorem map_inl (h : W.Reg A X) (b : W.Bundle B) :
    W.Reg ((Sheet.HasPlus.plus A B)) (((W.η.ob A).inl (W.η.ob B)).map X) := by
  rw [← Ob.box_bot_right]; exact h.box b.reg_bot

theorem sat_map_inl (h : W.Reg A X) (b : W.Bundle B) :
    W.sat ((Sheet.HasPlus.plus A B)) (((W.η.ob A).inl (W.η.ob B)).map X) =
      (A.inl B).map (W.sat A X) := by
  rw [← Ob.box_bot_right, h.sat_box b.reg_bot, b.sat_bot, Ob.box_bot_right]

theorem deg_map_inl (h : W.Reg A X) (b : W.Bundle B) :
    W.deg ((Sheet.HasPlus.plus A B)) (((W.η.ob A).inl (W.η.ob B)).map X) = W.deg A X := by
  rw [← Ob.box_bot_right, h.deg_box b.reg_bot, b.deg_bot, add_zero]

theorem comap_fst (h : W.Reg A X) (b : W.Bundle B) :
    W.Reg ((Sheet.HasPlus.plus A B)) (((W.η.ob A).fst (W.η.ob B)).comap X) := by
  rw [← Ob.box_full_right]; exact h.box b.reg_full

theorem sat_comap_fst (h : W.Reg A X) (b : W.Bundle B) :
    W.sat ((Sheet.HasPlus.plus A B)) (((W.η.ob A).fst (W.η.ob B)).comap X) =
      (A.fst B).comap (W.sat A X) := by
  rw [← Ob.box_full_right, h.sat_box b.reg_full, W.sat_full, Ob.box_full_right]

theorem deg_comap_fst (h : W.Reg A X) (b : W.Bundle B) :
    W.deg ((Sheet.HasPlus.plus A B)) (((W.η.ob A).fst (W.η.ob B)).comap X) = W.deg A X + W.d B := by
  rw [← Ob.box_full_right, h.deg_box b.reg_full, W.deg_full]

theorem map_inr (h : W.Reg B X) (b : W.Bundle A) :
    W.Reg ((Sheet.HasPlus.plus A B)) (((W.η.ob A).inr (W.η.ob B)).map X) := by
  rw [← Ob.box_bot_left]; exact b.reg_bot.box h

theorem sat_map_inr (h : W.Reg B X) (b : W.Bundle A) :
    W.sat ((Sheet.HasPlus.plus A B)) (((W.η.ob A).inr (W.η.ob B)).map X) =
      (A.inr B).map (W.sat B X) := by
  rw [← Ob.box_bot_left, b.reg_bot.sat_box h, b.sat_bot, Ob.box_bot_left]

theorem deg_map_inr (h : W.Reg B X) (b : W.Bundle A) :
    W.deg ((Sheet.HasPlus.plus A B)) (((W.η.ob A).inr (W.η.ob B)).map X) = W.deg B X := by
  rw [← Ob.box_bot_left, b.reg_bot.deg_box h, b.deg_bot, zero_add]

theorem comap_snd (h : W.Reg B X) (b : W.Bundle A) :
    W.Reg ((Sheet.HasPlus.plus A B)) (((W.η.ob A).snd (W.η.ob B)).comap X) := by
  rw [← Ob.box_full_left]; exact b.reg_full.box h

theorem sat_comap_snd (h : W.Reg B X) (b : W.Bundle A) :
    W.sat ((Sheet.HasPlus.plus A B)) (((W.η.ob A).snd (W.η.ob B)).comap X) =
      (A.snd B).comap (W.sat B X) := by
  rw [← Ob.box_full_left, b.reg_full.sat_box h, W.sat_full, Ob.box_full_left]

theorem deg_comap_snd (h : W.Reg B X) (b : W.Bundle A) :
    W.deg ((Sheet.HasPlus.plus A B)) (((W.η.ob A).snd (W.η.ob B)).comap X) = W.deg B X + W.d A := by
  rw [← Ob.box_full_left, b.reg_full.deg_box h, W.deg_full, add_comm]
end Reg
variable (W) [W.Strict]

theorem reg_box_iff (x : X ≤ (W.η.ob A).full) (y : Y ≤ (W.η.ob B).full) :
    W.Reg ((Sheet.HasPlus.plus A B)) ((W.η.ob A).box (W.η.ob B) X Y) ↔ W.Reg A X ∧ W.Reg B Y := by
  refine ⟨fun h => ⟨?_,?_⟩, fun h => h.1.box h.2⟩
  · simpa only [Ob.map_fst_box, inf_eq_left.mpr x] using h.map_fst
  · simpa only [Ob.map_snd_box, inf_eq_left.mpr y] using h.map_snd

theorem reg_graph (hf : (Sheet.Arr.On f A B)) (a : W.Bundle A) (b : W.Bundle B) :
    W.Reg ((Sheet.HasPlus.plus A B)) (W.η.arr f).graph :=
  (a.plus b).reg_of_eq hf.graph_le_full (W.η.cut_graphT f)

theorem sat_graph (hf : (Sheet.Arr.On f A B)) (b : W.Bundle B) :
    W.sat ((Sheet.HasPlus.plus A B)) (W.η.arr f).graph = f.graph :=
  (b.saturated_graph hf).sat_eq (W.η.cut_graphT f)

theorem deg_graph (hf : (Sheet.Arr.On f A B)) (b : W.Bundle B) :
    W.deg ((Sheet.HasPlus.plus A B)) (W.η.arr f).graph = W.d A := by
  rw [deg, W.sat_graph hf b, W.charge.graph, W.charge_obj, hf.src]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- Cat.Tensor.RectTemplate.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet

structure RectTemplate (C : Sheet) [C.Tensor] where
  op : C.Ob → C.Ob → C.Cut → C.Cut → C.Cut
  unit {X : C.Ob} {U : C.Cut} : U ≤ X.full → op X 1 U (1 : C.Ob).full = U
  assoc {X Y Z : C.Ob} {U V W : C.Cut} :
    U ≤ X.full → V ≤ Y.full → W ≤ Z.full →
    op (X*Y) Z (op X Y U V) W = op X (Y*Z) U (op Y Z V W)
  full (X Y) : op X Y X.full Y.full = (X*Y).full
  sup {X Y : C.Ob} {U V W : C.Cut} :
    U ≤ X.full → V ≤ X.full → W ≤ Y.full →
    op X Y (U ⊔ V) W = op X Y U W ⊔ op X Y V W
  map {f g : C.Arr} {U V : C.Cut} :
    U ≤ f.src.full → V ≤ g.src.full →
    (f*g).map (op f.src g.src U V) = op f.tgt g.tgt (f.map U) (g.map V)
  swap {X Y : C.Ob} {U V : C.Cut} :
    U ≤ X.full → V ≤ Y.full → (X.swap Y).map (op X Y U V) = op Y X V U
namespace RectTemplate
open Ob Arr Cut
variable {C : Sheet} [C.Tensor]
  (t : C.RectTemplate)
  {X Y : C.Ob} {U V W : C.Cut}

theorem le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    t.op X Y U V ≤ (X*Y).full := by
  rw [← t.swap hv hu, ← tgt_swap Y X]
  exact map_le_full ..

theorem unit_left (hu : U ≤ X.full) : t.op 1 X (1 : C.Ob).full U = U := by
  rw [← t.swap hu le_rfl, t.unit hu, swap_one_right, map_id, inf_of_le_left hu]

theorem bot_left (X : C.Ob) (hv : V ≤ Y.full) : t.op X Y ⊥ V = ⊥ := by
  have h := t.map (f := X.zero X) (g := Y.id) bot_le hv
  rw [zero_mul_arr, map_zero_arr, map_zero_arr, map_id, inf_of_le_left hv] at h
  exact h.symm

theorem bot_right (hu : U ≤ X.full) (Y : C.Ob) : t.op X Y U ⊥ = ⊥ := by
  rw [← t.swap bot_le hu, t.bot_left _ hu, map_bot]

theorem sup_right (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    t.op X Y U (V ⊔ W) = t.op X Y U V ⊔ t.op X Y U W := by
  rw [← t.swap (sup_le hv hw) hu, t.sup hv hw hu, map_sup, t.swap hv hu, t.swap hw hu]

def product (U V : C.Cut) : C.Cut :=
  extend (fun X P => extend (fun Y Q => t.op X Y P Q) V) U

private theorem extend_bot_left (V : C.Cut) (X : C.Ob) :
    extend (fun Y Q => t.op X Y ⊥ Q) V = ⊥ := by
  apply bot_unique
  exact Finset.sup_le fun Y _ => (t.bot_left X (Y := Y) inf_le_right).le

theorem product_le :
    t.product U V ≤ W ↔
    ∀ X Y, t.op X Y (U ⊓ X.full) (V ⊓ Y.full) ≤ W := by
  rw [product, extend_le _ (t.extend_bot_left V)]
  apply forall_congr'
  intro X
  exact extend_le _ (t.bot_right inf_le_right)

theorem product_single (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    t.product U V = t.op X Y U V := by
  rw [product, extend_single _ (t.extend_bot_left V) _ hu]
  exact extend_single _ (t.bot_right hu) _ hv

theorem bot_product (V : C.Cut) : t.product ⊥ V = ⊥ := extend_bot _

theorem product_bot (U : C.Cut) : t.product U ⊥ = ⊥ := by
  apply bot_unique
  rw [product_le]
  intro X Y
  rw [bot_inf_eq, t.bot_right inf_le_right]

theorem sup_product (U V W : C.Cut) :
    t.product (U ⊔ V) W = t.product U W ⊔ t.product V W := by
  apply eq_of_forall_ge_iff
  intro T
  rw [sup_le_iff, product_le, product_le, product_le, ← forall_and]
  apply forall_congr'
  intro X
  rw [← forall_and]
  apply forall_congr'
  intro Y
  rw [sup_inf_full_distrib, t.sup inf_le_right inf_le_right inf_le_right, sup_le_iff]

theorem product_sup (U V W : C.Cut) :
    t.product U (V ⊔ W) = t.product U V ⊔ t.product U W := by
  apply eq_of_forall_ge_iff
  intro T
  rw [sup_le_iff, product_le, product_le, product_le, ← forall_and]
  apply forall_congr'
  intro X
  rw [← forall_and]
  apply forall_congr'
  intro Y
  rw [sup_inf_full_distrib, t.sup_right inf_le_right inf_le_right inf_le_right, sup_le_iff]

theorem product_assoc (U V W : C.Cut) :
    t.product (t.product U V) W = t.product U (t.product V W) := by
  induction U using induction_sup with
  | sup _ _ ih₁ ih₂ => rw [sup_product, sup_product, sup_product, ih₁, ih₂]
  | single X U hu =>
    induction V using induction_sup with
    | sup _ _ ih₁ ih₂ =>
      rw [product_sup, sup_product, sup_product, product_sup, ih₁, ih₂]
    | single Y V hv =>
      induction W using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [product_sup, product_sup, product_sup, ih₁, ih₂]
      | single Z W hw =>
        rw [t.product_single hu hv, t.product_single hv hw,
            t.product_single (t.le_full hu hv) hw,
            t.product_single hu (t.le_full hv hw), t.assoc hu hv hw]

abbrev rectangle : C.Rectangle where
  cutMonoid := {
    mul := t.product
    one := (1 : C.Ob).full
    mul_assoc := t.product_assoc
    one_mul := by
      intro U
      change t.product (1 : C.Ob).full U = _
      induction U using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [product_sup, ih₁, ih₂]
      | single _ _ hu => rw [t.product_single le_rfl hu, t.unit_left hu]
    mul_one := by
      intro U
      change t.product U (1 : C.Ob).full = _
      induction U using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [sup_product, ih₁, ih₂]
      | single _ _ hu => rw [t.product_single hu le_rfl, t.unit hu]
  }
  full_one := rfl
  full_mul X Y := by
    change _ = t.product X.full Y.full
    rw [t.product_single le_rfl le_rfl, t.full]
  bot_mul := t.bot_product
  mul_bot := t.product_bot
  sup_mul := t.sup_product
  mul_sup := t.product_sup
  map_mul {f g U V} hu hv := by
    change (f*g).map (t.product U V) = t.product (f.map U) (g.map V)
    rw [t.product_single hu hv, t.product_single (map_le_full ..) (map_le_full ..), t.map hu hv]
  map_swap {X Y U V} hu hv := by
    change (X.swap Y).map (t.product U V) = t.product V U
    rw [t.product_single hu hv, t.product_single hv hu, t.swap hu hv]

theorem mul_eq (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    letI := t.rectangle
    U * V = t.op X Y U V :=
  t.product_single hu hv
end RectTemplate
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end
