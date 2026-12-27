import Conjectures.Bsd.PortNeutralUnitary.A03

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Maps.PP.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr
variable {C D E : Sheet} (F : C.Map D)
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}
section
variable [F.PP]

@[simp] theorem cut_bot : F.cut ⊥ = ⊥ := PP.bot

theorem cut_sup (U V : C.Cut) : F.cut (U ⊔ V) = F.cut U ⊔ F.cut V := PP.sup _ _

theorem cut_finset_sup {ι : Type*} (s : Finset ι) (U : ι → C.Cut) :
    F.cut (s.sup U) = s.sup (fun i => F.cut (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp [cut_sup, ih]

@[simp] theorem cut_full (d : F.Dom X) : F.cut X.full = (F.ob X).full := PP.full X d

theorem cut_mono : Monotone F.cut := by
  intro U V h
  rw [← sup_eq_right, ← cut_sup, sup_eq_right.mpr h]

theorem cut_le_full (d : F.Dom X) (u : U ≤ X.full) : F.cut U ≤ (F.ob X).full := by
  rw [← F.cut_full d]; exact F.cut_mono u

theorem cut_le_src (d : F.Dom f.src) (u : U ≤ f.src.full) :
    F.cut U ≤ (F.arr f).src.full := by rw [Sheet.Map.src_arr]; exact cut_le_full F d u

theorem cut_le_tgt (d : F.Dom f.tgt) (u : U ≤ f.tgt.full) :
    F.cut U ≤ (F.arr f).tgt.full := by rw [Sheet.Map.tgt_arr]; exact cut_le_full F d u

theorem cut_inf (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V := PP.inf _ _ d u v

theorem cut_map (d : F.Dom f.src) (e : F.Dom f.tgt) (u : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) := PP.map _ _ d e u

theorem cut_comap (d : F.Dom f.src) (e : F.Dom f.tgt) (u : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) := PP.comap _ _ d e u

theorem cut_im (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.im = (F.arr f).im := by (focus (rewrite [im, cut_map, cut_full, map_full]; rotate_left; exact F.src_arr f; exact d; exact d; exact e; exact le_refl f.src.full; try with_reducible rfl))

theorem cut_ker (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.ker = (F.arr f).ker := by (focus (rewrite [ker, cut_comap, cut_bot, comap_bot]; rotate_left; exact d; exact e; exact Cut.wt_bot_le f.tgt.full; try with_reducible rfl))

instance (priority := 100) : F.MidExact where
  mid h d e k := by
    have m := h.mid
    exact ⟨by (expose_names; exact Eq.trans (Eq.trans (F.tgt_arr f_1) (congrArg (fun x => F.5 x) m)) (Eq.symm (F.src_arr g_1))), by rw [← cut_im F d e, h.eq, cut_ker F (m ▸ e) k]⟩
end

theorem exact_arr [F.MidExact] (h : Exact f g)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    Exact (F.arr f) (F.arr g) := MidExact.mid h d e k

theorem shortExact_arr [F.ExactOn] (h : ShortExact f g)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    ShortExact (F.arr f) (F.arr g) := ExactOn.short h d e k

theorem mono_arr [F.MidExact] (h : f.Mono) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Mono := by
  have k : Exact (f.src.zero f.src) f := ⟨rfl, by rw [im_zero, h.ker]⟩
  rw [Mono, ← (F.exact_arr k d d e).eq, F.arr_zero d d, im_zero]

theorem epi_arr [F.MidExact] (h : f.Epi) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Epi := by
  have k : Exact f (f.tgt.zero f.tgt) := ⟨rfl, by rw [ker_zero, h.im]⟩
  rw [Epi, (F.exact_arr k d e e).eq, F.arr_zero e e, ker_zero, Sheet.Map.tgt_arr]

instance (priority := 100) [F.MidExact] : F.ExactOn where
  short h d e k := ⟨F.exact_arr h.toExact d e k, F.mono_arr h.mono d e,
    F.epi_arr h.epi (h.mid ▸ e) k⟩
namespace Link
variable {F}

theorem im_arr (l m : F.Link) (h : f.src = l.src) :
    (l.arr m f).im = m.iso.map (F.arr f).im := by
  (focus (rewrite [arr, im_comp, Epi.im_comp]; rotate_left; exact Iso.epi (Iso.inv l.isIso); exact Eq.trans (Eq.trans (tgt_inv l.iso) (src_iso l)) (Eq.symm (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) h))); try with_reducible rfl))

theorem ker_arr (l m : F.Link) (h : (Arr.On f l.src m.src)) :
    (l.arr m f).ker = l.iso.map (F.arr f).ker := by
  (focus (rewrite [arr, Mono.ker_comp, ker_comp, Iso.comap_inv]; rotate_left; exact l.isIso; exact Eq.trans (Eq.trans (tgt_inv l.iso) (src_iso l)) (Eq.symm (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp h).left))); exact Iso.mono m.isIso; exact Eq.trans (Eq.trans (tgt_comp (F.arr f) l.iso.inv) (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp h).right))) (Eq.symm (src_iso m)); try with_reducible rfl))

private theorem exact_arr_aux (l m n : F.Link) (hf : (Arr.On f l.src m.src))
    (hg : (Arr.On g m.src n.src)) (h : Exact (F.arr f) (F.arr g)) :
    Exact (l.arr m f) (m.arr n g) :=
  ⟨by exact Eq.trans (tgt_arr l m f) (Eq.symm (src_arr m n g)), by (focus (rewrite [im_arr, ker_arr, h.eq]; rotate_left; exact on_iff.mpr ⟨(on_iff.mp hg).left, (on_iff.mp hg).right⟩; exact (on_iff.mp hf).left; try with_reducible rfl))⟩

theorem exact_arr [F.MidExact] (l m n : F.Link) (hf : (Arr.On f l.src m.src))
    (hg : (Arr.On g m.src n.src)) (h : Exact f g) :
    Exact (l.arr m f) (m.arr n g) :=
  exact_arr_aux l m n hf hg (F.exact_arr h (by exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).left) l.dom) (by exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).right) m.dom) (by exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hg).right) n.dom))

theorem shortExact_arr [F.ExactOn] (l m n : F.Link) (hf : (Arr.On f l.src m.src))
    (hg : (Arr.On g m.src n.src)) (h : ShortExact f g) :
    ShortExact (l.arr m f) (m.arr n g) := by
  have k := F.shortExact_arr h (by exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).left) l.dom) (by exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).right) m.dom) (by exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hg).right) n.dom)
  have := k.mono
  have := k.epi
  exact ⟨exact_arr_aux l m n hf hg k.toExact, by unfold arr; (expose_names; exact Mono.comp (Iso.mono m.isIso) (Mono.comp this_1 (Iso.mono (Iso.inv l.isIso)) (Eq.trans (Eq.trans (tgt_inv l.iso) (src_iso l)) (Eq.symm (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).left))))) (Eq.trans (Eq.trans (tgt_comp (F.arr f) l.iso.inv) (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).right))) (Eq.symm (src_iso m)))), by unfold arr; exact Epi.comp (Iso.epi n.isIso) (Epi.comp this (Iso.epi (Iso.inv m.isIso)) (Eq.trans (Eq.trans (tgt_inv m.iso) (src_iso m)) (Eq.symm (Eq.trans (F.src_arr g) (congrArg (fun x => F.5 x) (on_iff.mp hg).left))))) (Eq.trans (Eq.trans (tgt_comp (F.arr g) m.iso.inv) (Eq.trans (F.tgt_arr g) (congrArg (fun x => F.5 x) (on_iff.mp hg).right))) (Eq.symm (src_iso n)))⟩

theorem mono_arr [F.MidExact] (l m : F.Link) (hf : (Arr.On f l.src m.src))
    (h : f.Mono) : (l.arr m f).Mono := by unfold arr; exact Mono.comp (Iso.mono m.isIso) (Mono.comp (Map.mono_arr F h (Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).left) l.dom) (Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).right) m.dom)) (Iso.mono (Iso.inv l.isIso)) (Eq.trans (Eq.trans (tgt_inv l.iso) (src_iso l)) (Eq.symm (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).left))))) (Eq.trans (Eq.trans (tgt_comp (F.arr f) l.iso.inv) (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).right))) (Eq.symm (src_iso m)))

theorem epi_arr [F.MidExact] (l m : F.Link) (hf : (Arr.On f l.src m.src))
    (h : f.Epi) : (l.arr m f).Epi := by unfold arr; exact Epi.comp (Iso.epi m.isIso) (Epi.comp (Map.epi_arr F h (Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).left) l.dom) (Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).right) m.dom)) (Iso.epi (Iso.inv l.isIso)) (Eq.trans (Eq.trans (tgt_inv l.iso) (src_iso l)) (Eq.symm (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).left))))) (Eq.trans (Eq.trans (tgt_comp (F.arr f) l.iso.inv) (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).right))) (Eq.symm (src_iso m)))
variable [F.PP]

theorem cut_le_full (l : F.Link) (U : C.Cut) : l.cut U ≤ l.tgt.full := by
  unfold Link.cut; exact le_trans (map_le_full l.iso (F.cut (U ⊓ l.src.full))) (Eq.mpr (congrArg (fun x => x.full ≤ l.tgt.full) (tgt_iso l)) (le_refl l.tgt.full))

theorem cut_inf_src (l : F.Link) (U : C.Cut) : l.cut (U ⊓ l.src.full) = l.cut U := by
  simp [Link.cut]

theorem cut_eq (l : F.Link) (h : U ≤ l.src.full) : l.cut U = l.iso.map (F.cut U) := by
  rw [Link.cut, inf_eq_left.mpr h]

@[simp] theorem cut_bot (l : F.Link) : l.cut ⊥ = ⊥ := by simp [Link.cut]

theorem cut_sup (l : F.Link) (U V : C.Cut) :
    l.cut (U ⊔ V) = l.cut U ⊔ l.cut V := by
  unfold Link.cut
  rw [Cut.sup_inf_full_distrib, F.cut_sup, map_sup]

theorem cut_mono (l : F.Link) : Monotone l.cut := by
  intro U V h
  rw [← sup_eq_right, ← cut_sup, sup_eq_right.mpr h]

theorem cut_finset_sup {ι : Type*} (l : F.Link) (s : Finset ι) (U : ι → C.Cut) :
    l.cut (s.sup U) = s.sup (fun i => l.cut (U i)) := by
  unfold Link.cut
  rw [Cut.finset_sup_inf_full_distrib, F.cut_finset_sup, map_finset_sup]

theorem cut_inf (l : F.Link) (U V : C.Cut) :
    l.cut (U ⊓ V) = l.cut U ⊓ l.cut V := by
  unfold Link.cut
  (focus (rewrite [← Mono.map_inf, ← F.cut_inf l.dom, inf_inf_inf_comm U _ V, inf_idem]; rotate_left; exact inf_le_right; exact inf_le_right; exact Iso.mono l.isIso; try with_reducible rfl))

@[simp] theorem cut_full (l : F.Link) : l.cut l.src.full = l.tgt.full := by
  (focus (rewrite [cut_eq, F.cut_full, map_full, Epi.im, tgt_iso]; rotate_left; exact Iso.epi l.isIso; exact src_iso l; exact l.dom; exact le_refl l.src.full; try with_reducible rfl))

theorem cut_full_of (l : F.Link) (h : X = l.src) :
    l.cut X.full = l.tgt.full := h ▸ cut_full l

theorem comap_cut (l : F.Link) (U : C.Cut) :
    l.iso.comap (l.cut U) = F.cut (U ⊓ l.src.full) := by
  (focus (rewrite [Link.cut, Mono.comap_map]; rotate_left; exact Iso.mono l.isIso; exact Eq.mpr (congrArg (fun x => F.cut (U ⊓ l.src.full) ≤ x.full) (src_iso l)) (Map.cut_le_full F l.dom inf_le_right); try with_reducible rfl))

theorem cut_map (l m : F.Link) (U : C.Cut) (h : (Arr.On f l.src m.src)) :
    m.cut (f.map U) = (l.arr m f).map (l.cut U) := by
  (focus (rewrite [cut_eq, Link.cut, ← map_comp, arr_iso, map_comp, ← F.cut_map, ← h.src, map_inf_src]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp h).left) l.dom; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp h).right) m.dom; exact le_trans inf_le_right (Eq.mpr (congrArg (fun x => l.src.full ≤ x.full) (on_iff.mp h).left) (le_refl l.src.full)); exact (on_iff.mp h).left; exact le_trans (map_le_full f U) (Eq.mpr (congrArg (fun x => x.full ≤ m.src.full) (on_iff.mp h).right) (le_refl m.src.full)); try with_reducible rfl))

theorem cut_comap (l m : F.Link) (U : C.Cut) (h : (Arr.On f l.src m.src)) :
    l.cut (f.comap U) = (l.arr m f).comap (m.cut U) := by
  apply (l.isIso.epi.comap_inj (by exact le_trans (cut_le_full l (f.comap U)) (Eq.mpr (congrArg (fun x => l.tgt.full ≤ x.full) (tgt_iso l)) (le_refl l.tgt.full))) (by exact le_trans (comap_le_full (arr l m f) (m.cut U)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ l.iso.tgt.full) (src_arr l m f)) (congrArg (fun x => l.tgt.full ≤ x.full) (tgt_iso l))) (le_refl l.tgt.full)))).mp
  (focus (rewrite [comap_cut, inf_eq_left.mpr, ← comap_comp, arr_iso, comap_comp, comap_cut,
    ← F.cut_comap, ← h.tgt, comap_inf_tgt]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp h).left) l.dom; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp h).right) m.dom; exact le_trans inf_le_right (Eq.mpr (congrArg (fun x => m.src.full ≤ x.full) (on_iff.mp h).right) (le_refl m.src.full)); exact Eq.trans (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp h).right)) (Eq.symm (src_iso m)); exact (on_iff.mp h).left; exact Eq.trans (tgt_iso l) (Eq.symm (src_arr l m f)); exact le_trans (comap_le_full f U) (Eq.mpr (congrArg (fun x => x.full ≤ l.src.full) (on_iff.mp h).left) (le_refl l.src.full)); try with_reducible rfl))

theorem cut_im (l m : F.Link) (h : (Arr.On f l.src m.src)) :
    m.cut f.im = (l.arr m f).im := by
  (focus (rewrite [cut_eq, F.cut_im, im_arr]; rotate_left; exact (on_iff.mp h).left; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp h).left) l.dom; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp h).right) m.dom; exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ m.src.full) (on_iff.mp h).right) (le_refl m.src.full)); try with_reducible rfl))

theorem cut_ker (l m : F.Link) (h : (Arr.On f l.src m.src)) :
    l.cut f.ker = (l.arr m f).ker := by
  (focus (rewrite [cut_eq, F.cut_ker, ker_arr]; rotate_left; exact on_iff.mpr ⟨(on_iff.mp h).left, (on_iff.mp h).right⟩; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp h).left) l.dom; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp h).right) m.dom; exact le_trans (ker_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ l.src.full) (on_iff.mp h).left) (le_refl l.src.full)); try with_reducible rfl))

theorem cmp_cut (l m : F.Link) (U : C.Cut) (h : l.src = m.src) :
    (l.cmp m).map (l.cut U) = m.cut U := by
  unfold Link.cut
  (focus (rewrite [← map_comp, cmp_iso, h]; rotate_left; exact h; try with_reducible rfl))

theorem cut_box (l m : F.Link) (U V : C.Cut) (h : X = l.src) (k : Y = m.src) :
    ((HasPlus.plus l m)).cut (X.box Y U V) = l.tgt.box m.tgt (l.cut U) (m.cut V) := by
  (focus (rewrite [box, cut_sup, cut_map l, cut_map m, arr_inl_of, arr_inr_of, box]; rotate_left; exact h; exact k; exact h; exact k; exact on_iff.mpr ⟨Eq.trans (src_inr X Y) k, Eq.trans (Eq.trans (tgt_inrP X Y) (Eq.trans (congrArg (fun x => HasPlus.plus x Y) h) (congrArg (fun x => HasPlus.plus l.src x) k))) (Eq.symm (src_plusP l m))⟩; exact on_iff.mpr ⟨Eq.trans (src_inl X Y) h, Eq.trans (Eq.trans (tgt_inlP X Y) (Eq.trans (congrArg (fun x => HasPlus.plus x Y) h) (congrArg (fun x => HasPlus.plus l.src x) k))) (Eq.symm (src_plusP l m))⟩; try with_reducible rfl))

theorem cut_graph (l m : F.Link) (h : (Arr.On f l.src m.src)) :
    ((HasPlus.plus l m)).cut f.graph = (l.arr m f).graph := by
  (focus (rewrite [graph, cut_im l, arr_pair, arr_id_of, graph, src_arr]; rotate_left; exact (on_iff.mp h).left; exact on_iff.mpr ⟨Eq.trans (src_id f.src) (on_iff.mp h).left, Eq.trans (tgt_id f.src) (on_iff.mp h).left⟩; exact on_iff.mpr ⟨(on_iff.mp h).left, (on_iff.mp h).right⟩; exact on_iff.mpr ⟨Eq.trans (src_pair f.src.id f) (Eq.trans (src_id f.src) (on_iff.mp h).left), Eq.trans (Eq.trans (tgt_pairP f.src.id f) (Eq.trans (congrArg (fun x => HasPlus.plus x f.tgt) (Eq.trans (tgt_id f.src) (on_iff.mp h).left)) (congrArg (fun x => HasPlus.plus l.src x) (on_iff.mp h).right))) (Eq.symm (src_plusP l m))⟩; try with_reducible rfl))
end Link
section
variable [F.PP]

theorem link_cut (d : F.Dom X) (u : U ≤ X.full) : (F.link X).cut U = F.cut U := by
  (focus (rewrite [Link.cut_eq, iso_link, map_id, inf_eq_left.mpr]; rotate_left; exact cut_le_full F d u; exact d; exact le_trans u (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_link F d)) (le_refl X.full)); try with_reducible rfl))

theorem addator_box (d : F.Dom X) (e : F.Dom Y) (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.addator X Y).map (F.cut (X.box Y U V)) =
      (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) := by
  (focus (rewrite [← iso_plus_link, ← Link.cut_eq, Link.cut_box, link_cut, link_cut, tgt_link, tgt_link]; rotate_left; exact e; exact d; exact e; exact v; exact d; exact u; exact Eq.symm (src_link F d); exact Eq.symm (src_link F e); exact le_trans (box_le_full U V) (Eq.mpr (congrArg (fun x => (X.plus Y).full ≤ x.full) (Eq.trans (Link.src_plusP (link F X) (link F Y)) (Eq.trans (congrArg (fun x => HasPlus.plus x (link F Y).src) (src_link F d)) (congrArg (fun x => HasPlus.plus X x) (src_link F e))))) (le_refl (X.plus Y).full)); exact d; exact e; try with_reducible rfl))

theorem addator_graph (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.addator f.src f.tgt).map (F.cut f.graph) = (F.arr f).graph := by
  (focus (rewrite [← iso_plus_link, ← Link.cut_eq, Link.cut_graph, link_arr]; rotate_left; exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; exact d; exact e; exact on_iff.mpr ⟨Eq.symm (src_link F d), Eq.symm (src_link F e)⟩; exact le_trans (graph_le_full f) (Eq.mpr (congrArg (fun x => (f.src.plus f.tgt).full ≤ x.full) (Eq.trans (Link.src_plusP (link F f.src) (link F f.tgt)) (Eq.trans (congrArg (fun x => HasPlus.plus x (link F f.tgt).src) (src_link F d)) (congrArg (fun x => HasPlus.plus f.src x) (src_link F e))))) (le_refl (f.src.plus f.tgt).full)); exact d; exact e; try with_reducible rfl))
variable [F.StrictAdd]

theorem cut_box (d : F.Dom X) (e : F.Dom Y) (u : U ≤ X.full) (v : V ≤ Y.full) :
    F.cut (X.box Y U V) = (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) := by
  (focus (rewrite [box, cut_sup, cut_map, cut_map, arr_inl, arr_inr, box]; rotate_left; exact d; exact e; exact d; exact e; exact Eq.mpr (congrArg (fun x => F.1 x) (src_inr X Y)) e; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_inrP X Y)) (F.dom_plus d e); exact le_trans v (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (src_inr X Y)) (le_refl Y.full)); exact Eq.mpr (congrArg (fun x => F.1 x) (src_inl X Y)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_inlP X Y)) (F.dom_plus d e); exact le_trans u (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_inl X Y)) (le_refl X.full)); try with_reducible rfl))

theorem cut_graph (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.graph = (F.arr f).graph := by
  (focus (rewrite [graph, cut_im, arr_pair, arr_id, graph, Sheet.Map.src_arr]; rotate_left; exact d; exact src_id f.src; exact Eq.mpr (congrArg (fun x => F.1 x) (src_id f.src)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_id f.src)) d; exact e; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_pair f.src.id f) (src_id f.src))) d; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_pairP f.src.id f) (congrArg (fun x => HasPlus.plus x f.tgt) (tgt_id f.src)))) (F.dom_plus d e); try with_reducible rfl))
end
section
variable (P : C.Ob → Prop) [AdditiveDomain P]

instance : (inclusion P).PP where
  cut U := U
  bot := rfl
  sup _ _ := rfl
  full _ _ := rfl
  inf _ _ _ _ _ _ := rfl
  map _ _ _ _ _ := rfl
  comap _ _ _ _ _ := rfl

@[simp] theorem inclusion_cut (U) : (inclusion P).cut U = U := rfl
end
section
variable (G : D.Map E)

instance [F.ExactOn] [G.ExactOn] : (G.comp F).ExactOn where
  short h d e k := G.shortExact_arr (F.shortExact_arr h d.1 e.1 k.1) (by (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.src_arr f_1)) ((comp_dom G F f_1.src).mp d).right)) (by (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.tgt_arr f_1)) ((comp_dom G F f_1.tgt).mp e).right)) (by (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.tgt_arr g_1)) ((comp_dom G F g_1.tgt).mp k).right))

instance [F.MidExact] [G.MidExact] : (G.comp F).MidExact where
  mid h d e k := G.exact_arr (F.exact_arr h d.1 e.1 k.1) (by (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.src_arr f_1)) ((comp_dom G F f_1.src).mp d).right)) (by (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.tgt_arr f_1)) ((comp_dom G F f_1.tgt).mp e).right)) (by (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.tgt_arr g_1)) ((comp_dom G F g_1.tgt).mp k).right))

instance [F.PP] [G.PP] : (G.comp F).PP where
  cut U := G.cut (F.cut U)
  bot := by simp
  sup _ _ := by simp [cut_sup]
  full _ d := by (focus (rewrite [F.cut_full, G.cut_full, comp_ob]; rotate_left; (expose_names; exact ((comp_dom G F x).mp d).right); (expose_names; exact ((comp_dom G F x).mp d).left); try with_reducible rfl))
  inf _ _ _ d _ _ := by (focus (rewrite [F.cut_inf d.1, G.cut_inf d.2]; rotate_left; (expose_names; exact cut_le_full F ((comp_dom G F x_2).mp d).left h); (expose_names; exact cut_le_full F ((comp_dom G F x_2).mp d).left h_1); (expose_names; exact h); (expose_names; exact h_1); try with_reducible rfl))
  map _ _ _ _ _ := by (focus (rewrite [F.cut_map, G.cut_map, comp_arr]; rotate_left; (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.src_arr x)) ((comp_dom G F x.src).mp h).right); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.tgt_arr x)) ((comp_dom G F x.tgt).mp h_1).right); (expose_names; exact cut_le_src F ((comp_dom G F x.src).mp h).left h_2); (expose_names; exact ((comp_dom G F x.src).mp h).left); (expose_names; exact ((comp_dom G F x.tgt).mp h_1).left); (expose_names; exact h_2); try with_reducible rfl))
  comap _ _ _ _ _ := by (focus (rewrite [F.cut_comap, G.cut_comap, comp_arr]; rotate_left; (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.src_arr x)) ((comp_dom G F x.src).mp h).right); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.tgt_arr x)) ((comp_dom G F x.tgt).mp h_1).right); (expose_names; exact cut_le_tgt F ((comp_dom G F x.tgt).mp h_1).left h_2); (expose_names; exact ((comp_dom G F x.src).mp h).left); (expose_names; exact ((comp_dom G F x.tgt).mp h_1).left); (expose_names; exact h_2); try with_reducible rfl))

@[simp] theorem comp_cut (G : D.Map E) (F : C.Map D) [F.PP] [G.PP] (U) :
    (G.comp F).cut U = G.cut (F.cut U) := rfl
end

structure PPData where
  cut : C.Ob → C.Cut → D.Cut
  bot {X : C.Ob} : F.Dom X → cut X ⊥ = ⊥
  full {X : C.Ob} : F.Dom X → cut X X.full = (F.ob X).full
  sup {X : C.Ob} {U V : C.Cut} : F.Dom X → U ≤ X.full → V ≤ X.full →
    cut X (U ⊔ V) = cut X U ⊔ cut X V
  inf {X : C.Ob} {U V : C.Cut} : F.Dom X → U ≤ X.full → V ≤ X.full →
    cut X (U ⊓ V) = cut X U ⊓ cut X V
  map {f : C.Arr} {U : C.Cut} : F.Dom f.src → F.Dom f.tgt → U ≤ f.src.full →
    cut f.tgt (f.map U) = (F.arr f).map (cut f.src U)
  comap {f : C.Arr} {U : C.Cut} : F.Dom f.src → F.Dom f.tgt → U ≤ f.tgt.full →
    cut f.src (f.comap U) = (F.arr f).comap (cut f.tgt U)
namespace PPData
variable {F} (p : F.PPData)
open Classical in
def piece (X : C.Ob) (U : C.Cut) : D.Cut := if F.Dom X then p.cut X U else ⊥

theorem piece_bot (X : C.Ob) : p.piece X ⊥ = ⊥ := by
  unfold piece
  split
  · exact p.bot (by assumption)
  · rfl

theorem extend_eq (d : F.Dom X) (u : U ≤ X.full) :
    Cut.extend p.piece U = p.cut X U := by
  rw [Cut.extend_single _ p.piece_bot _ u, piece, ite_eq_left d]

abbrev pp : F.PP where
  cut := Cut.extend p.piece
  bot := Cut.extend_bot _
  full _ d := by (focus (rewrite [p.extend_eq d, p.full d]; rotate_left; (expose_names; exact le_refl x.full); try with_reducible rfl))
  sup := Cut.extend_sup _ p.piece_bot (by
    intro X U V u v
    by_cases d : F.Dom X
    · simpa [piece, d] using p.sup d u v
    · simp [piece, d])
  inf _ _ _ d _ _ := by (focus (rewrite [p.extend_eq d, p.extend_eq d, p.extend_eq d, p.inf d]; rotate_left; (expose_names; exact h); (expose_names; exact h_1); (expose_names; exact h_1); (expose_names; exact h); (expose_names; exact le_trans inf_le_left h); try with_reducible rfl))
  map _ _ d e _ := by (focus (rewrite [p.extend_eq e, p.extend_eq d, p.map]; rotate_left; exact d; exact e; (expose_names; exact h); (expose_names; exact h); (expose_names; exact map_le_full x x_1); try with_reducible rfl))
  comap _ _ d e _ := by (focus (rewrite [p.extend_eq d, p.extend_eq e, p.comap]; rotate_left; exact d; exact e; (expose_names; exact h); (expose_names; exact h); (expose_names; exact comap_le_full x x_1); try with_reducible rfl))

theorem cut_eq (d : F.Dom X) (u : U ≤ X.full) :
    letI := p.pp
    F.cut U = p.cut X U := p.extend_eq d u
end PPData
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.Length.Map.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C D E : Sheet} {F : C.Map D} {G : D.Map E} [F.PP] [G.PP]
  {X : C.Ob} {U V : C.Cut} {f : C.Arr}
namespace Preserves
variable {q : C.Charge} {r : D.Charge} {s : E.Charge}
  (p : F.Preserves q r)
include p

theorem obj (d : F.Dom X) : r.obj (F.ob X) = q.obj X := by
  rw [← r.full, ← F.cut_full d]
  exact p d le_rfl

theorem arr (d : F.Dom f.src) (e : F.Dom f.tgt) :
    r.arr (F.arr f) = q.arr f := by
  rw [← r.im, ← F.cut_im d e]
  exact p e f.im_le_full

theorem gap (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    r.gap (F.cut U) (F.cut V) = q.gap U V := by
  rw [Charge.gap, ← F.cut_inf d u v, p d u, p d (inf_le_left.trans u), Charge.gap]

theorem link (l : F.Link) (u : U ≤ l.src.full) : r (l.cut U) = q U := by
  rw [l.cut_eq u, r.map_mono_arr l.isIso.mono, p l.dom u]
  rw [l.iso_on.src]; exact F.cut_le_full l.dom u

theorem link_obj (l : F.Link) : r.obj l.tgt = q.obj l.src := by
  rw [← r.full, ← l.cut_full]
  exact p.link l le_rfl

theorem link_arr (l m : F.Link) (h : (Arr.On f l.src m.src)) :
    r.arr (l.arr m f) = q.arr f := by
  rw [← r.im, ← l.cut_im m h]
  exact p.link m (h.tgt ▸ f.im_le_full)

theorem link_gap (l : F.Link) (u : U ≤ l.src.full) (V : C.Cut) :
    r.gap (l.cut U) (l.cut V) = q.gap U V := by
  rw [Charge.gap, ← l.cut_inf, p.link l u, p.link l (inf_le_left.trans u), Charge.gap]
omit p

theorem of_obj [C.Reg] [F.ClosedSub]
    (h : ∀ Y, F.Dom Y → r.obj (F.ob Y) = q.obj Y) :
    F.Preserves q r := by
  intro X U d u
  have e : F.Dom (X.incl U).tgt := by simpa
  have b : F.Dom (X.incl U).src := ClosedSub.sub_closed (X.mono_incl U) e
  rw [← Ob.im_incl u, F.cut_im b e, r.im,
    r.arr_mono (F.mono_arr (X.mono_incl U) b e), Sheet.Map.src_arr, h _ b,
    q.im, q.arr_mono (X.mono_incl U)]

theorem comp (g : G.Preserves r s) (h : F.Preserves q r) :
    (G.comp F).Preserves q s := fun _ _ d u =>
  (g d.2 (F.cut_le_full d.1 u)).trans (h d.1 u)
end Preserves
variable [C.Length] [D.Length]

instance (P : C.Ob → Prop) [AdditiveDomain P] :
    (inclusion P).LengthPreserving := ⟨fun _ _ => rfl⟩

theorem lengthPreserving_iff : F.LengthPreserving ↔
    F.Preserves (Length.charge C) (Length.charge D) :=
  ⟨fun h _ _ => h.len_cut, fun h => ⟨fun d u => h d u⟩⟩

theorem LengthPreserving.of_rk [C.Reg] [F.ClosedSub]
    (h : ∀ Y, F.Dom Y → (F.ob Y).rk = Y.rk) : F.LengthPreserving :=
  lengthPreserving_iff.mpr (.of_obj h)
variable (F) [F.LengthPreserving]

theorem preserves_length : F.Preserves (Length.charge C) (Length.charge D) :=
  lengthPreserving_iff.mp inferInstance

theorem len_cut (d : F.Dom X) (u : U ≤ X.full) : len (F.cut U) = len U :=
  F.preserves_length d u

theorem rk_ob (d : F.Dom X) : (F.ob X).rk = X.rk :=
  F.preserves_length.obj d

theorem len_arr (d : F.Dom f.src) (e : F.Dom f.tgt) :
    len (F.arr f) = len f :=
  F.preserves_length.arr d e

theorem gap_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    gap (F.cut U) (F.cut V) = gap U V :=
  F.preserves_length.gap d u v

theorem dist_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    dist (F.cut U) (F.cut V) = dist U V := by
  rw [Cut.dist_eq, d1_eq, F.gap_cut d u v, F.gap_cut d v u, Cut.dist_eq, d1_eq]

theorem lipschitzOn_cut (d : F.Dom X) :
    LipschitzOnWith 1 F.cut (Set.Iic X.full) :=
  .of_dist_le_mul fun _ u _ v => by rw [F.dist_cut d u v]; simp

theorem reflects_of_length [C.Ranked] : F.Reflects where
  le_of d _ _ u v h := le_of_gap (by rw [← F.gap_cut d u v, gap_of_le h])

instance [E.Length] [G.LengthPreserving] : (G.comp F).LengthPreserving :=
  lengthPreserving_iff.mpr (G.preserves_length.comp F.preserves_length)
namespace Link
variable {F}

theorem len_cut (l : F.Link) (u : U ≤ l.src.full) : len (l.cut U) = len U :=
  F.preserves_length.link l u

theorem rk_tgt (l : F.Link) : l.tgt.rk = l.src.rk :=
  F.preserves_length.link_obj l

theorem len_arr (l m : F.Link) (h : (Arr.On f l.src m.src)) :
    len (l.arr m f) = len f :=
  F.preserves_length.link_arr l m h

theorem gap_cut (l : F.Link) (u : U ≤ l.src.full) (V : C.Cut) :
    gap (l.cut U) (l.cut V) = gap U V :=
  F.preserves_length.link_gap l u V

theorem dist_cut (l : F.Link) (u : U ≤ l.src.full) (v : V ≤ l.src.full) :
    dist (l.cut U) (l.cut V) = dist U V := by
  rw [Cut.dist_eq, d1_eq, l.gap_cut u V, l.gap_cut v U, Cut.dist_eq, d1_eq]

theorem gap_cut_le (l : F.Link) (U V : C.Cut) : gap (l.cut U) (l.cut V) ≤ gap U V := by
  rw [← l.cut_inf_src U, ← l.cut_inf_src V, l.gap_cut inf_le_right]
  exact gap_inf_right_le ..

theorem lipschitz_cut (l : F.Link) : LipschitzWith 1 l.cut :=
  .of_dist_le_mul fun u v => by
    rw [NNReal.coe_one, one_mul]
    exact add_le_add (l.gap_cut_le u v) (l.gap_cut_le v u)
end Link
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end

-- Cat.Maps.Reflection.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr
variable {C D E : Sheet} (F : C.Map D)
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}
section
variable [F.PP] [F.Reflects]

theorem cut_le_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut U ≤ F.cut V ↔ U ≤ V :=
  ⟨Reflects.le_of d u v, fun h => F.cut_mono h⟩

theorem cut_inj (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut U = F.cut V ↔ U = V :=
  ⟨fun h => le_antisymm ((F.cut_le_cut d u v).mp h.le)
    ((F.cut_le_cut d v u).mp h.ge), congrArg F.cut⟩

theorem mono_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Mono ↔ f.Mono := by
  unfold Mono
  (focus (rewrite [← cut_ker, ← F.cut_inj d f.ker_le_full bot_le, cut_bot]; rotate_left; exact d; exact e; try with_reducible rfl))

theorem epi_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Epi ↔ f.Epi := by
  unfold Epi
  (focus (rewrite [← cut_im, Sheet.Map.tgt_arr, ← F.cut_inj e f.im_le_full le_rfl, cut_full]; rotate_left; exact e; exact d; exact e; try with_reducible rfl))

theorem iso_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Iso ↔ f.Iso :=
  and_congr (F.mono_arr_iff d e) (F.epi_arr_iff d e)

theorem exact_arr_iff (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    Exact (F.arr f) (F.arr g) ↔ Exact f g := by
  refine ⟨fun h => ⟨m, ?_⟩, fun h => F.exact_arr h d e k⟩
  have : F.Dom g.src := m ▸ e
  (focus (rewrite [← F.cut_inj e, cut_im, cut_ker, h.eq]; rotate_left; exact this; exact k; exact d; exact e; exact im_le_full f; exact le_trans (ker_le_full g) (Eq.mpr (congrArg (fun x => g.src.full ≤ x.full) m) (le_refl g.src.full)); try with_reducible rfl))

theorem shortExact_arr_iff (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    ShortExact (F.arr f) (F.arr g) ↔ ShortExact f g :=
  ⟨fun h => ⟨(F.exact_arr_iff m d e k).mp h.toExact, (F.mono_arr_iff d e).mp h.mono,
    (F.epi_arr_iff (m ▸ e) k).mp h.epi⟩,
  fun h => F.shortExact_arr h d e k⟩
namespace Link
variable {F}

theorem cut_le_cut (l : F.Link) (u : U ≤ l.src.full) :
    l.cut U ≤ l.cut V ↔ U ≤ V := by
  (focus (rewrite [l.cut_eq u, Link.cut, Mono.map_le_map_iff, F.cut_le_cut l.dom]; rotate_left; exact u; exact inf_le_right; exact Iso.mono l.isIso; exact Eq.mpr (congrArg (fun x => F.cut U ≤ x.full) (src_iso l)) (Map.cut_le_full F l.dom u); try with_reducible rfl))
  exact ⟨fun h => le_trans h inf_le_left, fun h => le_inf h u⟩

theorem cut_inj (l : F.Link) (u : U ≤ l.src.full) (v : V ≤ l.src.full) :
    l.cut U = l.cut V ↔ U = V :=
  ⟨fun h => le_antisymm ((l.cut_le_cut u).mp h.le) ((l.cut_le_cut v).mp h.ge),
    congrArg l.cut⟩

theorem mono_arr_iff (l m : F.Link) (h : (Arr.On f l.src m.src)) :
    (l.arr m f).Mono ↔ f.Mono := by
  unfold Mono
  (focus (rewrite [← cut_ker, ← l.cut_bot, cut_inj]; rotate_left; exact le_trans (ker_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ l.src.full) (on_iff.mp h).left) (le_refl l.src.full)); exact Cut.wt_bot_le l.src.full; exact on_iff.mpr ⟨(on_iff.mp h).left, (on_iff.mp h).right⟩; try with_reducible rfl))

theorem epi_arr_iff (l m : F.Link) (h : (Arr.On f l.src m.src)) :
    (l.arr m f).Epi ↔ f.Epi := by
  unfold Epi
  (focus (rewrite [← cut_im, tgt_arr, ← m.cut_full_of h.tgt, cut_inj]; rotate_left; exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ m.src.full) (on_iff.mp h).right) (le_refl m.src.full)); exact Eq.mpr (congrArg (fun x => x.full ≤ m.src.full) (on_iff.mp h).right) (le_refl m.src.full); exact on_iff.mpr ⟨(on_iff.mp h).left, (on_iff.mp h).right⟩; try with_reducible rfl))

theorem iso_arr_iff (l m : F.Link) (h : (Arr.On f l.src m.src)) :
    (l.arr m f).Iso ↔ f.Iso :=
  and_congr (mono_arr_iff l m h) (epi_arr_iff l m h)

theorem exact_arr_iff (l m n : F.Link) (hf : (Arr.On f l.src m.src)) (hg : (Arr.On g m.src n.src)) :
    Exact (l.arr m f) (m.arr n g) ↔ Exact f g := by
  refine ⟨fun h => ⟨by exact Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp hg).left), ?_⟩, exact_arr l m n hf hg⟩
  (focus (rewrite [← m.cut_inj, cut_im l, cut_ker _ n, h.eq]; rotate_left; exact on_iff.mpr ⟨(on_iff.mp hg).left, (on_iff.mp hg).right⟩; exact on_iff.mpr ⟨(on_iff.mp hf).left, (on_iff.mp hf).right⟩; exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ m.src.full) (on_iff.mp hf).right) (le_refl m.src.full)); exact le_trans (ker_le_full g) (Eq.mpr (congrArg (fun x => x.full ≤ m.src.full) (on_iff.mp hg).left) (le_refl m.src.full)); try with_reducible rfl))

theorem shortExact_arr_iff (l m n : F.Link)
    (hf : (Arr.On f l.src m.src)) (hg : (Arr.On g m.src n.src)) :
    ShortExact (l.arr m f) (m.arr n g) ↔ ShortExact f g :=
  ⟨fun h => ⟨(exact_arr_iff l m n hf hg).mp h.toExact, (mono_arr_iff l m hf).mp h.mono,
    (epi_arr_iff m n hg).mp h.epi⟩,
    shortExact_arr l m n hf hg⟩

theorem isGraph_cut_iff (l m : F.Link) (u : U ≤ ((HasPlus.plus l.src m.src)).full) :
    l.tgt.IsGraph m.tgt (((HasPlus.plus l m)).cut U) ↔ l.src.IsGraph m.src U := by
  constructor
  · intro h
    refine ⟨u, ?_, ?_⟩
    · (focus (rewrite [← l.cut_inj, cut_map ((HasPlus.plus l m)), arr_fst, h.total, cut_full]; rotate_left; exact on_iff.mpr ⟨Eq.trans (src_fstP l.src m.src) (Eq.symm (src_plusP l m)), tgt_fst l.src m.src⟩; exact le_trans (map_le_full (l.src.fst m.src) U) (Eq.mpr (congrArg (fun x => x.full ≤ l.src.full) (tgt_fst l.src m.src)) (le_refl l.src.full)); exact le_refl l.src.full; try with_reducible rfl))
    · (focus (rewrite [← m.cut_inj, cut_comap _ ((HasPlus.plus l m)), arr_inr, h.single, cut_bot]; rotate_left; exact on_iff.mpr ⟨src_inr l.src m.src, Eq.trans (tgt_inrP l.src m.src) (Eq.symm (src_plusP l m))⟩; exact le_trans (comap_le_full (l.src.inr m.src) U) (Eq.mpr (congrArg (fun x => x.full ≤ m.src.full) (src_inr l.src m.src)) (le_refl m.src.full)); exact Cut.wt_bot_le m.src.full; try with_reducible rfl))
  · intro h
    obtain ⟨f, t, rfl⟩ := h.exists_arr
    (focus (rewrite [cut_graph]; rotate_left; exact on_iff.mpr ⟨(on_iff.mp t).left, (on_iff.mp t).right⟩; try with_reducible rfl))
    exact (arr_on ..).isGraph
end Link

instance (priority := 100) : F.Faithful where
  inj {f g} p d e h := by
    have gs : g.src = f.src := p.src.symm
    have gt : g.tgt = f.tgt := p.tgt.symm
    clear p
    (focus (rewrite [← graph_inj, ← ((HasPlus.plus (F.link f.src) (F.link f.tgt))).cut_inj, Link.cut_graph,
      Link.cut_graph, link_arr, link_arr, h]; rotate_left; exact on_iff.mpr ⟨gs, gt⟩; exact d; exact e; exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; exact d; exact e; exact on_iff.mpr ⟨Eq.trans gs (Eq.symm (src_link F d)), Eq.trans gt (Eq.symm (src_link F e))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F d), Eq.symm (src_link F e)⟩; exact le_trans (graph_le_full f) (Eq.mpr (congrArg (fun x => (f.src.plus f.tgt).full ≤ x.full) (Eq.trans (Link.src_plusP (link F f.src) (link F f.tgt)) (Eq.trans (congrArg (fun x => HasPlus.plus x (link F f.tgt).src) (src_link F d)) (congrArg (fun x => HasPlus.plus f.src x) (src_link F e))))) (le_refl (f.src.plus f.tgt).full)); exact le_trans (graph_le_full g) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (HasPlus.plus (link F f.src) (link F f.tgt)).src.full) (Eq.trans (congrArg (fun x => x.plus g.tgt) gs) (congrArg (fun x => f.src.plus x) gt))) (congrArg (fun x => (f.src.plus f.tgt).full ≤ x.full) (Eq.trans (Link.src_plusP (link F f.src) (link F f.tgt)) (Eq.trans (congrArg (fun x => HasPlus.plus x (link F f.tgt).src) (src_link F d)) (congrArg (fun x => HasPlus.plus f.src x) (src_link F e)))))) (le_refl (f.src.plus f.tgt).full)); exact par_iff.mpr ⟨Eq.symm gs, Eq.symm gt⟩; try with_reducible rfl))
end

theorem arr_inj [F.Faithful] (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr f = F.arr g ↔ f = g :=
  ⟨Faithful.inj p d e, congrArg F.arr⟩

theorem Link.arr_inj {F : C.Map D} [F.Faithful] (l m : F.Link)
    (hf : (Arr.On f l.src m.src)) (hg : (Arr.On g l.src m.src)) :
    l.arr m f = l.arr m g ↔ f = g := by
  refine ⟨fun h => ?_, congrArg _⟩
  apply (F.arr_inj (by exact par_iff.mpr ⟨Eq.trans (on_iff.mp hf).left (Eq.symm (on_iff.mp hg).left), Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp hg).right)⟩) (by exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).left) l.dom) (by exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).right) m.dom)).mp
  apply m.isIso.mono.cancel (by exact Eq.trans (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).right)) (Eq.symm (src_iso m))) (by exact Eq.trans (Eq.trans (F.tgt_arr g) (congrArg (fun x => F.5 x) (on_iff.mp hg).right)) (Eq.symm (src_iso m)))
  (focus (rewrite [← arr_iso l, ← arr_iso l, h]; rotate_left; exact (on_iff.mp hg).left; exact (on_iff.mp hf).left; try with_reducible rfl))
section
variable [F.PP] [F.CutSurj]

theorem cut_surj (d : F.Dom X) {W : D.Cut} (w : W ≤ (F.ob X).full) :
    ∃ U, U ≤ X.full ∧ F.cut U = W := CutSurj.cut_surj X d W w
namespace Link
variable {F}

theorem cut_surj (l : F.Link) {W : D.Cut} (w : W ≤ l.tgt.full) :
    ∃ U, U ≤ l.src.full ∧ l.cut U = W := by
  obtain ⟨U, u, h⟩ := F.cut_surj l.dom (W := l.iso.comap W) (by exact le_trans (comap_le_full l.iso W) (Eq.mpr (congrArg (fun x => x.full ≤ (F.ob l.src).full) (src_iso l)) (le_refl (F.ob l.src).full)))
  exact ⟨U, u, by (focus (rewrite [cut_eq, h, Epi.map_comap]; rotate_left; exact Iso.epi l.isIso; exact le_trans w (Eq.mpr (congrArg (fun x => l.tgt.full ≤ x.full) (tgt_iso l)) (le_refl l.tgt.full)); exact u; try with_reducible rfl))⟩

private theorem arr_surj_aux [F.Reflects] (l m : F.Link) {g : D.Arr}
    (t : (Arr.On g l.tgt m.tgt)) :
    ∃ f, ((Arr.On f l.src m.src)) ∧ l.arr m f = g := by
  obtain ⟨U, u, h⟩ := ((HasPlus.plus l m)).cut_surj (W := g.graph) (by exact le_trans (graph_le_full g) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (HasPlus.plus l m).tgt.full) (Eq.trans (congrArg (fun x => x.plus g.tgt) (on_iff.mp t).left) (congrArg (fun x => l.tgt.plus x) (on_iff.mp t).right))) (congrArg (fun x => (l.tgt.plus m.tgt).full ≤ x.full) (tgt_plusP l m))) (le_refl (l.tgt.plus m.tgt).full)))
  have k := t.isGraph
  (focus (rewrite [← h, isGraph_cut_iff] at k; rotate_left; exact u; try with_reducible rfl))
  obtain ⟨f, s, rfl⟩ := k.exists_arr
  exact ⟨f, s, by (focus (rewrite [← graph_inj, ← cut_graph, h]; rotate_left; exact on_iff.mpr ⟨(on_iff.mp s).left, (on_iff.mp s).right⟩; exact par_iff.mpr ⟨Eq.trans (src_arr l m f) (Eq.symm (on_iff.mp t).left), Eq.trans (tgt_arr l m f) (Eq.symm (on_iff.mp t).right)⟩; try with_reducible rfl))⟩
end Link

instance (priority := 100) [F.Reflects] : F.Full where
  surj X Y d e g t := by
    obtain ⟨f, s, h⟩ := (F.link X).arr_surj_aux (F.link Y) (g := g) (by exact on_iff.mpr ⟨Eq.trans (on_iff.mp t).left (Eq.symm (tgt_link F d)), Eq.trans (on_iff.mp t).right (Eq.symm (tgt_link F e))⟩)
    (focus (rewrite [src_link, src_link] at s; rotate_left; exact e; exact d; try with_reducible rfl))
    (focus (rewrite [link_arr] at h; rotate_left; exact on_iff.mpr ⟨(on_iff.mp s).left, (on_iff.mp s).right⟩; exact d; exact e; try with_reducible rfl))
    exact ⟨f, s, h⟩
end

theorem arr_surj [F.Full] (d : F.Dom X) (e : F.Dom Y)
    {g : D.Arr} (t : (Arr.On g (F.ob X) (F.ob Y))) :
    ∃ f, ((Arr.On f X Y)) ∧ F.arr f = g := Full.surj X Y d e g t
namespace Link
variable {F}

theorem arr_surj [F.Full] (l m : F.Link) {g : D.Arr} (t : (Arr.On g l.tgt m.tgt)) :
    ∃ f, ((Arr.On f l.src m.src)) ∧ l.arr m f = g := by
  obtain ⟨f, s, h⟩ := F.arr_surj l.dom m.dom (g := (Arr.comp m.iso.inv ((Arr.comp g l.iso)))) (by exact on_iff.mpr ⟨Eq.trans (src_comp m.iso.inv (g.comp l.iso)) (Eq.trans (src_comp g l.iso) (src_iso l)), Eq.trans (tgt_comp m.iso.inv (g.comp l.iso)) (Eq.trans (tgt_inv m.iso) (src_iso m))⟩)
  refine ⟨f, s, arr_eq _ _ s.src t.src ?_⟩
  (focus (rewrite [h, ← comp_assoc, Iso.comp_inv, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_comp g l.iso) (on_iff.mp t).right) (Eq.symm (tgt_iso m)); exact m.isIso; try with_reducible rfl))
end Link
section
variable (X Y : C.Ob) (a : C.Arr → D.Arr) (g : D.Arr)
open Classical in
private def pickArr : C.Arr :=
  if h : ∃ f, ((Arr.On f X Y)) ∧ a f = g then h.choose else X.zero Y

private theorem pickArr_on : (Arr.On (pickArr X Y a g) X Y) := by
  unfold pickArr
  split
  · rename_i h; exact h.choose_spec.1
  · exact on_iff.mpr ⟨src_zero X Y, tgt_zero X Y⟩

private theorem pickArr_spec (h : ∃ f, ((Arr.On f X Y)) ∧ a f = g) :
    a (pickArr X Y a g) = g := by rw [pickArr, dite_eq_left h]; exact h.choose_spec.2
variable (c : C.Cut → D.Cut) (W : D.Cut)
open Classical in
private def pickCut : C.Cut :=
  if h : ∃ U, U ≤ X.full ∧ c U = W then h.choose else ⊥

private theorem pickCut_le : pickCut X c W ≤ X.full := by
  unfold pickCut
  split
  · rename_i h; exact h.choose_spec.1
  · exact bot_le

private theorem pickCut_spec (h : ∃ U, U ≤ X.full ∧ c U = W) :
    c (pickCut X c W) = W := by rw [pickCut, dite_eq_left h]; exact h.choose_spec.2
end

def liftArr (X Y : C.Ob) : D.Arr → C.Arr := pickArr X Y F.arr

@[simp] theorem src_liftArr (X Y g) : (F.liftArr X Y g).src = X := (pickArr_on ..).src

@[simp] theorem tgt_liftArr (X Y g) : (F.liftArr X Y g).tgt = Y := (pickArr_on ..).tgt

theorem arr_liftArr_of_exists {g} (h : ∃ f, ((Arr.On f X Y)) ∧ F.arr f = g) :
    F.arr (F.liftArr X Y g) = g := pickArr_spec _ _ _ _ h

theorem arr_liftArr [F.Full] (d : F.Dom X) (e : F.Dom Y) {g}
    (t : (Arr.On g (F.ob X) (F.ob Y))) : F.arr (F.liftArr X Y g) = g :=
  F.arr_liftArr_of_exists (F.arr_surj d e t)

theorem liftArr_arr [F.Faithful] (d : F.Dom X) (e : F.Dom Y) (s : (Arr.On f X Y)) :
    F.liftArr X Y (F.arr f) = f :=
  (F.arr_inj (by exact par_iff.mpr ⟨Eq.trans (src_liftArr F X Y (F.arr f)) (Eq.symm (on_iff.mp s).left), Eq.trans (tgt_liftArr F X Y (F.arr f)) (Eq.symm (on_iff.mp s).right)⟩) (by exact Eq.mpr (congrArg (fun x => F.1 x) (src_liftArr F X Y (F.arr f))) d) (by exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_liftArr F X Y (F.arr f))) e)).mp (F.arr_liftArr_of_exists ⟨f, s, rfl⟩)
section
variable [F.PP]

def liftCut (X : C.Ob) : D.Cut → C.Cut := pickCut X F.cut

theorem liftCut_le_full (X W) : F.liftCut X W ≤ X.full := pickCut_le ..

theorem cut_liftCut_of_exists {W} (h : ∃ U, U ≤ X.full ∧ F.cut U = W) :
    F.cut (F.liftCut X W) = W := pickCut_spec _ _ _ h

theorem cut_liftCut [F.CutSurj] (d : F.Dom X) {W} (w : W ≤ (F.ob X).full) :
    F.cut (F.liftCut X W) = W := F.cut_liftCut_of_exists (F.cut_surj d w)

theorem liftCut_cut [F.Reflects] (d : F.Dom X) (u : U ≤ X.full) :
    F.liftCut X (F.cut U) = U :=
  (F.cut_inj d (by exact liftCut_le_full F X (F.cut U)) u).mp (F.cut_liftCut_of_exists ⟨U, u, rfl⟩)
end
namespace Link
variable {F}

def liftArr (l m : F.Link) : D.Arr → C.Arr :=
  pickArr l.src m.src (l.arr m)

@[simp] theorem src_liftArr (l m : F.Link) (g) :
    (l.liftArr m g).src = l.src := (pickArr_on ..).src

@[simp] theorem tgt_liftArr (l m : F.Link) (g) :
    (l.liftArr m g).tgt = m.src := (pickArr_on ..).tgt

theorem arr_liftArr_of_exists (l m : F.Link) {g}
    (h : ∃ f, ((Arr.On f l.src m.src)) ∧ l.arr m f = g) :
    l.arr m (l.liftArr m g) = g := pickArr_spec _ _ _ _ h

theorem arr_liftArr [F.Full] (l m : F.Link) {g} (t : (Arr.On g l.tgt m.tgt)) :
    l.arr m (l.liftArr m g) = g := l.arr_liftArr_of_exists m (l.arr_surj m t)

theorem liftArr_arr [F.Faithful] (l m : F.Link) (s : (Arr.On f l.src m.src)) :
    l.liftArr m (l.arr m f) = f :=
  (l.arr_inj m (by exact on_iff.mpr ⟨src_liftArr l m (arr l m f), tgt_liftArr l m (arr l m f)⟩) s).mp (l.arr_liftArr_of_exists m ⟨f, s, rfl⟩)
variable [F.PP]

def liftCut (l : F.Link) : D.Cut → C.Cut := pickCut l.src l.cut

theorem liftCut_le_full (l : F.Link) (W) : l.liftCut W ≤ l.src.full := pickCut_le ..

theorem cut_liftCut_of_exists (l : F.Link) {W} (h : ∃ U, U ≤ l.src.full ∧ l.cut U = W) :
    l.cut (l.liftCut W) = W := pickCut_spec _ _ _ h

theorem cut_liftCut [F.CutSurj] (l : F.Link) {W} (w : W ≤ l.tgt.full) :
    l.cut (l.liftCut W) = W := l.cut_liftCut_of_exists (l.cut_surj w)

theorem liftCut_cut [F.Reflects] (l : F.Link) (u : U ≤ l.src.full) :
    l.liftCut (l.cut U) = U :=
  (l.cut_inj (by exact liftCut_le_full l (l.cut U)) u).mp (l.cut_liftCut_of_exists ⟨U, u, rfl⟩)
end Link

def liftLink (Z : D.Ob) : F.Link := Classical.epsilon fun l => l.tgt = Z

theorem tgt_liftLink_of_exists {Z : D.Ob} (h : ∃ l : F.Link, l.tgt = Z) :
    (F.liftLink Z).tgt = Z := Classical.epsilon_spec h

@[simp] theorem tgt_liftLink [F.EssSurj] (Z : D.Ob) : (F.liftLink Z).tgt = Z :=
  F.tgt_liftLink_of_exists (EssSurj.ess_surj Z)

instance (P : C.Ob → Prop) [AdditiveDomain P] : (inclusion P).Embeds where
  le_of _ _ _ _ _ h := h
  cut_surj _ _ V v := ⟨V, v, rfl⟩

instance : C.idMap.IsEquiv where
  ess_surj X := ⟨C.idMap.link X, by exact Eq.trans (tgt_link (idMap C) ((inclusion_dom (fun x => True) X).mpr True.intro)) (inclusion_ob (fun x => True) X)⟩
variable (G : D.Map E)

instance [F.Faithful] [G.Faithful] : (G.comp F).Faithful where
  inj p d e h :=
    (F.arr_inj p d.1 e.1).mp
      ((G.arr_inj (F.arr_par p) (by rw [Sheet.Map.src_arr]; exact d.2)
        (by rw [Sheet.Map.tgt_arr]; exact e.2)).mp h)

instance [F.Full] [G.Full] : (G.comp F).Full where
  surj X Y d e g t := by
    obtain ⟨a, ta, rfl⟩ := G.arr_surj d.2 e.2 t
    obtain ⟨f, tf, rfl⟩ := F.arr_surj d.1 e.1 ta
    exact ⟨f, tf, rfl⟩

instance [F.EssSurj] [G.EssSurj] : (G.comp F).EssSurj where
  ess_surj Z := by
    obtain ⟨m, rfl⟩ := EssSurj.ess_surj (F := G) Z
    obtain ⟨l, h⟩ := EssSurj.ess_surj (F := F) m.src
    have d : G.Dom (F.ob l.src) := by
      simpa using (G.dom_iso_iff l.isIso).mpr (by exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (Link.tgt_iso l) h)) m.dom)
    exact ⟨⟨l.src, m.tgt, by exact (comp_dom G F l.src).mpr ⟨l.dom, d⟩, (Arr.comp m.iso (G.arr l.iso)), by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp m.iso (G.arr l.iso)) (Eq.trans (G.src_arr l.iso) (congrArg (fun x => G.5 x) (Link.src_iso l)))) (Eq.symm (comp_ob G F l.src)), Eq.trans (tgt_comp m.iso (G.arr l.iso)) (Link.tgt_iso m)⟩, by exact Iso.comp m.isIso (iso_arr G l.isIso (Eq.mpr (congrArg (fun x => G.1 x) (Link.src_iso l)) d)) (Eq.trans (Eq.trans (G.tgt_arr l.iso) (congrArg (fun x => G.5 x) (Eq.trans (Link.tgt_iso l) h))) (Eq.symm (Link.src_iso m)))⟩, rfl⟩
variable [F.PP] [G.PP]

instance [F.Reflects] [G.Reflects] : (G.comp F).Reflects where
  le_of d _ _ _ _ h := by
    (focus (rewrite [comp_cut, comp_cut, G.cut_le_cut d.2, F.cut_le_cut d.1] at h; rotate_left; (expose_names; exact h_1); (expose_names; exact h_2); (expose_names; exact cut_le_full F ((comp_dom G F X_1).mp d).left h_1); (expose_names; exact cut_le_full F ((comp_dom G F X_1).mp d).left h_2); try with_reducible rfl))
    exact h

instance [F.CutSurj] [G.CutSurj] : (G.comp F).CutSurj where
  cut_surj X d W w := by
    obtain ⟨V, v, rfl⟩ := G.cut_surj d.2 w
    obtain ⟨U, u, rfl⟩ := F.cut_surj d.1 v
    exact ⟨U, u, rfl⟩

instance [F.Embeds] [G.Embeds] : (G.comp F).Embeds where

instance [F.IsEquiv] [G.IsEquiv] : (G.comp F).IsEquiv where
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.UP.LinkCut.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m n : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}

theorem arr_def (l m : F.UPLink) (f) :
    l.arr m f = l.toLink.arr m.toLink (UP.arr U f) := rfl

@[simp] theorem src_arr (l m : F.UPLink) (f) :
    (l.arr m f).src = l.tgt := Link.src_arr l.toLink m.toLink (UP.arr U f)

@[simp] theorem tgt_arr (l m : F.UPLink) (f) :
    (l.arr m f).tgt = m.tgt := Link.tgt_arr l.toLink m.toLink (UP.arr U f)

theorem arr_congr (l m : F.UPLink) (e : ∀ᶠ i in (U : Filter ι), f i = g i) :
    l.arr m f = l.arr m g := by rw [arr_def, arr_def, UP.arr_congr e]

theorem Arr.congr (h : l.Arr m f a)
    (e : ∀ᶠ i in (U : Filter ι), f i = g i) :
    l.Arr m g a where
  host := (h.host.and e).mono fun _ hi => hi.2 ▸ hi.1
  eq := (l.arr_congr m e).symm.trans h.eq

theorem Arr.fits (h : l.Arr m f a) : FitsArr U f :=
  .of_on l.fits m.fits h.host

theorem Arr.up_on (h : l.Arr m f a) :
    (Arr.On (UP.arr U f) l.toLink.src m.toLink.src) :=
  UP.arr_on h.host

theorem Arr.transport (h : l.Arr m f a) :
    l.toLink.arr m.toLink (UP.arr U f) = a :=
  h.eq

theorem Arr.on (h : l.Arr m f a) :
    (Arr.On a l.tgt m.tgt) := by rw [← h.eq]; exact Arr.on_iff.mpr ⟨src_arr l m f, tgt_arr l m f⟩

theorem Arr.src (h : l.Arr m f a) : a.src = l.tgt := h.on.src

theorem Arr.tgt (h : l.Arr m f a) : a.tgt = m.tgt := h.on.tgt

theorem Arr.unique (h : l.Arr m f a) (k : l.Arr m f b) : a = b :=
  h.eq.symm.trans k.eq

theorem arr_self (l m : F.UPLink)
    (h : ∀ᶠ i in (U : Filter ι), (Arr.On (f i) (l.src i) (m.src i))) :
    l.Arr m f (l.arr m f) := ⟨h, rfl⟩
variable [F.PP]

theorem cut_congr (l : F.UPLink) (e : ∀ᶠ i in (U : Filter ι), A i = B i) :
    l.cut A = l.cut B := by
  unfold cut
  exact congrArg _ (UP.cut_congr (e.mono fun i hi => by rw [hi]))

theorem cut_le_full (l : F.UPLink) (A) : l.cut A ≤ l.tgt.full :=
  Link.cut_le_full l.toLink _

theorem cut_eq_of_fits (l : F.UPLink) (ha : FitsCut U A) :
    l.cut A = l.toLink.cut (UP.cut U A) := by
  rw [cut, UP.cut_inf ha l.fits.full, UP.cut_full l.fits]
  exact l.toLink.cut_inf_src _

theorem cut_eq (l : F.UPLink) (ha : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full) :
    l.cut A = l.toLink.cut (UP.cut U A) :=
  cut_eq_of_fits l (l.fits.cut ha)

theorem Cut.fits (h : l.Cut A u) : FitsCut U A :=
  l.fits.cut h.host

theorem Cut.transport (h : l.Cut A u) :
    l.toLink.cut (UP.cut U A) = u :=
  (cut_eq l h.host).symm.trans h.eq

theorem cut_of (l : F.UPLink) (ha : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full)
    (e : l.toLink.cut (UP.cut U A) = u) :
    l.Cut A u :=
  ⟨ha, (cut_eq l ha).trans e⟩

theorem cut_self (l : F.UPLink) (ha : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full) :
    l.Cut A (l.cut A) := ⟨ha, rfl⟩

theorem Cut.unique (h : l.Cut A u) (k : l.Cut A v) : u = v :=
  h.eq.symm.trans k.eq

theorem Cut.le_full (h : l.Cut A u) : u ≤ l.tgt.full :=
  h.eq ▸ cut_le_full ..

theorem Cut.up_le (h : l.Cut A u) : UP.cut U A ≤ l.toLink.src.full :=
  UP.cut_le l.fits h.host

theorem Cut.congr (h : l.Cut A u) (e : ∀ᶠ i in (U : Filter ι), A i = B i) :
    l.Cut B u where
  host := (h.host.and e).mono fun _ hi => hi.2 ▸ hi.1
  eq := (l.cut_congr e).symm.trans h.eq

theorem cut_restrict (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    l.Cut (fun i => A i ⊓ (l.src i).full) (l.cut A) :=
  l.cut_of (.of_forall fun _ => inf_le_right) rfl

theorem cut_mono (l : F.UPLink) (h : ∀ᶠ i in (U : Filter ι), A i ≤ B i) :
    l.cut A ≤ l.cut B :=
  l.toLink.cut_mono (UP.cut_mono (l.cut_restrict B).fits
    (h.mono fun _ hi => inf_le_inf hi le_rfl))

theorem Cut.mono (h : l.Cut A u) (k : l.Cut B v)
    (e : ∀ᶠ i in (U : Filter ι), A i ≤ B i) :
    u ≤ v := by rw [← h.eq, ← k.eq]; exact l.cut_mono e

theorem Cut.bot (l : F.UPLink) : l.Cut (fun _ => ⊥) ⊥ :=
  l.cut_of (.of_forall fun _ => bot_le) (by rw [UP.cut_bot, Link.cut_bot])

@[simp] theorem cut_bot (l : F.UPLink) : l.cut (fun _ => ⊥) = ⊥ :=
  (Cut.bot l).eq

theorem Cut.full (l : F.UPLink) : l.Cut (fun i => (l.src i).full) l.tgt.full :=
  l.cut_of (.of_forall fun _ => le_rfl) (by
    rw [UP.cut_full l.fits]
    exact l.toLink.cut_full)

@[simp] theorem cut_full (l : F.UPLink) :
    l.cut (fun i => (l.src i).full) = l.tgt.full :=
  (Cut.full l).eq

theorem Cut.inf (h : l.Cut A u) (k : l.Cut B v) :
    l.Cut (fun i => A i ⊓ B i) (u ⊓ v) := by
  apply l.cut_of
  · exact h.host.mono fun _ hi => inf_le_left.trans hi
  · rw [UP.cut_inf h.fits k.fits, Link.cut_inf, h.transport, k.transport]

theorem cut_inf (l : F.UPLink) (A B : ∀ i, (C i).Cut) :
    l.cut (fun i => A i ⊓ B i) = l.cut A ⊓ l.cut B :=
  (l.cut_restrict _).unique (((l.cut_restrict A).inf (l.cut_restrict B)).congr
    (.of_forall fun _ => by rw [inf_inf_inf_comm, inf_idem]))

theorem Cut.sup (h : l.Cut A u) (k : l.Cut B v) :
    l.Cut (fun i => A i ⊔ B i) (u ⊔ v) := by
  apply l.cut_of
  · exact (h.host.and k.host).mono fun _ hi => sup_le hi.1 hi.2
  · rw [UP.cut_sup h.fits k.fits, Link.cut_sup, h.transport, k.transport]

theorem cut_sup (l : F.UPLink) (A B : ∀ i, (C i).Cut) :
    l.cut (fun i => A i ⊔ B i) = l.cut A ⊔ l.cut B :=
  (l.cut_restrict _).unique (((l.cut_restrict A).sup (l.cut_restrict B)).congr
    (.of_forall fun _ => (Sheet.Cut.sup_inf_full_distrib ..).symm))

theorem Arr.map (p : l.Arr m f a) (h : l.Cut A u) :
    m.Cut (fun i => (f i).map (A i)) (a.map u) := by
  apply m.cut_of
  · exact p.host.mono fun i hi => by rw [← hi.tgt]; exact Sheet.Arr.map_le_full ..
  · rw [UP.cut_map p.fits h.fits, Link.cut_map l.toLink m.toLink _ p.up_on,
      p.transport, h.transport]

theorem Arr.cut_map (p : l.Arr m f a) (A : ∀ i, (C i).Cut) :
    m.cut (fun i => (f i).map (A i)) = a.map (l.cut A) :=
  ((p.map (l.cut_restrict A)).congr (p.host.mono fun i hi => by
    rw [← hi.src, Sheet.Arr.map_inf_src])).eq

theorem Arr.im (p : l.Arr m f a) :
    m.Cut (fun i => (f i).im) a.im := by
  apply m.cut_of
  · exact p.host.mono fun i hi => by rw [← hi.tgt]; exact Sheet.Arr.im_le_full _
  · rw [UP.cut_im p.fits, Link.cut_im l.toLink m.toLink p.up_on, p.transport]

theorem Arr.comap (p : l.Arr m f a) (h : m.Cut A u) :
    l.Cut (fun i => (f i).comap (A i)) (a.comap u) := by
  apply l.cut_of
  · exact p.host.mono fun i hi => by rw [← hi.src]; exact Sheet.Arr.comap_le_full ..
  · rw [UP.cut_comap p.fits h.fits, Link.cut_comap l.toLink m.toLink _ p.up_on,
      p.transport, h.transport]

theorem Arr.cut_comap (p : l.Arr m f a) (A : ∀ i, (C i).Cut) :
    l.cut (fun i => (f i).comap (A i)) = a.comap (m.cut A) :=
  ((p.comap (m.cut_restrict A)).congr (p.host.mono fun i hi => by
    rw [← hi.tgt, Sheet.Arr.comap_inf_tgt])).eq

theorem Arr.ker (p : l.Arr m f a) :
    l.Cut (fun i => (f i).ker) a.ker := by
  apply l.cut_of
  · exact p.host.mono fun i hi => by rw [← hi.src]; exact Sheet.Arr.ker_le_full _
  · rw [UP.cut_ker p.fits, Link.cut_ker l.toLink m.toLink p.up_on, p.transport]

theorem Cut.box (h : l.Cut A u) (k : m.Cut B v) :
    (l.plus m).Cut (fun i => (l.src i).box (m.src i) (A i) (B i))
      (l.tgt.box m.tgt u v) := by
  apply cut_of
  · exact .of_forall fun _ => Ob.box_le_full ..
  · rw [toLink_plus, UP.cut_box l.fits m.fits h.fits k.fits,
      Link.cut_box _ _ _ _ (src_toLink _).symm (src_toLink _).symm, h.transport, k.transport,
      tgt_toLink, tgt_toLink]

theorem cut_box (l m : F.UPLink) (A B : ∀ i, (C i).Cut) :
    (l.plus m).cut (fun i => (l.src i).box (m.src i) (A i) (B i)) =
      l.tgt.box m.tgt (l.cut A) (m.cut B) := by
  have h := (l.cut_restrict A).box (m.cut_restrict B)
  simp only [Ob.box_inf_full_left, Ob.box_inf_full_right] at h
  exact h.eq

theorem Arr.graph (p : l.Arr m f a) :
    (l.plus m).Cut (fun i => (f i).graph) a.graph := by
  apply cut_of
  · exact p.host.mono fun _ hi => hi.graph_le_full
  · rw [toLink_plus, UP.cut_graph p.fits, Link.cut_graph _ _ p.up_on, p.transport]

theorem cut_surj_all [F.CutSurj] (l : F.UPLink) (hu : u ≤ l.tgt.full) :
    ∃ A, (∀ i, A i ≤ (l.src i).full) ∧ l.Cut A u := by
  obtain ⟨q, hq, e⟩ := l.toLink.cut_surj hu
  obtain ⟨A, h, rfl⟩ := cut_lift_on l.fits hq
  exact ⟨A, h, l.cut_of (.of_forall h) e⟩

theorem cut_surj [F.CutSurj] (l : F.UPLink) (hu : u ≤ l.tgt.full) :
    ∃ A, l.Cut A u := by
  obtain ⟨A, _, h⟩ := l.cut_surj_all hu
  exact ⟨A, h⟩
variable [D.Length] [F.LengthPreserving]

theorem Cut.len (h : l.Cut A u) :
    Tendsto (fun i => len (A i)) U (𝓝 (len u)) := by
  rw [← h.transport, Link.len_cut _ h.up_le]
  exact cut_len h.fits

theorem rk (l : F.UPLink) : Tendsto (fun i => (l.src i).rk) U (𝓝 l.tgt.rk) :=
  (Cut.full l).len

theorem Arr.len (p : l.Arr m f a) :
    Tendsto (fun i => len (f i)) U (𝓝 (len a)) :=
  p.im.len

theorem Cut.gap (h : l.Cut A u) (k : l.Cut B v) :
    Tendsto (fun i => gap (A i) (B i)) U (𝓝 (gap u v)) :=
  h.len.sub (h.inf k).len

theorem Cut.dist (h : l.Cut A u) (k : l.Cut B v) :
    Tendsto (fun i => dist (A i) (B i)) U (𝓝 (dist u v)) :=
  (h.gap k).add (k.gap h)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
end
end
end

-- C03.Limit.Basic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
section
variable {A A' : ∀ i, (W i).C.Ob} {B B' : V.C.Ob} {l : L.g.UPLink}
omit [Small.{1} ι] [UPTheory] in
theorem Adm.congr (h : Adm U W A) (e : ∀ᶠ i in U, A i = A' i) : Adm U W A' := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h.bundle,e] with i ha hi using hi ▸ ha
  · obtain ⟨C, hC⟩ := h.ui.1
    refine ⟨C, ?_⟩
    filter_upwards [hC,e] with i ha hi using hi ▸ ha
  · intro ε hε
    obtain ⟨t, ht⟩ := h.ui.2 ε hε
    refine ⟨t, ?_⟩
    filter_upwards [ht,e] with i ha hi using hi ▸ ha
end
namespace Ultra
section
variable {A A' : ∀ i, (W i).C.Ob} {B B' : V.C.Ob} {l : L.g.UPLink}

section
variable [L.BundleLaws]

theorem Pass.unique (h : L.Pass A l B) (k : L.Pass A l B') : B = B' :=
  BundleLaws.unique h k (.of_forall fun _ => rfl)

theorem Pass.congr (h : L.Pass A l B) (e : ∀ᶠ i in U, A i = A' i) : L.Pass A' l B := by
  obtain ⟨adm,ty,_⟩ := L.passLaw.typed h
  obtain ⟨B',k⟩ := L.passLaw.exists_pass (adm.congr e) l (by
    filter_upwards [ty,e] with i ha hi using hi ▸ ha)
  rwa [BundleLaws.unique h k e]

theorem Pass.eq_of (h : L.Pass A l B) (k : L.Pass A' l B') (e : ∀ᶠ i in U, A i = A' i) :
    B = B' :=
  BundleLaws.unique h k e
end
namespace BLink
variable (a : L.BLink)
variable {X X' : ∀ i, (W i).G.Cut} {Y : V.G.Cut}

theorem r : Tendsto (fun i => (W i).r (a.src i)) U (𝓝 (V.r a.tgt)) := by
  unfold Coh.r
  rw [a.eta_tgt]
  apply a.g.rk.congr'
  filter_upwards [a.eta_src] with i hi
  rw [hi]

theorem cut_self (h : ∀ᶠ i in U, (W i).Host (a.src i) (X i)) : a.g.Cut X (a.g.cut X) :=
  a.g.cut_self (by
    filter_upwards [h,a.eta_src] with i hx hi
    rw [← hi]
    exact hx.le)

theorem host_cut (X : ∀ i, (W i).G.Cut) : V.Host a.tgt (a.g.cut X) :=
  ⟨a.bundle_tgt, a.eta_tgt.symm ▸ a.g.cut_le_full _⟩

theorem cut_surj (h : V.Host a.tgt Y) : ∃ X, a.g.Cut X Y :=
  a.g.cut_surj (by rw [← a.eta_tgt]; exact h.le)

theorem host_src (h : a.g.Cut X Y) : ∀ᶠ i in U, (W i).Host (a.src i) (X i) := by
  filter_upwards [h.host,a.bundle_src,a.eta_src] with i hx hb hi
  exact ⟨hb, hi.symm ▸ hx⟩

theorem host_tgt (h : a.g.Cut X Y) : V.Host a.tgt Y :=
  h.eq ▸ a.host_cut X

variable {a} in
theorem Recover.congr (h : a.Recover X Y) (e : ∀ᶠ i in U, X i = X' i) :
    a.Recover X' Y :=
  ⟨h.cut.congr e, h.reg, (h.ev.and e).mono (fun _ ⟨hi,he⟩ => he ▸ hi),
   h.lim.congr' (e.mono fun _ he => congrArg _ he)⟩
variable [L.BundleLaws]

theorem d : Tendsto (fun i => (W i).d (a.src i)) U (𝓝 (V.d a.tgt)) :=
  BundleLaws.d a

theorem slope : Tendsto (fun i => (W i).slope (a.src i)) U (𝓝 (V.slope a.tgt)) :=
  BundleLaws.slope a
variable {a} {b : L.BLink}

theorem tgt_eq (hs : ∀ᶠ i in U, a.src i = b.src i) (hg : a.g = b.g) :
    a.tgt = b.tgt :=
  a.pass.eq_of (hg.symm ▸ b.pass) hs

theorem ext_g (hs : a.src = b.src) (hg : a.g = b.g) : a = b :=
  ext hs (tgt_eq (.of_forall fun i => congrFun hs i) hg) hg

def changeSrc (a : L.BLink) (e : ∀ᶠ i in U, a.src i = A i) : L.BLink :=
  ⟨_,_,_,a.pass.congr e⟩

theorem recover_of_adm (cut : a.g.Cut X Y) (reg : ∀ᶠ i in U, (W i).Reg (a.src i) (X i))
    (pre : Adm U W (fun i => (W i).pre (a.src i) (X i)))
    (post : Adm U W (fun i => (W i).post (a.src i) (X i))) : a.Recover X Y :=
  BundleLaws.recover_iff.mpr ⟨cut,reg,pre,post⟩

theorem Recover.adm_pre (h : a.Recover X Y) :
    Adm U W (fun i => (W i).pre (a.src i) (X i)) :=
  (BundleLaws.recover_iff.mp h).2.2.1

theorem Recover.adm_post (h : a.Recover X Y) :
    Adm U W (fun i => (W i).post (a.src i) (X i)) :=
  (BundleLaws.recover_iff.mp h).2.2.2

theorem FullCut.congr {F F' G} (h : a.FullCut F G) (e : ∀ᶠ i in U, F i = F' i) :
    a.FullCut F' G :=
  ⟨(h.host.and e).mono (fun _ ⟨hi,he⟩ => he ▸ hi), h.le, h.pass.congr (e.mono fun _ he =>
    congrArg _ he)⟩
end BLink
end
namespace TLink
variable [L.FractionLaws] [L.CutLaws]
variable {x y : L.TLink} {A A' : ∀ i, (W i).C.Cut} {B B' : V.C.Cut}
namespace Cut

theorem mono (h : x.Cut A B) (k : x.Cut A' B') (e : ∀ᶠ i in U, A i ≤ A' i) : B ≤ B' :=
  CutLaws.mono h k e

theorem eq_of (h : x.Cut A B) (k : x.Cut A' B') (e : ∀ᶠ i in U, A i = A' i) : B = B' :=
  le_antisymm (h.mono k (e.mono fun _ he => he.le)) (k.mono h (e.mono fun _ he => he.ge))

theorem unique (h : x.Cut A B) (k : x.Cut A B') : B = B' :=
  h.eq_of k (.of_forall fun _ => rfl)

theorem congr (h : x.Cut A B) (e : ∀ᶠ i in U, A i = A' i) : x.Cut A' B := by
  obtain ⟨B', k⟩ := CutLaws.total x (F := A') ((h.host.and e).mono fun _ ⟨hi,he⟩ => he ▸ hi)
  rwa [h.eq_of k e]

theorem charge (h : x.Cut A B) :
    Tendsto (fun i => (W i).charge (A i)) U (𝓝 (V.charge B)) :=
  CutLaws.charge h

theorem bot (x : L.TLink) : x.Cut (fun _ => ⊥) ⊥ :=
  CutLaws.bot x

theorem full (x : L.TLink) : x.Cut (fun i => (x.src i).full) x.tgt.full :=
  CutLaws.full x

theorem sup (h : x.Cut A B) (k : x.Cut A' B') :
    x.Cut (fun i => A i ⊔ A' i) (B ⊔ B') :=
  CutLaws.sup h k

theorem inf (h : x.Cut A B) (k : x.Cut A' B') :
    x.Cut (fun i => A i ⊓ A' i) (B ⊓ B') :=
  CutLaws.inf h k

theorem box (h : x.Cut A B) (k : y.Cut A' B') :
    (x.plus y).Cut (fun i => (x.src i).box (y.src i) (A i) (A' i)) (x.tgt.box y.tgt B B') :=
  CutLaws.box h k

theorem mul (h : x.Cut A B) (k : y.Cut A' B') :
    (x * y).Cut (fun i => A i * A' i) (B * B') :=
  CutLaws.mul h k

theorem mulLeft (h : x.Cut A B) (a : L.BLink) :
    (x.mulLeft a).Cut (fun i => (a.src i).full * A i) (a.tgt.full * B) :=
  CutLaws.mul_left a h

theorem mulRight (h : x.Cut A B) (a : L.BLink) :
    (x.mulRight a).Cut (fun i => A i * (a.src i).full) (B * a.tgt.full) :=
  CutLaws.mul_right a h
end Cut
variable (x)

theorem d : Tendsto (fun i => (W i).d (x.src i)) U (𝓝 (V.d x.tgt)) :=
  (Cut.full x).charge

theorem cut_restrict (A : ∀ i, (W i).C.Cut) :
    x.Cut (fun i => A i ⊓ (x.src i).full) (x.cut A) :=
  Classical.epsilon_spec (CutLaws.total x (.of_forall fun _ => inf_le_right))

theorem cut_le_full (A : ∀ i, (W i).C.Cut) : x.cut A ≤ x.tgt.full := (x.cut_restrict A).le

theorem cut_self (h : ∀ᶠ i in U, A i ≤ (x.src i).full) : x.Cut A (x.cut A) :=
  (x.cut_restrict A).congr (h.mono fun _ hi => inf_eq_left.mpr hi)

variable {x} in
theorem Cut.eq (h : x.Cut A B) : x.cut A = B := (x.cut_self h.host).unique h

theorem cut_mono (h : ∀ᶠ i in U, A i ≤ A' i) : x.cut A ≤ x.cut A' :=
  (x.cut_restrict A).mono (x.cut_restrict A') (h.mono fun _ hi => inf_le_inf hi le_rfl)

theorem cut_congr (h : ∀ᶠ i in U, A i = A' i) : x.cut A = x.cut A' :=
  (x.cut_restrict A).eq_of (x.cut_restrict A') (h.mono fun _ hi => by rw [hi])

@[simp] theorem cut_bot : x.cut (fun _ => ⊥) = ⊥ := (Cut.bot x).eq

@[simp] theorem cut_full : x.cut (fun i => (x.src i).full) = x.tgt.full := (Cut.full x).eq

theorem cut_inf (A A' : ∀ i, (W i).C.Cut) :
    x.cut (fun i => A i ⊓ A' i) = x.cut A ⊓ x.cut A' :=
  (x.cut_restrict _).eq_of ((x.cut_restrict A).inf (x.cut_restrict A'))
    (.of_forall fun _ => by rw [inf_inf_inf_comm, inf_idem])

theorem cut_sup (A A' : ∀ i, (W i).C.Cut) :
    x.cut (fun i => A i ⊔ A' i) = x.cut A ⊔ x.cut A' :=
  (x.cut_restrict _).eq_of ((x.cut_restrict A).sup (x.cut_restrict A'))
    (.of_forall fun _ => Sheet.Cut.sup_inf_full_distrib ..)
end TLink
namespace Lines
variable [L.FractionLaws] [L.PlaceLaws]
variable {v v' : ∀ i, (W i).Place} {w w' : V.Place} (p : L.Lines v w)
include p

theorem coprime (p' : L.Lines v' w') (h : ∀ᶠ i in U, (v i).Coprime (v' i)) :
    w.Coprime w' :=
  PlaceLaws.coprime p p' h

theorem red_surj {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) {B}
    (le : B ≤ (w.red h a.tgt).full) : ∃ A, (p.red hh a).Cut A B :=
  PlaceLaws.red_surj p hh a le

theorem spec_reg {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) {X Y} (hX : a.g.Cut X Y)
    (dom : ∀ᶠ i in U, (v i).Dom (a.src i) (X i)) (reg : V.Reg a.tgt Y) :
    (p.red hh a).Cut (fun i => (v i).spec h (a.src i) (X i)) (w.spec h a.tgt Y) :=
  PlaceLaws.spec_reg p hh a hX dom reg
end Lines
variable (L) [L.FractionLaws] [L.PlaceLaws]

theorem exists_lines (v : ∀ i, (W i).Place) (r : ℝ) (h : ∀ᶠ i in U, (v i).weight = r) :
    ∃ w, L.Lines v w :=
  PlaceLaws.exists_lines v r h

theorem exists_specializes (v : ∀ i, (W i).Place) (r : ℝ) (h : ∀ᶠ i in U, (v i).weight = r)
    (ext : ∀ᶠ i in U, (v i).Extended) : ∃ w, L.Specializes v w :=
  PlaceLaws.exists_specializes v r h ext
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end
end

-- Cat.Maps.Total.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem arr_idT (X : C.Ob) : F.arr X.id = (F.ob X).id :=
  F.arr_id (F.dom_all _)

theorem arr_addT (p : f.Par g) : F.arr (f + g) = F.arr f + F.arr g :=
  F.arr_add p (F.dom_all _) (F.dom_all _)

theorem arr_compT (m : f.tgt = g.src) : F.arr ((Arr.comp g f)) = (Arr.comp (F.arr g) (F.arr f)) :=
  F.arr_comp m (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_zeroT (X : C.Ob) (Y : C.Ob) : F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) :=
  F.arr_zero (F.dom_all _) (F.dom_all _)

theorem arr_negT (f : C.Arr) : F.arr (-f) = -F.arr f :=
  F.arr_neg (F.dom_all _) (F.dom_all _)

theorem arr_subT (p : f.Par g) : F.arr (f - g) = F.arr f - F.arr g :=
  F.arr_sub p (F.dom_all _) (F.dom_all _)

theorem iso_arrT (i : f.Iso) : (F.arr f).Iso :=
  F.iso_arr i (F.dom_all _)

theorem arr_invT (i : f.Iso) : F.arr f.inv = (F.arr f).inv :=
  F.arr_inv i (F.dom_all _)

theorem addator_inlT (X : C.Ob) (Y : C.Ob) :
    (Arr.comp (F.addator X Y) (F.arr (X.inl Y))) = (F.ob X).inl (F.ob Y) :=
  F.addator_inl (F.dom_all _) (F.dom_all _)

theorem addator_inrT (X : C.Ob) (Y : C.Ob) :
    (Arr.comp (F.addator X Y) (F.arr (X.inr Y))) = (F.ob X).inr (F.ob Y) :=
  F.addator_inr (F.dom_all _) (F.dom_all _)

theorem iso_addatorT (X : C.Ob) (Y : C.Ob) : (F.addator X Y).Iso :=
  F.iso_addator (F.dom_all _) (F.dom_all _)

theorem exact_arrT [F.MidExact] (h : Exact f g) : Exact (F.arr f) (F.arr g) :=
  F.exact_arr h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem shortExact_arrT [F.ExactOn] (h : ShortExact f g) : ShortExact (F.arr f) (F.arr g) :=
  F.shortExact_arr h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem mono_arrT [F.MidExact] (h : f.Mono) : (F.arr f).Mono :=
  F.mono_arr h (F.dom_all _) (F.dom_all _)

theorem epi_arrT [F.MidExact] (h : f.Epi) : (F.arr f).Epi :=
  F.epi_arr h (F.dom_all _) (F.dom_all _)
section
variable [F.StrictAdd]

theorem arr_fstT (X : C.Ob) (Y : C.Ob) : F.arr (X.fst Y) = (F.ob X).fst (F.ob Y) :=
  F.arr_fst (F.dom_all _) (F.dom_all _)

theorem arr_sndT (X : C.Ob) (Y : C.Ob) : F.arr (X.snd Y) = (F.ob X).snd (F.ob Y) :=
  F.arr_snd (F.dom_all _) (F.dom_all _)

theorem addator_eq_idT (X : C.Ob) (Y : C.Ob) : F.addator X Y = ((HasPlus.plus (F.ob X) (F.ob Y))).id :=
  F.addator_eq_id (F.dom_all _) (F.dom_all _)

theorem ob_plusT (X : C.Ob) (Y : C.Ob) : F.ob ((HasPlus.plus X Y)) = (HasPlus.plus (F.ob X) (F.ob Y)) :=
  F.ob_plus (F.dom_all _) (F.dom_all _)

theorem arr_inlT (X : C.Ob) (Y : C.Ob) : F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) :=
  F.arr_inl (F.dom_all _) (F.dom_all _)

theorem arr_inrT (X : C.Ob) (Y : C.Ob) : F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) :=
  F.arr_inr (F.dom_all _) (F.dom_all _)
end
variable [F.PP]

theorem cut_fullT (X : C.Ob) : F.cut X.full = (F.ob X).full :=
  F.cut_full (F.dom_all _)

theorem cut_le_fullT (u : U ≤ X.full) : F.cut U ≤ (F.ob X).full :=
  F.cut_le_full (F.dom_all _) u

theorem cut_le_srcT (u : U ≤ f.src.full) : F.cut U ≤ (F.arr f).src.full :=
  F.cut_le_src (F.dom_all _) u

theorem cut_le_tgtT (u : U ≤ f.tgt.full) : F.cut U ≤ (F.arr f).tgt.full :=
  F.cut_le_tgt (F.dom_all _) u

theorem cut_infT (u : U ≤ X.full) (v : V ≤ X.full) : F.cut (U ⊓ V) = F.cut U ⊓ F.cut V :=
  F.cut_inf (F.dom_all _) u v

theorem cut_mapT (u : U ≤ f.src.full) : F.cut (f.map U) = (F.arr f).map (F.cut U) :=
  F.cut_map (F.dom_all _) (F.dom_all _) u

theorem cut_comapT (u : U ≤ f.tgt.full) : F.cut (f.comap U) = (F.arr f).comap (F.cut U) :=
  F.cut_comap (F.dom_all _) (F.dom_all _) u

theorem cut_imT (f : C.Arr) : F.cut f.im = (F.arr f).im :=
  F.cut_im (F.dom_all _) (F.dom_all _)

theorem cut_kerT (f : C.Arr) : F.cut f.ker = (F.arr f).ker :=
  F.cut_ker (F.dom_all _) (F.dom_all _)

theorem link_cutT (u : U ≤ X.full) : (F.link X).cut U = F.cut U :=
  F.link_cut (F.dom_all _) u

theorem addator_boxT (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.addator X Y).map (F.cut (X.box Y U V)) = (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) :=
  F.addator_box (F.dom_all _) (F.dom_all _) u v

theorem addator_graphT (f : C.Arr) : (F.addator f.src f.tgt).map (F.cut f.graph) = (F.arr f).graph :=
  F.addator_graph (F.dom_all _) (F.dom_all _)
variable [F.StrictAdd]

theorem cut_boxT (u : U ≤ X.full) (v : V ≤ Y.full) :
    F.cut (X.box Y U V) = (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) :=
  F.cut_box (F.dom_all _) (F.dom_all _) u v

theorem cut_graphT (f : C.Arr) : F.cut f.graph = (F.arr f).graph :=
  F.cut_graph (F.dom_all _) (F.dom_all _)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end

-- C03.Coh.Basic.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Bundle
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

@[simp] theorem rk_eta (A) : (W.η.ob A).rk = W.r A := rfl

theorem r_nonneg (A) : 0 ≤ W.r A := (W.η.ob A).rk_nonneg

theorem tor_iff : W.Tor A ↔ (W.η.ob A).full = ⊥ := Ob.rk_eq_zero

theorem tor_iff_zero : W.Tor A ↔ W.η.ob A = 0 :=
  (W.tor_iff).trans ⟨StrictZero.eq_zero _, fun h => by simp [h]⟩

@[simp] theorem tor_zero : W.Tor 0 := W.tor_iff.mpr W.η.full_ob_zero

@[simp] theorem r_zero : W.r 0 = 0 := W.tor_zero

theorem r_mono (hf : (Arr.On f A B)) (m : f.Mono) : W.r A ≤ W.r B := by
  simpa only [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt, rk_eta] using (W.η.mono_arrT m).rk_le

theorem r_epi (hf : (Arr.On f A B)) (m : f.Epi) : W.r B ≤ W.r A := by
  simpa only [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt, rk_eta] using (W.η.epi_arrT m).rk_le

theorem r_iso (hf : (Arr.On f A B)) (m : f.Iso) : W.r A = W.r B :=
  (W.r_mono hf m.mono).antisymm (W.r_epi hf m.epi)

theorem r_shortExact (h : ShortExact f g) : W.r f.tgt = W.r f.src + W.r g.tgt := by
  simpa only [W.η.src_arr, W.η.tgt_arr, rk_eta] using (W.η.shortExact_arrT h).rk_eq

@[simp] theorem r_plus (A B) : W.r ((HasPlus.plus A B)) = W.r A + W.r B :=
  W.r_shortExact (A.shortExact_inl_sndP B)

theorem r_sub (h : U ≤ A.full) : W.r (A.sub U) = len (W.η.cut U) := by
  have m := W.η.mono_arrT (A.mono_incl U)
  rw [← Ob.im_incl h, W.η.cut_imT, Arr.len_im, m.len_eq, W.η.src_arr, Ob.src_incl,
    W.rk_eta, Ob.im_incl h]

theorem r_quot (h : U ≤ A.full) :
    W.r (A.quot U) = W.r A - len (W.η.cut U) := by
  rw [eq_sub_iff_add_eq, add_comm, ← W.r_sub h]
  simpa only [Ob.src_incl, Ob.tgt_incl, Ob.tgt_proj] using (W.r_shortExact (A.shortExact U)).symm

@[simp] theorem tor_plus : W.Tor ((HasPlus.plus A B)) ↔ W.Tor A ∧ W.Tor B := by
  unfold Tor
  rw [r_plus, add_eq_zero_iff_of_nonneg (W.r_nonneg A) (W.r_nonneg B)]

theorem tor_shortExact (h : ShortExact f g) :
    W.Tor f.tgt ↔ W.Tor f.src ∧ W.Tor g.tgt := by
  unfold Tor
  rw [W.r_shortExact h, add_eq_zero_iff_of_nonneg (W.r_nonneg _) (W.r_nonneg _)]

theorem tor_sub (h : U ≤ A.full) : W.Tor (A.sub U) ↔ W.η.cut U = ⊥ := by
  rw [Tor, W.r_sub h, Cut.len_eq_zero]
namespace Tor
variable {W}

theorem r_eq (h : W.Tor A) : W.r A = 0 := h

theorem eta (h : W.Tor A) : W.η.ob A = 0 := W.tor_iff_zero.mp h

theorem of_mono (h : W.Tor B) (hf : (Arr.On f A B)) (m : f.Mono) : W.Tor A :=
  le_antisymm ((W.r_mono hf m).trans_eq h.r_eq) (W.r_nonneg _)

theorem of_epi (h : W.Tor A) (hf : (Arr.On f A B)) (e : f.Epi) : W.Tor B :=
  le_antisymm ((W.r_epi hf e).trans_eq h.r_eq) (W.r_nonneg _)

theorem sub (h : W.Tor A) (U) : W.Tor (A.sub U) :=
  h.of_mono (A.incl_on U) (A.mono_incl U)

theorem quot (h : W.Tor A) (U) : W.Tor (A.quot U) :=
  h.of_epi (A.proj_on U) (A.epi_proj U)

theorem plus (h : W.Tor A) (k : W.Tor B) : W.Tor ((HasPlus.plus A B)) :=
  W.tor_plus.mpr ⟨h,k⟩

theorem cut (h : W.Tor A) (hu : U ≤ A.full) : W.η.cut U = ⊥ :=
  (W.tor_sub hu).mp (h.sub U)
end Tor

@[simp] theorem charge_full (A) : W.charge A.full = W.d A := rfl

@[simp] theorem charge_obj (A) : W.charge.obj A = W.d A := rfl

@[simp] theorem d_zero : W.d 0 = 0 := W.charge.obj_zero

@[simp] theorem d_plus (A B) : W.d ((HasPlus.plus A B)) = W.d A + W.d B := W.charge.obj_plusP ..

theorem d_iso (hf : (Arr.On f A B)) (i : f.Iso) : W.d A = W.d B := by
  rw [← hf.src, ← hf.tgt]
  exact W.charge.obj_iso i

theorem d_im (hf : f.src = A) (m : f.Mono) : W.charge f.im = W.d A := by
  rw [← hf]; exact W.charge.arr_mono m

theorem d_shortExact (h : ShortExact f g) : W.d f.tgt = W.d f.src + W.d g.tgt :=
  W.charge.shortExact h

theorem d_sub (h : U ≤ A.full) : W.d (A.sub U) = W.charge U := W.charge.obj_sub _ _ h

theorem d_quot (h : U ≤ A.full) : W.d (A.quot U) = W.d A - W.charge U := W.charge.obj_quot _ _ h
namespace Tor
variable {W}

theorem d_nonneg (h : W.Tor A) : 0 ≤ W.d A := by
  by_cases e : A.full = ⊥
  · rw [d,e,W.charge.zero]
  · exact (W.tor_pos h e).le

theorem full_eq_bot (h : W.Tor A) (k : W.d A ≤ 0) : A.full = ⊥ :=
  by_contra fun h' => (W.tor_pos h h').not_ge k

theorem eq_zero [W.Strict] (h : W.Tor A) (k : W.d A ≤ 0) : A = 0 :=
  StrictZero.eq_zero _ (h.full_eq_bot k)
end Tor

theorem charge_pos (h : U ≤ A.full) (e : W.η.cut U = ⊥) (hU : U ≠ ⊥) : 0 < W.charge U := by
  rw [← W.d_sub h]
  apply W.tor_pos ((W.tor_sub h).mpr e)
  intro E
  apply hU
  have := Arr.map_full (A.src_incl U)
  rw [E, Arr.map_bot, Ob.im_incl h] at this
  exact this.symm

theorem charge_lt (l : U < V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V) :
    W.charge U < W.charge V := by
  have u := l.le.trans h
  have ne : (A.proj U).map V ≠ ⊥ := by
    (focus (rewrite [Ne, Arr.map_eq_bot_iff, Ob.ker_proj u]; rotate_left; exact le_trans h (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Ob.src_proj A U)) (le_refl A.full)); try with_reducible rfl))
    exact l.not_ge
  have eq : W.η.cut ((A.proj U).map V) = ⊥ := by
    (focus (rewrite [W.η.cut_mapT, ← e, ← W.η.cut_mapT, Ob.map_proj_selfP, W.η.cut_bot]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Ob.src_proj A U)) (le_refl A.full)); exact le_trans h (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Ob.src_proj A U)) (le_refl A.full)); try with_reducible rfl))
  have pos := W.charge_pos ((A.proj U).map_le_full V) eq ne
  rwa [W.charge.map_proj _ _ u _ h, Charge.gap, inf_eq_right.mpr l.le, sub_pos] at pos

theorem charge_le (l : U ≤ V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V) :
    W.charge U ≤ W.charge V := by
  rcases l.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (W.charge_lt lt h e).le

theorem eq_of_charge_le (l : U ≤ V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V)
    (h' : W.charge V ≤ W.charge U) : U = V :=
  l.eq_or_lt.resolve_right fun lt => h'.not_gt (W.charge_lt lt h e)

theorem charge_strict (h : U ≤ A.full) (e : W.η.cut U = ⊥) : W.charge.Strict U := by
  intro L l R r hLR
  apply W.charge_lt hLR (le_trans r h)
  rw [le_bot_iff.mp ((W.η.cut_mono l).trans_eq e), le_bot_iff.mp ((W.η.cut_mono r).trans_eq e)]

theorem Tor.strict {W : Coh} {A} (h : W.Tor A) : W.charge.Strict A.full :=
  W.charge_strict le_rfl (h.cut le_rfl)

theorem eta_iso_of_mono (hf : (Arr.On f A B)) (m : f.Mono) (h : W.r B ≤ W.r A) :
    (W.η.arr f).Iso :=
  (W.η.mono_arrT m).iso_of_le (by simpa [hf.src, hf.tgt])

theorem eta_iso_of_epi (hf : (Arr.On f A B)) (m : f.Epi) (h : W.r A ≤ W.r B) :
    (W.η.arr f).Iso :=
  (W.η.epi_arrT m).iso_of_le (by simpa [hf.src, hf.tgt])

theorem d_mono (hf : (Arr.On f A B)) (m : f.Mono) (e : (W.η.arr f).Epi) : W.d A ≤ W.d B := by
  rw [← W.d_im hf.src m, ← W.charge_full, ← hf.tgt]
  apply W.charge_le f.im_le_full le_rfl
  rw [W.η.cut_imT, W.η.cut_fullT, e.im, W.η.tgt_arr]

theorem iso_of_mono (hf : (Arr.On f A B)) (m : f.Mono) (e : (W.η.arr f).Epi)
    (h : W.d B ≤ W.d A) : f.Iso := by
  rw [← W.d_im hf.src m, ← W.charge_full, ← hf.tgt] at h
  refine ⟨m, W.eq_of_charge_le f.im_le_full le_rfl ?_ h⟩
  rw [W.η.cut_imT, W.η.cut_fullT, e.im, W.η.tgt_arr]

theorem d_epi_eq (hf : (Arr.On f A B)) (e : f.Epi) : W.d A = W.d B + W.charge f.ker := by
  rw [← hf.src, ← hf.tgt, ← W.charge_obj, ← W.charge.arr_add_ker f, W.charge.arr_epi e]
  rfl

theorem charge_nonneg (h : U ≤ A.full) (e : W.η.cut U = ⊥) : 0 ≤ W.charge U := by
  rw [← W.charge.zero]
  exact W.charge_le bot_le h ((W.η.cut_bot).trans e.symm)

theorem d_epi (hf : (Arr.On f A B)) (e : f.Epi) (m : (W.η.arr f).Mono) : W.d B ≤ W.d A := by
  rw [W.d_epi_eq hf e, le_add_iff_nonneg_right]
  exact W.charge_nonneg f.ker_le_full ((W.η.cut_kerT f).trans m.ker)

theorem iso_of_epi (hf : (Arr.On f A B)) (e : f.Epi) (m : (W.η.arr f).Mono)
    (h : W.d A ≤ W.d B) : f.Iso := by
  refine ⟨?_, e⟩
  rw [W.d_epi_eq hf e, add_le_iff_nonpos_right] at h
  exact by_contra fun ne =>
    h.not_gt (W.charge_pos f.ker_le_full ((W.η.cut_kerT f).trans m.ker) ne)

theorem bundle_of_full (h : A.full = ⊥) : W.Bundle A :=
  (W.bundle_iff _).mpr fun _ l _ => le_bot_iff.mp (l.trans_eq h)

@[simp] theorem bundle_zero : W.Bundle 0 := W.bundle_of_full (by simp)
namespace Bundle
variable {W}

theorem cut_eq_bot (h : W.Bundle A) (u : U ≤ A.full) (e : W.η.cut U = ⊥) : U = ⊥ :=
  (W.bundle_iff _).mp h u e

theorem full_eq_bot (h : W.Bundle A) (t : W.Tor A) : A.full = ⊥ :=
  h.cut_eq_bot le_rfl (t.cut le_rfl)

theorem eq_zero [W.Strict] (h : W.Bundle A) (t : W.Tor A) : A = 0 :=
  StrictZero.eq_zero _ (h.full_eq_bot t)

theorem r_pos' (h : W.Bundle A) (ne : A.full ≠ ⊥) : 0 < W.r A :=
  (W.r_nonneg A).lt_of_ne' fun t => ne (h.full_eq_bot t)

theorem r_pos [W.Strict] (h : W.Bundle A) (ne : A ≠ 0) : 0 < W.r A :=
  (W.r_nonneg A).lt_of_ne' fun t => ne (h.eq_zero t)

theorem map_eq_bot (h : W.Bundle B) (ht : f.tgt = B)
    (u : U ≤ f.src.full) (e : W.η.cut U = ⊥) : f.map U = ⊥ := by
  apply h.cut_eq_bot (by exact le_trans (Arr.map_le_full f U) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) ht) (le_refl B.full)))
  rw [W.η.cut_mapT u, e, Arr.map_bot]

theorem le_ker (h : W.Bundle B) (ht : f.tgt = B)
    (u : U ≤ f.src.full) (e : W.η.cut U ≤ (W.η.arr f).ker) : U ≤ f.ker := by
  rw [← Arr.map_eq_bot_iff u]
  apply h.cut_eq_bot (by exact le_trans (Arr.map_le_full f U) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) ht) (le_refl B.full)))
  rwa [W.η.cut_mapT u, Arr.map_eq_bot_iff (W.η.cut_le_srcT u)]

theorem of_mono (h : W.Bundle B) (hf : (Arr.On f A B)) (m : f.Mono) : W.Bundle A := by
  rw [← hf.src, W.bundle_iff]
  intro U u e
  apply (m.map_inj u bot_le).mp
  rw [h.map_eq_bot hf.tgt u e, Arr.map_bot]

theorem sub (h : W.Bundle A) (U) : W.Bundle (A.sub U) :=
  h.of_mono (A.incl_on U) (A.mono_incl U)

theorem of_iso (h : W.Bundle A) (hf : (Arr.On f A B)) (i : f.Iso) : W.Bundle B :=
  h.of_mono (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_inv f) (Arr.on_iff.mp hf).right, Eq.trans (Arr.tgt_inv f) (Arr.on_iff.mp hf).left⟩) i.inv.mono

theorem mono (h : W.Bundle A) (s : f.src = A) (m : (W.η.arr f).Mono) : f.Mono :=
  h.cut_eq_bot (by exact le_trans (Arr.ker_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) s) (le_refl A.full))) ((W.η.cut_kerT f).trans m.ker)

theorem mono_iff (h : W.Bundle A) (s : f.src = A) : (W.η.arr f).Mono ↔ f.Mono :=
  ⟨h.mono s, W.η.mono_arrT⟩

theorem d_le (h : W.Bundle A) (hf : (Arr.On f A B)) (i : (W.η.arr f).Iso) :
    W.d A ≤ W.d B :=
  W.d_mono hf (h.mono hf.src i.mono) i.epi

theorem iso (h : W.Bundle A) (hf : (Arr.On f A B)) (i : (W.η.arr f).Iso)
    (d : W.d B ≤ W.d A) : f.Iso :=
  W.iso_of_mono hf (h.mono hf.src i.mono) i.epi d

theorem eq_zero_of_tor (h : W.Bundle B) (hf : (Arr.On f A B)) (t : W.Tor A) :
    f = A.zero B := by
  rw [Arr.eq_zero_iff_im hf, ← Arr.map_full hf.src]
  exact h.map_eq_bot hf.tgt (by exact Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full)) (t.cut le_rfl)

theorem ext (h : W.Bundle B) (hf : (Arr.On f A B)) (hg : (Arr.On g A B))
    (e : W.η.arr f = W.η.arr g) : f = g := by
  have p := hf.par hg
  have zero : f - g = A.zero B := by
    (focus (rewrite [Arr.eq_zero_iff_im]; rotate_left; exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_sub f g) (Eq.trans (Arr.par_iff.mp p).left (Arr.on_iff.mp hg).left), Eq.trans (Arr.tgt_sub f g) (Eq.trans (Arr.par_iff.mp p).right (Arr.on_iff.mp hg).right)⟩; try with_reducible rfl))
    apply h.cut_eq_bot (by exact le_trans (Arr.im_le_full (f - g)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Eq.trans (Arr.tgt_sub f g) (Eq.trans (Arr.par_iff.mp p).right (Arr.on_iff.mp hg).right))) (le_refl B.full)))
    rw [W.η.cut_imT, W.η.arr_subT p, e]
    change (W.η.arr g + -(W.η.arr g)).im = ⊥
    rw [Arr.add_neg_arr, Ob.im_zero]
  refine Arr.ext p.src p.tgt fun x => ?_
  rw [← sub_eq_zero, ← Arr.sub_apply p, zero]
  rfl
end Bundle

theorem bundle_iso (hf : (Arr.On f A B)) (i : f.Iso) : W.Bundle A ↔ W.Bundle B :=
  ⟨fun h => h.of_iso hf i, fun h => h.of_mono hf i.mono⟩

theorem bundle_exact (ex : Exact f g) (m : f.Mono) (l : W.Bundle f.src) (r : W.Bundle g.tgt) :
    W.Bundle f.tgt := by
  rw [W.bundle_iff]
  intro U u e
  have u' : U ≤ g.src.full := ex.mid ▸ u
  have le := (Arr.map_eq_bot_iff u').mp (r.map_eq_bot rfl u' e)
  rw [← ex.eq] at le
  have eq : f.comap U = ⊥ := by
    apply l.cut_eq_bot (by exact Arr.comap_le_full f U)
    rw [W.η.cut_comapT u, e, Arr.comap_bot, (W.η.mono_arrT m).ker]
  rw [← Arr.map_comap_of_le le, eq, Arr.map_bot]

theorem bundle_shortExact (ex : ShortExact f g) (l : W.Bundle f.src) (r : W.Bundle g.tgt) :
    W.Bundle f.tgt :=
  W.bundle_exact ex.toExact ex.mono l r

theorem bundle_of_sub_quot (h : W.Bundle (A.sub U)) (k : W.Bundle (A.quot U)) :
    W.Bundle A := by
  simpa only [Ob.tgt_incl] using W.bundle_shortExact (A.shortExact U)
    (by rwa [Ob.src_incl]) (by rwa [Ob.tgt_proj])

@[simp] theorem bundle_plus : W.Bundle ((HasPlus.plus A B)) ↔ W.Bundle A ∧ W.Bundle B := by
  constructor
  · exact fun h => ⟨h.of_mono (by exact Arr.on_iff.mpr ⟨Ob.src_inl A B, Ob.tgt_inlP A B⟩) (A.mono_inlP B), h.of_mono (by exact Arr.on_iff.mpr ⟨Ob.src_inr A B, Ob.tgt_inrP A B⟩) (A.mono_inrP B)⟩
  · exact fun h => W.bundle_shortExact (A.shortExact_inl_sndP B) h.1 h.2

theorem Bundle.plus {W : Coh} {A B} (h : W.Bundle A) (k : W.Bundle B) :
    W.Bundle ((HasPlus.plus A B)) :=
  W.bundle_plus.mpr ⟨h,k⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
