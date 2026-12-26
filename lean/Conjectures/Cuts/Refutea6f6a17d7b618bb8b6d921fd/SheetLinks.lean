import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.SheetLengths

/- Adapted from the verified BSD community modules ClosureC08OptimizerTheory.M10_Wave and M11_Wave.
Original source openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Only the category sections used by the page construction are included.
The pointed ultralimit is supplied by the record model. -/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Link --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr

variable {C D : Sheet} (F : C.Map D)
variable {f g : C.Arr}

namespace Link
variable {F}

@[simp] theorem src_iso (l : F.Link) : l.iso.src = F.ob l.src := l.iso_on.src
@[simp] theorem tgt_iso (l : F.Link) : l.iso.tgt = l.tgt := l.iso_on.tgt
@[simp] theorem _s_link_dom (l : F.Link) : F.Dom l.src := l.dom
@[simp] theorem _s_link_isIso (l : F.Link) : l.iso.Iso := l.isIso
@[simp] theorem _s_link_mono (l : F.Link) : l.iso.Mono := l.isIso.mono
@[simp] theorem _s_link_epi (l : F.Link) : l.iso.Epi := l.isIso.epi
@[simp] theorem _s_link_inv_iso (l : F.Link) : l.iso.inv.Iso := l.isIso.inv
@[simp] theorem _s_link_inv_mono (l : F.Link) : l.iso.inv.Mono := l.isIso.inv.mono
@[simp] theorem _s_link_inv_epi (l : F.Link) : l.iso.inv.Epi := l.isIso.inv.epi
@[simp] theorem _s_dom_zero {C D : Sheet} (F : C.Map D) : F.Dom 0 := F.dom_zero
@[simp] theorem _s_iso_id {C : Sheet} (X : C.Ob) : X.id.Iso := Ob.iso_id X
@[simp] theorem _s_map_bot {C : Sheet} (f : C.Arr) : f.map ⊥ = ⊥ := Arr.map_bot f
@[simp] theorem _s_map_le_full {C : Sheet} (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full := Arr.map_le_full f U
@[simp] theorem _s_comap_le_full {C : Sheet} (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full := Arr.comap_le_full f U
@[simp] theorem _s_im_le_full {C : Sheet} (f : C.Arr) : f.im ≤ f.tgt.full := Arr.im_le_full f
@[simp] theorem _s_ker_le_full {C : Sheet} (f : C.Arr) : f.ker ≤ f.src.full := Arr.ker_le_full f
@[simp] theorem _s_box_le_full {C : Sheet} (X Y : C.Ob) (U V : C.Cut) : X.box Y U V ≤ (X.plus Y).full := Ob.box_le_full U V
@[simp] theorem _s_graph_le_full {C : Sheet} (f : C.Arr) : f.graph ≤ (f.src.plus f.tgt).full := Arr.graph_le_full f

theorem ext {l m : F.Link} (h : l.src = m.src) (e : l.iso = m.iso) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.tgt e
  cases l; cases m
  cases h; cases k; cases e
  rfl

def arr (l m : F.Link) (f : C.Arr) : D.Arr :=
  (Arr.comp ((Arr.comp (m.iso) (F.arr f))) (l.iso.inv))

@[simp] theorem src_arr (l m : F.Link) (f : C.Arr) :
    (l.arr m f).src = l.tgt := by simp [arr]
@[simp] theorem tgt_arr (l m : F.Link) (f : C.Arr) :
    (l.arr m f).tgt = m.tgt := by simp [arr]
theorem arr_on (l m : F.Link) (f : C.Arr) : (Arr.On (l.arr m f) (l.tgt) (m.tgt)) := ⟨src_arr .., tgt_arr ..⟩

theorem arr_iso (l m : F.Link) (h : f.src = l.src) :
    (Arr.comp (l.arr m f) (l.iso)) = (Arr.comp (m.iso) (F.arr f)) := by
  focus (rewrite [arr, comp_assoc, comp_assoc, l.isIso.inv_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_eq (l m : F.Link) (h : f.src = l.src)
    {g : D.Arr} (k : g.src = l.tgt)
    (e : (Arr.comp (g) (l.iso)) = (Arr.comp (m.iso) (F.arr f))) : l.arr m f = g := by
  apply l.isIso.epi.cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [arr_iso, e]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

@[simp] theorem arr_zero (l m : F.Link) :
    l.arr m (l.src.zero m.src) = l.tgt.zero m.tgt := by
  simp [arr, F.arr_zero l.dom m.dom, comp_zero, zero_comp]

@[simp] theorem arr_id (l : F.Link) :
    l.arr l l.src.id = l.tgt.id := by
  rw [arr, F.arr_id l.dom, comp_id (by simp), l.isIso.comp_inv, tgt_iso]

theorem arr_id_of (l : F.Link) {X} (h : X = l.src) :
    l.arr l X.id = l.tgt.id := h ▸ arr_id _
theorem arr_zero_of (l m : F.Link) {X Y} (h : X = l.src) (k : Y = m.src) :
    l.arr m (X.zero Y) = l.tgt.zero m.tgt := by subst X Y; exact arr_zero ..

theorem arr_comp (l m n : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (m.src) (n.src))) :
    l.arr n ((Arr.comp (g) (f))) = (Arr.comp (m.arr n g) (l.arr m f)) := by
  apply arr_eq _ _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [comp_assoc, arr_iso, ← comp_assoc, arr_iso, comp_assoc, F.arr_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_add (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (l.src) (m.src))) :
    l.arr m (f + g) = l.arr m f + l.arr m g := by
  apply arr_eq _ _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [add_comp, arr_iso, arr_iso, F.arr_add, comp_add]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_neg (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) :
    l.arr m (-f) = -l.arr m f := by
  rw [arr, arr, F.arr_neg (hf.src.symm ▸ l.dom) (hf.tgt.symm ▸ m.dom), comp_neg, neg_comp]

theorem arr_sub (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (l.src) (m.src))) :
    l.arr m (f - g) = l.arr m f - l.arr m g := by
  change l.arr m (f + -g) = l.arr m f + -l.arr m g
  focus (rewrite [arr_add, arr_neg]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem iso_arr (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (i : f.Iso) :
    (l.arr m f).Iso := by
  unfold arr
  exact (m.isIso.comp (F.iso_arr i (hf.src.symm ▸ l.dom)) (by simp [hf.tgt])).comp l.isIso.inv (by simp [hf.src])

theorem arr_inv (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (i : f.Iso) :
    m.arr l f.inv = (l.arr m f).inv := by
  have hi : (F.arr f).Iso := F.iso_arr i (hf.src.symm ▸ l.dom)
  rw [arr, arr, F.arr_inv i (hf.src.symm ▸ l.dom),
    inv_comp_eq (m.isIso.comp hi (by simp [hf.tgt])) l.isIso.inv (by simp [hf.src]),
    inv_comp_eq m.isIso hi (by simp [hf.tgt]),
    l.isIso.inv_inv, comp_assoc]

def cmp (l m : F.Link) : D.Arr := (Arr.comp (m.iso) (l.iso.inv))
@[simp] theorem src_cmp (l m : F.Link) : (l.cmp m).src = l.tgt := by simp [cmp]
@[simp] theorem tgt_cmp (l m : F.Link) : (l.cmp m).tgt = m.tgt := by simp [cmp]
theorem iso_cmp (l m : F.Link) (h : l.src = m.src) : (l.cmp m).Iso := by
  unfold cmp; exact m.isIso.comp l.isIso.inv (by simp [h])
theorem cmp_iso (l m : F.Link) (h : l.src = m.src) :
    (Arr.comp (l.cmp m) (l.iso)) = m.iso := by
  focus (rewrite [cmp, comp_assoc, l.isIso.inv_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
theorem arr_id_cmp (l m : F.Link) {X} (h : X = l.src) :
    l.arr m X.id = l.cmp m := by
  rw [arr, F.arr_id (h ▸ l.dom), h, comp_assoc, id_comp (by simp), cmp]
@[simp] theorem cmp_self (l : F.Link) : l.cmp l = l.tgt.id := by
  rw [cmp, l.isIso.comp_inv, tgt_iso]
theorem cmp_cmp (l m n : F.Link) (h : l.src = m.src) :
    (Arr.comp (m.cmp n) (l.cmp m)) = l.cmp n := by
  unfold cmp
  focus (rewrite [comp_assoc, ← comp_assoc m.iso.inv, m.isIso.inv_comp, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
theorem inv_cmp (l m : F.Link) (h : l.src = m.src) :
    (l.cmp m).inv = m.cmp l := by
  rw [cmp, inv_comp_eq m.isIso l.isIso.inv (by simp [h]), l.isIso.inv_inv, cmp]

theorem cmp_arr (l m n : F.Link) (h : f.tgt = m.src) :
    (Arr.comp (m.cmp n) (l.arr m f)) = l.arr n f := by
  calc Arr.comp (m.cmp n) (l.arr m f)
      = Arr.comp (Arr.comp n.iso m.iso.inv) (Arr.comp (Arr.comp m.iso (F.arr f)) l.iso.inv) := by
          rw [cmp, arr]
    _ = Arr.comp (Arr.comp n.iso m.iso.inv) (Arr.comp m.iso (Arr.comp (F.arr f) l.iso.inv)) := by
          rw [comp_assoc m.iso (F.arr f) l.iso.inv]
    _ = Arr.comp n.iso (Arr.comp m.iso.inv (Arr.comp m.iso (Arr.comp (F.arr f) l.iso.inv))) := comp_assoc ..
    _ = Arr.comp n.iso (Arr.comp (Arr.comp m.iso.inv m.iso) (Arr.comp (F.arr f) l.iso.inv)) := by
          rw [← comp_assoc m.iso.inv]
    _ = Arr.comp n.iso (Arr.comp (F.ob m.src).id (Arr.comp (F.arr f) l.iso.inv)) := by
          rw [m.isIso.inv_comp, src_iso]
    _ = Arr.comp n.iso (Arr.comp (F.arr f) l.iso.inv) := by
          rw [id_comp (by simp [h])]
    _ = l.arr n f := by rw [arr, comp_assoc]
theorem arr_cmp (l m n : F.Link) (h : l.src = m.src) (f : C.Arr) :
    (Arr.comp (m.arr n f) (l.cmp m)) = l.arr n f := by
  focus (rewrite [arr, cmp, comp_assoc, comp_assoc, ← comp_assoc m.iso.inv,
    m.isIso.inv_comp, id_comp, arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem eq_of_cmp {l m : F.Link} (h : l.src = m.src) (e : l.cmp m = l.tgt.id) :
    l = m := by
  apply ext h
  have k := l.cmp_iso m h
  rwa [e, id_comp (tgt_iso l)] at k

end Link

instance : Zero F.Link :=
  ⟨⟨0, 0, F.dom_zero, (F.ob 0).zero 0, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), F.zero_iso⟩⟩
instance : Inhabited F.Link := ⟨0⟩

@[simp] theorem Link.src_zero : (0 : F.Link).src = 0 := rfl
@[simp] theorem Link.tgt_zero : (0 : F.Link).tgt = 0 := rfl
theorem Link.iso_zero : (0 : F.Link).iso = (F.ob 0).zero 0 := rfl

open Classical in

def linkOf (X : C.Ob) (Y : D.Ob) (i : D.Arr) : F.Link :=
  if h : F.Dom X ∧ ((Arr.On (i) (F.ob X) (Y))) ∧ i.Iso then
    ⟨X, Y, h.1, i, h.2.1, h.2.2⟩ else 0

def link (X : C.Ob) : F.Link := F.linkOf X (F.ob X) (F.ob X).id

section
variable {X Y : C.Ob} {Z : D.Ob} {i : D.Arr}

theorem linkOf_eq (d : F.Dom X) (h : (Arr.On (i) (F.ob X) (Z))) (u : i.Iso) :
    F.linkOf X Z i = ⟨X, Z, d, i, h, u⟩ := by
  unfold linkOf; exact dite_eq_left ⟨d, h, u⟩
theorem src_linkOf (d : F.Dom X) (h : (Arr.On (i) (F.ob X) (Z))) (u : i.Iso) :
    (F.linkOf X Z i).src = X := by rw [F.linkOf_eq d h u]
@[simp] theorem src_link (d : F.Dom X) :
    (F.link X).src = X := F.src_linkOf d (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
theorem tgt_linkOf (d : F.Dom X) (h : (Arr.On (i) (F.ob X) (Z))) (u : i.Iso) :
    (F.linkOf X Z i).tgt = Z := by rw [F.linkOf_eq d h u]
@[simp] theorem tgt_link (d : F.Dom X) :
    (F.link X).tgt = F.ob X := F.tgt_linkOf d (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
theorem iso_linkOf (d : F.Dom X) (h : (Arr.On (i) (F.ob X) (Z))) (u : i.Iso) :
    (F.linkOf X Z i).iso = i := by rw [F.linkOf_eq d h u]
@[simp] theorem iso_link (d : F.Dom X) :
    (F.link X).iso = (F.ob X).id := F.iso_linkOf d (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem link_arr (h : (Arr.On (f) (X) (Y))) (d : F.Dom X) (e : F.Dom Y) :
    (F.link X).arr (F.link Y) f = F.arr f := by
  apply Link.arr_eq _ _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [iso_link, iso_link, comp_id, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

@[simp] theorem link_cmp (l : F.Link) : (F.link l.src).cmp l = l.iso := by
  have h := Link.cmp_iso (F.link l.src) l (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rwa [iso_link F l.dom, comp_id (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))] at h

theorem link_zero [F.StrictAdd] : F.link 0 = 0 := by
  refine Link.ext (src_link F F.dom_zero) ?_
  rw [iso_link F F.dom_zero, Link.iso_zero, ob_zero]
  refine Arr.ext rfl rfl fun x => ?_
  have hx := (0 : D.Ob).id_mem x; rw [Ob.full_zero, Cut.mem_bot] at hx; exact hx

end

variable {F}
namespace Link

theorem ext_mono {l m n : F.Link} (h : l.src = m.src)
    (e : l.arr n f = m.arr n f) (u : (m.arr n f).Mono) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.src e
  apply eq_of_cmp h
  apply u.cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [comp_id, arr_cmp, e]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ext_epi {l m n : F.Link} (h : l.src = m.src) (t : f.tgt = m.src)
    (e : n.arr l f = n.arr m f) (u : (n.arr m f).Epi) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.tgt e
  apply Eq.symm
  apply eq_of_cmp h.symm
  apply u.cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [id_comp, cmp_arr, e]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ext_zero {l m : F.Link} (h : l.src = m.src) (k : l.tgt = m.tgt)
    (z : l.tgt.full = ⊥) : l = m := by
  refine ext h (Arr.ext (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) fun x => ?_)
  have a := l.iso_on.apply_mem x
  have b := m.iso_on.apply_mem x
  rw [← k] at b
  rw [z, Cut.mem_bot] at a b
  exact a.trans b.symm

theorem eq_zero {l : F.Link} (h : l.src = 0) (k : l.tgt = 0) : l = 0 :=
  ext_zero (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by simp [k])

def step (l : F.Link) (f : C.Arr) (g : D.Arr) : F.Link :=
  F.linkOf f.tgt g.tgt ((Arr.comp ((Arr.comp (g) (l.iso))) ((F.arr f).inv)))

section
variable (l : F.Link) {g : D.Arr} (hf : f.src = l.src) (hg : g.src = l.tgt)
    (i : f.Iso) (j : g.Iso)
include hf hg i j

theorem src_step : (l.step f g).src = f.tgt :=
  F.src_linkOf (F.dom_iso i (hf.symm ▸ l.dom)) ⟨by simp [hf], by simp [hg]⟩ ((j.comp l.isIso (by simp [hg])).comp (F.iso_arr i (hf.symm ▸ l.dom)).inv (by simp [hf]))
theorem tgt_step : (l.step f g).tgt = g.tgt :=
  F.tgt_linkOf (F.dom_iso i (hf.symm ▸ l.dom)) ⟨by simp [hf], by simp [hg]⟩ ((j.comp l.isIso (by simp [hg])).comp (F.iso_arr i (hf.symm ▸ l.dom)).inv (by simp [hf]))
theorem iso_step : (l.step f g).iso = (Arr.comp ((Arr.comp (g) (l.iso))) ((F.arr f).inv)) :=
  F.iso_linkOf (F.dom_iso i (hf.symm ▸ l.dom)) ⟨by simp [hf], by simp [hg]⟩ ((j.comp l.isIso (by simp [hg])).comp (F.iso_arr i (hf.symm ▸ l.dom)).inv (by simp [hf]))
theorem arr_step : l.arr (l.step f g) f = g := by
  apply arr_eq _ _ hf hg
  have hi := F.iso_arr i (hf.symm ▸ l.dom)
  rw [iso_step l hf hg i j, comp_assoc, comp_assoc, hi.inv_comp, comp_id (by simp [hf])]
end

instance : HasPlus F.Link :=
  ⟨fun l m => ⟨(HasPlus.plus (l.src) (m.src)), (HasPlus.plus (l.tgt) (m.tgt)), F.dom_plus l.dom m.dom,
    (Arr.comp (((HasPlus.plus (l.iso) (m.iso)))) (F.addator l.src m.src)),
    ⟨by simp, by simp⟩,
    (l.isIso.plus m.isIso).comp (F.iso_addator l.dom m.dom) (by simp)⟩⟩

@[simp] theorem src_plus (l m : F.Link) : ((HasPlus.plus (l) (m))).src = (HasPlus.plus (l.src) (m.src)) := rfl
@[simp] theorem tgt_plus (l m : F.Link) : ((HasPlus.plus (l) (m))).tgt = (HasPlus.plus (l.tgt) (m.tgt)) := rfl
theorem iso_plus (l m : F.Link) :
    ((HasPlus.plus (l) (m))).iso = (Arr.comp (((HasPlus.plus (l.iso) (m.iso)))) (F.addator l.src m.src)) := rfl

@[simp] theorem arr_fst (l m : F.Link) :
    ((HasPlus.plus (l) (m))).arr l (l.src.fst m.src) = l.tgt.fst m.tgt := by
  apply arr_eq _ _ (by simp) (by simp)
  rw [iso_plus, ← comp_assoc, hp_arr_eq, Arr.fst_plus l.tgt_iso m.tgt_iso, comp_assoc, src_iso, src_iso, fst_addator]

@[simp] theorem arr_snd (l m : F.Link) :
    ((HasPlus.plus (l) (m))).arr m (l.src.snd m.src) = l.tgt.snd m.tgt := by
  apply arr_eq _ _ (by simp) (by simp)
  rw [iso_plus, ← comp_assoc, hp_arr_eq, Arr.snd_plus l.tgt_iso m.tgt_iso, comp_assoc, src_iso, src_iso, snd_addator]

@[simp] theorem arr_inl (l m : F.Link) :
    l.arr ((HasPlus.plus (l) (m))) (l.src.inl m.src) = l.tgt.inl m.tgt := by
  apply arr_eq _ _ (by simp) (by simp)
  rw [iso_plus, comp_assoc, addator_inl F l.dom m.dom, hp_arr_eq, Arr.plus_inl l.src_iso m.src_iso, tgt_iso, tgt_iso]

@[simp] theorem arr_inr (l m : F.Link) :
    m.arr ((HasPlus.plus (l) (m))) (l.src.inr m.src) = l.tgt.inr m.tgt := by
  apply arr_eq _ _ (by simp) (by simp)
  rw [iso_plus, comp_assoc, addator_inr F l.dom m.dom, hp_arr_eq, Arr.plus_inr l.src_iso m.src_iso, tgt_iso, tgt_iso]

variable {X Y : C.Ob}
theorem arr_fst_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    ((HasPlus.plus (l) (m))).arr l (X.fst Y) = l.tgt.fst m.tgt := by subst X Y; exact arr_fst l m
theorem arr_snd_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    ((HasPlus.plus (l) (m))).arr m (X.snd Y) = l.tgt.snd m.tgt := by subst X Y; exact arr_snd l m
theorem arr_inl_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    l.arr ((HasPlus.plus (l) (m))) (X.inl Y) = l.tgt.inl m.tgt := by subst X Y; exact arr_inl l m
theorem arr_inr_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    m.arr ((HasPlus.plus (l) (m))) (X.inr Y) = l.tgt.inr m.tgt := by subst X Y; exact arr_inr l m

theorem arr_pair (l m n : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (l.src) (n.src))) :
    l.arr ((HasPlus.plus (m) (n))) (f.pair g) = (l.arr m f).pair (l.arr n g) := by
  focus (rewrite [pair, arr_add, arr_comp _ m, arr_comp _ n, arr_inl_of, arr_inr_of,
    pair, tgt_arr, tgt_arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_copair (l m n : F.Link) (hf : (Arr.On (f) (l.src) (n.src))) (hg : (Arr.On (g) (m.src) (n.src))) :
    ((HasPlus.plus (l) (m))).arr n (f.copair g) = (l.arr n f).copair (m.arr n g) := by
  focus (rewrite [copair, arr_add, arr_comp _ l, arr_comp _ m, arr_fst_of, arr_snd_of,
    copair, src_arr, src_arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_plus (l m n p : F.Link)
    (hf : (Arr.On (f) (l.src) (n.src))) (hg : (Arr.On (g) (m.src) (p.src))) :
    ((HasPlus.plus (l) (m))).arr ((HasPlus.plus (n) (p))) ((HasPlus.plus (f) (g))) = (HasPlus.plus (l.arr n f) (m.arr p g)) := by
  focus (rewrite [plus_eq_pair f, arr_pair, arr_comp _ l, arr_comp _ m, arr_fst_of, arr_snd_of,
    plus_eq_pair (l.arr n f), src_arr, src_arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cmp_plus (l m n p : F.Link) (h : l.src = n.src) (k : m.src = p.src) :
    ((HasPlus.plus (l) (m))).cmp ((HasPlus.plus (n) (p))) = (HasPlus.plus (l.cmp n) (m.cmp p)) := by
  focus (rewrite [← arr_id_cmp _ _ rfl, src_plus, ← id_plus_id, arr_plus, arr_id_cmp, arr_id_cmp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem eq_plus {l m n : F.Link} (h : n.src = (HasPlus.plus (l.src) (m.src)))
    (fst : n.arr l (l.src.fst m.src) = l.tgt.fst m.tgt)
    (snd : n.arr m (l.src.snd m.src) = l.tgt.snd m.tgt) : n = (HasPlus.plus (l) (m)) := by
  have k : n.tgt = (HasPlus.plus (l.tgt) (m.tgt)) := by simpa using congrArg Arr.src fst
  apply eq_of_cmp (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  apply tgt_plus_ext (X := l.tgt) (Y := m.tgt) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  · focus (rewrite [comp_id, ← arr_fst, arr_cmp, fst, arr_fst]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · focus (rewrite [comp_id, ← arr_snd, arr_cmp, snd, arr_snd]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Link

variable (F)
variable {X Y : C.Ob}

theorem iso_plus_link (d : F.Dom X) (e : F.Dom Y) :
    ((HasPlus.plus (F.link X) (F.link Y))).iso = F.addator X Y := by
  focus (rewrite [Link.iso_plus, iso_link, iso_link, id_plus_id, id_comp, src_link, src_link]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem link_plus [F.StrictAdd] (d : F.Dom X) (e : F.Dom Y) :
    F.link ((HasPlus.plus (X) (Y))) = (HasPlus.plus (F.link X) (F.link Y)) := by
  apply Link.ext (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [iso_link, iso_plus_link, addator_eq_id, ob_plus]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem addator_pair (h : f.src = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    (Arr.comp (F.addator f.tgt g.tgt) (F.arr (f.pair g))) = (F.arr f).pair (F.arr g) := by
  have s := Link.arr_iso (F.link f.src) ((HasPlus.plus (F.link f.tgt) (F.link g.tgt)))
    (f := f.pair g) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [Link.arr_pair, link_arr, link_arr, iso_link, comp_id, iso_plus_link] at s; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  try exact s.symm

theorem copair_addator (h : f.tgt = g.tgt)
    (d : F.Dom f.src) (e : F.Dom g.src) (k : F.Dom f.tgt) :
    (Arr.comp ((F.arr f).copair (F.arr g)) (F.addator f.src g.src)) = F.arr (f.copair g) := by
  have s := Link.arr_iso ((HasPlus.plus (F.link f.src) (F.link g.src))) (F.link f.tgt)
    (f := f.copair g) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [Link.arr_copair, link_arr, link_arr, iso_link, id_comp, iso_plus_link] at s; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  try exact s

theorem addator_plus
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (j : F.Dom g.tgt) :
    (Arr.comp (F.addator f.tgt g.tgt) (F.arr ((HasPlus.plus (f) (g))))) =
      (Arr.comp (((HasPlus.plus (F.arr f) (F.arr g)))) (F.addator f.src g.src)) := by
  have s := Link.arr_iso ((HasPlus.plus (F.link f.src) (F.link g.src))) ((HasPlus.plus (F.link f.tgt) (F.link g.tgt)))
    (f := (HasPlus.plus (f) (g))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [Link.arr_plus, link_arr, link_arr, iso_plus_link, iso_plus_link] at s; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  try exact s.symm

variable [F.StrictAdd]

theorem arr_pair (h : f.src = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.arr (f.pair g) = (F.arr f).pair (F.arr g) := by
  rw [← addator_pair F h d e k, addator_eq_id F e k, id_comp (by rw [F.tgt_arr, Arr.tgt_pair, ← hp_ob_eq, ob_plus F e k])]

theorem arr_copair (h : f.tgt = g.tgt)
    (d : F.Dom f.src) (e : F.Dom g.src) (k : F.Dom f.tgt) :
    F.arr (f.copair g) = (F.arr f).copair (F.arr g) := by
  rw [← copair_addator F h d e k, addator_eq_id F d e, comp_id (by simp [hp_ob_eq, ob_plus F d e])]

theorem arr_plus
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (j : F.Dom g.tgt) :
    F.arr ((HasPlus.plus (f) (g))) = (HasPlus.plus (F.arr f) (F.arr g)) := by
  have h := F.addator_plus d e k j
  have ht' : (F.arr (HasPlus.plus f g)).tgt = (F.ob f.tgt).plus (F.ob g.tgt) := by
    rw [F.tgt_arr, show (HasPlus.plus f g).tgt = HasPlus.plus f.tgt g.tgt from Arr.tgt_plus f g, ob_plus F e j, hp_ob_eq]
  have hs' : (HasPlus.plus (F.arr f) (F.arr g)).src = (F.ob f.src).plus (F.ob g.src) := by
    rw [show (HasPlus.plus (F.arr f) (F.arr g)).src = HasPlus.plus (F.arr f).src (F.arr g).src from Arr.src_plus _ _, F.src_arr, F.src_arr, hp_ob_eq]
  rw [← hp_ob_eq] at ht' hs'
  rw [addator_eq_id F e j, addator_eq_id F d k, id_comp ht', comp_id hs'] at h
  exact h

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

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
    F.cut U ≤ (F.arr f).src.full := by rw [src_arr]; exact F.cut_le_full d u
theorem cut_le_tgt (d : F.Dom f.tgt) (u : U ≤ f.tgt.full) :
    F.cut U ≤ (F.arr f).tgt.full := by rw [tgt_arr]; exact F.cut_le_full d u

theorem cut_inf (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V := PP.inf _ _ d u v
theorem cut_map (d : F.Dom f.src) (e : F.Dom f.tgt) (u : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) := PP.map _ _ d e u
theorem cut_comap (d : F.Dom f.src) (e : F.Dom f.tgt) (u : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) := PP.comap _ _ d e u
theorem cut_im (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.im = (F.arr f).im := by focus (rewrite [im, cut_map, cut_full, map_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
theorem cut_ker (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.ker = (F.arr f).ker := by focus (rewrite [ker, cut_comap, cut_bot, comap_bot]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance (priority := 100) : F.MidExact where
  mid h d e k := by
    have m := h.mid
    exact ⟨by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), by rw [← cut_im F d e, h.eq, cut_ker F (m ▸ e) k]⟩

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
  rw [Epi, (F.exact_arr k d e e).eq, F.arr_zero e e, ker_zero, tgt_arr]

instance (priority := 100) [F.MidExact] : F.ExactOn where
  short h d e k := ⟨F.exact_arr h.toExact d e k, F.mono_arr h.mono d e,
    F.epi_arr h.epi (h.mid ▸ e) k⟩

namespace Link
variable {F}

theorem im_arr (l m : F.Link) (h : f.src = l.src) :
    (l.arr m f).im = m.iso.map (F.arr f).im := by
  rw [arr, l.isIso.inv.epi.im_comp (by simp [h]), Arr.im_comp]

theorem ker_arr (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    (l.arr m f).ker = l.iso.map (F.arr f).ker := by
  rw [arr, ker_comp (by simp [h.src]), m.isIso.mono.ker_comp (by simp [h.tgt]), l.isIso.comap_inv]

private theorem exact_arr_aux (l m n : F.Link) (hf : (Arr.On (f) (l.src) (m.src)))
    (hg : (Arr.On (g) (m.src) (n.src))) (h : Exact (F.arr f) (F.arr g)) :
    Exact (l.arr m f) (m.arr n g) :=
  ⟨by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), by focus (rewrite [im_arr, ker_arr, h.eq]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))⟩

theorem exact_arr [F.MidExact] (l m n : F.Link) (hf : (Arr.On (f) (l.src) (m.src)))
    (hg : (Arr.On (g) (m.src) (n.src))) (h : Exact f g) :
    Exact (l.arr m f) (m.arr n g) :=
  exact_arr_aux l m n hf hg (F.exact_arr h (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem shortExact_arr [F.ExactOn] (l m n : F.Link) (hf : (Arr.On (f) (l.src) (m.src)))
    (hg : (Arr.On (g) (m.src) (n.src))) (h : ShortExact f g) :
    ShortExact (l.arr m f) (m.arr n g) := by
  have k := F.shortExact_arr h (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  have := k.mono
  have := k.epi
  exact ⟨exact_arr_aux l m n hf hg k.toExact,
    by unfold arr; exact (m.isIso.mono.comp k.mono (by simp [hf.tgt])).comp l.isIso.inv.mono (by simp [hf.src]),
    by unfold arr; exact (n.isIso.epi.comp k.epi (by simp [hg.tgt])).comp m.isIso.inv.epi (by simp [hg.src])⟩

theorem mono_arr [F.MidExact] (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src)))
    (h : f.Mono) : (l.arr m f).Mono := by
  unfold arr
  exact (m.isIso.mono.comp (F.mono_arr h (hf.src.symm ▸ l.dom) (hf.tgt.symm ▸ m.dom)) (by simp [hf.tgt])).comp l.isIso.inv.mono (by simp [hf.src])

theorem epi_arr [F.MidExact] (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src)))
    (h : f.Epi) : (l.arr m f).Epi := by
  unfold arr
  exact (m.isIso.epi.comp (F.epi_arr h (hf.src.symm ▸ l.dom) (hf.tgt.symm ▸ m.dom)) (by simp [hf.tgt])).comp l.isIso.inv.epi (by simp [hf.src])

variable [F.PP]

theorem cut_le_full (l : F.Link) (U : C.Cut) : l.cut U ≤ l.tgt.full := by
  unfold cut; rw [← l.tgt_iso]; exact l.iso.map_le_full _

theorem cut_inf_src (l : F.Link) (U : C.Cut) : l.cut (U ⊓ l.src.full) = l.cut U := by
  simp [cut]

theorem cut_eq (l : F.Link) (h : U ≤ l.src.full) : l.cut U = l.iso.map (F.cut U) := by
  rw [cut, inf_eq_left.mpr h]

@[simp] theorem cut_bot (l : F.Link) : l.cut ⊥ = ⊥ := by simp [cut]

theorem cut_sup (l : F.Link) (U V : C.Cut) :
    l.cut (U ⊔ V) = l.cut U ⊔ l.cut V := by
  unfold cut
  rw [Cut.sup_inf_full_distrib, F.cut_sup, map_sup]

theorem cut_mono (l : F.Link) : Monotone l.cut := by
  intro U V h
  rw [← sup_eq_right, ← cut_sup, sup_eq_right.mpr h]

theorem cut_finset_sup {ι : Type*} (l : F.Link) (s : Finset ι) (U : ι → C.Cut) :
    l.cut (s.sup U) = s.sup (fun i => l.cut (U i)) := by
  unfold cut
  rw [Cut.finset_sup_inf_full_distrib, F.cut_finset_sup, map_finset_sup]

theorem cut_inf (l : F.Link) (U V : C.Cut) :
    l.cut (U ⊓ V) = l.cut U ⊓ l.cut V := by
  unfold cut
  rw [← l.isIso.mono.map_inf, ← F.cut_inf l.dom inf_le_right inf_le_right, inf_inf_inf_comm U _ V, inf_idem]

@[simp] theorem cut_full (l : F.Link) : l.cut l.src.full = l.tgt.full := by
  rw [cut_eq l le_rfl, F.cut_full l.dom, map_full l.src_iso, l.isIso.epi.im, tgt_iso]

theorem cut_full_of (l : F.Link) (h : X = l.src) :
    l.cut X.full = l.tgt.full := h ▸ cut_full l

theorem comap_cut (l : F.Link) (U : C.Cut) :
    l.iso.comap (l.cut U) = F.cut (U ⊓ l.src.full) := by
  rw [cut, l.isIso.mono.comap_map (by rw [l.src_iso]; exact F.cut_le_full l.dom inf_le_right)]

theorem cut_map (l m : F.Link) (U : C.Cut) (h : (Arr.On (f) (l.src) (m.src))) :
    m.cut (f.map U) = (l.arr m f).map (l.cut U) := by
  rw [cut_eq m (h.tgt ▸ f.map_le_full U), cut,
      ← Arr.map_comp (l.arr m f) l.iso,
      arr_iso l m h.src,
      Arr.map_comp m.iso (F.arr f),
      ← h.src,
      ← F.cut_map (h.src.symm ▸ l.dom) (h.tgt.symm ▸ m.dom) inf_le_right,
      map_inf_src]

theorem cut_comap (l m : F.Link) (U : C.Cut) (h : (Arr.On (f) (l.src) (m.src))) :
    l.cut (f.comap U) = (l.arr m f).comap (m.cut U) := by
  apply (l.isIso.epi.comap_inj (by rw [l.tgt_iso]; exact l.cut_le_full _) (by rw [l.tgt_iso, ← Link.src_arr l m f]; exact (l.arr m f).comap_le_full _)).mp
  rw [comap_cut, inf_eq_left.mpr (by rw [← h.src]; exact f.comap_le_full U),
      ← comap_comp (by simp [h.src]), arr_iso l m h.src, comap_comp (by simp [h.tgt]),
      comap_cut, ← h.tgt, ← F.cut_comap (h.src.symm ▸ l.dom) (h.tgt.symm ▸ m.dom) inf_le_right,
      comap_inf_tgt]

theorem cut_im (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    m.cut f.im = (l.arr m f).im := by
  rw [cut_eq m (h.tgt ▸ f.im_le_full), F.cut_im (h.src.symm ▸ l.dom) (h.tgt.symm ▸ m.dom), im_arr l m h.src]

theorem cut_ker (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    l.cut f.ker = (l.arr m f).ker := by
  rw [cut_eq l (h.src ▸ f.ker_le_full), F.cut_ker (h.src.symm ▸ l.dom) (h.tgt.symm ▸ m.dom), ker_arr l m h]

theorem cmp_cut (l m : F.Link) (U : C.Cut) (h : l.src = m.src) :
    (l.cmp m).map (l.cut U) = m.cut U := by
  unfold cut
  focus (rewrite [← map_comp, cmp_iso, h]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_box (l m : F.Link) (U V : C.Cut) (h : X = l.src) (k : Y = m.src) :
    ((HasPlus.plus (l) (m))).cut (X.box Y U V) = l.tgt.box m.tgt (l.cut U) (m.cut V) := by
  focus (rewrite [box, cut_sup, cut_map l, cut_map m, arr_inl_of, arr_inr_of, box]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_graph (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    ((HasPlus.plus (l) (m))).cut f.graph = (l.arr m f).graph := by
  focus (rewrite [graph, cut_im l, arr_pair, arr_id_of, graph, src_arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Link

section
variable [F.PP]

theorem link_cut (d : F.Dom X) (u : U ≤ X.full) : (F.link X).cut U = F.cut U := by
  rw [Link.cut_eq (F.link X) (by rw [src_link F d]; exact u), iso_link F d, map_id, inf_eq_left.mpr (F.cut_le_full d u)]

theorem addator_box (d : F.Dom X) (e : F.Dom Y) (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.addator X Y).map (F.cut (X.box Y U V)) =
      (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) := by
  focus (rewrite [← iso_plus_link, ← Link.cut_eq, Link.cut_box, link_cut, link_cut, tgt_link, tgt_link]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem addator_graph (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.addator f.src f.tgt).map (F.cut f.graph) = (F.arr f).graph := by
  focus (rewrite [← iso_plus_link, ← Link.cut_eq, Link.cut_graph, link_arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

variable [F.StrictAdd]

theorem cut_box (d : F.Dom X) (e : F.Dom Y) (u : U ≤ X.full) (v : V ≤ Y.full) :
    F.cut (X.box Y U V) = (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) := by
  focus (rewrite [box, cut_sup, cut_map, cut_map, arr_inl, arr_inr, box]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_graph (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.graph = (F.arr f).graph := by
  focus (rewrite [graph, cut_im, arr_pair, arr_id, graph, src_arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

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
  short h d e k := G.shortExact_arr (F.shortExact_arr h d.1 e.1 k.1) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

instance [F.MidExact] [G.MidExact] : (G.comp F).MidExact where
  mid h d e k := G.exact_arr (F.exact_arr h d.1 e.1 k.1) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

instance [F.PP] [G.PP] : (G.comp F).PP where
  cut U := G.cut (F.cut U)
  bot := by simp
  sup _ _ := by simp [cut_sup]
  full _ d := by rw [F.cut_full d.1, G.cut_full d.2, comp_ob]
  inf _ _ _ d u v := by rw [F.cut_inf d.1 u v, G.cut_inf d.2 (F.cut_le_full d.1 u) (F.cut_le_full d.1 v)]
  map _ _ d e u := by rw [F.cut_map d.1 e.1 u, G.cut_map (by rw [F.src_arr]; exact d.2) (by rw [F.tgt_arr]; exact e.2) (F.cut_le_src d.1 u), comp_arr]
  comap _ _ d e u := by rw [F.cut_comap d.1 e.1 u, G.cut_comap (by rw [F.src_arr]; exact d.2) (by rw [F.tgt_arr]; exact e.2) (F.cut_le_tgt e.1 u), comp_arr]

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
  rw [Cut.extend_single _ p.piece_bot X u, piece, ite_eq_left d]

def pp : F.PP where
  cut := Cut.extend p.piece
  bot := Cut.extend_bot _
  full _ d := by rw [p.extend_eq d le_rfl, p.full d]
  sup := Cut.extend_sup _ p.piece_bot (by
    intro X U V u v
    by_cases d : F.Dom X
    · simpa [piece, d] using p.sup d u v
    · simp [piece, d])
  inf _ _ _ d u v := by rw [p.extend_eq d (inf_le_left.trans u), p.extend_eq d u, p.extend_eq d v, p.inf d u v]
  map _ _ d e u := by rw [p.extend_eq e (Arr.map_le_full _ _), p.extend_eq d u, p.map d e u]
  comap _ _ d e u := by rw [p.extend_eq d (Arr.comap_le_full _ _), p.extend_eq e u, p.comap d e u]

theorem cut_eq (d : F.Dom X) (u : U ≤ X.full) :
    letI := p.pp
    F.cut U = p.cut X U := p.extend_eq d u

end PPData

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem arr_idT (X : C.Ob) : F.arr X.id = (F.ob X).id :=
  F.arr_id (F.dom_all _)

theorem arr_addT (p : f.Par g) : F.arr (f + g) = F.arr f + F.arr g :=
  F.arr_add p (F.dom_all _) (F.dom_all _)

theorem arr_compT (m : f.tgt = g.src) : F.arr ((Arr.comp (g) (f))) = (Arr.comp (F.arr g) (F.arr f)) :=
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

theorem ob_plusT (X : C.Ob) (Y : C.Ob) : F.ob ((HasPlus.plus (X) (Y))) = (HasPlus.plus (F.ob X) (F.ob Y)) :=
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

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr

variable {C D E : Sheet} (F : C.Map D)
variable {X : C.Ob} {U V : C.Cut} {f i : C.Arr}

theorem dom_mono [F.ClosedSub] (m : f.Mono) (d : F.Dom f.tgt) :
    F.Dom f.src := ClosedSub.sub_closed m d
theorem dom_epi [F.ClosedQuot] (e : f.Epi) (d : F.Dom f.src) :
    F.Dom f.tgt := ClosedQuot.quot_closed e d

theorem dom_sub [C.Reg] [F.ClosedSub] (d : F.Dom X) (U) :
    F.Dom (X.sub U) := F.dom_mono (mono_incl X U) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
theorem dom_quot [C.Coker] [F.ClosedQuot] (d : F.Dom X) (U) :
    F.Dom (X.quot U) := F.dom_epi (epi_proj X U) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
theorem dom_cell [C.Ab] [F.ClosedSub] [F.ClosedQuot] (d : F.Dom X) (L H) :
    F.Dom (X.cell L H) := by unfold cell; exact F.dom_quot (F.dom_sub d H) _

instance (priority := 100) [F.Total] : F.ClosedSub where
  sub_closed _ _ := F.dom_all _
instance (priority := 100) [F.Total] : F.ClosedQuot where
  quot_closed _ _ := F.dom_all _

instance [F.ClosedSub] : F.incl.ClosedSub where
  sub_closed := F.dom_mono
instance [F.ClosedQuot] : F.incl.ClosedQuot where
  quot_closed := F.dom_epi

instance (G : D.Map E) [F.MidExact] [F.ClosedSub] [G.ClosedSub] :
    (G.comp F).ClosedSub where
  sub_closed m d := by
    have h := F.dom_mono m d.1
    refine ⟨h, ?_⟩
    simpa only [src_arr] using G.dom_mono (F.mono_arr m h d.1) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

instance (G : D.Map E) [F.MidExact] [F.ClosedQuot] [G.ClosedQuot] :
    (G.comp F).ClosedQuot where
  quot_closed e d := by
    have h := F.dom_epi e d.1
    refine ⟨h, ?_⟩
    simpa only [tgt_arr] using G.dom_epi (F.epi_arr e d.1 h) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem arr_into [F.MidExact] (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im)
    (d : F.Dom f.src) (e : F.Dom i.src) (k : F.Dom i.tgt) :
    F.arr (f.into i) = (F.arr f).into (F.arr i) := by
  symm
  apply into_eq (F.mono_arr m e k) (by rw [F.tgt_arr, F.src_arr, Arr.tgt_into])
  focus (rewrite [← arr_comp, comp_into]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact m | exact h | exact F.dom_into d e k | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_outOf [F.MidExact] (m : i.Epi) (s : f.src = i.src) (h : i.ker ≤ f.ker)
    (d : F.Dom i.src) (e : F.Dom i.tgt) (k : F.Dom f.tgt) :
    F.arr (f.outOf i) = (F.arr f).outOf (F.arr i) := by
  symm
  apply outOf_eq (F.epi_arr m d e) (by rw [F.src_arr, Arr.src_outOf, F.tgt_arr])
  focus (rewrite [← arr_comp, outOf_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact m | exact h | exact F.dom_outOf d e k | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Link
variable {F}

theorem arr_into [F.MidExact] (l m n : F.Link) (hf : (Arr.On (f) (l.src) (n.src)))
    (hi : (Arr.On (i) (m.src) (n.src))) (a : i.Mono) (h : f.im ≤ i.im) :
    l.arr m (f.into i) = (l.arr n f).into (m.arr n i) := by
  symm
  apply into_eq (m.mono_arr n hi a) (by simp [hf.2, hi.2, Link.tgt_arr])
  focus (rewrite [← arr_comp, comp_into]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_outOf [F.MidExact] (l m n : F.Link) (hf : (Arr.On (f) (n.src) (m.src)))
    (hi : (Arr.On (i) (n.src) (l.src))) (a : i.Epi) (h : i.ker ≤ f.ker) :
    l.arr m (f.outOf i) = (n.arr m f).outOf (n.arr l i) := by
  symm
  apply outOf_eq (n.epi_arr l hi a) (by simp [hf.1, hi.1, Link.src_arr])
  focus (rewrite [← arr_comp, outOf_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

variable {j : D.Arr}

theorem exists_link_mono_of (l : F.Link) (t : i.tgt = l.src) (t' : j.tgt = l.tgt)
    (a : (F.arr i).Mono) (b : j.Mono) (h : l.iso.map (F.arr i).im = j.im)
    (d : F.Dom i.src) : ∃ m : F.Link, m.src = i.src ∧ m.tgt = j.src ∧ m.arr l i = j := by
  rw [← im_comp] at h
  refine ⟨⟨i.src, j.src, d, _, ?_, iso_into (l.isIso.mono.comp a (by rw [l.src_iso, F.tgt_arr, t])) b (by rw [Arr.tgt_comp, l.tgt_iso, t']) h⟩, rfl, rfl, ?_⟩
  · exact ⟨by simp [F.src_arr], by simp [t', l.tgt_iso]⟩
  · exact arr_eq _ _ rfl rfl (comp_into b (by simp [t', l.tgt_iso]) h.le)

theorem exists_link_epi_of (l : F.Link) (s : i.src = l.src) (s' : j.src = l.tgt)
    (a : (F.arr i).Epi) (b : j.Epi) (h : l.iso.map (F.arr i).ker = j.ker)
    (d : F.Dom i.tgt) : ∃ m : F.Link, m.src = i.tgt ∧ m.tgt = j.tgt ∧ l.arr m i = j := by
  have h' : ((Arr.comp (j) (l.iso))).ker = (F.arr i).ker := by
    rw [ker_comp (by rw [s', l.tgt_iso]), ← h, l.isIso.mono.comap_map (by rw [l.src_iso, ← s, ← F.src_arr]; exact Arr.ker_le_full _)]
  refine ⟨⟨i.tgt, j.tgt, d, _, ?_, iso_outOf (b.comp l.isIso.epi (by rw [s', l.tgt_iso])) a (by rw [Arr.src_comp, l.src_iso, F.src_arr, s]) h'⟩, rfl, rfl, ?_⟩
  · exact ⟨by simp [F.tgt_arr], by simp [s', l.tgt_iso]⟩
  · exact arr_eq _ _ s s' (outOf_comp a (by simp [s, l.src_iso]) h'.ge).symm

variable [F.PP]

theorem exists_link_mono (l : F.Link) (t : i.tgt = l.src) (t' : j.tgt = l.tgt)
    (a : i.Mono) (b : j.Mono) (h : l.cut i.im = j.im)
    (d : F.Dom i.src) : ∃ m : F.Link, m.src = i.src ∧ m.tgt = j.src ∧ m.arr l i = j := by
  rw [cut_eq l (t ▸ i.im_le_full), F.cut_im d (t.symm ▸ l.dom)] at h
  exact l.exists_link_mono_of t t' (F.mono_arr a d (t.symm ▸ l.dom)) b h d

theorem exists_link_epi (l : F.Link) (s : i.src = l.src) (s' : j.src = l.tgt)
    (a : i.Epi) (b : j.Epi) (h : l.cut i.ker = j.ker)
    (d : F.Dom i.tgt) : ∃ m : F.Link, m.src = i.tgt ∧ m.tgt = j.tgt ∧ l.arr m i = j := by
  rw [cut_eq l (s ▸ i.ker_le_full), F.cut_ker (s.symm ▸ l.dom) d] at h
  exact l.exists_link_epi_of s s' (F.epi_arr a (s.symm ▸ l.dom) d) b h d

section
variable [C.Reg] [D.Reg]

def sub (l : F.Link) (U : C.Cut) : F.Link :=
  Classical.epsilon fun m => m.src = l.src.sub U ∧ m.tgt = l.tgt.sub (l.cut U) ∧
    m.arr l (l.src.incl U) = l.tgt.incl (l.cut U)

private theorem sub_spec (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).src = l.src.sub U ∧ (l.sub U).tgt = l.tgt.sub (l.cut U) ∧
    (l.sub U).arr l (l.src.incl U) = l.tgt.incl (l.cut U) := by
  unfold sub
  have h := l.exists_link_mono (i := l.src.incl U) (j := l.tgt.incl (l.cut U))
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    (by focus (rewrite [im_incl_inf, cut_inf_src, im_incl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact l.cut_le_full U | (simp_all [Arr.on_iff, Arr.par_iff]; done))))) (by simp [d])
  rw [src_incl, src_incl] at h
  exact Classical.epsilon_spec h

@[simp] theorem src_sub (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).src = l.src.sub U := (l.sub_spec d).1
@[simp] theorem tgt_sub (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).tgt = l.tgt.sub (l.cut U) := (l.sub_spec d).2.1

theorem arr_incl (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).arr l (l.src.incl U) = l.tgt.incl (l.cut U) := (l.sub_spec d).2.2

theorem arr_incl_of (l : F.Link) (h : X = l.src) (d : F.Dom (X.sub U)) :
    (l.sub U).arr l (X.incl U) = l.tgt.incl (l.cut U) := by
  subst X
  exact l.arr_incl d

theorem eq_sub {l m : F.Link} (h : m.src = l.src.sub U)
    (e : m.arr l (l.src.incl U) = l.tgt.incl (l.cut U)) : m = (l.sub U) := by
  have d := h ▸ m.dom
  exact ext_mono (h.trans (l.src_sub d).symm) (e.trans (l.arr_incl d).symm) (by rw [l.arr_incl d]; exact Ob.mono_incl ..)

@[simp] theorem sub_inf (l : F.Link) (U : C.Cut) :
    l.sub (U ⊓ l.src.full) = l.sub U := by
  unfold sub
  rw [Ob.sub_inf, incl_inf, cut_inf_src]

end

section
variable [C.Coker] [D.Coker]

def quot (l : F.Link) (U : C.Cut) : F.Link :=
  Classical.epsilon fun m => m.src = l.src.quot U ∧ m.tgt = l.tgt.quot (l.cut U) ∧
    l.arr m (l.src.proj U) = l.tgt.proj (l.cut U)

private theorem quot_spec (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).src = l.src.quot U ∧ (l.quot U).tgt = l.tgt.quot (l.cut U) ∧
    l.arr (l.quot U) (l.src.proj U) = l.tgt.proj (l.cut U) := by
  unfold quot
  have h := l.exists_link_epi (i := l.src.proj U) (j := l.tgt.proj (l.cut U))
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    (by focus (rewrite [ker_proj_inf, cut_inf_src, ker_proj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact l.cut_le_full U | (simp_all [Arr.on_iff, Arr.par_iff]; done))))) (by simp [d])
  rw [tgt_proj, tgt_proj] at h
  exact Classical.epsilon_spec h

@[simp] theorem src_quot (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).src = l.src.quot U := (l.quot_spec d).1
@[simp] theorem tgt_quot (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).tgt = l.tgt.quot (l.cut U) := (l.quot_spec d).2.1

theorem arr_proj (l : F.Link) (d : F.Dom (l.src.quot U)) :
    l.arr (l.quot U) (l.src.proj U) = l.tgt.proj (l.cut U) := (l.quot_spec d).2.2

theorem arr_proj_of (l : F.Link) (h : X = l.src) (d : F.Dom (X.quot U)) :
    l.arr (l.quot U) (X.proj U) = l.tgt.proj (l.cut U) := by
  subst X
  exact l.arr_proj d

theorem eq_quot {l m : F.Link} (h : m.src = l.src.quot U)
    (e : l.arr m (l.src.proj U) = l.tgt.proj (l.cut U)) : m = (l.quot U) := by
  have d := h ▸ m.dom
  exact ext_epi (h.trans (l.src_quot d).symm) (by rw [Ob.tgt_proj, l.src_quot d]) (e.trans (l.arr_proj d).symm) (by rw [l.arr_proj d]; exact Ob.epi_proj ..)

@[simp] theorem quot_inf (l : F.Link) (U : C.Cut) :
    l.quot (U ⊓ l.src.full) = l.quot U := by
  unfold quot
  rw [Ob.quot_inf, proj_inf, cut_inf_src]

end

theorem arr_subMap [C.Reg] [D.Reg] (l m : F.Link)
    (t : (Arr.On (f) (l.src) (m.src))) (h : f.map U ≤ V)
    (d : F.Dom (l.src.sub U)) (e : F.Dom (m.src.sub V)) :
    (l.sub U).arr (m.sub V) (f.subMap U V) = (l.arr m f).subMap (l.cut U) (m.cut V) := by
  symm
  apply subMap_eq (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [tgt_arr, src_arr, ← arr_incl, ← arr_incl, ← arr_comp, ← arr_comp, t.incl_subMap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_quotMap [C.Coker] [D.Coker] (l m : F.Link)
    (t : (Arr.On (f) (l.src) (m.src))) (h : f.map U ≤ V)
    (d : F.Dom (l.src.quot U)) (e : F.Dom (m.src.quot V)) :
    (l.quot U).arr (m.quot V) (f.quotMap U V) = (l.arr m f).quotMap (l.cut U) (m.cut V) := by
  symm
  apply quotMap_eq (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [src_arr, tgt_arr, ← arr_proj, ← arr_proj, ← arr_comp, ← arr_comp, t.quotMap_proj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cmp_sub [C.Reg] [D.Reg] (l m : F.Link)
    (h : l.src = m.src) (d : F.Dom (l.src.sub U)) :
    (l.sub U).cmp (m.sub U) = (l.cmp m).subMap (l.cut U) (m.cut U) := by
  have e : F.Dom (m.src.sub U) := h ▸ d
  focus (rewrite [← arr_id_cmp (X := l.src.sub U), ← subMap_id,
    arr_subMap _ _ _ (by rw [map_id]; exact inf_le_left) d e, arr_id_cmp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cmp_quot [C.Coker] [D.Coker] (l m : F.Link)
    (h : l.src = m.src) (d : F.Dom (l.src.quot U)) :
    (l.quot U).cmp (m.quot U) = (l.cmp m).quotMap (l.cut U) (m.cut U) := by
  have e : F.Dom (m.src.quot U) := h ▸ d
  focus (rewrite [← arr_id_cmp (X := l.src.quot U), ← quotMap_id,
    arr_quotMap _ _ _ (by rw [map_id]; exact inf_le_left) d e, arr_id_cmp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

section
variable [C.Ab] [D.Ab] {L H : C.Cut}

def cell (l : F.Link) (L H : C.Cut) : F.Link :=
  (l.sub H).quot ((l.src.incl H).comap L)

@[simp] theorem src_cell (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.cell L H).src = l.src.cell L H := by
  unfold Ob.cell at *
  focus (rewrite [cell, src_quot, src_sub]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

@[simp] theorem tgt_cell (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.cell L H).tgt = l.tgt.cell (l.cut L) (l.cut H) := by
  unfold Ob.cell at *
  focus (rewrite [cell, tgt_quot, tgt_sub, cut_comap _ l, arr_incl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_cls (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.sub H).arr (l.cell L H) (l.src.cls L H) = l.tgt.cls (l.cut L) (l.cut H) := by
  unfold Ob.cell at e
  focus (rewrite [cell, cls, arr_proj_of, tgt_sub, cut_comap _ l, arr_incl, cls]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

end Link

variable [F.PP]

section
variable [C.Reg] [D.Reg] [F.StrictSub]

theorem arr_incl (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.arr (X.incl U) = (F.ob X).incl (F.cut U) := StrictSub.incl X U d e u

theorem ob_sub (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.ob (X.sub U) = (F.ob X).sub (F.cut U) := by
  simpa using congrArg Arr.src (F.arr_incl d e u)

theorem link_sub (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.link (X.sub U) = (F.link X).sub U := by
  apply Link.eq_sub (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [src_link, link_arr, arr_incl, tgt_link, link_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance (G : D.Map E) [E.Reg] [G.PP] [G.StrictSub] :
    (G.comp F).StrictSub where
  incl _ _ d e u := by
    have s := e.2
    rw [F.ob_sub d.1 e.1 u] at s
    have hcu := F.cut_le_full d.1 u
    focus (rewrite [comp_arr, F.arr_incl, G.arr_incl, comp_ob, comp_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact hcu | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

instance (P : C.Ob → Prop) [AdditiveDomain P] [C.Reg] :
    (inclusion P).StrictSub where
  incl _ _ _ _ _ := rfl

section
variable [C.Coker] [D.Coker] [F.StrictQuot]

theorem arr_proj (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.arr (X.proj U) = (F.ob X).proj (F.cut U) := StrictQuot.proj X U d e u

theorem ob_quot (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.ob (X.quot U) = (F.ob X).quot (F.cut U) := by
  simpa using congrArg Arr.tgt (F.arr_proj d e u)

theorem link_quot (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.link (X.quot U) = (F.link X).quot U := by
  apply Link.eq_quot (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [src_link, link_arr, arr_proj, tgt_link, link_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance (G : D.Map E) [E.Coker] [G.PP] [G.StrictQuot] :
    (G.comp F).StrictQuot where
  proj _ _ d e u := by
    have s := e.2
    rw [F.ob_quot d.1 e.1 u] at s
    have hcu := F.cut_le_full d.1 u
    focus (rewrite [comp_arr, F.arr_proj, G.arr_proj, comp_ob, comp_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact hcu | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

instance (P : C.Ob → Prop) [AdditiveDomain P] [C.Coker] :
    (inclusion P).StrictQuot where
  proj _ _ _ _ _ := rfl

theorem arr_subMap [C.Reg] [D.Reg] [F.StrictSub] (h : f.map U ≤ V)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (s : F.Dom (f.src.sub U)) (t : F.Dom (f.tgt.sub V))
    (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.subMap U V) = (F.arr f).subMap (F.cut U) (F.cut V) := by
  symm
  apply subMap_eq (by rw [F.tgt_arr, Arr.tgt_subMap, F.ob_sub e t v, F.tgt_arr])
  focus (rewrite [tgt_arr, src_arr, ← arr_incl, ← arr_incl, ← arr_comp, ← arr_comp, incl_subMap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_quotMap [C.Coker] [D.Coker] [F.StrictQuot] (h : f.map U ≤ V)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (s : F.Dom (f.src.quot U)) (t : F.Dom (f.tgt.quot V))
    (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.quotMap U V) = (F.arr f).quotMap (F.cut U) (F.cut V) := by
  symm
  apply quotMap_eq (by rw [F.src_arr, Arr.src_quotMap, F.ob_quot d s u, F.src_arr])
  focus (rewrite [src_arr, tgt_arr, ← arr_proj, ← arr_proj, ← arr_comp, ← arr_comp, quotMap_proj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

section
variable [C.Ab] [D.Ab] [F.StrictSub] [F.StrictQuot]

theorem arr_cls (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (u : U ≤ X.full) (v : V ≤ X.full) :
    F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) := by
  unfold Ob.cell at k
  focus (rewrite [cls, arr_proj, ob_sub, cut_comap, arr_incl, cls]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact Arr.comap_le_full _ _ | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ob_cell (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (u : U ≤ X.full) (v : V ≤ X.full) :
    F.ob (X.cell U V) = (F.ob X).cell (F.cut U) (F.cut V) := by
  simpa using congrArg Arr.tgt (F.arr_cls d e k u v)

theorem link_cell (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (v : V ≤ X.full) :
    F.link (X.cell U V) = (F.link X).cell U V := by
  unfold Ob.cell at k
  focus (rewrite [Ob.cell, link_quot, link_sub, Link.cell, src_link]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact Arr.comap_le_full _ _ | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalSub --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X : C.Ob} {U V : C.Cut} {f i : C.Arr}

theorem arr_intoT [F.MidExact] (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    F.arr (f.into i) = (F.arr f).into (F.arr i) :=
  F.arr_into m t h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_outOfT [F.MidExact] (m : i.Epi) (s : f.src = i.src) (h : i.ker ≤ f.ker) :
    F.arr (f.outOf i) = (F.arr f).outOf (F.arr i) :=
  F.arr_outOf m s h (F.dom_all _) (F.dom_all _) (F.dom_all _)

variable [F.PP]

section
variable [C.Reg] [D.Reg] [F.StrictSub]

theorem arr_inclT (u : U ≤ X.full) : F.arr (X.incl U) = (F.ob X).incl (F.cut U) :=
  F.arr_incl (F.dom_all _) (F.dom_all _) u

theorem ob_subT (u : U ≤ X.full) : F.ob (X.sub U) = (F.ob X).sub (F.cut U) :=
  F.ob_sub (F.dom_all _) (F.dom_all _) u

theorem link_subT (u : U ≤ X.full) : F.link (X.sub U) = (F.link X).sub U :=
  F.link_sub (F.dom_all _) (F.dom_all _) u

end

section
variable [C.Coker] [D.Coker] [F.StrictQuot]

theorem arr_projT (u : U ≤ X.full) : F.arr (X.proj U) = (F.ob X).proj (F.cut U) :=
  F.arr_proj (F.dom_all _) (F.dom_all _) u

theorem ob_quotT (u : U ≤ X.full) : F.ob (X.quot U) = (F.ob X).quot (F.cut U) :=
  F.ob_quot (F.dom_all _) (F.dom_all _) u

theorem link_quotT (u : U ≤ X.full) : F.link (X.quot U) = (F.link X).quot U :=
  F.link_quot (F.dom_all _) (F.dom_all _) u

end

theorem arr_subMapT [C.Reg] [D.Reg] [F.StrictSub] (h : f.map U ≤ V) (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.subMap U V) = (F.arr f).subMap (F.cut U) (F.cut V) :=
  F.arr_subMap h (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem arr_quotMapT [C.Coker] [D.Coker] [F.StrictQuot] (h : f.map U ≤ V) (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.quotMap U V) = (F.arr f).quotMap (F.cut U) (F.cut V) :=
  F.arr_quotMap h (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

variable [C.Ab] [D.Ab] [F.StrictSub] [F.StrictQuot]

theorem arr_clsT (u : U ≤ X.full) (v : V ≤ X.full) :
    F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) :=
  F.arr_cls (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem ob_cellT (u : U ≤ X.full) (v : V ≤ X.full) :
    F.ob (X.cell U V) = (F.ob X).cell (F.cut U) (F.cut V) :=
  F.ob_cell (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem link_cellT (U : C.Cut) (v : V ≤ X.full) : F.link (X.cell U V) = (F.link X).cell U V :=
  F.link_cell (F.dom_all _) (F.dom_all _) (F.dom_all _) v

end Conjectures.Bsd.SeedC03.Sheet.Map

end
