import Conjectures.Bsd.PortNeutralUnitary.A02

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.UP.LinkDefs.lean
section
section
noncomputable section
open Filter
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Sheet.UP
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}

structure UPLink (F : (UP U C).Map D) where
  src : ∀ i, (C i).Ob
  tgt : D.Ob
  fits : Fits U src
  dom : F.Dom (UP.ob U src)
  iso : D.Arr
  iso_on : (Arr.On iso (F.ob (UP.ob U src)) tgt)
  isIso : iso.Iso
namespace UPLink
variable {F : (UP U C).Map D}

def toLink (l : F.UPLink) : F.Link :=
  ⟨_, _, l.dom, l.iso, l.iso_on, l.isIso⟩

def ofLink (l : F.Link) {X : ∀ i, (C i).Ob}
    (hx : Fits U X) (he : UP.ob U X = l.src) : F.UPLink :=
  ⟨X, l.tgt, hx, he ▸ l.dom, l.iso, he ▸ l.iso_on, l.isIso⟩

def arr (l m : F.UPLink) (f : ∀ i, (C i).Arr) : D.Arr :=
  (Arr.comp m.iso ((Arr.comp (F.arr (UP.arr U f)) l.iso.inv)))

structure Arr (l m : F.UPLink) (f : ∀ i, (C i).Arr) (g : D.Arr) : Prop where
  host : ∀ᶠ i in (U : Filter ι), (Arr.On (f i) (l.src i) (m.src i))
  eq : l.arr m f = g
variable [F.PP]

def cut (l : F.UPLink) (A : ∀ i, (C i).Cut) : D.Cut :=
  l.toLink.cut (UP.cut U (fun i => A i ⊓ (l.src i).full))

structure Cut (l : F.UPLink) (A : ∀ i, (C i).Cut) (B : D.Cut) : Prop where
  host : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full
  eq : l.cut A = B
end UPLink
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.Maps.Link.lean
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
variable {C D : Sheet} (F : C.Map D)
variable {f g : C.Arr}
namespace Link
variable {F}

@[simp] theorem src_iso (l : F.Link) : l.iso.src = F.ob l.src := l.iso_on.src

@[simp] theorem tgt_iso (l : F.Link) : l.iso.tgt = l.tgt := l.iso_on.tgt

theorem ext {l m : F.Link} (h : l.src = m.src) (e : l.iso = m.iso) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.tgt e
  cases l; cases m
  cases h; cases k; cases e
  rfl

def arr (l m : F.Link) (f : C.Arr) : D.Arr :=
  (Arr.comp m.iso ((Arr.comp (F.arr f) l.iso.inv)))

@[simp] theorem src_arr (l m : F.Link) (f : C.Arr) :
    (l.arr m f).src = l.tgt := by simp [arr]

@[simp] theorem tgt_arr (l m : F.Link) (f : C.Arr) :
    (l.arr m f).tgt = m.tgt := by simp [arr]

theorem arr_on (l m : F.Link) (f : C.Arr) : (Arr.On (l.arr m f) l.tgt m.tgt) := by simp

theorem arr_iso (l m : F.Link) (h : f.src = l.src) :
    (Arr.comp (l.arr m f) l.iso) = (Arr.comp m.iso (F.arr f)) := by
  (focus (rewrite [arr, comp_assoc, comp_assoc, l.isIso.inv_comp, comp_id]; rotate_left; exact Eq.trans (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) h)) (Eq.symm (src_iso l)); try with_reducible rfl))

theorem arr_eq (l m : F.Link) (h : f.src = l.src)
    {g : D.Arr} (k : g.src = l.tgt)
    (e : (Arr.comp g l.iso) = (Arr.comp m.iso (F.arr f))) : l.arr m f = g := by
  apply l.isIso.epi.cancel (by exact Eq.trans (tgt_iso l) (Eq.symm (src_arr l m f))) (by exact Eq.trans (tgt_iso l) (Eq.symm k))
  (focus (rewrite [arr_iso, e]; rotate_left; exact h; try with_reducible rfl))

@[simp] theorem arr_zero (l m : F.Link) :
    l.arr m (l.src.zero m.src) = l.tgt.zero m.tgt := by
  simp [arr, F.arr_zero l.dom m.dom]

@[simp] theorem arr_id (l : F.Link) :
    l.arr l l.src.id = l.tgt.id := by
  (focus (rewrite [arr, F.arr_id, id_comp, l.isIso.comp_inv, tgt_iso]; rotate_left; exact Eq.trans (tgt_inv l.iso) (src_iso l); exact l.dom; try with_reducible rfl))

theorem arr_id_of (l : F.Link) {X} (h : X = l.src) :
    l.arr l X.id = l.tgt.id := h ▸ arr_id _

theorem arr_zero_of (l m : F.Link) {X Y} (h : X = l.src) (k : Y = m.src) :
    l.arr m (X.zero Y) = l.tgt.zero m.tgt := by subst X Y; exact arr_zero ..

theorem arr_comp (l m n : F.Link) (hf : (Arr.On f l.src m.src)) (hg : (Arr.On g m.src n.src)) :
    l.arr n ((Arr.comp g f)) = (Arr.comp (m.arr n g) (l.arr m f)) := by
  apply arr_eq _ _ (by exact Eq.trans (src_comp g f) (on_iff.mp hf).left) (by exact Eq.trans (src_comp (arr m n g) (arr l m f)) (src_arr l m f))
  (focus (rewrite [comp_assoc, arr_iso, ← comp_assoc, arr_iso, comp_assoc, F.arr_comp]; rotate_left; exact Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp hg).left); exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).left) l.dom; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).right) m.dom; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hg).right) n.dom; exact (on_iff.mp hg).left; exact (on_iff.mp hf).left; try with_reducible rfl))

theorem arr_add (l m : F.Link) (hf : (Arr.On f l.src m.src)) (hg : (Arr.On g l.src m.src)) :
    l.arr m (f + g) = l.arr m f + l.arr m g := by
  apply arr_eq _ _ (by exact Eq.trans (src_add f g) (on_iff.mp hf).left) (by exact Eq.trans (src_add (arr l m f) (arr l m g)) (src_arr l m f))
  (focus (rewrite [add_comp, arr_iso, arr_iso, F.arr_add, comp_add]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).left)) (Eq.symm (Eq.trans (F.src_arr g) (congrArg (fun x => F.5 x) (on_iff.mp hg).left))), Eq.trans (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).right)) (Eq.symm (Eq.trans (F.tgt_arr g) (congrArg (fun x => F.5 x) (on_iff.mp hg).right)))⟩; exact par_iff.mpr ⟨Eq.trans (on_iff.mp hf).left (Eq.symm (on_iff.mp hg).left), Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp hg).right)⟩; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).left) l.dom; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).right) m.dom; exact (on_iff.mp hg).left; exact (on_iff.mp hf).left; exact par_iff.mpr ⟨Eq.trans (src_arr l m f) (Eq.symm (src_arr l m g)), Eq.trans (tgt_arr l m f) (Eq.symm (tgt_arr l m g))⟩; try with_reducible rfl))

theorem arr_neg (l m : F.Link) (hf : (Arr.On f l.src m.src)) :
    l.arr m (-f) = -l.arr m f := by
  (focus (rewrite [arr, arr, F.arr_neg, neg_comp, comp_neg]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).left) l.dom; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).right) m.dom; try with_reducible rfl))

theorem arr_sub (l m : F.Link) (hf : (Arr.On f l.src m.src)) (hg : (Arr.On g l.src m.src)) :
    l.arr m (f - g) = l.arr m f - l.arr m g := by
  change l.arr m (f + -g) = l.arr m f + -l.arr m g
  (focus (rewrite [arr_add, arr_neg]; rotate_left; exact on_iff.mpr ⟨(on_iff.mp hg).left, (on_iff.mp hg).right⟩; exact on_iff.mpr ⟨(on_iff.mp hf).left, (on_iff.mp hf).right⟩; exact on_iff.mpr ⟨Eq.trans (src_neg g) (on_iff.mp hg).left, Eq.trans (tgt_neg g) (on_iff.mp hg).right⟩; try with_reducible rfl))

theorem iso_arr (l m : F.Link) (hf : (Arr.On f l.src m.src)) (i : f.Iso) :
    (l.arr m f).Iso := by
  unfold arr
  exact Iso.comp m.isIso (Iso.comp (Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).left) l.dom)) (Iso.inv l.isIso) (Eq.trans (Eq.trans (tgt_inv l.iso) (src_iso l)) (Eq.symm (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).left))))) (Eq.trans (Eq.trans (tgt_comp (F.arr f) l.iso.inv) (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).right))) (Eq.symm (src_iso m)))

theorem arr_inv (l m : F.Link) (hf : (Arr.On f l.src m.src)) (i : f.Iso) :
    m.arr l f.inv = (l.arr m f).inv := by
  (focus (rewrite [arr, arr, F.arr_inv, inv_comp_eq, inv_comp_eq, l.isIso.inv_inv, comp_assoc]; rotate_left; exact Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).left) l.dom); exact Iso.inv l.isIso; exact Eq.trans (Eq.trans (tgt_inv l.iso) (src_iso l)) (Eq.symm (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).left))); exact m.isIso; exact Iso.comp (Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).left) l.dom)) (Iso.inv l.isIso) (Eq.trans (Eq.trans (tgt_inv l.iso) (src_iso l)) (Eq.symm (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).left)))); exact Eq.trans (Eq.trans (tgt_comp (F.arr f) l.iso.inv) (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp hf).right))) (Eq.symm (src_iso m)); exact i; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).left) l.dom; try with_reducible rfl))

def cmp (l m : F.Link) : D.Arr := (Arr.comp m.iso l.iso.inv)

@[simp] theorem src_cmp (l m : F.Link) : (l.cmp m).src = l.tgt := by simp [cmp]

@[simp] theorem tgt_cmp (l m : F.Link) : (l.cmp m).tgt = m.tgt := by simp [cmp]

theorem iso_cmp (l m : F.Link) (h : l.src = m.src) : (l.cmp m).Iso := by
  unfold cmp; exact Iso.comp m.isIso (Iso.inv l.isIso) (Eq.trans (Eq.trans (tgt_inv l.iso) (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h))) (Eq.symm (src_iso m)))

theorem cmp_iso (l m : F.Link) (h : l.src = m.src) :
    (Arr.comp (l.cmp m) l.iso) = m.iso := by
  (focus (rewrite [cmp, comp_assoc, l.isIso.inv_comp, comp_id]; rotate_left; exact Eq.trans (src_iso m) (Eq.symm (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h))); try with_reducible rfl))

theorem arr_id_cmp (l m : F.Link) {X} (h : X = l.src) :
    l.arr m X.id = l.cmp m := by
  (focus (rewrite [arr, F.arr_id, id_comp, cmp]; rotate_left; exact Eq.trans (Eq.trans (tgt_inv l.iso) (src_iso l)) (Eq.symm (congrArg (fun x => F.5 x) h)); exact Eq.mpr (congrArg (fun x => F.1 x) h) l.dom; try with_reducible rfl))

@[simp] theorem cmp_self (l : F.Link) : l.cmp l = l.tgt.id := by
  rw [cmp, l.isIso.comp_inv, tgt_iso]

theorem cmp_cmp (l m n : F.Link) (h : l.src = m.src) :
    (Arr.comp (m.cmp n) (l.cmp m)) = l.cmp n := by
  unfold cmp
  (focus (rewrite [comp_assoc, ← comp_assoc m.iso.inv, m.isIso.inv_comp, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_inv l.iso) (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h))) (Eq.symm (src_iso m)); try with_reducible rfl))

theorem inv_cmp (l m : F.Link) (h : l.src = m.src) :
    (l.cmp m).inv = m.cmp l := by
  (focus (rewrite [cmp, inv_comp_eq, l.isIso.inv_inv, cmp]; rotate_left; exact m.isIso; exact Iso.inv l.isIso; exact Eq.trans (Eq.trans (tgt_inv l.iso) (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h))) (Eq.symm (src_iso m)); try with_reducible rfl))

theorem cmp_arr (l m n : F.Link) (h : f.tgt = m.src) :
    (Arr.comp (m.cmp n) (l.arr m f)) = l.arr n f := by
  (focus (rewrite [cmp, arr, comp_assoc, ← comp_assoc m.iso.inv, m.isIso.inv_comp, id_comp, arr]; rotate_left; exact Eq.trans (Eq.trans (tgt_comp (F.arr f) l.iso.inv) (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) h))) (Eq.symm (src_iso m)); try with_reducible rfl))

theorem arr_cmp (l m n : F.Link) (h : l.src = m.src) (f : C.Arr) :
    (Arr.comp (m.arr n f) (l.cmp m)) = l.arr n f := by
  (focus (rewrite [arr, cmp, comp_assoc, comp_assoc, ← comp_assoc m.iso.inv,
    m.isIso.inv_comp, id_comp, arr]; rotate_left; exact Eq.trans (Eq.trans (tgt_inv l.iso) (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h))) (Eq.symm (src_iso m)); try with_reducible rfl))

theorem eq_of_cmp {l m : F.Link} (h : l.src = m.src) (e : l.cmp m = l.tgt.id) :
    l = m := by
  apply ext h
  have k := l.cmp_iso m h
  rwa [e, id_comp (tgt_iso l)] at k
end Link

instance : Zero F.Link :=
  ⟨⟨0, 0, F.dom_zero, (F.ob 0).zero 0, by exact on_iff.mpr ⟨src_zero (F.ob 0) 0, tgt_zero (F.ob 0) 0⟩, F.zero_iso⟩⟩

instance : Inhabited F.Link := ⟨0⟩

@[simp] theorem Link.src_zero : (0 : F.Link).src = 0 := rfl

@[simp] theorem Link.tgt_zero : (0 : F.Link).tgt = 0 := rfl

theorem Link.iso_zero : (0 : F.Link).iso = (F.ob 0).zero 0 := rfl
open Classical in
def linkOf (X : C.Ob) (Y : D.Ob) (i : D.Arr) : F.Link :=
  if h : F.Dom X ∧ ((Arr.On i (F.ob X) Y)) ∧ i.Iso then
    ⟨X, Y, h.1, i, h.2.1, h.2.2⟩ else 0

def link (X : C.Ob) : F.Link := F.linkOf X (F.ob X) (F.ob X).id
section
variable {X Y : C.Ob} {Z : D.Ob} {i : D.Arr}

theorem linkOf_eq (d : F.Dom X) (h : (Arr.On i (F.ob X) Z)) (u : i.Iso) :
    F.linkOf X Z i = ⟨X, Z, d, i, h, u⟩ := by
  unfold linkOf; exact dite_eq_left ⟨d, h, u⟩

theorem src_linkOf (d : F.Dom X) (h : (Arr.On i (F.ob X) Z)) (u : i.Iso) :
    (F.linkOf X Z i).src = X := by rw [F.linkOf_eq d h u]

@[simp] theorem src_link (d : F.Dom X) :
    (F.link X).src = X := F.src_linkOf d (by exact on_iff.mpr ⟨src_id (F.ob X), tgt_id (F.ob X)⟩) (by exact iso_id (F.ob X))

theorem tgt_linkOf (d : F.Dom X) (h : (Arr.On i (F.ob X) Z)) (u : i.Iso) :
    (F.linkOf X Z i).tgt = Z := by rw [F.linkOf_eq d h u]

@[simp] theorem tgt_link (d : F.Dom X) :
    (F.link X).tgt = F.ob X := F.tgt_linkOf d (by exact on_iff.mpr ⟨src_id (F.ob X), tgt_id (F.ob X)⟩) (by exact iso_id (F.ob X))

theorem iso_linkOf (d : F.Dom X) (h : (Arr.On i (F.ob X) Z)) (u : i.Iso) :
    (F.linkOf X Z i).iso = i := by rw [F.linkOf_eq d h u]

@[simp] theorem iso_link (d : F.Dom X) :
    (F.link X).iso = (F.ob X).id := F.iso_linkOf d (by exact on_iff.mpr ⟨src_id (F.ob X), tgt_id (F.ob X)⟩) (by exact iso_id (F.ob X))

theorem link_arr (h : (Arr.On f X Y)) (d : F.Dom X) (e : F.Dom Y) :
    (F.link X).arr (F.link Y) f = F.arr f := by
  apply Link.arr_eq _ _ (by exact Eq.trans (on_iff.mp h).left (Eq.symm (src_link F d))) (by exact Eq.trans (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp h).left)) (Eq.symm (tgt_link F d)))
  (focus (rewrite [iso_link, iso_link, comp_id, id_comp]; rotate_left; exact Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp h).right); exact Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp h).left); exact e; exact d; try with_reducible rfl))

@[simp] theorem link_cmp (l : F.Link) : (F.link l.src).cmp l = l.iso := by
  have h := Link.cmp_iso (F.link l.src) l (by exact src_link F l.dom)
  rwa [iso_link F l.dom, comp_id (by exact Eq.trans (Link.src_cmp (link F l.src) l) (tgt_link F l.dom))] at h

theorem link_zero [F.StrictAdd] : F.link 0 = 0 := by
  apply Link.ext (by exact Eq.trans (src_link F F.dom_zero) (Eq.symm (Link.src_zero F)))
  (focus (rewrite [iso_link, Link.iso_zero, ob_zero]; rotate_left; exact F.dom_zero; try with_reducible rfl))
  refine Arr.ext rfl rfl (fun x => ?_)
  simpa using (0 : D.Ob).id_mem x
end
variable {F}
namespace Link

theorem ext_mono {l m n : F.Link} (h : l.src = m.src)
    (e : l.arr n f = m.arr n f) (u : (m.arr n f).Mono) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.src e
  apply eq_of_cmp h
  apply u.cancel (by exact Eq.trans (tgt_cmp l m) (Eq.symm (src_arr m n f))) (by exact Eq.trans (Eq.trans (tgt_id l.tgt) k) (Eq.symm (src_arr m n f)))
  (focus (rewrite [comp_id, arr_cmp, e]; rotate_left; exact h; exact Eq.trans (src_arr m n f) (Eq.symm k); try with_reducible rfl))

theorem ext_epi {l m n : F.Link} (h : l.src = m.src) (t : f.tgt = m.src)
    (e : n.arr l f = n.arr m f) (u : (n.arr m f).Epi) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.tgt e
  apply Eq.symm
  apply eq_of_cmp h.symm
  apply u.cancel (by exact Eq.trans (tgt_arr n m f) (Eq.symm (src_cmp m l))) (by exact Eq.trans (tgt_arr n m f) (Eq.symm (src_id m.tgt)))
  (focus (rewrite [id_comp, cmp_arr, e]; rotate_left; exact t; exact tgt_arr n m f; try with_reducible rfl))

theorem ext_zero {l m : F.Link} (h : l.src = m.src) (k : l.tgt = m.tgt)
    (z : l.tgt.full = ⊥) : l = m := by
  refine ext h (Arr.ext (by exact Eq.trans (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h)) (Eq.symm (src_iso m))) (by exact Eq.trans (Eq.trans (tgt_iso l) k) (Eq.symm (tgt_iso m))) fun x => ?_)
  have a := l.iso_on.apply_mem x
  have b := m.iso_on.apply_mem x
  rw [← k] at b
  rw [z, Cut.mem_bot] at a b
  exact a.trans b.symm

theorem eq_zero {l : F.Link} (h : l.src = 0) (k : l.tgt = 0) : l = 0 :=
  ext_zero (by exact Eq.trans h (Eq.symm (src_zero F))) (by exact Eq.trans k (Eq.symm (tgt_zero F))) (by simp [k])

def step (l : F.Link) (f : C.Arr) (g : D.Arr) : F.Link :=
  F.linkOf f.tgt g.tgt ((Arr.comp g ((Arr.comp l.iso ((F.arr f).inv)))))
section
variable (l : F.Link) {g : D.Arr} (hf : f.src = l.src) (hg : g.src = l.tgt)
    (i : f.Iso) (j : g.Iso)
include hf hg i j

theorem src_step : (l.step f g).src = f.tgt :=
  F.src_linkOf (F.dom_iso i (by exact Eq.mpr (congrArg (fun x => F.1 x) hf) l.dom)) (by exact on_iff.mpr ⟨Eq.trans (src_comp g (l.iso.comp (F.arr f).inv)) (Eq.trans (src_comp l.iso (F.arr f).inv) (Eq.trans (src_inv (F.arr f)) (F.tgt_arr f))), tgt_comp g (l.iso.comp (F.arr f).inv)⟩) (by exact Iso.comp j (Iso.comp l.isIso (Iso.inv (Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) hf) l.dom))) (Eq.trans (Eq.trans (tgt_inv (F.arr f)) (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) hf))) (Eq.symm (src_iso l)))) (Eq.trans (Eq.trans (tgt_comp l.iso (F.arr f).inv) (tgt_iso l)) (Eq.symm hg)))

theorem tgt_step : (l.step f g).tgt = g.tgt :=
  F.tgt_linkOf (F.dom_iso i (by exact Eq.mpr (congrArg (fun x => F.1 x) hf) l.dom)) (by exact on_iff.mpr ⟨Eq.trans (src_comp g (l.iso.comp (F.arr f).inv)) (Eq.trans (src_comp l.iso (F.arr f).inv) (Eq.trans (src_inv (F.arr f)) (F.tgt_arr f))), tgt_comp g (l.iso.comp (F.arr f).inv)⟩) (by exact Iso.comp j (Iso.comp l.isIso (Iso.inv (Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) hf) l.dom))) (Eq.trans (Eq.trans (tgt_inv (F.arr f)) (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) hf))) (Eq.symm (src_iso l)))) (Eq.trans (Eq.trans (tgt_comp l.iso (F.arr f).inv) (tgt_iso l)) (Eq.symm hg)))

theorem iso_step : (l.step f g).iso = (Arr.comp g ((Arr.comp l.iso ((F.arr f).inv)))) :=
  F.iso_linkOf (F.dom_iso i (by exact Eq.mpr (congrArg (fun x => F.1 x) hf) l.dom)) (by exact on_iff.mpr ⟨Eq.trans (src_comp g (l.iso.comp (F.arr f).inv)) (Eq.trans (src_comp l.iso (F.arr f).inv) (Eq.trans (src_inv (F.arr f)) (F.tgt_arr f))), tgt_comp g (l.iso.comp (F.arr f).inv)⟩) (by exact Iso.comp j (Iso.comp l.isIso (Iso.inv (Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) hf) l.dom))) (Eq.trans (Eq.trans (tgt_inv (F.arr f)) (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) hf))) (Eq.symm (src_iso l)))) (Eq.trans (Eq.trans (tgt_comp l.iso (F.arr f).inv) (tgt_iso l)) (Eq.symm hg)))

theorem arr_step : l.arr (l.step f g) f = g := by
  apply arr_eq _ _ hf hg
  (focus (rewrite [iso_step, comp_assoc, comp_assoc, Iso.inv_comp, comp_id]; rotate_left; exact Eq.trans (src_iso l) (Eq.symm (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) hf))); exact Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) hf) l.dom); exact hf; exact hg; exact i; exact j; try with_reducible rfl))
end

instance : HasPlus F.Link :=
  ⟨fun l m => ⟨(HasPlus.plus l.src m.src), (HasPlus.plus l.tgt m.tgt), by exact F.dom_plus l.dom m.dom,
    (Arr.comp (((HasPlus.plus l.iso m.iso))) (F.addator l.src m.src)), by exact on_iff.mpr ⟨Eq.trans (src_comp (HasPlus.plus l.iso m.iso) (addator F l.src m.src)) (src_addator F l.src m.src), Eq.trans (tgt_comp (HasPlus.plus l.iso m.iso) (addator F l.src m.src)) (Eq.trans (tgt_plusP l.iso m.iso) (Eq.trans (congrArg (fun x => HasPlus.plus x m.iso.tgt) (tgt_iso l)) (congrArg (fun x => HasPlus.plus l.tgt x) (tgt_iso m))))⟩, by exact Iso.comp (Iso.plus l.isIso m.isIso) (iso_addator F l.dom m.dom) (Eq.trans (tgt_addator F l.src m.src) (Eq.symm (Eq.trans (src_plusP l.iso m.iso) (Eq.trans (congrArg (fun x => HasPlus.plus x m.iso.src) (src_iso l)) (congrArg (fun x => HasPlus.plus (F.ob l.src) x) (src_iso m))))))⟩⟩

@[simp] theorem src_plusP (l m : F.Link) : ((HasPlus.plus l m)).src = (HasPlus.plus l.src m.src) := rfl

@[simp] theorem tgt_plusP (l m : F.Link) : ((HasPlus.plus l m)).tgt = (HasPlus.plus l.tgt m.tgt) := rfl

theorem iso_plus (l m : F.Link) :
    ((HasPlus.plus l m)).iso = (Arr.comp (((HasPlus.plus l.iso m.iso))) (F.addator l.src m.src)) := rfl

@[simp] theorem arr_fst (l m : F.Link) :
    ((HasPlus.plus l m)).arr l (l.src.fst m.src) = l.tgt.fst m.tgt := by
  apply arr_eq _ _ (by exact Eq.trans (src_fstP l.src m.src) (Eq.symm (src_plusP l m))) (by exact Eq.trans (src_fstP l.tgt m.tgt) (Eq.symm (tgt_plusP l m)))
  (focus (rewrite [iso_plus, ← comp_assoc, fst_plusP, comp_assoc, src_iso, src_iso, fst_addator]; rotate_left; exact tgt_iso l; exact tgt_iso m; try with_reducible rfl))

@[simp] theorem arr_snd (l m : F.Link) :
    ((HasPlus.plus l m)).arr m (l.src.snd m.src) = l.tgt.snd m.tgt := by
  apply arr_eq _ _ (by exact Eq.trans (src_sndP l.src m.src) (Eq.symm (src_plusP l m))) (by exact Eq.trans (src_sndP l.tgt m.tgt) (Eq.symm (tgt_plusP l m)))
  (focus (rewrite [iso_plus, ← comp_assoc, snd_plusP, comp_assoc, src_iso, src_iso, snd_addator]; rotate_left; exact tgt_iso l; exact tgt_iso m; try with_reducible rfl))

@[simp] theorem arr_inl (l m : F.Link) :
    l.arr ((HasPlus.plus l m)) (l.src.inl m.src) = l.tgt.inl m.tgt := by
  apply arr_eq _ _ (by exact src_inl l.src m.src) (by exact src_inl l.tgt m.tgt)
  (focus (rewrite [iso_plus, comp_assoc, addator_inl, plus_inlP, tgt_iso, tgt_iso]; rotate_left; exact src_iso l; exact src_iso m; exact l.dom; exact m.dom; try with_reducible rfl))

@[simp] theorem arr_inr (l m : F.Link) :
    m.arr ((HasPlus.plus l m)) (l.src.inr m.src) = l.tgt.inr m.tgt := by
  apply arr_eq _ _ (by exact src_inr l.src m.src) (by exact src_inr l.tgt m.tgt)
  (focus (rewrite [iso_plus, comp_assoc, addator_inr, plus_inrP, tgt_iso, tgt_iso]; rotate_left; exact src_iso l; exact src_iso m; exact l.dom; exact m.dom; try with_reducible rfl))
variable {X Y : C.Ob}

theorem arr_fst_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    ((HasPlus.plus l m)).arr l (X.fst Y) = l.tgt.fst m.tgt := by subst X Y; exact arr_fst l m

theorem arr_snd_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    ((HasPlus.plus l m)).arr m (X.snd Y) = l.tgt.snd m.tgt := by subst X Y; exact arr_snd l m

theorem arr_inl_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    l.arr ((HasPlus.plus l m)) (X.inl Y) = l.tgt.inl m.tgt := by subst X Y; exact arr_inl l m

theorem arr_inr_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    m.arr ((HasPlus.plus l m)) (X.inr Y) = l.tgt.inr m.tgt := by subst X Y; exact arr_inr l m

theorem arr_pair (l m n : F.Link) (hf : (Arr.On f l.src m.src)) (hg : (Arr.On g l.src n.src)) :
    l.arr ((HasPlus.plus m n)) (f.pair g) = (l.arr m f).pair (l.arr n g) := by
  (focus (rewrite [pair, arr_add, arr_comp _ m, arr_comp _ n, arr_inl_of, arr_inr_of,
    pair, tgt_arr, tgt_arr]; rotate_left; exact (on_iff.mp hf).right; exact (on_iff.mp hg).right; exact (on_iff.mp hf).right; exact (on_iff.mp hg).right; exact on_iff.mpr ⟨(on_iff.mp hg).left, (on_iff.mp hg).right⟩; exact on_iff.mpr ⟨Eq.trans (src_inr f.tgt g.tgt) (on_iff.mp hg).right, Eq.trans (Eq.trans (tgt_inrP f.tgt g.tgt) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) (on_iff.mp hf).right) (congrArg (fun x => HasPlus.plus m.src x) (on_iff.mp hg).right))) (Eq.symm (src_plusP m n))⟩; exact on_iff.mpr ⟨(on_iff.mp hf).left, (on_iff.mp hf).right⟩; exact on_iff.mpr ⟨Eq.trans (src_inl f.tgt g.tgt) (on_iff.mp hf).right, Eq.trans (Eq.trans (tgt_inlP f.tgt g.tgt) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) (on_iff.mp hf).right) (congrArg (fun x => HasPlus.plus m.src x) (on_iff.mp hg).right))) (Eq.symm (src_plusP m n))⟩; exact on_iff.mpr ⟨Eq.trans (src_comp (f.tgt.inl g.tgt) f) (on_iff.mp hf).left, Eq.trans (Eq.trans (tgt_comp (f.tgt.inl g.tgt) f) (Eq.trans (tgt_inlP f.tgt g.tgt) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) (on_iff.mp hf).right) (congrArg (fun x => HasPlus.plus m.src x) (on_iff.mp hg).right)))) (Eq.symm (src_plusP m n))⟩; exact on_iff.mpr ⟨Eq.trans (src_comp (f.tgt.inr g.tgt) g) (on_iff.mp hg).left, Eq.trans (Eq.trans (tgt_comp (f.tgt.inr g.tgt) g) (Eq.trans (tgt_inrP f.tgt g.tgt) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) (on_iff.mp hf).right) (congrArg (fun x => HasPlus.plus m.src x) (on_iff.mp hg).right)))) (Eq.symm (src_plusP m n))⟩; try with_reducible rfl))

theorem arr_copair (l m n : F.Link) (hf : (Arr.On f l.src n.src)) (hg : (Arr.On g m.src n.src)) :
    ((HasPlus.plus l m)).arr n (f.copair g) = (l.arr n f).copair (m.arr n g) := by
  (focus (rewrite [copair, arr_add, arr_comp _ l, arr_comp _ m, arr_fst_of, arr_snd_of,
    copair, src_arr, src_arr]; rotate_left; exact (on_iff.mp hf).left; exact (on_iff.mp hg).left; exact (on_iff.mp hf).left; exact (on_iff.mp hg).left; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_sndP f.src g.src) (Eq.trans (congrArg (fun x => HasPlus.plus x g.src) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus l.src x) (on_iff.mp hg).left))) (Eq.symm (src_plusP l m)), Eq.trans (tgt_snd f.src g.src) (on_iff.mp hg).left⟩; exact on_iff.mpr ⟨(on_iff.mp hg).left, (on_iff.mp hg).right⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_fstP f.src g.src) (Eq.trans (congrArg (fun x => HasPlus.plus x g.src) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus l.src x) (on_iff.mp hg).left))) (Eq.symm (src_plusP l m)), Eq.trans (tgt_fst f.src g.src) (on_iff.mp hf).left⟩; exact on_iff.mpr ⟨(on_iff.mp hf).left, (on_iff.mp hf).right⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp f (f.src.fst g.src)) (Eq.trans (src_fstP f.src g.src) (Eq.trans (congrArg (fun x => HasPlus.plus x g.src) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus l.src x) (on_iff.mp hg).left)))) (Eq.symm (src_plusP l m)), Eq.trans (tgt_comp f (f.src.fst g.src)) (on_iff.mp hf).right⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp g (f.src.snd g.src)) (Eq.trans (src_sndP f.src g.src) (Eq.trans (congrArg (fun x => HasPlus.plus x g.src) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus l.src x) (on_iff.mp hg).left)))) (Eq.symm (src_plusP l m)), Eq.trans (tgt_comp g (f.src.snd g.src)) (on_iff.mp hg).right⟩; try with_reducible rfl))

theorem arr_plusP (l m n p : F.Link)
    (hf : (Arr.On f l.src n.src)) (hg : (Arr.On g m.src p.src)) :
    ((HasPlus.plus l m)).arr ((HasPlus.plus n p)) ((HasPlus.plus f g)) = (HasPlus.plus (l.arr n f) (m.arr p g)) := by
  (focus (rewrite [plus_eq_pair f, arr_pair, arr_comp _ l, arr_comp _ m, arr_fst_of, arr_snd_of,
    plus_eq_pair (l.arr n f), src_arr, src_arr]; rotate_left; exact (on_iff.mp hf).left; exact (on_iff.mp hg).left; exact (on_iff.mp hf).left; exact (on_iff.mp hg).left; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_sndP f.src g.src) (Eq.trans (congrArg (fun x => HasPlus.plus x g.src) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus l.src x) (on_iff.mp hg).left))) (Eq.symm (src_plusP l m)), Eq.trans (tgt_snd f.src g.src) (on_iff.mp hg).left⟩; exact on_iff.mpr ⟨(on_iff.mp hg).left, (on_iff.mp hg).right⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_fstP f.src g.src) (Eq.trans (congrArg (fun x => HasPlus.plus x g.src) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus l.src x) (on_iff.mp hg).left))) (Eq.symm (src_plusP l m)), Eq.trans (tgt_fst f.src g.src) (on_iff.mp hf).left⟩; exact on_iff.mpr ⟨(on_iff.mp hf).left, (on_iff.mp hf).right⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp f (f.src.fst g.src)) (Eq.trans (src_fstP f.src g.src) (Eq.trans (congrArg (fun x => HasPlus.plus x g.src) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus l.src x) (on_iff.mp hg).left)))) (Eq.symm (src_plusP l m)), Eq.trans (tgt_comp f (f.src.fst g.src)) (on_iff.mp hf).right⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp g (f.src.snd g.src)) (Eq.trans (src_sndP f.src g.src) (Eq.trans (congrArg (fun x => HasPlus.plus x g.src) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus l.src x) (on_iff.mp hg).left)))) (Eq.symm (src_plusP l m)), Eq.trans (tgt_comp g (f.src.snd g.src)) (on_iff.mp hg).right⟩; try with_reducible rfl))

theorem cmp_plus (l m n p : F.Link) (h : l.src = n.src) (k : m.src = p.src) :
    ((HasPlus.plus l m)).cmp ((HasPlus.plus n p)) = (HasPlus.plus (l.cmp n) (m.cmp p)) := by
  (focus (rewrite [← arr_id_cmp _ _ rfl, src_plusP, ← id_plus_id, arr_plusP, arr_id_cmp, arr_id_cmp]; rotate_left; exact Eq.refl m.src; exact Eq.refl l.src; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_id l.src) h) (Eq.symm h), Eq.trans (tgt_id l.src) h⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_id m.src) k) (Eq.symm k), Eq.trans (tgt_id m.src) k⟩; try with_reducible rfl))

theorem eq_plus {l m n : F.Link} (h : n.src = (HasPlus.plus l.src m.src))
    (fst : n.arr l (l.src.fst m.src) = l.tgt.fst m.tgt)
    (snd : n.arr m (l.src.snd m.src) = l.tgt.snd m.tgt) : n = (HasPlus.plus l m) := by
  have k : n.tgt = (HasPlus.plus l.tgt m.tgt) := by simpa using congrArg Arr.src fst
  apply eq_of_cmp (by exact Eq.trans h (Eq.symm (src_plusP l m)))
  apply tgt_plus_ext (X := l.tgt) (Y := m.tgt) (by exact Eq.trans (tgt_cmp n (HasPlus.plus l m)) (tgt_plusP l m)) (by exact Eq.trans (tgt_id n.tgt) k)
  · (focus (rewrite [comp_id, ← arr_fst, arr_cmp, fst, arr_fst]; rotate_left; exact Eq.trans h (Eq.symm (src_plusP l m)); exact Eq.trans (src_fstP l.tgt m.tgt) (Eq.symm k); try with_reducible rfl))
  · (focus (rewrite [comp_id, ← arr_snd, arr_cmp, snd, arr_snd]; rotate_left; exact Eq.trans h (Eq.symm (src_plusP l m)); exact Eq.trans (src_sndP l.tgt m.tgt) (Eq.symm k); try with_reducible rfl))
end Link
variable (F)
variable {X Y : C.Ob}

theorem iso_plus_link (d : F.Dom X) (e : F.Dom Y) :
    ((HasPlus.plus (F.link X) (F.link Y))).iso = F.addator X Y := by
  (focus (rewrite [Link.iso_plus, iso_link, iso_link, id_plus_id, id_comp, src_link, src_link]; rotate_left; exact e; exact d; exact Eq.trans (tgt_addator F (link F X).src (link F Y).src) (Eq.trans (congrArg (fun x => HasPlus.plus (F.5 x) (F.ob (link F Y).src)) (src_link F d)) (congrArg (fun x => HasPlus.plus (F.5 X) (F.5 x)) (src_link F e))); exact e; exact d; try with_reducible rfl))

theorem link_plus [F.StrictAdd] (d : F.Dom X) (e : F.Dom Y) :
    F.link ((HasPlus.plus X Y)) = (HasPlus.plus (F.link X) (F.link Y)) := by
  apply Link.ext (by exact Eq.trans (src_link F (F.dom_plus d e)) (Eq.symm (Eq.trans (Link.src_plusP (link F X) (link F Y)) (Eq.trans (congrArg (fun x => HasPlus.plus x (link F Y).src) (src_link F d)) (congrArg (fun x => HasPlus.plus X x) (src_link F e))))))
  (focus (rewrite [iso_link, iso_plus_link, addator_eq_id, ob_plus]; rotate_left; exact d; exact e; exact d; exact e; exact d; exact e; exact F.dom_plus d e; try with_reducible rfl))

theorem addator_pair (h : f.src = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    (Arr.comp (F.addator f.tgt g.tgt) (F.arr (f.pair g))) = (F.arr f).pair (F.arr g) := by
  have s := Link.arr_iso (F.link f.src) ((HasPlus.plus (F.link f.tgt) (F.link g.tgt)))
    (f := f.pair g) (by exact Eq.trans (Eq.trans (src_pair f g) h) (Eq.symm (Eq.trans (src_link F d) h)))
  (focus (rewrite [Link.arr_pair, link_arr, link_arr, iso_link, comp_id, iso_plus_link] at s; rotate_left; exact e; exact k; exact Eq.trans (Eq.trans (src_pair (F.arr f) (F.arr g)) (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) h))) (Eq.symm (congrArg (fun x => F.5 x) h)); exact d; exact on_iff.mpr ⟨Eq.symm h, Eq.refl g.tgt⟩; exact d; exact k; exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; exact d; exact e; exact on_iff.mpr ⟨Eq.trans h (Eq.symm (Eq.trans (src_link F d) h)), Eq.symm (src_link F e)⟩; exact on_iff.mpr ⟨Eq.symm (Eq.trans (src_link F d) h), Eq.symm (src_link F k)⟩; try with_reducible rfl))
  exact s.symm

theorem copair_addator (h : f.tgt = g.tgt)
    (d : F.Dom f.src) (e : F.Dom g.src) (k : F.Dom f.tgt) :
    (Arr.comp ((F.arr f).copair (F.arr g)) (F.addator f.src g.src)) = F.arr (f.copair g) := by
  have s := Link.arr_iso ((HasPlus.plus (F.link f.src) (F.link g.src))) (F.link f.tgt)
    (f := f.copair g) (by exact Eq.trans (src_copairP f g) (Eq.symm (Eq.trans (Link.src_plusP (link F f.src) (link F g.src)) (Eq.trans (congrArg (fun x => HasPlus.plus x (link F g.src).src) (src_link F d)) (congrArg (fun x => HasPlus.plus f.src x) (src_link F e))))))
  (focus (rewrite [Link.arr_copair, link_arr, link_arr, iso_link, id_comp, iso_plus_link] at s; rotate_left; exact d; exact e; exact Eq.trans (Eq.trans (F.tgt_arr (f.copair g)) (congrArg (fun x => F.5 x) (Eq.trans (tgt_copair f g) h))) (Eq.symm (congrArg (fun x => F.5 x) h)); exact k; exact on_iff.mpr ⟨Eq.refl g.src, Eq.symm h⟩; exact e; exact k; exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; exact d; exact k; exact on_iff.mpr ⟨Eq.symm (src_link F d), Eq.trans h (Eq.symm (Eq.trans (src_link F k) h))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F e), Eq.symm (Eq.trans (src_link F k) h)⟩; try with_reducible rfl))
  exact s

theorem addator_plus
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (j : F.Dom g.tgt) :
    (Arr.comp (F.addator f.tgt g.tgt) (F.arr ((HasPlus.plus f g)))) =
      (Arr.comp (((HasPlus.plus (F.arr f) (F.arr g)))) (F.addator f.src g.src)) := by
  have s := Link.arr_iso ((HasPlus.plus (F.link f.src) (F.link g.src))) ((HasPlus.plus (F.link f.tgt) (F.link g.tgt)))
    (f := (HasPlus.plus f g)) (by exact Eq.trans (src_plusP f g) (Eq.symm (Eq.trans (Link.src_plusP (link F f.src) (link F g.src)) (Eq.trans (congrArg (fun x => HasPlus.plus x (link F g.src).src) (src_link F d)) (congrArg (fun x => HasPlus.plus f.src x) (src_link F k))))))
  (focus (rewrite [Link.arr_plusP, link_arr, link_arr, iso_plus_link, iso_plus_link] at s; rotate_left; exact e; exact j; exact d; exact k; exact on_iff.mpr ⟨Eq.refl g.src, Eq.refl g.tgt⟩; exact k; exact j; exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; exact d; exact e; exact on_iff.mpr ⟨Eq.symm (src_link F d), Eq.symm (src_link F e)⟩; exact on_iff.mpr ⟨Eq.symm (src_link F k), Eq.symm (src_link F j)⟩; try with_reducible rfl))
  exact s.symm
variable [F.StrictAdd]

theorem arr_pair (h : f.src = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.arr (f.pair g) = (F.arr f).pair (F.arr g) := by
  (focus (rewrite [← addator_pair, addator_eq_id, id_comp]; rotate_left; exact Eq.trans (F.tgt_arr (f.pair g)) (Eq.trans (congrArg (fun x => F.5 x) (tgt_pairP f g)) (ob_plus F e k)); exact e; exact k; exact h; exact d; exact e; exact k; try with_reducible rfl))

theorem arr_copair (h : f.tgt = g.tgt)
    (d : F.Dom f.src) (e : F.Dom g.src) (k : F.Dom f.tgt) :
    F.arr (f.copair g) = (F.arr f).copair (F.arr g) := by
  (focus (rewrite [← copair_addator, addator_eq_id, comp_id]; rotate_left; exact Eq.trans (src_copairP (F.arr f) (F.arr g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (F.arr g).src) (F.src_arr f)) (congrArg (fun x => HasPlus.plus (F.ob f.src) x) (F.src_arr g))); exact d; exact e; exact h; exact d; exact e; exact k; try with_reducible rfl))

theorem arr_plusP
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (j : F.Dom g.tgt) :
    F.arr ((HasPlus.plus f g)) = (HasPlus.plus (F.arr f) (F.arr g)) := by
  have h := F.addator_plus d e k j
  (focus (rewrite [addator_eq_id, addator_eq_id, id_comp, comp_id] at h; rotate_left; exact Eq.trans (src_plusP (F.arr f) (F.arr g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (F.arr g).src) (F.src_arr f)) (congrArg (fun x => HasPlus.plus (F.ob f.src) x) (F.src_arr g))); exact Eq.trans (F.tgt_arr (HasPlus.plus f g)) (Eq.trans (congrArg (fun x => F.5 x) (tgt_plusP f g)) (ob_plus F e j)); exact d; exact k; exact e; exact j; try with_reducible rfl))
  exact h
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.Tensor.Wt.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Arr Ob
variable {C : Sheet} [C.Tensor] {f g : C.Arr}

theorem Arr.Iso.mul (hf : f.Iso) (hg : g.Iso) : (f*g).Iso := by
  constructor
  · apply mono_of_left_inv (g := f.inv * g.inv)
    (focus (rewrite [← comp_mul_comp, hf.inv_comp, hg.inv_comp, src_mul, id_mul]; rotate_left; exact Eq.symm (src_inv f); exact Eq.symm (src_inv g); try with_reducible rfl))
  · apply epi_of_right_inv (g := f.inv * g.inv)
    (focus (rewrite [← comp_mul_comp, hf.comp_inv, hg.comp_inv, tgt_mul, id_mul]; rotate_left; exact tgt_inv f; exact tgt_inv g; try with_reducible rfl))

theorem Arr.Iso.inv_mul (hf : f.Iso) (hg : g.Iso) :
    (f*g).inv = f.inv * g.inv := by
  apply (hf.mul hg).inv_eq_of_right (by exact Eq.trans (Eq.trans (tgt_mul f.inv g.inv) (Eq.trans (congrArg (fun x => x * g.inv.tgt) (tgt_inv f)) (congrArg (fun x => f.src * x) (tgt_inv g)))) (Eq.symm (src_mul f g)))
  (focus (rewrite [← comp_mul_comp, hf.comp_inv, hg.comp_inv, tgt_mul, id_mul]; rotate_left; exact tgt_inv f; exact tgt_inv g; try with_reducible rfl))

@[simp] theorem Ob.inv_swap (X Y : C.Ob) : (X.swap Y).inv = Y.swap X :=
  (iso_swap ..).inv_eq_of_right (by exact Eq.trans (tgt_swap Y X) (Eq.symm (src_swap X Y))) (by rw [swap_swap, tgt_swap])

@[simp] theorem Arr.inv_one_arr : (1 : C.Arr).inv = 1 :=
  iso_one.inv_eq_of_right (by exact Eq.trans tgt_one (Eq.symm src_one)) (by rw [comp_one src_one, tgt_one, id_one])
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Maps.Tensor.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Map.Splits
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Arr Ob
variable {C D : Sheet}
namespace Splits
variable [D.Tensor]
section
variable {ι : Type 1} [Monoid ι] {P : ι → Prop} {ob : ι → D.Ob}
    (s : Splits P ob)

@[simp] theorem src_unit : s.unit.src = ob 1 := s.unit_on.src

@[simp] theorem tgt_unit : s.unit.tgt = 1 := s.unit_on.tgt

@[simp] theorem src_split (X Y) : (s.split X Y).src = ob (X * Y) := (s.split_on X Y).src

@[simp] theorem tgt_split (X Y) : (s.split X Y).tgt = ob X * ob Y := (s.split_on X Y).tgt
end
variable [Monoid C.Ob] {F : C.Map D} (s : Splits F.Dom F.ob)

def one : F.Link :=
  ⟨1, 1, s.dom_one, s.unit, s.unit_on, s.unit_iso⟩

def mul (l m : F.Link) : F.Link :=
  ⟨l.src * m.src, l.tgt * m.tgt, s.dom_mul l.dom m.dom,
    (Arr.comp (l.iso * m.iso) (s.split l.src m.src)), by exact on_iff.mpr ⟨Eq.trans (src_comp (l.iso * m.iso) (s.split l.src m.src)) (src_split s l.src m.src), Eq.trans (tgt_comp (l.iso * m.iso) (s.split l.src m.src)) (Eq.trans (tgt_mul l.iso m.iso) (Eq.trans (congrArg (fun x => x * m.iso.tgt) (Link.tgt_iso l)) (congrArg (fun x => l.tgt * x) (Link.tgt_iso m))))⟩, by exact Iso.comp (Iso.mul l.isIso m.isIso) (s.split_iso l.src m.src l.dom m.dom) (Eq.trans (tgt_split s l.src m.src) (Eq.symm (Eq.trans (src_mul l.iso m.iso) (Eq.trans (congrArg (fun x => x * m.iso.src) (Link.src_iso l)) (congrArg (fun x => F.ob l.src * x) (Link.src_iso m))))))⟩

@[simp] theorem src_one : s.one.src = 1 := rfl

@[simp] theorem tgt_one : s.one.tgt = 1 := rfl

@[simp] theorem src_mul (l m : F.Link) : (s.mul l m).src = l.src * m.src := rfl

@[simp] theorem tgt_mul (l m : F.Link) : (s.mul l m).tgt = l.tgt * m.tgt := rfl

theorem iso_one : s.one.iso = s.unit := rfl

theorem iso_mul (l m : F.Link) :
    (s.mul l m).iso = (Arr.comp (l.iso * m.iso) (s.split l.src m.src)) := rfl

theorem one_mul (l : F.Link) : s.mul s.one l = l := by
  apply Link.ext (by exact Eq.trans (src_mul s (one s) l) (Eq.trans (congrArg (fun x => x * l.src) (src_one s)) (Base.one_mul l.src)))
  (focus (rewrite [iso_mul, iso_one, src_one, mul_eq_comp', tgt_unit, Link.src_iso,
    comp_assoc, split_one_mul, id_one, Base.one_mul, comp_id]; rotate_left; exact Link.src_iso l; exact l.dom; try with_reducible rfl))

theorem mul_one (l : F.Link) : s.mul l s.one = l := by
  apply Link.ext (by exact Eq.trans (src_mul s l (one s)) (Eq.trans (congrArg (fun x => l.src * x) (src_one s)) (Base.mul_one l.src)))
  (focus (rewrite [iso_mul, iso_one, src_one, mul_eq_comp, tgt_unit, Link.src_iso,
    comp_assoc, split_mul_one, id_one, Base.mul_one, comp_id]; rotate_left; exact Link.src_iso l; exact l.dom; try with_reducible rfl))

theorem mul_assoc (l m n : F.Link) : s.mul (s.mul l m) n = s.mul l (s.mul m n) := by
  apply Link.ext (by exact Eq.trans (Eq.trans (src_mul s (mul s l m) n) (Eq.trans (congrArg (fun x => x * n.src) (src_mul s l m)) (Base.mul_assoc l.src m.src n.src))) (Eq.symm (Eq.trans (src_mul s l (mul s m n)) (congrArg (fun x => l.src * x) (src_mul s m n)))))
  rw [iso_mul, iso_mul, s.iso_mul l, iso_mul, src_mul, src_mul]
  calc
    _ = (Arr.comp ((l.iso * m.iso * n.iso)) ((Arr.comp (s.split l.src m.src * (F.ob n.src).id) (s.split (l.src * m.src) n.src)))) := by
          (focus (rewrite [← comp_assoc, ← comp_mul_comp, comp_id]; rotate_left; exact Link.src_iso n; exact Eq.trans (tgt_split s l.src m.src) (Eq.symm (Eq.trans (Arr.src_mul l.iso m.iso) (Eq.trans (congrArg (fun x => x * m.iso.src) (Link.src_iso l)) (congrArg (fun x => F.ob l.src * x) (Link.src_iso m))))); exact Eq.trans (tgt_id (F.ob n.src)) (Eq.symm (Link.src_iso n)); try with_reducible rfl))
    _ = _ := by
          (focus (rewrite [split_assoc, Base.mul_assoc, ← comp_assoc, ← comp_mul_comp, comp_id]; rotate_left; exact Link.src_iso l; exact Eq.trans (tgt_id (F.ob l.src)) (Eq.symm (Link.src_iso l)); exact Eq.trans (tgt_split s m.src n.src) (Eq.symm (Eq.trans (Arr.src_mul m.iso n.iso) (Eq.trans (congrArg (fun x => x * n.iso.src) (Link.src_iso m)) (congrArg (fun x => F.ob m.src * x) (Link.src_iso n))))); exact l.dom; exact m.dom; exact n.dom; try with_reducible rfl))

theorem arr_mul_iff (l m n p : F.Link) {f g h : C.Arr}
    (tf : (Arr.On f l.src n.src)) (tg : (Arr.On g m.src p.src))
    (th : (Arr.On h (l.src * m.src) (n.src * p.src))) :
    (s.mul l m).arr (s.mul n p) h = l.arr n f * m.arr p g ↔
      (Arr.comp (F.arr f * F.arr g) (s.split l.src m.src)) = (Arr.comp (s.split n.src p.src) (F.arr h)) := by
  (focus (rewrite [← (s.mul l m).isIso.epi.cancel_iff, Link.arr_iso,
    iso_mul, iso_mul, ← comp_assoc (l.arr n f * _), ← comp_mul_comp,
    Link.arr_iso, Link.arr_iso, comp_mul_comp, comp_assoc, comp_assoc,
    Mono.cancel_iff, eq_comm]; rotate_left; exact Iso.mono (Iso.mul n.isIso p.isIso); exact Eq.trans (Eq.trans (tgt_comp (s.split n.src p.src) (F.arr h)) (tgt_split s n.src p.src)) (Eq.symm (Eq.trans (Arr.src_mul n.iso p.iso) (Eq.trans (congrArg (fun x => x * p.iso.src) (Link.src_iso n)) (congrArg (fun x => F.ob n.src * x) (Link.src_iso p))))); exact Eq.trans (Eq.trans (tgt_comp (F.arr f * F.arr g) (s.split l.src m.src)) (Eq.trans (Arr.tgt_mul (F.arr f) (F.arr g)) (Eq.trans (congrArg (fun x => x * (F.arr g).tgt) (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp tf).right))) (congrArg (fun x => F.5 n.src * x) (Eq.trans (F.tgt_arr g) (congrArg (fun x => F.5 x) (on_iff.mp tg).right)))))) (Eq.symm (Eq.trans (Arr.src_mul n.iso p.iso) (Eq.trans (congrArg (fun x => x * p.iso.src) (Link.src_iso n)) (congrArg (fun x => F.ob n.src * x) (Link.src_iso p))))); exact Eq.trans (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp tf).right)) (Eq.symm (Link.src_iso n)); exact Eq.trans (Eq.trans (F.tgt_arr g) (congrArg (fun x => F.5 x) (on_iff.mp tg).right)) (Eq.symm (Link.src_iso p)); exact (on_iff.mp tg).left; exact (on_iff.mp tf).left; exact Eq.trans (Link.tgt_iso l) (Eq.symm (Link.src_arr l n f)); exact Eq.trans (Link.tgt_iso m) (Eq.symm (Link.src_arr m p g)); exact Eq.trans (on_iff.mp th).left (Eq.symm (src_mul s l m)); exact Eq.trans (Eq.trans (Link.tgt_iso (mul s l m)) (tgt_mul s l m)) (Eq.symm (Eq.trans (Link.src_arr (mul s l m) (mul s n p) h) (tgt_mul s l m))); exact Eq.trans (Eq.trans (Link.tgt_iso (mul s l m)) (tgt_mul s l m)) (Eq.symm (Eq.trans (Arr.src_mul (Link.arr l n f) (Link.arr m p g)) (Eq.trans (congrArg (fun x => x * (Link.arr m p g).src) (Link.src_arr l n f)) (congrArg (fun x => l.tgt * x) (Link.src_arr m p g))))); try with_reducible rfl))

theorem arr_swap_iff (l m : F.Link) {h : C.Arr} (t : (Arr.On h (l.src * m.src) (m.src * l.src))) :
    (s.mul l m).arr (s.mul m l) h = l.tgt.swap m.tgt ↔
      (Arr.comp ((F.ob l.src).swap (F.ob m.src)) (s.split l.src m.src)) = (Arr.comp (s.split m.src l.src) (F.arr h)) := by
  (focus (rewrite [← (s.mul l m).isIso.epi.cancel_iff, Link.arr_iso,
    iso_mul, iso_mul, ← comp_assoc (l.tgt.swap _), swap_nat_on l.iso_on m.iso_on,
    comp_assoc, comp_assoc, Mono.cancel_iff, eq_comm]; rotate_left; exact Iso.mono (Iso.mul m.isIso l.isIso); exact Eq.trans (Eq.trans (tgt_comp (s.split m.src l.src) (F.arr h)) (tgt_split s m.src l.src)) (Eq.symm (Eq.trans (Arr.src_mul m.iso l.iso) (Eq.trans (congrArg (fun x => x * l.iso.src) (Link.src_iso m)) (congrArg (fun x => F.ob m.src * x) (Link.src_iso l))))); exact Eq.trans (Eq.trans (tgt_comp ((F.ob l.src).swap (F.ob m.src)) (s.split l.src m.src)) (tgt_swap (F.ob l.src) (F.ob m.src))) (Eq.symm (Eq.trans (Arr.src_mul m.iso l.iso) (Eq.trans (congrArg (fun x => x * l.iso.src) (Link.src_iso m)) (congrArg (fun x => F.ob m.src * x) (Link.src_iso l))))); exact Eq.trans (on_iff.mp t).left (Eq.symm (src_mul s l m)); exact Eq.trans (Eq.trans (Link.tgt_iso (mul s l m)) (tgt_mul s l m)) (Eq.symm (Eq.trans (Link.src_arr (mul s l m) (mul s m l) h) (tgt_mul s l m))); exact Eq.trans (Eq.trans (Link.tgt_iso (mul s l m)) (tgt_mul s l m)) (Eq.symm (src_swap l.tgt m.tgt)); try with_reducible rfl))
end Splits
variable [C.Tensor] [D.Tensor] (F : C.Map D)
variable {X Y Z W : C.Ob} {f g : C.Arr}
section
variable [F.Sym]

theorem dom_one : F.Dom 1 := F.splits.dom_one

theorem dom_mul (d : F.Dom X) (e : F.Dom Y) : F.Dom (X * Y) := F.splits.dom_mul d e

theorem unit_on : (Arr.On F.unit (F.ob 1) 1) := F.splits.unit_on

@[simp] theorem src_unit : F.unit.src = F.ob 1 := F.unit_on.src

@[simp] theorem tgt_unit : F.unit.tgt = 1 := F.unit_on.tgt

theorem iso_unit : F.unit.Iso := F.splits.unit_iso

theorem split_on (X Y) : (Arr.On (F.split X Y) (F.ob (X * Y)) (F.ob X * F.ob Y)) :=
  F.splits.split_on X Y

@[simp] theorem src_split (X Y) : (F.split X Y).src = F.ob (X * Y) :=
  (F.split_on X Y).src

@[simp] theorem tgt_split (X Y) : (F.split X Y).tgt = F.ob X * F.ob Y :=
  (F.split_on X Y).tgt

theorem iso_split (d : F.Dom X) (e : F.Dom Y) : (F.split X Y).Iso :=
  F.splits.split_iso X Y d e

theorem split_one_mul (d : F.Dom X) :
    (Arr.comp (F.unit * (F.ob X).id) (F.split 1 X)) = (F.ob X).id := F.splits.split_one_mul X d

theorem split_mul_one (d : F.Dom X) :
    (Arr.comp ((F.ob X).id * F.unit) (F.split X 1)) = (F.ob X).id := F.splits.split_mul_one X d

theorem split_assoc (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    (Arr.comp (F.split X Y * (F.ob Z).id) (F.split (X * Y) Z)) =
      (Arr.comp ((F.ob X).id * F.split Y Z) (F.split X (Y * Z))) :=
  F.splits.split_assoc X Y Z d e k

theorem split_nat (d : F.Dom f.src) (e : F.Dom f.tgt)
    (k : F.Dom g.src) (v : F.Dom g.tgt) :
    (Arr.comp (F.arr f * F.arr g) (F.split f.src g.src)) = (Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g))) :=
  Sym.natural f g d e k v

theorem split_nat_on (hf : (Arr.On f X Y)) (hg : (Arr.On g Z W))
    (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) (v : F.Dom W) :
    (Arr.comp (F.arr f * F.arr g) (F.split X Z)) = (Arr.comp (F.split Y W) (F.arr (f * g))) := by
  rcases hf with ⟨rfl, rfl⟩
  rcases hg with ⟨rfl, rfl⟩
  exact F.split_nat d e k v

theorem split_nat_src (hf : f.src = X) (hg : g.src = Y)
    (d : F.Dom X) (e : F.Dom f.tgt) (k : F.Dom Y) (v : F.Dom g.tgt) :
    (Arr.comp (F.arr f * F.arr g) (F.split X Y)) = (Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g))) := by
  subst X Y; exact F.split_nat d e k v

theorem split_nat_tgt (hf : f.tgt = X) (hg : g.tgt = Y)
    (d : F.Dom f.src) (e : F.Dom X) (k : F.Dom g.src) (v : F.Dom Y) :
    (Arr.comp (F.arr f * F.arr g) (F.split f.src g.src)) = (Arr.comp (F.split X Y) (F.arr (f * g))) := by
  subst X Y; exact F.split_nat d e k v

theorem split_swap (d : F.Dom X) (e : F.Dom Y) :
    (Arr.comp ((F.ob X).swap (F.ob Y)) (F.split X Y)) = (Arr.comp (F.split Y X) (F.arr (X.swap Y))) :=
  Sym.swap X Y d e
namespace Link

instance : Monoid F.Link where
  one := F.splits.one
  mul := F.splits.mul
  one_mul := F.splits.one_mul
  mul_one := F.splits.mul_one
  mul_assoc := F.splits.mul_assoc

@[simp] theorem src_one : (1 : F.Link).src = 1 := rfl

@[simp] theorem tgt_one : (1 : F.Link).tgt = 1 := rfl

theorem iso_one : (1 : F.Link).iso = F.unit := rfl

theorem arr_one : (1 : F.Link).arr 1 1 = 1 := by (focus (rewrite [← id_one, arr_id_of, tgt_one, id_one]; rotate_left; exact Eq.symm (src_one F); try with_reducible rfl))
variable {F}

@[simp] theorem src_mul (l m : F.Link) : (l * m).src = l.src * m.src := rfl

@[simp] theorem tgt_mul (l m : F.Link) : (l * m).tgt = l.tgt * m.tgt := rfl

theorem iso_mul (l m : F.Link) :
    (l * m).iso = (Arr.comp (l.iso * m.iso) (F.split l.src m.src)) := rfl

theorem arr_mul (l m n p : F.Link) (hf : (Arr.On f l.src n.src)) (hg : (Arr.On g m.src p.src)) :
    (l * m).arr (n * p) (f * g) = l.arr n f * m.arr p g :=
  (F.splits.arr_mul_iff l m n p hf hg (hf.mul hg)).mpr
    (F.split_nat_on hf hg l.dom n.dom m.dom p.dom)

theorem arr_swap (l m : F.Link) :
    (l * m).arr (m * l) (l.src.swap m.src) = l.tgt.swap m.tgt :=
  (F.splits.arr_swap_iff l m (swap_on ..)).mpr (F.split_swap l.dom m.dom)

theorem arr_swap_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    (l * m).arr (m * l) (X.swap Y) = l.tgt.swap m.tgt := by subst X Y; exact arr_swap l m

theorem cmp_mul (l m n p : F.Link) (h : l.src = n.src) (k : m.src = p.src) :
    (l * m).cmp (n * p) = l.cmp n * m.cmp p := by
  (focus (rewrite [← arr_id_cmp _ _ rfl, src_mul, id_mul, arr_mul, arr_id_cmp, arr_id_cmp]; rotate_left; exact Eq.refl m.src; exact Eq.refl l.src; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_id l.src) h) (Eq.symm h), Eq.trans (tgt_id l.src) h⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_id m.src) k) (Eq.symm k), Eq.trans (tgt_id m.src) k⟩; try with_reducible rfl))

theorem commute_of_apart (l m : F.Link)
    (s : l.src.Apart m.src) (t : l.tgt.Apart m.tgt) : Commute l m := by
  apply eq_of_cmp s.eq
  rw [← arr_id_cmp _ _ rfl, src_mul, ← s.swap, arr_swap, t.swap, tgt_mul]
end Link

theorem iso_mul_link (d : F.Dom X) (e : F.Dom Y) :
    (F.link X * F.link Y).iso = F.split X Y := by
  (focus (rewrite [Link.iso_mul, iso_link, iso_link, src_link, src_link, ← id_mul, id_comp]; rotate_left; exact tgt_split F X Y; exact e; exact d; exact e; exact d; try with_reducible rfl))
section
variable [F.StrictMul]

theorem unit_eq_one : F.unit = 1 := StrictMul.unit_one

theorem split_id (d : F.Dom X) (e : F.Dom Y) :
    F.split X Y = (F.ob X * F.ob Y).id := StrictMul.split_id X Y d e

theorem ob_one : F.ob 1 = 1 := by simpa using congrArg Arr.src F.unit_eq_one

theorem ob_mul (d : F.Dom X) (e : F.Dom Y) :
    F.ob (X * Y) = F.ob X * F.ob Y := by simpa using congrArg Arr.src (F.split_id d e)

theorem arr_one : F.arr 1 = 1 := by (focus (rewrite [← id_one, arr_id, ob_one, id_one]; rotate_left; exact dom_one F; try with_reducible rfl))

theorem arr_mul (d : F.Dom f.src) (e : F.Dom f.tgt)
    (k : F.Dom g.src) (v : F.Dom g.tgt) :
    F.arr (f * g) = F.arr f * F.arr g := by
  have h := F.split_nat d e k v
  (focus (rewrite [split_id, split_id, comp_id, id_comp] at h; rotate_left; exact Eq.trans (F.tgt_arr (f * g)) (Eq.trans (congrArg (fun x => F.5 x) (tgt_mul f g)) (ob_mul F e v)); exact Eq.trans (src_mul (F.arr f) (F.arr g)) (Eq.trans (congrArg (fun x => x * (F.arr g).src) (F.src_arr f)) (congrArg (fun x => F.ob f.src * x) (F.src_arr g))); exact e; exact v; exact d; exact k; try with_reducible rfl))
  exact h.symm

theorem arr_swap (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.swap Y) = (F.ob X).swap (F.ob Y) := by
  have h := F.split_swap d e
  (focus (rewrite [split_id, split_id, comp_id, id_comp] at h; rotate_left; exact Eq.trans (F.tgt_arr (X.swap Y)) (Eq.trans (congrArg (fun x => F.5 x) (tgt_swap X Y)) (ob_mul F e d)); exact src_swap (F.ob X) (F.ob Y); exact e; exact d; exact d; exact e; try with_reducible rfl))
  exact h.symm

theorem apart_ob (d : F.Dom X) (e : F.Dom Y) (h : X.Apart Y) :
    (F.ob X).Apart (F.ob Y) := by (focus (rewrite [Apart, ← arr_swap, h.swap, arr_id, ob_mul]; rotate_left; exact d; exact e; exact dom_mul F d e; exact d; exact e; try with_reducible rfl))

theorem link_one : F.link 1 = 1 := by
  apply Link.ext (by exact Eq.trans (src_link F (dom_one F)) (Eq.symm (Link.src_one F))); (focus (rewrite [iso_link, ob_one, id_one, Link.iso_one, unit_eq_one]; rotate_left; exact dom_one F; try with_reducible rfl))

theorem link_mul (d : F.Dom X) (e : F.Dom Y) :
    F.link (X * Y) = F.link X * F.link Y := by
  apply Link.ext (by exact Eq.trans (src_link F (dom_mul F d e)) (Eq.symm (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F d)) (congrArg (fun x => X * x) (src_link F e)))))); (focus (rewrite [iso_link, ob_mul, iso_mul_link, split_id]; rotate_left; exact d; exact e; exact d; exact e; exact d; exact e; exact dom_mul F d e; try with_reducible rfl))
end
end

omit [D.Tensor] in
theorem dom_tag [C.Tag] (d : F.Dom X) (r : ℝ) : F.Dom (X.tag r) := by
  simpa using F.dom_iso (iso_enter X r) (by exact Eq.mpr (congrArg (fun x => F.1 x) (src_enter X r)) d)
variable [C.Tag] [D.Tag]
namespace Link
variable {F}

def tag (l : F.Link) (r : ℝ) : F.Link := l.step (l.src.enter r) (l.tgt.enter r)

@[simp] theorem src_tag (l : F.Link) (r : ℝ) : (l.tag r).src = l.src.tag r := by
  unfold tag; exact Eq.trans (src_step l (src_enter l.src r) (src_enter l.tgt r) (iso_enter l.src r) (iso_enter l.tgt r)) (tgt_enter l.src r)

@[simp] theorem tgt_tag (l : F.Link) (r : ℝ) : (l.tag r).tgt = l.tgt.tag r := by
  unfold tag; exact Eq.trans (tgt_step l (src_enter l.src r) (src_enter l.tgt r) (iso_enter l.src r) (iso_enter l.tgt r)) (tgt_enter l.tgt r)

theorem arr_enter (l : F.Link) (r : ℝ) :
    l.arr (l.tag r) (l.src.enter r) = l.tgt.enter r := by (focus (rewrite [tag, arr_step]; rotate_left; exact src_enter l.src r; exact src_enter l.tgt r; exact iso_enter l.src r; exact iso_enter l.tgt r; try with_reducible rfl))

theorem arr_enter_of (l : F.Link) (h : X = l.src) (r : ℝ) :
    l.arr (l.tag r) (X.enter r) = l.tgt.enter r := by subst X; exact arr_enter ..

theorem eq_tag {l m : F.Link} {r : ℝ} (h : m.src = l.src.tag r)
    (e : l.arr m (l.src.enter r) = l.tgt.enter r) : m = l.tag r :=
  ext_epi (by exact Eq.trans h (Eq.symm (src_tag l r))) (by exact Eq.trans (tgt_enter l.src r) (Eq.symm (src_tag l r))) (e.trans (arr_enter l r).symm) (by rw [arr_enter]; exact Iso.epi (iso_enter l.tgt r))

theorem tag_commute [F.Sym] (l m : F.Link) {r s : ℝ} (h : r ≠ s) :
    Commute (l.tag r) (m.tag s) := by
  apply commute_of_apart
  · simpa using tag_apart l.src m.src h
  · simpa using tag_apart l.tgt m.tgt h
end Link
variable [F.StrictTag]

theorem arr_enter (d : F.Dom X) (r : ℝ) :
    F.arr (X.enter r) = (F.ob X).enter r := StrictTag.enter X r d

theorem ob_tag (d : F.Dom X) (r : ℝ) :
    F.ob (X.tag r) = (F.ob X).tag r := by simpa using congrArg Arr.tgt (F.arr_enter d r)

theorem link_tag (d : F.Dom X) (r : ℝ) :
    F.link (X.tag r) = (F.link X).tag r := by
  apply Link.eq_tag (by exact Eq.trans (src_link F (dom_tag F d r)) (Eq.symm (congrArg (fun x => x.tag r) (src_link F d))))
  (focus (rewrite [src_link, link_arr, arr_enter, tgt_link]; rotate_left; exact d; exact d; exact on_iff.mpr ⟨src_enter X r, tgt_enter X r⟩; exact d; exact dom_tag F d r; exact d; try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.UP.LinkOps.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D}

section
variable (F) [F.Total]
def upLink (h : Fits U X) : F.UPLink :=
  ⟨X, F.ob (UP.ob U X), h, F.dom_all _, (F.ob _).id, ⟨rfl,rfl⟩, Ob.iso_id _⟩
end
namespace UPLink
@[simp] theorem src_iso (l : F.UPLink) :
    l.iso.src = F.ob (UP.ob U l.src) := l.iso_on.src

@[simp] theorem tgt_iso (l : F.UPLink) :
    l.iso.tgt = l.tgt := l.iso_on.tgt

theorem ext {l m : F.UPLink} (h : l.src = m.src) (e : l.iso = m.iso) :
    l = m := by
  have k : l.tgt = m.tgt := by simpa only [tgt_iso] using congrArg Sheet.Arr.tgt e
  cases l; cases m
  cases h; cases k; cases e
  rfl

@[simp] theorem src_toLink (l : F.UPLink) : l.toLink.src = UP.ob U l.src := rfl

@[simp] theorem tgt_toLink (l : F.UPLink) : l.toLink.tgt = l.tgt := rfl

@[simp] theorem iso_toLink (l : F.UPLink) : l.toLink.iso = l.iso := rfl

theorem ext_link {l m : F.UPLink} (h : l.src = m.src) (e : l.toLink = m.toLink) :
    l = m := ext h (congrArg Link.iso e)

@[simp] theorem src_ofLink (l : F.Link) (hx : Fits U X) (he) :
    (ofLink l hx he).src = X := rfl

@[simp] theorem tgt_ofLink (l : F.Link) (hx : Fits U X) (he) :
    (ofLink l hx he).tgt = l.tgt := rfl

@[simp] theorem toLink_ofLink (l : F.Link) (hx : Fits U X) (he) :
    (ofLink l hx he).toLink = l :=
  Link.ext he rfl

instance : Zero F.UPLink :=
  ⟨ofLink 0 fits_zero (UP.ob_zero U C)⟩

instance : Inhabited F.UPLink := ⟨0⟩

@[simp] theorem src_zero : (0 : F.UPLink).src = fun _ => 0 := rfl

@[simp] theorem tgt_zero : (0 : F.UPLink).tgt = 0 := rfl

@[simp] theorem toLink_zero : (0 : F.UPLink).toLink = 0 :=
  toLink_ofLink ..

def plus (l m : F.UPLink) : F.UPLink :=
  ofLink ((HasPlus.plus l.toLink m.toLink)) (l.fits.plus m.fits) (UP.ob_plus l.fits m.fits)

@[simp] theorem src_plusP (l m : F.UPLink) :
    (l.plus m).src = fun i => (HasPlus.plus (l.src i) (m.src i)) := rfl

@[simp] theorem tgt_plusP (l m : F.UPLink) :
    (l.plus m).tgt = (HasPlus.plus l.tgt m.tgt) := rfl

@[simp] theorem toLink_plus (l m : F.UPLink) :
    (l.plus m).toLink = (HasPlus.plus l.toLink m.toLink) :=
  toLink_ofLink ..

theorem toLink_surjective : Function.Surjective (toLink (F := F)) := by
  intro l
  obtain ⟨X, h, e⟩ := ob_lift l.src
  exact ⟨_, toLink_ofLink l h e⟩

theorem tgt_surjective [F.EssSurj] : Function.Surjective (tgt (F := F)) := by
  intro x
  obtain ⟨l, e⟩ := EssSurj.ess_surj (F := F) x
  obtain ⟨m, rfl⟩ := toLink_surjective l
  exact ⟨m, e⟩
section
variable (F) [F.Total]

@[simp] theorem src_upLink (h : Fits U X) : (F.upLink h).src = X := rfl

@[simp] theorem tgt_upLink (h : Fits U X) :
    (F.upLink h).tgt = F.ob (UP.ob U X) := rfl

@[simp] theorem iso_upLink (h : Fits U X) :
    (F.upLink h).iso = (F.ob (UP.ob U X)).id := rfl
end
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [∀ i, (C i).Reg] [D.Tensor] [F.Sym]

instance : One F.UPLink := ⟨ofLink 1 fits_one (UP.ob_one U C)⟩

instance : Mul F.UPLink :=
  ⟨fun l m => ofLink (l.toLink * m.toLink) (l.fits.mul m.fits) (UP.ob_mul l.fits m.fits)⟩

@[simp] theorem src_one : (1 : F.UPLink).src = fun _ => 1 := rfl

@[simp] theorem tgt_one : (1 : F.UPLink).tgt = 1 := rfl

@[simp] theorem toLink_one : (1 : F.UPLink).toLink = 1 := toLink_ofLink ..

@[simp] theorem src_mul (l m : F.UPLink) :
    (l*m).src = fun i => l.src i * m.src i := rfl

@[simp] theorem tgt_mul (l m : F.UPLink) :
    (l*m).tgt = l.tgt * m.tgt := rfl

@[simp] theorem toLink_mul (l m : F.UPLink) :
    (l*m).toLink = l.toLink * m.toLink := toLink_ofLink ..

instance : Monoid F.UPLink where
  one_mul l := ext_link (by simp) (by simp)
  mul_one l := ext_link (by simp) (by simp)
  mul_assoc l m n := ext_link (by simp [mul_assoc]) (by simp [mul_assoc])
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
end
end
end

-- C09.Relax.Basic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Filter Set Topology
variable {ι : Type*} {L : ι → Type*} {X : Type*}
variable (l : Filter ι) (rep : (∀ i, L i) → X → Prop)
  (d : ∀ i, Deg (L i) ℝ) (D : Deg X ℝ)

def RelaxBdd : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l, ∀ ⦃x⦄, (d i).Reg x → (d i).deg x ≤ C

structure Recover (xs : ∀ i, L i) (x : X) : Prop where
  rep : rep xs x
  reg : D.Reg x
  ev : ∀ᶠ i in l, (d i).Reg (xs i)
  lim : Tendsto (fun i => (d i).deg (xs i)) l (𝓝 (D.deg x))

structure Relax : Prop where
  bdd : RelaxBdd l d
  lower {xs x s} (h : rep xs x) (ev : ∀ᶠ i in l, (d i).Reg (xs i))
    (lim : Tendsto (fun i => (d i).deg (xs i)) l (𝓝 s)) :
    D.Reg x ∧ s ≤ D.deg x
  upper {x} (hx : D.Reg x) : ∃ xs, Recover l rep d D xs x

def realizable (x : X) : Set ℝ :=
  {s | ∃ xs, rep xs x ∧ (∀ᶠ i in l, (d i).Reg (xs i)) ∧
      Tendsto (fun i => (d i).deg (xs i)) l (𝓝 s)}

def relax : Deg X ℝ where
  Reg x := (realizable l rep d x).Nonempty
  deg x := sSup (realizable l rep d x)
variable {l rep d D} {xs : ∀ i, L i} {x : X}

lemma Relax.lower' (h : Relax l rep d D) {s} (hs : s ∈ realizable l rep d x) :
    D.Reg x ∧ s ≤ D.deg x := by
  obtain ⟨_, hrep, hev, hlim⟩ := hs
  exact h.lower hrep hev hlim

lemma Recover.mem (h : Recover l rep d D xs x) : D.deg x ∈ realizable l rep d x :=
  ⟨xs, h.rep, h.ev, h.lim⟩

lemma Relax.greatest (h : Relax l rep d D) (hx : D.Reg x) :
    IsGreatest (realizable l rep d x) (D.deg x) := by
  obtain ⟨_, hxs⟩ := h.upper hx
  exact ⟨hxs.mem, fun _ hs => (h.lower' hs).2⟩

lemma Relax.same_relax (h : Relax l rep d D) : D.Same (relax l rep d) where
  iff _ := ⟨fun hx => ⟨_, (h.greatest hx).1⟩, fun ⟨_, hs⟩ => (h.lower' hs).1⟩
  eq hx := (h.greatest hx).csSup_eq.symm

lemma Relax.same {E} (h : Relax l rep d D) (h' : Relax l rep d E) : D.Same E := by
  have h1 x := (h.same_relax.iff x).trans (h'.same_relax.iff x).symm
  exact ⟨h1, fun {x} hx => (h.same_relax.eq hx).trans (h'.same_relax.eq ((h1 x).mp hx)).symm⟩

lemma Recover.congr (h : Recover l rep d D xs x)
    {rep' : (∀ i, L i) → X → Prop} {d' : ∀ i, Deg (L i) ℝ} {E : Deg X ℝ}
    (hrep : rep' xs x) (hs : ∀ᶠ i in l, (d i).Same (d' i)) (he : D.Same E) :
    Recover l rep' d' E xs x where
  rep := hrep
  reg := (he.iff x).mp h.reg
  ev := (h.ev.and hs).mono fun _ hi => (hi.2.iff _).mp hi.1
  lim := by
    rw [← he.eq h.reg]
    exact h.lim.congr' ((h.ev.and hs).mono fun _ hi => hi.2.eq hi.1)

lemma Recover.congr_xs (h : Recover l rep d D xs x)
    {ys : ∀ i, L i} (e : ∀ᶠ i in l, xs i = ys i) (hrep : rep ys x) :
    Recover l rep d D ys x where
  rep := hrep
  reg := h.reg
  ev := by
    filter_upwards [h.ev, e] with i hi ei using ei ▸ hi
  lim := h.lim.congr' (e.mono fun _ hi => congrArg _ hi)

lemma Relax.congr (h : Relax l rep d D) {d' : ∀ i, Deg (L i) ℝ} {E : Deg X ℝ}
    (hs : ∀ᶠ i in l, (d i).Same (d' i)) (he : D.Same E) :
    Relax l rep d' E where
  bdd := by
    obtain ⟨C, hc⟩ := h.bdd
    refine ⟨C, ?_⟩
    filter_upwards [hc, hs] with i hi ei
    intro x hx
    have hx' := (ei.iff _).mpr hx
    exact (ei.eq hx').ge.trans (hi hx')
  lower hrep ev lim := by
    have ev' := (ev.and hs).mono fun _ hi => (hi.2.iff _).mpr hi.1
    obtain ⟨hx, le⟩ := h.lower hrep ev'
      (lim.congr' ((ev'.and hs).mono fun _ hi => (hi.2.eq hi.1).symm))
    exact ⟨(he.iff _).mp hx, le.trans_eq (he.eq hx)⟩
  upper hx := by
    obtain ⟨xs, hxs⟩ := h.upper ((he.iff _).mpr hx)
    exact ⟨xs, hxs.congr hxs.rep hs he⟩
section Bound
variable [l.NeBot]

lemma RelaxBdd.realizable_bound (h : RelaxBdd l d) (rep : (∀ i, L i) → X → Prop) :
    ∃ C : ℝ, ∀ x, C ∈ upperBounds (realizable l rep d x) := by
  obtain ⟨C, hc⟩ := h
  refine ⟨C, ?_⟩
  rintro x s ⟨xs, -, ev, lim⟩
  exact le_of_tendsto lim ((hc.and ev).mono fun _ hi => hi.1 hi.2)

lemma Relax.bounded (h : Relax l rep d D) : ∃ C : ℝ, ∀ ⦃x⦄, D.Reg x → D.deg x ≤ C := by
  obtain ⟨C, hc⟩ := h.bdd.realizable_bound rep
  exact ⟨C, fun _ hx => hc _ (h.greatest hx).1⟩

lemma RelaxBdd.relax_of_closed (h : RelaxBdd l d)
    (closed : ∀ x, IsClosed (realizable l rep d x)) :
    Relax l rep d (relax l rep d) := by
  obtain ⟨C, hc⟩ := h.realizable_bound rep
  have hb x : BddAbove (realizable l rep d x) := ⟨C, hc x⟩
  refine ⟨h, ?_, ?_⟩
  · intro xs x s hrep ev lim
    have hs : s ∈ realizable l rep d x := ⟨xs, hrep, ev, lim⟩
    exact ⟨⟨s, hs⟩, le_csSup (hb x) hs⟩
  · intro x hx
    obtain ⟨xs, hrep, ev, lim⟩ := (closed x).csSup_mem hx (hb x)
    exact ⟨xs, hrep, hx, ev, lim⟩
end Bound
section Ultra
variable {u : Ultrafilter ι}

lemma Relax.finite_limit (h : Relax u rep d D)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i)) {f : ι → ℝ} {s : ℝ}
    (lim : Tendsto f u (𝓝 s))
    (le : ∀ᶠ i in u, f i ≤ (d i).deg (xs i)) :
    ∃ t, s ≤ t ∧ Tendsto (fun i => (d i).deg (xs i)) u (𝓝 t) := by
  obtain ⟨C, hc⟩ := h.bdd
  have hs : s - 1 < s := sub_one_lt _
  let g i := (d i).deg (xs i)
  have mem : ((u.map g : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc (s - 1) C) := by
    rw [le_principal_iff]
    change ∀ᶠ i in (u : Filter ι), g i ∈ Icc (s - 1) C
    filter_upwards [ev, hc, lim.eventually (lt_mem_nhds hs), le] with i hr hb h₁ h₂
    exact ⟨(le_of_lt h₁).trans h₂, hb hr⟩
  obtain ⟨t, -, lim'⟩ := isCompact_Icc.ultrafilter_le_nhds _ mem
  have lim' : Tendsto g u (𝓝 t) := lim'
  exact ⟨t, le_of_tendsto_of_tendsto lim lim' le, lim'⟩

lemma Relax.lower_bound (h : Relax u rep d D) (hrep : rep xs x)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i)) {f : ι → ℝ} {s : ℝ}
    (lim : Tendsto f u (𝓝 s))
    (le : ∀ᶠ i in u, f i ≤ (d i).deg (xs i)) :
    D.Reg x ∧ s ≤ D.deg x := by
  obtain ⟨t, hst, ht⟩ := h.finite_limit ev lim le
  obtain ⟨hx, hx'⟩ := h.lower hrep ev ht
  exact ⟨hx, hst.trans hx'⟩

lemma Relax.recover_of_ge (h : Relax u rep d D) (hrep : rep xs x)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i)) {f : ι → ℝ}
    (lim : Tendsto f u (𝓝 (D.deg x)))
    (le : ∀ᶠ i in u, f i ≤ (d i).deg (xs i)) :
    Recover u rep d D xs x := by
  obtain ⟨t, hst, ht⟩ := h.finite_limit ev lim le
  obtain ⟨hx, hx'⟩ := h.lower hrep ev ht
  cases hx'.antisymm hst
  exact ⟨hrep, hx, ev, ht⟩
variable {M : ι → Type*} {Y : Type*}
  {rep' : (∀ i, M i) → Y → Prop}
  {d' : ∀ i, Deg (M i) ℝ} {E : Deg Y ℝ}
  {ys : ∀ i, M i} {y : Y}

lemma Relax.lower_two (h : Relax u rep d D) (h' : Relax u rep' d' E)
    (hx : rep xs x) (hy : rep' ys y)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i)) (ev' : ∀ᶠ i in u, (d' i).Reg (ys i))
    {f : ι → ℝ} {s : ℝ} (lim : Tendsto f u (𝓝 s))
    (le : ∀ᶠ i in u, f i ≤ (d i).deg (xs i) + (d' i).deg (ys i)) :
    D.Reg x ∧ E.Reg y ∧ s ≤ D.deg x + E.deg y ∧
    (D.deg x + E.deg y ≤ s → Recover u rep d D xs x ∧ Recover u rep' d' E ys y) := by
  obtain ⟨C, hc⟩ := h'.bdd
  obtain ⟨t, -, ht⟩ := h.finite_limit ev (lim.sub_const C) (by
    filter_upwards [le, hc, ev'] with i hle hb hr
    exact sub_le_iff_le_add.mpr (hle.trans (add_le_add le_rfl (hb hr))))
  obtain ⟨t', hst, ht'⟩ := h'.finite_limit ev' (lim.sub ht) (by
    filter_upwards [le] with i hle
    exact sub_le_iff_le_add'.mpr hle)
  have hs := sub_le_iff_le_add'.mp hst
  obtain ⟨hxD, htx⟩ := h.lower hx ev ht
  obtain ⟨hyE, hty⟩ := h'.lower hy ev' ht'
  refine ⟨hxD, hyE, hs.trans (add_le_add htx hty), fun he => ?_⟩
  have e : t = D.deg x := htx.eq_of_not_lt fun hl =>
    (he.trans hs).not_gt (add_lt_add_of_lt_of_le hl hty)
  have e' : t' = E.deg y := hty.eq_of_not_lt fun hl =>
    (he.trans hs).not_gt (add_lt_add_of_le_of_lt htx hl)
  rw [e] at ht
  rw [e'] at ht'
  exact ⟨⟨hx, hxD, ev, ht⟩, ⟨hy, hyE, ev', ht'⟩⟩
end Ultra
section Lattice
variable [∀ i, Lattice (L i)] [Lattice X]

structure RepLat (rep : (∀ i, L i) → X → Prop) : Prop where
  sup {xs ys x y} : rep xs x → rep ys y → rep (xs ⊔ ys) (x ⊔ y)
  inf {xs ys x y} : rep xs x → rep ys y → rep (xs ⊓ ys) (x ⊓ y)
variable [∀ i, Bot (L i)] {u : Ultrafilter ι}
variable (h : Relax u rep d D) (hl : RepLat rep)
  (hlaw : ∀ᶠ i in u, (d i).Law)
include h hl hlaw

lemma Relax.supermod {ys : ∀ i, L i} {y : X}
    (hx : Recover u rep d D xs x) (hy : Recover u rep d D ys y) :
    D.Reg (x ⊓ y) ∧ D.Reg (x ⊔ y) ∧ D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y) ∧
    (D.deg (x ⊓ y) + D.deg (x ⊔ y) ≤ D.deg x + D.deg y →
      Recover u rep d D (xs ⊓ ys) (x ⊓ y) ∧ Recover u rep d D (xs ⊔ ys) (x ⊔ y)) := by
  have hev := hlaw.and (hx.ev.and hy.ev)
  exact h.lower_two h (hl.inf hx.rep hy.rep) (hl.sup hx.rep hy.rep)
    (hev.mono fun _ hi => hi.1.inf hi.2.1 hi.2.2)
    (hev.mono fun _ hi => hi.1.sup hi.2.1 hi.2.2)
    (hx.lim.add hy.lim)
    (hev.mono fun _ hi => hi.1.supermod hi.2.1 hi.2.2)

lemma Relax.supermod' {y : X} (hx : D.Reg x) (hy : D.Reg y) :
    D.Reg (x ⊓ y) ∧ D.Reg (x ⊔ y) ∧ D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y) := by
  obtain ⟨_, hx'⟩ := h.upper hx
  obtain ⟨_, hy'⟩ := h.upper hy
  obtain ⟨hr, hs, hd, -⟩ := h.supermod hl hlaw hx' hy'
  exact ⟨hr, hs, hd⟩

lemma Relax.law [Bot X] (hb : Recover u rep d D ⊥ ⊥) : D.Law where
  bot := hb.reg
  deg_bot := tendsto_nhds_unique hb.lim (tendsto_const_nhds.congr'
    (hlaw.mono fun _ hi => hi.deg_bot.symm))
  sup hx hy := (h.supermod' hl hlaw hx hy).2.1
  inf hx hy := (h.supermod' hl hlaw hx hy).1
  supermod hx hy := (h.supermod' hl hlaw hx hy).2.2

lemma Relax.recover_inf_sup {ys : ∀ i, L i} {y : X}
    (hx : Recover u rep d D xs x) (hy : Recover u rep d D ys y) (le : x ≤ y) :
    Recover u rep d D (xs ⊓ ys) x ∧ Recover u rep d D (xs ⊔ ys) y := by
  have hh := (h.supermod hl hlaw hx hy).2.2.2
  rw [inf_of_le_left le, sup_of_le_right le] at hh
  exact hh le_rfl

lemma Relax.recover_between {al bs : ∀ i, L i} {a b : X}
    (ha : Recover u rep d D al a) (hb : Recover u rep d D bs b)
    (hx : D.Reg x) (lo : a ≤ x) (hi : x ≤ b) :
    ∃ xs, Recover u rep d D xs x ∧ ∀ i, al i ≤ bs i → xs i ∈ Icc (al i) (bs i) := by
  obtain ⟨xs, hx'⟩ := h.upper hx
  have h₁ := (h.recover_inf_sup hl hlaw ha hx' lo).2
  have h₂ := (h.recover_inf_sup hl hlaw h₁ hb hi).1
  exact ⟨_, h₂, fun i le => ⟨le_inf le_sup_left le, inf_le_right⟩⟩
end Lattice
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end
end

-- C03.Limit.Ultra.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Filter Topology
variable {ι : Type*} (U : Ultrafilter ι) (W : ι → Coh) (V : Coh)

structure Adm (A : ∀ i, (W i).C.Ob) : Prop where
  bundle : ∀ᶠ i in U, (W i).Bundle (A i)
  ui : SLaw.UI (fun i => (W i).slope (A i)) U
variable [Small.{1} ι] [UPTheory]

structure Ultra.PassLaw (g : (UP U (fun i => (W i).G)).Map V.G)
    [g.Total] [g.PP] [g.Sym]
    (Pass : ((i : ι) → (W i).C.Ob) → g.UPLink → V.C.Ob → Prop) : Prop where
  typed {A l B} : Pass A l B →
    Adm U W A ∧ (∀ᶠ i in U, (W i).η.ob (A i) = l.src i) ∧
      V.Bundle B ∧ V.η.ob B = l.tgt
  exists_pass {A} (h : Adm U W A) (l : g.UPLink)
    (e : ∀ᶠ i in U, (W i).η.ob (A i) = l.src i) : ∃ B, Pass A l B
  exists_src {B} : V.Bundle B → ∃ A l, Pass A l B
  relax {A l B} : Pass A l B →
    Deg.Relax U l.Cut (fun i => (W i).D (A i)) (V.D B)
  pass_zero : Pass 0 0 0
  pass_one : Pass 1 1 1
  pass_mul {A l B C m D} :
    Pass A l B → Pass C m D → Pass (A * C) (l*m) (B * D)
  pass_plus {A l B C m D} :
    Pass A l B → Pass C m D → Pass (fun i => (HasPlus.plus (A i) (C i))) (l.plus m) ((HasPlus.plus B D))

structure Ultra where
  g : (UP U (fun i => (W i).G)).Map V.G
  [total : g.Total]
  [pp : g.PP]
  [sym : g.Sym]
  [isEquiv : g.IsEquiv]
  [lp : g.LengthPreserving]
  Pass : ((i : ι) → (W i).C.Ob) → g.UPLink → V.C.Ob → Prop
  passLaw : Ultra.PassLaw U W V g Pass
namespace Ultra
instance insttotalPort {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (z : Ultra U W V) : z.g.Total := z.total
instance instppPort {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (z : Ultra U W V) : z.g.PP := z.pp
instance instsymPort {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (z : Ultra U W V) : z.g.Sym := z.sym
instance instisEquivPort {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (z : Ultra U W V) : z.g.IsEquiv := z.isEquiv
instance instlpPort {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (z : Ultra U W V) : z.g.LengthPreserving := z.lp
variable {U W V} (L : Ultra U W V)

structure BLink where
  src : ∀ i, (W i).C.Ob
  tgt : V.C.Ob
  g : L.g.UPLink
  pass : L.Pass src g tgt
variable {L}
namespace BLink
variable (a b : L.BLink)

theorem ext {a b : L.BLink} (hs : a.src = b.src) (ht : a.tgt = b.tgt)
    (hg : a.g = b.g) : a = b := by
  cases a; cases b; cases hs; cases ht; cases hg; rfl

theorem adm : Adm U W a.src := (L.passLaw.typed a.pass).1

theorem bundle_src : ∀ᶠ i in U, (W i).Bundle (a.src i) := a.adm.bundle

theorem bundle_tgt : V.Bundle a.tgt := (L.passLaw.typed a.pass).2.2.1

theorem eta_src : ∀ᶠ i in U, (W i).η.ob (a.src i) = a.g.src i := (L.passLaw.typed a.pass).2.1

theorem eta_tgt : V.η.ob a.tgt = a.g.tgt := (L.passLaw.typed a.pass).2.2.2

theorem relax : Deg.Relax U a.g.Cut (fun i => (W i).D (a.src i)) (V.D a.tgt) :=
  L.passLaw.relax a.pass

structure Recover (X : ∀ i, (W i).G.Cut) (Y : V.G.Cut) : Prop where
  cut : a.g.Cut X Y
  reg : V.Reg a.tgt Y
  ev : ∀ᶠ i in U, (W i).Reg (a.src i) (X i)
  lim : Tendsto (fun i => (W i).deg (a.src i) (X i)) U (𝓝 (V.deg a.tgt Y))

theorem recover_iff {X Y} : a.Recover X Y ↔
    Deg.Recover U a.g.Cut (fun i => (W i).D (a.src i)) (V.D a.tgt) X Y :=
  ⟨fun h => ⟨h.cut, h.reg, h.ev, h.lim⟩, fun h => ⟨h.rep, h.reg, h.ev, h.lim⟩⟩

theorem exists_recover {Y} (h : V.Reg a.tgt Y) : ∃ X, a.Recover X Y := by
  obtain ⟨X, hX⟩ := a.relax.upper h
  exact ⟨X, a.recover_iff.mpr hX⟩

structure Arr (f : ∀ i, (W i).C.Arr) (g : V.C.Arr) : Prop where
  host : ∀ᶠ i in U, (Arr.On (f i) (a.src i) (b.src i))
  on : (Arr.On g a.tgt b.tgt)
  eta : a.g.Arr b.g (fun i => (W i).η.arr (f i)) (V.η.arr g)

def arr (f : ∀ i, (W i).C.Arr) : V.C.Arr :=
  V.lift a.tgt b.tgt (a.g.arr b.g (fun i => (W i).η.arr (f i)))

instance : Zero L.BLink := ⟨⟨_, _, _, L.passLaw.pass_zero⟩⟩

instance : One L.BLink := ⟨⟨_, _, _, L.passLaw.pass_one⟩⟩

instance : Mul L.BLink := ⟨fun a b => ⟨_, _, _, L.passLaw.pass_mul a.pass b.pass⟩⟩

def plus (a b : L.BLink) : L.BLink := ⟨_, _, _, L.passLaw.pass_plus a.pass b.pass⟩

@[simp] theorem src_zero : (0 : L.BLink).src = 0 := rfl

@[simp] theorem tgt_zero : (0 : L.BLink).tgt = 0 := rfl

@[simp] theorem g_zero : (0 : L.BLink).g = 0 := rfl

@[simp] theorem src_one : (1 : L.BLink).src = 1 := rfl

@[simp] theorem tgt_one : (1 : L.BLink).tgt = 1 := rfl

@[simp] theorem g_one : (1 : L.BLink).g = 1 := rfl

@[simp] theorem src_mul : (a * b).src = a.src * b.src := rfl

@[simp] theorem tgt_mul : (a * b).tgt = a.tgt * b.tgt := rfl

@[simp] theorem g_mul : (a * b).g = a.g * b.g := rfl

@[simp] theorem src_plusP : (a.plus b).src = fun i => (HasPlus.plus (a.src i) (b.src i)) := rfl

@[simp] theorem tgt_plusP : (a.plus b).tgt = (HasPlus.plus a.tgt b.tgt) := rfl

@[simp] theorem g_plus : (a.plus b).g = a.g.plus b.g := rfl

instance : Monoid L.BLink where
  mul_assoc _ _ _ := ext (mul_assoc ..) (mul_assoc ..) (mul_assoc ..)
  one_mul _ := ext (one_mul _) (one_mul _) (one_mul _)
  mul_one _ := ext (mul_one _) (mul_one _) (mul_one _)
end BLink

def mkBLink (L : Ultra U W V) {A} (h : Adm U W A) (l : L.g.UPLink)
    (e : ∀ᶠ i in U, (W i).η.ob (A i) = l.src i) : L.BLink :=
  ⟨A, _, l, (L.passLaw.exists_pass h l e).choose_spec⟩

theorem surj_tgt (L : Ultra U W V) {B} (h : V.Bundle B) : ∃ a : L.BLink, a.tgt = B := by
  obtain ⟨A,l,p⟩ := L.passLaw.exists_src h
  exact ⟨⟨A,B,l,p⟩, rfl⟩
end Ultra
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Limit.TLink.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (L : Ultra U W V)

variable {L} in
structure BLink.FullCut (a : L.BLink)
    (F : ∀ i, (W i).C.Cut) (G : V.C.Cut) : Prop where
  host : ∀ᶠ i in U, F i ≤ (a.src i).full
  le : G ≤ a.tgt.full
  pass : L.Pass (fun i => (a.src i).sub (F i)) a.g (a.tgt.sub G)

structure Fraction (a : L.BLink)
    (X : ∀ i, (W i).C.Ob) (Y : V.C.Ob)
    (p : ∀ i, (W i).C.Arr) (q : V.C.Arr) : Prop where
  host : ∀ᶠ i in U, (W i).Tor (X i) ∧ ((Arr.On (p i) (a.src i) (X i))) ∧ (p i).Epi
  tor : V.Tor Y
  on : (Arr.On q a.tgt Y)
  epi : q.Epi
  ker : a.FullCut (fun i => (p i).ker) q.ker

structure TLink where
  num : L.BLink
  src : ∀ i, (W i).C.Ob
  tgt : V.C.Ob
  p : ∀ i, (W i).C.Arr
  q : V.C.Arr
  frac : L.Fraction num src tgt p q
namespace TLink
variable {L} (x : L.TLink)

theorem ext {x y : L.TLink} (hs : x.src = y.src) (ht : x.tgt = y.tgt)
    (hn : x.num = y.num) (hp : x.p = y.p) (hq : x.q = y.q) : x = y := by
  cases x; cases y
  cases hs; cases ht; cases hn; cases hp; cases hq; rfl

theorem tor_src : ∀ᶠ i in U, (W i).Tor (x.src i) := x.frac.host.mono fun _ h => h.1

theorem tor_tgt : V.Tor x.tgt := x.frac.tor

structure Cut (F : ∀ i, (W i).C.Cut) (G : V.C.Cut) : Prop where
  host : ∀ᶠ i in U, F i ≤ (x.src i).full
  le : G ≤ x.tgt.full
  lift : x.num.FullCut (fun i => (x.p i).comap (F i)) (x.q.comap G)
variable (F : ∀ i, (W i).C.Cut)

def cut : V.C.Cut :=
  Classical.epsilon (x.Cut (fun i => F i ⊓ (x.src i).full))

variable {x F} in
def Cut.numerator {G} (h : x.Cut F G) : L.BLink := ⟨_, _, _, h.lift.pass⟩
end TLink

structure Lines (v : ∀ i, (W i).Place) (w : V.Place) : Prop where
  weight : ∀ᶠ i in U, (v i).weight = w.weight
  pass (t : ℝ) : L.Pass (fun i => (v i).line t) 1 (w.line t)
namespace Lines
variable {L} {v : ∀ i, (W i).Place} {w : V.Place}

def line (p : L.Lines v w) (t : ℝ) : L.BLink :=
  ⟨_, _, _, p.pass t⟩

def shift (p : L.Lines v w) (t : ℝ) (a : L.BLink) : L.BLink := p.line t * a
end Lines

class FractionLaws : Prop where
  zero : L.Fraction 0 0 0 (fun i => (0 : (W i).C.Ob).id) (0 : V.C.Ob).id
  plus (x y : L.TLink) :
    L.Fraction (x.num.plus y.num)
      (fun i => (HasPlus.plus (x.src i) (y.src i))) ((HasPlus.plus x.tgt y.tgt))
      (fun i => (HasPlus.plus (x.p i) (y.p i))) ((HasPlus.plus x.q y.q))
  mul (x y : L.TLink) :
    L.Fraction (x.num * y.num) (x.src * y.src) (x.tgt * y.tgt)
      (x.p * y.p) (x.q * y.q)
  mul_left (a : L.BLink) (x : L.TLink) :
    L.Fraction (a * x.num) (a.src * x.src) (a.tgt * x.tgt)
      (fun i => (a.src i).id * x.p i) (a.tgt.id * x.q)
  mul_right (x : L.TLink) (a : L.BLink) :
    L.Fraction (x.num * a) (x.src * a.src) (x.tgt * a.tgt)
      (fun i => x.p i * (a.src i).id) (x.q * a.tgt.id)
  sub {x : L.TLink} {F G} (h : x.Cut F G) :
    L.Fraction h.numerator
      (fun i => (x.src i).sub (F i)) (x.tgt.sub G)
      (fun i => (x.p i).subMap ((x.p i).comap (F i)) (F i))
      (x.q.subMap (x.q.comap G) G)
  quot {x : L.TLink} {F G} (h : x.Cut F G) :
    L.Fraction x.num
      (fun i => (x.src i).quot (F i)) (x.tgt.quot G)
      (fun i => (Arr.comp ((x.src i).proj (F i)) (x.p i))) ((Arr.comp (x.tgt.proj G) x.q))
  red {v w} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) :
    L.Fraction a
      (fun i => (v i).red h (a.src i)) (w.red h a.tgt)
      (fun i => (v i).reduce h (a.src i)) (w.reduce h a.tgt)
variable {L} [L.FractionLaws]
namespace TLink

instance : Zero L.TLink := ⟨⟨_, _, _, _, _, FractionLaws.zero⟩⟩

instance : Mul L.TLink :=
  ⟨fun x y => ⟨_, _, _, _, _, FractionLaws.mul x y⟩⟩

def plus (x y : L.TLink) : L.TLink :=
  ⟨_, _, _, _, _, FractionLaws.plus x y⟩

def mulLeft (a : L.BLink) (x : L.TLink) : L.TLink :=
  ⟨_, _, _, _, _, FractionLaws.mul_left a x⟩

def mulRight (x : L.TLink) (a : L.BLink) : L.TLink :=
  ⟨_, _, _, _, _, FractionLaws.mul_right x a⟩

def Cut.sub {x : L.TLink} {F G} (h : x.Cut F G) : L.TLink :=
  ⟨_, _, _, _, _, FractionLaws.sub h⟩

def Cut.quot {x : L.TLink} {F G} (h : x.Cut F G) : L.TLink :=
  ⟨_, _, _, _, _, FractionLaws.quot h⟩

structure Arr (x y : L.TLink) (f : ∀ i, (W i).C.Arr) (g : V.C.Arr) : Prop where
  host : ∀ᶠ i in U, (Arr.On (f i) (x.src i) (y.src i))
  on : (Arr.On g x.tgt y.tgt)
  graph : (x.plus y).Cut (fun i => (f i).graph) g.graph

def arr (x y : L.TLink) (f : ∀ i, (W i).C.Arr) : V.C.Arr :=
  have : Nonempty V.C.Arr := ⟨x.tgt.id⟩
  Classical.epsilon (x.Arr y f)
end TLink
namespace Lines
variable {v : ∀ i, (W i).Place} {w : V.Place}

def red (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) : L.TLink :=
  ⟨_, _, _, _, _, FractionLaws.red p hh a⟩

def shiftT (p : L.Lines v w) (t : ℝ) (x : L.TLink) : L.TLink :=
  x.mulLeft (p.line t)

def win (p : L.Lines v w) {l u : ℝ} (h : l ≤ u) (a : L.BLink) : L.TLink :=
  p.shiftT u (p.red (sub_nonneg.mpr h) a)
end Lines

variable (L) in
structure Specializes (v : ∀ i, (W i).Place) (w : V.Place) : Prop extends L.Lines v w where
  left : ∀ᶠ i in U, (v i).Extended
  right : w.Extended
  spec {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) {X Y} (hX : a.g.Cut X Y) :
    (toLines.red hh a).Cut
      (fun i => (v i).spec h (a.src i) (X i)) (w.spec h a.tgt Y)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end
end

-- C03.Limit.Defs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (L : Ultra U W V)

class BundleLaws : Prop where
  d (a : L.BLink) : Tendsto (fun i => (W i).d (a.src i)) U (𝓝 (V.d a.tgt))
  slope (a : L.BLink) : Tendsto (fun i => (W i).slope (a.src i)) U (𝓝 (V.slope a.tgt))
  recover_iff {a : L.BLink} {X Y} :
    a.Recover X Y ↔
      a.g.Cut X Y ∧ (∀ᶠ i in U, (W i).Reg (a.src i) (X i)) ∧
        Adm U W (fun i => (W i).pre (a.src i) (X i)) ∧
        Adm U W (fun i => (W i).post (a.src i) (X i))
  arr (a b : L.BLink) {f : ∀ i, (W i).C.Arr} :
    (∀ᶠ i in U, (Arr.On (f i) (a.src i) (b.src i))) → a.Arr b f (a.arr b f)
  short {a b c : L.BLink} {f g f' g'} :
    a.Arr b f f' → b.Arr c g g' →
    (∀ᶠ i in U, ShortExact (f i) (g i)) → ShortExact f' g'
  unique {A A' l B B'} :
    L.Pass A l B → L.Pass A' l B' → (∀ᶠ i in U, A i = A' i) → B = B'

class CutLaws [L.FractionLaws] : Prop where
  total (x : L.TLink) {F : ∀ i, (W i).C.Cut} :
    (∀ᶠ i in U, F i ≤ (x.src i).full) → ∃ G, x.Cut F G
  mono {x : L.TLink} {F F' G G'} :
    x.Cut F G → x.Cut F' G' → (∀ᶠ i in U, F i ≤ F' i) → G ≤ G'
  charge {x : L.TLink} {F G} : x.Cut F G →
    Tendsto (fun i => (W i).charge (F i)) U (𝓝 (V.charge G))
  bot (x : L.TLink) : x.Cut ⊥ ⊥
  full (x : L.TLink) : x.Cut (fun i => (x.src i).full) x.tgt.full
  sup {x : L.TLink} {F F' G G'} :
    x.Cut F G → x.Cut F' G' → x.Cut (F ⊔ F') (G ⊔ G')
  inf {x : L.TLink} {F F' G G'} :
    x.Cut F G → x.Cut F' G' → x.Cut (F ⊓ F') (G ⊓ G')
  box {x y : L.TLink} {F F' G G'} :
    x.Cut F G → y.Cut F' G' →
    (x.plus y).Cut
      (fun i => (x.src i).box (y.src i) (F i) (F' i)) (x.tgt.box y.tgt G G')
  mul {x y : L.TLink} {F F' G G'} :
    x.Cut F G → y.Cut F' G' → (x * y).Cut (F * F') (G * G')
  mul_left (a : L.BLink) {x : L.TLink} {F G} :
    x.Cut F G →
    (x.mulLeft a).Cut (fun i => (a.src i).full * F i) (a.tgt.full * G)
  mul_right (a : L.BLink) {x : L.TLink} {F G} :
    x.Cut F G →
    (x.mulRight a).Cut (fun i => F i * (a.src i).full) (G * a.tgt.full)
  square {x y : L.TLink} {f f' g g'} :
    x.num.Arr y.num f f' →
    (∀ᶠ i in U, ((Arr.On (g i) (x.src i) (y.src i))) ∧ (Arr.comp (g i) (x.p i)) = (Arr.comp (y.p i) (f i))) →
    ((Arr.On g' x.tgt y.tgt)) → (Arr.comp g' x.q) = (Arr.comp y.q f') →
    x.Arr y g g'

class ArrowLaws [L.FractionLaws] : Prop where
  total (x y : L.TLink) {f : ∀ i, (W i).C.Arr} :
    (∀ᶠ i in U, (Arr.On (f i) (x.src i) (y.src i))) → ∃ g, x.Arr y f g
  map {x y : L.TLink} {f g F G} :
    x.Arr y f g → x.Cut F G → y.Cut (fun i => (f i).map (F i)) (g.map G)
  comap {x y : L.TLink} {f g F G} :
    x.Arr y f g → y.Cut F G → x.Cut (fun i => (f i).comap (F i)) (g.comap G)
  plus {x y x' y' : L.TLink} {f g f' g'} :
    x.Arr y f g → x'.Arr y' f' g' →
    (x.plus x').Arr (y.plus y') (fun i => (HasPlus.plus (f i) (f' i))) ((HasPlus.plus g g'))
  comp {x y z : L.TLink} {f g f' g'} :
    y.Arr z g g' → x.Arr y f f' → x.Arr z (fun i => (Arr.comp (g i) (f i))) ((Arr.comp g' f'))
  mul {x y x' y' : L.TLink} {f g f' g'} :
    x.Arr y f g → x'.Arr y' f' g' →
    (x * x').Arr (y * y') (f * f') (g * g')
  mul_left {a b : L.BLink} {x y : L.TLink} {f g f' g'} :
    a.Arr b f g → x.Arr y f' g' →
    (x.mulLeft a).Arr (y.mulLeft b) (f * f') (g * g')
  mul_right {a b : L.BLink} {x y : L.TLink} {f g f' g'} :
    x.Arr y f g → a.Arr b f' g' →
    (x.mulRight a).Arr (y.mulRight b) (f * f') (g * g')
  incl {x : L.TLink} {F G} (h : x.Cut F G) :
    h.sub.Arr x (fun i => (x.src i).incl (F i)) (x.tgt.incl G)
  proj {x : L.TLink} {F G} (h : x.Cut F G) :
    x.Arr h.quot (fun i => (x.src i).proj (F i)) (x.tgt.proj G)

class PlaceLaws [L.FractionLaws] : Prop where
  exists_lines (v : ∀ i, (W i).Place) (r : ℝ) :
    (∀ᶠ i in U, (v i).weight = r) → ∃ w, L.Lines v w
  coprime {v v' w w'} :
    L.Lines v w → L.Lines v' w' →
    (∀ᶠ i in U, (v i).Coprime (v' i)) → w.Coprime w'
  red_surj {v w} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) {G} :
    G ≤ (w.red h a.tgt).full → ∃ F, (p.red hh a).Cut F G
  spec_reg {v w} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) {X Y} :
    a.g.Cut X Y →
    (∀ᶠ i in U, (v i).Dom (a.src i) (X i)) → V.Reg a.tgt Y →
    (p.red hh a).Cut (fun i => (v i).spec h (a.src i) (X i)) (w.spec h a.tgt Y)
  exists_specializes (v : ∀ i, (W i).Place) (r : ℝ) :
    (∀ᶠ i in U, (v i).weight = r) → (∀ᶠ i in U, (v i).Extended) →
    ∃ w, L.Specializes v w
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet
universe u
variable {ι : Type u} [Small.{1} ι] [UPTheory]

structure Limit (U : Ultrafilter ι) (W : ι → Coh) (V : Coh)
    extends Ultra U W V where
  [bundleLaws : toUltra.BundleLaws]
  [fractionLaws : toUltra.FractionLaws]
  [cutLaws : toUltra.CutLaws]
  [arrowLaws : toUltra.ArrowLaws]
  [placeLaws : toUltra.PlaceLaws]
  formComplete : V.FormComplete
  torComplete : V.TorComplete
namespace Limit
instance instbundleLawsPort {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (z : Limit U W V) : z.toUltra.BundleLaws := z.bundleLaws
instance instfractionLawsPort {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (z : Limit U W V) : z.toUltra.FractionLaws := z.fractionLaws
instance instcutLawsPort {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (z : Limit U W V) : z.toUltra.CutLaws := z.cutLaws
instance instarrowLawsPort {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (z : Limit U W V) : z.toUltra.ArrowLaws := z.arrowLaws
instance instplaceLawsPort {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (z : Limit U W V) : z.toUltra.PlaceLaws := z.placeLaws

structure Complete {U : Ultrafilter ι} {W : ι → Coh} {V} (L : Ultra U W V) : Prop where
  [bundleLaws : L.BundleLaws]
  [fractionLaws : L.FractionLaws]
  [cutLaws : L.CutLaws]
  [arrowLaws : L.ArrowLaws]
  [placeLaws : L.PlaceLaws]
  formComplete : V.FormComplete
  torComplete : V.TorComplete

class Theory : Prop where
  complete {ι : Type u} [Small.{1} ι] [UPTheory]
    {U : Ultrafilter ι} [FreeUl U] {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) :
    Complete L
  exists_over {ι : Type u} [Small.{1} ι] [UPTheory]
    (U : Ultrafilter ι) [FreeUl U] (W : ι → Coh) [∀ i, (W i).Core]
    {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
      [G.Tag] [G.Length] [G.Ranked] [G.ProductLength] [G.FreeShape]
    (g : (UP U (fun i => (W i).G)).Map G)
      [g.Total] [g.PP] [g.Sym] [g.IsEquiv] [g.LengthPreserving] :
    ∃ O : Coh.Over G, ∃ _ : O.coh.Core,
      ∃ P, Ultra.PassLaw U W O.coh g P
  exists_limit {ι : Type u} [Small.{1} ι] [UPTheory]
    (U : Ultrafilter ι) [FreeUl U] (W : ι → Coh) [∀ i, (W i).Core] :
    ∃ V : Coh, ∃ _ : V.Core, Nonempty (Limit U W V)

def ofUltra [Theory.{u}] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) : Limit U W V :=
  { Theory.complete L with toUltra := L }
end Limit
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Limit.Tasks.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet
universe u

def FractionTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws],
    L.FractionLaws

def CutTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws] [L.FractionLaws],
    L.CutLaws

def ArrowTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws] [L.FractionLaws] [L.CutLaws],
    L.ArrowLaws

def PlaceTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws] [L.FractionLaws] [L.CutLaws] [L.ArrowLaws],
    L.PlaceLaws

def FormTheory : Prop :=
  ∀ {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws],
    V.FormComplete
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end
