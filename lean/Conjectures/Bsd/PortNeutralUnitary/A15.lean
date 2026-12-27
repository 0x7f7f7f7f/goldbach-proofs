import Conjectures.Bsd.PortNeutralUnitary.A14

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Limit.Diag.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter
universe u
variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} {V Z : Coh}
variable [Z.Strict] [∀ i, (W i).Strict] [V.Strict]
variable (L : Ultra U W V) (F : ∀ i, Z.Strong (W i))

structure DiagLaw (g : Z.G.Map V.G) [g.PP] (l : Z.G.Ob → L.g.UPLink) : Prop where
  src (X) : (l X).src = fun i => (F i).g.ob X
  tgt (X) : (l X).tgt = g.ob X
  arr {X Y f} (hf : (Sheet.Arr.On f X Y)) :
    (l X).Arr (l Y) (fun i => (F i).g.arr f) (g.arr f)
  cut {X A} (h : A ≤ X.full) : (l X).Cut (fun i => (F i).g.cut A) (g.cut A)
  one : l 1 = 1
  mul (X Y) : l (X * Y) = l X * l Y
  plus (X Y) : l ((Sheet.HasPlus.plus X Y)) = (l X).plus (l Y)

structure Diag extends Z.Strong V where
  l : Z.G.Ob → L.g.UPLink
  law : L.DiagLaw F g l
  passes {A} : Z.Bundle A →
    L.Pass (fun i => (F i).c.ob A) (l (Z.η.ob A)) (c.ob A)

abbrev Const (L : Ultra U (fun _ => Z) V) := L.Diag (fun _ => Strong.id Z)
variable {L F}
namespace Diag
variable (D : L.Diag F)

def link (X : Z.G.Ob) : L.g.UPLink where
  src i := (F i).g.ob X
  tgt := D.g.ob X
  fits := D.law.src X ▸ (D.l X).fits
  dom := L.g.dom_all _
  iso := (D.l X).iso
  iso_on := by rw [← D.law.src, ← D.law.tgt]; exact (D.l X).iso_on
  isIso := (D.l X).isIso

@[simp] theorem src_link (X) : (D.link X).src = fun i => (F i).g.ob X := rfl

@[simp] theorem tgt_link (X) : (D.link X).tgt = D.g.ob X := rfl

theorem l_eq_link : D.l = D.link :=
  funext fun X => Sheet.Map.UPLink.ext (D.law.src X) rfl

theorem diagLaw : L.DiagLaw F D.g D.link := D.l_eq_link ▸ D.law

theorem link_arr {X Y f} (hf : (Sheet.Arr.On f X Y)) :
    (D.link X).Arr (D.link Y) (fun i => (F i).g.arr f) (D.g.arr f) :=
  D.diagLaw.arr hf

theorem link_cut {X A} (h : A ≤ X.full) :
    (D.link X).Cut (fun i => (F i).g.cut A) (D.g.cut A) :=
  D.diagLaw.cut h

@[simp] theorem link_one : D.link 1 = 1 := D.diagLaw.one

@[simp] theorem link_mul (X Y) : D.link (X * Y) = D.link X * D.link Y := D.diagLaw.mul ..

@[simp] theorem link_plus (X Y) :
    D.link ((Sheet.HasPlus.plus X Y)) = (D.link X).plus (D.link Y) := D.diagLaw.plus ..

def blink {A} (h : Z.Bundle A) : L.BLink where
  src i := (F i).c.ob A
  tgt := D.c.ob A
  g := D.link (Z.η.ob A)
  pass := D.l_eq_link ▸ D.passes h

@[simp] theorem src_blink {A} (h : Z.Bundle A) : (D.blink h).src = fun i => (F i).c.ob A := rfl

@[simp] theorem tgt_blink {A} (h : Z.Bundle A) : (D.blink h).tgt = D.c.ob A := rfl

@[simp] theorem g_blink {A} (h : Z.Bundle A) : (D.blink h).g = D.link (Z.η.ob A) := rfl

theorem blink_arr {A B f} (ha : Z.Bundle A) (hb : Z.Bundle B) (hf : (Sheet.Arr.On f A B)) :
    (D.blink ha).Arr (D.blink hb) (fun i => (F i).c.arr f) (D.c.arr f) where
  host := .of_forall fun i => (F i).c.arr_on hf
  on := D.c.arr_on hf
  eta := by
    simp only [g_blink, Coh.Map.eta_arr]
    exact D.link_arr (Z.η.arr_on hf)

@[simp] theorem link_zero : D.link 0 = 0 := by
  have hs : (D.link 0).src = (0 : L.g.UPLink).src := funext fun i => (F i).g.ob_zero
  apply Sheet.Map.UPLink.ext_link hs
  rw [Sheet.Map.UPLink.toLink_zero]
  apply Sheet.Map.Link.eq_zero _ D.g.ob_zero
  rw [Sheet.Map.UPLink.src_toLink, hs, Sheet.Map.UPLink.src_zero, UP.ob_zero]

@[simp] theorem blink_zero : D.blink Z.bundle_zero = 0 :=
  BLink.ext (funext fun i => (F i).c.ob_zero) D.c.ob_zero (by simp [Z.η.ob_zero])

@[simp] theorem blink_one : D.blink Z.bundle_one = 1 :=
  BLink.ext (funext fun i => (F i).c.ob_one) D.c.ob_one (by simp [Z.η.ob_one])

theorem blink_plus {A B} (ha : Z.Bundle A) (hb : Z.Bundle B) :
    D.blink (ha.plus hb) = (D.blink ha).plus (D.blink hb) :=
  BLink.ext (funext fun i => (F i).c.ob_plusT ..) (D.c.ob_plusT ..) (by simp [Z.η.ob_plusT])

theorem blink_mul {A B} (ha : Z.Bundle A) (hb : Z.Bundle B) :
    D.blink (ha.mul hb) = D.blink ha * D.blink hb := by
  apply BLink.ext
  · funext i; exact (F i).c.ob_mul ((F i).c.dom_all A) ((F i).c.dom_all B)
  · exact D.c.ob_mul (D.c.dom_all A) (D.c.dom_all B)
  · simp [Z.η.ob_mul (Z.η.dom_all A) (Z.η.dom_all B)]
variable {Z' : Coh} [Z'.Strict]

def precomp (H : Z'.Strong Z) : L.Diag (fun i => (F i).comp H) where
  toStrong := D.toStrong.comp H
  l X := D.link (H.g.ob X)
  law := {
    src _ := rfl
    tgt _ := rfl
    arr hf := D.link_arr (H.g.arr_on hf)
    cut {X A} h := D.link_cut (show H.g.cut A ≤ (H.g.ob X).full from by
      rw [← H.g.cut_full (H.g.dom_all _)]
      exact H.g.cut_mono h)
    one := by rw [H.g.ob_one, D.link_one]
    mul X Y := by rw [H.g.ob_mul (H.g.dom_all X) (H.g.dom_all Y), D.link_mul]
    plus X Y := by rw [H.g.ob_plusT, D.link_plus] }
  passes {A} h := by
    rw [← H.eta_ob]
    exact (D.blink (H.bundle h)).pass

theorem precomp_toStrong (H : Z'.Strong Z) :
    (D.precomp H).toStrong = D.toStrong.comp H := rfl

theorem precomp_link (H : Z'.Strong Z) (X) :
    (D.precomp H).link X = D.link (H.g.ob X) := rfl

theorem precomp_blink (H : Z'.Strong Z) {A} (h : Z'.Bundle A) :
    (D.precomp H).blink h = D.blink (H.bundle h) :=
  BLink.ext rfl rfl (by simp only [g_blink, D.precomp_link, H.eta_ob])
end Diag
namespace Const
variable {L : Ultra U (fun _ => Z) V} (D : L.Const)

theorem const_arr {X Y f} (hf : (Sheet.Arr.On f X Y)) :
    (D.link X).Arr (D.link Y) (fun _ => f) (D.g.arr f) := D.link_arr hf

theorem const_cut {X A} (h : A ≤ X.full) :
    (D.link X).Cut (fun _ => A) (D.g.cut A) := D.link_cut h

theorem const_blink {A B f} (ha : Z.Bundle A) (hb : Z.Bundle B) (hf : (Sheet.Arr.On f A B)) :
    (D.blink ha).Arr (D.blink hb) (fun _ => f) (D.c.arr f) := D.blink_arr ha hb hf
end Const
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Limit
open Sheet
universe u

class DiagTheory : Prop where
  nonempty {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} {V Z : Coh} [∀ i, (W i).Core] [V.Core] [Z.Core]
    (L : Limit U W V) (F : ∀ i, Z.Strong (W i)) :
    Nonempty (L.Diag F)
  givenH {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} {V Z : Coh} [∀ i, (W i).Core] [V.Core] [Z.Core]
    (L : Limit U W V) {F : ∀ i, Z.Strong (W i)}
    {g : Z.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict] {l} :
    L.DiagLaw F g l → ∃ D : L.Diag F, D.Over g ∧ D.link = l
variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} {V Z : Coh} [∀ i, (W i).Core] [V.Core] [Z.Core] [DiagTheory.{u}]

def diag (L : Limit U W V) (F : ∀ i, Z.Strong (W i)) : L.Diag F :=
  (DiagTheory.nonempty L F).some

def const (L : Limit U (fun _ => Z) V) : L.Const :=
  L.diag _
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Limit
end
end
end

-- Cat.Maps.Trans.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Map.Trans
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.Trans
open Ob Arr
variable {C D E : Sheet}
variable {F G H : C.Map D} {η : F.Trans G} {θ : G.Trans H}
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}
section
variable (η : F.Trans G)

theorem ext {α β : F.Trans G} (h : ∀ X, α.app X = β.app X) : α = β := by
  have := funext h
  cases α; cases β; congr

@[simp] theorem src_app (X) : (η.app X).src = F.ob X := (η.on X).src

@[simp] theorem tgt_app (X) : (η.app X).tgt = G.ob X := (η.on X).tgt

theorem natural (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (Sheet.Arr.comp (G.arr f) (η.app f.src)) = (Sheet.Arr.comp (η.app f.tgt) (F.arr f)) := η.natural' f d e

theorem natural_on (h : (Sheet.Arr.On f X Y)) (d : F.Dom X) (e : F.Dom Y) :
    (Sheet.Arr.comp (G.arr f) (η.app X)) = (Sheet.Arr.comp (η.app Y) (F.arr f)) := by
  (focus (rewrite [← h.src, ← h.tgt, natural]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp h).left) d; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp h).right) e; try with_reducible rfl))

theorem natural_src (h : f.src = X) (d : F.Dom X) (e : F.Dom f.tgt) :
    (Sheet.Arr.comp (G.arr f) (η.app X)) = (Sheet.Arr.comp (η.app f.tgt) (F.arr f)) := by subst X; (focus (rewrite [natural]; rotate_left; exact d; exact e; try with_reducible rfl))

theorem natural_tgt (h : f.tgt = Y) (d : F.Dom f.src) (e : F.Dom Y) :
    (Sheet.Arr.comp (G.arr f) (η.app f.src)) = (Sheet.Arr.comp (η.app Y) (F.arr f)) := by subst Y; (focus (rewrite [natural]; rotate_left; exact d; exact e; try with_reducible rfl))

theorem addator_app (d : F.Dom X) (e : F.Dom Y) :
    (Sheet.Arr.comp (G.addator X Y) (η.app ((Sheet.HasPlus.plus X Y)))) =
      (Sheet.Arr.comp (((Sheet.HasPlus.plus (η.app X) (η.app Y)))) (F.addator X Y)) := by
  apply tgt_plus_ext (X := G.ob X) (Y := G.ob Y) (by exact Eq.trans (tgt_comp (addator G X Y) (η.app (HasPlus.plus X Y))) (tgt_addator G X Y)) (by exact Eq.trans (tgt_comp (HasPlus.plus (η.app X) (η.app Y)) (addator F X Y)) (Eq.trans (tgt_plusP (η.app X) (η.app Y)) (Eq.trans (congrArg (fun x => HasPlus.plus x (η.app Y).tgt) (tgt_app η X)) (congrArg (fun x => HasPlus.plus (G.ob X) x) (tgt_app η Y)))))
  · (focus (rewrite [← comp_assoc, fst_addator, η.natural_on (by exact on_iff.mpr ⟨src_fstP X Y, tgt_fst X Y⟩ : (Sheet.Arr.On (X.fst Y) _ X)),
      ← comp_assoc ((G.ob X).fst _), fst_plusP, comp_assoc, src_app, src_app, fst_addator]; rotate_left; exact tgt_app η X; exact tgt_app η Y; exact F.dom_plus d e; exact d; try with_reducible rfl))
  · (focus (rewrite [← comp_assoc, snd_addator, η.natural_on (by exact on_iff.mpr ⟨src_sndP X Y, tgt_snd X Y⟩ : (Sheet.Arr.On (X.snd Y) _ Y)),
      ← comp_assoc ((G.ob X).snd _), snd_plusP, comp_assoc, src_app, src_app, snd_addator]; rotate_left; exact tgt_app η X; exact tgt_app η Y; exact F.dom_plus d e; exact e; try with_reducible rfl))

def IsId : Prop := ∀ X, F.Dom X → η.app X = (F.ob X).id

def Respects [F.PP] [G.PP] : Prop :=
  ∀ X, F.Dom X → ∀ U, U ≤ X.full → (η.app X).map (F.cut U) = G.cut U
end

theorem IsIso.iso_app (h : η.IsIso) (d : F.Dom X) : (η.app X).Iso := h X d
section
variable [F.PP] [G.PP]

theorem Pres.map_cut_le (h : η.Pres) (d : F.Dom X) (u : U ≤ X.full) :
    (η.app X).map (F.cut U) ≤ G.cut U := h X d U u

theorem Respects.map_cut (h : η.Respects) (d : F.Dom X) (u : U ≤ X.full) :
    (η.app X).map (F.cut U) = G.cut U := h X d U u

theorem Respects.pres (h : η.Respects) : η.Pres := fun X d U u => (h X d U u).le
variable [C.Reg] [F.ClosedSub]

theorem pres (η : F.Trans G) : η.Pres := by
  intro X d U u
  have e := η.dom d
  have k := η.dom (F.dom_sub d U)
  (focus (rewrite [← im_incl u, cut_im, cut_im, ← im_comp, ← natural_tgt]; rotate_left; exact tgt_incl X U; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U); exact d; exact Eq.mpr (congrArg (fun x => G.1 x) (src_incl X U)) k; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_incl X U)) e; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d; try with_reducible rfl))
  exact im_comp_le_im ..

theorem respects (epi : ∀ X, F.Dom X → (η.app X).Epi) : η.Respects := by
  intro X d U u
  have e := η.dom d
  have k := η.dom (F.dom_sub d U)
  (focus (rewrite [← im_incl u, cut_im, cut_im, ← im_comp, ← natural_tgt, (epi _ _).im_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_app η (X.incl U).src) (congrArg (fun x => G.5 x) (src_incl X U))) (Eq.symm (Eq.trans (G.src_arr (X.incl U)) (congrArg (fun x => G.5 x) (src_incl X U)))); exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U); exact tgt_incl X U; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U); exact d; exact Eq.mpr (congrArg (fun x => G.1 x) (src_incl X U)) k; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_incl X U)) e; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d; try with_reducible rfl))

theorem IsIso.respects (h : η.IsIso) : η.Respects :=
  Trans.respects (fun X d => (h X d).epi)
end
section
variable [C.Tensor] [D.Tensor] [F.Sym] [G.Sym] [F.StrictMul] [G.StrictMul]

theorem Monoidal.app_one (h : η.Monoidal) : η.app 1 = 1 := by
  have := h.unit
  rwa [unit_eq_one, unit_eq_one, ← id_one, id_comp (by exact Eq.trans (tgt_app η 1) (ob_one G)), id_one] at this

theorem Monoidal.app_mul (h : η.Monoidal) (d : F.Dom X) (e : F.Dom Y) :
    η.app (X * Y) = η.app X * η.app Y := by
  have k := h.split X Y d e
  have := η.dom d
  have := η.dom e
  (focus (rewrite [split_id, split_id, id_comp, comp_id] at k; rotate_left; exact Eq.trans (src_mul (η.app X) (η.app Y)) (Eq.trans (congrArg (fun x => x * (η.app Y).src) (src_app η X)) (congrArg (fun x => F.ob X * x) (src_app η Y))); (expose_names; exact Eq.trans (tgt_app η (X * Y)) (ob_mul G this_1 this)); exact d; exact e; (expose_names; exact this_1); exact this; try with_reducible rfl))
  exact k

theorem monoidal_of_strict (one : η.app 1 = 1)
    (mul : ∀ X Y, F.Dom X → F.Dom Y → η.app (X * Y) = η.app X * η.app Y) :
    η.Monoidal where
  unit := by (focus (rewrite [unit_eq_one, unit_eq_one, one, ← id_one, id_comp]; rotate_left; exact tgt_id 1; try with_reducible rfl))
  split X Y d e := by
    have := η.dom d
    have := η.dom e
    (focus (rewrite [split_id, split_id, id_comp, comp_id, mul]; rotate_left; exact d; exact e; exact Eq.trans (src_mul (η.app X) (η.app Y)) (Eq.trans (congrArg (fun x => x * (η.app Y).src) (src_app η X)) (congrArg (fun x => F.ob X * x) (src_app η Y))); (expose_names; exact Eq.trans (tgt_app η (X * Y)) (ob_mul G this_1 this)); exact d; exact e; (expose_names; exact this_1); exact this; try with_reducible rfl))
end
namespace IsId

theorem app (h : η.IsId) (d : F.Dom X) : η.app X = (F.ob X).id := h X d

theorem ob (h : η.IsId) (d : F.Dom X) : F.ob X = G.ob X := by
  rw [← tgt_app η, h.app d, tgt_id]

theorem app' (h : η.IsId) (d : F.Dom X) : η.app X = (G.ob X).id := by
  rw [h.app d, h.ob d]

theorem isIso (h : η.IsId) : η.IsIso := fun X d => by rw [h.app d]; exact iso_id (F.ob X)

theorem arr (h : η.IsId) (d : F.Dom f.src) (e : F.Dom f.tgt) : F.arr f = G.arr f := by
  have w := η.natural d e
  (focus (rewrite [h.app' d, h.app e, comp_id, id_comp] at w; rotate_left; exact F.tgt_arr f; exact G.src_arr f; try with_reducible rfl))
  exact w.symm
section
variable [F.PP] [G.PP]

theorem respects (h : η.IsId)
    (cut : ∀ X, F.Dom X → ∀ U, U ≤ X.full → F.cut U = G.cut U) : η.Respects :=
  fun X d U u => by (focus (rewrite [h.app, Ob.map_id, inf_eq_left.mpr, cut X]; rotate_left; exact d; exact u; exact cut_le_full F d u; exact d; try with_reducible rfl))

theorem cut (h : η.IsId) (r : η.Respects) (d : F.Dom X) (u : U ≤ X.full) :
    F.cut U = G.cut U := by
  (focus (rewrite [← r.map_cut d u, h.app, Ob.map_id, inf_eq_left.mpr]; rotate_left; exact cut_le_full F d u; exact d; try with_reducible rfl))
end
section
variable [C.Tensor] [D.Tensor] [F.Sym] [G.Sym]

theorem monoidal (h : η.IsId) (unit : F.unit = G.unit)
    (split : ∀ X Y, F.Dom X → F.Dom Y → F.split X Y = G.split X Y) : η.Monoidal where
  unit := by (focus (rewrite [h.app', comp_id, unit]; rotate_left; exact src_unit G; exact dom_one F; try with_reducible rfl))
  split _ _ _ _ := by (focus (rewrite [h.app', h.app, h.app, comp_id, ← Ob.id_mul, id_comp, split]; rotate_left; (expose_names; exact h_1); (expose_names; exact h_2); (expose_names; exact tgt_split F x x_1); (expose_names; exact src_split G x x_1); (expose_names; exact h_2); (expose_names; exact h_1); (expose_names; exact dom_mul F h_1 h_2); try with_reducible rfl))

theorem monoidal_strict [F.StrictMul] [G.StrictMul] (h : η.IsId) : η.Monoidal :=
  monoidal_of_strict (by (focus (rewrite [h.app, ob_one, id_one]; rotate_left; exact dom_one F; try with_reducible rfl)))
    (by intros; (focus (rewrite [h.app, h.app, h.app, ob_mul, Ob.id_mul]; rotate_left; (expose_names; exact h_1); (expose_names; exact h_2); (expose_names; exact h_2); (expose_names; exact h_1); (expose_names; exact dom_mul F h_1 h_2); try with_reducible rfl)))

theorem unit (h : η.IsId) (m : η.Monoidal) : F.unit = G.unit := by
  (focus (rewrite [← m.unit, h.app', comp_id]; rotate_left; exact src_unit G; exact dom_one F; try with_reducible rfl))

theorem split (h : η.IsId) (m : η.Monoidal) (d : F.Dom X) (e : F.Dom Y) :
    F.split X Y = G.split X Y := by
  have k := m.split X Y d e
  (focus (rewrite [h.app', h.app, h.app, comp_id, ← Ob.id_mul, id_comp] at k; rotate_left; exact tgt_split F X Y; exact src_split G X Y; exact e; exact d; exact dom_mul F d e; try with_reducible rfl))
  exact k.symm
end
end IsId

def refl (F : C.Map D) : F.Trans F where
  dom := id
  app X := (F.ob X).id
  on _ := by (expose_names; exact on_iff.mpr ⟨src_id (F.ob x), tgt_id (F.ob x)⟩)
  natural' _ _ _ := by (focus (rewrite [comp_id, id_comp]; rotate_left; (expose_names; exact F.tgt_arr x); (expose_names; exact F.src_arr x); try with_reducible rfl))
section
variable (F : C.Map D)

@[simp] theorem refl_app (X) : (refl F).app X = (F.ob X).id := rfl

theorem isId_refl : (refl F).IsId := fun _ _ => rfl

theorem respects_refl [F.PP] : (refl F).Respects :=
  (isId_refl F).respects (by intros; rfl)

theorem monoidal_refl [C.Tensor] [D.Tensor] [F.Sym] : (refl F).Monoidal :=
  (isId_refl F).monoidal rfl (by intros; rfl)
end
open Classical in
def ofApp (dom : ∀ X, F.Dom X → G.Dom X)
    (app : C.Ob → D.Arr) (on : ∀ X, F.Dom X → (Sheet.Arr.On (app X) (F.ob X) (G.ob X)))
    (nat : ∀ f : C.Arr, F.Dom f.src → F.Dom f.tgt →
      (Sheet.Arr.comp (G.arr f) (app f.src)) = (Sheet.Arr.comp (app f.tgt) (F.arr f))) : F.Trans G where
  dom := dom _
  app X := if F.Dom X then app X else (F.ob X).zero (G.ob X)
  on X := by split; exact on X ‹_›; exact on_iff.mpr ⟨src_zero (F.ob X) (G.ob X), tgt_zero (F.ob X) (G.ob X)⟩
  natural' f d e := by rw [ite_eq_left d, ite_eq_left e, nat f d e]

theorem ofApp_app (dom app on nat) (d : F.Dom X) :
    (ofApp (F := F) (G := G) dom app on nat).app X = app X := by simp [ofApp, d]
section
variable (dom : ∀ X, F.Dom X → G.Dom X)
variable (ob : ∀ X, F.Dom X → F.ob X = G.ob X)
variable (arr : ∀ f : C.Arr, F.Dom f.src → F.Dom f.tgt → F.arr f = G.arr f)

def ofEq : F.Trans G :=
  ofApp dom (fun X => (F.ob X).id) (by intro X d; rw [ob X d]; exact on_iff.mpr ⟨src_id (G.ob X), tgt_id (G.ob X)⟩)
    (fun f d e => by (focus (rewrite [ob _ d, comp_id, id_comp, arr]; rotate_left; exact d; exact e; exact Eq.trans (Eq.trans (F.tgt_arr f) (ob f.tgt e)) (Eq.symm (ob f.tgt e)); exact G.src_arr f; try with_reducible rfl)))

theorem isId_ofEq : (ofEq dom ob arr).IsId := by
  intro X d
  rw [ofEq, ofApp_app _ _ _ _ d]
end

def comp (θ : G.Trans H) (η : F.Trans G) : F.Trans H where
  dom d := θ.dom (η.dom d)
  app X := (Sheet.Arr.comp (θ.app X) (η.app X))
  on _ := by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp (θ.app x) (η.app x)) (src_app η x), Eq.trans (tgt_comp (θ.app x) (η.app x)) (tgt_app θ x)⟩)
  natural' f d e := by
    rw [← comp_assoc, θ.natural (η.dom d) (η.dom e), comp_assoc, η.natural d e, comp_assoc]

@[simp] theorem comp_app (θ : G.Trans H) (η : F.Trans G) (X) :
    (θ.comp η).app X = (Sheet.Arr.comp (θ.app X) (η.app X)) := rfl

theorem IsId.comp (t : θ.IsId) (h : η.IsId) : (θ.comp η).IsId := by
  intro X d
  (focus (rewrite [comp_app, t.app (η.dom d), id_comp, h.app]; rotate_left; exact d; exact tgt_app η X; try with_reducible rfl))

theorem IsIso.comp (t : θ.IsIso) (h : η.IsIso) : (θ.comp η).IsIso := by
  intro X d
  rw [comp_app]
  exact (t X (η.dom d)).comp (h X d) (by exact Eq.trans (tgt_app η X) (Eq.symm (src_app θ X)))
section
variable [F.PP] [G.PP] [H.PP]

theorem Respects.comp (t : θ.Respects) (h : η.Respects) : (θ.comp η).Respects := by
  intro X d U u
  (focus (rewrite [comp_app, map_comp, h.map_cut, t.map_cut (η.dom d)]; rotate_left; exact u; exact d; exact u; try with_reducible rfl))

theorem Pres.comp (t : θ.Pres) (h : η.Pres) : (θ.comp η).Pres := by
  intro X d U u
  rw [comp_app, map_comp]
  exact ((θ.app X).map_mono (h X d U u)).trans (t X (η.dom d) U u)
end

theorem Monoidal.comp [C.Tensor] [D.Tensor] [F.Sym] [G.Sym] [H.Sym]
    (t : θ.Monoidal) (h : η.Monoidal) : (θ.comp η).Monoidal where
  unit := by rw [comp_app, ← comp_assoc, t.unit, h.unit]
  split X Y d e := by
    (focus (rewrite [comp_app, ← comp_assoc, t.split X Y (η.dom d) (η.dom e),
      comp_assoc, h.split, comp_app, comp_app, comp_mul_comp,
      comp_assoc (θ.app X * θ.app Y) (η.app X * η.app Y)]; rotate_left; exact Eq.trans (tgt_app η X) (Eq.symm (src_app θ X)); exact Eq.trans (tgt_app η Y) (Eq.symm (src_app θ Y)); exact d; exact e; try with_reducible rfl))
section
variable (i : η.IsIso) (dom : ∀ X, G.Dom X → F.Dom X)

def inv (η : F.Trans G) (i : η.IsIso) (dom : ∀ X, G.Dom X → F.Dom X) : G.Trans F where
  dom := dom _
  app X := (η.app X).inv
  on _ := by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_inv (η.app x)) (tgt_app η x), Eq.trans (tgt_inv (η.app x)) (src_app η x)⟩)
  natural' f d e := by
    have := dom _ d
    have := dom _ e
    apply (i.iso_app (dom _ e)).mono.cancel (by exact Eq.trans (Eq.trans (tgt_comp (F.arr f) (η.app f.src).inv) (F.tgt_arr f)) (Eq.symm (src_app η f.tgt))) (by exact Eq.trans (Eq.trans (tgt_comp (η.app f.tgt).inv (G.arr f)) (Eq.trans (tgt_inv (η.app f.tgt)) (src_app η f.tgt))) (Eq.symm (src_app η f.tgt)))
    (focus (rewrite [← comp_assoc, ← η.natural, comp_assoc, Iso.comp_inv, comp_id,
      ← comp_assoc, Iso.comp_inv, id_comp]; rotate_left; exact Eq.trans (G.tgt_arr f) (Eq.symm (tgt_app η f.tgt)); exact IsIso.iso_app i this; exact Eq.trans (G.src_arr f) (Eq.symm (tgt_app η f.src)); (expose_names; exact IsIso.iso_app i this_1); (expose_names; exact this_1); exact this; try with_reducible rfl))

@[simp] theorem inv_app (X) : (η.inv i dom).app X = (η.app X).inv := rfl

theorem isIso_inv : (η.inv i dom).IsIso :=
  fun X d => (i X (dom X d)).inv

theorem Respects.inv [F.PP] [G.PP] (r : η.Respects) :
    (η.inv i dom).Respects := by
  intro X d U u
  have := dom _ d
  (focus (rewrite [← r.map_cut this, inv_app, ← map_comp, Iso.inv_comp,
    Ob.map_id, inf_eq_left.mpr]; rotate_left; exact Eq.mpr (congrArg (fun x => F.cut U ≤ x.full) (src_app η X)) (cut_le_full F this u); exact IsIso.iso_app i this; exact u; try with_reducible rfl))

theorem Monoidal.inv [C.Tensor] [D.Tensor] [F.Sym] [G.Sym] (m : η.Monoidal) :
    (η.inv i dom).Monoidal where
  unit := by (focus (rewrite [inv_app, ← m.unit, comp_assoc, Iso.comp_inv, comp_id]; rotate_left; exact Eq.trans (src_unit G) (Eq.symm (tgt_app η 1)); exact IsIso.iso_app i (dom 1 (dom_one G)); try with_reducible rfl))
  split X Y d e := by
    have := dom _ d
    have := dom _ e
    rw [inv_app, inv_app, inv_app]
    apply (i (X * Y) (by exact dom (X * Y) (dom_mul G d e))).epi.cancel (by exact Eq.trans (tgt_app η (X * Y)) (Eq.symm (Eq.trans (src_comp (F.split X Y) (η.app (X * Y)).inv) (Eq.trans (src_inv (η.app (X * Y))) (tgt_app η (X * Y)))))) (by exact Eq.trans (tgt_app η (X * Y)) (Eq.symm (Eq.trans (src_comp ((η.app X).inv * (η.app Y).inv) (G.split X Y)) (src_split G X Y))))
    (focus (rewrite [comp_assoc, Iso.inv_comp, comp_id, comp_assoc, m.split,
      ← comp_assoc, ← comp_mul_comp, Iso.inv_comp, Iso.inv_comp,
      ← Ob.id_mul, id_comp]; rotate_left; exact Eq.trans (tgt_split F X Y) (Eq.symm (Eq.trans (congrArg (fun x => x * (η.app Y).src) (src_app η X)) (congrArg (fun x => F.ob X * x) (src_app η Y)))); exact IsIso.iso_app i this; (expose_names; exact IsIso.iso_app i this_1); exact Eq.trans (tgt_app η X) (Eq.symm (Eq.trans (src_inv (η.app X)) (tgt_app η X))); exact Eq.trans (tgt_app η Y) (Eq.symm (Eq.trans (src_inv (η.app Y)) (tgt_app η Y))); (expose_names; exact this_1); exact this; exact Eq.trans (src_split F X Y) (Eq.symm (src_app η (X * Y))); exact IsIso.iso_app i (dom (X * Y) (dom_mul G d e)); try with_reducible rfl))
end
section
variable (K : E.Map C)

def pre (η : F.Trans G) (K : E.Map C) : (F.comp K).Trans (G.comp K) where
  dom d := ⟨d.1, η.dom d.2⟩
  app X := η.app (K.ob X)
  on X := η.on _
  natural' f d e := η.natural_on (by exact on_iff.mpr ⟨K.src_arr f, K.tgt_arr f⟩) d.2 e.2

@[simp] theorem pre_app (η : F.Trans G) (K : E.Map C) (X) :
    (η.pre K).app X = η.app (K.ob X) := rfl

theorem IsId.pre (h : η.IsId) : (η.pre K).IsId :=
  fun _ d => h _ d.2

theorem IsIso.pre (h : η.IsIso) : (η.pre K).IsIso :=
  fun _ d => h _ d.2
section
variable [F.PP] [G.PP] [K.PP]

theorem Respects.pre (h : η.Respects) : (η.pre K).Respects :=
  fun _ d _ _ => h _ d.2 _ (by (expose_names; exact cut_le_full K ((comp_dom F K x).mp d).left h_1))

theorem Pres.pre (h : η.Pres) : (η.pre K).Pres :=
  fun _ d _ _ => h _ d.2 _ (by (expose_names; exact cut_le_full K ((comp_dom F K x).mp d).left h_1))
end

theorem Monoidal.pre [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] [K.Sym]
    (m : η.Monoidal) : (η.pre K).Monoidal where
  unit := by
    have := (F.comp K).dom_one
    (focus (rewrite [pre_app, comp_unit, comp_unit, comp_assoc, η.natural_on K.unit_on,
      ← comp_assoc, m.unit]; rotate_left; exact ((comp_dom F K 1).mp this).right; exact dom_one F; try with_reducible rfl))
  split X Y d e := by
    have := (F.comp K).dom_mul d e
    (focus (rewrite [pre_app, comp_split, comp_assoc, η.natural_on (K.split_on X Y),
      ← comp_assoc, m.split, comp_assoc, pre_app, pre_app, comp_split]; rotate_left; exact ((comp_dom F K X).mp d).right; exact ((comp_dom F K Y).mp e).right; exact ((comp_dom F K (X * Y)).mp this).right; exact dom_mul F ((comp_dom F K X).mp d).right ((comp_dom F K Y).mp e).right; try with_reducible rfl))
end

def post (η : F.Trans G) (K : D.Map E)
    (w : ∀ X, (K.comp F).Dom X → K.Dom (G.ob X)) :
    (K.comp F).Trans (K.comp G) where
  dom d := ⟨η.dom d.1, w _ d⟩
  app X := K.arr (η.app X)
  on _ := by (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (K.src_arr (η.app x)) (congrArg (fun x => K.5 x) (src_app η x))) (Eq.symm (comp_ob K F x)), Eq.trans (Eq.trans (K.tgt_arr (η.app x)) (congrArg (fun x => K.5 x) (tgt_app η x))) (Eq.symm (comp_ob K G x))⟩)
  natural' f d e := by
    have := w _ d
    have := w _ e
    (focus (rewrite [comp_arr, ← K.arr_comp, η.natural, K.arr_comp, comp_arr]; rotate_left; exact Eq.trans (F.tgt_arr f) (Eq.symm (src_app η f.tgt)); exact Eq.mpr (congrArg (fun x => K.1 x) (F.src_arr f)) ((comp_dom K F f.src).mp d).right; exact Eq.mpr (congrArg (fun x => K.1 x) (F.tgt_arr f)) ((comp_dom K F f.tgt).mp e).right; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_app η f.tgt)) this; exact ((comp_dom K F f.src).mp d).left; exact ((comp_dom K F f.tgt).mp e).left; exact Eq.trans (tgt_app η f.src) (Eq.symm (G.src_arr f)); exact Eq.mpr (congrArg (fun x => K.1 x) (src_app η f.src)) ((comp_dom K F f.src).mp d).right; (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_app η f.src)) this_1); exact Eq.mpr (congrArg (fun x => K.1 x) (G.tgt_arr f)) this; try with_reducible rfl))

@[simp] theorem post_app (η : F.Trans G) (K : D.Map E) (w) (X) :
    (η.post K w).app X = K.arr (η.app X) := rfl
section
variable (K : D.Map E)

theorem IsIso.postDom (i : η.IsIso) :
    ∀ X, (K.comp F).Dom X → K.Dom (G.ob X) := by
  intro X d
  rw [← η.tgt_app]
  exact K.dom_iso (by exact iso_app i ((comp_dom K F X).mp d).left) (by exact Eq.mpr (congrArg (fun x => K.1 x) (src_app η X)) ((comp_dom K F X).mp d).right)
variable (w : ∀ X, (K.comp F).Dom X → K.Dom (G.ob X))

theorem IsId.post (h : η.IsId) : (η.post K w).IsId := by
  intro X d
  (focus (rewrite [post_app, h.app, arr_id, comp_ob]; rotate_left; exact ((comp_dom K F X).mp d).right; exact ((comp_dom K F X).mp d).left; try with_reducible rfl))

theorem IsIso.post (h : η.IsIso) : (η.post K w).IsIso := by
  intro X d
  rw [post_app]
  exact iso_arr K (iso_app h ((comp_dom K F X).mp d).left) (Eq.mpr (congrArg (fun x => K.1 x) (src_app η X)) ((comp_dom K F X).mp d).right)
section
variable [F.PP] [G.PP] [K.PP]

theorem Respects.post (h : η.Respects) : (η.post K w).Respects := by
  intro X d U u
  have := w _ d
  (focus (rewrite [post_app, comp_cut, ← cut_map, h.map_cut, comp_cut]; rotate_left; exact ((comp_dom K F X).mp d).left; exact u; exact Eq.mpr (congrArg (fun x => K.1 x) (src_app η X)) ((comp_dom K F X).mp d).right; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_app η X)) this; exact Eq.mpr (congrArg (fun x => F.cut U ≤ x.full) (src_app η X)) (cut_le_full F ((comp_dom K F X).mp d).left u); try with_reducible rfl))

theorem Pres.post (h : η.Pres) : (η.post K w).Pres := by
  intro X d U u
  have := w _ d
  (focus (rewrite [post_app, comp_cut, ← cut_map, comp_cut]; rotate_left; exact Eq.mpr (congrArg (fun x => K.1 x) (src_app η X)) ((comp_dom K F X).mp d).right; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_app η X)) this; exact Eq.mpr (congrArg (fun x => F.cut U ≤ x.full) (src_app η X)) (cut_le_full F ((comp_dom K F X).mp d).left u); try with_reducible rfl))
  exact K.cut_mono (h _ d.1 _ u)
end

theorem Monoidal.post [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] [K.Sym]
    (m : η.Monoidal) : (η.post K w).Monoidal where
  unit := by
    have := (K.comp F).dom_one
    have := w _ this
    (focus (rewrite [post_app, comp_unit, comp_unit, comp_assoc, ← K.arr_comp, m.unit]; rotate_left; exact Eq.trans (tgt_app η 1) (Eq.symm (src_unit G)); (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (src_app η 1)) ((comp_dom K F 1).mp this_1).right); exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_app η 1)) this; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_unit G)) (dom_one K); try with_reducible rfl))
  split X Y d e := by
    have := (K.comp F).dom_mul d e
    have := w _ this
    have := w _ d
    have := w _ e
    (focus (rewrite [post_app, comp_split, comp_assoc, ← K.arr_comp, m.split,
      K.arr_comp, ← comp_assoc, ← K.split_nat_on (η.on X) (η.on Y),
      comp_assoc, post_app, post_app, comp_split]; rotate_left; exact ((comp_dom K F X).mp d).right; (expose_names; exact this_3); exact ((comp_dom K F Y).mp e).right; exact this; exact Eq.trans (tgt_split F X Y) (Eq.symm (Eq.trans (src_mul (η.app X) (η.app Y)) (Eq.trans (congrArg (fun x => x * (η.app Y).src) (src_app η X)) (congrArg (fun x => F.ob X * x) (src_app η Y))))); (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (src_split F X Y)) ((comp_dom K F (X * Y)).mp this_1).right); exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_split F X Y)) (dom_mul K ((comp_dom K F X).mp d).right ((comp_dom K F Y).mp e).right); (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (Eq.trans (tgt_mul (η.app X) (η.app Y)) (Eq.trans (congrArg (fun x => x * (η.app Y).tgt) (tgt_app η X)) (congrArg (fun x => G.ob X * x) (tgt_app η Y))))) (dom_mul K this_3 this)); exact ((comp_dom K F X).mp d).left; exact ((comp_dom K F Y).mp e).left; exact Eq.trans (tgt_app η (X * Y)) (Eq.symm (src_split G X Y)); (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (src_app η (X * Y))) ((comp_dom K F (X * Y)).mp this_1).right); (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_app η (X * Y))) this_2); (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_split G X Y)) (dom_mul K this_3 this)); try with_reducible rfl))
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.Trans
end
end
end

-- Cat.Maps.TransLink.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Map.Trans
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.Trans
open Ob Arr
variable {C D : Sheet} {F G H : C.Map D}
variable {η : F.Trans G} {θ : G.Trans H}
variable {l l' : F.Link} {m m' : G.Link} {n : H.Link}
variable {f : C.Arr} {U : C.Cut}
section
variable (η : F.Trans G)

def cmp (l : F.Link) (m : G.Link) : D.Arr :=
  (Sheet.Arr.comp m.iso ((Sheet.Arr.comp (η.app l.src) l.iso.inv)))

@[simp] theorem src_cmp (l m) : (η.cmp l m).src = l.tgt := by simp [cmp]

@[simp] theorem tgt_cmp (l m) : (η.cmp l m).tgt = m.tgt := by simp [cmp]

theorem cmp_iso (l m) : (Sheet.Arr.comp (η.cmp l m) l.iso) = (Sheet.Arr.comp m.iso (η.app l.src)) := by
  (focus (rewrite [cmp, comp_assoc, comp_assoc, Iso.inv_comp, comp_id]; rotate_left; exact Eq.trans (src_app η l.src) (Eq.symm (Link.src_iso l)); exact l.isIso; try with_reducible rfl))

theorem cmp_eq {a : D.Arr} (t : a.src = l.tgt)
    (e : (Sheet.Arr.comp a l.iso) = (Sheet.Arr.comp m.iso (η.app l.src))) : η.cmp l m = a := by
  apply l.isIso.epi.cancel (by exact Eq.trans (Link.tgt_iso l) (Eq.symm (src_cmp η l m))) (by exact Eq.trans (Link.tgt_iso l) (Eq.symm t))
  rw [cmp_iso, e]

theorem iso_cmp (h : l.src = m.src) (i : (η.app l.src).Iso) : (η.cmp l m).Iso := by
  rw [cmp]
  exact Iso.comp m.isIso (Iso.comp i (Iso.inv l.isIso) (Eq.trans (Eq.trans (tgt_inv l.iso) (Eq.trans (Link.src_iso l) (congrArg (fun x => F.5 x) h))) (Eq.symm (Eq.trans (src_app η l.src) (congrArg (fun x => F.5 x) h))))) (Eq.trans (Eq.trans (tgt_comp (η.app l.src) l.iso.inv) (Eq.trans (tgt_app η l.src) (congrArg (fun x => G.5 x) h))) (Eq.symm (Link.src_iso m)))

theorem cmp_natural (h : l.src = m.src) (_h' : l'.src = m'.src)
    (t : (Sheet.Arr.On f l.src l'.src)) :
    (Sheet.Arr.comp (m.arr m' f) (η.cmp l m)) = (Sheet.Arr.comp (η.cmp l' m') (l.arr l' f)) := by
  apply l.isIso.epi.cancel (by exact Eq.trans (Link.tgt_iso l) (Eq.symm (Eq.trans (src_comp (Link.arr m m' f) (cmp η l m)) (src_cmp η l m)))) (by exact Eq.trans (Link.tgt_iso l) (Eq.symm (Eq.trans (src_comp (cmp η l' m') (Link.arr l l' f)) (Link.src_arr l l' f))))
  (focus (rewrite [comp_assoc, cmp_iso, ← comp_assoc, Link.arr_iso, comp_assoc,
    η.natural_on t l.dom l'.dom,
    comp_assoc (η.cmp l' m'), Link.arr_iso, ← comp_assoc (η.cmp l' m'),
    cmp_iso, comp_assoc]; rotate_left; exact Eq.trans (Eq.trans (on_iff.mp t).left h) (Eq.symm h); exact Eq.trans (on_iff.mp t).left h; try with_reducible rfl))

theorem cmp_link {X} (d : F.Dom X) : η.cmp (F.link X) (G.link X) = η.app X := by
  have := η.dom d
  apply cmp_eq _ (by exact Eq.trans (src_app η X) (Eq.symm (tgt_link F d)))
  (focus (rewrite [iso_link, comp_id, iso_link, id_comp, src_link]; rotate_left; exact d; exact Eq.trans (tgt_app η (link F X).src) (congrArg (fun x => G.5 x) (src_link F d)); exact this; exact src_app η X; exact d; try with_reducible rfl))

theorem cmp_plus (h : l.src = m.src) (h' : l'.src = m'.src) :
    η.cmp ((Sheet.HasPlus.plus l l')) ((Sheet.HasPlus.plus m m')) = (Sheet.HasPlus.plus (η.cmp l m) (η.cmp l' m')) := by
  have e : ((Sheet.HasPlus.plus l l')).src = ((Sheet.HasPlus.plus m m')).src := by exact Eq.trans (Eq.trans (Link.src_plusP l l') (Eq.trans (congrArg (fun x => HasPlus.plus x l'.src) h) (congrArg (fun x => HasPlus.plus m.src x) h'))) (Eq.symm (Link.src_plusP m m'))
  apply tgt_plus_ext (X := m.tgt) (Y := m'.tgt) (by exact Eq.trans (tgt_cmp η (HasPlus.plus l l') (HasPlus.plus m m')) (Link.tgt_plusP m m')) (by exact Eq.trans (tgt_plusP (cmp η l m) (cmp η l' m')) (Eq.trans (congrArg (fun x => HasPlus.plus x (cmp η l' m').tgt) (tgt_cmp η l m)) (congrArg (fun x => HasPlus.plus m.tgt x) (tgt_cmp η l' m'))))
  · (focus (rewrite [fst_plusP, src_cmp, src_cmp, ← Link.arr_fst m m', cmp_natural _ e h,
      Link.arr_fst_of]; rotate_left; exact Eq.symm h; exact Eq.symm h'; exact on_iff.mpr ⟨Eq.trans (src_fstP m.src m'.src) (Eq.symm (Eq.trans (Link.src_plusP l l') (Eq.trans (congrArg (fun x => HasPlus.plus x l'.src) h) (congrArg (fun x => HasPlus.plus m.src x) h')))), Eq.trans (tgt_fst m.src m'.src) (Eq.symm h)⟩; exact tgt_cmp η l m; exact tgt_cmp η l' m'; try with_reducible rfl))
  · (focus (rewrite [snd_plusP, src_cmp, src_cmp, ← Link.arr_snd m m', cmp_natural _ e h',
      Link.arr_snd_of]; rotate_left; exact Eq.symm h; exact Eq.symm h'; exact on_iff.mpr ⟨Eq.trans (src_sndP m.src m'.src) (Eq.symm (Eq.trans (Link.src_plusP l l') (Eq.trans (congrArg (fun x => HasPlus.plus x l'.src) h) (congrArg (fun x => HasPlus.plus m.src x) h')))), Eq.trans (tgt_snd m.src m'.src) (Eq.symm h')⟩; exact tgt_cmp η l m; exact tgt_cmp η l' m'; try with_reducible rfl))
end

theorem refl_cmp (l l' : F.Link) : (refl F).cmp l l' = l.cmp l' := by
  (focus (rewrite [cmp, refl_app, id_comp, Link.cmp]; rotate_left; exact Eq.trans (tgt_inv l.iso) (Link.src_iso l); try with_reducible rfl))

theorem comp_cmp (θ : G.Trans H) (η : F.Trans G) (h : l.src = m.src) (n : H.Link) :
    (θ.comp η).cmp l n = (Sheet.Arr.comp (θ.cmp m n) (η.cmp l m)) := by
  apply cmp_eq _ (by exact Eq.trans (src_comp (cmp θ m n) (cmp η l m)) (src_cmp η l m))
  rw [comp_assoc, cmp_iso, ← comp_assoc, cmp_iso, comp_app, h, comp_assoc]
section
variable [C.Tensor] [D.Tensor] [F.Sym] [G.Sym]

theorem Monoidal.cmp_one (k : η.Monoidal) : η.cmp 1 1 = 1 := by
  apply cmp_eq _ (by exact Eq.trans src_one (Eq.symm (Link.tgt_one F)))
  (focus (rewrite [Link.iso_one, Link.iso_one, Link.src_one, k.unit, ← id_one, id_comp]; rotate_left; exact tgt_unit F; try with_reducible rfl))

theorem Monoidal.cmp_mul (k : η.Monoidal) (h : l.src = m.src) (h' : l'.src = m'.src) :
    η.cmp (l * l') (m * m') = η.cmp l m * η.cmp l' m' := by
  apply cmp_eq _ (by exact Eq.trans (Eq.trans (src_mul (cmp η l m) (cmp η l' m')) (Eq.trans (congrArg (fun x => x * (cmp η l' m').src) (src_cmp η l m)) (congrArg (fun x => l.tgt * x) (src_cmp η l' m')))) (Eq.symm (Link.tgt_mul l l')))
  (focus (rewrite [Link.iso_mul, ← comp_assoc, ← comp_mul_comp, cmp_iso, cmp_iso,
    comp_mul_comp, comp_assoc, ← k.split _ _ l.dom l'.dom,
    Link.iso_mul, comp_assoc, Link.src_mul, h, h']; rotate_left; exact Eq.trans (Eq.trans (tgt_app η l.src) (congrArg (fun x => G.5 x) h)) (Eq.symm (Link.src_iso m)); exact Eq.trans (Eq.trans (tgt_app η l'.src) (congrArg (fun x => G.5 x) h')) (Eq.symm (Link.src_iso m')); exact Eq.trans (Link.tgt_iso l) (Eq.symm (src_cmp η l m)); exact Eq.trans (Link.tgt_iso l') (Eq.symm (src_cmp η l' m')); try with_reducible rfl))
end
section
variable [F.PP] [G.PP]

theorem Pres.cmp_cut (p : η.Pres) (h : l.src = m.src) (U : C.Cut) :
    (η.cmp l m).map (l.cut U) ≤ m.cut U := by
  rw [Link.cut, Link.cut, ← map_comp, cmp_iso, map_comp, ← h]
  exact m.iso.map_mono (p _ l.dom _ inf_le_right)

theorem Respects.cmp_cut (p : η.Respects) (h : l.src = m.src) (U : C.Cut) :
    (η.cmp l m).map (l.cut U) = m.cut U := by
  rw [Link.cut, Link.cut, ← map_comp, cmp_iso, map_comp, ← h,
    p.map_cut l.dom inf_le_right]

theorem cmp_sub [C.Reg] [D.Reg] (η : F.Trans G)
    (h : l.src = m.src) (d : F.Dom (l.src.sub U)) :
    η.cmp (l.sub U) (m.sub U) = (η.cmp l m).subMap (l.cut U) (m.cut U) := by
  have d' : F.Dom (m.src.sub U) := h ▸ d
  have := η.dom d'
  have e : (l.sub U).src = (m.sub U).src := by exact Eq.trans (Eq.trans (Link.src_sub l d) (congrArg (fun x => x.sub U) h)) (Eq.symm (Link.src_sub m this))
  symm
  apply subMap_eq (by exact Eq.trans (Eq.trans (tgt_cmp η (Link.sub l U) (Link.sub m U)) (Link.tgt_sub m this)) (Eq.symm (congrArg (fun x => x.sub (m.cut U)) (tgt_cmp η l m))))
  (focus (rewrite [src_cmp, tgt_cmp, ← m.arr_incl, cmp_natural _ e h,
    Link.arr_incl_of]; rotate_left; exact Eq.symm h; exact d'; exact on_iff.mpr ⟨Eq.trans (src_incl m.src U) (Eq.symm (Eq.trans (Link.src_sub l d) (congrArg (fun x => x.sub U) h))), Eq.trans (tgt_incl m.src U) (Eq.symm h)⟩; exact this; try with_reducible rfl))

theorem cmp_quot [C.Coker] [D.Coker] (η : F.Trans G)
    (h : l.src = m.src) (d : F.Dom (l.src.quot U)) :
    η.cmp (l.quot U) (m.quot U) = (η.cmp l m).quotMap (l.cut U) (m.cut U) := by
  have d' : F.Dom (m.src.quot U) := h ▸ d
  have := η.dom d'
  have e : (l.quot U).src = (m.quot U).src := by exact Eq.trans (Eq.trans (Link.src_quot l d) (congrArg (fun x => x.quot U) h)) (Eq.symm (Link.src_quot m this))
  symm
  apply quotMap_eq (by exact Eq.trans (Eq.trans (src_cmp η (Link.quot l U) (Link.quot m U)) (Link.tgt_quot l d)) (Eq.symm (congrArg (fun x => x.quot (l.cut U)) (src_cmp η l m))))
  (focus (rewrite [src_cmp, tgt_cmp, ← m.arr_proj, cmp_natural _ h e,
    Link.arr_proj_of]; rotate_left; exact Eq.symm h; exact d'; exact on_iff.mpr ⟨Eq.trans (src_proj m.src U) (Eq.symm h), Eq.trans (tgt_proj m.src U) (Eq.symm (Eq.trans (Link.src_quot l d) (congrArg (fun x => x.quot U) h)))⟩; exact this; try with_reducible rfl))
end

structure Rel (η : F.Trans G) (l : F.Link) (m : G.Link) : Prop where
  src : l.src = m.src
  iso : l.iso = (Sheet.Arr.comp m.iso (η.app l.src))

theorem rel_of_cmp (h : l.src = m.src) (e : η.cmp l m = l.tgt.id) :
    η.Rel l m := by
  refine ⟨h, ?_⟩
  (focus (rewrite [← cmp_iso, e, id_comp]; rotate_left; exact Link.tgt_iso l; try with_reducible rfl))
namespace Rel
section
variable (p : η.Rel l m)
include p

theorem tgt : l.tgt = m.tgt := by
  rw [← Link.tgt_iso, p.iso, tgt_comp, Link.tgt_iso]

theorem cmp : η.cmp l m = l.tgt.id := by
  apply cmp_eq _ (by exact src_id l.tgt)
  (focus (rewrite [id_comp]; rotate_left; exact Link.tgt_iso l; try with_reducible rfl))
  exact p.iso

theorem app : η.app l.src = (Sheet.Arr.comp m.iso.inv l.iso) := by
  have := p.src
  (focus (rewrite [p.iso, ← comp_assoc, Iso.inv_comp, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_app η l.src) (congrArg (fun x => G.5 x) this)) (Eq.symm (Link.src_iso m)); exact m.isIso; try with_reducible rfl))

theorem iso_app : (η.app l.src).Iso := by
  have := p.tgt
  rw [p.app]
  exact Iso.comp (Iso.inv m.isIso) l.isIso (Eq.trans (Eq.trans (Link.tgt_iso l) this) (Eq.symm (Eq.trans (src_inv m.iso) (Link.tgt_iso m))))

theorem left (p' : η.Rel l' m) : l = l' :=
  Link.ext (p.src.trans p'.src.symm) (by rw [p.iso, p'.iso, p.src, p'.src])

theorem right (p' : η.Rel l m') : m = m' := by
  apply Link.ext (p.src.symm.trans p'.src)
  exact p.iso_app.epi.cancel (by rw [tgt_app, Link.src_iso, p.src])
    (by rw [tgt_app, Link.src_iso, p'.src])
    (p.iso.symm.trans p'.iso)

theorem arr (p' : η.Rel l' m') (t : (Sheet.Arr.On f l.src l'.src)) :
    l.arr l' f = m.arr m' f := by
  have := p.tgt
  have e := η.cmp_natural p.src p'.src t
  (focus (rewrite [p.cmp, p'.cmp, comp_id, id_comp] at e; rotate_left; exact Link.tgt_arr l l' f; exact Eq.trans (Link.src_arr m m' f) (Eq.symm this); try with_reducible rfl))
  exact e.symm

theorem plus (p' : η.Rel l' m') : η.Rel ((Sheet.HasPlus.plus l l')) ((Sheet.HasPlus.plus m m')) := by
  have := p.src
  have := p'.src
  apply rel_of_cmp (by (expose_names; exact Eq.trans (Eq.trans (Link.src_plusP l l') (Eq.trans (congrArg (fun x => HasPlus.plus x l'.src) this_1) (congrArg (fun x => HasPlus.plus m.src x) this))) (Eq.symm (Link.src_plusP m m'))))
  (focus (rewrite [cmp_plus, p.cmp, p'.cmp, Link.tgt_plusP, id_plus_id]; rotate_left; (expose_names; exact this_1); exact this; try with_reducible rfl))
section
variable [C.Tensor] [D.Tensor]

theorem mul [F.Sym] [G.Sym] (p' : η.Rel l' m') (k : η.Monoidal) :
    η.Rel (l * l') (m * m') := by
  have := p.src
  have := p'.src
  apply rel_of_cmp (by (expose_names; exact Eq.trans (Eq.trans (Link.src_mul l l') (Eq.trans (congrArg (fun x => x * l'.src) this_1) (congrArg (fun x => m.src * x) this))) (Eq.symm (Link.src_mul m m'))))
  (focus (rewrite [k.cmp_mul, p.cmp, p'.cmp, Link.tgt_mul, Ob.id_mul]; rotate_left; (expose_names; exact this_1); exact this; try with_reducible rfl))

theorem tag [C.Tag] [D.Tag] (r : ℝ) : η.Rel (l.tag r) (m.tag r) := by
  have := p.src
  have := p.tgt
  have e : (l.tag r).src = (m.tag r).src := by (expose_names; exact Eq.trans (Eq.trans (Link.src_tag l r) (congrArg (fun x => x.tag r) this_1)) (Eq.symm (Link.src_tag m r)))
  apply rel_of_cmp e
  have i : (l.tgt.enter r).Iso := by exact iso_enter l.tgt r
  apply i.epi.cancel (by exact Eq.trans (Eq.trans (tgt_enter l.tgt r) (congrArg (fun x => x.tag r) this)) (Eq.symm (Eq.trans (src_cmp η (Link.tag l r) (Link.tag m r)) (Eq.trans (Link.tgt_tag l r) (congrArg (fun x => x.tag r) this))))) (by exact Eq.trans (Eq.trans (tgt_enter l.tgt r) (congrArg (fun x => x.tag r) this)) (Eq.symm (Eq.trans (src_id (Link.tag l r).tgt) (Eq.trans (Link.tgt_tag l r) (congrArg (fun x => x.tag r) this)))))
  (focus (rewrite [id_comp, ← l.arr_enter, ← cmp_natural _ p.src e, p.cmp, comp_id,
    Link.arr_enter_of, Link.arr_enter, p.tgt]; rotate_left; (expose_names; exact this_1); exact Eq.trans (Link.src_arr m (Link.tag m r) (l.src.enter r)) (Eq.symm this); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_enter l.src r) this_1) (Eq.symm this_1), Eq.trans (Eq.trans (tgt_enter l.src r) (congrArg (fun x => x.tag r) this_1)) (Eq.symm (Eq.trans (Link.src_tag l r) (congrArg (fun x => x.tag r) this_1)))⟩); exact Eq.trans (Eq.trans (tgt_enter l.tgt r) (congrArg (fun x => x.tag r) this)) (Eq.symm (Eq.trans (Link.tgt_tag l r) (congrArg (fun x => x.tag r) this))); try with_reducible rfl))
end
variable [F.PP] [G.PP]

theorem cut (k : η.Respects) (U : C.Cut) : l.cut U = m.cut U := by
  (focus (rewrite [← k.cmp_cut p.src, p.cmp, Ob.map_id, inf_eq_left.mpr]; rotate_left; exact Link.cut_le_full l U; try with_reducible rfl))

theorem sub [C.Reg] [D.Reg] (k : η.Respects) (d : F.Dom (l.src.sub U)) :
    η.Rel (l.sub U) (m.sub U) := by
  have := p.src
  have d' : F.Dom (m.src.sub U) := p.src ▸ d
  have := η.dom d'
  apply rel_of_cmp (by (expose_names; exact Eq.trans (Eq.trans (Link.src_sub l d) (congrArg (fun x => x.sub U) this_1)) (Eq.symm (Link.src_sub m this))))
  (focus (rewrite [cmp_sub, p.cmp, ← p.cut k, subMap_id, Link.tgt_sub]; rotate_left; exact d; (expose_names; exact this_1); exact d; try with_reducible rfl))

theorem quot [C.Coker] [D.Coker] (k : η.Respects) (d : F.Dom (l.src.quot U)) :
    η.Rel (l.quot U) (m.quot U) := by
  have := p.src
  have d' : F.Dom (m.src.quot U) := p.src ▸ d
  have := η.dom d'
  apply rel_of_cmp (by (expose_names; exact Eq.trans (Eq.trans (Link.src_quot l d) (congrArg (fun x => x.quot U) this_1)) (Eq.symm (Link.src_quot m this))))
  (focus (rewrite [cmp_quot, p.cmp, ← p.cut k, quotMap_id, Link.tgt_quot]; rotate_left; exact d; (expose_names; exact this_1); exact d; try with_reducible rfl))
end

theorem comp (q : θ.Rel m n) (p : η.Rel l m) : (θ.comp η).Rel l n :=
  ⟨p.src.trans q.src, by rw [p.iso, q.iso, comp_app, comp_assoc, p.src]⟩

theorem zero (η : F.Trans G) : η.Rel 0 0 :=
  ⟨by exact Eq.refl (Link.src 0), by rw [Link.iso_zero, Link.iso_zero, zero_comp, src_app, Link.src_zero]⟩

theorem one [C.Tensor] [D.Tensor] [F.Sym] [G.Sym] (k : η.Monoidal) :
    η.Rel 1 1 := rel_of_cmp (by exact Eq.trans (Link.src_one F) (Eq.symm (Link.src_one G))) (by rw [k.cmp_one, Link.tgt_one, id_one])
end Rel

def pull (η : F.Trans G) (m : G.Link) : F.Link :=
  F.linkOf m.src m.tgt ((Sheet.Arr.comp m.iso (η.app m.src)))
section
variable (d : F.Dom m.src) (i : (η.app m.src).Iso)
include d i

theorem src_pull : (η.pull m).src = m.src := by (focus (rewrite [pull, src_linkOf]; rotate_left; exact d; exact on_iff.mpr ⟨Eq.trans (src_comp m.iso (η.app m.src)) (src_app η m.src), Eq.trans (tgt_comp m.iso (η.app m.src)) (Link.tgt_iso m)⟩; exact Iso.comp m.isIso i (Eq.trans (tgt_app η m.src) (Eq.symm (Link.src_iso m))); try with_reducible rfl))

theorem rel_pull : η.Rel (η.pull m) m :=
  ⟨src_pull d i, by (focus (rewrite [src_pull, pull, iso_linkOf]; rotate_left; exact d; exact on_iff.mpr ⟨Eq.trans (src_comp m.iso (η.app m.src)) (src_app η m.src), Eq.trans (tgt_comp m.iso (η.app m.src)) (Link.tgt_iso m)⟩; exact Iso.comp m.isIso i (Eq.trans (tgt_app η m.src) (Eq.symm (Link.src_iso m))); exact d; exact i; try with_reducible rfl))⟩

theorem tgt_pull : (η.pull m).tgt = m.tgt := (rel_pull d i).tgt
end

theorem IsIso.rel_pull (k : η.IsIso) (d : F.Dom m.src) : η.Rel (η.pull m) m :=
  Trans.rel_pull d (k _ d)

def send (η : F.Trans G) (l : F.Link) : G.Link :=
  G.linkOf l.src l.tgt ((Sheet.Arr.comp l.iso ((η.app l.src).inv)))
section
variable (i : (η.app l.src).Iso)
include i

theorem src_send : (η.send l).src = l.src := by
  (focus (rewrite [send, src_linkOf _ (η.dom l.dom)]; rotate_left; exact on_iff.mpr ⟨Eq.trans (src_comp l.iso (η.app l.src).inv) (Eq.trans (src_inv (η.app l.src)) (tgt_app η l.src)), Eq.trans (tgt_comp l.iso (η.app l.src).inv) (Link.tgt_iso l)⟩; exact Iso.comp l.isIso (Iso.inv i) (Eq.trans (Eq.trans (tgt_inv (η.app l.src)) (src_app η l.src)) (Eq.symm (Link.src_iso l))); try with_reducible rfl))

theorem rel_send : η.Rel l (η.send l) := by
  refine ⟨(src_send i).symm, ?_⟩
  (focus (rewrite [send, iso_linkOf _ (η.dom l.dom), comp_assoc, Iso.inv_comp, comp_id]; rotate_left; exact Eq.trans (Link.src_iso l) (Eq.symm (src_app η l.src)); exact i; exact on_iff.mpr ⟨Eq.trans (src_comp l.iso (η.app l.src).inv) (Eq.trans (src_inv (η.app l.src)) (tgt_app η l.src)), Eq.trans (tgt_comp l.iso (η.app l.src).inv) (Link.tgt_iso l)⟩; exact Iso.comp l.isIso (Iso.inv i) (Eq.trans (Eq.trans (tgt_inv (η.app l.src)) (src_app η l.src)) (Eq.symm (Link.src_iso l))); try with_reducible rfl))

theorem tgt_send : (η.send l).tgt = l.tgt := (rel_send i).tgt.symm
end

theorem IsIso.rel_send (k : η.IsIso) (l : F.Link) : η.Rel l (η.send l) :=
  Trans.rel_send (k _ l.dom)

theorem Rel.send (p : η.Rel l m) : η.send l = m :=
  (rel_send p.iso_app).right p

theorem Rel.pull (p : η.Rel l m) : η.pull m = l :=
  (rel_pull (p.src ▸ l.dom) (p.src ▸ p.iso_app)).left p

def link (η : F.Trans G) (X : C.Ob) : F.Link :=
  F.linkOf X (G.ob X) (η.app X)
variable {X Y : C.Ob}
section
variable (d : F.Dom X) (i : (η.app X).Iso)
include d i

theorem src_link : (η.link X).src = X := by (focus (rewrite [link, src_linkOf]; rotate_left; exact d; exact on_iff.mpr ⟨src_app η X, tgt_app η X⟩; exact i; try with_reducible rfl))

theorem tgt_link : (η.link X).tgt = G.ob X := by (focus (rewrite [link, tgt_linkOf]; rotate_left; exact d; exact on_iff.mpr ⟨src_app η X, tgt_app η X⟩; exact i; try with_reducible rfl))

theorem iso_link : (η.link X).iso = η.app X := by (focus (rewrite [link, iso_linkOf]; rotate_left; exact d; exact on_iff.mpr ⟨src_app η X, tgt_app η X⟩; exact i; try with_reducible rfl))

theorem rel_link : η.Rel (η.link X) (G.link X) := by
  have := η.dom d
  exact ⟨by exact Eq.trans (src_link d i) (Eq.symm (Map.src_link G this)), by (focus (rewrite [iso_link, src_link, Map.iso_link, id_comp]; rotate_left; exact tgt_app η X; exact this; exact d; exact i; exact d; exact i; try with_reducible rfl))⟩
end

theorem IsIso.rel_link (k : η.IsIso) (d : F.Dom X) : η.Rel (η.link X) (G.link X) :=
  Trans.rel_link d (k X d)

theorem IsIso.link_arr (k : η.IsIso) (t : (Sheet.Arr.On f X Y))
    (d : F.Dom X) (e : F.Dom Y) :
    (η.link X).arr (η.link Y) f = G.arr f := by
  (focus (rewrite [(k.rel_link d).arr (k.rel_link e), G.link_arr t (η.dom d) (η.dom e)]; rotate_left; exact on_iff.mpr ⟨Eq.trans (on_iff.mp t).left (Eq.symm (src_link d (iso_app k d))), Eq.trans (on_iff.mp t).right (Eq.symm (src_link e (iso_app k e)))⟩; try with_reducible rfl))

theorem IsIso.link_cut [F.PP] [G.PP] (k : η.IsIso) (r : η.Respects)
    (d : F.Dom X) (u : U ≤ X.full) :
    (η.link X).cut U = G.cut U := by
  rw [(k.rel_link d).cut r, G.link_cut (η.dom d) u]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.Trans
end
end
end

-- Cat.Maps.Transfer.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
open Conjectures.Bsd.SeedC03.Sheet.Map.Trans
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr
variable {C D E : Sheet} {F G : C.Map D}
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}
section
variable [F.Full] [F.Faithful]
namespace Link

theorem iso_arr_iff_full (l m : F.Link) (t : (Sheet.Arr.On f l.src m.src)) :
    (l.arr m f).Iso ↔ f.Iso := by
  refine ⟨fun i => ?_, l.iso_arr m t⟩
  obtain ⟨g, s, e⟩ := m.arr_surj l (g := (l.arr m f).inv) (by exact on_iff.mpr ⟨Eq.trans (src_inv (arr l m f)) (tgt_arr l m f), Eq.trans (tgt_inv (arr l m f)) (src_arr l m f)⟩)
  constructor
  · apply mono_of_left_inv (g := g)
    (focus (rewrite [← l.arr_inj l, arr_comp _ m, e, i.inv_comp, arr_id_of, src_arr]; rotate_left; exact (on_iff.mp t).left; exact on_iff.mpr ⟨(on_iff.mp t).left, (on_iff.mp t).right⟩; exact on_iff.mpr ⟨(on_iff.mp s).left, (on_iff.mp s).right⟩; exact on_iff.mpr ⟨Eq.trans (src_comp g f) (on_iff.mp t).left, Eq.trans (tgt_comp g f) (on_iff.mp s).right⟩; exact on_iff.mpr ⟨Eq.trans (src_id f.src) (on_iff.mp t).left, Eq.trans (tgt_id f.src) (on_iff.mp t).left⟩; try with_reducible rfl))
  · apply epi_of_right_inv (g := g)
    (focus (rewrite [← m.arr_inj m, arr_comp _ l, e, i.comp_inv, arr_id_of, tgt_arr]; rotate_left; exact (on_iff.mp t).right; exact on_iff.mpr ⟨(on_iff.mp s).left, (on_iff.mp s).right⟩; exact on_iff.mpr ⟨(on_iff.mp t).left, (on_iff.mp t).right⟩; exact on_iff.mpr ⟨Eq.trans (src_comp f g) (on_iff.mp s).left, Eq.trans (tgt_comp f g) (on_iff.mp t).right⟩; exact on_iff.mpr ⟨Eq.trans (src_id f.tgt) (on_iff.mp t).right, Eq.trans (tgt_id f.tgt) (on_iff.mp t).right⟩; try with_reducible rfl))
end Link

variable (F) in
theorem iso_arr_iff_full (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Iso ↔ f.Iso := by
  (focus (rewrite [← F.link_arr f.on_self, Link.iso_arr_iff_full]; rotate_left; exact on_iff.mpr ⟨Eq.symm (src_link F d), Eq.symm (src_link F e)⟩; exact d; exact e; try with_reducible rfl))
end
namespace Trans.IsIso
variable {η : F.Trans G} (i : η.IsIso)

def model (_i : η.IsIso) (X : C.Ob) : G.Link :=
  η.send (F.link X)

theorem rel_model (X : C.Ob) : η.Rel (F.link X) (i.model X) :=
  i.rel_send _

theorem src_model (d : F.Dom X) : (i.model X).src = X :=
  ((i.rel_model X).src.symm).trans (F.src_link d)

theorem tgt_model (d : F.Dom X) : (i.model X).tgt = F.ob X :=
  ((i.rel_model X).tgt.symm).trans (F.tgt_link d)

theorem model_arr (t : (Sheet.Arr.On f X Y)) (d : F.Dom X) (e : F.Dom Y) :
    (i.model X).arr (i.model Y) f = F.arr f := by
  (focus (rewrite [← (i.rel_model X).arr (i.rel_model Y), F.link_arr t]; rotate_left; exact d; exact e; exact on_iff.mpr ⟨Eq.trans (on_iff.mp t).left (Eq.symm (Map.src_link F d)), Eq.trans (on_iff.mp t).right (Eq.symm (Map.src_link F e))⟩; try with_reducible rfl))

theorem model_cut [F.PP] [G.PP] (r : η.Respects) (d : F.Dom X)
    (u : U ≤ X.full) : (i.model X).cut U = F.cut U := by
  (focus (rewrite [← (i.rel_model X).cut r, F.link_cut]; rotate_left; exact d; exact u; try with_reducible rfl))
include i

theorem faithful [G.Faithful] : F.Faithful where
  inj {f g} _ _ _ _ := by
    (focus (rewrite [← (i.model f.src).arr_inj (i.model f.tgt), model_arr, model_arr]; rotate_left; (expose_names; exact on_iff.mpr ⟨Eq.symm (par_iff.mp h).left, Eq.symm (par_iff.mp h).right⟩); (expose_names; exact h_1); (expose_names; exact h_2); exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; (expose_names; exact h_1); (expose_names; exact h_2); (expose_names; exact on_iff.mpr ⟨Eq.trans (par_iff.mp h).left (Eq.symm (Eq.trans (src_model i h_1) (par_iff.mp h).left)), Eq.trans (par_iff.mp h).right (Eq.symm (Eq.trans (src_model i h_2) (par_iff.mp h).right))⟩); (expose_names; exact on_iff.mpr ⟨Eq.symm (Eq.trans (src_model i h_1) (par_iff.mp h).left), Eq.symm (Eq.trans (src_model i h_2) (par_iff.mp h).right)⟩); try with_reducible rfl))
    assumption

theorem full [G.Full] : F.Full where
  surj X Y d e g t := by
    obtain ⟨f, s, h⟩ := (i.model X).arr_surj (i.model Y) (g := g) (by exact on_iff.mpr ⟨Eq.trans (on_iff.mp t).left (Eq.symm (tgt_model i d)), Eq.trans (on_iff.mp t).right (Eq.symm (tgt_model i e))⟩)
    (focus (rewrite [model_arr] at h; rotate_left; exact on_iff.mpr ⟨Eq.trans (on_iff.mp s).left (src_model i d), Eq.trans (on_iff.mp s).right (src_model i e)⟩; exact d; exact e; try with_reducible rfl))
    exact ⟨f, by exact on_iff.mpr ⟨Eq.trans (on_iff.mp s).left (src_model i d), Eq.trans (on_iff.mp s).right (src_model i e)⟩, h⟩

theorem essSurj [G.EssSurj] (dom : ∀ X, G.Dom X → F.Dom X) : F.EssSurj where
  ess_surj Y := by
    obtain ⟨m, e⟩ := EssSurj.ess_surj (F := G) Y
    exact ⟨_, (i.rel_pull (dom _ m.dom)).tgt.trans e⟩

theorem exactOn [G.ExactOn] : F.ExactOn where
  short {f g} h d e k := by
    have := h.mid.symm
    have := (i.model f.src).shortExact_arr (i.model f.tgt) (i.model g.tgt)
      (by exact on_iff.mpr ⟨Eq.symm (src_model i d), Eq.symm (src_model i e)⟩) (by exact on_iff.mpr ⟨Eq.trans this (Eq.symm (src_model i e)), Eq.symm (src_model i k)⟩) h
    (focus (rewrite [model_arr, model_arr] at this; rotate_left; (expose_names; exact on_iff.mpr ⟨this_1, Eq.refl g.tgt⟩); exact e; exact k; exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; exact d; exact e; try with_reducible rfl))
    exact this

theorem midExact [G.MidExact] : F.MidExact where
  mid {f g} h d e k := by
    have := h.mid.symm
    have := (i.model f.src).exact_arr (i.model f.tgt) (i.model g.tgt)
      (by exact on_iff.mpr ⟨Eq.symm (src_model i d), Eq.symm (src_model i e)⟩) (by exact on_iff.mpr ⟨Eq.trans this (Eq.symm (src_model i e)), Eq.symm (src_model i k)⟩) h
    (focus (rewrite [model_arr, model_arr] at this; rotate_left; (expose_names; exact on_iff.mpr ⟨this_1, Eq.refl g.tgt⟩); exact e; exact k; exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; exact d; exact e; try with_reducible rfl))
    exact this
variable [F.PP] [G.PP]

theorem reflects [G.Reflects] (r : η.Respects) : F.Reflects where
  le_of {X} d {U V} u v h := by
    (focus (rewrite [← (i.model X).cut_le_cut, model_cut i r, model_cut i r]; rotate_left; exact d; exact v; exact d; exact u; exact le_trans u (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_model i d)) (le_refl X.full)); try with_reducible rfl))
    exact h

theorem cutSurj [G.CutSurj] (r : η.Respects) : F.CutSurj where
  cut_surj X d W w := by
    obtain ⟨U, u, h⟩ := (i.model X).cut_surj (W := W) (by exact le_trans w (Eq.mpr (congrArg (fun x => (F.ob X).full ≤ x.full) (tgt_model i d)) (le_refl (F.ob X).full)))
    (focus (rewrite [model_cut i r] at h; rotate_left; exact d; exact le_trans u (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (src_model i d)) (le_refl X.full)); try with_reducible rfl))
    exact ⟨U, by exact le_trans u (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (src_model i d)) (le_refl X.full)), h⟩

theorem embeds [G.Embeds] (r : η.Respects) : F.Embeds :=
  { toReflects := i.reflects r, toCutSurj := i.cutSurj r }

theorem isEquiv [G.IsEquiv] (r : η.Respects) (dom : ∀ X, G.Dom X → F.Dom X) : F.IsEquiv :=
  { toEmbeds := i.embeds r, toEssSurj := i.essSurj dom }

theorem rect [C.Tensor] [D.Tensor] [C.Rectangle] [D.Rectangle]
    [F.Sym] [G.Sym] [G.Rect] (r : η.Respects) (m : η.Monoidal) : F.Rect where
  split_cut X Y d e U V u v := by
    have j : (η.app X * η.app Y).Iso := by exact Iso.mul (iso_app i d) (iso_app i e)
    (focus (rewrite [← j.mono.map_inj, ← map_comp, ← m.split, map_comp, r.map_cut,
      map_mul_cut, r.map_cut, r.map_cut, G.split_cut (η.dom d) (η.dom e)]; rotate_left; exact u; exact v; exact e; exact v; exact d; exact u; exact Eq.mpr (congrArg (fun x => F.cut U ≤ x.full) (src_app η X)) (cut_le_full F d u); exact Eq.mpr (congrArg (fun x => F.cut V ≤ x.full) (src_app η Y)) (cut_le_full F e v); exact dom_mul F d e; exact Cut.mul_le_full u v; exact d; exact e; exact le_trans (map_le_full (F.split X Y) (F.cut (U * V))) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (η.app X * η.app Y).src.full) (tgt_split F X Y)) (congrArg (fun x => (F.ob X * F.ob Y).full ≤ x.full) (Eq.trans (src_mul (η.app X) (η.app Y)) (Eq.trans (congrArg (fun x => x * (η.app Y).src) (src_app η X)) (congrArg (fun x => F.ob X * x) (src_app η Y)))))) (le_refl (F.ob X * F.ob Y).full)); exact Eq.mpr (congrArg (fun x => F.cut U * F.cut V ≤ x.full) (Eq.trans (src_mul (η.app X) (η.app Y)) (Eq.trans (congrArg (fun x => x * (η.app Y).src) (src_app η X)) (congrArg (fun x => F.ob X * x) (src_app η Y))))) (Cut.mul_le_full (cut_le_full F d u) (cut_le_full F e v)); try with_reducible rfl))
end Trans.IsIso
section
variable (F : C.Map D) (K : D.Map E) (w : ∀ X, F.Dom X → K.Dom (F.ob X))
include w

theorem faithful_of_comp (h : (K.comp F).Faithful) : F.Faithful where
  inj p d e r :=
    h.inj p ⟨d, w _ d⟩ ⟨e, w _ e⟩ (congrArg K.arr r)

theorem full_of_comp [K.Faithful] (h : (K.comp F).Full) : F.Full where
  surj X Y d e g t := by
    have := w _ d
    have := w _ e
    obtain ⟨f, s, r⟩ := h.surj X Y (by (expose_names; exact (comp_dom K F X).mpr ⟨d, this_1⟩)) (by exact (comp_dom K F Y).mpr ⟨e, this⟩) (K.arr g) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (K.src_arr g) (congrArg (fun x => K.5 x) (on_iff.mp t).left)) (Eq.symm (comp_ob K F X)), Eq.trans (Eq.trans (K.tgt_arr g) (congrArg (fun x => K.5 x) (on_iff.mp t).right)) (Eq.symm (comp_ob K F Y))⟩)
    exact ⟨f, s, (K.arr_inj (by exact par_iff.mpr ⟨Eq.trans (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp s).left)) (Eq.symm (on_iff.mp t).left), Eq.trans (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp s).right)) (Eq.symm (on_iff.mp t).right)⟩) (by (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (Eq.trans (F.src_arr f) (congrArg (fun x => F.5 x) (on_iff.mp s).left))) this_1)) (by exact Eq.mpr (congrArg (fun x => K.1 x) (Eq.trans (F.tgt_arr f) (congrArg (fun x => F.5 x) (on_iff.mp s).right))) this)).mp r⟩

omit w in
theorem essSurj_of_comp [K.Total] [K.Full] [K.Faithful]
    (h : (K.comp F).EssSurj) : F.EssSurj where
  ess_surj Y := by
    obtain ⟨l, e⟩ := h.ess_surj (K.ob Y)
    obtain ⟨f, t, r⟩ := K.arr_surj (K.dom_all (F.ob l.src)) (K.dom_all Y)
      (g := l.iso) (by exact on_iff.mpr ⟨Eq.trans (Link.src_iso l) (comp_ob K F l.src), Eq.trans (Link.tgt_iso l) e⟩)
    have i : f.Iso := by (focus (rewrite [← K.iso_arr_iff_full, r]; rotate_left; exact dom_all K f.src; exact dom_all K f.tgt; try with_reducible rfl)); exact l.isIso
    exact ⟨⟨l.src, Y, l.dom.1, f, t, i⟩, rfl⟩
variable [K.PP]

theorem exactOn_of_comp [K.Reflects] (h : (K.comp F).ExactOn) : F.ExactOn where
  short s d e k := by
    have := s.mid.symm
    have := w _ d
    have := w _ e
    have := w _ k
    (focus (rewrite [← K.shortExact_arr_iff]; rotate_left; (expose_names; exact Eq.trans (F.tgt_arr f) (Eq.symm (Eq.trans (F.src_arr g) (congrArg (fun x => F.5 x) this_1)))); (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (F.src_arr f)) this_2); (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (F.tgt_arr f)) this_3); (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (F.tgt_arr g)) this); try with_reducible rfl))
    exact h.short s (by (expose_names; exact (comp_dom K F f.src).mpr ⟨d, this_2⟩)) (by (expose_names; exact (comp_dom K F f.tgt).mpr ⟨e, this_3⟩)) (by (expose_names; exact (comp_dom K F g.tgt).mpr ⟨k, this⟩))

theorem midExact_of_comp [K.Reflects] (h : (K.comp F).MidExact) : F.MidExact where
  mid s d e k := by
    have := s.mid.symm
    have := w _ d
    have := w _ e
    have := w _ k
    (focus (rewrite [← K.exact_arr_iff]; rotate_left; (expose_names; exact Eq.trans (F.tgt_arr f) (Eq.symm (Eq.trans (F.src_arr g) (congrArg (fun x => F.5 x) this_1)))); (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (F.src_arr f)) this_2); (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (F.tgt_arr f)) this_3); (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (F.tgt_arr g)) this); try with_reducible rfl))
    exact h.mid s (by (expose_names; exact (comp_dom K F f.src).mpr ⟨d, this_2⟩)) (by (expose_names; exact (comp_dom K F f.tgt).mpr ⟨e, this_3⟩)) (by (expose_names; exact (comp_dom K F g.tgt).mpr ⟨k, this⟩))
variable [F.PP]

theorem reflects_of_comp (h : (K.comp F).Reflects) : F.Reflects where
  le_of d _ _ u v e := h.le_of ⟨d, w _ d⟩ u v (K.cut_mono e)

theorem cutSurj_of_comp [K.Reflects] (h : (K.comp F).CutSurj) : F.CutSurj where
  cut_surj X d V v := by
    have := w _ d
    obtain ⟨U, u, r⟩ := h.cut_surj X (by exact (comp_dom K F X).mpr ⟨d, this⟩) (K.cut V) (by exact Eq.mpr (congrArg (fun x => K.cut V ≤ x.full) (comp_ob K F X)) (cut_le_full K this v))
    exact ⟨U, u, (K.cut_inj this (by exact cut_le_full F d u) v).mp r⟩

theorem embeds_of_comp [K.Reflects] (h : (K.comp F).Embeds) : F.Embeds where
  toReflects := F.reflects_of_comp K w h.toReflects
  toCutSurj := F.cutSurj_of_comp K w h.toCutSurj
variable [C.Tensor] [D.Tensor] [E.Tensor]
  [C.Rectangle] [D.Rectangle] [E.Rectangle] [F.Sym] [K.Sym]

theorem rect_of_comp [K.Rect] [K.Reflects] (h : (K.comp F).Rect) : F.Rect where
  split_cut X Y d e U V u v := by
    have := w _ d
    have := w _ e
    have := w _ (F.dom_mul d e)
    have i : (K.split (F.ob X) (F.ob Y)).Iso := by (expose_names; exact iso_split K this_1 this_2)
    (focus (rewrite [← K.cut_inj (K.dom_mul (w _ d) (w _ e)), ← i.mono.map_inj, K.split_cut,
      cut_map, ← map_comp, ← K.comp_split]; rotate_left; exact Eq.mpr (congrArg (fun x => K.1 x) (src_split F X Y)) this; (expose_names; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_split F X Y)) (dom_mul K this_1 this_2)); exact Eq.mpr (congrArg (fun x => F.cut (U * V) ≤ x.full) (src_split F X Y)) (cut_le_full F (dom_mul F d e) (Cut.mul_le_full u v)); (expose_names; exact this_1); (expose_names; exact this_2); exact cut_le_full F d u; exact cut_le_full F e v; (expose_names; exact Eq.mpr (congrArg (fun x => K.cut ((F.split X Y).map (F.cut (U * V))) ≤ x.full) (src_split K (F.ob X) (F.ob Y))) (cut_le_full K (dom_mul K this_1 this_2) (le_trans (map_le_full (F.split X Y) (F.cut (U * V))) (Eq.mpr (congrArg (fun x => x.full ≤ (F.ob X * F.ob Y).full) (tgt_split F X Y)) (le_refl (F.ob X * F.ob Y).full))))); (expose_names; exact Eq.mpr (congrArg (fun x => K.cut (F.cut U * F.cut V) ≤ x.full) (src_split K (F.ob X) (F.ob Y))) (cut_le_full K (dom_mul K this_1 this_2) (Cut.mul_le_full (cut_le_full F d u) (cut_le_full F e v)))); exact le_trans (map_le_full (F.split X Y) (F.cut (U * V))) (Eq.mpr (congrArg (fun x => x.full ≤ (F.ob X * F.ob Y).full) (tgt_split F X Y)) (le_refl (F.ob X * F.ob Y).full)); exact Cut.mul_le_full (cut_le_full F d u) (cut_le_full F e v); try with_reducible rfl))
    exact h.split_cut X Y (by (expose_names; exact (comp_dom K F X).mpr ⟨d, this_1⟩)) (by (expose_names; exact (comp_dom K F Y).mpr ⟨e, this_2⟩)) _ _ u v
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end
