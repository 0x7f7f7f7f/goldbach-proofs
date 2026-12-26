import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Preadd

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- Cat.Builder.Whiskering -/
noncomputable section FromCatBuilderWhiskering

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet
variable {C : Sheet}

structure Whiskering (C : Sheet) where
  unit : C.Ob
  prod : C.Ob → C.Ob → C.Ob
  braid : C.Ob → C.Ob → C.Arr
  left : C.Ob → C.Arr → C.Arr

  cyl : C.Ob → C.Ob → C.Cut → C.Cut

namespace Whiskering
variable (t : Whiskering C)

def right (f : C.Arr) (Y : C.Ob) :=
  (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.braid Y f.tgt) (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.left Y f) (t.braid f.src Y)))

def cylR (X Y) (U) :=
  (t.braid Y X).map (t.cyl Y X U)

def rect (X Y) (U V) :=
  t.cylR X Y U ⊓ t.cyl X Y V

structure Laws (w : Wires C) : Prop where
  unit_prod (X) : t.prod t.unit X = X
  prod_unit (X) : t.prod X t.unit = X
  prod_assoc (X Y Z) : t.prod (t.prod X Y) Z = t.prod X (t.prod Y Z)
  act (X) : w.Laws (t.prod X) (t.left X) (t.cyl X)
  left_wire (X) {f} : w.Has f → w.Has (t.left X f)
  left_unit {f} : w.Has f → t.left t.unit f = f
  left_prod (X Y) {f} : w.Has f → t.left (t.prod X Y) f = t.left X (t.left Y f)
  cyl_unit {X : C.Ob} {U} : U ≤ X.full → t.cyl t.unit X U = U
  cyl_prod (X Y) {Z : C.Ob} {U} : U ≤ Z.full →
    t.cyl (t.prod X Y) Z U = t.cyl X (t.prod Y Z) (t.cyl Y Z U)
  braid_on (X Y) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (t.braid X Y) (t.prod X Y) (t.prod Y X))
  braid_wire (X Y) : w.Has (t.braid X Y)
  braid_braid (X Y) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.braid Y X) (t.braid X Y)) = (t.prod X Y).id
  braid_prod (X Y Z) :
    t.braid (t.prod X Y) Z = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.right (t.braid X Z) Y) (t.left X (t.braid Y Z)))
  interchange {f g} : w.Has f → w.Has g →
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.left f.tgt g) (t.right f g.src)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.right f g.tgt) (t.left f.src g))
  slide {f} {Y : C.Ob} {V} : w.Has f → V ≤ Y.full →
    (t.right f Y).map (t.cyl f.src Y V) ≤ t.cyl f.tgt Y V

def RankTest (len : C.Cut → ℝ) : Prop :=
  ∀ ⦃X Y : C.Ob⦄ ⦃U V⦄, U ≤ X.full → V ≤ Y.full →
    len (t.rect X Y U V) = len U * len V

structure Extended (w : Wires C) [C.Tensor] [C.Rectangle] : Prop where
  one : 1 = t.unit
  mul (X Y) : X * Y = t.prod X Y
  swap (X Y : C.Ob) : X.swap Y = t.braid X Y
  left (X : C.Ob) {g} : w.Has g → X.id * g = t.left X g
  right {f} (Y : C.Ob) : w.Has f → f * Y.id = t.right f Y
  cyl (X : C.Ob) {Y : C.Ob} {V} : V ≤ Y.full → X.full * V = t.cyl X Y V
  cylR {X : C.Ob} {U} (Y : C.Ob) : U ≤ X.full → U * Y.full = t.cylR X Y U
  rect {X Y : C.Ob} {U V} : U ≤ X.full → V ≤ Y.full → U * V = t.rect X Y U V

def HasExtension (w : Wires C) : Prop :=
  ∃ (_ : C.Tensor) (_ : C.Rectangle), C.PureRects ∧ t.Extended w

end Whiskering

end Conjectures.Bsd.SeedC03.Builder

end
end
end FromCatBuilderWhiskering

/- Cat.Builder.WhiskeringTask -/
noncomputable section FromCatBuilderWhiskeringTask

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

class Whiskering.Available : Prop where
  hasExtension {C : Sheet} [C.Length] [C.Ranked]
    {t : Whiskering C} {w : Wires C} :
    t.Laws w → t.RankTest len → t.HasExtension w

end Conjectures.Bsd.SeedC03.Builder

end
end
end FromCatBuilderWhiskeringTask

/- Cat.Builder.WireUnique -/
noncomputable section FromCatBuilderWireUnique

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr
variable {C : Sheet} {f g a b : C.Arr} {U V : C.Cut} {X : C.Ob}

variable {D : Sheet} (F G : C.Map D) [F.Total] [F.PP] [G.Total] [G.PP]

theorem Test.pp (h : Test f U a b) : Test (F.arr f) (F.cut U) (F.arr a) (F.arr b) := by
  refine ⟨by simp [h.mid], by simp [h.src], by simp [h.tgt],
    F.cut_le_src (F.dom_all _) h.full, ?_⟩
  have p : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a)).Par b := ⟨h.mid,h.tgt.symm⟩
  have le : U ≤ (((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a)) - b).ker := by
    intro x hx
    rw [mem_ker, sub_apply p, comp_apply, h.eq x hx, sub_self]
    exact ⟨h.full hx,rfl⟩
  intro x hx
  have e := F.cut_mono le hx
  rw [F.cut_ker (F.dom_all _) (F.dom_all _), F.arr_sub p (F.dom_all _) (F.dom_all _),
    mem_ker, sub_apply (F.arr_par p), sub_eq_iff_eq_add, zero_add,
    F.arr_comp h.src (F.dom_all _) (F.dom_all _) (F.dom_all _)] at e
  exact e.2

theorem Cover.pp (h : Cover f U a b) : Cover (F.arr f) (F.cut U) (F.arr a) (F.arr b) := by
  refine ⟨h.toTest.pp F, ?_⟩
  rw [← F.cut_map (F.dom_all _) (F.dom_all _) h.full, h.surj, F.cut_full (F.dom_all _), F.src_arr]

namespace Wires

variable (w : Wires C)

theorem arr_eq (wire : ∀ f, w.Has f → F.arr f = G.arr f)
    (cut : ∀ X : C.Ob, ∀ U, U ≤ X.full → F.cut U = G.cut U)
    (f : C.Arr) : F.arr f = G.arr f := by
  obtain ⟨U,a,b,wa,wb,h⟩ := w.exists_cover f
  apply (h.pp F).unique
  rw [cut _ _ h.full, wire _ wa, wire _ wb]
  exact (h.pp G).toTest

theorem natural (app : C.Ob → D.Arr)
    (on : ∀ X, (Conjectures.Bsd.SeedC03.Sheet.Arr.On (app X) (F.ob X) (G.ob X)))
    (wire : ∀ f, w.Has f → (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (G.arr f) (app f.src)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (app f.tgt) (F.arr f)))
    (cut : ∀ X : C.Ob, ∀ U, U ≤ X.full → (app X).map (F.cut U) ≤ G.cut U)
    (f : C.Arr) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (G.arr f) (app f.src)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (app f.tgt) (F.arr f)) := by
  obtain ⟨U,a,b,wa,wb,h⟩ := w.exists_cover f
  apply Arr.ext_mem
  · constructor
    · exact (on _).src.trans (F.src_arr _).symm
    · exact (G.tgt_arr _).trans (on _).tgt.symm
  intro y hy
  rw [src_comp, (on _).src, ← F.src_arr] at hy
  obtain ⟨x,hx,rfl⟩ := (h.pp F).lift hy
  have hx' : app a.src x ∈ G.cut U := cut _ _ h.full ⟨x,hx,rfl⟩
  rw [comp_apply, comp_apply, (h.pp F).eq x hx, ← h.src, ← comp_apply (app _),
    ← wire _ wa, comp_apply, (h.pp G).eq _ hx', h.mid]
  rw [← h.tgt]
  exact congr_apply (wire _ wb) x

end Wires

end Conjectures.Bsd.SeedC03.Builder

end
end
end FromCatBuilderWireUnique

/- Cat.Builder.WhiskerLift -/
noncomputable section FromCatBuilderWhiskerLift

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr
namespace Whiskering

variable {C : Sheet}

structure Lift (t : Whiskering C) (w : Wires C) extends t.Laws w where
  L : C.Ob → C.Map C
  R : C.Ob → C.Map C
  [totalL : ∀ X, (L X).Total]
  [totalR : ∀ X, (R X).Total]
  [ppL : ∀ X, (L X).PP]
  [ppR : ∀ X, (R X).PP]
  obL (X Y) : (L X).ob Y = t.prod X Y
  obR (X Y) : (R Y).ob X = t.prod X Y
  arrL (X) {f} : w.Has f → (L X).arr f = t.left X f
  arrR (Y) (f) :
    (R Y).arr f = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.braid Y f.tgt) (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((L Y).arr f) (t.braid f.src Y)))
  cutL (X) {Y : C.Ob} {V} : V ≤ Y.full → (L X).cut V = t.cyl X Y V
  cutR (Y) {X : C.Ob} {U} : U ≤ X.full → (R Y).cut U = t.cylR X Y U

instance liftTotalL {t : Whiskering C} {w : Wires C} (l : t.Lift w) (X) : (l.L X).Total := l.totalL X
instance liftTotalR {t : Whiskering C} {w : Wires C} (l : t.Lift w) (X) : (l.R X).Total := l.totalR X
instance liftPPL {t : Whiskering C} {w : Wires C} (l : t.Lift w) (X) : (l.L X).PP := l.ppL X
instance liftPPR {t : Whiskering C} {w : Wires C} (l : t.Lift w) (X) : (l.R X).PP := l.ppR X

namespace Laws
variable {t : Whiskering C} {w : Wires C} (h : t.Laws w)
include h

theorem src_braid (X Y) : (t.braid X Y).src = t.prod X Y := (h.braid_on X Y).src

theorem tgt_braid (X Y) : (t.braid X Y).tgt = t.prod Y X := (h.braid_on X Y).tgt

theorem iso_braid (X Y) : (t.braid X Y).Iso :=
  ⟨mono_of_left_inv (g := t.braid Y X) (by rw [h.braid_braid, h.src_braid]),
   epi_of_right_inv (g := t.braid Y X) (by rw [h.braid_braid, h.tgt_braid])⟩

theorem inv_braid (X Y) : (t.braid X Y).inv = t.braid Y X := by
  apply (h.iso_braid X Y).inv_eq_of_left
  · simp [h.src_braid, h.tgt_braid]
  · rw [h.braid_braid, h.src_braid]

theorem braid_cancel {X Y} {a b : C.Arr} (ha : a.tgt = t.prod X Y)
    (hb : b.tgt = t.prod X Y)
    (e : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.braid X Y) a) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.braid X Y) b)) : a = b := by
  replace e := congrArg (fun f => (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.braid Y X) f)) e
  simpa [← comp_assoc, h.braid_braid, ha, hb] using e

theorem braid_map {X Y} {U} (hu : U ≤ (t.prod X Y).full) :
    (t.braid Y X).map ((t.braid X Y).map U) = U := by
  rw [← map_comp, h.braid_braid, map_id, inf_eq_left.mpr hu]

end Laws

namespace Lift
variable {t : Whiskering C} {w : Wires C} (l : t.Lift w)
variable {X Y Z : C.Ob} {U V W : C.Cut} {f g : C.Arr}

@[simp] alias obL_rule := obL
@[simp] alias obR_rule := obR

theorem fullL (X Y : C.Ob) : (l.L X).cut Y.full = (t.prod X Y).full := by
  rw [Map.cut_fullT, l.obL]

theorem fullR (X Y : C.Ob) : (l.R Y).cut X.full = (t.prod X Y).full := by
  rw [Map.cut_fullT, l.obR]

theorem leL (X) (hv : V ≤ Y.full) : (l.L X).cut V ≤ (t.prod X Y).full := by
  rw [← l.fullL]; exact Map.cut_mono _ hv

theorem leR (Y) (hu : U ≤ X.full) : (l.R Y).cut U ≤ (t.prod X Y).full := by
  rw [← l.fullR]; exact Map.cut_mono _ hu

theorem right (Y) (wf : w.Has f) : (l.R Y).arr f = t.right f Y := by
  rw [l.arrR, l.arrL Y wf]; rfl

theorem braidL (X) (f) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.braid X f.tgt) ((l.L X).arr f)) =
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((l.R X).arr f) (t.braid X f.src)) := by
  rw [l.arrR, comp_assoc, comp_assoc, l.braid_braid, comp_id (by simp)]

theorem braidR (Y) (f) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.braid f.tgt Y) ((l.R Y).arr f)) =
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((l.L Y).arr f) (t.braid f.src Y)) := by
  rw [l.arrR, ← comp_assoc, l.braid_braid, id_comp (by simp)]

theorem swapL (X) (hv : V ≤ Y.full) :
    (t.braid X Y).map ((l.L X).cut V) = (l.R X).cut V := by
  rw [l.cutL X hv, l.cutR X hv]; rfl

theorem swapR (Y) (hu : U ≤ X.full) :
    (t.braid X Y).map ((l.R Y).cut U) = (l.L Y).cut U := by
  rw [← l.swapL Y hu, l.braid_map (l.leL Y hu)]

theorem hex (X Y Z) : t.braid (t.prod X Y) Z =
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((l.R Y).arr (t.braid X Z)) ((l.L X).arr (t.braid Y Z))) := by
  rw [l.braid_prod, l.right Y (l.braid_wire ..), l.arrL X (l.braid_wire ..)]

theorem hex' (X Y Z) : t.braid Z (t.prod X Y) =
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((l.L X).arr (t.braid Z Y)) ((l.R Y).arr (t.braid Z X))) := by
  have i := l.iso_braid X Z
  have j := l.iso_braid Y Z
  rw [← l.inv_braid, l.hex,
    inv_comp_eq ((l.R Y).iso_arrT i) ((l.L X).iso_arrT j),
    ← (l.L X).arr_invT j, ← (l.R Y).arr_invT i, l.inv_braid, l.inv_braid]
  simp [l.tgt_braid, l.src_braid, l.prod_assoc]

def Inter (f g : C.Arr) : Prop :=
  (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((l.L f.tgt).arr g) ((l.R g.src).arr f)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((l.R g.tgt).arr f) ((l.L f.src).arr g))

theorem inter_symm (h : l.Inter g f) : l.Inter f g := by
  unfold Inter at *
  apply l.braid_cancel (X := f.tgt) (Y := g.tgt) (by simp) (by simp)
  rw [← comp_assoc, l.braidL, comp_assoc, l.braidR]
  conv => rhs; rw [← comp_assoc, l.braidR, comp_assoc, l.braidL]
  rw [← comp_assoc, ← h, comp_assoc]

def Slides (f : C.Arr) : Prop :=
  ∀ ⦃Y : C.Ob⦄ ⦃V⦄, V ≤ Y.full →
    ((l.R Y).arr f).map ((l.L f.src).cut V) ≤ (l.L f.tgt).cut V

theorem inter_of (slide : l.Slides f) (wire : ∀ g, w.Has g → l.Inter f g) (g) :
    l.Inter f g :=
  w.natural (l.L f.src) (l.L f.tgt) (fun Y => (l.R Y).arr f)
    (fun _ => by simp [Arr.on_iff]) wire (fun _ _ hv => slide hv) g

theorem slides_wire (wf : w.Has f) : l.Slides f := by
  intro Y V hv
  rw [l.right Y wf, l.cutL _ hv, l.cutL _ hv]
  exact l.slide wf hv

theorem inter_wire (wf : w.Has f) (g) : l.Inter f g := by
  refine l.inter_of (l.slides_wire wf) ?_ g
  intro a wa
  unfold Inter
  rw [l.right _ wf, l.right _ wf, l.arrL _ wa, l.arrL _ wa]
  exact l.interchange wf wa

theorem inter_of_slides (hf : l.Slides f) (g) : l.Inter f g :=
  l.inter_of hf (fun _ wa => l.inter_symm (l.inter_wire wa _)) g

end Lift
end Whiskering

end Conjectures.Bsd.SeedC03.Builder

end
end
end FromCatBuilderWhiskerLift

/- Cat.Builder.WireAction -/
noncomputable section FromCatBuilderWireAction

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr
namespace Wires
variable {C D : Sheet} (w : Wires C)
variable {f g a b : C.Arr} {U V : C.Cut} {X Y Z : C.Ob}

namespace Action
variable {w} (A : w.Action D)

theorem src_arr (wf : w.Has f) : (A.arr f).src = A.ob f.src := (A.laws.arr_on wf).src

theorem tgt_arr (wf : w.Has f) : (A.arr f).tgt = A.ob f.tgt := (A.laws.arr_on wf).tgt

theorem arr_par (p : f.Par g) (wf : w.Has f) (wg : w.Has g) :
    (A.arr f).Par (A.arr g) := by
  constructor
  · rw [A.src_arr wf, A.src_arr wg, p.src]
  · rw [A.tgt_arr wf, A.tgt_arr wg, p.tgt]

theorem cut_mono (h : U ≤ V) (hv : V ≤ X.full) : A.cut X U ≤ A.cut X V :=
  inf_eq_left.mp (by rw [← A.laws.cut_inf (h.trans hv) hv, inf_eq_left.mpr h])

theorem cut_le (hu : U ≤ X.full) : A.cut X U ≤ (A.ob X).full :=
  (A.cut_mono hu le_rfl).trans (A.laws.cut_full _).le

theorem cut_le_src (wf : w.Has f) (hu : U ≤ f.src.full) :
    A.cut f.src U ≤ (A.arr f).src.full := by
  rw [A.src_arr wf]; exact A.cut_le hu

theorem cut_ker (wf : w.Has f) : A.cut f.src f.ker = (A.arr f).ker := by
  rw [Arr.ker, A.laws.cut_comap wf bot_le, A.laws.cut_bot]; rfl

theorem surj (wf : w.Has f) (hu : U ≤ f.src.full) (hs : f.map U = f.tgt.full) :
    (A.arr f).map (A.cut f.src U) = (A.arr f).tgt.full := by
  rw [← A.laws.cut_map wf hu, hs, A.laws.cut_full, A.tgt_arr wf]

theorem exists_cover (wa : w.Has a) (wb : w.Has b) (h : Cover f U a b) :
    ∃ g, Cover g (A.cut a.src U) (A.arr a) (A.arr b) := by
  apply Cover.exists_of_ker _ (A.cut_le_src wa h.full)
    (A.surj wa h.full (by rw [h.surj, h.src]))
  · rw [← A.cut_ker wa, ← A.laws.cut_inf h.full a.ker_le_full, ← A.cut_ker wb, h.mid]
    exact A.cut_mono h.ker b.ker_le_full
  · rw [A.src_arr wa, A.src_arr wb, h.mid]

theorem cut_sup (hu : U ≤ X.full) (hv : V ≤ X.full) :
    A.cut X (U ⊔ V) = A.cut X U ⊔ A.cut X V := by
  have huv := sup_le hu hv
  refine le_antisymm ?_ (sup_le (A.cut_mono le_sup_left huv) (A.cut_mono le_sup_right huv))
  let p := X.fst X
  let q := X.snd X
  have wp : w.Has p := w.fst ..
  have wq : w.Has q := w.snd ..
  have par : p.Par q := ⟨rfl,rfl⟩
  have le : U ⊔ V ≤ (p + q).map (p.comap U ⊓ q.comap V) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Cut.mem_sup.mp hz
    rw [mem_map]
    refine ⟨X.zip X x y, ?_⟩
    rw [add_apply par]
    simpa [Cut.mem_inf, mem_comap, p, q, id_apply (hu hx), id_apply (hv hy)] using And.intro hx hy
  refine (A.cut_mono le (map_le_full ..)).trans ?_
  rw [A.laws.cut_map (w.add par wp wq) (inf_le_left.trans (p.comap_le_full _)),
    A.laws.arr_add par wp wq, src_add, A.laws.cut_inf (p.comap_le_full _) (q.comap_le_full _),
    A.laws.cut_comap wp hu, par.src, A.laws.cut_comap wq hv]
  rintro _ ⟨z,hz,rfl⟩
  rw [add_apply (A.arr_par par wp wq)]
  exact Cut.add_mem_sup hz.1.2 hz.2.2

end Action
end Wires

end Conjectures.Bsd.SeedC03.Builder

end
end
end FromCatBuilderWireAction

/- Cat.Builder.Extend -/
noncomputable section FromCatBuilderExtend

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr
namespace Wires
variable {C D : Sheet} (w : Wires C)
variable {f g a b : C.Arr} {U V : C.Cut} {X Y Z : C.Ob}

namespace Action
variable {w} (A : w.Action D)

def extArr (f : C.Arr) : D.Arr :=
  (A.exists_cover (w.fst ..) (w.snd ..) (Cover.graph f)).choose

theorem graph (f : C.Arr) : Cover (A.extArr f) (A.cut ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.src f.tgt)) f.graph)
    (A.arr (f.src.fst f.tgt)) (A.arr (f.src.snd f.tgt)) :=
  (A.exists_cover (w.fst ..) (w.snd ..) (Cover.graph f)).choose_spec

@[simp] theorem src_extArr (f : C.Arr) : (A.extArr f).src = A.ob f.src :=
  (A.graph f).src.symm.trans (A.tgt_arr (w.fst ..))

@[simp] theorem tgt_extArr (f : C.Arr) : (A.extArr f).tgt = A.ob f.tgt :=
  (A.graph f).tgt.symm.trans (A.tgt_arr (w.snd ..))

theorem test (wa : w.Has a) (wb : w.Has b) (h : Test f U a b) :
    Test (A.extArr f) (A.cut a.src U) (A.arr a) (A.arr b) := by
  refine ⟨?_, ?_, ?_, A.cut_le_src wa h.full, ?_⟩
  · rw [A.src_arr wa, A.src_arr wb, h.mid]
  · rw [A.tgt_arr wa, h.src, src_extArr]
  · rw [A.tgt_arr wb, h.tgt, tgt_extArr]
  have wp := w.pair h.mid wa wb
  have tgt : (a.pair b).tgt = f.src.plus f.tgt := by rw [tgt_pair, h.src, h.tgt]
  have map : (A.arr (a.pair b)).map (A.cut (a.pair b).src U) ≤
      A.cut ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.src f.tgt)) f.graph := by
    rw [← A.laws.cut_map wp h.full, tgt]
    exact A.cut_mono h.graph f.graph_le_full
  intro x hx
  have e := (A.graph f).eq _ (map ⟨x,hx,rfl⟩)
  have ef : (f.src.fst f.tgt).comp (a.pair b) = a := by
    rw [← h.src, ← h.tgt, Arr.fst_comp_pair]
  rw [← comp_apply (A.arr _) _ x, ← comp_apply (A.arr _) _ x,
    ← A.laws.arr_comp _ (w.fst ..) wp, ← A.laws.arr_comp _ (w.snd ..) wp,
    ef, snd_comp_pair h.src h.tgt h.mid] at e
  · exact e
  all_goals exact tgt

theorem cover (wa : w.Has a) (wb : w.Has b) (h : Cover f U a b) :
    Cover (A.extArr f) (A.cut a.src U) (A.arr a) (A.arr b) := by
  have t := A.test wa wb h.toTest
  refine ⟨t, ?_⟩
  rw [← t.src]
  exact A.surj wa h.full (by rw [h.surj, h.src])

theorem agrees (wf : w.Has f) : A.extArr f = A.arr f := by
  have h : Cover (A.extArr f) (A.cut f.src f.src.full)
      (A.arr f.src.id) (A.arr f) :=
    A.cover (w.id _) wf (Cover.self f)
  rw [A.laws.cut_full, A.laws.arr_id, ← A.src_arr wf] at h
  exact h.unique (Cover.self _).toTest

theorem extArr_par (p : f.Par g) : (A.extArr f).Par (A.extArr g) := by
  simp [Arr.par_iff, p.src, p.tgt]

theorem extArr_add (p : f.Par g) :
    A.extArr (f + g) = A.extArr f + A.extArr g := by
  obtain ⟨U,a,b,c,wa,wb,wc,q,h,k,L⟩ := w.add_cover p
  refine (A.cover wa (w.add q wb wc) L).ext (by simp [Arr.par_iff]) ?_
  intro x hx
  rw [add_apply (A.extArr_par p),
    (A.cover wa wb h).eq x hx, (A.cover wa wc k).eq x hx,
    A.laws.arr_add q wb wc, add_apply (A.arr_par q wb wc)]

theorem extArr_comp (mid : f.tgt = g.src) :
    A.extArr ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (A.extArr g) (A.extArr f)) := by
  obtain ⟨U,a,b,c,wa,wb,wc,h,k,L⟩ := w.comp_cover mid
  refine (A.cover wa wc L).ext (by simp [Arr.par_iff]) ?_
  intro x hx
  rw [comp_apply, (A.cover wa wb h).eq x hx]
  exact (A.test wb wc k).eq x (h.mid ▸ hx)

def extend : C.Map D where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := A.ob
  arr := A.extArr
  src_arr := A.src_extArr
  tgt_arr := A.tgt_extArr
  arr_id' X _ := (A.agrees (w.id X)).trans (A.laws.arr_id X)
  arr_add' _ _ p _ _ := A.extArr_add p
  arr_comp' _ _ mid _ _ _ := A.extArr_comp mid

instance : A.extend.Total := ⟨fun _ => trivial⟩

theorem cut_map_all (hu : U ≤ f.src.full) :
    A.cut f.tgt (f.map U) = (A.extArr f).map (A.cut f.src U) := by
  obtain ⟨V,a,b,wa,wb,h⟩ := w.exists_cover f
  have le : A.cut f.src U ≤ (A.extArr f).src.full := by
    rw [src_extArr]; exact A.cut_le hu
  rw [h.map hu, (A.cover wa wb h).map le, ← h.tgt,
    A.laws.cut_map wb (inf_le_left.trans (h.mid ▸ h.full)), ← h.mid,
    A.laws.cut_inf h.full (a.comap_le_full _),
    A.laws.cut_comap wa (h.src.symm ▸ hu), h.src]

theorem cut_comap_all (hu : U ≤ f.tgt.full) :
    A.cut f.src (f.comap U) = (A.extArr f).comap (A.cut f.tgt U) := by
  obtain ⟨V,a,b,wa,wb,h⟩ := w.exists_cover f
  rw [h.comap, (A.cover wa wb h).comap, ← h.src,
    A.laws.cut_map wa (inf_le_left.trans h.full),
    A.laws.cut_inf h.full (h.mid.symm ▸ b.comap_le_full U), h.mid,
    A.laws.cut_comap wb (h.tgt.symm ▸ hu), h.tgt]

def data : A.extend.PPData where
  cut := A.cut
  bot _ := A.laws.cut_bot _
  full _ := A.laws.cut_full _
  sup _ := A.cut_sup
  inf _ := A.laws.cut_inf
  map _ _ := A.cut_map_all
  comap _ _ := A.cut_comap_all

instance : A.extend.PP := A.data.pp

theorem extends_extend : A.Extends A.extend where
  ob _ := rfl
  arr := A.agrees
  cut hu := A.data.cut_eq trivial hu

end Action
end Wires

end Conjectures.Bsd.SeedC03.Builder

end
end
end FromCatBuilderExtend

/- Cat.Builder.WhiskerExist -/
noncomputable section FromCatBuilderWhiskerExist

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr

namespace Whiskering.Laws
variable {C : Sheet} {t : Whiskering C} {w : Wires C} (h : t.Laws w)

def action (h : t.Laws w) (X : C.Ob) : w.Action C where
  ob := t.prod X
  arr := t.left X
  cut := t.cyl X
  laws := h.act X

def link (Y X : C.Ob) : (h.action Y).extend.Link where
  src := X
  tgt := t.prod X Y
  dom := trivial
  iso := t.braid Y X
  iso_on := h.braid_on ..
  isIso := h.iso_braid ..

def rightMap (h : t.Laws w) (Y : C.Ob) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := t.prod X Y
  arr f := (h.link Y f.src).arr (h.link Y f.tgt) f
  src_arr _ := Map.Link.src_arr ..
  tgt_arr _ := Map.Link.tgt_arr ..
  arr_id' X _ := (h.link Y X).arr_id
  arr_add' f g p _ _ := by
    rw [← p.src, ← p.tgt]
    exact Map.Link.arr_add _ _ f.on_self p.symm
  arr_comp' g f mid _ _ _ := by
    rw [← mid]
    exact Map.Link.arr_comp _ _ _ f.on_self ⟨mid.symm,rfl⟩

instance (Y) : (h.rightMap Y).Total := ⟨fun _ => trivial⟩

def rightData (Y) : (h.rightMap Y).PPData where
  cut X := (h.link Y X).cut
  bot _ := Map.Link.cut_bot _
  full {X} _ := (h.link Y X).cut_full
  sup _ _ _ := Map.Link.cut_sup ..
  inf _ _ _ := Map.Link.cut_inf ..
  map {f _} _ _ _ := (h.link Y f.src).cut_map (h.link Y f.tgt) _ f.on_self
  comap {f _} _ _ _ := (h.link Y f.src).cut_comap (h.link Y f.tgt) _ f.on_self

instance (Y) : (h.rightMap Y).PP := (h.rightData Y).pp

theorem exists_lift : t.Laws w → Nonempty (t.Lift w) := fun h =>
  ⟨{
    toLaws := h
    L X := (h.action X).extend
    R := h.rightMap
    obL _ _ := rfl
    obR _ _ := rfl
    arrL X := (h.action X).extends_extend.arr
    arrR Y f := by
      change (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (t.braid _ _) (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((h.action Y).extend.arr f) ((t.braid _ _).inv))) = _
      rw [h.inv_braid]
    cutL X := (h.action X).extends_extend.cut
    cutR Y X U hu := by
      refine ((h.rightData Y).cut_eq trivial hu).trans ?_
      refine ((h.link Y X).cut_eq hu).trans ?_
      exact congrArg (t.braid Y X).map ((h.action Y).extends_extend.cut hu)
  }⟩

end Whiskering.Laws

end Conjectures.Bsd.SeedC03.Builder

end
end
end FromCatBuilderWhiskerExist
