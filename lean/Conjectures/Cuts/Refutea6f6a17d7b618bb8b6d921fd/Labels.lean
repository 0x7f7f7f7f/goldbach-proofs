import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.SheetReflection
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Tiles

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- Cat.Relabel -/
noncomputable section FromCatRelabel

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Arr Ob

structure Relabel (C : Sheet) (O : Type 1) where
  ob : O → C.Ob
  zero : O
  plus : O → O → O
  split : O → O → C.Arr
  full_zero : (ob zero).full = ⊥
  on_split (X Y) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (split X Y) (ob (plus X Y)) (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (ob X) (ob Y)))
  iso_split (X Y) : (split X Y).Iso

namespace Relabel
variable {C : Sheet} {O : Type 1} (r : Relabel C O)

theorem src_split (X Y) : (r.split X Y).src = r.ob (r.plus X Y) :=
  (r.on_split X Y).src

theorem tgt_split (X Y) : (r.split X Y).tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (r.ob X) (r.ob Y)) :=
  (r.on_split X Y).tgt

abbrev E (X : O) : Type 1 := (r.ob X).full.sg

private theorem split_inv_on (X Y : O) :
    (r.split X Y).inv.On ((r.ob X).plus (r.ob Y)) (r.ob (r.plus X Y)) :=
  ⟨(Arr.src_inv (r.split X Y)).trans (r.tgt_split X Y),
    (Arr.tgt_inv (r.split X Y)).trans (r.src_split X Y)⟩

private theorem split_zip (X Y : O) (x y : C.El) :
    r.split X Y ((r.split X Y).inv ((r.ob X).zip (r.ob Y) x y)) =
      (r.ob X).zip (r.ob Y) x y := by
  apply (r.iso_split X Y).apply_inv_apply
  rw [r.tgt_split X Y]
  exact Ob.zip_mem (X := r.ob X) (Y := r.ob Y) x y

def pair (X Y : O) : r.E X × r.E Y ≃+ r.E (r.plus X Y) where
  toFun z :=
    ⟨(r.split X Y).inv ((r.ob X).zip (r.ob Y) z.1 z.2), (r.split_inv_on X Y).apply_mem _⟩
  invFun z :=
    (⟨(r.ob X).fst (r.ob Y) (r.split X Y z),
      Ob.fst_mem (X := r.ob X) (Y := r.ob Y) (r.split X Y z)⟩,
     ⟨(r.ob X).snd (r.ob Y) (r.split X Y z),
      Ob.snd_mem (X := r.ob X) (Y := r.ob Y) (r.split X Y z)⟩)
  left_inv := by
    rintro ⟨x, y⟩
    have e := r.split_zip X Y x y
    apply Prod.ext
    · apply Subtype.ext
      exact (congrArg (fun z => (r.ob X).fst (r.ob Y) z) e).trans
        ((Ob.fst_zip (X := r.ob X) (Y := r.ob Y) x y).trans
          (Ob.id_apply (X := r.ob X) x.2))
    · apply Subtype.ext
      exact (congrArg (fun z => (r.ob X).snd (r.ob Y) z) e).trans
        ((Ob.snd_zip (X := r.ob X) (Y := r.ob Y) x y).trans
          (Ob.id_apply (X := r.ob Y) y.2))
  right_inv z := by
    apply Subtype.ext
    have hz : (z : C.El) ∈ (r.split X Y).src.full := by
      rw [r.src_split X Y]
      exact z.2
    have e := Ob.unzip (X := r.ob X) (Y := r.ob Y) (r.split X Y z)
      ((r.on_split X Y).apply_mem z)
    exact (congrArg (fun w => (r.split X Y).inv w) e).trans
      ((r.iso_split X Y).inv_apply_apply hz)
  map_add' a b := by
    apply Subtype.ext
    have e := Ob.zip_add (X := r.ob X) (Y := r.ob Y) a.1 b.1 a.2 b.2
    exact (congrArg (fun w => (r.split X Y).inv w) e).trans
      (map_add (r.split X Y).inv.run _ _)

def wire (X Y : O) : AddSubgroup (r.E X →+ r.E Y) := by
  refine ⟨⟨⟨{a | ∃ f : C.Arr, f.On (r.ob X) (r.ob Y) ∧
    ∀ x : r.E X, f x = (a x : C.El)}, ?_⟩, ?_⟩, ?_⟩
  · rintro a b ⟨f, hf, ef⟩ ⟨g, hg, eg⟩
    exact ⟨f + g, ⟨hf.src, hf.tgt⟩, fun x =>
      (Arr.add_apply (hf.par hg) x).trans (congrArg₂ (· + ·) (ef x) (eg x))⟩
  · exact ⟨(r.ob X).zero (r.ob Y), ⟨rfl, rfl⟩, fun _ => rfl⟩
  · rintro a ⟨f, hf, e⟩
    exact ⟨-f, hf.neg, fun x => (Arr.neg_apply f x).trans (congrArg Neg.neg (e x))⟩

def good {X : O} (P : AddSubgroup (r.E X)) : Prop :=
  ∃ U : C.Cut, U ≤ (r.ob X).full ∧ ∀ x : r.E X, x ∈ P ↔ (x : C.El) ∈ U

def raw : Builder.Raw O r.E where
  zero := r.zero
  plus := r.plus
  pair := r.pair
  wire := r.wire
  good := r.good
  zero_subsingleton := by
    have h (x : r.E r.zero) : (x : C.El) = 0 := by
      apply Cut.mem_bot.mp
      rw [← r.full_zero]
      exact x.2
    exact ⟨fun x y => Subtype.ext ((h x).trans (h y).symm)⟩
  wire_id X :=
    ⟨(r.ob X).id, ⟨rfl, rfl⟩, fun x => Ob.id_apply (X := r.ob X) x.2⟩
  wire_comp := by
    rintro _ _ _ _ b ⟨f, hf, ef⟩ ⟨g, hg, eg⟩
    exact ⟨f.comp g, hf.comp hg, fun x =>
      (congrArg (fun z => f z) (eg x)).trans (ef (b x))⟩
  wire_fst X Y :=
    ⟨((r.ob X).fst (r.ob Y)).comp (r.split X Y), ⟨r.src_split X Y, rfl⟩, fun _ => rfl⟩
  wire_snd X Y :=
    ⟨((r.ob X).snd (r.ob Y)).comp (r.split X Y), ⟨r.src_split X Y, rfl⟩, fun _ => rfl⟩
  wire_inl X Y :=
    ⟨(r.split X Y).inv.comp ((r.ob X).inl (r.ob Y)),
      ⟨rfl, (r.split_inv_on X Y).tgt⟩, fun x =>
      congrArg (fun z => (r.split X Y).inv z)
        (Ob.zip_zero_right (X := r.ob X) (Y := r.ob Y) x).symm⟩
  wire_inr X Y :=
    ⟨(r.split X Y).inv.comp ((r.ob X).inr (r.ob Y)),
      ⟨rfl, (r.split_inv_on X Y).tgt⟩, fun y =>
      congrArg (fun z => (r.split X Y).inv z)
        (Ob.zip_zero_left (X := r.ob X) (Y := r.ob Y) y).symm⟩
  good_top X := ⟨(r.ob X).full, le_rfl, fun x => ⟨fun _ => x.2, fun _ => trivial⟩⟩
  good_bot X := by
    refine ⟨⊥, bot_le, fun x => ?_⟩
    rw [AddSubgroup.mem_bot, Cut.mem_bot]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  good_inf := by
    rintro X P Q ⟨U, hu, e⟩ ⟨V, _, e'⟩
    exact ⟨U ⊓ V, inf_le_left.trans hu, fun x => and_congr (e x) (e' x)⟩
  good_map := by
    rintro X Y a P ⟨f, hf, ef⟩ ⟨U, hu, e⟩
    have bound : f.map U ≤ (r.ob Y).full := by
      rw [← hf.tgt]
      exact f.map_le_full U
    refine ⟨f.map U, bound, fun y => ?_⟩
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (e x).mp hx, ef x⟩
    · rintro ⟨x, hx, eq⟩
      let z : r.E X := ⟨x, hu hx⟩
      exact ⟨z, (e z).mpr hx, Subtype.ext ((ef z).symm.trans eq)⟩
  good_comap := by
    rintro X Y a Q ⟨f, hf, ef⟩ ⟨V, _, e⟩
    have bound : f.comap V ≤ (r.ob X).full := by
      rw [← hf.src]
      exact f.comap_le_full V
    refine ⟨f.comap V, bound, fun x => ?_⟩
    rw [Arr.mem_comap, ef x, hf.src,
      and_iff_right (show (x : C.El) ∈ (r.ob X).full from x.2)]
    exact e (a x)

def sheet : Sheet := r.raw.sheet

def obj (X : O) : r.sheet.Ob := X
def lab (X : r.sheet.Ob) : O := X

@[simp] theorem obj_lab (X : r.sheet.Ob) : r.obj (r.lab X) = X := rfl
@[simp] theorem lab_obj (X : O) : r.lab (r.obj X) = X := rfl
theorem obj_zero : r.obj r.zero = 0 := rfl
theorem obj_plus (X Y) : r.obj (r.plus X Y) = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (r.obj X) (r.obj Y)) := rfl
theorem lab_zero : r.lab 0 = r.zero := rfl
theorem lab_plus (X Y) : r.lab ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)) = r.plus (r.lab X) (r.lab Y) := rfl

def el (X : O) : r.sheet.El →+ C.El :=
  (r.ob X).full.sg.subtype.comp (r.raw.eval X)

theorem el_single (X : O) (x : r.E X) :
    r.el X (r.raw.single X x) = x :=
  congrArg Subtype.val (r.raw.eval_single X x)

theorem mem_of_eval (X : O) (U : r.sheet.Cut) {x : r.sheet.El}
    (hx : x ∈ (r.obj X).full) :
    r.raw.eval X x ∈ r.raw.piece X U ↔ x ∈ U := by
  erw [r.raw.mem_piece, r.raw.single_eval_of_mem (A := X) hx]
  exact Iff.rfl

theorem adm_el (X : O) {U : r.sheet.Cut} (hu : U ≤ (r.obj X).full) :
    C.adm (U.sg.map (r.el X)) := by
  obtain ⟨V,hV,e⟩ := r.raw.piece_good X U
  suffices U.sg.map (r.el X) = V.sg by
    rw [this]
    exact V.adm
  apply AddSubgroup.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (e (r.raw.eval X x)).mp ((r.mem_of_eval X U (hu hx)).mpr hx)
  · intro hy
    let z : r.E X := ⟨y, hV hy⟩
    exact ⟨r.raw.single X z, (r.raw.mem_piece X U z).mp ((e z).mpr hy), r.el_single X z⟩

theorem exists_cut (X : O) (V : C.Cut) (hv : V ≤ (r.ob X).full) :
    ∃ U : r.sheet.Cut, U ≤ (r.obj X).full ∧
      ∀ x ∈ (r.obj X).full, x ∈ U ↔ r.el X x ∈ V := by
  let P := V.sg.comap (r.ob X).full.sg.subtype
  have h : r.raw.good (A := X) P := ⟨V,hv,fun _ => Iff.rfl⟩
  refine ⟨r.raw.cut P h, r.raw.cut_le h, fun x hx => ?_⟩
  apply (r.mem_of_eval X (r.raw.cut P h) hx).symm.trans
  change r.raw.eval X x ∈ r.raw.piece X (r.raw.cut P h) ↔ r.raw.eval X x ∈ P
  rw [r.raw.piece_cut P h]

theorem el_zip (X Y : O) (x y : r.sheet.El) :
    r.split X Y (r.el (r.plus X Y) ((r.obj X).zip (r.obj Y) x y)) =
      (r.ob X).zip (r.ob Y) (r.el X x) (r.el Y y) := by
  have h : (r.obj X).zip (r.obj Y) x y =
      r.raw.single (r.plus X Y) (r.pair X Y (r.raw.eval X x, r.raw.eval Y y)) :=
    r.raw.obj_zip X Y x y
  rw [h, r.el_single]
  exact r.split_zip X Y (r.el X x) (r.el Y y)

def copy : ElCopy r.sheet C where
  ob := r.ob
  el := r.el
  split := r.split
  el_mem {X x} _ := (r.raw.eval X x).2
  inj {X x y} hx hy e := by
    have h : r.raw.eval X x = r.raw.eval X y := Subtype.ext e
    exact (r.raw.single_eval_of_mem (A := X) hx).symm.trans
      ((congrArg (r.raw.single X) h).trans (r.raw.single_eval_of_mem (A := X) hy))
  surj {X y} hy :=
    let z : r.E X := ⟨y, hy⟩
    ⟨r.raw.single X z, r.raw.single_mem X z, r.el_single X z⟩
  adm {X U} hu := r.adm_el X hu
  on_split := r.on_split
  iso_split := r.iso_split
  zip {X Y x y} _ _ := r.el_zip X Y x y

def F : r.sheet.Map C := r.copy.F

instance : r.F.Total := inferInstanceAs r.copy.F.Total
instance : r.F.PP := inferInstanceAs r.copy.F.PP
instance : r.F.Embeds := r.copy.embeds r.exists_cut

theorem F_ob (X : r.sheet.Ob) : r.F.ob X = r.ob (r.lab X) := rfl
theorem F_ob_obj (X : O) : r.F.ob (r.obj X) = r.ob X := rfl

theorem F_fst (X Y : r.sheet.Ob) :
    r.F.arr (X.fst Y) =
      (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((r.F.ob X).fst (r.F.ob Y)) (r.split (r.lab X) (r.lab Y))) :=
  r.copy.F_fst X Y

theorem F_snd (X Y : r.sheet.Ob) :
    r.F.arr (X.snd Y) =
      (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((r.F.ob X).snd (r.F.ob Y)) (r.split (r.lab X) (r.lab Y))) :=
  r.copy.F_snd X Y

theorem isEquiv
    (h : ∀ Y : C.Ob, ∃ (X : O) (f : C.Arr), ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f (r.ob X) Y)) ∧ f.Iso) :
    r.F.IsEquiv where
  ess_surj Y := by
    obtain ⟨X,f,hf,hi⟩ := h Y
    exact ⟨⟨r.obj X, Y, trivial, f, hf, hi⟩, rfl⟩

theorem isEquiv_of_surjective (h : Function.Surjective r.ob) :
    r.F.IsEquiv := by
  apply r.isEquiv
  intro Y
  obtain ⟨X,rfl⟩ := h Y
  exact ⟨X, (r.ob X).id, ⟨rfl, rfl⟩, Ob.iso_id (r.ob X)⟩

theorem strictAdd (h₀ : r.ob r.zero = 0)
    (hs : ∀ X Y, r.split X Y = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (r.ob X) (r.ob Y))).id) :
    r.F.StrictAdd :=
  r.copy.strictAdd h₀ hs

end Relabel
end Conjectures.Bsd.SeedC03.Sheet

end
end
end FromCatRelabel

/- Cat.Maps.TensorLift -/
noncomputable section FromCatMapsTensorLift

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr
variable {C D : Sheet} [Monoid C.Ob] [D.Tensor]

namespace Splits
variable {F : C.Map D} (s : Splits F.Dom F.ob)

class Liftable : Prop where
  mul (f g : C.Arr) :
    ∃ h : C.Arr, h.On (f.src * g.src) (f.tgt * g.tgt) ∧
      F.arr h = (s.split f.tgt g.tgt).inv.comp
        ((F.arr f * F.arr g).comp (s.split f.src g.src))
  swap (X Y : C.Ob) :
    ∃ h : C.Arr, h.On (X * Y) (Y * X) ∧
      F.arr h = (s.split Y X).inv.comp (((F.ob X).swap (F.ob Y)).comp (s.split X Y))

instance [F.Total] [F.Full] : s.Liftable where
  mul f g := by
    apply F.arr_surjT
    exact ⟨s.src_split f.src g.src,
      (Arr.tgt_inv (s.split f.tgt g.tgt)).trans (s.src_split f.tgt g.tgt)⟩
  swap X Y := by
    apply F.arr_surjT
    exact ⟨s.src_split X Y, (Arr.tgt_inv (s.split Y X)).trans (s.src_split Y X)⟩

def mulArr (f g : C.Arr) : C.Arr :=
  F.liftArr (f.src * g.src) (f.tgt * g.tgt)
    ((s.split f.tgt g.tgt).inv.comp ((F.arr f * F.arr g).comp (s.split f.src g.src)))

def swapArr (X Y : C.Ob) : C.Arr :=
  F.liftArr (X * Y) (Y * X)
    ((s.split Y X).inv.comp (((F.ob X).swap (F.ob Y)).comp (s.split X Y)))

theorem src_mulArr (f g : C.Arr) : (s.mulArr f g).src = f.src * g.src :=
  F.src_liftArr ..
theorem tgt_mulArr (f g : C.Arr) : (s.mulArr f g).tgt = f.tgt * g.tgt :=
  F.tgt_liftArr ..
theorem src_swapArr (X Y : C.Ob) : (s.swapArr X Y).src = X * Y :=
  F.src_liftArr ..
theorem tgt_swapArr (X Y : C.Ob) : (s.swapArr X Y).tgt = Y * X :=
  F.tgt_liftArr ..

private theorem mulArr_on {f g : C.Arr} {X Y X' Y' : C.Ob}
    (hf : f.On X X') (hg : g.On Y Y') : (s.mulArr f g).On (X * Y) (X' * Y') :=
  ⟨(s.src_mulArr f g).trans (congrArg₂ (· * ·) hf.src hg.src),
    (s.tgt_mulArr f g).trans (congrArg₂ (· * ·) hf.tgt hg.tgt)⟩

variable [F.Total] [s.Liftable]

theorem natural_mulArr (f g : C.Arr) :
    (F.arr f * F.arr g).comp (s.split f.src g.src) =
      (s.split f.tgt g.tgt).comp (F.arr (s.mulArr f g)) := by
  have iso := s.split_iso f.tgt g.tgt (F.dom_all _) (F.dom_all _)
  have mid : ((F.arr f * F.arr g).comp (s.split f.src g.src)).tgt =
      (s.split f.tgt g.tgt).tgt := by
    rw [Arr.tgt_comp, Arr.tgt_mul, F.tgt_arr, F.tgt_arr, s.tgt_split]
  rw [mulArr, F.arr_liftArr_of_exists (Liftable.mul (s := s) f g),
    ← Arr.comp_assoc, iso.comp_inv, Arr.id_comp mid]

theorem natural_swapArr (X Y : C.Ob) :
    ((F.ob X).swap (F.ob Y)).comp (s.split X Y) =
      (s.split Y X).comp (F.arr (s.swapArr X Y)) := by
  have iso := s.split_iso Y X (F.dom_all _) (F.dom_all _)
  have mid : (((F.ob X).swap (F.ob Y)).comp (s.split X Y)).tgt =
      (s.split Y X).tgt := by
    rw [Arr.tgt_comp, Ob.tgt_swap, s.tgt_split]
  rw [swapArr, F.arr_liftArr_of_exists (Liftable.swap (s := s) X Y),
    ← Arr.comp_assoc, iso.comp_inv, Arr.id_comp mid]

theorem arr_mulArr (l m n p : F.Link) {f g : C.Arr}
    (hf : f.On l.src n.src) (hg : g.On m.src p.src) :
    (s.mul l m).arr (s.mul n p) (s.mulArr f g) = l.arr n f * m.arr p g := by
  apply (s.arr_mul_iff l m n p hf hg (s.mulArr_on hf hg)).mpr
  rw [← hf.src, ← hf.tgt, ← hg.src, ← hg.tgt]
  exact s.natural_mulArr f g

theorem arr_swapArr (l m : F.Link) {X Y} (h : X = l.src) (k : Y = m.src) :
    (s.mul l m).arr (s.mul m l) (s.swapArr X Y) = l.tgt.swap m.tgt := by
  subst X Y
  have onSwap : (s.swapArr l.src m.src).On (l.src * m.src) (m.src * l.src) :=
    ⟨s.src_swapArr _ _, s.tgt_swapArr _ _⟩
  exact (s.arr_swap_iff l m onSwap).mpr (s.natural_swapArr l.src m.src)

-- Keep both endpoints with an arrow equality. Reassociating a link then
-- transports the typing proof and the equality in a single rewrite.
private structure LinkView (l m : F.Link) (f : C.Arr) (a : D.Arr) : Prop where
  typed : f.On l.src m.src
  eq_arr : l.arr m f = a

section
variable {l m n p : F.Link} {f g : C.Arr} {a b : D.Arr}

private theorem image_on (v : LinkView l m f a) : a.On l.tgt m.tgt := by
  rw [← v.eq_arr]
  exact Link.arr_on l m f

private theorem view_link {X Y : C.Ob} (h : f.On X Y) :
    LinkView (F.link X) (F.link Y) f ((F.link X).arr (F.link Y) f) :=
  ⟨⟨h.src.trans (F.src_link (F.dom_all X)).symm,
    h.tgt.trans (F.src_link (F.dom_all Y)).symm⟩, rfl⟩

private theorem view_id (l : F.Link) {X : C.Ob} (e : X = l.src) :
    LinkView l l X.id l.tgt.id :=
  ⟨⟨e, e⟩, Link.arr_id_of l e⟩

private theorem view_add (u : LinkView l m f a) (v : LinkView l m g b) :
    LinkView l m (f + g) (a + b) :=
  ⟨⟨u.typed.src, u.typed.tgt⟩,
    (Link.arr_add l m u.typed v.typed).trans (congrArg₂ (· + ·) u.eq_arr v.eq_arr)⟩

private theorem view_comp (v : LinkView m n g b) (u : LinkView l m f a) :
    LinkView l n (g.comp f) (b.comp a) :=
  ⟨v.typed.comp u.typed,
    (Link.arr_comp l m n u.typed v.typed).trans (congrArg₂ Arr.comp v.eq_arr u.eq_arr)⟩

private theorem view_mul (u : LinkView l n f a) (v : LinkView m p g b) :
    LinkView (s.mul l m) (s.mul n p) (s.mulArr f g) (a * b) :=
  ⟨s.mulArr_on u.typed v.typed,
    (s.arr_mulArr l m n p u.typed v.typed).trans (congrArg₂ (· * ·) u.eq_arr v.eq_arr)⟩

private theorem view_swap (l m : F.Link) {X Y : C.Ob} (e : X = l.src) (d : Y = m.src) :
    LinkView (s.mul l m) (s.mul m l) (s.swapArr X Y) (l.tgt.swap m.tgt) :=
  ⟨⟨(s.src_swapArr X Y).trans (congrArg₂ (· * ·) e d),
     (s.tgt_swapArr X Y).trans (congrArg₂ (· * ·) d e)⟩,
    s.arr_swapArr l m e d⟩

private theorem view_inj [F.Faithful] (u : LinkView l m f a) (v : LinkView l m g b)
    (e : a = b) : f = g :=
  (Link.arr_inj l m u.typed v.typed).mp (u.eq_arr.trans (e.trans v.eq_arr.symm))

end

variable [F.Faithful]

theorem mulArr_assoc (f g h : C.Arr) :
    s.mulArr (s.mulArr f g) h = s.mulArr f (s.mulArr g h) := by
  have a := view_link (F := F) f.on_self
  have b := view_link (F := F) g.on_self
  have c := view_link (F := F) h.on_self
  have lhs := s.view_mul (s.view_mul a b) c
  rw [s.mul_assoc, s.mul_assoc] at lhs
  exact view_inj lhs (s.view_mul a (s.view_mul b c)) (Semigroup.mul_assoc _ _ _)

private theorem one_mulArr (f : C.Arr) : s.mulArr (1 : C.Ob).id f = f := by
  have a := view_link (F := F) f.on_self
  have lhs := s.view_mul (view_id s.one s.src_one.symm) a
  rw [s.one_mul, s.one_mul, s.tgt_one, Ob.id_one, Monoid.one_mul] at lhs
  exact view_inj lhs a rfl

private theorem mulArr_one (f : C.Arr) : s.mulArr f (1 : C.Ob).id = f := by
  have a := view_link (F := F) f.on_self
  have lhs := s.view_mul a (view_id s.one s.src_one.symm)
  rw [s.mul_one, s.mul_one, s.tgt_one, Ob.id_one, Monoid.mul_one] at lhs
  exact view_inj lhs a rfl

private theorem id_mulArr (X Y : C.Ob) :
    (X * Y).id = s.mulArr X.id Y.id := by
  let x := F.link X
  let y := F.link Y
  have ex : X = x.src := (F.src_link (F.dom_all X)).symm
  have ey : Y = y.src := (F.src_link (F.dom_all Y)).symm
  have e : X * Y = (s.mul x y).src := congrArg₂ (· * ·) ex ey
  exact view_inj (view_id (s.mul x y) e) (s.view_mul (view_id x ex) (view_id y ey))
    (Ob.id_mul x.tgt y.tgt)

private theorem comp_mulArr_comp {f g h k : C.Arr} (gf : g.tgt = f.src) (kh : k.tgt = h.src) :
    s.mulArr (f.comp g) (h.comp k) = (s.mulArr f h).comp (s.mulArr g k) := by
  have vf := view_link (F := F) f.on_self
  have vg := view_link (F := F) (show g.On g.src f.src from ⟨rfl, gf⟩)
  have vh := view_link (F := F) h.on_self
  have vk := view_link (F := F) (show k.On k.src h.src from ⟨rfl, kh⟩)
  exact view_inj (s.view_mul (view_comp vf vg) (view_comp vh vk))
    (view_comp (s.view_mul vf vh) (s.view_mul vg vk))
    (Arr.comp_mul_comp ((image_on vg).tgt.trans (image_on vf).src.symm)
      ((image_on vk).tgt.trans (image_on vh).src.symm))

private theorem add_mulArr {f g : C.Arr} (p : f.Par g) (h : C.Arr) :
    s.mulArr (f + g) h = s.mulArr f h + s.mulArr g h := by
  have vf := view_link (F := F) (show f.On g.src g.tgt from p)
  have vg := view_link (F := F) g.on_self
  have vh := view_link (F := F) h.on_self
  exact view_inj (s.view_mul (view_add vf vg) vh)
    (view_add (s.view_mul vf vh) (s.view_mul vg vh))
    (Arr.add_mul_arr ((image_on vf).par (image_on vg)) _)

private theorem swapArr_swap (X Y : C.Ob) :
    (s.swapArr X Y).comp (s.swapArr Y X) = (Y * X).id := by
  let x := F.link X
  let y := F.link Y
  have ex : X = x.src := (F.src_link (F.dom_all X)).symm
  have ey : Y = y.src := (F.src_link (F.dom_all Y)).symm
  have e : Y * X = (s.mul y x).src := congrArg₂ (· * ·) ey ex
  exact view_inj (view_comp (s.view_swap x y ex ey) (s.view_swap y x ey ex))
    (view_id (s.mul y x) e) (Ob.swap_swap x.tgt y.tgt)

private theorem swapArr_nat (f g : C.Arr) :
    (s.swapArr f.tgt g.tgt).comp (s.mulArr f g) =
      (s.mulArr g f).comp (s.swapArr f.src g.src) := by
  have vf := view_link (F := F) f.on_self
  have vg := view_link (F := F) g.on_self
  have src := s.view_swap (F.link f.src) (F.link g.src) vf.typed.src vg.typed.src
  have tgt := s.view_swap (F.link f.tgt) (F.link g.tgt) vf.typed.tgt vg.typed.tgt
  exact view_inj (view_comp tgt (s.view_mul vf vg)) (view_comp (s.view_mul vg vf) src)
    (Ob.swap_nat_on (image_on vf) (image_on vg))

private theorem swapArr_mul (X Y Z : C.Ob) :
    s.swapArr (X * Y) Z =
      (s.mulArr (s.swapArr X Z) Y.id).comp (s.mulArr X.id (s.swapArr Y Z)) := by
  let x := F.link X
  let y := F.link Y
  let z := F.link Z
  have ex : X = x.src := (F.src_link (F.dom_all X)).symm
  have ey : Y = y.src := (F.src_link (F.dom_all Y)).symm
  have ez : Z = z.src := (F.src_link (F.dom_all Z)).symm
  have exy : X * Y = (s.mul x y).src := congrArg₂ (· * ·) ex ey
  have left := s.view_mul (s.view_swap x z ex ez) (view_id y ey)
  have right := s.view_mul (view_id x ex) (s.view_swap y z ey ez)
  -- Match the two intermediate links at x * (z * y).
  rw [s.mul_assoc x z y, s.mul_assoc z x y] at left
  rw [← s.mul_assoc x y z] at right
  exact view_inj (s.view_swap (s.mul x y) z exy ez) (view_comp left right)
    (Ob.swap_mul_left x.tgt y.tgt z.tgt)

abbrev liftTensor : C.Tensor where
  arrMonoid := {
    mul := s.mulArr
    one := (1 : C.Ob).id
    mul_assoc := s.mulArr_assoc
    one_mul := s.one_mulArr
    mul_one := s.mulArr_one
  }
  braid := s.swapArr
  src_mul := s.src_mulArr
  tgt_mul := s.tgt_mulArr
  id_one := rfl
  id_mul := s.id_mulArr
  comp_mul_comp {f g h k} gf kh := s.comp_mulArr_comp (f := f) (g := g) (h := h) (k := k) gf kh
  addMul {f g} p h := s.add_mulArr (f := f) (g := g) p h
  braid_on X Y := ⟨s.src_swapArr X Y, s.tgt_swapArr X Y⟩
  braid_braid := s.swapArr_swap
  braid_nat := s.swapArr_nat
  braid_mul := s.swapArr_mul

abbrev liftSym : let := s.liftTensor; F.Sym := by
  let := s.liftTensor
  exact {
    toSplits := s
    natural f g _ _ _ _ := s.natural_mulArr f g
    swap X Y _ _ := s.natural_swapArr X Y
  }

end Splits

section
variable (F : C.Map D) [F.Total]
    (one : F.ob 1 = 1)
    (mul : ∀ X Y, F.ob (X * Y) = F.ob X * F.ob Y)

def strictSplits (one : F.ob 1 = 1) (mul : ∀ X Y, F.ob (X * Y) = F.ob X * F.ob Y) :
    Splits F.Dom F.ob where
  dom_one := F.dom_all _
  dom_mul _ _ := F.dom_all _
  unit := 1
  split X Y := (F.ob X * F.ob Y).id
  unit_on := ⟨(Arr.src_one (C := D)).trans one.symm, Arr.tgt_one⟩
  split_on X Y := ⟨(mul X Y).symm, rfl⟩
  unit_iso := Arr.iso_one
  split_iso X Y _ _ := Ob.iso_id (F.ob X * F.ob Y)
  split_one_mul X _ := by
    simp only [one, Monoid.one_mul]
    exact Arr.id_comp (Ob.tgt_id (F.ob X))
  split_mul_one X _ := by
    simp only [one, Monoid.mul_one]
    exact Arr.id_comp (Ob.tgt_id (F.ob X))
  split_assoc _ _ _ _ _ _ := by
    simp only [mul, ← Ob.id_mul, Semigroup.mul_assoc]

theorem strictSplits_liftable
    (a : ∀ f g : C.Arr, ∃ h : C.Arr, h.On (f.src * g.src) (f.tgt * g.tgt) ∧
      F.arr h = F.arr f * F.arr g)
    (b : ∀ X Y, ∃ h : C.Arr, h.On (X * Y) (Y * X) ∧ F.arr h = (F.ob X).swap (F.ob Y)) :
    (F.strictSplits one mul).Liftable := by
  have inv_id (Z : D.Ob) : Z.id.inv = Z.id :=
    (Ob.iso_id Z).inv_eq_of_right (g := Z.id) rfl (Arr.id_comp (Ob.tgt_id Z))
  have id_conjugate {X Y : D.Ob} {f : D.Arr} (hf : f.On X Y) :
      Y.id.inv.comp (f.comp X.id) = f := by
    rw [inv_id, Arr.comp_id hf.src, Arr.id_comp hf.tgt]
  constructor
  · intro f g
    obtain ⟨h, hh, e⟩ := a f g
    exact ⟨h, hh, e.trans (id_conjugate ((F.arr_on f.on_self).mul (F.arr_on g.on_self))).symm⟩
  · intro X Y
    obtain ⟨h, hh, e⟩ := b X Y
    exact ⟨h, hh, e.trans (id_conjugate (Ob.swap_on (F.ob X) (F.ob Y))).symm⟩

theorem strictSplits_strictMul [F.Faithful] [(F.strictSplits one mul).Liftable] :
    letI := (F.strictSplits one mul).liftTensor
    let := (F.strictSplits one mul).liftSym
    F.StrictMul :=
  let := (F.strictSplits one mul).liftTensor
  let := (F.strictSplits one mul).liftSym
  ⟨rfl, fun _ _ _ _ => rfl⟩

end

end Conjectures.Bsd.SeedC03.Sheet.Map

end
end
end FromCatMapsTensorLift
