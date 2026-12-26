import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.SheetSlices
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Preadd

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- Cat.Abel.Defs -/
noncomputable section FromCatAbelDefs

section

namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D E : Sheet}

class Spans (j : C.Map D) : Prop where
  presents (A : D.Ob) : ∃ X, j.Dom X ∧ ∃ P i p,
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.On i P (j.ob X))) ∧ i.Mono ∧ ((Conjectures.Bsd.SeedC03.Sheet.Arr.On p P A)) ∧ p.Epi

theorem presents (j : C.Map D) [j.Spans] (A : D.Ob) : ∃ X, j.Dom X ∧ ∃ P i p,
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.On i P (j.ob X))) ∧ i.Mono ∧ ((Conjectures.Bsd.SeedC03.Sheet.Arr.On p P A)) ∧ p.Epi :=
  Spans.presents A

class FlatImage [D.Tensor] (j : C.Map D) : Prop where
  flat_sub {X : C.Ob} {P : D.Ob} {i : D.Arr} :
    j.Dom X → ((Conjectures.Bsd.SeedC03.Sheet.Arr.On i P (j.ob X))) → i.Mono → P.Flat

instance [D.Tensor] [D.Biexact] (j : C.Map D) : j.FlatImage where
  flat_sub _ _ _ := Biexact.flat _

structure ExtendsAlong (H : D.Map E) (j : C.Map D) (F : C.Map E)
    [H.PP] [j.PP] [F.PP] : Prop where
  dom {X} : j.Dom X → F.Dom X
  ob (X) : j.Dom X → H.ob (j.ob X) = F.ob X
  arr (f : C.Arr) : j.Dom f.src → j.Dom f.tgt → H.arr (j.arr f) = F.arr f
  cut (X) : j.Dom X → ∀ U, U ≤ X.full → H.cut (j.cut U) = F.cut U

structure ExtendsSymAlong [C.Tensor] [D.Tensor] [E.Tensor]
    (H : D.Map E) (j : C.Map D) (F : C.Map E) [H.Sym] [j.Sym] [F.Sym] : Prop where
  unit : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp H.unit (H.arr j.unit)) = F.unit
  split (X Y) : j.Dom X → j.Dom Y →
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (H.split (j.ob X) (j.ob Y)) (H.arr (j.split X Y))) = F.split X Y

structure GeneratorIso (j : C.Map D) (H K : D.Map E) [H.PP] [K.PP]
    (a : C.Ob → E.Arr) : Prop where
  on (X) : j.Dom X → ((Conjectures.Bsd.SeedC03.Sheet.Arr.On (a X) (H.ob (j.ob X)) (K.ob (j.ob X))))
  iso (X) : j.Dom X → (a X).Iso
  natural (f : C.Arr) : j.Dom f.src → j.Dom f.tgt →
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.arr (j.arr f)) (a f.src)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (a f.tgt) (H.arr (j.arr f)))
  cuts (X) : j.Dom X → ∀ U, U ≤ (j.ob X).full →
    (a X).map (H.cut U) = K.cut U

end Conjectures.Bsd.SeedC03.Sheet.Map

end
end FromCatAbelDefs

/- Cat.Abel.Tile -/
noncomputable section FromCatAbelTile

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

structure Tile (C : Sheet) where
  X : C.Ob
  hi : C.Cut
  lo : C.Cut
  led : lo ≤ hi
  bound : hi ≤ X.full

namespace Tile

variable {C : Sheet} (I J : Tile C)

lemma ext {x y : Tile C} (e : x.X = y.X) (u : x.hi = y.hi) (v : x.lo = y.lo) : x = y := by
  cases x
  cases y
  simp only [Tile.mk.injEq]
  exact ⟨e, u, v⟩

lemma low : I.lo ≤ I.X.full := I.led.trans I.bound

def sub (X : C.Ob) (U : C.Cut) (h : U ≤ X.full) : Tile C :=
  ⟨X, U, ⊥, bot_le, h⟩

def all (X : C.Ob) : Tile C := sub X X.full le_rfl

@[simp] lemma all_X (X : C.Ob) : (all X).X = X := rfl
@[simp] lemma all_hi (X : C.Ob) : (all X).hi = X.full := rfl
@[simp] lemma all_lo (X : C.Ob) : (all X).lo = ⊥ := rfl

instance : HasPlus (Tile C) := ⟨fun i j =>
  ⟨_, i.X.box j.X i.hi j.hi, i.X.box j.X i.lo j.lo,
    box_mono i.led j.led, box_le_full ..⟩⟩

@[simp] lemma plus_X : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)).X = (I.X.plus J.X) := rfl
lemma plus_hi : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)).hi = I.X.box J.X I.hi J.hi := rfl
lemma plus_lo : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)).lo = I.X.box J.X I.lo J.lo := rfl

lemma all_plus (X Y : C.Ob) : all ((X.plus Y)) = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (all X) (all Y)) := by
  apply Tile.ext <;> simp [plus_hi, plus_lo]

lemma all_injective : Function.Injective (all (C := C)) :=
  fun _ _ h => congrArg Tile.X h

end Tile

variable {C : Sheet}

structure Leg (I J : Tile C) (a : C.Arr) : Prop where
  on : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a I.X J.X)
  hi : a.map I.hi ≤ J.hi

structure Carries (I J : Tile C) (a : C.Arr) : Prop extends Leg I J a where
  lo : a.map I.lo ≤ J.lo

variable {I J K : Tile C} {a b : C.Arr} {x : C.El}

lemma Leg.num (h : Leg I J a) (hx : x ∈ I.hi) : a x ∈ J.hi :=
  map_le_iff.mp h.hi _ hx

lemma Carries.den (h : Carries I J a) (hx : x ∈ I.lo) : a x ∈ J.lo :=
  map_le_iff.mp h.lo _ hx

lemma Leg.comp (k : Leg J K b) (h : Leg I J a) : Leg I K ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp b a)) :=
  ⟨k.on.comp h.on, map_le_iff.mpr fun _ hx => k.num (h.num hx)⟩

lemma Carries.comp (k : Carries J K b) (h : Carries I J a) :
    Carries I K ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp b a)) :=
  ⟨k.toLeg.comp h.toLeg, map_le_iff.mpr fun _ hx => k.den (h.den hx)⟩

lemma Leg.add (h : Leg I J a) (k : Leg I J b) : Leg I J (a + b) :=
  ⟨⟨h.on.src, h.on.tgt⟩, map_le_iff.mpr fun _ hx => by
    rw [add_apply (h.on.par k.on)]
    exact J.hi.add_mem (h.num hx) (k.num hx)⟩

lemma Carries.add (h : Carries I J a) (k : Carries I J b) :
    Carries I J (a + b) :=
  ⟨h.toLeg.add k.toLeg, map_le_iff.mpr fun _ hx => by
    rw [add_apply (h.on.par k.on)]
    exact J.lo.add_mem (h.den hx) (k.den hx)⟩

lemma Carries.neg (h : Carries I J a) : Carries I J (-a) :=
  ⟨⟨h.on.neg, map_le_iff.mpr fun _ hx => J.hi.neg_mem (h.num hx)⟩,
    map_le_iff.mpr fun _ hx => J.lo.neg_mem (h.den hx)⟩

lemma Carries.zero (I J : Tile C) : Carries I J (I.X.zero J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ _ => J.hi.zero_mem⟩,
    map_le_iff.mpr fun _ _ => J.lo.zero_mem⟩

lemma Carries.byId (e : I.X = J.X) (hn : I.hi ≤ J.hi) (hd : I.lo ≤ J.lo) :
    Carries I J I.X.id :=
  ⟨⟨⟨rfl, e⟩, map_le_iff.mpr fun _ hx => hn (id_mem_of_mem _ hx)⟩,
    map_le_iff.mpr fun _ hx => hd (id_mem_of_mem _ hx)⟩

lemma Carries.id (I : Tile C) : Carries I I I.X.id :=
  .byId rfl le_rfl le_rfl

lemma Leg.id (I : Tile C) : Leg I I I.X.id := (Carries.id I).toLeg

lemma Carries.all {X Y : C.Ob} (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a X Y)) :
    Carries (.all X) (.all Y) a :=
  ⟨⟨h, map_le_iff.mpr fun x _ => h.apply_mem x⟩,
    by simp⟩

lemma Carries.fst (I J : Tile C) : Carries ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)) I (I.X.fst J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.1⟩,
   map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.1⟩

lemma Carries.snd (I J : Tile C) : Carries ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)) J (I.X.snd J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.2⟩,
   map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.2⟩

lemma Carries.inl (I J : Tile C) : Carries I ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)) (I.X.inl J.X) :=
  ⟨⟨on_self _, le_sup_left⟩, le_sup_left⟩

lemma Carries.inr (I J : Tile C) : Carries J ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)) (I.X.inr J.X) :=
  ⟨⟨on_self _, le_sup_right⟩, le_sup_right⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel

namespace Conjectures.Bsd.SeedC03.Sheet.Abel

structure Realization (C D : Sheet) where
  obj : Tile C → D.Ob
  bij : Function.Bijective obj
  zero : obj (.all 0) = 0
  plus (I J) : obj ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)) = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (obj I) (obj J))
  cls : Tile C → C.El → D.El
  mem {I : Tile C} {x} : x ∈ I.hi → cls I x ∈ (obj I).full
  surj (I : Tile C) {y} : y ∈ (obj I).full → ∃ x ∈ I.hi, cls I x = y
  add {I : Tile C} {x y} : x ∈ I.hi → y ∈ I.hi → cls I (x + y) = cls I x + cls I y
  ker {I : Tile C} {x} : x ∈ I.hi → (cls I x = 0 ↔ x ∈ I.lo)
  zip {I J : Tile C} {x y} : x ∈ I.hi → y ∈ J.hi →
    cls ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)) (I.X.zip J.X x y) = (obj I).zip (obj J) (cls I x) (cls J y)
  pull (I : Tile C) (V : D.Cut) :
    ∃ U : C.Cut, ∀ x, x ∈ U ↔ x ∈ I.hi ∧ cls I x ∈ V
  induces {I J a} (h : Carries I J a) :
    ∃ f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f (obj I) (obj J))) ∧ ∀ x ∈ I.hi, f (cls I x) = cls J (a x)

end Conjectures.Bsd.SeedC03.Sheet.Abel

end
end
end FromCatAbelTile

/- Cat.Abel.Window -/
noncomputable section FromCatAbelWindow

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet}

structure Window (j : C.Map D) [j.PP] (I : Tile C) extends Slice D where
  dom : j.Dom I.X
  valid : toSlice.Valid
  eq_host : host = j.ob I.X
  eq_hi : toSlice.hi = j.cut I.hi
  eq_lo : toSlice.lo = j.cut I.lo

namespace Window

variable {j : C.Map D} [j.PP] {I : Tile C} (A : Window j I)

lemma i_on : (Conjectures.Bsd.SeedC03.Sheet.Arr.On A.i A.mid (j.ob I.X)) :=
  A.eq_host ▸ A.valid.i

lemma i_im : A.i.im = j.cut I.hi := A.eq_hi

def full (j : C.Map D) [j.PP] (X : C.Ob) (h : j.Dom X) : Window j (.all X) where
  toSlice := (j.ob X).whole
  dom := h
  valid := ⟨on_self _, on_self _, mono_id _, epi_id _⟩
  eq_host := rfl
  eq_hi := (im_id (j.ob X)).trans (Map.PP.full X h).symm
  eq_lo := by
    change (j.ob X).id.map ((j.ob X).id.ker) = j.cut ⊥
    rw [ker_id, map_bot]
    exact (Map.PP.bot (F := j)).symm

end Window

structure Book (j : C.Map D) [j.PP] [j.Total] where
  page (I : Tile C) : Window j I
  bij : Function.Bijective (fun I => (page I).obj)
  page_all (X : C.Ob) : page (.all X) = Window.full j X (Map.Total.all _)

variable {j : C.Map D} [j.PP] [j.Total]

def Book.idx (b : Book j) : Tile C ≃ D.Ob :=
  Equiv.ofBijective _ b.bij

lemma Book.idx_apply (b : Book j) (I) : b.idx I = (b.page I).obj := rfl

lemma Book.idx_all (b : Book j) (X : C.Ob) : b.idx (.all X) = j.ob X := by
  rw [idx_apply, b.page_all]
  rfl

lemma Book.injective (b : Book j) : Function.Injective j.ob := by
  intro X Y h
  rw [← b.idx_all, ← b.idx_all] at h
  exact Tile.all_injective (b.idx.injective h)

lemma Book.spans (b : Book j) : j.Spans where
  presents X := by
    obtain ⟨I, rfl⟩ := b.bij.2 X
    let A := b.page I
    exact ⟨I.X, A.dom, A.mid, A.i, A.p, A.i_on, A.valid.mono, A.valid.p, A.valid.epi⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel

namespace Conjectures.Bsd.SeedC03.Sheet.Abel

lemma choose_fixed {α β : Type*} {Data : β → Type*} (P : ∀ b, Data b → Prop)
    {i : α → β} (hinj : Function.Injective i)
    (d : ∀ a, Data (i a)) (hd : ∀ a, P _ (d a)) (hex : ∀ b, ∃ v, P b v) :
    ∃ f : ∀ b, Data b, (∀ b, P b (f b)) ∧ ∀ a, f (i a) = d a := by
  have h (b) : ∃ v : Data b, P b v ∧ ∀ a, i a = b → HEq v (d a) := by
    by_cases e : ∃ a, i a = b
    · obtain ⟨a, rfl⟩ := e
      exact ⟨d a, hd a, fun _ e => by cases hinj e; rfl⟩
    · obtain ⟨v, hv⟩ := hex b
      exact ⟨v, hv, fun a h => (e ⟨a,h⟩).elim⟩
  choose f hf e using h
  exact ⟨f, hf, fun a => eq_of_heq (e _ a rfl)⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel

end
end
end FromCatAbelWindow

/- Cat.Abel.Realize -/
noncomputable section FromCatAbelRealize

noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel

open Ob Arr

structure Boxes (C : Sheet) where
  G : Tile C → Type 1
  [grp : ∀ I, AddCommGroup (G I)]
  pr (I : Tile C) : C.El → G I
  surj (I : Tile C) (u : G I) : ∃ x ∈ I.hi, pr I x = u
  ker {I : Tile C} {x} : x ∈ I.hi → (pr I x = 0 ↔ x ∈ I.lo)
  add {I : Tile C} {x y} : x ∈ I.hi → y ∈ I.hi → pr I (x + y) = pr I x + pr I y

instance boxGroup {C : Sheet} (b : Boxes C) (I) : AddCommGroup (b.G I) := b.grp I

lemma boxes (C : Sheet) : Nonempty (Boxes C) := by
  classical
  let R (I : Tile C) := I.lo.sg.comap I.hi.sg.subtype
  let p (I : Tile C) := QuotientAddGroup.mk' (R I)
  let q (I : Tile C) (x : C.El) := if h : x ∈ I.hi then p I ⟨x, h⟩ else 0
  refine ⟨{ G := fun I => (↥I.hi.sg) ⧸ R I
            pr := q
            surj := ?_
            ker := ?_
            add := ?_ }⟩
  · intro I u
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (R I) u
    have hx : x.val ∈ I.hi := x.property
    exact ⟨x, hx, dite_eq_left hx⟩

  · intro I x hx
    simp only [q, dite_eq_left hx]
    exact QuotientAddGroup.eq_zero_iff (N := R I) ⟨x, hx⟩
  · intro I x y hx hy
    simp only [q, dite_eq_left hx, dite_eq_left hy, dite_eq_left (I.hi.add_mem hx hy)]
    exact map_add (p I) ⟨x, hx⟩ ⟨y, hy⟩

namespace Boxes

variable {C : Sheet} (B : Boxes C) {I J : Tile C} {a : C.Arr} {x y : C.El}

@[simp] lemma zero (I) : B.pr I 0 = 0 := (B.ker I.hi.zero_mem).mpr I.lo.zero_mem

lemma neg (hx : x ∈ I.hi) : B.pr I (-x) = - B.pr I x := by
  rw [eq_neg_iff_add_eq_zero, ← B.add (I.hi.neg_mem hx) hx, neg_add_cancel, zero]

lemma diff (hx : x ∈ I.hi) (hy : y ∈ I.hi) :
    B.pr I x = B.pr I y ↔ x - y ∈ I.lo := by
  rw [← B.ker (I.hi.sub_mem hx hy), sub_eq_add_neg x y,
    B.add hx (I.hi.neg_mem hy), B.neg hy, ← sub_eq_add_neg, sub_eq_iff_eq_add, zero_add]

def Induced (I J : Tile C) (a : C.Arr) (f : B.G I →+ B.G J) : Prop :=
  ∀ x ∈ I.hi, f (B.pr I x) = B.pr J (a x)

lemma lift (h : Carries I J a) : ∃ f, B.Induced I J a f := by
  choose s hs e using B.surj I
  let t (u : B.G I) := B.pr J (a (s u))
  have m (x) (hx : x ∈ I.hi) : t (B.pr I x) = B.pr J (a x) := by
    dsimp [t]
    rw [B.diff (h.num (hs _)) (h.num hx), ← map_sub]
    exact h.den ((B.diff (hs _) hx).mp (e _))
  have mz : t 0 = 0 := by simpa using m 0 I.hi.zero_mem
  have ma (u v) : t (u + v) = t u + t v := by
    obtain ⟨x, hx, rfl⟩ := B.surj I u
    obtain ⟨y, hy, rfl⟩ := B.surj I v
    rw [← B.add hx hy, m _ (I.hi.add_mem hx hy), m _ hx, m _ hy,
      map_add, B.add (h.num hx) (h.num hy)]
  exact ⟨{ toFun := t, map_zero' := mz, map_add' := ma }, m⟩

def wire (I J : Tile C) : AddSubgroup (B.G I →+ B.G J) :=
  { add_mem' := by
      rintro f g ⟨a, h, ha⟩ ⟨b, k, hb⟩
      refine ⟨_, h.add k, fun x hx => ?_⟩
      change f _ + g _ = _
      rw [ha _ hx, hb _ hx, add_apply (h.on.par k.on),
        B.add (h.num hx) (k.num hx)]
    carrier := {f | ∃ a, Carries I J a ∧ B.Induced I J a f}
    zero_mem' := ⟨_, .zero I J, fun _ _ => by simp⟩
    neg_mem' := by
      rintro f ⟨a, h, ha⟩
      refine ⟨_, h.neg, fun x hx => ?_⟩
      change -(f _) = _
      rw [ha _ hx, neg_apply, B.neg (h.num hx)] }

def Good {I : Tile C} (U : AddSubgroup (B.G I)) : Prop :=
  ∃ V : C.Cut, ∀ x, x ∈ V ↔ x ∈ I.hi ∧ B.pr I x ∈ U

lemma good_map {f} {U} (hf : f ∈ B.wire I J) (hu : B.Good U) :
    B.Good (U.map f) := by
  obtain ⟨a, h, ha⟩ := hf
  obtain ⟨V, m⟩ := hu
  refine ⟨a.map V ⊔ J.lo, fun y => ⟨fun h' => ?_, ?_⟩⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, z, hz, rfl⟩ := Cut.mem_sup.mp h'
    obtain ⟨hx, hu⟩ := (m x).mp hx
    refine ⟨J.hi.add_mem (h.num hx) (J.led hz), _, hu, ?_⟩
    rw [ha _ hx, B.add (h.num hx) (J.led hz), (B.ker (J.led hz)).mpr hz, add_zero]
  · rintro ⟨hy, u, hu, he⟩
    obtain ⟨x, hx, rfl⟩ := B.surj I u
    rw [ha _ hx] at he
    have hz := (B.diff hy (h.num hx)).mp he.symm
    exact Cut.mem_sup.mpr ⟨_, a.mem_map_of_mem ((m x).mpr ⟨hx, hu⟩), _,
      hz, add_sub_cancel ..⟩

lemma good_comap {f} {U} (hf : f ∈ B.wire I J) (hu : B.Good U) :
    B.Good (U.comap f) := by
  obtain ⟨a, h, ha⟩ := hf
  obtain ⟨V, m⟩ := hu
  refine ⟨I.hi ⊓ a.comap V, fun x => ?_⟩
  rw [Cut.mem_inf, mem_comap, m]
  refine and_congr_right fun hx => ?_
  rw [AddSubgroup.mem_comap, ha _ hx, h.on.src]
  exact ⟨fun h => h.2.2, fun e => ⟨I.bound hx, h.num hx, e⟩⟩

lemma existsSplit (I J : Tile C) :
    ∃ s : B.G ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)) ≃+ B.G I × B.G J,
      ∀ z ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)).hi, s (B.pr _ z) =
        (B.pr I (I.X.fst J.X z), B.pr J (I.X.snd J.X z)) := by
  obtain ⟨f, hf⟩ := B.lift (Carries.fst I J)
  obtain ⟨g, hg⟩ := B.lift (Carries.snd I J)
  let p := f.prod g
  have e (z) (hz : z ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)).hi) :
      p (B.pr _ z) = (B.pr I (I.X.fst J.X z), B.pr J (I.X.snd J.X z)) :=
    Prod.ext (hf z hz) (hg z hz)
  suffices hb : Function.Bijective p from ⟨AddEquiv.ofBijective p hb, e⟩
  constructor
  · apply (injective_iff_map_eq_zero p).mpr
    intro u h
    obtain ⟨z, hz, rfl⟩ := B.surj _ u
    rw [e z hz] at h
    obtain ⟨hz', hx, hy⟩ := mem_box.mp hz
    exact (B.ker hz).mpr (mem_box.mpr ⟨hz',
      (B.ker hx).mp (congrArg Prod.fst h), (B.ker hy).mp (congrArg Prod.snd h)⟩)
  · rintro ⟨u, v⟩
    obtain ⟨x, hx, rfl⟩ := B.surj _ u
    obtain ⟨y, hy, rfl⟩ := B.surj _ v
    exact ⟨_, (e _ (zip_mem_box_of_mem _ _ hx hy)).trans (by
      rw [fst_zip, snd_zip, id_apply (I.bound hx), id_apply (J.bound hy)])⟩

def split (I J) := (B.existsSplit I J).choose

lemma split_pr {z} (hz : z ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)).hi) :
    B.split I J (B.pr _ z) = (B.pr I (I.X.fst J.X z), B.pr J (I.X.snd J.X z)) :=
  (B.existsSplit I J).choose_spec z hz

lemma zip_pr (hx : x ∈ I.hi) (hy : y ∈ J.hi) :
    B.pr ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)) (I.X.zip J.X x y) =
      (B.split I J).symm (B.pr I x, B.pr J y) := by
  apply (B.split I J).injective
  have hz : I.X.zip J.X x y ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)).hi := zip_mem_box_of_mem _ _ hx hy
  rw [AddEquiv.apply_symm_apply, B.split_pr hz,
    fst_zip, snd_zip, id_apply (I.bound hx), id_apply (J.bound hy)]

def raw : Builder.Raw (Tile C) B.G where
  zero := .all 0
  plus := HasPlus.plus
  pair I J := (B.split I J).symm
  wire := B.wire
  good := B.Good
  zero_subsingleton := by
    constructor
    intro u v
    obtain ⟨x, hx, rfl⟩ := B.surj _ u
    obtain ⟨y, hy, rfl⟩ := B.surj _ v
    have ex : x = 0 := by simpa [Cut.mem_bot] using hx
    have ey : y = 0 := by simpa [Cut.mem_bot] using hy
    rw [ex, ey]
  wire_id I :=
    ⟨_, .id I, fun _ hx => by rw [id_apply (I.bound hx)]; rfl⟩

  wire_comp := by
    rintro I J K f g ⟨b, k, hb⟩ ⟨a, h, ha⟩
    exact ⟨_, k.comp h, fun x hx => by
      rw [AddMonoidHom.comp_apply, ha x hx, hb _ (h.num hx), comp_apply]⟩
  wire_inl I J := by
    refine ⟨_, .inl I J, fun x hx => ?_⟩
    have e := B.zip_pr hx J.hi.zero_mem
    rw [zip_zero_right, zero] at e
    exact e.symm
  wire_inr I J := by
    refine ⟨_, .inr I J, fun y hy => ?_⟩
    have e := B.zip_pr I.hi.zero_mem hy
    rw [zip_zero_left, zero] at e
    exact e.symm
  wire_fst I J := ⟨_, .fst I J, fun _ hz => congrArg Prod.fst (B.split_pr hz)⟩
  wire_snd I J := ⟨_, .snd I J, fun _ hz => congrArg Prod.snd (B.split_pr hz)⟩
  good_top I := ⟨I.hi, fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩⟩
  good_bot I := ⟨I.lo, fun _ =>
    ⟨fun h => ⟨I.led h, (B.ker (I.led h)).mpr h⟩, fun h => (B.ker h.1).mp h.2⟩⟩
  good_inf := by
    rintro I U V ⟨S, hs⟩ ⟨T, ht⟩
    refine ⟨S ⊓ T, fun x => ?_⟩
    rw [Cut.mem_inf, hs, ht, AddSubgroup.mem_inf]
    exact and_and_and_comm.trans (by rw [and_self])
  good_map := B.good_map
  good_comap := B.good_comap

end Boxes

theorem exists_realization (C : Sheet) : ∃ D, Nonempty (Realization C D) := by
  obtain ⟨B⟩ := boxes C
  let r := B.raw
  refine ⟨r.sheet, ⟨{
    obj := r.obj
    bij := ⟨r.obj_injective, r.obj_surjective⟩
    zero := r.obj_zero
    plus := r.obj_plus
    cls := fun I x => r.single I (B.pr I x)
    mem := fun _ => r.single_mem _ _
    surj := ?_
    add := ?_
    ker := ?_
    zip := ?_
    pull := ?_
    induces := ?_
  }⟩⟩
  · intro I y hy
    obtain ⟨u, rfl⟩ := (r.mem_full _ _).mp hy
    obtain ⟨x, hx, rfl⟩ := B.surj I u
    exact ⟨x, hx, rfl⟩
  · intro I x y hx hy
    rw [B.add hx hy, map_add]
  · intro I x hx
    rw [← map_zero (r.single I), r.single_inj, B.ker hx]
  · intro I J x y hx hy
    rw [B.zip_pr hx hy]
    exact r.single_pair ..
  · intro I V
    obtain ⟨U, h⟩ := r.piece_good I V
    exact ⟨U, fun x => by rw [h, r.mem_piece]⟩
  · intro I J a h
    obtain ⟨f, hf⟩ := B.lift h
    have e : f ∈ r.wire I J := ⟨a, h, hf⟩
    refine ⟨r.wireArr f e, r.arrow_on f (r.admits_wire e), fun x hx => ?_⟩
    rw [Builder.Raw.wireArr, r.arrow_single, hf x hx]

end Conjectures.Bsd.SeedC03.Sheet.Abel

end
end FromCatAbelRealize

/- Cat.ElCopy -/
noncomputable section FromCatElCopy

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Arr Ob

structure ElCopy (C D : Sheet) where
  ob : C.Ob → D.Ob
  el : C.Ob → C.El →+ D.El
  split : C.Ob → C.Ob → D.Arr
  el_mem {X x} : x ∈ Ob.full X → el X x ∈ (ob X).full
  inj {X x y} : x ∈ Ob.full X → y ∈ X.full → el X x = el X y → x = y
  surj {X y} : y ∈ (ob X).full → ∃ x ∈ X.full, el X x = y
  adm {X U} : U ≤ Ob.full X → D.adm (U.sg.map (el X))
  on_split (X Y) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (split X Y) (ob ((X.plus Y))) ((ob X).plus (ob Y)))
  iso_split (X Y) : (split X Y).Iso
  zip {X Y x y} : x ∈ Ob.full X → y ∈ Ob.full Y →
    split X Y (el ((X.plus Y)) (X.zip Y x y)) = (ob X).zip (ob Y) (el X x) (el Y y)

namespace ElCopy
variable {C D : Sheet} (r : ElCopy C D)
  {X Y : C.Ob} {U V : C.Cut} {x : C.El} {y : D.El}

def piece (X : C.Ob) (U : C.Cut) : D.Cut :=
  ⟨_, r.adm (inf_le_right (a := U) (b := X.full))⟩

theorem sg_piece (hu : U ≤ X.full) :
    (r.piece X U).sg = U.sg.map (r.el X) :=
  (congrArg (fun V => (Cut.sg V).map (r.el X)) (inf_of_le_left hu))

theorem mem_piece (hu : U ≤ X.full) :
    y ∈ r.piece X U ↔ ∃ x ∈ U, r.el X x = y := by
  change y ∈ (r.piece X U).sg ↔ _
  rw [r.sg_piece hu]
  rfl

theorem el_mem_piece (hx : x ∈ X.full) :
    r.el X x ∈ r.piece X U ↔ x ∈ U := by
  refine ⟨?_, fun h => ⟨x,⟨h,hx⟩,rfl⟩⟩
  rintro ⟨x', ⟨h₁,h₂⟩, e⟩
  exact r.inj h₂ hx e ▸ h₁

theorem piece_le (X U) : r.piece X U ≤ (r.ob X).full := by
  rintro _ ⟨x,hx,rfl⟩
  exact r.el_mem hx.2

theorem piece_bot (X) : r.piece X ⊥ = ⊥ :=
  Cut.sg_injective ((r.sg_piece (X := X) bot_le).trans (AddSubgroup.map_bot _))

def cut : C.Cut → D.Cut := Cut.extend r.piece

theorem cut_piece (hu : U ≤ X.full) :
    r.cut U = r.piece X U :=
  Cut.extend_single _ r.piece_bot X hu

theorem cut_le (hu : U ≤ X.full) : r.cut U ≤ (r.ob X).full := by
  rw [r.cut_piece hu]; exact r.piece_le ..

theorem mem_cut (hu : U ≤ X.full) :
    y ∈ r.cut U ↔ ∃ x ∈ U, r.el X x = y := by
  rw [r.cut_piece hu, r.mem_piece hu]

theorem el_mem_cut (hu : U ≤ X.full) (hx : x ∈ X.full) :
    r.el X x ∈ r.cut U ↔ x ∈ U := by rw [r.cut_piece hu, r.el_mem_piece hx]

theorem cut_ext {P Q : D.Cut} (hp : P ≤ (r.ob X).full) (hq : Q ≤ (r.ob X).full)
    (h : ∀ x ∈ X.full, r.el X x ∈ P ↔ r.el X x ∈ Q) : P = Q := by
  apply Cut.ext
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := r.surj (hp hy)
    exact (h x hx).mp hy
  · intro hy
    obtain ⟨x,hx,rfl⟩ := r.surj (hq hy)
    exact (h x hx).mpr hy

theorem exists_arr {f : C.Arr} (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) :
    ∃ g, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On g (r.ob X) (r.ob Y))) ∧ ∀ x ∈ X.full, g (r.el X x) = r.el Y (f x) := by
  let P := (r.split X Y).map (r.cut f.graph)
  have hP {x y} (hx : x ∈ X.full) (hy : y ∈ Y.full) :
      (r.ob X).zip (r.ob Y) (r.el X x) (r.el Y y) ∈ P ↔ f x = y := by
    have hz : r.el ((X.plus Y)) (X.zip Y x y) ∈ (r.split X Y).src.full := by
      rw [(r.on_split X Y).src]; exact r.el_mem (zip_mem ..)
    rw [← r.zip hx hy, (r.iso_split X Y).mono.apply_mem_map_iff hz,
        r.el_mem_cut hf.graph_le_full (zip_mem ..), hf.zip_mem_graph hy]

  have hle : P ≤ (((r.ob X).plus (r.ob Y))).full := by
    rw [← (r.on_split X Y).tgt]
    exact map_le_full ..
  obtain ⟨g,hg,eg⟩ := Ob.exists_arr _ _ hle (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := r.surj hz
    have hfx := hf.apply_mem x
    refine ⟨r.el Y (f x), ⟨r.el_mem hfx, (hP hx hfx).mpr rfl⟩, ?_⟩
    rintro z ⟨hz,he⟩
    obtain ⟨y,hy,rfl⟩ := r.surj hz
    rw [(hP hx hy).mp he])
  refine ⟨g,hg, fun x hx => ?_⟩
  have hfx := hf.apply_mem x
  rw [← hg.zip_mem_graph (r.el_mem hfx), eg, hP hx hfx]

def arr (f : C.Arr) : D.Arr := (r.exists_arr f.on_self).choose

theorem arr_on {f : C.Arr} (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.On (r.arr f) (r.ob X) (r.ob Y)) := by
  rw [← hf.src, ← hf.tgt]
  exact (r.exists_arr f.on_self).choose_spec.1

theorem src_arr (f) : (r.arr f).src = r.ob f.src := (r.arr_on f.on_self).src
theorem tgt_arr (f) : (r.arr f).tgt = r.ob f.tgt := (r.arr_on f.on_self).tgt

theorem arr_el {f : C.Arr} (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (hx : x ∈ X.full) :
    r.arr f (r.el X x) = r.el Y (f x) := by
  rcases hf with ⟨rfl,rfl⟩
  exact (r.exists_arr f.on_self).choose_spec.2 _ hx

theorem arr_eq {f : C.Arr} (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) {g : D.Arr}
    (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g (r.ob X) (r.ob Y)))
    (h : ∀ x ∈ X.full, g (r.el X x) = r.el Y (f x)) : r.arr f = g := by
  refine (r.arr_on hf).ext hg fun y hy => ?_
  obtain ⟨x,hx,rfl⟩ := r.surj hy
  rw [r.arr_el hf hx, h x hx]

def F : C.Map D where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := r.ob
  arr := r.arr
  src_arr := r.src_arr
  tgt_arr := r.tgt_arr
  arr_id' X _ := by
    refine r.arr_eq (X := X) (Y := X) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun x hx => ?_
    rw [id_apply hx, id_apply (r.el_mem hx)]
  arr_add' f g hp _ _ := by
    refine r.arr_eq (f := f + g) (g := r.arr f + r.arr g) (X := g.src) (Y := g.tgt) ⟨hp.src, hp.tgt⟩
      ⟨(r.src_arr f).trans (congrArg r.ob hp.src), (r.tgt_arr f).trans (congrArg r.ob hp.tgt)⟩
      fun x hx => ?_
    rw [add_apply ((r.arr_on hp).par (r.arr_on g.on_self)), r.arr_el hp hx,
      r.arr_el g.on_self hx, add_apply hp, map_add]

  arr_comp' g f mid _ _ _ := by
    have hf : Arr.On f f.src g.src := ⟨rfl, mid⟩
    refine r.arr_eq (f := g.comp f) (g := (r.arr g).comp (r.arr f)) (X := f.src)
      (Y := g.tgt) ⟨rfl, rfl⟩ ⟨r.src_arr f, r.tgt_arr g⟩ fun x hx => ?_
    rw [comp_apply, r.arr_el hf hx, r.arr_el g.on_self (hf.apply_mem _), comp_apply]

instance : r.F.Total where all _ := trivial

theorem cut_sup (U V) : r.cut (U ⊔ V) = r.cut U ⊔ r.cut V := by
  refine Cut.extend_sup _ r.piece_bot (fun X U V hu hv => Cut.sg_injective ?_) _ _
  rw [r.sg_piece (sup_le hu hv)]
  change (U.sg ⊔ V.sg).map (r.el X) = (r.piece X U).sg ⊔ (r.piece X V).sg
  rw [r.sg_piece hu, r.sg_piece hv, AddSubgroup.map_sup]

theorem cut_inf (hu : U ≤ X.full) (hv : V ≤ X.full) :
    r.cut (U ⊓ V) = r.cut U ⊓ r.cut V := by
  have h := (inf_le_left (b := V)).trans hu
  refine r.cut_ext (r.cut_le h) (inf_le_left.trans (r.cut_le hu)) fun x hx => ?_
  rw [r.el_mem_cut h hx, Cut.mem_inf, Cut.mem_inf,
      r.el_mem_cut hu hx, r.el_mem_cut hv hx]

theorem cut_map (f : C.Arr) (hu : U ≤ f.src.full) :
    r.cut (f.map U) = (r.arr f).map (r.cut U) := by
  apply Cut.ext
  intro y
  rw [r.mem_cut (map_le_full f U)]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_, (r.el_mem_cut hu (hu hx)).mpr hx, r.arr_el f.on_self (hu hx)⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (r.mem_cut hu).mp hz
    exact ⟨_, f.mem_map_of_mem hx, (r.arr_el f.on_self (hu hx)).symm⟩

theorem cut_comap (f : C.Arr) (hu : U ≤ f.tgt.full) :
    r.cut (f.comap U) = (r.arr f).comap (r.cut U) := by
  refine r.cut_ext (r.cut_le (comap_le_full f U)) ?_ fun x hx => ?_
  · rw [← r.src_arr f]
    exact comap_le_full ..
  rw [r.el_mem_cut (comap_le_full f U) hx, mem_comap, mem_comap, r.src_arr,
      r.arr_el f.on_self hx, r.el_mem_cut hu (apply_mem ..),
      and_iff_right hx, and_iff_right (r.el_mem hx)]

instance : r.F.PP where
  cut := r.cut
  bot := Cut.extend_bot _
  sup := r.cut_sup
  full _ _ := le_antisymm (r.cut_le le_rfl)
    (fun _ hy => (r.mem_cut le_rfl).mpr (r.surj hy))
  inf _ _ _ _ := r.cut_inf
  map f _ _ _ := r.cut_map f
  comap f _ _ _ := r.cut_comap f

instance : r.F.Reflects where
  le_of := by
    intro X d U V hu hv h x hx
    exact
      (r.el_mem_cut hv (hu hx)).mp (h ((r.el_mem_cut hu (hu hx)).mpr hx))

theorem embeds (h : ∀ X V, V ≤ (r.ob X).full →
    ∃ U, U ≤ X.full ∧ ∀ x ∈ X.full, x ∈ U ↔ r.el X x ∈ V) :
    r.F.Embeds where
  cut_surj X _ V hv := by
    obtain ⟨U,hu,e⟩ := h X V hv
    exact ⟨U,hu, r.cut_ext (r.cut_le hu) hv fun x hx =>
      (r.el_mem_cut hu hx).trans (e x hx)⟩

theorem F_fst (X Y) :
    r.F.arr (X.fst Y) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((r.ob X).fst (r.ob Y)) (r.split X Y)) := by
  have := r.on_split X Y
  refine r.arr_eq (X := X.plus Y) (Y := X) ⟨rfl, rfl⟩ ⟨this.src, rfl⟩ fun z hz => ?_
  obtain ⟨x,hx,y,hy,rfl⟩ := exists_zip hz
  rw [comp_apply, r.zip hx hy, fst_zip, fst_zip, id_apply hx, id_apply (r.el_mem hx)]

theorem F_snd (X Y) :
    r.F.arr (X.snd Y) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((r.ob X).snd (r.ob Y)) (r.split X Y)) := by
  have := r.on_split X Y
  refine r.arr_eq (X := X.plus Y) (Y := Y) ⟨rfl, rfl⟩ ⟨this.src, rfl⟩ fun z hz => ?_
  obtain ⟨x,hx,y,hy,rfl⟩ := exists_zip hz
  rw [comp_apply, r.zip hx hy, snd_zip, snd_zip, id_apply hy, id_apply (r.el_mem hy)]

theorem strictAdd (h₀ : r.ob 0 = 0)
    (hs : ∀ X Y, r.split X Y = (((r.ob X).plus (r.ob Y))).id) :
    r.F.StrictAdd where
  zero := h₀
  fst X Y _ _ := by rw [F_fst, hs, comp_id (src_fst ..)]; rfl
  snd X Y _ _ := by rw [F_snd, hs, comp_id (src_snd ..)]; rfl

theorem F_arr_el {f : C.Arr} (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (hx : x ∈ X.full) :
    r.F.arr f (r.el X x) = r.el Y (f x) := r.arr_el hf hx

theorem F_mem_cut (hu : U ≤ X.full) :
    y ∈ r.F.cut U ↔ ∃ x ∈ U, r.el X x = y := r.mem_cut hu

end ElCopy
end Conjectures.Bsd.SeedC03.Sheet

end
end
end FromCatElCopy

/- Cat.Abel.Interval -/
noncomputable section FromCatAbelInterval

noncomputable section

namespace Conjectures.Bsd.SeedC03.Sheet.Abel.Realization
open Ob Arr

variable {C D : Sheet} (R : Realization C D)
variable {I J : Tile C} {x y : C.El}

lemma lift_id (e : I.X = J.X) (hi : I.hi ≤ J.hi) (lo : I.lo ≤ J.lo) :
    ∃ f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f (R.obj I) (R.obj J))) ∧
      ∀ x ∈ I.hi, f (R.cls I x) = R.cls J x := by
  obtain ⟨f, hf, h⟩ := R.induces (.byId e hi lo)
  exact ⟨f, hf, fun x hx => by rw [h x hx, id_apply (I.bound hx)]⟩

lemma inclusion (e : I.X = J.X) (hi : I.hi ≤ J.hi) (lo : I.lo = J.lo) :
    ∃ f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f (R.obj I) (R.obj J))) ∧ f.Mono ∧
      (∀ x ∈ I.hi, f (R.cls I x) = R.cls J x) ∧
      (∀ y, y ∈ f.im ↔ ∃ x ∈ I.hi, R.cls J x = y) := by
  obtain ⟨f, hf, h⟩ := R.lift_id e hi lo.le
  refine ⟨f, hf, ?_, h, fun y => ?_⟩
  · rw [mono_iff, hf.src]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := R.surj _ hz
    rw [h _ hx, R.ker hx, R.ker (hi hx), lo]
    exact id
  · rw [mem_im, hf.src]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := R.surj _ hz
      exact ⟨x, hx, (h _ hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, R.mem hx, h _ hx⟩

lemma projection (e : I.X = J.X) (hi : I.hi = J.hi) (lo : I.lo ≤ J.lo) :
    ∃ f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f (R.obj I) (R.obj J))) ∧ f.Epi ∧
      (∀ x ∈ I.hi, f (R.cls I x) = R.cls J x) ∧
      (∀ y, y ∈ f.ker ↔ ∃ x ∈ J.lo, R.cls I x = y) := by
  obtain ⟨f, hf, h⟩ := R.lift_id e hi.le lo
  refine ⟨f, hf, ?_, h, fun y => ?_⟩
  · rw [epi_iff, hf.src, hf.tgt]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := R.surj _ hz
    rw [← hi] at hx
    exact ⟨_, R.mem hx, h _ hx⟩
  · rw [mem_ker, hf.src]
    constructor
    · rintro ⟨hy, hy'⟩
      obtain ⟨x, hx, rfl⟩ := R.surj _ hy
      rw [h _ hx, R.ker (hi.le hx)] at hy'
      exact ⟨_, hy', rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' := hi.ge (J.led hx)
      exact ⟨R.mem hx', (h _ hx').trans ((R.ker (J.led hx)).mpr hx)⟩

include R

lemma restrict_and_quotient (A : D.Ob) (V : D.Cut) (hv : V ≤ A.full) :
    (∃ i : D.Arr, i.tgt = A ∧ i.Mono ∧ i.im = V) ∧
    (∃ p : D.Arr, p.src = A ∧ p.Epi ∧ p.ker = V) := by
  obtain ⟨I, rfl⟩ := R.bij.2 A
  obtain ⟨U, hu⟩ := R.pull I V
  have e₁ : I.lo ≤ U := by
    intro x hx
    rw [hu, (R.ker (I.led hx)).mpr hx]
    exact ⟨I.led hx, V.zero_mem⟩
  have e₂ : U ≤ I.hi := fun _ hx => ((hu _).mp hx).1
  have mem (y) : (∃ x ∈ U, R.cls I x = y) ↔ y ∈ V := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ((hu _).mp hx).2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := R.surj _ (hv hy)
      exact ⟨x, (hu x).mpr ⟨hx, hy⟩, rfl⟩
  let K : Tile C := ⟨I.X, U, I.lo, e₁, e₂.trans I.bound⟩
  let Q : Tile C := ⟨I.X, I.hi, U, e₂, I.bound⟩
  obtain ⟨i, hi, hm, -, him⟩ := R.inclusion (I := K) (J := I) rfl e₂ rfl
  obtain ⟨p, hp, he, -, hker⟩ := R.projection (I := I) (J := Q) rfl rfl e₁
  exact ⟨⟨i, hi.tgt, hm, Cut.ext fun y => (him y).trans (mem y)⟩,
         ⟨p, hp.src, he, Cut.ext fun y => (hker y).trans (mem y)⟩⟩

lemma ab : Nonempty D.Ab := by
  choose i hit him hiv using fun A V h => (R.restrict_and_quotient A V h).1
  choose p hps hpe hpv using fun A V h => (R.restrict_and_quotient A V h).2
  exact ⟨@Ab.mk D ⟨i, hit, him, hiv⟩ ⟨p, hps, hpe, hpv⟩⟩

def ob (X : C.Ob) := R.obj (.all X)

lemma ob_plus (X Y : C.Ob) : R.ob ((X.plus Y)) = ((R.ob X).plus (R.ob Y)) := by
  rw [ob, Tile.all_plus, R.plus]
  rfl

def el (X : C.Ob) : C.El →+ D.El where
  toFun x := R.cls (.all X) (X.id x)
  map_zero' := by
    rw [map_zero]
    exact (R.ker (Tile.all X).hi.zero_mem).mpr (Tile.all X).lo.zero_mem
  map_add' x y := by
    rw [map_add]
    exact R.add (I := .all X) (id_mem _ _) (id_mem _ _)

variable {X : C.Ob}

lemma el_mem (hx : x ∈ X.full) : R.el X x = R.cls (.all X) x :=
  congrArg _ (id_apply hx)

lemma el_inj (hx : x ∈ X.full) (hy : y ∈ X.full)
    (he : R.el X x = R.el X y) : x = y := by
  have hz : x - y ∈ (Tile.all X).hi := X.full.sub_mem hx hy
  have : R.el X (x - y) = 0 := by rw [map_sub, he, sub_self]
  rw [R.el_mem hz] at this
  exact sub_eq_zero.mp ((R.ker hz).mp this)

lemma adm {U} (hu : U ≤ X.full) : D.adm (U.sg.map (R.el X)) := by
  obtain ⟨i, -, -, -, e⟩ :=
    R.inclusion (I := .sub X U hu) (J := .all X) rfl hu rfl
  have eq : U.sg.map (R.el X) = i.im.sg := by
    apply AddSubgroup.ext
    intro y
    change _ ↔ y ∈ i.im
    rw [e]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (R.el_mem (hu hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, R.el_mem (hu hx)⟩
  exact eq.symm ▸ i.im.adm

lemma el_zip {Y : C.Ob} (hx : x ∈ X.full) (hy : y ∈ Y.full) :
    R.el ((X.plus Y)) (X.zip Y x y) =
      (R.ob X).zip (R.ob Y) (R.el X x) (R.el Y y) := by
  rw [R.el_mem hx, R.el_mem hy, R.el_mem (zip_mem ..), Tile.all_plus]
  exact R.zip (I := .all X) (J := .all Y) hx hy

def copy : ElCopy C D where
  ob := R.ob
  el := R.el
  split X Y := (((R.ob X).plus (R.ob Y))).id
  el_mem h := (R.el_mem h).symm ▸ R.mem (I := .all _) h
  inj := R.el_inj
  surj {X _} hy := by
    obtain ⟨x, hx, rfl⟩ := R.surj (.all X) hy
    exact ⟨x, hx, R.el_mem hx⟩
  adm := R.adm
  on_split X Y := ⟨(R.ob_plus X Y).symm, rfl⟩
  iso_split _ _ := iso_id _
  zip hx hy := by rw [R.el_zip hx hy, id_apply (zip_mem ..)]

lemma embeds : R.copy.F.Embeds := by
  apply R.copy.embeds
  intro X V _
  obtain ⟨U, e⟩ := R.pull (.all X) V
  refine ⟨U, fun _ hx => ((e _).mp hx).1, fun x hx => ?_⟩
  change x ∈ U ↔ R.el X x ∈ V
  rw [e, R.el_mem hx, and_iff_right (show x ∈ (Tile.all X).hi from hx)]

lemma cut_rep {U} (hu : U ≤ X.full) (z) :
    z ∈ R.copy.F.cut U ↔ ∃ x ∈ U, R.cls (.all X) x = z := by
  rw [R.copy.F_mem_cut hu]
  exact exists_congr fun x => and_congr_right fun hx => by
    change R.el X x = z ↔ _
    rw [R.el_mem (hu hx)]

lemma window (I : Tile C) : ∃ A : Window R.copy.F I, A.obj = R.obj I := by
  let N := Tile.sub I.X I.hi I.bound
  obtain ⟨i, hi, hm, h, him⟩ :=
    R.inclusion (I := N) (J := .all I.X) rfl I.bound rfl
  obtain ⟨p, hp, he, -, hk⟩ :=
    R.projection (I := N) (J := I) rfl rfl bot_le
  have num : i.im = R.copy.F.cut I.hi :=
    Cut.ext fun z => (him z).trans (R.cut_rep I.bound z).symm
  have den : i.map p.ker = R.copy.F.cut I.lo := by
    apply Cut.ext
    intro z
    rw [mem_map, R.cut_rep I.low]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hk _).mp hy
      exact ⟨x, hx, (h x (I.led hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (hk _).mpr ⟨x, hx, rfl⟩, h x (I.led hx)⟩
  exact ⟨{ toSlice := ⟨_, _, _, i, p⟩
           dom := Map.Total.all _
           valid := ⟨hi, hp, hm, he⟩
           eq_host := rfl
           eq_hi := num
           eq_lo := den }, rfl⟩

lemma book : Nonempty (Book R.copy.F) := by
  obtain ⟨f, hf, e⟩ :=
    choose_fixed (fun I (A : Window R.copy.F I) => A.obj = R.obj I) Tile.all_injective
      (fun X => Window.full R.copy.F X (Map.Total.all _)) (fun _ => rfl) R.window
  have hb : Function.Bijective (fun I => (f I).obj) := by
    rw [show (fun I => (f I).obj) = R.obj from funext hf]
    exact R.bij
  exact ⟨⟨f, hb, e⟩⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel.Realization

namespace Conjectures.Bsd.SeedC03.Sheet.Abel

theorem exists_book (C : Sheet) :
    ∃ (D : Sheet) (_ : D.Ab) (j : C.Map D) (_ : j.Total) (_ : j.PP),
      j.Embeds ∧ j.StrictAdd ∧ Nonempty (Book j) := by
  obtain ⟨D, ⟨R⟩⟩ := exists_realization C
  obtain ⟨ab⟩ := R.ab
  exact ⟨D, ab, R.copy.F, inferInstance, inferInstance,
    R.embeds, R.copy.strictAdd R.zero (fun _ _ => rfl), R.book⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel

end
end FromCatAbelInterval
