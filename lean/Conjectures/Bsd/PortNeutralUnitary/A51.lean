import Conjectures.Bsd.PortNeutralUnitary.A50

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Abel.Tile.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

structure Tile (C : Sheet) where
  X : C.Ob
  hi : C.Cut
  lo : C.Cut
  led : lo ≤ hi
  bound : hi ≤ X.full
namespace Tile
variable {C : Sheet} (I J : Tile C)
theorem ext {a b : Tile C} (h : a.X = b.X) (hh : a.hi = b.hi) (hl : a.lo = b.lo) : a = b := by
  cases a
  cases b
  congr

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

@[simp] lemma plus_X : ((Sheet.HasPlus.plus I J)).X = (Sheet.HasPlus.plus I.X J.X) := rfl

lemma plus_hi : ((Sheet.HasPlus.plus I J)).hi = I.X.box J.X I.hi J.hi := rfl

lemma plus_lo : ((Sheet.HasPlus.plus I J)).lo = I.X.box J.X I.lo J.lo := rfl

lemma all_plus (X Y : C.Ob) : all ((Sheet.HasPlus.plus X Y)) = (Sheet.HasPlus.plus (all X) (all Y)) := by
  apply Tile.ext <;> simp [plus_hi, plus_lo] <;> rfl

lemma all_injective : Function.Injective (all (C := C)) :=
  fun _ _ h => congrArg Tile.X h
end Tile
variable {C : Sheet}

structure Leg (I J : Tile C) (a : C.Arr) : Prop where
  on : (Sheet.Arr.On a I.X J.X)
  hi : a.map I.hi ≤ J.hi

structure Carries (I J : Tile C) (a : C.Arr) : Prop extends Leg I J a where
  lo : a.map I.lo ≤ J.lo
variable {I J K : Tile C} {a b : C.Arr} {x : C.El}

lemma Leg.num (h : Leg I J a) (hx : x ∈ I.hi) : a x ∈ J.hi :=
  map_le_iff.mp h.hi _ hx

lemma Carries.den (h : Carries I J a) (hx : x ∈ I.lo) : a x ∈ J.lo :=
  map_le_iff.mp h.lo _ hx

lemma Leg.comp (k : Leg J K b) (h : Leg I J a) : Leg I K ((Sheet.Arr.comp b a)) :=
  ⟨k.on.comp h.on, map_le_iff.mpr fun _ hx => k.num (h.num hx)⟩

lemma Carries.comp (k : Carries J K b) (h : Carries I J a) :
    Carries I K ((Sheet.Arr.comp b a)) :=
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

lemma Carries.all {X Y : C.Ob} (h : (Sheet.Arr.On a X Y)) :
    Carries (.all X) (.all Y) a :=
  ⟨⟨h, map_le_iff.mpr fun x _ => h.apply_mem x⟩,
    by simp⟩

lemma Carries.fst (I J : Tile C) : Carries ((Sheet.HasPlus.plus I J)) I (I.X.fst J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.1⟩,
   map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.1⟩

lemma Carries.snd (I J : Tile C) : Carries ((Sheet.HasPlus.plus I J)) J (I.X.snd J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.2⟩,
   map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.2⟩

lemma Carries.inl (I J : Tile C) : Carries I ((Sheet.HasPlus.plus I J)) (I.X.inl J.X) :=
  ⟨⟨on_self _, le_sup_left⟩, le_sup_left⟩

lemma Carries.inr (I J : Tile C) : Carries J ((Sheet.HasPlus.plus I J)) (I.X.inr J.X) :=
  ⟨⟨on_self _, le_sup_right⟩, le_sup_right⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel

structure Realization (C D : Sheet) where
  obj : Tile C → D.Ob
  bij : Function.Bijective obj
  zero : obj (.all 0) = 0
  plus (I J) : obj ((Sheet.HasPlus.plus I J)) = (Sheet.HasPlus.plus (obj I) (obj J))
  cls : Tile C → C.El → D.El
  mem {I : Tile C} {x} : x ∈ I.hi → cls I x ∈ (obj I).full
  surj (I : Tile C) {y} : y ∈ (obj I).full → ∃ x ∈ I.hi, cls I x = y
  add {I : Tile C} {x y} : x ∈ I.hi → y ∈ I.hi → cls I (x + y) = cls I x + cls I y
  ker {I : Tile C} {x} : x ∈ I.hi → (cls I x = 0 ↔ x ∈ I.lo)
  zip {I J : Tile C} {x y} : x ∈ I.hi → y ∈ J.hi →
    cls ((Sheet.HasPlus.plus I J)) (I.X.zip J.X x y) = (obj I).zip (obj J) (cls I x) (cls J y)
  pull (I : Tile C) (V : D.Cut) :
    ∃ U : C.Cut, ∀ x, x ∈ U ↔ x ∈ I.hi ∧ cls I x ∈ V
  induces {I J a} (h : Carries I J a) :
    ∃ f, ((Sheet.Arr.On f (obj I) (obj J))) ∧ ∀ x ∈ I.hi, f (cls I x) = cls J (a x)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Window.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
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

lemma i_on : (Sheet.Arr.On A.i A.mid (j.ob I.X)) :=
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
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel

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
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Realize.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

structure Boxes (C : Sheet) where
  G : Tile C → Type 1
  [grp : ∀ I, AddCommGroup (G I)]
  pr (I : Tile C) : C.El → G I
  surj (I : Tile C) (u : G I) : ∃ x ∈ I.hi, pr I x = u
  ker {I : Tile C} {x} : x ∈ I.hi → (pr I x = 0 ↔ x ∈ I.lo)
  add {I : Tile C} {x y} : x ∈ I.hi → y ∈ I.hi → pr I (x + y) = pr I x + pr I y
instance instBoxesgrpPort {C : Sheet} (z : Boxes C) (I : Tile C) : AddCommGroup (z.G I) := z.grp I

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
    B.add hx (I.hi.neg_mem hy), B.neg hy, ← sub_eq_add_neg, Base.sub_eq_zero]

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

def wire (I J : Tile C) : AddSubgroup (B.G I →+ B.G J) := {
  carrier := {f | ∃ a, Carries I J a ∧ B.Induced I J a f}
  zero_mem' := ⟨_, .zero I J, fun _ _ => by simp⟩
  , add_mem' := by
    rintro f g ⟨a, h, ha⟩ ⟨b, k, hb⟩
    refine ⟨_, h.add k, fun x hx => ?_⟩
    change f _ + g _ = _
    rw [ha _ hx, hb _ hx, add_apply (h.on.par k.on),
      B.add (h.num hx) (k.num hx)]
  neg_mem' := by
    rintro f ⟨a, h, ha⟩
    refine ⟨_, h.neg, fun x hx => ?_⟩
    change -(f _) = _
    rw [ha _ hx, neg_apply, B.neg (h.num hx)]
}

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
    ∃ s : B.G ((Sheet.HasPlus.plus I J)) ≃+ B.G I × B.G J,
      ∀ z ∈ ((Sheet.HasPlus.plus I J)).hi, s (B.pr _ z) =
        (B.pr I (I.X.fst J.X z), B.pr J (I.X.snd J.X z)) := by
  obtain ⟨f, hf⟩ := B.lift (Carries.fst I J)
  obtain ⟨g, hg⟩ := B.lift (Carries.snd I J)
  let p := f.prod g
  have e (z) (hz : z ∈ ((Sheet.HasPlus.plus I J)).hi) :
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

lemma split_pr {z} (hz : z ∈ ((Sheet.HasPlus.plus I J)).hi) :
    B.split I J (B.pr _ z) = (B.pr I (I.X.fst J.X z), B.pr J (I.X.snd J.X z)) :=
  (B.existsSplit I J).choose_spec z hz

lemma zip_pr (hx : x ∈ I.hi) (hy : y ∈ J.hi) :
    B.pr ((Sheet.HasPlus.plus I J)) (I.X.zip J.X x y) =
      (B.split I J).symm (B.pr I x, B.pr J y) := by
  apply (B.split I J).injective
  have hz : I.X.zip J.X x y ∈ ((Sheet.HasPlus.plus I J)).hi := zip_mem_box_of_mem _ _ hx hy
  rw [AddEquiv.apply_symm_apply, B.split_pr hz,
    fst_zip, snd_zip, id_apply (I.bound hx), id_apply (J.bound hy)]

def raw : Builder.Raw (Tile C) B.G where
  zero := .all 0
  plus := ((Sheet.HasPlus.plus · ·))
  pair I J := (B.split I J).symm
  wire := B.wire
  good := B.Good
  zero_subsingleton := by
    constructor
    intro u v
    obtain ⟨x, hx, rfl⟩ := B.surj _ u
    obtain ⟨y, hy, rfl⟩ := B.surj _ v
    have ex : x = 0 := by simpa using hx
    have ey : y = 0 := by simpa using hy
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
    refine ⟨r.wireArr f ⟨a, h, hf⟩, r.arrow_on .., fun x hx => ?_⟩
    rw [Builder.Raw.wireArr, r.arrow_single, hf x hx]
    exact ⟨a, h, hf⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end

-- Cat.Abel.Interval.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel.Realization
open Ob Arr
variable {C D : Sheet} (R : Realization C D)
variable {I J : Tile C} {x y : C.El}

lemma lift_id (e : I.X = J.X) (hi : I.hi ≤ J.hi) (lo : I.lo ≤ J.lo) :
    ∃ f, ((Sheet.Arr.On f (R.obj I) (R.obj J))) ∧
      ∀ x ∈ I.hi, f (R.cls I x) = R.cls J x := by
  obtain ⟨f, hf, h⟩ := R.induces (.byId e hi lo)
  exact ⟨f, hf, fun x hx => by rw [h x hx, id_apply (I.bound hx)]⟩

lemma inclusion (e : I.X = J.X) (hi : I.hi ≤ J.hi) (lo : I.lo = J.lo) :
    ∃ f, ((Sheet.Arr.On f (R.obj I) (R.obj J))) ∧ f.Mono ∧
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
    ∃ f, ((Sheet.Arr.On f (R.obj I) (R.obj J))) ∧ f.Epi ∧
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

lemma ob_plus (X Y : C.Ob) : R.ob ((Sheet.HasPlus.plus X Y)) = (Sheet.HasPlus.plus (R.ob X) (R.ob Y)) := by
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
    rw [Cut.mem_sg, e]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (R.el_mem (hu hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, R.el_mem (hu hx)⟩
  exact eq.symm ▸ i.im.adm

lemma el_zip {Y : C.Ob} (hx : x ∈ X.full) (hy : y ∈ Y.full) :
    R.el ((Sheet.HasPlus.plus X Y)) (X.zip Y x y) =
      (R.ob X).zip (R.ob Y) (R.el X x) (R.el Y y) := by
  rw [R.el_mem hx, R.el_mem hy, R.el_mem (zip_memP ..), Tile.all_plus]
  exact R.zip (I := .all X) (J := .all Y) hx hy

def copy : ElCopy C D where
  ob := R.ob
  el := R.el
  split X Y := ((Sheet.HasPlus.plus (R.ob X) (R.ob Y))).id
  el_mem h := (R.el_mem h).symm ▸ R.mem (I := .all _) h
  inj := R.el_inj
  surj {X _} hy := by
    obtain ⟨x, hx, rfl⟩ := R.surj (.all X) hy
    exact ⟨x, hx, R.el_mem hx⟩
  adm := R.adm
  on_split X Y := ⟨(R.ob_plus X Y).symm, rfl⟩
  iso_split _ _ := iso_id _
  zip hx hy := by rw [R.el_zip hx hy, id_apply (zip_memP ..)]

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
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel.Realization
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel

theorem exists_book (C : Sheet) :
    ∃ (D : Sheet) (_ : D.Ab) (j : C.Map D) (_ : j.Total) (_ : j.PP),
      j.Embeds ∧ j.StrictAdd ∧ Nonempty (Book j) := by
  obtain ⟨D, ⟨R⟩⟩ := exists_realization C
  obtain ⟨ab⟩ := R.ab
  exact ⟨D, ab, R.copy.F, inferInstance, inferInstance,
    R.embeds, R.copy.strictAdd R.zero (fun _ _ => rfl), R.book⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end

-- Cat.Abel.Class.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
variable {C D : Sheet} {I : Tile C}
variable {j : C.Map D} [j.PP] {x y : D.El}
namespace Window
open Classical in
def cls (A : Window j I) (x : D.El) : D.El :=
  if h : x ∈ A.hi then (A.valid.mem_hi.mp h).choose else 0
variable (A : Window j I)

lemma rel_cls (hx : x ∈ j.cut I.hi) : A.Rel x (A.cls x) := by
  rw [← A.eq_hi] at hx
  unfold cls
  rw [dite_eq_left hx]
  exact Exists.choose_spec _

lemma of_rel (r : A.Rel x y) : x ∈ j.cut I.hi ∧ A.cls x = y := by
  have h := A.eq_hi ▸ r.hi
  exact ⟨h, A.valid.unique (A.rel_cls h) r⟩

lemma cls_i (x) : A.cls (A.i x) = A.p x :=
  (A.of_rel (A.valid.rel x)).2

lemma surj (hx : x ∈ A.obj.full) : ∃ y ∈ j.cut I.hi, A.cls y = x := by
  obtain ⟨y, r⟩ := A.valid.exists_rel hx
  exact ⟨y, A.of_rel r⟩

lemma mem (hx : x ∈ j.cut I.hi) : A.cls x ∈ A.obj.full :=
  A.valid.obj_mem (A.rel_cls hx)

lemma add (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut I.hi) :
    A.cls (x + y) = A.cls x + A.cls y :=
  (A.of_rel ((A.rel_cls hx).add (A.rel_cls hy))).2

lemma ker (hx : x ∈ j.cut I.hi) : A.cls x = 0 ↔ x ∈ j.cut I.lo := by
  rw [← A.eq_lo]
  exact (A.valid.mem_lo_iff (A.rel_cls hx)).symm

lemma sub_lo (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut I.hi) :
    x - y ∈ j.cut I.lo ↔ A.cls x = A.cls y := by
  rw [← A.eq_lo]
  exact A.valid.sub_mem_lo_iff (A.rel_cls hx) (A.rel_cls hy)

lemma mem_pull {U : D.Cut} (hx : x ∈ j.cut I.hi) :
    x ∈ A.pull U ↔ A.cls x ∈ U :=
  A.valid.mem_pull_iff (A.rel_cls hx)

lemma pull_hi (U : D.Cut) : A.pull U ≤ j.cut I.hi :=
  A.eq_hi ▸ A.pull_le_hi U

lemma pull_lo (U : D.Cut) : j.cut I.lo ≤ A.pull U :=
  A.eq_lo ▸ A.lo_le_pull U

lemma full_cls {X : C.Ob} (d : j.Dom X) (hx : x ∈ (j.ob X).full) :
    (full j X d).cls x = x :=
  ((full j X d).of_rel (rel_whole_iff.mpr ⟨rfl, hx⟩)).2

lemma full_pull {X : C.Ob} (d : j.Dom X) {U : D.Cut} (hu : U ≤ (j.ob X).full) :
    (full j X d).pull U = U :=
  (pull_whole (j.ob X) U).trans (inf_eq_left.mpr hu)

def canon [D.Ab] (d : j.Dom I.X) : Window j I where
  toSlice := (j.ob I.X).slice (j.cut I.lo) (j.cut I.hi)
  dom := d
  valid := valid_slice ..
  eq_host := rfl
  eq_hi := hi_slice (j.cut_le_full d I.bound)
  eq_lo := lo_slice (j.cut_mono I.led) (j.cut_le_full d I.bound)
end Window

lemma reflect_eq [j.Reflects] {X : C.Ob} (d : j.Dom X)
    {U V} (hu : U ≤ X.full) (hv : V ≤ X.full) (e : j.cut U = j.cut V) : U = V :=
  le_antisymm (Map.Reflects.le_of d hu hv (le_of_eq e))
    (Map.Reflects.le_of d hv hu (le_of_eq e.symm))

lemma has_window (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] (X : D.Ob) :
    ∃ I, ∃ A : Window j I, A.obj = X := by
  obtain ⟨Y, d, P, i, p, hi, mi, hp, ep⟩ := j.presents X
  let s : Slice D := {host := j.ob Y, obj := X, mid := P, i := i, p := p}
  have h : s.Valid := ⟨hi, hp, mi, ep⟩
  obtain ⟨U, hu, eu⟩ := Map.CutSurj.cut_surj Y d _ h.hi_le
  obtain ⟨L, hl, el⟩ := Map.CutSurj.cut_surj Y d _ h.lo_le
  have le : L ≤ U :=
    Map.Reflects.le_of d hl hu (by rw [el,eu]; exact s.lo_le_hi)
  exact ⟨⟨Y, U, L, le, hu⟩, ⟨s, d, h, rfl, eu.symm, el.symm⟩, rfl⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Test.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

structure Test (A : Window j I) (B : Window j J) (f : D.Arr)
    (T : Tile C) (a b : C.Arr) : Prop where
  on : (Sheet.Arr.On f A.obj B.obj)
  dom : j.Dom T.X
  left : Leg T I a
  right : Leg T J b
  eval {x : D.El} : x ∈ j.cut T.hi →
    f (A.cls (j.arr a x)) = B.cls (j.arr b x)

omit [j.PP] in
lemma arr_comp_on {X Y Z} (ha : (Sheet.Arr.On a X Y)) (hb : (Sheet.Arr.On b Y Z))
    (dx : j.Dom X) (dy : j.Dom Y) (dz : j.Dom Z) :
    j.arr ((Sheet.Arr.comp b a)) = (Sheet.Arr.comp (j.arr b) (j.arr a)) :=
  j.arr_comp (ha.tgt.trans hb.src.symm) (ha.src ▸ dx) (ha.tgt ▸ dy) (hb.tgt ▸ dz)

lemma cut_map_on {X Y} {U : C.Cut} (ha : (Sheet.Arr.On a X Y))
    (dx : j.Dom X) (dy : j.Dom Y) (hu : U ≤ X.full) :
    j.cut (a.map U) = (j.arr a).map (j.cut U) :=
  j.cut_map (ha.src ▸ dx) (ha.tgt ▸ dy) (ha.src ▸ hu)

lemma Leg.mem (ha : Leg T I a) (dt : j.Dom T.X) (di : j.Dom I.X)
    (hx : x ∈ j.cut T.hi) : j.arr a x ∈ j.cut I.hi :=
  j.cut_mono ha.hi (by
    rw [cut_map_on ha.on dt di T.bound]
    exact mem_map_of_mem _ hx)

lemma Leg.cover (ha : Leg T I a) (dt : j.Dom T.X) (di : j.Dom I.X)
    (cov : a.map T.hi = I.hi) (hx : x ∈ j.cut I.hi) :
    ∃ z ∈ j.cut T.hi, j.arr a z = x := by
  rw [← cov, cut_map_on ha.on dt di T.bound] at hx
  exact mem_map.mp hx

lemma Window.cover (A : Window j I) (ha : Leg T I a) (dt : j.Dom T.X)
    (cov : a.map T.hi = I.hi) (hx : x ∈ A.obj.full) :
    ∃ z ∈ j.cut T.hi, A.cls (j.arr a z) = x := by
  obtain ⟨y, hy, rfl⟩ := A.surj hx
  obtain ⟨z, hz, rfl⟩ := ha.cover dt A.dom cov hy
  exact ⟨z, hz, rfl⟩

lemma Tile.cover_id (I : Tile C) : I.X.id.map I.hi = I.hi :=
  (map_id _ _).trans (inf_eq_left.mpr I.bound)
namespace Test

lemma in_mem (h : Test A B f T a b) (hz : z ∈ j.cut T.hi) :
    j.arr a z ∈ j.cut I.hi :=
  h.left.mem h.dom A.dom hz

lemma out_mem (h : Test A B f T a b) (hz : z ∈ j.cut T.hi) :
    j.arr b z ∈ j.cut J.hi :=
  h.right.mem h.dom B.dom hz

lemma unique (h : Test A B f T a b) (k : Test A B g T a b)
    (cov : a.map T.hi = I.hi) : f = g := by
  apply h.on.ext k.on
  intro x hx
  obtain ⟨z, hz, rfl⟩ := A.cover h.left h.dom cov hx
  rw [h.eval hz, k.eval hz]

lemma pre (h : Test A B f T a b) (ds : j.Dom S.X) (hs : Leg S T s) :
    Test A B f S ((Sheet.Arr.comp a s)) ((Sheet.Arr.comp b s)) where
  on := h.on
  dom := ds
  left := h.left.comp hs
  right := h.right.comp hs
  eval hz := by
    rw [arr_comp_on hs.on h.left.on ds h.dom A.dom,
        arr_comp_on hs.on h.right.on ds h.dom B.dom]
    exact h.eval (hs.mem ds h.dom hz)

lemma identity (A : Window j I) (dt : j.Dom T.X) (ha : Leg T I a) :
    Test A A A.obj.id T a a :=
  ⟨on_self _, dt, ha, ha, fun hz => id_apply (A.mem (ha.mem dt A.dom hz))⟩

lemma id (A : Window j I) : Test A A A.obj.id I I.X.id I.X.id :=
  identity A A.dom (.id _)

lemma comp (k : Test B L g T b c) (h : Test A B f T a b) :
    Test A L ((Sheet.Arr.comp g f)) T a c :=
  ⟨k.on.comp h.on, h.dom, h.left, k.right, fun hz => by
    rw [comp_apply, h.eval hz, k.eval hz]⟩

lemma add (h : Test A B f T a b) (k : Test A B g T a c) :
    Test A B (f + g) T a (b + c) :=
  ⟨⟨h.on.src, h.on.tgt⟩, h.dom, h.left, h.right.add k.right, fun hz => by
    have hb := h.right.on
    have par := hb.par k.right.on
    rw [add_apply (h.on.par k.on), h.eval hz, k.eval hz,
      j.arr_add par (hb.src ▸ h.dom) (hb.tgt ▸ B.dom), add_apply (j.arr_par par), B.add (h.out_mem hz) (k.out_mem hz)]⟩

lemma full {X Y} (dx : j.Dom X) (dy : j.Dom Y) (ha : (Sheet.Arr.On a X Y)) :
    Test (.full j X dx) (.full j Y dy) (j.arr a) (.all X) X.id a :=
  ⟨j.arr_on ha, dx, Leg.id _, (Carries.all ha).toLeg, fun {z} hz => by
    rw [Tile.all_hi, j.cut_full dx] at hz
    rw [j.arr_id dx, id_apply hz, Window.full_cls dx hz,
      Window.full_cls dy ((j.arr_on ha).apply_mem z)]⟩
end Test
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Core.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

def nullCut (T I : Tile C) (a : C.Arr) : C.Cut :=
  T.hi ⊓ a.comap I.lo

lemma null_hi (T I : Tile C) (a : C.Arr) : nullCut T I a ≤ T.hi :=
  inf_le_left

lemma mem_null (ha : (Sheet.Arr.On a T.X I.X)) {u : C.El} :
    u ∈ nullCut T I a ↔ u ∈ T.hi ∧ a u ∈ I.lo := by
  unfold nullCut
  rw [Cut.mem_inf, mem_comap, ha.src]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, T.bound h.1, h.2⟩⟩

lemma Window.mem_null (A : Window j I) (dt : j.Dom T.X) (ha : Leg T I a) :
    z ∈ j.cut (nullCut T I a) ↔ z ∈ j.cut T.hi ∧ A.cls (j.arr a z) = 0 := by
  have le : a.comap I.lo ≤ T.X.full := ha.on.src ▸ comap_le_full ..
  rw [nullCut, j.cut_inf dt T.bound le,
    j.cut_comap (ha.on.src ▸ dt) (ha.on.tgt ▸ A.dom) (ha.on.tgt ▸ I.low),
    Cut.mem_inf, mem_comap, (j.arr_on ha.on).src]
  apply and_congr_right
  intro hz
  rw [A.ker (ha.mem dt A.dom hz), and_iff_right (j.cut_le_full dt T.bound hz)]

lemma Test.compat [j.Reflects] (h : Test A B f T a b) :
    nullCut T I a ≤ nullCut T J b := by
  apply Map.Reflects.le_of h.dom ((null_hi ..).trans T.bound) ((null_hi ..).trans T.bound)
  intro z hz
  obtain ⟨hz, zero⟩ := (A.mem_null h.dom h.left).mp hz
  exact (B.mem_null h.dom h.right).mpr ⟨hz, by rw [← h.eval hz, zero, map_zero]⟩

def kerCore (T J : Tile C) (a b : C.Arr) : C.Cut :=
  a.map (nullCut T J b)

def imCore (T J : Tile C) (b : C.Arr) : C.Cut :=
  b.map T.hi ⊔ J.lo

lemma Leg.ker_hi (ha : Leg T I a) (J : Tile C) (b : C.Arr) :
    kerCore T J a b ≤ I.hi :=
  (a.map_mono (null_hi ..)).trans ha.hi

lemma Leg.im_hi (hb : Leg T J b) :
    imCore T J b ≤ J.hi :=
  sup_le hb.hi J.led
namespace Test

lemma ker_bound (h : Test A B f T a b) :
    kerCore T J a b ≤ I.X.full :=
  (h.left.ker_hi J b).trans I.bound

lemma im_bound (h : Test A B f T a b) :
    imCore T J b ≤ J.X.full :=
  h.right.im_hi.trans J.bound

lemma pull_ker (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    A.pull f.ker = j.cut (kerCore T J a b) := by
  rw [kerCore, cut_map_on h.left.on h.dom A.dom ((null_hi ..).trans T.bound)]
  have iff (z) (hz : z ∈ j.cut T.hi) :
      j.arr a z ∈ A.pull f.ker ↔ z ∈ j.cut (nullCut T J b) := by
    have ha := h.in_mem hz
    rw [A.mem_pull ha, mem_ker, h.on.src, and_iff_right (A.mem ha),
      h.eval hz, B.mem_null h.dom h.right, and_iff_right hz]
  apply le_antisymm
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := h.left.cover h.dom A.dom cov (A.pull_hi _ hx)
    exact mem_map_of_mem _ ((iff z hz).mp hx)
  · apply map_le_iff.mpr
    intro z hz
    exact (iff z (j.cut_mono (null_hi ..) hz)).mpr hz

lemma pull_im (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    B.pull f.im = j.cut (imCore T J b) := by
  rw [imCore, j.cut_sup, cut_map_on h.right.on h.dom B.dom T.bound]
  apply le_antisymm
  · intro y hy
    have hy' := B.pull_hi _ hy
    rw [B.mem_pull hy', mem_im, h.on.src] at hy
    obtain ⟨x, hx, e⟩ := hy
    obtain ⟨z, hz, rfl⟩ := A.cover h.left h.dom cov hx
    rw [h.eval hz] at e
    have hsub := (B.sub_lo hy' (h.out_mem hz)).mpr e.symm
    exact Cut.mem_sup.mpr ⟨_, mem_map_of_mem _ hz, _, hsub, add_sub_cancel _ _⟩
  · refine sup_le (map_le_iff.mpr ?_) (B.pull_lo _)
    intro z hz
    rw [B.mem_pull (h.out_mem hz), ← h.eval hz]
    exact apply_mem_im ..

lemma exact_core [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi)
    {d} (k : Test B L g S c d) (cov' : c.map S.hi = J.hi) (ex : Exact f g) :
    imCore T J b = kerCore S K c d := by
  apply reflect_eq B.dom h.im_bound k.ker_bound
  rw [← h.pull_im cov, ← k.pull_ker cov', ex.eq]

lemma of_exact_core (h : Test A B f T a b) (cov : a.map T.hi = I.hi)
    {d} (k : Test B L g S c d) (cov' : c.map S.hi = J.hi)
    (e : imCore T J b = kerCore S K c d) : Exact f g := by
  refine ⟨h.on.tgt.trans k.on.src.symm, ?_⟩
  apply (B.valid.pull_inj (h.on.tgt ▸ f.im_le_full) (k.on.src ▸ g.ker_le_full)).mp
  rw [h.pull_im cov, k.pull_ker cov', e]

lemma mono_iff [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    f.Mono ↔ kerCore T J a b = I.lo := by
  rw [Mono, ← A.valid.pull_inj (h.on.src ▸ f.ker_le_full) bot_le,
      h.pull_ker cov, Slice.pull_bot, A.eq_lo]
  exact ⟨reflect_eq A.dom h.ker_bound I.low, congrArg _⟩

lemma epi_iff [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    f.Epi ↔ imCore T J b = J.hi := by
  rw [Epi, h.on.tgt, ← B.valid.pull_inj (h.on.tgt ▸ f.im_le_full) le_rfl,
      h.pull_im cov, B.valid.pull_full, B.eq_hi]
  exact ⟨reflect_eq B.dom h.im_bound J.bound, congrArg _⟩
end Test
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Mul.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
variable {C : Sheet} [C.Tensor] [C.Rectangle]
variable {I J K I' J' K' T S : Tile C}
variable {a b c a' b' c' : C.Arr}
namespace Tile

instance : One (Tile C) := ⟨.all 1⟩

instance : Mul (Tile C) :=
  ⟨fun i j => ⟨i.X * j.X, i.hi * j.hi, i.lo * j.hi ⊔ i.hi * j.lo,
    sup_le (mul_le_mul' i.led le_rfl) (mul_le_mul' le_rfl j.led),
    Cut.mul_le_full i.bound j.bound⟩⟩
omit [C.Rectangle] in lemma one_X : (1 : Tile C).X = 1 := rfl

lemma one_hi : (1 : Tile C).hi = 1 := full_one
omit [C.Rectangle] in lemma one_lo : (1 : Tile C).lo = ⊥ := rfl
variable (I J)

lemma mul_X : (I*J).X = I.X * J.X := rfl

lemma mul_hi : (I*J).hi = I.hi * J.hi := rfl

lemma mul_lo : (I*J).lo = I.lo * J.hi ⊔ I.hi * J.lo := rfl

instance : Monoid (Tile C) where
  one_mul _ := by apply Tile.ext <;> simp [mul_X, mul_hi, mul_lo, one_X, one_hi, one_lo]
  mul_one _ := by apply Tile.ext <;> simp [mul_X, mul_hi, mul_lo, one_X, one_hi, one_lo]
  mul_assoc _ _ _ := by
    apply Tile.ext <;> simp only [mul_X, mul_hi, mul_lo,
      Cut.sup_mul_cut, Cut.mul_sup_cut, mul_assoc, sup_assoc]

lemma all_mul (X Y : C.Ob) : all (X*Y) = all X * all Y := by
  apply Tile.ext <;> simp [mul_X, mul_hi, mul_lo, full_mul]

lemma swap_hi : (I.X.swap J.X).map (I*J).hi = (J*I).hi :=
  map_swap_mul I.bound J.bound

lemma swap_lo : (I.X.swap J.X).map (I*J).lo = (J*I).lo := by
  rw [mul_lo, mul_lo, map_sup, map_swap_mul I.low J.bound,
    map_swap_mul I.bound J.low, sup_comm]
end Tile

omit [C.Tensor] [C.Rectangle] in
lemma Leg.src_hi (ha : Leg T I a) : T.hi ≤ a.src.full :=
  ha.on.src ▸ T.bound

lemma Leg.mul (ha : Leg T I a) (hb : Leg S J b) :
    Leg (T*S) (I*J) (a*b) := by
  refine ⟨ha.on.mul hb.on, ?_⟩
  rw [Tile.mul_hi, map_mul_cut ha.src_hi hb.src_hi]
  exact mul_le_mul' ha.hi hb.hi

lemma Leg.mul_cover (ha : Leg T I a) (hb : Leg S J b)
    (ca : a.map T.hi = I.hi) (cb : b.map S.hi = J.hi) :
    (a*b).map (T*S).hi = (I*J).hi := by
  rw [Tile.mul_hi, Tile.mul_hi, map_mul_cut ha.src_hi hb.src_hi, ca, cb]

lemma Carries.swap (I J : Tile C) : Carries (I*J) (J*I) (I.X.swap J.X) :=
  ⟨⟨swap_on .., le_of_eq (I.swap_hi J)⟩, le_of_eq (I.swap_lo J)⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Whisker.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
variable {C : Sheet} [C.Tensor] [C.Rectangle]
variable {I J K I' J' K' T S : Tile C}
variable {a b c a' b' c' : C.Arr}

def Clean (K : Tile C) : Prop :=
  K.lo = ⊥ ∨ C.PureRects

private lemma strip {U : C.Cut} (hu : U ≤ I.hi)
    (h : U = I.hi ∨ Clean K) :
    (U * K.hi) ⊓ (I.hi * K.lo) ≤ U * K.lo := by
  rcases h with rfl | bot | pure
  · exact inf_le_right
  · simp [bot]
  · let := pure
    rw [Cut.mul_inf_mul_cut (hu.trans I.bound) I.bound K.bound K.low,
      inf_eq_left.mpr hu, inf_eq_right.mpr K.led]

private lemma strip_sup {U : C.Cut} (hu : U ≤ I.hi)
    (h : U ⊔ I.lo = I.hi ∨ Clean K) :
    (U * K.hi) ⊓ (I*K).lo ≤ I.lo * K.hi ⊔ U * K.lo :=
  calc
    _ ≤ ((U ⊔ I.lo) * K.hi) ⊓ (I*K).lo :=
        inf_le_inf (mul_le_mul' le_sup_left le_rfl) le_rfl
    _ = ( ((U ⊔ I.lo) * K.hi) ⊓ (I.hi * K.lo)) ⊔ (I.lo * K.hi) := by
        rw [inf_sup_assoc_of_le _ (mul_le_mul' le_sup_right le_rfl), Tile.mul_lo,
          sup_comm (I.lo * K.hi)]
    _ ≤ ((U ⊔ I.lo) * K.lo) ⊔ (I.lo * K.hi) :=
        sup_le_sup (strip (sup_le hu I.led) h) le_rfl
    _ ≤ _ := by
        rw [Cut.sup_mul_cut]
        exact sup_le (sup_le le_sup_right
          ((mul_le_mul' le_rfl K.led).trans le_sup_left)) le_sup_left

lemma imCore_mul (ha : Leg T I a) (K : Tile C) :
    imCore (T*K) (I*K) (a * K.X.id) =
      imCore T I a * K.hi ⊔ I.hi * K.lo := by
  rw [imCore, Tile.mul_hi, map_mul_id ha.src_hi K.bound,
    Tile.mul_lo, imCore, Cut.sup_mul_cut, sup_assoc]
variable [C.FlatRects]

private lemma null_small (ha : Leg T I a) (K : Tile C) :
    nullCut T I a * K.hi ⊔ T.hi * K.lo =
      (T*K).hi ⊓ (a * K.X.id).comap (I.lo * K.hi ⊔ a.map T.hi * K.lo) := by
  have hm : T.hi * K.lo ≤ T.hi * K.hi := mul_le_mul' le_rfl K.led
  have hs : T.hi * K.lo ≤ (a * K.X.id).src.full := by
    rw [src_mul, src_id]
    exact Cut.mul_le_full ha.src_hi K.low
  rw [← map_mul_id ha.src_hi K.low, comap_sup_map, inf_eq_left.mpr hs,
    Tile.mul_hi, ← inf_sup_assoc_of_le _ hm,
    nullCut, Cut.inf_mul_cut ha.src_hi (a.comap_le_full _) K.bound,
    comap_mul_cut (ha.on.tgt ▸ I.low) K.bound, ← inf_assoc,
    inf_eq_left.mpr (mul_le_mul' ha.src_hi le_rfl)]

lemma null_le_mul (ha : Leg T I a) (K : Tile C) :
    nullCut T I a * K.hi ⊔ T.hi * K.lo ≤ nullCut (T*K) (I*K) (a * K.X.id) := by
  rw [null_small ha]
  exact inf_le_inf le_rfl (comap_mono _ (sup_le_sup le_rfl (mul_le_mul' ha.hi le_rfl)))

lemma null_mul (ha : Leg T I a) (cond : imCore T I a = I.hi ∨ Clean K) :
    nullCut (T*K) (I*K) (a * K.X.id) = nullCut T I a * K.hi ⊔ T.hi * K.lo := by
  apply le_antisymm _ (null_le_mul ha K)
  rw [null_small ha]
  apply le_inf inf_le_left
  have le := (ha.mul (.id K)).src_hi
  rw [← map_le_iff_le_comap (inf_le_left.trans le),
      map_inf_comap, Tile.mul_hi, map_mul_id ha.src_hi K.bound]
  exact strip_sup ha.hi cond

lemma kerCore_mul (ha : Leg T I a) (hb : Leg T J b)
    (cov : a.map T.hi = I.hi) (cond : imCore T J b = J.hi ∨ Clean K) :
    kerCore (T*K) (J*K) (a * K.X.id) (b * K.X.id) =
      kerCore T J a b * K.hi ⊔ I.hi * K.lo := by
  rw [kerCore, null_mul hb cond, map_sup,
      map_mul_id ((null_hi ..).trans ha.src_hi) K.bound,
      map_mul_id ha.src_hi K.low, cov]
  rfl

lemma whisker_compat (ha : Leg T I a) (hb : Leg T J b)
    (cov : a.map T.hi = I.hi) (compat : nullCut T I a ≤ nullCut T J b) (K : Tile C) :
    nullCut (T*K) (I*K) (a * K.X.id) ≤ nullCut (T*K) (J*K) (b * K.X.id) := by
  have epi : imCore T I a = I.hi := by rw [imCore, cov, sup_eq_left.mpr I.led]
  rw [null_mul ha (.inl epi)]
  exact (sup_le_sup (mul_le_mul' compat le_rfl) le_rfl).trans (null_le_mul hb K)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Descend.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

private lemma realize_leg (A : Window j I) (dt : j.Dom T.X)
    (ha : Leg T I a) (i : D.Arr) (hi : i.im = j.cut T.hi) :
    ∃ r, ((Sheet.Arr.On r i.src A.obj)) ∧ ∀ x, r x = A.cls (j.arr a (i x)) := by
  have tgt : ((Sheet.Arr.comp (j.arr a) i)).tgt = A.i.tgt :=
    (j.arr_on ha.on).tgt.trans A.i_on.tgt.symm
  have le : ((Sheet.Arr.comp (j.arr a) i)).im ≤ A.i.im := by
    rw [A.i_im]
    exact map_le_iff.mpr (fun x _ => ha.mem dt A.dom (hi ▸ i.apply_mem_im x))
  obtain ⟨g, hg, e⟩ := (exists_comp_eq_iff A.valid.mono tgt).mpr le
  exact ⟨(Sheet.Arr.comp A.p g), ⟨hg.src, A.valid.p.tgt⟩, fun x => by
    rw [← comp_apply (j.arr a), ← e, comp_apply, comp_apply, A.cls_i]⟩
variable [D.Reg]

lemma descend (A : Window j I) (B : Window j J) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) (cov : a.map T.hi = I.hi)
    (compat : nullCut T I a ≤ nullCut T J b) :
    ∃ f, Test A B f T a b := by
  have hi := im_incl (j.cut_le_full dt T.bound)
  generalize (j.ob T.X).incl (j.cut T.hi) = i at hi
  obtain ⟨r, hr, er⟩ := realize_leg A dt ha i hi
  obtain ⟨s, hs, es⟩ := realize_leg B dt hb i hi
  have epi : r.Epi := by
    apply epi_iff.mpr
    intro x hx
    obtain ⟨z, hz, rfl⟩ := A.cover ha dt cov (hr.tgt ▸ hx)
    obtain ⟨y, hy, rfl⟩ := mem_im.mp (hi.symm ▸ hz)
    exact ⟨y, hr.src ▸ hy, er y⟩
  have src := hs.src.trans hr.src.symm
  have le : r.ker ≤ s.ker := by
    intro x hx
    rw [mem_ker, er] at hx
    have hh := (A.mem_null dt ha).mpr ⟨hi ▸ i.apply_mem_im x, hx.2⟩
    rw [mem_ker, src, es]
    exact ⟨hx.1, ((B.mem_null dt hb).mp (j.cut_mono compat hh)).2⟩
  obtain ⟨f, on, e⟩ := (exists_eq_comp_iff epi src).mpr le
  rw [hr.tgt, hs.tgt] at on
  refine ⟨f, on, dt, ha, hb, ?_⟩
  intro z hz
  rw [← hi] at hz
  obtain ⟨y, _, rfl⟩ := mem_im.mp hz
  rw [← er, ← comp_apply, e, es]

lemma solution (hf : (Sheet.Arr.On f A.obj B.obj)) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) :
    ∃ V : D.Cut, ∀ z, z ∈ V ↔ z ∈ j.cut T.hi ∧
      f (A.cls (j.arr a z)) = B.cls (j.arr b z) := by
  have hi := im_incl (j.cut_le_full dt T.bound)
  generalize (j.ob T.X).incl (j.cut T.hi) = i at hi
  obtain ⟨r, hr, er⟩ := realize_leg A dt ha i hi
  obtain ⟨s, hs, es⟩ := realize_leg B dt hb i hi
  have e (x) : x ∈ ((Sheet.Arr.comp f r) - s).ker ↔ x ∈ i.src.full ∧
      f (A.cls (j.arr a (i x))) = B.cls (j.arr b (i x)) := by
    rw [mem_ker, src_sub, src_comp, hr.src, sub_apply ((hf.comp hr).par hs),
      comp_apply, er, es, Base.sub_eq_zero]
  refine ⟨i.map ((Sheet.Arr.comp f r) - s).ker, fun z => ?_⟩
  rw [← hi, mem_im, mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [e] at hx
    exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, eq⟩
    exact ⟨x, (e x).mpr ⟨hx, eq⟩, rfl⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Universal.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

private lemma cut_pair (di : j.Dom I.X) (dj : j.Dom J.X)
    (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut J.hi) :
    ∃ z ∈ j.cut ((Sheet.HasPlus.plus I J)).hi,
      j.arr (I.X.fst J.X) z = x ∧ j.arr (I.X.snd J.X) z = y := by
  have h := zip_mem_box_of_mem (j.ob I.X) (j.ob J.X) hx hy
  rw [← j.addator_box di dj I.bound J.bound] at h
  obtain ⟨z, hz, e⟩ := mem_map.mp h
  refine ⟨z, hz, ?_, ?_⟩
  · rw [← j.fst_addator, comp_apply, e, fst_zip]
    exact id_apply (j.cut_le_full di I.bound hx)
  · rw [← j.snd_addator, comp_apply, e, snd_zip]
    exact id_apply (j.cut_le_full dj J.bound hy)

lemma Leg.pair (ha : Leg S I a) (hb : Leg S J b) :
    Leg S ((Sheet.HasPlus.plus I J)) (a.pair b) :=
  ⟨ha.on.pair hb.on, map_le_iff.mpr fun _ hx => by
    rw [ha.on.pair_apply hb.on]
    exact zip_mem_box_of_mem _ _ (ha.num hx) (hb.num hx)⟩
variable [j.Embeds] [D.Reg]

private lemma restrict_solution (hf : (Sheet.Arr.On f A.obj B.obj)) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) :
    ∃ U, U ≤ T.hi ∧
      (∀ z, z ∈ j.cut U ↔ z ∈ j.cut T.hi ∧
        f (A.cls (j.arr a z)) = B.cls (j.arr b z)) ∧
      ∀ S s, Leg S T s → Test A B f S ((Sheet.Arr.comp a s)) ((Sheet.Arr.comp b s)) → s.map S.hi ≤ U := by
  obtain ⟨V, h⟩ := solution (A := A) (B := B) hf dt ha hb
  have le : V ≤ j.cut T.hi := fun z hz => ((h z).mp hz).1
  obtain ⟨U, hu, rfl⟩ := Map.CutSurj.cut_surj _ dt V (le.trans (j.cut_le_full dt T.bound))
  refine ⟨U, Map.Reflects.le_of dt hu T.bound le, h, ?_⟩
  intro S s hs t
  apply Map.Reflects.le_of dt (hs.hi.trans T.bound) hu
  rw [cut_map_on hs.on t.dom dt S.bound]
  apply map_le_iff.mpr
  intro z hz
  have e := t.eval hz
  rw [arr_comp_on hs.on ha.on t.dom dt A.dom, arr_comp_on hs.on hb.on t.dom dt B.dom] at e
  exact (h _).mpr ⟨hs.mem t.dom dt hz, e⟩

private lemma lift_test (A : Window j I) (B : Window j J)
    (hf : (Sheet.Arr.On f A.obj B.obj)) (ds : j.Dom S.X) (hc : Leg S I c) :
    ∃ T a b, Test A B f T ((Sheet.Arr.comp c a)) b ∧ Leg T S a ∧ a.map T.hi = S.hi ∧
    ∀ R u v, Leg R S u → Test A B f R ((Sheet.Arr.comp c u)) v →
        ∃ s, Leg R T s ∧ (Sheet.Arr.comp a s) = u ∧ (Sheet.Arr.comp b s) = v := by
  let a := S.X.fst J.X
  let b := S.X.snd J.X
  have ha : Leg ((Sheet.HasPlus.plus S J)) S a := (Carries.fst S J).toLeg
  have hb : Leg ((Sheet.HasPlus.plus S J)) J b := (Carries.snd S J).toLeg
  have d : j.Dom ((Sheet.HasPlus.plus S J)).X := j.dom_plus ds B.dom
  obtain ⟨U, hu, sol, factor⟩ :=
    restrict_solution (A := A) (B := B) hf d (hc.comp ha) hb
  let T := Tile.sub _ _ (hu.trans ((Sheet.HasPlus.plus S J)).bound)
  have ha' : Leg T S a := ⟨ha.on, (a.map_mono hu).trans ha.hi⟩
  have hb' : Leg T J b := ⟨hb.on, (b.map_mono hu).trans hb.hi⟩
  refine ⟨T, a, b, ⟨hf, d, hc.comp ha', hb', fun hz => ((sol _).mp hz).2⟩,
    ha', le_antisymm ha'.hi ?_, ?_⟩
  · apply Map.Reflects.le_of ds S.bound (ha'.hi.trans S.bound)
    rw [cut_map_on ha'.on d ds T.bound]
    intro x hx
    obtain ⟨y, hy, e⟩ := B.surj (hf.apply_mem (A.cls (j.arr c x)))
    obtain ⟨z, hz, e1, e2⟩ := cut_pair ds B.dom hx hy
    refine mem_map.mpr ⟨z, (sol z).mpr ⟨hz, ?_⟩, e1⟩
    change j.arr a z = x at e1
    change j.arr b z = y at e2
    rw [arr_comp_on ha.on hc.on d ds A.dom, comp_apply, e1, e2, e]
  · intro R u v hul t
    have hs := hul.pair t.right
    have hv := t.right.on
    have eu : (Sheet.Arr.comp a (u.pair v)) = u := fst_comp_pairP hul.on.tgt hv.tgt
    have ev : (Sheet.Arr.comp b (u.pair v)) = v :=
      snd_comp_pair hul.on.tgt hv.tgt (hul.on.src.trans hv.src.symm)
    exact ⟨_, ⟨hs.on, factor _ _ hs (by rw [comp_assoc, eu, ev]; exact t)⟩, eu, ev⟩

lemma universal_test (A : Window j I) (B : Window j J) (hf : (Sheet.Arr.On f A.obj B.obj)) :
    ∃ T a b, Test A B f T a b ∧ a.map T.hi = I.hi ∧
    ∀ S u v, Test A B f S u v → ∃ s, Leg S T s ∧ (Sheet.Arr.comp a s) = u ∧ (Sheet.Arr.comp b s) = v := by
  obtain ⟨T, a, b, h, ha, cov, factor⟩ := lift_test A B hf A.dom (.id I)
  rw [id_comp ha.on.tgt] at h
  exact ⟨T, a, b, h, cov, fun _ _ _ t =>
    factor _ _ _ t.left (by rw [id_comp t.left.on.tgt]; exact t)⟩

lemma has_test (A : Window j I) (B : Window j J) (hf : (Sheet.Arr.On f A.obj B.obj)) :
    ∃ T a b, Test A B f T a b ∧ a.map T.hi = I.hi := by
  obtain ⟨T,a,b,h,cov,_⟩ := universal_test A B hf
  exact ⟨T,a,b,h,cov⟩

lemma joint_comp (A : Window j I) (B : Window j J) (L : Window j K)
    (hf : (Sheet.Arr.On f A.obj B.obj)) (hg : (Sheet.Arr.On g B.obj L.obj)) :
    ∃ T a b c, Test A B f T a b ∧ Test B L g T b c ∧ a.map T.hi = I.hi := by
  obtain ⟨S, u, v, h, cov⟩ := has_test A B hf
  obtain ⟨T, s, c, k, hs, cov', _⟩ := lift_test B L hg h.dom h.right
  exact ⟨T, (Sheet.Arr.comp u s), (Sheet.Arr.comp v s), c, h.pre k.dom hs, k, by rw [map_comp, cov', cov]⟩

lemma joint_add (A : Window j I) (B : Window j J)
    (hf : (Sheet.Arr.On f A.obj B.obj)) (hg : (Sheet.Arr.On g A.obj B.obj)) :
    ∃ T a b c, Test A B f T a b ∧ Test A B g T a c ∧ a.map T.hi = I.hi := by
  obtain ⟨S, u, v, h, cov⟩ := has_test A B hf
  obtain ⟨T, s, c, k, hs, cov', _⟩ := lift_test A B hg h.dom h.left
  exact ⟨T, (Sheet.Arr.comp u s), (Sheet.Arr.comp v s), c, h.pre k.dom hs, k, by rw [map_comp, cov', cov]⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Acts.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
variable {C D : Sheet} {I J K I' J' K' T S : Tile C} {a b c a' b' c' : C.Arr}
variable {j : C.Map D} [j.PP] [j.Total]
variable {f g f' g' : D.Arr}
namespace Book

abbrev Check (w : Book j) (I J : Tile C) (f : D.Arr) :=
  Test (w.page I) (w.page J) f

def Acts (w : Book j) (I J : Tile C) (f : D.Arr) (a : C.Arr) : Prop :=
  w.Check I J f I I.X.id a
variable {w : Book j}
namespace Acts

lemma check (h : w.Acts I J f a) : w.Check I J f I I.X.id a := h

lemma on (h : w.Acts I J f a) : (Sheet.Arr.On f (w.idx I) (w.idx J)) := h.check.on

lemma leg (h : w.Acts I J f a) : Leg I J a := h.check.right

lemma test (h : w.Acts I J f a) (hb : Leg T I b) :
    w.Check I J f T b ((Sheet.Arr.comp a b)) := by
  have t := h.check.pre (j.dom_all _) hb
  rw [id_comp hb.on.tgt] at t
  exact t

lemma unique (h : w.Acts I J f a) (k : w.Acts I J g a) : f = g :=
  h.check.unique k.check I.cover_id

lemma comp (k : w.Acts J K g b) (h : w.Acts I J f a) :
    w.Acts I K ((Sheet.Arr.comp g f)) ((Sheet.Arr.comp b a)) :=
  (k.test h.leg).comp h.check
end Acts
variable (w)

lemma acts_id (I) : w.Acts I I (w.idx I).id I.X.id := Test.id _

lemma acts_arr {X Y} (ha : (Sheet.Arr.On a X Y)) :
    w.Acts (.all X) (.all Y) (j.arr a) a := by
  unfold Acts Check
  rw [w.page_all, w.page_all]
  exact Test.full _ _ ha

lemma has_act [D.Reg] (ha : Carries I J a) : ∃ f, w.Acts I J f a := by
  apply descend _ _ (j.dom_all _) (.id _) ha.toLeg I.cover_id
  intro x hx
  obtain ⟨hx,h⟩ := (mem_null (Leg.id I).on).mp hx
  rw [id_apply (I.bound hx)] at h
  exact (mem_null ha.on).mpr ⟨hx, ha.den h⟩
end Book
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.TensorArr.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel.Book
open Ob Arr
variable {C D : Sheet} {I J K I' J' K' T S : Tile C} {a b c a' b' c' : C.Arr}
variable {j : C.Map D} [j.PP] [j.Total]
variable {f g f' g' : D.Arr}
variable [C.Tensor] [C.Rectangle]
variable (w : Book j)
section
variable [C.FlatRects] [j.Embeds] [D.Reg]

private lemma whisker (hf : (Sheet.Arr.On f (w.idx I) (w.idx J))) (K : Tile C) :
    ∃ g, ∀ T a b, w.Check I J f T a b →
      ∀ S c, Leg S K c → w.Check (I*K) (J*K) g (T*S) (a*c) (b*c) := by
  obtain ⟨R, u, v, h, cov, factor⟩ := universal_test (w.page I) (w.page J) hf
  obtain ⟨g,t⟩ := descend (w.page (I*K)) (w.page (J*K)) (j.dom_all _)
    (h.left.mul (.id K)) (h.right.mul (.id K))
    (h.left.mul_cover (.id K) cov K.cover_id)
    (whisker_compat h.left h.right cov h.compat K)
  refine ⟨g, ?_⟩
  intro T a b k S c hc
  obtain ⟨s,hs,rfl,rfl⟩ := factor _ _ _ k
  have t' := t.pre (j.dom_all _) (hs.mul hc)
  rw [← comp_mul_comp (hs.on.tgt.trans h.left.on.src.symm) hc.on.tgt,
      ← comp_mul_comp (hs.on.tgt.trans h.right.on.src.symm) hc.on.tgt, id_comp hc.on.tgt] at t'
  exact t'

private lemma whisker_left (hf : (Sheet.Arr.On f (w.idx I) (w.idx J))) (K : Tile C) :
    ∃ g, ∀ T a b, w.Check I J f T a b →
      ∀ S c, Leg S K c → w.Check (K*I) (K*J) g (S*T) (c*a) (c*b) := by
  obtain ⟨g,hg⟩ := whisker w hf K
  obtain ⟨l,hl⟩ := w.has_act (.swap K I)
  obtain ⟨r,hr⟩ := w.has_act (.swap J K)
  refine ⟨(Sheet.Arr.comp r ((Sheet.Arr.comp g l))), ?_⟩
  intro T a b t S c hc
  have L := hl.test (hc.mul t.left)
  rw [swap_nat_on hc.on t.left.on] at L
  have M := (hg _ _ _ t _ _ hc).pre (j.dom_all _) (Carries.swap S T).toLeg
  have N := (hr.test M.right).comp (M.comp L)
  rw [← swap_nat_on hc.on t.right.on, ← comp_assoc (J.X.swap K.X), swap_swap,
      id_comp (hc.on.mul t.right.on).tgt] at N
  exact N

private lemma exists_product (hf : (Sheet.Arr.On f (w.idx I) (w.idx J)))
    (hg : (Sheet.Arr.On g (w.idx I') (w.idx J'))) :
    ∃ p, ∀ T a b, w.Check I J f T a b →
      ∀ S c d, w.Check I' J' g S c d → w.Check (I*I') (J*J') p (T*S) (a*c) (b*d) := by
  obtain ⟨r,hr⟩ := whisker w hf I'
  obtain ⟨s,hs⟩ := whisker_left w hg J
  exact ⟨(Sheet.Arr.comp s r), fun _ _ _ t _ _ _ u =>
    (hs _ _ _ u _ _ t.right).comp (hr _ _ _ t _ _ u.left)⟩
end

structure Ops where
  mul : D.Arr → D.Arr → D.Arr
  checks {I J I' J' : Tile C} {f g : D.Arr} {T S : Tile C} {a b c d : C.Arr} :
    w.Check I J f T a b → w.Check I' J' g S c d →
      w.Check (I*I') (J*J') (mul f g) (T*S) (a*c) (b*d)
  braid : D.Ob → D.Ob → D.Arr
  swap (I J : Tile C) : w.Acts (I*J) (J*I) (braid (w.idx I) (w.idx J)) (I.X.swap J.X)

omit [C.Tensor] [C.Rectangle] in
lemma on_idx (f : D.Arr) :
    (Sheet.Arr.On f (w.idx (w.idx.symm f.src)) (w.idx (w.idx.symm f.tgt))) :=
  ⟨(w.idx.apply_symm_apply _).symm, (w.idx.apply_symm_apply _).symm⟩

lemma has_ops [C.FlatRects] [j.Embeds] [D.Reg] : Nonempty (Ops w) := by
  choose mul hm using fun f g => exists_product w (w.on_idx f) (w.on_idx g)
  choose swap hs using fun X Y =>
    w.has_act (.swap (w.idx.symm X) (w.idx.symm Y))
  refine ⟨mul, ?_, swap, ?_⟩
  · intro I J I' J' f g T S a b c d h k
    have hf : (Sheet.Arr.On f (w.idx I) (w.idx J)) := h.on
    have hg : (Sheet.Arr.On g (w.idx I') (w.idx J')) := k.on
    have hp := hm f g
    simp only [hf.src, hf.tgt, hg.src, hg.tgt, Equiv.symm_apply_apply] at hp
    exact hp _ _ _ h _ _ _ k
  · intro I J
    simpa only [Equiv.symm_apply_apply] using hs (w.idx I) (w.idx J)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel.Book
end
end
end

-- Cat.Abel.TensorLaws.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel.Book
open Ob Arr
variable {C D : Sheet} {I J K I' J' K' T S : Tile C} {a b c a' b' c' : C.Arr}
variable {j : C.Map D} [j.PP] [j.Total]
variable {f g f' g' : D.Arr}
variable [C.Tensor] [C.Rectangle]
namespace Ops
variable {w : Book j} (p : w.Ops)

lemma acts_mul (h : w.Acts I J f a) (k : w.Acts I' J' g c) :
    w.Acts (I*I') (J*J') (p.mul f g) (a*c) := by
  unfold Acts
  rw [Tile.mul_X, Ob.id_mul]
  exact p.checks h.check k.check

lemma mul_id (I J) : p.mul (w.idx I).id (w.idx J).id = (w.idx (I*J)).id := by
  have h := w.acts_id (I*J)
  rw [Tile.mul_X, Ob.id_mul] at h
  exact (p.acts_mul (w.acts_id I) (w.acts_id J)).unique h

lemma swap_swap (I J) :
    (Sheet.Arr.comp (p.braid (w.idx I) (w.idx J)) (p.braid (w.idx J) (w.idx I))) = (w.idx (J*I)).id := by
  have h := (p.swap I J).comp (p.swap J I)
  rw [Ob.swap_swap] at h
  exact h.unique (w.acts_id _)

lemma braid_mul (I J K) :
    p.braid (w.idx (I*J)) (w.idx K) =
    (Sheet.Arr.comp (p.mul (p.braid (w.idx I) (w.idx K)) (w.idx J).id) (p.mul (w.idx I).id (p.braid (w.idx J) (w.idx K)))) := by
  have h := p.swap (I*J) K
  rw [Tile.mul_X, swap_mul_left] at h
  apply h.unique
  rw [show I*J*K = I*(J*K) from mul_assoc .., ← mul_assoc K]
  apply Acts.comp (p.acts_mul (p.swap I K) (w.acts_id J))
  rw [mul_assoc]
  exact p.acts_mul (w.acts_id I) (p.swap J K)
variable [D.Reg] [j.Embeds]

omit [C.Tensor] [C.Rectangle] in
private lemma test (w : Book j) (f : D.Arr) :
    ∃ I J T a b, w.Check I J f T a b ∧ a.map T.hi = I.hi :=
  ⟨_,_,has_test (w.page _) (w.page _) (w.on_idx f)⟩

lemma one_mul_arr (f : D.Arr) : p.mul (w.idx 1).id f = f := by
  obtain ⟨_,_,_,_,_,h,cov⟩ := test w f
  have t := p.checks (w.acts_id 1).check h
  simp only [Tile.one_X, id_one, one_mul] at t
  exact t.unique h cov

lemma mul_one_arr (f : D.Arr) : p.mul f (w.idx 1).id = f := by
  obtain ⟨_,_,_,_,_,h,cov⟩ := test w f
  have t := p.checks h (w.acts_id 1).check
  simp only [Tile.one_X, id_one, mul_one] at t
  exact t.unique h cov

lemma assoc (f g r : D.Arr) : p.mul (p.mul f g) r = p.mul f (p.mul g r) := by
  obtain ⟨_,_,_,_,_,h,cv⟩ := test w f
  obtain ⟨_,_,_,_,_,k,cw⟩ := test w g
  obtain ⟨_,_,_,_,_,l,cx⟩ := test w r
  have t := p.checks (p.checks h k) l
  have v := p.checks k l
  simp only [mul_assoc] at t
  exact t.unique (p.checks h v)
    (h.left.mul_cover v.left cv (k.left.mul_cover l.left cw cx))

lemma add (par : f.Par g) (r : D.Arr) :
    p.mul (f+g) r = p.mul f r + p.mul g r := by
  obtain ⟨I,J,_,_,_,h0,_⟩ := test w f
  obtain ⟨_,_,_,_,_,l,cx⟩ := test w r
  obtain ⟨_,_,_,_,h,k,cv⟩ := joint_add (w.page I) (w.page J) h0.on
    (g := g) ⟨par.src.symm.trans h0.on.src, par.tgt.symm.trans h0.on.tgt⟩
  have t := p.checks (h.add k) l
  rw [add_mul_arr (h.right.on.par k.right.on)] at t
  exact t.unique ((p.checks h l).add (p.checks k l)) (h.left.mul_cover l.left cv cx)

omit [C.Tensor] [C.Rectangle] in
private lemma chain (w : Book j) (m : f.tgt = g.src) :
    ∃ I J K T a b c, w.Check I J f T a b ∧ w.Check J K g T b c ∧ a.map T.hi = I.hi := by
  have h := w.on_idx f
  rw [m] at h
  exact ⟨_,_,_,joint_comp (w.page _) (w.page _) (w.page _) h (w.on_idx g)⟩

lemma comp (m : f.tgt = g.src) (m' : f'.tgt = g'.src) :
    p.mul ((Sheet.Arr.comp g f)) ((Sheet.Arr.comp g' f')) = (Sheet.Arr.comp (p.mul g g') (p.mul f f')) := by
  obtain ⟨_,_,_,_,_,_,_,h,k,cv⟩ := chain w m
  obtain ⟨_,_,_,_,_,_,_,h',k',cv'⟩ := chain w m'
  exact (p.checks (k.comp h) (k'.comp h')).unique
    ((p.checks k k').comp (p.checks h h')) (h.left.mul_cover h'.left cv cv')

lemma natural (f g : D.Arr) :
    (Sheet.Arr.comp (p.braid f.tgt g.tgt) (p.mul f g)) = (Sheet.Arr.comp (p.mul g f) (p.braid f.src g.src)) := by
  obtain ⟨I,J,T,a,b,h,cv⟩ := test w f
  obtain ⟨K,L,S,c,d,k,cw⟩ := test w g
  rw [h.on.src, h.on.tgt, k.on.src, k.on.tgt]
  have lhs := ((p.swap J L).test (h.right.mul k.right)).comp (p.checks h k)
  have r := (p.swap I K).test (h.left.mul k.left)
  rw [swap_nat_on h.left.on k.left.on] at r
  rw [swap_nat_on h.right.on k.right.on] at lhs
  apply lhs.unique _ (h.left.mul_cover k.left cv cw)
  exact ((p.checks k h).pre (j.dom_all _) (Carries.swap T S).toLeg).comp r

lemma mul_on (f g : D.Arr) :
    (Sheet.Arr.On (p.mul f g) (w.idx (w.idx.symm f.src * w.idx.symm g.src)) (w.idx (w.idx.symm f.tgt * w.idx.symm g.tgt))) := by
  obtain ⟨_,_,_,h,_⟩ := has_test (w.page _) (w.page _) (w.on_idx f)
  obtain ⟨_,_,_,k,_⟩ := has_test (w.page _) (w.page _) (w.on_idx g)
  exact (p.checks h k).on
end Ops

structure Compatible (w : Book j) [D.Tensor] : Prop where
  one : w.idx 1 = 1
  prod (I J : Tile C) : w.idx (I*J) = w.idx I * w.idx J
  checks {I J I' J' : Tile C} {f g : D.Arr} {T S : Tile C} {a b c d : C.Arr} :
    w.Check I J f T a b → w.Check I' J' g S c d →
      w.Check (I*I') (J*J') (f*g) (T*S) (a*c) (b*d)
  swap (I J : Tile C) : w.Acts (I*J) (J*I) ((w.idx I).swap (w.idx J)) (I.X.swap J.X)

lemma compatible_tensor (w : Book j) [C.FlatRects] [j.Embeds] [D.Reg] :
    ∃ (_ : D.Tensor), w.Compatible := by
  obtain ⟨p⟩ := w.has_ops
  let m (X Y : D.Ob) := w.idx (w.idx.symm X * w.idx.symm Y)
  let : Monoid D.Ob := {
    one := w.idx 1
    mul := m
    one_mul X := by change m (w.idx 1) X = X; simp [m]
    mul_one X := by change m X (w.idx 1) = X; simp [m]
    mul_assoc X Y Z := by change m (m X Y) Z = m X (m Y Z); simp [m, mul_assoc] }
  have prod (I J) : w.idx (I*J) = w.idx I * w.idx J := by
    change _ = m _ _
    simp [m]
  let : Monoid D.Arr := {
    one := (w.idx 1).id
    mul := p.mul
    one_mul := p.one_mul_arr
    mul_one := p.mul_one_arr
    mul_assoc := p.assoc }
  let t : D.Tensor := {
    braid := p.braid
    src_mul f g := (p.mul_on f g).src
    tgt_mul f g := (p.mul_on f g).tgt
    id_one := rfl
    id_mul X Y := by
      obtain ⟨I,rfl⟩ := w.idx.surjective X
      obtain ⟨J,rfl⟩ := w.idx.surjective Y
      rw [← prod]
      exact (p.mul_id I J).symm
    comp_mul_comp := p.comp
    addMul := p.add
    braid_nat := p.natural
    braid_on X Y := by
      obtain ⟨I,rfl⟩ := w.idx.surjective X
      obtain ⟨J,rfl⟩ := w.idx.surjective Y
      rw [← prod, ← prod]
      exact (p.swap I J).on
    braid_braid X Y := by
      obtain ⟨I,rfl⟩ := w.idx.surjective X
      obtain ⟨J,rfl⟩ := w.idx.surjective Y
      rw [← prod]
      exact p.swap_swap I J
    braid_mul X Y Z := by
      obtain ⟨I,rfl⟩ := w.idx.surjective X
      obtain ⟨J,rfl⟩ := w.idx.surjective Y
      obtain ⟨K,rfl⟩ := w.idx.surjective Z
      rw [← prod]
      exact p.braid_mul I J K }
  exact ⟨t, rfl, prod, p.checks, p.swap⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel.Book
end
end
end

-- Cat.Abel.TensorExact.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel.Book.Compatible
open Ob Arr
variable {C D : Sheet} {I J K I' J' K' T S : Tile C} {a b c a' b' c' : C.Arr}
variable {j : C.Map D} [j.PP] [j.Total]
variable {f g f' g' : D.Arr}
variable [C.Tensor] [C.Rectangle]
variable [D.Tensor] {w : Book j} (p : w.Compatible)
include p
section
variable [j.Embeds] [D.Reg]

lemma epi_whisker (e : f.Epi) (K : Tile C) : (f * (w.idx K).id).Epi := by
  obtain ⟨I, hi⟩ := w.idx.surjective f.src
  obtain ⟨J, hj⟩ := w.idx.surjective f.tgt
  obtain ⟨T,a,b,t,cov⟩ := has_test (w.page I) (w.page J) (f := f) ⟨hi.symm,hj.symm⟩
  have u := p.checks t (w.acts_id K).check
  rw [u.epi_iff (t.left.mul_cover (.id K) cov K.cover_id), imCore_mul t.right,
    (t.epi_iff cov).mp e, Tile.mul_hi]
  exact sup_eq_left.mpr (mul_le_mul' le_rfl K.led)
variable [C.FlatRects]

lemma exact_whisker (ex : Exact f g) (cond : g.Epi ∨ Clean K) :
    Exact (f * (w.idx K).id) (g * (w.idx K).id) := by
  have hf := w.on_idx f
  rw [ex.mid] at hf
  obtain ⟨_,_,_,t,cov⟩ := has_test (w.page _) (w.page _) hf
  obtain ⟨_,_,_,u,cov'⟩ := has_test (w.page _) (w.page _) (w.on_idx g)
  apply (p.checks t (w.acts_id K).check).of_exact_core
    (t.left.mul_cover (.id K) cov K.cover_id)
    (p.checks u (w.acts_id K).check)
    (u.left.mul_cover (.id K) cov' K.cover_id)
  rw [u.epi_iff cov'] at cond
  rw [imCore_mul t.right, kerCore_mul u.left u.right cov' cond, t.exact_core cov u cov' ex]

lemma flat (h : Clean K) : (w.idx K).Flat := fun _ _ ex => p.exact_whisker ex (.inr h)

lemma rightExact : D.RightExact where
  epi X := by
    obtain ⟨K,rfl⟩ := w.idx.surjective X
    exact fun _ e => p.epi_whisker e K
  exact X := by
    obtain ⟨K,rfl⟩ := w.idx.surjective X
    exact fun _ _ ex e => p.exact_whisker ex (.inl e)

lemma biexact (h : C.PureRects) : D.Biexact where
  flat X := by
    obtain ⟨K,rfl⟩ := w.idx.surjective X
    exact p.flat (.inr h)

lemma flatImage : j.FlatImage where
  flat_sub {X P i} d hi mi := by
    obtain ⟨U,hu,e⟩ := Map.CutSurj.cut_surj X d _ (hi.tgt ▸ i.im_le_full)
    let s : D.Slice := { host := j.ob X, obj := P, mid := P, i := i, p := P.id }
    have hs : s.Valid := ⟨hi, on_self _, mi, epi_id _⟩
    let I := Tile.sub X U hu
    let A := w.page I
    have lo : A.lo = s.lo := by
      rw [A.eq_lo, s.lo_eq]
      change j.cut ⊥ = i.map P.id.ker
      rw [ker_id, map_bot, j.cut_bot]
    obtain ⟨r, hr, iso⟩ := A.valid.exists_over_iso hs A.eq_host lo (A.eq_hi.trans e)
    exact (p.flat (K := I) (.inl rfl)).iso hr.obj iso
end

lemma acts_mul (h : w.Acts I J f a) (k : w.Acts I' J' g b) :
    w.Acts (I*I') (J*J') (f*g) (a*b) := by
  unfold Acts
  rw [Tile.mul_X, Ob.id_mul]
  exact p.checks h.check k.check

lemma ob_one : j.ob 1 = 1 := (w.idx_all 1).symm.trans p.one

lemma ob_mul (X Y) : j.ob (X*Y) = j.ob X * j.ob Y := by
  rw [← w.idx_all, Tile.all_mul, p.prod, w.idx_all, w.idx_all]

lemma arr_mul (a b : C.Arr) : j.arr (a*b) = j.arr a * j.arr b := by
  have h := w.acts_arr (a.on_self.mul b.on_self)
  rw [Tile.all_mul, Tile.all_mul] at h
  exact h.unique (p.acts_mul (w.acts_arr a.on_self) (w.acts_arr b.on_self))

lemma arr_swap (X Y : C.Ob) : j.arr (X.swap Y) = (j.ob X).swap (j.ob Y) := by
  have h := w.acts_arr (swap_on X Y)
  rw [Tile.all_mul, Tile.all_mul] at h
  rw [← w.idx_all, ← w.idx_all]
  exact h.unique (p.swap _ _)

omit [C.Tensor] [C.Rectangle] [D.Tensor] p in
private lemma im_inc {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full)
    (h : w.Acts (.sub X U hu) (.all X) f X.id) :
    f.im = j.cut U := by
  have e := h.check.pull_im (Tile.cover_id _)
  have tgt := h.on.tgt.trans (w.idx_all X)
  rw [w.page_all, Window.full_pull _ (tgt ▸ f.im_le_full)] at e
  change f.im = j.cut (X.id.map U ⊔ ⊥) at e
  rwa [sup_bot_eq, map_id, inf_eq_left.mpr hu] at e

omit p in
private lemma sub_mul {X Y : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    Tile.sub X U hu * Tile.sub Y V hv =
      Tile.sub (X*Y) (U*V) (Cut.mul_le_full hu hv) := by
  apply Tile.ext
  · rfl
  · rfl
  · change ⊥ * V ⊔ U * ⊥ = ⊥
    simp

lemma cut_mul [D.Reg] [D.Rectangle] {X Y : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    j.cut (U*V) = j.cut U * j.cut V := by
  have c : Carries (.sub X U hu) (.all X) X.id := .byId rfl hu le_rfl
  have c' : Carries (.sub Y V hv) (.all Y) Y.id := .byId rfl hv le_rfl
  obtain ⟨f,h⟩ := w.has_act c
  obtain ⟨g,k⟩ := w.has_act c'
  have t := p.acts_mul h k
  rw [sub_mul, ← Tile.all_mul, ← Ob.id_mul] at t
  rw [← im_inc _ t, im_mul, im_inc hu h, im_inc hv k]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel.Book.Compatible
end
end
end

-- Cat.Abel.Existence.lean
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

theorem abel (C : Sheet) :
    ∃ (D : Sheet) (_ : D.Ab) (j : C.Map D) (_ : j.Total) (_ : j.PP),
      j.Embeds ∧ j.Spans ∧ j.StrictAdd ∧ Function.Injective j.ob := by
  obtain ⟨D, d, j, t, m, e, s, ⟨w⟩⟩ := exists_book C
  exact ⟨D, d, j, t, m, e, w.spans, s, w.injective⟩

theorem tensor (C : Sheet) [C.Tensor] [C.Rectangle] [C.FlatRects] :
    ∃ (D : Sheet) (_ : D.Ab) (_ : D.Tensor) (_ : D.Rectangle)
      (_ : D.RightExact) (j : C.Map D) (_ : j.Total) (_ : j.PP) (_ : j.Sym),
      j.Embeds ∧ j.Spans ∧ j.StrictAdd ∧ j.StrictMul ∧ j.Rect ∧
      j.FlatImage ∧ Function.Injective j.ob ∧ (C.PureRects → D.Biexact) := by
  obtain ⟨D, d, j, t, m, e, s, ⟨w⟩⟩ := exists_book C
  obtain ⟨ten,p⟩ := w.compatible_tensor
  let rex := p.rightExact
  let rect := regRectangle D
  have stamp := j.strictData p.ob_one p.arr_mul p.arr_swap
  let sym := stamp.sym
  have sm : j.StrictMul := stamp.strictMul
  refine ⟨D, d, ten, rect, rex, j, t, m, sym, e, w.spans, s, sm, ⟨?_⟩,
    p.flatImage, w.injective, p.biexact⟩
  intro X Y dx dy U V hu hv
  rw [Map.StrictMul.split_id X Y dx dy, p.cut_mul hu hv, map_id]
  exact inf_eq_left.mpr (Cut.mul_le_full (j.cut_le_full dx hu) (j.cut_le_full dy hv))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end

-- Cat.Abel.Charge.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}
variable (q : C.Charge)

lemma Window.charge {r : D.Charge} (pres : j.Preserves q r) (A : Window j I) :
    r.obj A.obj = q I.hi - q I.lo := by
  rw [A.valid.charge_obj, A.eq_hi, A.eq_lo, pres A.dom I.bound, pres A.dom I.low]

lemma Test.balance [j.Reflects] (h : Test A B f T a b)
    (cov : a.map T.hi = I.hi) :
    q I.hi - q (kerCore T J a b) = q (imCore T J b) - q J.lo := by
  have ha : T.hi ≤ a.src.full := h.left.on.src ▸ T.bound
  have e : nullCut T J b ⊓ a.ker = T.hi ⊓ a.ker := by
    apply le_antisymm (inf_le_inf_right _ (null_hi ..))
    exact le_inf (le_trans (inf_le_inf_left _ (a.comap_mono bot_le)) h.compat) inf_le_right
  rw [imCore, ← q.gap_eq_sup, q.gap_map b (h.right.on.src ▸ T.bound),
    ← cov, kerCore, q.map_eq_gap ha, q.map_eq_gap ((null_hi ..).trans ha)]
  unfold Charge.gap
  rw [e, sub_sub_sub_cancel_right]
  rfl
variable [D.Ab] [j.Embeds]

lemma weight_eq (A : Window j I) (B : Window j J) (eq : A.obj = B.obj) :
    q I.hi - q I.lo = q J.hi - q J.lo := by
  obtain ⟨_,_,_,h,cov⟩ := has_test A B (f := A.obj.id) ⟨rfl,eq⟩
  have e := h.balance q cov
  rw [(h.mono_iff cov).mp (mono_id _), (h.epi_iff cov).mp (epi_id _)] at e
  exact e

lemma weight_add (A : Window j I) (B : Window j J) (L : Window j K)
    (hf : (Sheet.Arr.On f A.obj B.obj)) (hg : (Sheet.Arr.On g B.obj L.obj)) (ex : ShortExact f g) :
    (q I.hi - q I.lo) + (q K.hi - q K.lo) = q J.hi - q J.lo := by
  obtain ⟨_,_,_,h,cov⟩ := has_test A B hf
  obtain ⟨_,_,_,k,cov'⟩ := has_test B L hg
  have u := h.balance q cov
  have v := k.balance q cov'
  rw [(h.mono_iff cov).mp ex.mono, h.exact_core cov k cov' ex.toExact] at u
  rw [(k.epi_iff cov').mp ex.epi] at v
  rw [u, ← v, add_comm, sub_add_sub_cancel]
variable [j.Spans]
variable (j)

lemma weight_charge :
    ∃ r : D.Charge, ∀ I, ∀ A : Window j I, r.obj A.obj = q I.hi - q I.lo := by
  choose i w hw using has_window j
  let d (X : D.Ob) := q (i X).hi - q (i X).lo
  have add (f g : D.Arr) (ex : ShortExact f g) :
      d f.src + d g.tgt = d g.src :=
    weight_add q (w f.src) (w g.src) (w g.tgt)
      ⟨(hw _).symm, ex.mid.trans (hw _).symm⟩ ⟨(hw _).symm, (hw _).symm⟩ ex
  refine ⟨Charge.ofSES d add, fun I A => ?_⟩
  rw [Charge.ofSES_obj]
  exact weight_eq q (w A.obj) A (hw A.obj)

lemma charge : ∃! r : D.Charge, j.Preserves q r := by
  obtain ⟨r,h⟩ := weight_charge j q
  refine ⟨r, ?_, ?_⟩
  · intro X U d hu
    let A : Window j (.sub X U hu) := .canon d
    have e := h _ A
    rw [A.valid.charge_obj, A.eq_hi, A.eq_lo] at e
    change r (j.cut U) - r (j.cut ⊥) = q U - q ⊥ at e
    simpa only [j.cut_bot, Charge.zero, sub_zero] using e
  · intro s hs
    apply Charge.ext_obj
    intro X
    obtain ⟨I,A,rfl⟩ := has_window j X
    exact (A.charge q hs).trans (h I A).symm
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [C.Length]

lemma length : ∃ (_ : D.Length), j.LengthPreserving := by
  obtain ⟨r, hr⟩ := (charge j (Length.charge C)).exists
  have mono : Monotone r := by
    apply r.mono_of_nonneg
    intro X
    obtain ⟨I,A,rfl⟩ := has_window j X
    rw [A.charge _ hr]
    exact sub_nonneg.mpr (len_mono I.led)
  let := r.toLength mono
  exact ⟨inferInstance, Map.lengthPreserving_iff.mpr hr⟩
variable [D.Length] [j.LengthPreserving]
include j

lemma ranked [C.Ranked] : D.Ranked := by
  apply Ranked.ofPos
  intro X h
  obtain ⟨I,A,rfl⟩ := has_window j X
  rw [A.valid.rk_obj, A.eq_hi, A.eq_lo, j.len_cut A.dom I.bound, j.len_cut A.dom I.low]
  apply sub_pos.mpr
  apply Ranked.strict
  refine lt_of_le_of_ne I.led ?_
  intro eq
  apply h
  apply (A.valid.pull_inj le_rfl bot_le).mp
  rw [A.valid.pull_full, Slice.pull_bot, A.eq_hi, A.eq_lo, eq]
open Set

lemma complete [C.Complete] : D.Complete := by
  let := ranked j
  apply Complete.ofFiber
  intro X
  obtain ⟨I,A,rfl⟩ := has_window j X
  let p (U : Icc I.lo I.hi) := A.push (j.cut U.val)
  have back (U) : A.pull (p U) = j.cut U.val :=
    A.valid.pull_push (A.eq_lo ▸ j.cut_mono U.property.1) (A.eq_hi ▸ j.cut_mono U.property.2)
  have le (U) : p U ≤ A.obj.full := A.valid.push_le _
  have iso : Isometry p := by
    apply Isometry.of_dist_eq
    intro U V
    rw [← A.valid.dist_pull (le U) (le V), back, back]
    exact j.dist_cut A.dom (U.property.2.trans I.bound) (V.property.2.trans I.bound)
  have onto : range p = Iic A.obj.full := by
    ext Z
    constructor
    · rintro ⟨U,rfl⟩
      exact le U
    · intro hz
      obtain ⟨U,hu,e⟩ := Map.CutSurj.cut_surj _ A.dom _ (A.eq_host ▸ A.valid.pull_le Z)
      have lo := Map.Reflects.le_of A.dom I.low hu (e.symm ▸ A.pull_lo Z)
      have hi := Map.Reflects.le_of A.dom hu I.bound (e.symm ▸ A.pull_hi Z)
      exact ⟨⟨U,lo,hi⟩, (congrArg A.push e).trans (A.valid.push_pull hz)⟩
  let := (Cut.isComplete_Icc I.lo I.hi).completeSpace_coe
  rw [← onto]
  exact iso.isUniformInducing.isComplete_range
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Product.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C D : Sheet}
section
variable [D.Tensor] [D.Length]

private def MulRank (A B : D.Ob) : Prop := (A * B).rk = A.rk * B.rk

private lemma MulRank.flip {A B : D.Ob} (h : MulRank A B) : MulRank B A := by
  have e := (iso_swap B A).rk_eq
  rw [src_swap, tgt_swap] at e
  exact e.trans (h.trans (mul_comm ..))
variable [D.Biexact]

private lemma MulRank.seq {B : D.Ob} {f g : D.Arr} (ex : ShortExact f g)
    (h : MulRank f.src B) (k : MulRank f.tgt B) : MulRank g.tgt B := by
  unfold MulRank at *
  have e := (ex.mul_id B).rk_eq
  rw [src_mul, tgt_mul, tgt_mul, src_id, tgt_id, h, k, ex.rk_eq, add_mul] at e
  exact add_left_cancel e.symm

private lemma MulRank.span [D.Reg] (j : C.Map D) [j.Spans] (A B : D.Ob)
    (h : ∀ X, j.Dom X → ∀ i : D.Arr, i.tgt = j.ob X → i.Mono → MulRank i.src B) :
    MulRank A B := by
  obtain ⟨X,d,P,i,p,⟨rfl,t⟩,mi,⟨s,rfl⟩,ep⟩ := j.presents A
  let k := p.src.incl p.ker
  have tk : k.tgt = i.src := (tgt_incl ..).trans s
  have ex : ShortExact k p :=
    ⟨⟨tgt_incl .., im_incl p.ker_le_full⟩, mono_incl .., ep⟩
  apply MulRank.seq ex
  · exact h X d ((Sheet.Arr.comp i k)) t (mi.comp ex.mono tk)
  · rw [tk]
    exact h X d i t mi

private lemma mulRank_src [D.Rectangle] {i k : D.Arr} (mi : i.Mono) (mk : k.Mono) :
    MulRank i.src k.src ↔ len (i.im * k.im) = len i.im * len k.im := by
  rw [← im_mul, len_im, len_im, len_im, mi.len_eq, mk.len_eq, (mi.mul mk).len_eq, src_mul]
  rfl
end
variable [D.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  [D.Tensor] [D.Rectangle] [D.Length] [D.Biexact]
  (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] [j.Sym] [j.Rect] [j.LengthPreserving]
include j

omit [D.Ab] [D.Biexact] [j.Embeds] [j.Spans] in
private lemma product_image {X Y} (d : j.Dom X) (e : j.Dom Y)
    {U V} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (j.cut U * j.cut V) = len (j.cut U) * len (j.cut V) := by
  have m : (j.split X Y).Mono := (j.splits.split_iso _ _ d e).mono
  have s : (j.split X Y).src = j.ob (X * Y) := (j.splits.split_on X Y).src
  have dom := j.splits.dom_mul d e
  have le := Cut.mul_le_full hu hv
  rw [← Map.Rect.split_cut X Y d e U V hu hv, m.len_map (s ▸ j.cut_le_full dom le),
    j.len_cut dom le, Cut.len_mul hu hv, j.len_cut d hu, j.len_cut e hv]

private lemma product_rank (A B : D.Ob) : MulRank A B := by
  apply MulRank.span j
  intro X d i ti mi
  apply MulRank.flip
  apply MulRank.span j
  intro Y e k tk mk
  apply MulRank.flip
  obtain ⟨U,hu,u⟩ := Map.CutSurj.cut_surj X d i.im (ti ▸ i.im_le_full)
  obtain ⟨V,hv,v⟩ := Map.CutSurj.cut_surj Y e k.im (tk ▸ k.im_le_full)
  rw [mulRank_src mi mk, ← u, ← v]
  exact product_image j d e hu hv

lemma product_length : D.ProductLength where
  len_one := by
    have h := j.splits.unit_iso.rk_eq.symm
    rw [j.splits.unit_on.src, j.splits.unit_on.tgt, j.rk_ob j.splits.dom_one, rk_one (C := C)] at h
    rw [← Rectangle.full_one]
    exact h
  len_mul hu hv := by
    rw [← im_incl hu, ← im_incl hv, ← mulRank_src (mono_incl ..) (mono_incl ..)]
    exact product_rank j _ _
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end

-- Cat.Abel.Follow.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
variable {C D E : Sheet} {j : C.Map D} [j.PP] {F : C.Map E} [F.PP]

structure PairWin (j : C.Map D) [j.PP] (F : C.Map E) [F.PP] where
  tile : Tile C
  src : Window j tile
  tgt : Window F tile

structure Follows (P Q : PairWin j F) (f : D.Arr) (g : E.Arr) : Prop where
  src : (Sheet.Arr.On f P.src.obj Q.src.obj)
  tgt : (Sheet.Arr.On g P.tgt.obj Q.tgt.obj)
  tests {T a b} : Test P.src Q.src f T a b → Test P.tgt Q.tgt g T a b
variable [D.Reg] [j.Embeds] {P Q R : PairWin j F} {f f' : D.Arr} {g g' : E.Arr}

lemma has_follower [E.Reg] (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X) (P Q : PairWin j F)
    (hf : (Sheet.Arr.On f P.src.obj Q.src.obj)) : ∃ g, Follows P Q f g := by
  obtain ⟨T, a, b, h, cov, factor⟩ := universal_test P.src Q.src hf
  obtain ⟨g, hg⟩ :=
    descend P.tgt Q.tgt (dom h.dom) h.left h.right cov h.compat
  refine ⟨g, hf, hg.on, ?_⟩
  intro S u v t
  obtain ⟨s, hs, rfl, rfl⟩ := factor S u v t
  exact hg.pre (dom t.dom) hs
namespace Follows

omit [D.Reg] [j.Embeds] in
lemma id (h : Follows P P P.src.obj.id g) : g = P.tgt.obj.id :=
  (h.tests (.id P.src)).unique (.id P.tgt) P.tile.cover_id

lemma add (h : Follows P Q f g) (k : Follows P Q f' g')
    {r} (l : Follows P Q (f + f') r) : r = g + g' := by
  obtain ⟨_,_,_,_,u,v,cov⟩ := joint_add P.src Q.src h.src k.src
  exact (l.tests (u.add v)).unique ((h.tests u).add (k.tests v)) cov

lemma comp (h : Follows P Q f g) (k : Follows Q R f' g')
    {r} (l : Follows P R ((Sheet.Arr.comp f' f)) r) : r = (Sheet.Arr.comp g' g) := by
  obtain ⟨_,_,_,_,u,v,cov⟩ := joint_comp P.src Q.src R.src h.src k.src
  exact (l.tests (v.comp u)).unique ((k.tests v).comp (h.tests u)) cov

lemma exactPair (h : Follows P Q f g) (k : Follows Q R f' g')
    (ex : Exact f f') : Exact g g' := by
  obtain ⟨_,_,_,u,cov⟩ := has_test P.src Q.src h.src
  obtain ⟨_,_,_,v,cov'⟩ := has_test Q.src R.src k.src
  exact (h.tests u).of_exact_core cov (k.tests v) cov' (u.exact_core cov v cov' ex)
end Follows

def PairWin.full {X} (d : j.Dom X) (d' : F.Dom X) : PairWin j F :=
  ⟨.all X, .full j X d, .full F X d'⟩

omit [D.Reg] [j.Embeds] in
lemma Follows.full {a : C.Arr} {dx dy dx' dy'}
    (h : Follows (j := j) (F := F)
      (.full (X := a.src) dx dx') (.full (X := a.tgt) dy dy') (j.arr a) g) :
    g = F.arr a :=
  (h.tests (.full dx dy a.on_self)).unique (.full dx' dy' a.on_self)
    (Tile.all a.src).cover_id

lemma Follows.full_im {X} {d : j.Dom X} {d' : F.Dom X}
    (h : Follows P (.full d d') f g) {U} (hu : U ≤ X.full) (im : f.im = j.cut U) :
    g.im = F.cut U := by
  have hf : (Sheet.Arr.On f P.src.obj (j.ob X)) := h.src
  obtain ⟨T,a,b,t,cov⟩ := has_test P.src (.full j X d) hf
  have t' : Test P.tgt (.full F X d') g T a b := h.tests t
  have e : U = imCore T (.all X) b := by
    apply reflect_eq d hu t.im_bound
    rw [← im, ← t.pull_im cov, Window.full_pull d (hf.tgt ▸ f.im_le_full)]
  have hg : (Sheet.Arr.On g P.tgt.obj (F.ob X)) := h.tgt
  rw [e, ← t'.pull_im cov, Window.full_pull d' (hg.tgt ▸ g.im_le_full)]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Abel
end
end
end
