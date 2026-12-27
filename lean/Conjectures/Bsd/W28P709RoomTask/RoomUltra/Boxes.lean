import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Replacement

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- Cat/Abel/Realize
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel

private theorem eqsub {T : Type*} [AddGroup T] {x y : T} : x - y = 0 ↔ x = y := sub_eq_zero
open Ob Arr

structure Boxes (C : Sheet) where
  G : Tile C → Type 1
  [grp : ∀ I, AddCommGroup (G I)]
  pr (I : Tile C) : C.El → G I
  surj (I : Tile C) (u : G I) : ∃ x ∈ I.hi, pr I x = u
  ker {I : Tile C} {x} : x ∈ I.hi → (pr I x = 0 ↔ x ∈ I.lo)
  add {I : Tile C} {x y} : x ∈ I.hi → y ∈ I.hi → pr I (x + y) = pr I x + pr I y

instance {C : Sheet} (B : Boxes C) (I : Tile C) : AddCommGroup (B.G I) := B.grp I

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
    B.add hx (I.hi.neg_mem hy), B.neg hy, ← sub_eq_add_neg, eqsub]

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
  zero_mem' := ⟨_, .zero I J, fun _ _ => by simp⟩, add_mem' := by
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
    ∃ s : B.G (HasPlus.plus I J) ≃+ B.G I × B.G J,
      ∀ z ∈ (HasPlus.plus I J).hi, s (B.pr _ z) =
        (B.pr I (I.X.fst J.X z), B.pr J (I.X.snd J.X z)) := by
  obtain ⟨f, hf⟩ := B.lift (Carries.fst I J)
  obtain ⟨g, hg⟩ := B.lift (Carries.snd I J)
  let p := f.prod g
  have e (z) (hz : z ∈ (HasPlus.plus I J).hi) :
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

lemma split_pr {z} (hz : z ∈ (HasPlus.plus I J).hi) :
    B.split I J (B.pr _ z) = (B.pr I (I.X.fst J.X z), B.pr J (I.X.snd J.X z)) :=
  (B.existsSplit I J).choose_spec z hz

lemma zip_pr (hx : x ∈ I.hi) (hy : y ∈ J.hi) :
    B.pr (HasPlus.plus I J) (I.X.zip J.X x y) =
      (B.split I J).symm (B.pr I x, B.pr J y) := by
  apply (B.split I J).injective
  have hz : I.X.zip J.X x y ∈ (HasPlus.plus I J).hi := zip_mem_box_of_mem _ _ hx hy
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
    refine ⟨r.wireArr f ⟨a, h, hf⟩, ⟨rfl,rfl⟩, fun x hx => ?_⟩
    rw [Builder.Raw.wireArr, r.arrow_single, hf x hx]
    exact ⟨a,h,hf⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end

-- Cat/Abel/Interval
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel.Realization
open Ob Arr

variable {C D : Sheet} (R : Realization C D)
variable {I J : Tile C} {x y : C.El}

lemma lift_id (e : I.X = J.X) (hi : I.hi ≤ J.hi) (lo : I.lo ≤ J.lo) :
    ∃ f, (Arr.On f (R.obj I) (R.obj J)) ∧
      ∀ x ∈ I.hi, f (R.cls I x) = R.cls J x := by
  obtain ⟨f, hf, h⟩ := R.induces (.byId e hi lo)
  exact ⟨f, hf, fun x hx => by rw [h x hx, id_apply (I.bound hx)]⟩

lemma inclusion (e : I.X = J.X) (hi : I.hi ≤ J.hi) (lo : I.lo = J.lo) :
    ∃ f, (Arr.On f (R.obj I) (R.obj J)) ∧ f.Mono ∧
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
    ∃ f, (Arr.On f (R.obj I) (R.obj J)) ∧ f.Epi ∧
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

lemma ob_plus (X Y : C.Ob) : R.ob (HasPlus.plus X Y) = HasPlus.plus (R.ob X) (R.ob Y) := by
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
    R.el (Ob.plus X Y) (X.zip Y x y) =
      (R.ob X).zip (R.ob Y) (R.el X x) (R.el Y y) := by
  rw [R.el_mem hx, R.el_mem hy, R.el_mem (zip_mem ..)]
  change R.cls (Tile.all (HasPlus.plus X Y)) _ = _
  rw [Tile.all_plus]
  exact R.zip (I := .all X) (J := .all Y) hx hy

def copy : ElCopy C D where
  ob := R.ob
  el := R.el
  split X Y := (Ob.plus (R.ob X) (R.ob Y)).id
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

end
