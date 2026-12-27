import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Simulation

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- C03/Envelope/Pretopology
section
namespace Conjectures.Bsd.SeedC03.Builder.Preadd

open Sheet

variable {O : Type 1} {Hom : O → O → Type 1}
  [∀ A B, AddCommGroup (Hom A B)] (P : Preadd O Hom)

def LeftCancel {A B} (f : Hom A B) : Prop :=
  ∀ ⦃C⦄ (g : Hom C A), P.comp f g = 0 → g = 0

structure Pretopology where
  Cover {A B} : Hom A B → Prop
  has_zero : ∃ z, P.id z = 0
  cancel {A B X} (e : Hom A B) (f : Hom B X) :
    Cover e → P.comp f e = 0 → f = 0
  descend {A B X} (e : Hom A B) (h : Hom A X) :
    Cover e →
    (∀ ⦃C⦄ (g : Hom C A), P.comp e g = 0 → P.comp h g = 0) →
    ∃ k, P.comp k e = h
  base_change {A B C} (e : Hom A B) (f : Hom C B) :
    Cover e → ∃ (D : O) (p : Hom D C) (q : Hom D A),
      Cover p ∧ P.comp f p = P.comp e q
  factor {A B} (f : Hom A B) :
    ∃ (C : O) (e : Hom A C) (m : Hom C B),
      Cover e ∧ P.LeftCancel m ∧ P.comp m e = f
  weak_pullback {A B X} (f : Hom A X) (g : Hom B X) :
    ∃ (C : O) (p : Hom C A) (q : Hom C B), P.comp f p = P.comp g q ∧
      ∀ ⦃D⦄ (u : Hom D A) (v : Hom D B),
        P.comp f u = P.comp g v →
        ∃ w, P.comp p w = u ∧ P.comp q w = v

namespace Pretopology
variable {P}
variable (T : P.Pretopology)

structure Rep (S : Sheet) where
  obj : O → S.Ob
  arr {A B} : Hom A B → S.Arr
  obj_bij : Function.Bijective obj
  arr_on {A B} (f : Hom A B) : Arr.On (arr f) (obj A) (obj B)
  faithful {A B} : Function.Injective (@arr A B)
  full {A B} (g : S.Arr) :
    Arr.On g (obj A) (obj B) → ∃ f : Hom A B, arr f = g
  arr_id (A) : arr (P.id A) = (obj A).id
  arr_comp {A B C} (g : Hom B C) (f : Hom A B) :
    arr (P.comp g f) = Arr.comp (arr g) (arr f)
  arr_add {A B} (f g : Hom A B) : arr (f + g) = arr f + arr g
  obj_plus (A B) : obj (P.plus A B) = Ob.plus (obj A) (obj B)
  arr_inl (A B) : arr (P.inl A B) = (obj A).inl (obj B)
  arr_inr (A B) : arr (P.inr A B) = (obj A).inr (obj B)
  arr_fst (A B) : arr (P.fst A B) = (obj A).fst (obj B)
  arr_snd (A B) : arr (P.snd A B) = (obj A).snd (obj B)
  epi {A B} (e : Hom A B) : T.Cover e → (arr e).Epi

variable {A B C D X : O}

variable (P) in

def divisors (f : Hom A X) : ∀ B, Hom B X → Prop :=
  fun _ m => P.LeftCancel m ∧ ∃ k, P.comp m k = f

structure Sieve (T : P.Pretopology) (X : O) where
  test : ∀ B, Hom B X → Prop
  principal : ∃ (A : O) (f : Hom A X), divisors P f = test

instance : PartialOrder (T.Sieve X) :=
  PartialOrder.lift (fun U => OrderDual.toDual U.test) (by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)

def image (f : Hom A X) : T.Sieve X :=
  ⟨divisors P f, _, f, rfl⟩

theorem represent (U : T.Sieve X) : ∃ (A : O) (f : Hom A X), T.image f = U := by
  rcases U with ⟨_, A, f, rfl⟩
  exact ⟨_, f, rfl⟩

theorem cancel_eq (e : Hom A B) (he : T.Cover e)
    {f g : Hom B X} (h : P.comp f e = P.comp g e) : f = g := by
  apply sub_eq_zero.mp
  exact T.cancel e _ he (by rw [P.sub_comp, h, sub_self])

theorem image_le (f : Hom A X) (g : Hom B X) :
    T.image f ≤ T.image g ↔
      ∃ (C : O) (e : Hom C A) (h : Hom C B), T.Cover e ∧ P.comp f e = P.comp g h := by
  constructor
  · intro H
    obtain ⟨D, p, m, hp, hm, mp⟩ := T.factor g
    obtain ⟨_, y, my⟩ := H D m ⟨hm, p, mp⟩
    obtain ⟨C, e, h, he, fe⟩ := T.base_change p y hp
    refine ⟨_, e, h, he, ?_⟩
    rw [← mp, ← my, P.comp_assoc, fe, P.comp_assoc]
  · rintro ⟨C, e, h, he, fe⟩ D m ⟨hm, k, mk⟩
    refine ⟨hm, ?_⟩
    have kills : ∀ ⦃Y⦄ (w : Hom Y C), P.comp e w = 0 → P.comp (P.comp k h) w = 0 := by
      intro Y w ew
      apply hm
      rw [← P.comp_assoc, ← P.comp_assoc m, mk, ← fe, P.comp_assoc, ew, P.comp_zero]
    obtain ⟨y, ye⟩ := T.descend e _ he kills
    refine ⟨y, T.cancel_eq e he ?_⟩
    rw [P.comp_assoc, ye, ← P.comp_assoc, mk, fe]

theorem image_comp_le (f : Hom A X) (g : Hom B A) :
    T.image (P.comp f g) ≤ T.image f := by
  rintro D m ⟨hm, k, mk⟩
  exact ⟨hm, P.comp k g, by rw [← P.comp_assoc, mk]⟩

theorem image_comp_cover (f : Hom A X) (e : Hom B A) (he : T.Cover e) :
    T.image (P.comp f e) = T.image f :=
  le_antisymm (T.image_comp_le f e)
    ((T.image_le ..).mpr ⟨_, e, P.id B, he, by rw [P.comp_id]⟩)

theorem image_comp_mono (f : Hom A X) {u : Hom B A} {v : Hom C A}
    (H : T.image u ≤ T.image v) :
    T.image (P.comp f u) ≤ T.image (P.comp f v) := by
  obtain ⟨D, e, h, he, eq⟩ := (T.image_le ..).mp H
  exact (T.image_le ..).mpr ⟨_, e, h, he, by rw [P.comp_assoc, eq, P.comp_assoc]⟩

instance : BoundedOrder (T.Sieve X) where
  bot := T.image (0 : Hom X X)
  top := T.image (P.id X)
  bot_le U := by
    obtain ⟨A, f, rfl⟩ := T.represent U
    simpa only [P.comp_zero] using T.image_comp_le f (0 : Hom X A)
  le_top U := by
    obtain ⟨A, f, rfl⟩ := T.represent U
    simpa only [P.id_comp] using T.image_comp_le (P.id X) f

theorem image_id : T.image (P.id X) = ⊤ := rfl

theorem image_zero : T.image (0 : Hom A X) = ⊥ :=
  le_antisymm
    (by
      change _ ≤ T.image (0 : Hom X X)
      simpa only [P.comp_zero] using T.image_comp_le (0 : Hom X X) (0 : Hom A X))
    bot_le

theorem image_bot {f : Hom A X} (hf : T.image f = ⊥) : f = 0 := by
  obtain ⟨_, e, _, he, h⟩ := (T.image_le f (0 : Hom X X)).mp hf.le
  exact T.cancel e f he (h.trans (P.zero_comp ..))

theorem image_top {f : Hom A X} (hf : T.Cover f) : T.image f = ⊤ := by
  rw [← T.image_id]
  simpa only [P.id_comp] using T.image_comp_cover (P.id X) f hf

theorem pushed (f : Hom A B) (U : T.Sieve A) :
    ∃ V, ∀ ⦃D⦄ (u : Hom D A), U = T.image u → V = T.image (P.comp f u) := by
  obtain ⟨X, x, rfl⟩ := T.represent U
  exact ⟨_, fun _ u e =>
    le_antisymm (T.image_comp_mono f e.le) (T.image_comp_mono f e.ge)⟩

def push (f : Hom A B) (U : T.Sieve A) : T.Sieve B :=
  (T.pushed f U).choose

theorem push_image (f : Hom A B) (u : Hom D A) :
    T.push f (T.image u) = T.image (P.comp f u) :=
  (T.pushed ..).choose_spec u rfl

theorem push_top (f : Hom A B) :
    T.push f ⊤ = T.image f := by
  rw [← T.image_id, T.push_image, P.comp_id]

theorem pulled (f : Hom A X) (V : T.Sieve X) :
    ∃ W, ∀ U, T.push f U ≤ V ↔ U ≤ W := by
  obtain ⟨B, g, rfl⟩ := T.represent V
  obtain ⟨C, p, q, fp, lift⟩ := T.weak_pullback f g
  refine ⟨T.image p, fun U => ?_⟩
  obtain ⟨D, u, rfl⟩ := T.represent U
  rw [T.push_image]
  constructor
  · intro H
    obtain ⟨E, e, h, he, eq⟩ := (T.image_le ..).mp H
    rw [P.comp_assoc] at eq
    obtain ⟨w, pw, _⟩ := lift _ _ eq
    rw [← T.image_comp_cover u e he, ← pw]
    exact T.image_comp_le p w
  · intro H
    apply (T.image_comp_mono f H).trans
    rw [fp]
    exact T.image_comp_le g q

def pull (f : Hom A X) (V : T.Sieve X) : T.Sieve A :=
  (T.pulled f V).choose

theorem adj (f : Hom A X) : GaloisConnection (T.push f) (T.pull f) :=
  fun _ V => (T.pulled f V).choose_spec _

theorem meet (U V : T.Sieve X) :
    ∃ W, W ≤ U ∧ W ≤ V ∧ ∀ R, R ≤ U → R ≤ V → R ≤ W := by
  obtain ⟨A, f, rfl⟩ := T.represent U
  refine ⟨T.push f (T.pull f V), ?_, (T.adj f).l_u_le _, fun R hr hrs => ?_⟩
  · rw [← T.push_top]
    exact (T.adj f).monotone_l le_top
  obtain ⟨D, r, rfl⟩ := T.represent R
  obtain ⟨E, e, h, he, eq⟩ := (T.image_le ..).mp hr
  rw [← T.image_comp_cover r e he, eq, ← T.push_image] at hrs ⊢
  exact (T.adj f).monotone_l ((T.adj f _ _).mp hrs)

theorem join (U V : T.Sieve X) :
    ∃ W, U ≤ W ∧ V ≤ W ∧ ∀ R, U ≤ R → V ≤ R → W ≤ R := by
  obtain ⟨A, f, rfl⟩ := T.represent U
  obtain ⟨B, g, rfl⟩ := T.represent V
  let h := P.comp f (P.fst A B) + P.comp g (P.snd A B)
  refine ⟨T.image h, ?_, ?_, ?_⟩
  · have : P.comp h (P.inl A B) = f := by
      simp [h, P.distributeAfter, P.comp_assoc]
    rw [← this]
    exact T.image_comp_le _ _
  · have : P.comp h (P.inr A B) = g := by
      simp [h, P.distributeAfter, P.comp_assoc]
    rw [← this]
    exact T.image_comp_le _ _
  · intro R hf hg D m hm
    obtain ⟨mm, k, mk⟩ := hf D m hm
    obtain ⟨_, l, ml⟩ := hg D m hm
    refine ⟨mm, P.comp k (P.fst ..) + P.comp l (P.snd ..), ?_⟩
    rw [P.comp_add, ← P.comp_assoc, mk, ← P.comp_assoc m, ml]

instance : Lattice (T.Sieve X) where
  inf U V := (T.meet U V).choose
  sup U V := (T.join U V).choose
  inf_le_left U V := (T.meet U V).choose_spec.1
  inf_le_right U V := (T.meet U V).choose_spec.2.1
  le_inf R U V := (T.meet U V).choose_spec.2.2 R
  le_sup_left U V := (T.join U V).choose_spec.1
  le_sup_right U V := (T.join U V).choose_spec.2.1
  sup_le U V R := (T.join U V).choose_spec.2.2 R

theorem image_sub (f g : Hom A X) :
    T.image (f - g) ≤ T.image f ⊔ T.image g := by
  have hf : T.image f ≤ T.image f ⊔ T.image g := le_sup_left
  have hg : T.image g ≤ T.image f ⊔ T.image g := le_sup_right
  intro D m hm
  obtain ⟨mm, k, mk⟩ := hf D m hm
  obtain ⟨_, l, ml⟩ := hg D m hm
  exact ⟨mm, k - l, by rw [show P.comp m (k - l) = P.comp m k - P.comp m l from map_sub (P.compL m) k l, mk, ml]⟩

def seed : Seed P T.Sieve where
  map := T.push
  comap := T.pull
  gc := T.adj
  map_id U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, P.id_comp]
  map_comp f g U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, T.push_image, T.push_image, P.comp_assoc]
  map_zero _ _ U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, P.zero_comp, T.image_zero]
  map_sub f g U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, P.sub_comp, T.push_image, T.push_image]
    exact T.image_sub _ _

theorem map_top (f : Hom A X) : T.seed.map f ⊤ = T.image f := T.push_top _

theorem seed_weakPB : T.seed.WeakPB := by
  intro A B C f g U V H
  obtain ⟨_, u, rfl⟩ := T.represent U
  obtain ⟨_, v, rfl⟩ := T.represent V
  change T.push f _ ≤ T.push g _ at H
  rw [T.push_image, T.push_image] at H
  obtain ⟨D, e, h, he, eq⟩ := (T.image_le ..).mp H
  refine ⟨D, P.comp u e, P.comp v h, ⊤, ?_⟩
  rw [T.map_top, T.map_top, T.map_top, T.image_comp_cover u e he]
  refine ⟨rfl, T.image_comp_le v h, ?_⟩
  rw [← P.comp_assoc, eq, P.comp_assoc, sub_self, T.image_zero]

end Pretopology

end Conjectures.Bsd.SeedC03.Builder.Preadd
end

-- C03/Envelope/Present
section
namespace Conjectures.Bsd.SeedC03.Builder.Preadd.Pretopology

open Sheet

variable {O : Type 1} {Hom : O → O → Type 1}
  [∀ A B, AddCommGroup (Hom A B)] {P : Preadd O Hom}
  (T : P.Pretopology)

section
variable {S : Sheet} (F : T.seed.Display S) (hF : F.Simulation) {A B : O}

theorem cut_image (f : Hom A B) : F.cut (T.image f) = (F.arr f).im := by
  rw [← T.map_top, F.cut_map, F.cut_top, Arr.map_full (F.arr_on f).src]

theorem send_cover (e : Hom A B) (he : T.Cover e) : (F.arr e).Epi := by
  unfold Arr.Epi
  rw [← cut_image, T.image_top he, F.cut_top, (F.arr_on e).tgt]

include hF

theorem realized {U : S.Cut} (hu : U ≤ (F.obj A).full) :
    ∃ (B : O) (f : Hom B A), (F.arr f).im = U := by
  obtain ⟨V, rfl⟩ := hF.cut_surj hu
  obtain ⟨B, f, rfl⟩ := T.represent V
  exact ⟨_, f, (cut_image T F f).symm⟩

theorem im_bot_iff (f : Hom A B) : (F.arr f).im = ⊥ ↔ f = 0 := by
  rw [← cut_image]
  constructor
  · intro h
    apply T.image_bot
    exact le_bot_iff.mp ((hF.cut_le _ _).mp (by rw [h]; exact bot_le))
  · rintro rfl
    rw [T.image_zero, F.cut_bot]

theorem zero_iff (f : Hom A B) :
    F.arr f = (F.obj A).zero (F.obj B) ↔ f = 0 :=
  (Arr.eq_zero_iff_im (F.arr_on f)).trans (im_bot_iff T F hF f)

theorem faithful : Function.Injective (@F.arr A B) := by
  intro f g h
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg, ← zero_iff T F hF, F.arr_add, h, ← F.arr_add]
  exact (zero_iff T F hF _).mpr (add_neg_cancel _)

theorem send_mono {f : Hom A B} (hf : P.LeftCancel f) : (F.arr f).Mono := by
  have k := (F.arr f).ker_le_full
  rw [(F.arr_on f).src] at k
  obtain ⟨_, g, hg⟩ := realized T F hF k
  rw [Arr.Mono, ← hg, im_bot_iff T F hF]
  apply hf
  rw [← im_bot_iff T F hF, F.arr_comp, Arr.im_comp, hg, Arr.map_ker]

theorem span_cover (f : S.Arr) (hf : Arr.On f (F.obj A) (F.obj B)) :
    ∃ (D : O) (e : Hom D A) (g : Hom D B), T.Cover e ∧ Arr.comp f (F.arr e) = F.arr g := by
  have hk := hf.graph_le_full
  change f.graph ≤ (HasPlus.plus (F.obj A) (F.obj B)).full at hk
  rw [← hF.obj_plus] at hk
  obtain ⟨C, r, hr⟩ := realized T F hF hk
  let a := P.comp (P.fst A B) r
  let b := P.comp (P.snd A B) r
  have comm : Arr.comp f (F.arr a) = F.arr b := by
    refine Arr.ext
      ((F.arr_on a).src.trans (F.arr_on b).src.symm)
      (hf.tgt.trans (F.arr_on b).tgt.symm) ?_
    intro x
    have h := (F.arr r).apply_mem_im x
    rw [hr, hf.mem_graph] at h
    simp only [a, b, F.arr_comp, hF.arr_fst, hF.arr_snd, Arr.comp_apply]
    exact h.2
  have lea : T.image (P.id A) ≤ T.image a := by
    apply (hF.cut_le _ _).mp
    rw [T.image_id, F.cut_top, cut_image, F.arr_comp, hF.arr_fst,
      Arr.im_comp, hr]
    intro x hx
    rw [Arr.mem_map]
    exact ⟨_, hf.mem_graph_apply x, by rw [Ob.fst_zip, Ob.id_apply hx]⟩
  obtain ⟨D, e, h, he, eq⟩ := (T.image_le ..).mp lea
  rw [P.id_comp] at eq
  exact ⟨_, e, P.comp b h, he, by
    rw [eq, F.arr_comp, ← Arr.comp_assoc, comm, F.arr_comp b]⟩

theorem full (f : S.Arr) (hf : Arr.On f (F.obj A) (F.obj B)) :
    ∃ k : Hom A B, F.arr k = f := by
  obtain ⟨D, e, g, he, fe⟩ := span_cover T F hF f hf
  have kills : ∀ ⦃C⦄ (w : Hom C D), P.comp e w = 0 → P.comp g w = 0 := by
    intro C w ew
    rw [← zero_iff T F hF] at ew ⊢
    rw [F.arr_comp, ← fe, Arr.comp_assoc, ← F.arr_comp, ew, Arr.comp_zero, hf.tgt]
  obtain ⟨k, ke⟩ := T.descend e g he kills
  refine ⟨k, (send_cover T F e he).cancel
      ((F.arr_on e).tgt.trans (F.arr_on k).src.symm)
      ((F.arr_on e).tgt.trans hf.src.symm) ?_⟩
  rw [← F.arr_comp, ke, fe]

theorem of_simulation : Nonempty S.Reg ∧ Nonempty (T.Rep S) := by
  constructor
  · have H (X : S.Ob) (U : S.Cut) (hu : U ≤ X.full) :
        ∃ i : S.Arr, i.tgt = X ∧ i.Mono ∧ i.im = U := by
      obtain ⟨A, rfl⟩ := hF.obj_bij.2 X
      obtain ⟨_, f, eq⟩ := realized T F hF hu
      obtain ⟨_, e, m, he, hm, rfl⟩ := T.factor f
      refine ⟨F.arr m, (F.arr_on m).tgt, send_mono T F hF hm, ?_⟩
      rw [← eq, ← cut_image, ← cut_image, T.image_comp_cover m e he]
    exact ⟨{
      incl X U h := (H X U h).choose
      incl_tgt X U h := (H X U h).choose_spec.1
      incl_mono X U h := (H X U h).choose_spec.2.1
      incl_im X U h := (H X U h).choose_spec.2.2
    }⟩
  · exact ⟨{
      obj := F.obj
      arr := F.arr
      obj_bij := hF.obj_bij
      arr_on := F.arr_on
      faithful := fun h => faithful T F hF h
      full := full T F hF
      arr_id := F.arr_id
      arr_comp := F.arr_comp
      arr_add := F.arr_add
      obj_plus := hF.obj_plus
      arr_inl := hF.arr_inl
      arr_inr := hF.arr_inr
      arr_fst := hF.arr_fst
      arr_snd := hF.arr_snd
      epi := send_cover T F
    }⟩

end

theorem exists_rep : ∃ S : Sheet, Nonempty S.Reg ∧ Nonempty (T.Rep S) := by
  obtain ⟨Z,e⟩ := T.has_zero
  obtain ⟨S,F,h,_,_⟩ := T.seed_weakPB.exists_simulation Z
    (by rw [← T.image_id, e, T.image_zero])
  exact ⟨_, of_simulation T F h⟩

end Conjectures.Bsd.SeedC03.Builder.Preadd.Pretopology
end

-- C03/Envelope/Livery
section
namespace Conjectures.Bsd.SeedC03.Envelope

open Sheet

structure Livery (G : Sheet) where
  Obj : Type 1
  η : Obj → G.Ob
  plus : Obj → Obj → Obj
  Adm : Obj → Obj → G.Arr → Prop
  Tight : Obj → Obj → G.Arr → Prop
  eta_plus (A B) : η (plus A B) = Ob.plus (η A) (η B)
  has_zero : ∃ A, (η A).full = ⊥
  on {A B f} : Adm A B f → Arr.On f (η A) (η B)
  id (A) : Adm A A (η A).id
  comp {A B C g f} : Adm B C g → Adm A B f → Adm A C (Arr.comp g f)
  zero (A B) : Adm A B ((η A).zero (η B))
  neg {A B f} : Adm A B f → Adm A B (-f)
  add {A B f g} : Adm A B f → Adm A B g → Adm A B (f + g)
  inl (A B) : Adm A (plus A B) ((η A).inl (η B))
  inr (A B) : Adm B (plus A B) ((η A).inr (η B))
  fst (A B) : Adm (plus A B) A ((η A).fst (η B))
  snd (A B) : Adm (plus A B) B ((η A).snd (η B))
  adm {A B f} : Tight A B f → Adm A B f
  drop_mono {A B C i} {h : G.Arr} : Tight B C i → i.Mono →
    (Arr.On h (η A) (η B)) → Adm A C (Arr.comp i h) → Adm A B h
  drop_epi {A B C p} {h : G.Arr} : Tight A B p → p.Epi →
    (Arr.On h (η B) (η C)) → Adm A C (Arr.comp h p) → Adm B C h
  kernel {A B f} : Adm A B f →
    ∃ K i, Tight K A i ∧ i.Mono ∧ Exact i f
  factor {A B f} : Adm A B f →
    ∃ C e m, Tight A C e ∧ e.Epi ∧ Adm C B m ∧ m.Mono ∧ Arr.comp m e = f
  base_change {A B C e f} : Tight A B e → e.Epi → Adm C B f →
    ∃ D p q, Tight D C p ∧ p.Epi ∧ Adm D A q ∧ Arr.comp f p = Arr.comp e q
  comp_cover {A B C e f} : Tight A B e → e.Epi →
    Adm B C f → f.Iso → Adm C B f.inv → Tight A C (Arr.comp f e)

namespace Livery

variable {G B : Sheet} (L : Livery G) (Q : B.Map G)

structure Model where
  label : B.Ob ≃ L.Obj
  plus (X Y) : label (Ob.plus X Y) = L.plus (label X) (label Y)
  eta (X) : L.η (label X) = Q.ob X
  fst (X Y) : Q.arr (X.fst Y) = (Q.ob X).fst (Q.ob Y)
  snd (X Y) : Q.arr (X.snd Y) = (Q.ob X).snd (Q.ob Y)
  adm (f : B.Arr) : L.Adm (label f.src) (label f.tgt) (Q.arr f)
  lift {X Y g} : L.Adm (label X) (label Y) g →
    ∃ f, (Arr.On f X Y) ∧ Q.arr f = g
  epi {f : B.Arr} : L.Tight (label f.src) (label f.tgt) (Q.arr f) → (Q.arr f).Epi → f.Epi

end Livery
end Conjectures.Bsd.SeedC03.Envelope
end

-- C03/Envelope/Model
section
namespace Conjectures.Bsd.SeedC03.Envelope.Livery

open Builder Sheet

theorem weak_pullback {O : Type 1} {Hom : O → O → Type 1}
    [∀ A B, AddCommGroup (Hom A B)] (P : Preadd O Hom)
    (kernel : ∀ ⦃A B⦄ (f : Hom A B), ∃ (K : O) (i : Hom K A),
      P.comp f i = 0 ∧
      ∀ ⦃D⦄ (u : Hom D A), P.comp f u = 0 → ∃ w, P.comp i w = u)
    {A B X} (f : Hom A X) (g : Hom B X) :
    ∃ (C : O) (p : Hom C A) (q : Hom C B), P.comp f p = P.comp g q ∧
      ∀ ⦃D⦄ (u : Hom D A) (v : Hom D B),
        P.comp f u = P.comp g v →
        ∃ w, P.comp p w = u ∧ P.comp q w = v := by
  obtain ⟨C, i, hi, h⟩ := kernel (P.copair f (-g))
  refine ⟨C, P.comp (P.fst A B) i, P.comp (P.snd A B) i, ?_, ?_⟩
  · rw [Preadd.copair, P.distributeAfter, P.comp_assoc, P.comp_assoc, P.neg_comp,
      ← sub_eq_add_neg, sub_eq_zero] at hi
    exact hi
  · intro D u v huv
    have hzero : P.comp (P.copair f (-g)) (P.pair u v) = 0 := by
      rw [Preadd.copair, P.distributeAfter, P.comp_assoc, P.comp_assoc, P.fst_pair, P.snd_pair, P.neg_comp, huv, add_neg_cancel]
    obtain ⟨w, hw⟩ := h _ hzero
    exact ⟨w, by rw [P.comp_assoc, hw, P.fst_pair], by rw [P.comp_assoc, hw, P.snd_pair]⟩

variable {G : Sheet} (L : Livery G) {A B C : L.Obj}

structure Hom (A B : L.Obj) where
  arr : G.Arr
  adm : L.Adm A B arr

namespace Hom
variable {L}

theorem ext {f g : L.Hom A B} (h : f.arr = g.arr) : f = g := by
  cases f; cases g; cases h; rfl

theorem on (f : L.Hom A B) : Arr.On f.arr (L.η A) (L.η B) := L.on f.adm
@[simp] theorem src (f : L.Hom A B) : f.arr.src = L.η A := f.on.src
@[simp] theorem tgt (f : L.Hom A B) : f.arr.tgt = L.η B := f.on.tgt
theorem par (f g : L.Hom A B) : f.arr.Par g.arr := f.on.par g.on

instance : Zero (L.Hom A B) := ⟨⟨_, L.zero ..⟩⟩
instance : Add (L.Hom A B) := ⟨fun f g => ⟨_, L.add f.adm g.adm⟩⟩
instance : Neg (L.Hom A B) := ⟨fun f => ⟨_, L.neg f.adm⟩⟩

theorem arr_zero : (0 : L.Hom A B).arr = (L.η A).zero (L.η B) := rfl
theorem arr_add (f g : L.Hom A B) : (f + g).arr = f.arr + g.arr := rfl
theorem arr_neg (f : L.Hom A B) : (-f).arr = -f.arr := rfl

instance : AddCommGroup (L.Hom A B) := {
  nsmul := nsmulRec
  zsmul := zsmulRec, add_assoc f g h := ext (Arr.add_assoc_of (f.par g) (g.par h)), add_comm f g := ext (Arr.add_comm_of (f.par g)), add_zero f := ext (Arr.add_zero_arr f.arr _ _)
  zero_add f := ext ((Arr.add_comm_of (par 0 f)).trans (Arr.add_zero_arr f.arr _ _))
  neg_add_cancel f := by
    apply ext
    rw [arr_add, Arr.add_comm_of (par (-f) f), arr_neg, Arr.add_neg_arr, src, tgt, arr_zero]
}

end Hom

def preadd : Preadd L.Obj L.Hom where
  id A := ⟨_, L.id A⟩
  comp g f := ⟨_, L.comp g.adm f.adm⟩
  plus := L.plus
  inl A B := ⟨_, L.inl A B⟩
  inr A B := ⟨_, L.inr A B⟩
  fst A B := ⟨_, L.fst A B⟩
  snd A B := ⟨_, L.snd A B⟩
  id_comp f := Hom.ext (Arr.id_comp f.tgt)
  comp_id f := Hom.ext (Arr.comp_id f.src)
  comp_assoc _ _ _ := rfl
  comp_add h f g := Hom.ext (Arr.comp_add h.arr (f.par g))
  distributeAfter f g h := Hom.ext (Arr.add_comp (f.par g) h.arr)
  fst_inl A B := Hom.ext (Ob.fst_inl)
  fst_inr A B := Hom.ext (Ob.fst_inr)
  snd_inl A B := Hom.ext (Ob.snd_inl)
  snd_inr A B := Hom.ext (Ob.snd_inr)
  biprod A B := Hom.ext ((Arr.inl_fst_add_inr_snd (L.η A) (L.η B)).trans
    (congrArg Ob.id (L.eta_plus A B).symm))

theorem arr_comp (f : L.Hom B C) (g : L.Hom A B) :
    (L.preadd.comp f g).arr = Arr.comp f.arr g.arr := rfl

theorem comp_zero (f : L.Hom B C) (g : L.Hom A B) :
    L.preadd.comp f g = 0 ↔ g.arr.im ≤ f.arr.ker := by
  rw [← Arr.comp_eq_zero_iff (g.tgt.trans f.src.symm), g.src, f.tgt]
  exact ⟨fun h => congrArg Hom.arr h, fun h => Hom.ext h⟩

theorem weak_kernel (f : L.Hom A B) :
    ∃ (K : L.Obj) (i : L.Hom K A), L.preadd.comp f i = 0 ∧
      ∀ ⦃D⦄ (u : L.Hom D A), L.preadd.comp f u = 0 → ∃ w, L.preadd.comp i w = u := by
  obtain ⟨K, k, t, m, e⟩ := L.kernel f.adm
  refine ⟨K, ⟨k, L.adm t⟩, (L.comp_zero ..).mpr e.eq.le, ?_⟩
  intro D u hu
  have on := L.on (L.adm t)
  obtain ⟨w, hw, he⟩ := (Arr.exists_comp_eq_iff m (u.tgt.trans on.tgt.symm)).mpr
    (((L.comp_zero ..).mp hu).trans e.eq.ge)
  rw [u.src, on.src] at hw
  exact ⟨⟨w, L.drop_mono t m hw (he.symm ▸ u.adm)⟩, Hom.ext he⟩

def topo : L.preadd.Pretopology where
  Cover {A B} e := L.Tight A B e.arr ∧ e.arr.Epi
  has_zero := by
    obtain ⟨A, h⟩ := L.has_zero
    refine ⟨A, Hom.ext ?_⟩
    change (L.η A).id = (L.η A).zero (L.η A)
    rw [Arr.eq_zero_iff_im (show Arr.On (L.η A).id (L.η A) (L.η A) from ⟨rfl,rfl⟩), Ob.im_id, h]
  cancel e f he h := by
    have h' := h.trans (L.preadd.zero_comp e _).symm
    exact Hom.ext (he.2.cancel (by simp) (by simp) (congrArg Hom.arr h'))
  descend e h he kill := by
    obtain ⟨K, k, t, _, ex⟩ := L.kernel e.adm
    have le : e.arr.ker ≤ h.arr.ker := ex.eq.ge.trans
      ((L.comp_zero ..).mp (kill ⟨k, L.adm t⟩ ((L.comp_zero ..).mpr ex.eq.le)))
    obtain ⟨w, hw, eq⟩ := (Arr.exists_eq_comp_iff he.2 (h.src.trans e.src.symm)).mpr le
    rw [e.tgt, h.tgt] at hw
    exact ⟨⟨w, L.drop_epi he.1 he.2 hw (eq.symm ▸ h.adm)⟩, Hom.ext eq⟩
  base_change e f he := by
    obtain ⟨D, p, q, t, ep, a, eq⟩ := L.base_change he.1 he.2 f.adm
    exact ⟨D, ⟨p, L.adm t⟩, ⟨q, a⟩, ⟨t, ep⟩, Hom.ext eq⟩
  factor f := by
    obtain ⟨C, e, m, t, ep, a, mono, eq⟩ := L.factor f.adm
    refine ⟨C, ⟨e, L.adm t⟩, ⟨m, a⟩, ⟨t, ep⟩, ?_, Hom.ext eq⟩
    intro D g h
    apply Hom.ext
    rw [Hom.arr_zero, Arr.eq_zero_iff_im g.on]
    exact bot_unique (((L.comp_zero ..).mp h).trans mono.ker.le)
  weak_pullback := weak_pullback L.preadd (fun _ _ f => L.weak_kernel f)

variable {L} {S : Sheet} (F : L.topo.Rep S)

def label : S.Ob ≃ L.Obj := (Equiv.ofBijective F.obj F.obj_bij).symm

theorem label_obj (A) : label F (F.obj A) = A := (label F).apply_symm_apply A
theorem obj_label (X) : F.obj (label F X) = X := (label F).symm_apply_apply X

def generic (f : S.Arr) : G.Arr :=
  (F.full f ⟨(obj_label F f.src).symm, (obj_label F f.tgt).symm⟩).choose.arr

theorem generic_arr (u : L.Hom A B) : generic F (F.arr u) = u.arr := by
  have aux {A' B'} (v : L.Hom A' B') (h : F.arr v = F.arr u) : v.arr = u.arr := by
    have ea : A' = A := F.obj_bij.1 (by rw [← (F.arr_on v).src, h, (F.arr_on u).src])
    have eb : B' = B := F.obj_bij.1 (by rw [← (F.arr_on v).tgt, h, (F.arr_on u).tgt])
    subst A' B'
    exact congrArg Hom.arr (F.faithful h)
  exact aux _ (F.full _ ⟨(obj_label F _).symm, (obj_label F _).symm⟩).choose_spec

theorem from_any (f : S.Arr) : ∃ A B, ∃ u : L.Hom A B, F.arr u = f :=
  ⟨_, _, F.full f ⟨(obj_label F f.src).symm, (obj_label F f.tgt).symm⟩⟩

theorem from_par {f g : S.Arr} (h : f.Par g) :
    ∃ A B, ∃ u v : L.Hom A B, F.arr u = f ∧ F.arr v = g := by
  obtain ⟨A,B,v,rfl⟩ := from_any F g
  obtain ⟨u,rfl⟩ := F.full f ⟨h.1.trans (F.arr_on v).src, h.2.trans (F.arr_on v).tgt⟩
  exact ⟨_, _, u, v, rfl, rfl⟩

theorem adm_generic (f : S.Arr) :
    L.Adm (label F f.src) (label F f.tgt) (generic F f) := by
  obtain ⟨_,_,u,rfl⟩ := from_any F f
  rw [(F.arr_on u).src, (F.arr_on u).tgt, label_obj, label_obj, generic_arr]
  exact u.adm

def map : S.Map G where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := L.η (label F X)
  arr := generic F
  src_arr f := (L.on (adm_generic F f)).src
  tgt_arr f := (L.on (adm_generic F f)).tgt
  arr_id' X _ := by
    obtain ⟨A,rfl⟩ := F.obj_bij.2 X
    rw [← F.arr_id, generic_arr, label_obj]
    rfl
  arr_add' f g h _ _ := by
    obtain ⟨_, _, u, v, rfl, rfl⟩ := from_par F h
    rw [← F.arr_add, generic_arr, generic_arr, generic_arr]
    rfl
  arr_comp' g f h _ _ _ := by
    obtain ⟨_,_,u,rfl⟩ := from_any F f
    obtain ⟨v,hv⟩ := F.full g
      ⟨h.symm.trans (F.arr_on u).tgt, (obj_label F g.tgt).symm⟩
    rw [← hv, ← F.arr_comp, generic_arr, generic_arr, generic_arr, arr_comp]

theorem faithful : (map F).Faithful := by
  constructor
  intro f g p _ _ h
  change generic F f = generic F g at h
  obtain ⟨_, _, u, v, rfl, rfl⟩ := from_par F p
  rw [generic_arr, generic_arr] at h
  rw [Hom.ext h]

def model : L.Model (map F) where
  label := label F
  plus X Y := by
    obtain ⟨A,rfl⟩ := F.obj_bij.2 X
    obtain ⟨B,rfl⟩ := F.obj_bij.2 Y
    rw [← F.obj_plus, label_obj, label_obj, label_obj]
    rfl
  eta _ := rfl
  fst X Y := by
    change generic F _ = (L.η (label F X)).fst (L.η (label F Y))
    obtain ⟨A,rfl⟩ := F.obj_bij.2 X
    obtain ⟨B,rfl⟩ := F.obj_bij.2 Y
    rw [← F.arr_fst, generic_arr, label_obj, label_obj]
    rfl
  snd X Y := by
    change generic F _ = (L.η (label F X)).snd (L.η (label F Y))
    obtain ⟨A,rfl⟩ := F.obj_bij.2 X
    obtain ⟨B,rfl⟩ := F.obj_bij.2 Y
    rw [← F.arr_snd, generic_arr, label_obj, label_obj]
    rfl
  adm := adm_generic F
  lift {X Y g} h :=
    let u : L.Hom (label F X) (label F Y) := ⟨g,h⟩
    ⟨F.arr u, by simpa only [obj_label] using F.arr_on u, generic_arr F u⟩
  epi {f} := by
    obtain ⟨_,_,u,rfl⟩ := from_any F f
    have he : (map F).arr (F.arr u) = u.arr := generic_arr F u
    rw [(F.arr_on u).src, (F.arr_on u).tgt, label_obj, label_obj, he]
    exact fun h e => F.epi u ⟨h,e⟩

theorem exists_model (L : Livery G) :
    ∃ (S : Sheet) (_ : S.Reg) (Q : S.Map G), Q.Total ∧ Q.Faithful ∧ Nonempty (L.Model Q) := by
  obtain ⟨S,⟨r⟩,⟨F⟩⟩ := L.topo.exists_rep
  exact ⟨S, r, map F, ⟨fun _ => trivial⟩, faithful F, ⟨model F⟩⟩

end Conjectures.Bsd.SeedC03.Envelope.Livery
end

end
