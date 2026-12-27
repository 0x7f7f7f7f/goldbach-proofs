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

/- Adapted with the public raw sheet and the builder proofs in
Conjectures.Bsd.WavebC14BackRules.H. -/

theorem pOneSubtraction {source target : Type*} [AddCommGroup source]
    [AddCommGroup target] (arrow : source →+ target) (left right : source) :
    arrow (left - right) = arrow left - arrow right := map_sub arrow left right

theorem pOneAddition {source target : Type*} [AddCommGroup source]
    [AddCommGroup target] (arrow : source →+ target) (left right : source) :
    arrow (left + right) = arrow left + arrow right := map_add arrow left right

section P01BuilderSeed

namespace Conjectures.Bsd.SeedC03.Builder

universe u v w

structure Preadd (O : Type u) (Hom : O → O → Type v)
    [∀ A B, AddCommGroup (Hom A B)] where
  id (A) : Hom A A
  comp {A B C} : Hom B C → Hom A B → Hom A C
  plus : O → O → O
  inl (A B) : Hom A (plus A B)
  inr (A B) : Hom B (plus A B)
  fst (A B) : Hom (plus A B) A
  snd (A B) : Hom (plus A B) B
  id_comp {A B} (f : Hom A B) : comp (id B) f = f
  comp_id {A B} (f : Hom A B) : comp f (id A) = f
  comp_assoc {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    comp (comp h g) f = comp h (comp g f)
  comp_add {A B C} (h : Hom B C) (f g : Hom A B) :
    comp h (f + g) = comp h f + comp h g
  distributeAfter {A B C} (f g : Hom B C) (h : Hom A B) :
    comp (f + g) h = comp f h + comp g h
  fst_inl (A B) : comp (fst A B) (inl A B) = id A
  fst_inr (A B) : comp (fst A B) (inr A B) = 0
  snd_inl (A B) : comp (snd A B) (inl A B) = 0
  snd_inr (A B) : comp (snd A B) (inr A B) = id B
  biprod (A B) : comp (inl A B) (fst A B) + comp (inr A B) (snd A B) = id (plus A B)

variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]

structure Seed (P : Preadd O Hom) (Cut : O → Type w)
    [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)] where
  map {A B} : Hom A B → Cut A → Cut B
  comap {A B} : Hom A B → Cut B → Cut A
  gc {A B} (f : Hom A B) (u v) : map f u ≤ v ↔ u ≤ comap f v
  map_id {A} (u : Cut A) : map (P.id A) u = u
  map_comp {A B C} (f : Hom B C) (g : Hom A B) (u) :
    map (P.comp f g) u = map f (map g u)
  map_zero (A B) (u) : map (0 : Hom A B) u = ⊥
  map_sub {A B} (f g : Hom A B) (u) : map (f - g) u ≤ map f u ⊔ map g u

namespace Preadd

variable (system : Preadd O Hom)

@[simp] theorem identityLeft {source target} (arrow : Hom source target) :
    system.comp (system.id target) arrow = arrow := system.id_comp arrow

@[simp] theorem identityRight {source target} (arrow : Hom source target) :
    system.comp arrow (system.id source) = arrow := system.comp_id arrow

@[simp] theorem simplify_fst_inl (left right) :
    system.comp (system.fst left right) (system.inl left right) = system.id left :=
  system.fst_inl left right

@[simp] theorem simplify_fst_inr (left right) :
    system.comp (system.fst left right) (system.inr left right) = 0 :=
  system.fst_inr left right

@[simp] theorem simplify_snd_inl (left right) :
    system.comp (system.snd left right) (system.inl left right) = 0 :=
  system.snd_inl left right

@[simp] theorem simplify_snd_inr (left right) :
    system.comp (system.snd left right) (system.inr left right) = system.id right :=
  system.snd_inr left right

end Preadd

section
variable {preadd : Preadd O Hom} {cuts : O → Type w}
  [∀ index, Lattice (cuts index)] [∀ index, BoundedOrder (cuts index)] (seedData : Seed preadd cuts)

@[simp] theorem Seed.mapIdentity {point} (entry : cuts point) :
    seedData.map (preadd.id point) entry = entry := seedData.map_id entry

@[simp] theorem Seed.mapZero (source target) (entry : cuts source) :
    seedData.map (0 : Hom source target) entry = ⊥ := seedData.map_zero source target entry

end

namespace Seed

variable {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

def WeakPB (s : Seed P Cut) : Prop :=
  ∀ ⦃A B C⦄ (f : Hom A C) (g : Hom B C) (u : Cut A) (v : Cut B),
    s.map f u ≤ s.map g v →
      ∃ (D : O) (p : Hom D A) (q : Hom D B) (w : Cut D),
        s.map p w = u ∧ s.map q w ≤ v ∧ s.map (P.comp f p - P.comp g q) w = ⊥

universe x

structure Model (s : Seed P Cut) where
  El : O → Type x
  [group : ∀ A, AddCommGroup (El A)]
  act {A B} : Hom A B → El A →+ El B
  sub {A} : Cut A → AddSubgroup (El A)
  act_id (A) : act (P.id A) = AddMonoidHom.id _
  act_comp {A B C} (f : Hom B C) (g : Hom A B) :
    act (P.comp f g) = (act f).comp (act g)
  act_add {A B} (f g : Hom A B) : act (f + g) = act f + act g
  sub_le {A} (u v : Cut A) : sub u ≤ sub v ↔ u ≤ v
  sub_top (A) : sub (⊤ : Cut A) = ⊤
  sub_bot (A) : sub (⊥ : Cut A) = ⊥
  sub_inf {A} (u v : Cut A) : sub (u ⊓ v) = sub u ⊓ sub v
  sub_map {A B} (f : Hom A B) (u : Cut A) : sub (s.map f u) = (sub u).map (act f)
  sub_comap {A B} (f : Hom A B) (v : Cut B) : sub (s.comap f v) = (sub v).comap (act f)

instance {seedInfo : Seed P Cut} (modelValue : Model seedInfo) (point : O) :
    AddCommGroup (modelValue.El point) := modelValue.group point

def Model.Intersection {s : Seed P Cut} (m : Model s) : Prop :=
  ∀ ⦃A⦄ (v : Cut A) (S : Set (Cut A)),
    (∀ u, (∀ w ∈ S, u ≤ w) → u ≤ v) →
      ∀ a, (∀ w ∈ S, a ∈ m.sub w) → a ∈ m.sub v

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSeed

section P01BuilderSeedBasic

namespace Conjectures.Bsd.SeedC03.Builder

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]

namespace Preadd

variable (P : Preadd O Hom) {A B C : O}

def compL (h : Hom B C) : Hom A B →+ Hom A C :=
  AddMonoidHom.mk' _ (P.comp_add h)

def compR (h : Hom A B) : Hom B C →+ Hom A C :=
  AddMonoidHom.mk' (fun f => P.comp f h) (fun f g => P.distributeAfter f g h)

@[simp] theorem comp_zero (h : Hom B C) (A) :
    P.comp h (0 : Hom A B) = 0 := map_zero (P.compL h)

@[simp] theorem zero_comp (h : Hom A B) (C) :
    P.comp (0 : Hom B C) h = 0 := map_zero (P.compR h)

theorem sub_comp (f g : Hom B C) (h : Hom A B) :
    P.comp (f - g) h = P.comp f h - P.comp g h := map_sub (P.compR h) f g

theorem comp_neg (h : Hom B C) (f : Hom A B) :
    P.comp h (-f) = -P.comp h f := map_neg (P.compL h) f

theorem neg_comp (f : Hom B C) (h : Hom A B) :
    P.comp (-f) h = -P.comp f h := map_neg (P.compR h) f

end Preadd

namespace Seed
variable {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B : O}

theorem galois (f : Hom A B) : GaloisConnection (s.map f) (s.comap f) := fun u v => s.gc f u v

theorem monotone_map (f : Hom A B) : Monotone (s.map f) := (s.galois f).monotone_l
@[simp] theorem map_bot (f : Hom A B) : s.map f ⊥ = ⊥ := (s.galois f).l_bot
@[simp] theorem comap_top (f : Hom A B) : s.comap f ⊤ = ⊤ := (s.galois f).u_top

theorem map_sup (f : Hom A B) (u v) : s.map f (u ⊔ v) = s.map f u ⊔ s.map f v :=
  (s.galois f).l_sup

@[simp] theorem map_neg (f : Hom A B) (u) : s.map (-f) u = s.map f u := by
  have a (g : Hom A B) : s.map (-g) u ≤ s.map g u := by
    simpa [s.map_zero] using s.map_sub 0 g u
  exact le_antisymm (a f) (by simpa using a (-f))

theorem map_add (f g : Hom A B) (u) : s.map (f + g) u ≤ s.map f u ⊔ s.map g u := by
  simpa using s.map_sub f (-g) u

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSeedBasic

section P01BuilderPreaddPlus

namespace Conjectures.Bsd.SeedC03.Builder

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]

namespace Preadd
variable (P : Preadd O Hom)
variable {A B C D : O}

def pair (f : Hom C A) (g : Hom C B) : Hom C (P.plus A B) :=
  P.comp (P.inl A B) f + P.comp (P.inr A B) g

def copair (f : Hom A C) (g : Hom B C) : Hom (P.plus A B) C :=
  P.comp f (P.fst A B) + P.comp g (P.snd A B)

@[simp] theorem fst_pair (f : Hom C A) (g : Hom C B) :
    P.comp (P.fst A B) (P.pair f g) = f := by
  simp [pair, comp_add, ← comp_assoc]

@[simp] theorem snd_pair (f : Hom C A) (g : Hom C B) :
    P.comp (P.snd A B) (P.pair f g) = g := by
  simp [pair, comp_add, ← comp_assoc]

@[simp] theorem copair_inl (f : Hom A C) (g : Hom B C) :
    P.comp (P.copair f g) (P.inl A B) = f := by
  simp [copair, distributeAfter, comp_assoc]

@[simp] theorem copair_inr (f : Hom A C) (g : Hom B C) :
    P.comp (P.copair f g) (P.inr A B) = g := by
  simp [copair, distributeAfter, comp_assoc]

@[simp] theorem pair_fst_snd (A B) :
    P.pair (P.fst A B) (P.snd A B) = P.id _ := P.biprod A B

end Preadd

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderPreaddPlus

section P01BuilderSeedPlus

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B C : O}

theorem comap_inf (f : Hom A B) (v w) :
    s.comap f (v ⊓ w) = s.comap f v ⊓ s.comap f w := (s.galois f).u_inf

@[simp] theorem comap_id (v : Cut A) : s.comap (P.id A) v = v :=
  eq_of_forall_le_iff fun u => by rw [← s.gc, map_id]

theorem comap_comp (f : Hom B C) (g : Hom A B) (v) :
    s.comap (P.comp f g) v = s.comap g (s.comap f v) :=
  eq_of_forall_le_iff fun u => by simp only [← s.gc, s.map_comp]

def box (u : Cut A) (v : Cut B) :=
  s.comap (P.fst A B) u ⊓ s.comap (P.snd A B) v

theorem le_box (z) (u : Cut A) (v : Cut B) :
    z ≤ s.box u v ↔ s.map (P.fst A B) z ≤ u ∧ s.map (P.snd A B) z ≤ v := by
  rw [box, le_inf_iff, s.gc, s.gc]

theorem box_eq (u : Cut A) (v : Cut B) :
    s.box u v = s.map (P.inl A B) u ⊔ s.map (P.inr A B) v := by
  apply le_antisymm
  · obtain ⟨h,k⟩ := (s.le_box ..).mp (show s.box u v ≤ _ from le_rfl)
    have e := s.map_add (P.comp (P.inl A B) (P.fst A B))
      (P.comp (P.inr A B) (P.snd A B)) (s.box u v)
    rw [P.biprod, map_id, map_comp, map_comp] at e
    exact e.trans (sup_le_sup (s.monotone_map _ h) (s.monotone_map _ k))
  · simp [le_box, map_sup, ← map_comp]

@[simp] theorem map_fst_box (u : Cut A) (v : Cut B) :
    s.map (P.fst A B) (s.box u v) = u := by
  simp [box_eq, map_sup, ← map_comp]

@[simp] theorem map_snd_box (u : Cut A) (v : Cut B) :
    s.map (P.snd A B) (s.box u v) = v := by
  simp [box_eq, map_sup, ← map_comp]

theorem comap_fst (B) (u : Cut A) :
    s.comap (P.fst A B) u = s.box u ⊤ := by simp [box]

@[simp] theorem box_bot_bot (A B) : s.box (⊥ : Cut A) (⊥ : Cut B) = ⊥ := by simp [box_eq]

theorem box_inf (u u' : Cut A) (v v' : Cut B) :
    s.box (u ⊓ u') (v ⊓ v') = s.box u v ⊓ s.box u' v' := by
  simp only [box, comap_inf]
  exact inf_inf_inf_comm ..

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSeedPlus
section P01BuilderDisplay

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed

open Sheet

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

structure Display (s : Seed P Cut) (C : Sheet) where
  obj : O → C.Ob
  arr {A B} : Hom A B → C.Arr
  cut {A} : Cut A → C.Cut
  arr_on {A B} (f : Hom A B) : (Sheet.Arr.On (arr f) (obj A) (obj B))
  arr_id (A) : arr (P.id A) = (obj A).id
  arr_comp {A B D} (g : Hom B D) (f : Hom A B) : arr (P.comp g f) = (Sheet.Arr.comp (arr g) (arr f))
  arr_add {A B} (f g : Hom A B) : arr (f + g) = arr f + arr g
  cut_top (A) : cut (⊤ : Cut A) = (obj A).full
  cut_bot (A) : cut (⊥ : Cut A) = ⊥
  cut_inf {A} (u v : Cut A) : cut (u ⊓ v) = cut u ⊓ cut v
  cut_map {A B} (f : Hom A B) (u) : cut (s.map f u) = (arr f).map (cut u)
  cut_comap {A B} (f : Hom A B) (v) : cut (s.comap f v) = (arr f).comap (cut v)

namespace Display
variable {s : Seed P Cut} {C : Sheet} (F : Display s C)

structure Strict : Prop where
  obj_plus (A B) : F.obj (P.plus A B) = (Sheet.HasPlus.plus (F.obj A) (F.obj B))
  arr_inl (A B) : F.arr (P.inl A B) = (F.obj A).inl (F.obj B)
  arr_inr (A B) : F.arr (P.inr A B) = (F.obj A).inr (F.obj B)
  arr_fst (A B) : F.arr (P.fst A B) = (F.obj A).fst (F.obj B)
  arr_snd (A B) : F.arr (P.snd A B) = (F.obj A).snd (F.obj B)

structure ExactCopy : Prop where
  cut_le {A} (u v : Cut A) : F.cut u ≤ F.cut v ↔ u ≤ v
  cut_surj {A} {U} (h : U ≤ (F.obj A).full) : ∃ u : Cut A, F.cut u = U

structure Simulation : Prop extends F.Strict, F.ExactCopy where
  obj_bij : Function.Bijective F.obj

def Intersection : Prop :=
  ∀ ⦃A⦄ (v : Cut A) (S : Set (Cut A)),
    (∀ u, (∀ w ∈ S, u ≤ w) → u ≤ v) →
      ∀ x ∈ (F.obj A).full, (∀ w ∈ S, x ∈ F.cut w) → x ∈ F.cut v

end Display

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderDisplay
section P01BuilderBarr

namespace Conjectures.Bsd.SeedC03.Builder

open Filter

universe u v w
namespace Seed

variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

structure Probe (s : Seed P Cut) where
  X : O
  c : Cut X

variable (s : Seed P Cut)

structure Edge (j k : s.Probe) where
  p : Hom k.X j.X
  hit : s.map p k.c = j.c

inductive ProbePath : s.Probe → Type (max u v w)
  | root (j) : ProbePath j
  | step {j k} (p : ProbePath j) (e : s.Edge j k) : ProbePath k

structure Node where
  j : s.Probe
  p : s.ProbePath j

namespace Node

variable {s}

abbrev child (a : s.Node) {k} (e : s.Edge a.j k) : s.Node := ⟨_, a.p.step e⟩

def Next (a b : s.Node) : Prop :=
  ∃ k, ∃ e : s.Edge a.j k, b = a.child e

instance : Preorder s.Node where
  le := Relation.ReflTransGen Next
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem le_child (a : s.Node) {k} (e : s.Edge a.j k) : a ≤ a.child e :=
  Relation.ReflTransGen.single ⟨_, e, rfl⟩

theorem induction {a : s.Node} {P : s.Node → Prop}
    (ha : P a)
    (step : ∀ b ≥ a, P b → ∀ k (e : s.Edge b.j k), P (b.child e)) :
    ∀ b ≥ a, P b := by
  intro b h
  change Relation.ReflTransGen Next a b at h
  induction h with
  | refl => exact ha
  | tail h g ih =>
    obtain ⟨k,e,rfl⟩ := g
    exact step _ h ih k e

end Node

def denseFilter : Filter s.Node where
  sets := {u | ∀ a, ∃ b ≥ a, ∀ c ≥ b, c ∈ u}
  univ_sets _ := ⟨_, le_rfl, fun _ _ => trivial⟩
  sets_of_superset h h' a :=
    let ⟨b,hb,j⟩ := h a
    ⟨b, hb, fun c hc => h' (j c hc)⟩
  inter_sets h h' a :=
    let ⟨b,hb,j⟩ := h a
    let ⟨d,hd,j'⟩ := h' b
    ⟨d, hb.trans hd, fun c hc => ⟨j c (hd.trans hc), j' c hc⟩⟩

theorem eventually_denseFilter {p : s.Node → Prop} :
    (∀ᶠ a in s.denseFilter, p a) ↔ ∀ a, ∃ b ≥ a, ∀ c ≥ b, p c := Iff.rfl

abbrev DataAt (X : O) (a : s.Node) := Hom a.j.X X

def Compat {X : O} (x : ∀ a, s.DataAt X a) (a : s.Node) : Prop :=
  ∀ (k) (e : s.Edge a.j k), x (a.child e) = P.comp (x a) e.p

abbrev restrictData {X : O} {a : s.Node} (v : s.DataAt X a)
    {k} (e : s.Edge a.j k) : s.DataAt X (a.child e) := P.comp v e.p

theorem section_rec (D : s.Node → Type v)
    (base : ∀ j, D ⟨_, .root j⟩)
    (step : ∀ (a : s.Node) (k) (e : s.Edge a.j k), D a → D (a.child e)) :
    ∃ x : ∀ a, D a,
      (∀ j, x ⟨_, .root j⟩ = base j) ∧
      ∀ a k (e : s.Edge a.j k), x (a.child e) = step a k e (x a) :=
  ⟨fun a => ProbePath.rec (motive := fun j p => D ⟨j,p⟩) base
    (fun p e => step ⟨_,p⟩ _ e) a.p, fun _ => rfl, fun _ _ _ => rfl⟩

theorem patch {X : O} (Q : ∀ a, s.DataAt X a → Prop)
    (exists_loc : ∀ a, ∃ b ≥ a, ∃ v, Q b v)
    (persists : ∀ᶠ a in s.denseFilter, ∀ v, Q a v →
      ∀ k (e : s.Edge a.j k), Q (a.child e) (s.restrictData v e)) :
    ∃ x : ∀ a, s.DataAt X a, ∀ᶠ a in s.denseFilter, Q a (x a) ∧ s.Compat x a := by
  classical
  let fixAt (a) (v) :=
    if Q a v then v else if h : ∃ v, Q a v then h.choose else v
  have spec a v (h : ∃ v, Q a v) : Q a (fixAt a v) := by
    dsimp only [fixAt]
    rw [dite_eq_left h]; split
    · assumption
    · exact h.choose_spec
  obtain ⟨x,xroot,xstep⟩ := s.section_rec (s.DataAt X) (fun _ => fixAt _ 0)
    (fun _ _ e v => fixAt _ (s.restrictData v e))
  have xp a (h : ∃ v, Q a v) : Q a (x a) := by
    rcases a with ⟨j,p⟩
    cases p with
    | root => rw [xroot]; exact spec _ _ h
    | step p e =>
      change Q _ (x ((Node.mk _ p).child e))
      rw [xstep]; exact spec _ _ h
  refine ⟨x, s.eventually_denseFilter.mpr fun a => ?_⟩
  obtain ⟨a',haa,H⟩ := s.eventually_denseFilter.mp persists a
  obtain ⟨b,hb,v,hv⟩ := exists_loc a'
  have pk : ∀ c ≥ b, Q c (x c) := by
    refine Node.induction (xp b ⟨v,hv⟩) fun c hc ih k e => ?_
    exact xp _ ⟨_, H _ (hb.trans hc) _ ih k e⟩
  refine ⟨b, haa.trans hb, fun c hc => ⟨pk c hc, fun k e => ?_⟩⟩
  rw [xstep]
  dsimp only [fixAt]
  rw [ite_eq_left (H c (hb.trans hc) _ (pk c hc) k e)]

variable {A B : O}

def sec (A) : AddSubgroup ((a : s.Node) → s.DataAt A a) := by
  refine { carrier := {x | ∀ᶠ a in s.denseFilter, s.Compat x a},
           zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }
  · exact fun {x y} hx hy => (show (∀ᶠ a in s.denseFilter, s.Compat (x+y) a) from
      ((show (∀ᶠ a in s.denseFilter, s.Compat x a) from hx).and hy).mono (by
        rintro a ⟨hx,hy⟩ k e
        rw [Pi.add_apply, Pi.add_apply, hx, hy, P.distributeAfter]))
  · exact by
      simp only [Set.mem_ofPred_eq]
      exact Eventually.of_forall (fun _ _ _ => (P.zero_comp _ _).symm)
  · exact fun {x} hx => (show (∀ᶠ a in s.denseFilter, s.Compat (-x) a) from
      (show (∀ᶠ a in s.denseFilter, s.Compat x a) from hx).mono (by
        intro a hx k e
        rw [Pi.neg_apply, Pi.neg_apply, hx, P.neg_comp]))

theorem ever (x : s.sec A) : ∀ᶠ a in s.denseFilter, s.Compat x.1 a := x.2

def secAct (f : Hom A B) : s.sec A →+ s.sec B :=
  AddMonoidHom.mk'
    (fun x => ⟨fun a => P.comp f (x.1 a), (show (∀ᶠ a in s.denseFilter, s.Compat _ a) from
      (s.ever x).mono (by intro a hx k e; dsimp; rw [hx, P.comp_assoc]))⟩)
    (fun _ _ => Subtype.ext (funext (fun _ => P.comp_add ..)))

def secCut (u : Cut A) : AddSubgroup (s.sec A) := by
  refine { carrier := {x | ∀ᶠ a in s.denseFilter, s.map (x.1 a) a.j.c ≤ u},
           zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }
  · exact fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq] at *
      exact (hx.and hy).mono (fun _ h => (s.map_add _ _ _).trans (sup_le h.1 h.2))
  · exact by simp
  · exact fun {x} hx => by
      simpa using hx

theorem secCut_mem (u : Cut A) (x : s.sec A) : x ∈ s.secCut u ↔
    ∀ᶠ a in s.denseFilter, s.map (x.1 a) a.j.c ≤ u := Iff.rfl

theorem secCut_mono : Monotone (s.secCut (A := A)) := by
  intro _ _ h _ hx
  exact (s.secCut_mem _ _).2 (((s.secCut_mem _ _).1 hx).mono (fun _ hx => hx.trans h))

theorem secCut_act (f : Hom A B) (u : Cut A) (x : s.sec A) (h : x ∈ s.secCut u) :
    s.secAct f x ∈ s.secCut (s.map f u) := by
  refine (s.secCut_mem _ _).2 (((s.secCut_mem _ _).1 h).mono (fun a ha => ?_))
  exact (s.map_comp f (x.1 a) _).le.trans (s.monotone_map f ha)

def Stable (x : s.sec A) (a : s.Node) := ∀ b ≥ a, s.Compat x.1 b

theorem stable_mem (x : s.sec A) (a : s.Node) (h : s.Stable x a) (u : Cut A)
    (hx : x ∈ s.secCut u) :
    s.map (x.1 a) a.j.c ≤ u := by
  have same : ∀ b ≥ a, s.map (x.1 b) b.j.c = s.map (x.1 a) a.j.c := by
    apply Node.induction
    · rfl
    intro b hba eq k e
    rw [h b hba k e, s.map_comp, e.hit, eq]
  obtain ⟨b,hba,H⟩ := s.eventually_denseFilter.mp ((s.secCut_mem _ _).mp hx) a
  exact (same b hba).symm.le.trans (H b le_rfl)

theorem mem_of_stable (x : s.sec A) (u : Cut A)
    (h : ∀ a, s.Stable x a → s.map (x.1 a) a.j.c ≤ u) :
    x ∈ s.secCut u := by
  apply (s.secCut_mem _ _).2
  apply s.eventually_denseFilter.mpr
  intro a
  obtain ⟨b,hba,H⟩ := s.eventually_denseFilter.mp (s.ever x) a
  exact ⟨b,hba,fun c hcb => h c (fun d hdc => H d (hcb.trans hdc))⟩

theorem generic (j : s.Probe) :
    ∃ x : s.sec j.X, x ∈ s.secCut j.c ∧ ∀ v, x ∈ s.secCut v → j.c ≤ v := by
  classical
  let D (a : s.Node) := {f : Hom a.j.X j.X // s.map f a.j.c ≤ j.c}
  let base (k : s.Probe) : {f : Hom k.X j.X // s.map f k.c ≤ j.c} :=
    if h : j = k then
      h ▸ (show {f : Hom j.X j.X // s.map f j.c ≤ j.c} from ⟨P.id _, by simp⟩)
    else ⟨0, by simp⟩
  obtain ⟨d,rt,st⟩ := s.section_rec D base (fun _ _ e f =>
    ⟨P.comp f.1 e.p, by rw [s.map_comp, e.hit]; exact f.2⟩)
  let x (a : s.Node) := (d a).1
  have hx (a) : s.Compat x a := fun k e => congrArg Subtype.val (st a k e)
  let x0 : s.sec j.X := ⟨x, show ∀ᶠ a in s.denseFilter, s.Compat x a from Eventually.of_forall hx⟩
  refine ⟨x0,(s.secCut_mem _ _).2 (Eventually.of_forall (fun a => (d a).2)),?_⟩
  intro v hv
  have h := s.stable_mem x0 ⟨j,.root j⟩ (fun _ _ => hx _) v hv
  change s.map ((d ⟨j,.root j⟩).1) j.c ≤ v at h
  rw [rt] at h
  simpa [base] using h

theorem lifts (pb : s.WeakPB) (f : Hom A B) (u : Cut A) (y : s.sec B)
    (hy : y ∈ s.secCut (s.map f u)) :
    ∃ x ∈ s.secCut u, y - s.secAct f x ∈ s.secCut ⊥ := by
  let Q (a : s.Node) (v : s.DataAt A a) : Prop :=
    s.map v a.j.c ≤ u ∧ s.map (y.1 a - P.comp f v) a.j.c ≤ ⊥
  have loc (a : s.Node) : ∃ c ≥ a, ∃ v, Q c v := by
    obtain ⟨b,hba,hb⟩ := s.eventually_denseFilter.mp
      ((s.ever y).and ((s.secCut_mem _ _).1 hy)) a
    obtain ⟨compat,image⟩ := hb b le_rfl
    obtain ⟨D,p,q,w,hp,hq,hh⟩ := pb (y.1 b) f _ _ image
    let e : s.Edge b.j ⟨D,w⟩ := ⟨p,hp⟩
    refine ⟨_, hba.trans (b.le_child e), q, hq, ?_⟩
    rw [compat _ e]
    exact hh.le
  have persist : ∀ᶠ a in s.denseFilter, ∀ v, Q a v →
      ∀ k (e : s.Edge a.j k), Q (a.child e) (s.restrictData v e) := by
    refine (s.ever y).mono ?_
    rintro a hy v ⟨h1,h2⟩ k e
    unfold Q restrictData
    rw [s.map_comp, e.hit, hy _ e, ← P.comp_assoc, ← P.sub_comp, s.map_comp, e.hit]
    exact ⟨h1,h2⟩
  obtain ⟨x,hx⟩ := s.patch Q loc persist
  let x0 : s.sec A := ⟨x,hx.mono (fun _ h => h.2)⟩
  exact ⟨x0, (s.secCut_mem _ _).2 (hx.mono (fun _ h => h.1.1)),
    (s.secCut_mem _ _).2 (hx.mono (fun _ h => h.1.2))⟩

abbrev point (A) := s.sec A ⧸ s.secCut ⊥
abbrev proj (A) : s.sec A →+ s.point A := QuotientAddGroup.mk' _

def pointAct (f : Hom A B) : s.point A →+ s.point B :=
  QuotientAddGroup.map _ _ (s.secAct f) (by
    intro x hx
    change s.secAct f x ∈ s.secCut ⊥
    simpa using s.secCut_act f ⊥ x hx)

theorem pointAct_proj (f : Hom A B) (x : s.sec A) :
    s.pointAct f (s.proj A x) = s.proj B (s.secAct f x) := rfl

def pointCut (u : Cut A) : AddSubgroup (s.point A) := (s.secCut u).map (s.proj A)

theorem pointCut_proj (u : Cut A) (x : s.sec A) :
    s.proj A x ∈ s.pointCut u ↔ x ∈ s.secCut u := by
  constructor
  · rintro ⟨y,hy,h⟩
    have diff : y - x ∈ s.secCut ⊥ := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      exact (pOneSubtraction (s.proj A) y x).trans (sub_eq_zero.mpr h)
    simpa using (s.secCut u).sub_mem hy (s.secCut_mono bot_le diff)
  · exact fun h => ⟨x,h,rfl⟩

theorem surj_proj (A) : Function.Surjective (s.proj A) := QuotientAddGroup.mk'_surjective _

theorem pointCut_map (pb : s.WeakPB) (f : Hom A B) (u : Cut A) :
    s.pointCut (s.map f u) = (s.pointCut u).map (s.pointAct f) := by
  ext b
  obtain ⟨y,rfl⟩ := s.surj_proj B b
  constructor
  · rw [s.pointCut_proj]
    intro h
    obtain ⟨x,hx,hd⟩ := s.lifts pb f u y h
    refine ⟨s.proj A x,(s.pointCut_proj _ _).mpr hx,?_⟩
    rw [s.pointAct_proj]
    symm
    rw [← sub_eq_zero, ← pOneSubtraction]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hd
  · rintro ⟨a,ha,h⟩
    rw [← h]
    obtain ⟨x,rfl⟩ := s.surj_proj A a
    replace ha := (s.pointCut_proj _ _).mp ha
    rw [s.pointAct_proj, s.pointCut_proj]
    exact s.secCut_act f u x ha

theorem pointCut_comap (f : Hom A B) (v : Cut B) :
    s.pointCut (s.comap f v) = (s.pointCut v).comap (s.pointAct f) := by
  ext b
  obtain ⟨x,rfl⟩ := s.surj_proj A b
  rw [s.pointCut_proj, AddSubgroup.mem_comap, s.pointAct_proj, s.pointCut_proj,
    s.secCut_mem, s.secCut_mem]
  apply eventually_congr
  exact Eventually.of_forall fun a =>
    ((s.gc f _ _).symm.trans (by rw [← s.map_comp]; rfl))

def realize (pb : s.WeakPB) : Model s where
  El := s.point
  act := s.pointAct
  sub := s.pointCut
  act_id A := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [pointAct_proj]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.id_comp _)))
  act_comp f g := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [AddMonoidHom.comp_apply, pointAct_proj, pointAct_proj, pointAct_proj]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.comp_assoc _ _ _)))
  act_add f g := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [AddMonoidHom.add_apply, pointAct_proj, pointAct_proj, pointAct_proj, ← pOneAddition]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.distributeAfter _ _ _)))
  sub_le {A} u v := by
    constructor
    · intro h
      obtain ⟨x,hx,det⟩ := s.generic ⟨A,u⟩
      exact det v ((s.pointCut_proj _ _).mp (h ((s.pointCut_proj _ _).mpr hx)))
    · intro h
      exact AddSubgroup.map_mono (s.secCut_mono h)
  sub_top A := by
    apply top_unique
    intro a _
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [pointCut_proj, secCut_mem]
    exact Eventually.of_forall (fun _ => le_top)
  sub_bot A := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    rw [AddSubgroup.mem_bot]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hx
  sub_inf u v := by
    ext a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    simp only [AddSubgroup.mem_inf, pointCut_proj, secCut_mem, le_inf_iff, eventually_and]
  sub_map := s.pointCut_map pb
  sub_comap := s.pointCut_comap

theorem WeakPB.exists_model {s : Seed P Cut} (pb : s.WeakPB) :
    ∃ m : Model.{u,v,w,max u v w} s, m.Intersection := by
  refine ⟨s.realize pb, ?_⟩
  intro A v S h
  change ∀ a : s.point A, (∀ u ∈ S, a ∈ s.pointCut u) → a ∈ s.pointCut v
  intro a
  obtain ⟨x,rfl⟩ := s.surj_proj _ a
  simp only [pointCut_proj]
  intro hx
  exact s.mem_of_stable _ _ (fun _ ha => h _ (fun u hu => s.stable_mem _ _ ha u (hx u hu)))

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderBarr

section P01BuilderModel

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed.Model

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  (m : s.Model)
variable {A B C : O}

@[simp] theorem identityAction (point : O) :
    m.act (P.id point) = AddMonoidHom.id _ := m.act_id point

def actHom (A B) : Hom A B →+ (m.El A →+ m.El B) :=
  AddMonoidHom.mk' m.act m.act_add

@[simp] theorem act_zero (A B) : m.act (0 : Hom A B) = 0 :=
  (m.actHom A B).map_zero

theorem act_neg (f : Hom A B) : m.act (-f) = -m.act f :=
  (m.actHom A B).map_neg f

theorem act_act (f : Hom B C) (g : Hom A B) (x) :
    m.act f (m.act g x) = m.act (P.comp f g) x := by rw [act_comp]; rfl

def pair (A B) : m.El A × m.El B ≃+ m.El (P.plus A B) where
  toFun z := m.act (P.inl A B) z.1 + m.act (P.inr A B) z.2
  invFun z := (m.act (P.fst A B) z, m.act (P.snd A B) z)
  left_inv z := by simp [act_act]
  right_inv z := by
    dsimp only
    rw [act_act, act_act, ← AddMonoidHom.add_apply, ← m.act_add]
    simp [P.biprod]
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, pOneAddition]
    exact add_add_add_comm ..

theorem pair_apply (A B z) :
    m.pair A B z = m.act (P.inl A B) z.1 + m.act (P.inr A B) z.2 := rfl

@[simp] theorem fst_pair (A B z) : m.act (P.fst A B) (m.pair A B z) = z.1 :=
  congrArg Prod.fst ((m.pair A B).symm_apply_apply z)

@[simp] theorem snd_pair (A B z) : m.act (P.snd A B) (m.pair A B z) = z.2 :=
  congrArg Prod.snd ((m.pair A B).symm_apply_apply z)

@[simp] theorem pair_zero_right (A B x) :
    m.pair A B (x, 0) = m.act (P.inl A B) x := by simp [pair_apply]

@[simp] theorem pair_zero_left (A B y) :
    m.pair A B (0, y) = m.act (P.inr A B) y := by simp [pair_apply]

theorem subsingleton_el (h : (⊤ : Cut A) = ⊥) : Subsingleton (m.El A) := by
  have e (x : m.El A) : x = 0 := by
    have e : x ∈ m.sub ⊤ := by rw [sub_top]; trivial
    rwa [h, sub_bot] at e
  exact ⟨fun x y => (e x).trans (e y).symm⟩

end Seed.Model

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderModel
section P01BuilderModelRaw

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed.Model

universe v w
variable {O : Type 1} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut} (m : Model.{1,v,w,1} s)
  (Z : O) (hz : (⊤ : Cut Z) = ⊥)
variable {A B C : O}

theorem pair_inl (A B) :
    m.act (P.inl A B) =
      (m.pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _) :=
  AddMonoidHom.ext fun _ => (m.pair_zero_right ..).symm

theorem pair_inr (A B) :
    m.act (P.inr A B) =
      (m.pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _) :=
  AddMonoidHom.ext fun _ => (m.pair_zero_left ..).symm

def wires (A B) : AddSubgroup (m.El A →+ m.El B) := by
  refine { carrier := Set.range m.act,
           zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }
  · exact by
      rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
      exact ⟨_, m.act_add f g⟩
  · exact ⟨0, m.act_zero A B⟩
  · exact by
      rintro _ ⟨f,rfl⟩
      exact ⟨_, m.act_neg f⟩

def raw (Z : O) (hz : (⊤ : Cut Z) = ⊥) : Raw O m.El where
  zero := Z
  plus := P.plus
  pair := m.pair
  wire := m.wires
  good U := U ∈ Set.range m.sub
  zero_subsingleton := m.subsingleton_el hz
  wire_id A := ⟨_, m.act_id A⟩
  wire_comp := by
    rintro A B C _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨_, m.act_comp f g⟩
  wire_inl A B := ⟨_, m.pair_inl A B⟩
  wire_inr A B := ⟨_, m.pair_inr A B⟩
  wire_fst A B := ⟨P.fst A B, rfl⟩
  wire_snd A B := ⟨P.snd A B, rfl⟩
  good_top A := ⟨_, m.sub_top A⟩
  good_bot A := ⟨_, m.sub_bot A⟩
  good_inf := by
    rintro A _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_, m.sub_inf u v⟩
  good_map := by
    rintro A B _ _ ⟨f,rfl⟩ ⟨u,rfl⟩
    exact ⟨_, m.sub_map f u⟩
  good_comap := by
    rintro A B _ _ ⟨f,rfl⟩ ⟨u,rfl⟩
    exact ⟨_, m.sub_comap f u⟩

theorem admits (f : Hom A B) : (m.raw Z hz).Admits (m.act f) := (m.raw Z hz).admits_wire ⟨f,rfl⟩

theorem good (u : Cut A) : (m.raw Z hz).good (m.sub u) := ⟨u,rfl⟩

def display : s.Display (m.raw Z hz).sheet where
  obj := (m.raw Z hz).obj
  arr f := (m.raw Z hz).arrow _ (m.admits Z hz f)
  cut u := (m.raw Z hz).cut _ (m.good Z hz u)
  arr_on _ := (m.raw Z hz).arrow_on ..
  arr_id A :=
    ((m.raw Z hz).arrow_congr (m.act_id A)).trans ((m.raw Z hz).arrow_id _)
  arr_comp g f :=
    ((m.raw Z hz).arrow_congr (m.act_comp g f)).trans
      ((m.raw Z hz).arrow_comp _ (m.admits Z hz g) _ (m.admits Z hz f))
  arr_add f g :=
    ((m.raw Z hz).arrow_congr (m.act_add f g)).trans
      ((m.raw Z hz).arrow_add _ (m.admits Z hz f) _ (m.admits Z hz g))
  cut_top A :=
    ((m.raw Z hz).cut_congr (m.sub_top A)).trans ((m.raw Z hz).cut_top _)
  cut_bot A :=
    ((m.raw Z hz).cut_congr (m.sub_bot A)).trans ((m.raw Z hz).cut_bot _)
  cut_inf u v :=
    ((m.raw Z hz).cut_congr (m.sub_inf u v)).trans ((m.raw Z hz).cut_inf _ _ (m.good Z hz u) (m.good Z hz v))
  cut_map f u :=
    ((m.raw Z hz).cut_congr (m.sub_map f u)).trans ((m.raw Z hz).cut_map _ (m.admits Z hz f) _ (m.good Z hz u))
  cut_comap f v :=
    ((m.raw Z hz).cut_congr (m.sub_comap f v)).trans ((m.raw Z hz).cut_comap _ (m.admits Z hz f) _ (m.good Z hz v))

theorem simulation : (m.display Z hz).Simulation where
  obj_plus _ _ := rfl
  arr_inl A B := by
    refine Eq.trans ?_ ((m.raw Z hz).arrow_inl A B)
    exact (m.raw Z hz).arrow_congr (hf := m.admits Z hz _) (m.pair_inl A B)
  arr_inr A B := by
    refine Eq.trans ?_ ((m.raw Z hz).arrow_inr A B)
    exact (m.raw Z hz).arrow_congr (hf := m.admits Z hz _) (m.pair_inr A B)
  arr_fst _ _ := rfl
  arr_snd _ _ := rfl
  cut_le u v :=
    ((m.raw Z hz).cut_le_cut _ _ (m.good Z hz u) (m.good Z hz v)).trans (m.sub_le u v)
  cut_surj {A} {_} h := by
    obtain ⟨U,hU,rfl⟩ := (m.raw Z hz).exists_cut (A := A) h
    obtain ⟨u,rfl⟩ := hU
    exact ⟨u,rfl⟩
  obj_bij := ⟨(m.raw Z hz).obj_injective, (m.raw Z hz).obj_surjective⟩

theorem display_zero : (m.display Z hz).obj Z = 0 := rfl

theorem intersection (h : m.Intersection) : (m.display Z hz).Intersection := by
  intro A v S hv x hx hall
  obtain ⟨x,rfl⟩ := ((m.raw Z hz).mem_full A x).mp hx
  refine ((m.raw Z hz).single_mem_cut _ (m.good Z hz v) _).mpr (h v S hv x ?_)
  exact fun w hw => ((m.raw Z hz).single_mem_cut _ (m.good Z hz w) _).mp (hall w hw)

end Seed.Model

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderModelRaw

section P01BuilderSimulation

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed
variable {O : Type 1} {Hom : O → O → Type 1} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type 1}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}

theorem WeakPB.exists_simulation (pb : s.WeakPB)
    (Z : O) (hz : (⊤ : Cut Z) = ⊥) :
    ∃ (C : Sheet) (F : s.Display C),
      F.Simulation ∧ F.obj Z = 0 ∧ F.Intersection := by
  obtain ⟨m,h⟩ := pb.exists_model
  exact ⟨_, _, m.simulation Z hz, m.display_zero Z hz, m.intersection Z hz h⟩

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSimulation

end
