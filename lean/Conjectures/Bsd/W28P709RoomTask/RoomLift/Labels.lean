import Conjectures.Bsd.W28P709RoomTask.RoomLift.PowerTangent

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM, free replacement of the constant generic sheet. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13 (UPBundleExists)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra (Const idCohStrong)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Limit (DiagTheory)
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta pullCharge_apply pp_cut_full pp_cut_im)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow (widenArr)
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC07

namespace Conjectures.Bsd.SeedC03.Builder

/-- Raw concrete data. `good` defines the admitted cuts.
`wire` need not contain all morphisms; the sheet will also have every
additive map with admitted graph. -/
structure Raw (O : Type 1) (E : O → Type 1) [∀ A, AddCommGroup (E A)] where
  zero : O
  plus : O → O → O
  pair (A B) : E A × E B ≃+ E (plus A B)
  wire (A B) : AddSubgroup (E A →+ E B)
  good {A} : AddSubgroup (E A) → Prop

  zero_subsingleton : Subsingleton (E zero)
  wire_id (A) : AddMonoidHom.id _ ∈ wire A A
  wire_comp {A B C} {f : E B →+ E C} {g : E A →+ E B}
      (hf : f ∈ wire B C) (hg : g ∈ wire A B) :
    f.comp g ∈ wire A C
  wire_inl (A B) :
    (pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _) ∈ wire A (plus A B)
  wire_inr (A B) :
    (pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _) ∈ wire B (plus A B)
  wire_fst (A B) :
    (AddMonoidHom.fst _ _).comp (pair A B).symm.toAddMonoidHom ∈ wire (plus A B) A
  wire_snd (A B) :
    (AddMonoidHom.snd _ _).comp (pair A B).symm.toAddMonoidHom ∈ wire (plus A B) B

  good_top (A) : good (⊤ : AddSubgroup (E A))
  good_bot (A) : good (⊥ : AddSubgroup (E A))
  good_inf {A} {U V : AddSubgroup (E A)} (hu : good U) (hv : good V) :
    good (U ⊓ V)
  good_map {A B} {f : E A →+ E B} {U : AddSubgroup (E A)}
      (hf : f ∈ wire A B) (hu : good U) : good (U.map f)
  good_comap {A B} {f : E A →+ E B} {V : AddSubgroup (E B)}
      (hf : f ∈ wire A B) (hv : good V) : good (V.comap f)

end Conjectures.Bsd.SeedC03.Builder


namespace Conjectures.Bsd.SeedC03.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

def inl (A B) : E A →+ E (r.plus A B) :=
  (r.pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _)

def inr (A B) : E B →+ E (r.plus A B) :=
  (r.pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _)

def fst (A B) : E (r.plus A B) →+ E A :=
  (AddMonoidHom.fst _ _).comp (r.pair A B).symm.toAddMonoidHom

def snd (A B) : E (r.plus A B) →+ E B :=
  (AddMonoidHom.snd _ _).comp (r.pair A B).symm.toAddMonoidHom

def both (f : E C →+ E A) (g : E C →+ E B) : E C →+ E (r.plus A B) :=
  (r.pair A B).toAddMonoidHom.comp (f.prod g)

theorem inl_apply (A B) (x) : r.inl A B x = r.pair A B (x, 0) := rfl
theorem inr_apply (A B) (y) : r.inr A B y = r.pair A B (0, y) := rfl
theorem both_apply (f : E C →+ E A) (g : E C →+ E B) (z) :
    r.both f g z = r.pair A B (f z, g z) := rfl

@[simp] theorem fst_pair (A B) (z) : r.fst A B (r.pair A B z) = z.1 :=
  congrArg Prod.fst ((r.pair A B).symm_apply_apply z)

@[simp] theorem snd_pair (A B) (z) : r.snd A B (r.pair A B z) = z.2 :=
  congrArg Prod.snd ((r.pair A B).symm_apply_apply z)

@[simp] theorem pair_fst_snd (A B) (x) :
    r.pair A B (r.fst A B x, r.snd A B x) = x :=
  (r.pair A B).apply_symm_apply x

theorem inl_add_inr (A B) (x y) :
    r.inl A B x + r.inr A B y = r.pair A B (x, y) := by
  rw [inl_apply, inr_apply, ← map_add]
  simp

theorem inl_wire (A B) : r.inl A B ∈ r.wire _ _ := r.wire_inl A B
theorem inr_wire (A B) : r.inr A B ∈ r.wire _ _ := r.wire_inr A B
theorem fst_wire (A B) : r.fst A B ∈ r.wire _ _ := r.wire_fst A B
theorem snd_wire (A B) : r.snd A B ∈ r.wire _ _ := r.wire_snd A B

theorem both_wire {f : E C →+ E A} {g : E C →+ E B}
    (hf : f ∈ r.wire C A) (hg : g ∈ r.wire C B) :
    r.both f g ∈ r.wire _ _ := by
  have h : r.both f g = (r.inl A B).comp f + (r.inr A B).comp g := by
    ext
    simp [both_apply, inl_add_inr]
  rw [h]
  exact (r.wire _ _).add_mem (r.wire_comp (r.inl_wire ..) hf) (r.wire_comp (r.inr_wire ..) hg)

/-- PP-admissible predicate. -/
def PP (p : E A → Prop) : Prop := ∃ U, r.good U ∧ ∀ x, p x ↔ x ∈ U

theorem pp_iff (U : AddSubgroup (E A)) : r.PP (· ∈ U) ↔ r.good U := by
  refine ⟨?_, fun h => ⟨U,h,fun _ => .rfl⟩⟩
  rintro ⟨V,hv,e⟩
  exact (show U = V from SetLike.ext e) ▸ hv

theorem pp_mem {U : AddSubgroup (E B)} (h : r.good U)
    {f} (hf : f ∈ r.wire A B) : r.PP (fun x => f x ∈ U) :=
  ⟨_, r.good_comap hf h, fun _ => .rfl⟩

variable {r}

theorem PP.congr {p q : E A → Prop} (hp : r.PP p) (e : ∀ x, p x ↔ q x) : r.PP q :=
  (show p = q from funext fun x => propext (e x)) ▸ hp

theorem PP.and {p q : E A → Prop} (hp : r.PP p) (hq : r.PP q) :
    r.PP (fun x => p x ∧ q x) := by
  obtain ⟨U,hu,ep⟩ := hp
  obtain ⟨V,hv,eq⟩ := hq
  exact ⟨_, r.good_inf hu hv, fun x => and_congr (ep x) (eq x)⟩

variable (r)

theorem pp_ex (p : E A → E B → Prop)
    (h : r.PP (fun z => p (r.fst A B z) (r.snd A B z))) :
    r.PP (fun x => ∃ y, p x y) := by
  obtain ⟨U,hu,e⟩ := h
  refine ⟨_, r.good_map (r.fst_wire A B) hu, fun x => ?_⟩
  constructor
  · rintro ⟨y,hxy⟩
    exact ⟨r.pair A B (x, y), (e _).mp (by simpa), by simp⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_, (e z).mpr hz⟩

theorem good_sup {U V : AddSubgroup (E A)} (hu : r.good U) (hv : r.good V) :
    r.good (U ⊔ V) := by
  rw [← pp_iff]
  refine (r.pp_ex (fun x y => y ∈ U ∧ x - y ∈ V)
    ((r.pp_mem hu (r.snd_wire ..)).and
      (r.pp_mem hv ((r.wire _ _).sub_mem (r.fst_wire ..) (r.snd_wire ..))))).congr ?_
  intro x
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y,hy,hv⟩
    exact ⟨y,hy,_,hv,add_sub_cancel y x⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨y,hy,by simpa⟩

def graph (f : E A →+ E B) : AddSubgroup (E (r.plus A B)) :=
  (⊥ : AddSubgroup (E B)).comap (f.comp (r.fst A B) - r.snd A B)

theorem mem_graph (f : E A →+ E B) (z) :
    z ∈ r.graph f ↔ f (r.fst A B z) = r.snd A B z := sub_eq_zero

@[simp] theorem pair_mem_graph (f : E A →+ E B) (x y) :
    r.pair A B (x, y) ∈ r.graph f ↔ f x = y := by simp [mem_graph]

theorem graph_eq_map (f : E A →+ E B) :
    r.graph f = (⊤ : AddSubgroup (E A)).map (r.both (AddMonoidHom.id _) f) := by
  ext z
  constructor
  · intro hz
    refine ⟨r.fst A B z, trivial, ?_⟩
    simp [both_apply, (r.mem_graph f z).mp hz]
  · rintro ⟨x,_,rfl⟩
    simp [both_apply]

/-- Additive map with good graph. -/
def Admits (f : E A →+ E B) : Prop := r.good (r.graph f)

theorem admits_wire {f} (hf : f ∈ r.wire A B) : r.Admits f :=
  r.good_comap ((r.wire _ _).sub_mem (r.wire_comp hf (r.fst_wire A B)) (r.snd_wire A B))
    (r.good_bot _)

theorem admits_id (A) : r.Admits (AddMonoidHom.id (E A)) := r.admits_wire (r.wire_id A)

theorem admits_zero (A B) : r.Admits (0 : E A →+ E B) :=
  r.admits_wire (r.wire A B).zero_mem

variable {r}
namespace Admits
variable {f : E A →+ E B}

theorem pp (hf : r.Admits f) {p q}
    (hp : p ∈ r.wire C A) (hq : q ∈ r.wire C B) :
    r.PP (fun x => f (p x) = q x) :=
  (r.pp_mem hf (r.both_wire hp hq)).congr fun _ => r.pair_mem_graph ..

theorem map (hf : r.Admits f) {U} (hu : r.good U) : r.good (U.map f) :=
  (r.pp_iff _).mp <|
    r.pp_ex (fun y x => x ∈ U ∧ f x = y)
      ((r.pp_mem hu (r.snd_wire ..)).and (hf.pp (r.snd_wire ..) (r.fst_wire ..)))

theorem comap (hf : r.Admits f) {V} (hv : r.good V) : r.good (V.comap f) := by
  rw [← pp_iff]
  refine (r.pp_ex (fun x y => f x = y ∧ y ∈ V)
    ((hf.pp (r.fst_wire ..) (r.snd_wire ..)).and (r.pp_mem hv (r.snd_wire ..)))).congr ?_
  intro x
  simp

theorem neg (hf : r.Admits f) : r.Admits (-f) := by
  rw [Admits, ← pp_iff]
  refine (hf.pp (r.fst_wire ..) ((r.wire _ _).neg_mem (r.snd_wire ..))).congr ?_
  intro z
  rw [mem_graph]
  exact neg_eq_iff_eq_neg.symm

theorem add (hf : r.Admits f) {g : E A →+ E B} (hg : r.Admits g) :
    r.Admits (f + g) := by
  rw [Admits, ← pp_iff]
  refine (r.pp_ex (fun z y =>
    f (r.fst A B z) = y ∧ g (r.fst A B z) = r.snd A B z - y) ?_).congr ?_
  · have hp := r.wire_comp (r.fst_wire A B) (r.fst_wire _ B)
    have hq := r.wire_comp (r.snd_wire A B) (r.fst_wire _ B)
    exact (hf.pp hp (r.snd_wire ..)).and
      (hg.pp hp ((r.wire _ _).sub_mem hq (r.snd_wire ..)))
  · intro z
    simp [mem_graph, eq_sub_iff_add_eq, add_comm]

theorem comp (hf : r.Admits f) {g : E C →+ E A} (hg : r.Admits g) :
    r.Admits (f.comp g) := by
  rw [Admits, ← pp_iff]
  refine (r.pp_ex (fun z y =>
    g (r.fst C B z) = y ∧ f y = r.snd C B z) ?_).congr ?_
  · exact (hg.pp (r.wire_comp (r.fst_wire ..) (r.fst_wire ..)) (r.snd_wire ..)).and
      (hf.pp (r.snd_wire ..) (r.wire_comp (r.snd_wire ..) (r.fst_wire ..)))
  · intro z
    simp [mem_graph]

end Admits
end Raw

end Conjectures.Bsd.SeedC03.Builder


namespace Conjectures.Bsd.SeedC03.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

abbrev Amb (_r : Raw O E) := ∀ A, E A

open Classical in
def inj (A) : E A →+ r.Amb := AddMonoidHom.single E A

def atObj (A) : r.Amb →+ E A := Pi.evalAddMonoidHom E A

def pr (A : O) : r.Amb →+ r.Amb := (r.inj A).comp (r.atObj A)

/-- Embed a subgroup at one coordinate. -/
def embed (U : AddSubgroup (E A)) : AddSubgroup r.Amb := U.map (r.inj A)

/-- Extract the projected subgroup. -/
def down (A) (U : AddSubgroup r.Amb) : AddSubgroup (E A) := U.map (r.atObj A)

def fiber (A : O) : AddSubgroup r.Amb := r.embed (⊤ : AddSubgroup (E A))

theorem pr_apply (A x) : r.pr A x = r.inj A (r.atObj A x) := rfl

theorem amb_ext {x y : r.Amb} (h : ∀ A, r.atObj A x = r.atObj A y) : x = y := funext h

open Classical in
@[simp] theorem atObj_inj (A x) : r.atObj A (r.inj A x) = x := Pi.single_eq_same A x

open Classical in
theorem atObj_inj_ne (h : A ≠ B) (x) : r.atObj A (r.inj B x) = 0 :=
  Pi.single_eq_of_ne h x

theorem inj_injective (A) : Function.Injective (r.inj A) :=
  Function.LeftInverse.injective (r.atObj_inj A)

@[simp] theorem inj_mem_embed (U : AddSubgroup (E A)) (x) :
    r.inj A x ∈ r.embed U ↔ x ∈ U := by
  simp [embed, AddSubgroup.mem_map, (r.inj_injective A).eq_iff]

theorem inj_mem (A x) : r.inj A x ∈ r.fiber A := ⟨x, trivial, rfl⟩

theorem pr_self (A) {x} (hx : x ∈ r.fiber A) : r.pr A x = x := by
  obtain ⟨x,_,rfl⟩ := hx
  rw [pr_apply, atObj_inj]

theorem pr_ne (e : A ≠ B) {x} (hx : x ∈ r.fiber B) : r.pr A x = 0 := by
  obtain ⟨x,_,rfl⟩ := hx
  rw [pr_apply, atObj_inj_ne _ e, map_zero]

@[simp] theorem down_embed (U : AddSubgroup (E A)) : r.down A (r.embed U) = U := by
  have e : (r.atObj A).comp (r.inj A) = AddMonoidHom.id _ := by ext; simp
  simp [down, embed, AddSubgroup.map_map, e]

theorem down_embed_ne (e : A ≠ B) (U : AddSubgroup (E B)) :
    r.down A (r.embed U) = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
  exact r.atObj_inj_ne e x

theorem fiber_zero : r.fiber r.zero = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨x,_,rfl⟩
  rw [r.zero_subsingleton.allEq x 0, map_zero]
  rfl

structure Adm (U : AddSubgroup r.Amb) : Prop where
  closed : ∀ A, ∀ x ∈ U, r.pr A x ∈ U
  down_good : ∀ A, r.good (r.down A U)
  small : ∃ s : Finset O, ∀ x ∈ U, ∀ A ∉ s, r.atObj A x = 0

theorem adm_embed {U : AddSubgroup (E A)} (h : r.good U) : r.Adm (r.embed U) where
  closed B := by
    rintro _ ⟨x,hx,rfl⟩
    rw [pr_apply]
    by_cases e : B = A
    · subst B
      simpa
    · rw [atObj_inj_ne _ e, map_zero]
      exact AddSubgroup.zero_mem _
  down_good B := by
    by_cases e : B = A
    · subst B
      simpa
    · rw [down_embed_ne _ e]
      exact r.good_bot B
  small := by
    refine ⟨{A},?_⟩
    rintro _ ⟨x,_,rfl⟩ B e
    exact r.atObj_inj_ne (by simpa using e) x

theorem adm_bot : r.Adm ⊥ := by
  simpa [embed] using r.adm_embed (r.good_bot r.zero)

namespace Adm
variable {r} {U V : AddSubgroup r.Amb}

theorem mem_down (h : r.Adm U) (A x) : x ∈ r.down A U ↔ r.inj A x ∈ U := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact h.closed A x hx
  · intro hx
    exact ⟨_, hx, r.atObj_inj A x⟩

theorem finite (h : r.Adm U) :
    ∃ s : Finset O, ∀ x ∈ U, ∑ A ∈ s, r.pr A x = x := by
  obtain ⟨s,hs⟩ := h.small
  refine ⟨s, fun x hx => r.amb_ext fun A => ?_⟩
  rw [map_sum, Finset.sum_eq_single A]
  · simp [pr_apply]
  · exact fun _ _ e => r.atObj_inj_ne (Ne.symm e) _
  · intro ha
    exact (r.atObj_inj A _).trans (hs x hx A ha)

theorem down_inf (hu : r.Adm U) (hv : r.Adm V) (A) :
    r.down A (U ⊓ V) = r.down A U ⊓ r.down A V := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨⟨y,h.1,rfl⟩, ⟨y,h.2,rfl⟩⟩
  · rintro ⟨u,v⟩
    exact ⟨r.inj A x, ⟨(hu.mem_down ..).mp u, (hv.mem_down ..).mp v⟩, r.atObj_inj A x⟩

theorem inf (hu : r.Adm U) (hv : r.Adm V) : r.Adm (U ⊓ V) where
  closed A x hx := ⟨hu.closed A x hx.1, hv.closed A x hx.2⟩
  down_good A := by
    rw [hu.down_inf hv]
    exact r.good_inf (hu.down_good A) (hv.down_good A)
  small := by
    obtain ⟨s,hs⟩ := hu.small
    exact ⟨s, fun x hx => hs x hx.1⟩

theorem sup (hu : r.Adm U) (hv : r.Adm V) : r.Adm (U ⊔ V) where
  closed A x hx := by
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact AddSubgroup.mem_sup.mpr
      ⟨_, hu.closed A y hy, _, hv.closed A z hz, (map_add ..).symm⟩
  down_good A := by
    rw [down, AddSubgroup.map_sup]
    exact r.good_sup (hu.down_good A) (hv.down_good A)
  small := by
    classical
    obtain ⟨s,hs⟩ := hu.small
    obtain ⟨t,ht⟩ := hv.small
    refine ⟨s ∪ t, fun x hx A ha => ?_⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [Finset.mem_union, not_or] at ha
    rw [map_add, hs y hy A ha.1, ht z hz A ha.2, add_zero]

end Adm

def block (f : E A →+ E B) : r.Amb →+ r.Amb :=
  (r.inj B).comp (f.comp (r.atObj A))

theorem block_apply (f : E A →+ E B) (x) :
    r.block f x = r.inj B (f (r.atObj A x)) := rfl

theorem block_id (A) : r.block (AddMonoidHom.id (E A)) = r.pr A := rfl

theorem block_zero (A B) : r.block (0 : E A →+ E B) = 0 := by
  apply AddMonoidHom.ext; simp [block_apply]

theorem block_add (f g : E A →+ E B) : r.block (f + g) = r.block f + r.block g := by
  apply AddMonoidHom.ext; simp [block_apply]

theorem block_neg (f : E A →+ E B) : r.block (-f) = -r.block f := by
  apply AddMonoidHom.ext; simp [block_apply]

theorem block_comp (f : E B →+ E C) (g : E A →+ E B) :
    r.block (f.comp g) = (r.block f).comp (r.block g) := by
  apply AddMonoidHom.ext; simp [block_apply]

def entry (A B) (g : r.Amb →+ r.Amb) : E A →+ E B :=
  (r.atObj B).comp (g.comp (r.inj A))

@[simp] theorem entry_block (f : E A →+ E B) : r.entry A B (r.block f) = f := by
  ext; simp [entry, block_apply]

theorem block_entry (A B) (g : r.Amb →+ r.Amb)
    (hs : ∀ x, g (r.pr A x) = g x) (ht : ∀ x, g x ∈ r.fiber B) :
    r.block (r.entry A B g) = g := by
  apply AddMonoidHom.ext
  intro x
  exact (r.pr_self B (ht (r.pr A x))).trans (hs x)

theorem map_block (U) (f : E A →+ E B) :
    AddSubgroup.map (r.block f) U = r.embed ((r.down A U).map f) := by
  rw [embed, down, AddSubgroup.map_map _ f, AddSubgroup.map_map]
  rfl

theorem comap_block {V} (hv : r.Adm V) (f : E A →+ E B) :
    r.fiber A ⊓ V.comap (r.block f) = r.embed ((r.down B V).comap f) := by
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨r.atObj A x, (hv.mem_down ..).mpr hy, r.pr_self A hx⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨r.inj_mem A x, ?_⟩
    change r.block f (r.inj A x) ∈ V
    rw [block_apply, atObj_inj]
    exact (hv.mem_down ..).mp hx

theorem block_pair (A B) (x y) :
    r.block (r.inl A B) x + r.block (r.inr A B) y =
      r.inj _ (r.pair A B (r.atObj A x, r.atObj B y)) := by
  rw [block_apply, block_apply, ← map_add, inl_add_inr]

theorem block_graph (f : E A →+ E B) :
    (r.fiber A).map (r.block (r.inl A B) + (r.block (r.inr A B)).comp (r.block f)) =
      r.embed (r.graph f) := by
  have e : r.inl A B + (r.inr A B).comp f = r.both (AddMonoidHom.id _) f := by
    ext; simp [both_apply, inl_add_inr]
  rw [← block_comp, ← block_add, e, map_block, fiber, down_embed, graph_eq_map]

def arrows (A B : O) : AddSubgroup (r.Amb →+ r.Amb) := by
  refine ⟨⟨⟨{g | ∃ f : E A →+ E B, r.Admits f ∧ r.block f = g}, ?_⟩,
    ⟨_, r.admits_zero A B, r.block_zero A B⟩⟩, ?_⟩
  · rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_, hf.add hg, r.block_add f g⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact ⟨_, hf.neg, r.block_neg f⟩

theorem graph_rule (A B) (g : r.Amb →+ r.Amb)
    (hs : ∀ x, g (r.pr A x) = g x) (ht : ∀ x, g x ∈ r.fiber B)
    (h : r.Adm ((r.fiber A).map (r.block (r.inl A B) + (r.block (r.inr A B)).comp g))) :
    g ∈ r.arrows A B := by
  have e := r.block_entry A B g hs ht
  refine ⟨_, ?_, e⟩
  rw [← e, block_graph] at h
  simpa [Admits] using h.down_good (r.plus A B)

/-- The sheet presented by the raw data. -/
def sheet : Sheet where
  Ob := O
  El := r.Amb
  adm := r.Adm
  fiber := r.fiber
  pr := r.pr
  arrows := r.arrows
  zero := r.zero
  plus := r.plus
  fst A B := r.block (r.fst A B)
  snd A B := r.block (r.snd A B)
  inl A B := r.block (r.inl A B)
  inr A B := r.block (r.inr A B)
  adm_bot := r.adm_bot
  adm_inf := Adm.inf
  adm_sup := Adm.sup
  adm_fiber A := r.adm_embed (r.good_top A)
  pr_mem A x := r.inj_mem A _
  pr_self := r.pr_self
  pr_ne e hx := r.pr_ne e hx
  adm_closed := Adm.closed
  adm_finite := Adm.finite
  src_rule := by
    rintro A B _ ⟨f,_,rfl⟩ x
    simp [block_apply, pr_apply]
  tgt_rule := by
    rintro A B _ ⟨f,_,rfl⟩ x
    exact r.inj_mem _ _
  adm_map := by
    rintro A B _ U ⟨f,hf,rfl⟩ hu
    rw [map_block]
    exact r.adm_embed (hf.map (hu.down_good A))
  adm_comap := by
    rintro A B _ V ⟨f,hf,rfl⟩ hv
    rw [comap_block _ hv]
    exact r.adm_embed (hf.comap (hv.down_good B))
  id_rule A := ⟨_, r.admits_id A, r.block_id A⟩
  comp_rule := by
    rintro A B C _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_, hg.comp hf, r.block_comp g f⟩
  fiber_zero := r.fiber_zero
  fst_rule A B := ⟨_, r.admits_wire (r.fst_wire A B), rfl⟩
  snd_rule A B := ⟨_, r.admits_wire (r.snd_wire A B), rfl⟩
  inl_rule A B := ⟨_, r.admits_wire (r.inl_wire A B), rfl⟩
  inr_rule A B := ⟨_, r.admits_wire (r.inr_wire A B), rfl⟩
  fst_pair A B x y := by rw [block_pair, block_apply, atObj_inj, fst_pair]; rfl
  snd_pair A B x y := by rw [block_pair, block_apply, atObj_inj, snd_pair]; rfl
  pair_fst_snd A B z := by
    rw [block_pair]
    simp [block_apply, pr_apply]
  graph_rule := r.graph_rule

end Raw

end Conjectures.Bsd.SeedC03.Builder


namespace Conjectures.Bsd.SeedC03.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

open Sheet

/-- View an object as a sheet object. -/
def obj (A : O) : r.sheet.Ob := A

/-- View a sheet object as an object label. -/
def lab (X : r.sheet.Ob) : O := X

@[simp] theorem lab_obj (A) : r.lab (r.obj A) = A := rfl
@[simp] theorem obj_lab (X) : r.obj (r.lab X) = X := rfl

theorem obj_injective : Function.Injective r.obj := fun _ _ h => h
theorem obj_surjective : Function.Surjective r.obj := fun X => ⟨r.lab X, rfl⟩

@[simp] theorem obj_inj (A B) : r.obj A = r.obj B ↔ A = B := .rfl
theorem obj_zero : r.obj r.zero = 0 := rfl
theorem obj_plus (A B) : r.obj (r.plus A B) = Ob.plus (r.obj A) (r.obj B) := rfl

def single (A) : E A →+ r.sheet.El := r.inj A

def eval (A) : r.sheet.El →+ E A := r.atObj A

@[simp] theorem eval_single (A x) : r.eval A (r.single A x) = x := r.atObj_inj A x

theorem eval_single_ne (h : A ≠ B) (x) : r.eval A (r.single B x) = 0 := r.atObj_inj_ne h x

theorem single_injective (A) : Function.Injective (r.single A) := r.inj_injective A

@[simp] theorem single_inj (A x y) : r.single A x = r.single A y ↔ x = y :=
  (r.single_injective A).eq_iff

@[simp] theorem single_mem (A x) : r.single A x ∈ (r.obj A).full := r.inj_mem A x

theorem single_eval (A x) : r.single A (r.eval A x) = (r.obj A).id x := rfl

theorem single_eval_of_mem {x} (hx : x ∈ (r.obj A).full) :
    r.single A (r.eval A x) = x := Ob.id_apply hx

theorem mem_full (A x) : x ∈ (r.obj A).full ↔ ∃ y, r.single A y = x :=
  ⟨fun h => ⟨_, r.single_eval_of_mem h⟩, by rintro ⟨y,rfl⟩; exact r.single_mem A y⟩

theorem eval_ext {x y} (h : ∀ A, r.eval A x = r.eval A y) : x = y := r.amb_ext h

theorem obj_zip (A B x y) :
    (r.obj A).zip (r.obj B) x y = r.single _ (r.pair A B (r.eval A x, r.eval B y)) :=
  r.block_pair A B x y

theorem single_pair (A B x y) : r.single _ (r.pair A B (x, y)) =
    (r.obj A).zip (r.obj B) (r.single A x) (r.single B y) := by
  simp [obj_zip]

def cut (U : AddSubgroup (E A)) (h : r.good U) : r.sheet.Cut :=
  ⟨r.embed U, r.adm_embed h⟩

def piece (A) (U : r.sheet.Cut) : AddSubgroup (E A) := r.down A U.sg

section Cuts
variable (U V : AddSubgroup (E A))

theorem mem_cut (h : r.good U) (x) :
    x ∈ r.cut U h ↔ ∃ y ∈ U, r.single A y = x := .rfl

@[simp] theorem single_mem_cut (h : r.good U) (x) :
    r.single A x ∈ r.cut U h ↔ x ∈ U := r.inj_mem_embed U x

theorem cut_le {U : AddSubgroup (E A)} (h : r.good U) :
    r.cut U h ≤ (r.obj A).full := AddSubgroup.map_mono le_top

@[simp] theorem cut_top (A) : r.cut _ (r.good_top A) = (r.obj A).full := rfl

@[simp] theorem cut_bot (A) : r.cut _ (r.good_bot A) = ⊥ :=
  Cut.sg_injective (AddSubgroup.map_bot (r.single A))

theorem cut_inf (hu : r.good U) (hv : r.good V) :
    r.cut _ (r.good_inf hu hv) = r.cut U hu ⊓ r.cut V hv :=
  Cut.sg_injective (AddSubgroup.map_inf U V _ (r.single_injective A))

theorem cut_sup (hu : r.good U) (hv : r.good V) :
    r.cut _ (r.good_sup hu hv) = r.cut U hu ⊔ r.cut V hv :=
  Cut.sg_injective (AddSubgroup.map_sup U V (r.single A))

theorem cut_congr {U V : AddSubgroup (E A)} {hu : r.good U} {hv : r.good V}
    (e : U = V) : r.cut U hu = r.cut V hv := by subst e; rfl

theorem piece_good (A S) : r.good (r.piece A S) :=
  (show r.Adm S.sg from S.adm).down_good A

theorem mem_piece (A S x) : x ∈ r.piece A S ↔ r.single A x ∈ S :=
  (show r.Adm S.sg from S.adm).mem_down A x

theorem eval_mem_piece (A) {S x} (hx : x ∈ S) : r.eval A x ∈ r.piece A S := ⟨x,hx,rfl⟩

theorem piece_mono (A) : Monotone (r.piece A) := fun _ _ h => AddSubgroup.map_mono h

@[simp] theorem piece_bot (A) : r.piece A ⊥ = ⊥ := AddSubgroup.map_bot (r.eval A)

theorem piece_inf (A S T) : r.piece A (S ⊓ T) = r.piece A S ⊓ r.piece A T :=
  (show r.Adm S.sg from S.adm).down_inf T.adm A

theorem piece_sup (A S T) : r.piece A (S ⊔ T) = r.piece A S ⊔ r.piece A T :=
  AddSubgroup.map_sup S.sg T.sg (r.eval A)

@[simp] theorem piece_cut (h : r.good U) : r.piece A (r.cut U h) = U := r.down_embed U

theorem piece_cut_ne (e : B ≠ A) (h : r.good U) :
    r.piece B (r.cut U h) = ⊥ := r.down_embed_ne e U

@[simp] theorem piece_full (A) : r.piece A (r.obj A).full = ⊤ :=
  r.piece_cut _ (r.good_top A)

theorem cut_le_iff (h : r.good U) (S) : r.cut U h ≤ S ↔ U ≤ r.piece A S := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · simpa using r.piece_mono A e
  · rintro _ ⟨x,hx,rfl⟩
    exact (r.mem_piece A S x).mp (e hx)

@[simp] theorem cut_le_cut (hu : r.good U) (hv : r.good V) :
    r.cut U hu ≤ r.cut V hv ↔ U ≤ V := by rw [cut_le_iff, piece_cut]

@[simp] theorem cut_inj (hu : r.good U) (hv : r.good V) :
    r.cut U hu = r.cut V hv ↔ U = V := by simp [le_antisymm_iff]

theorem cut_piece (A S) :
    r.cut _ (r.piece_good A S) = S ⊓ (r.obj A).full := by
  refine le_antisymm (le_inf ((r.cut_le_iff ..).mpr le_rfl) (r.cut_le _)) ?_
  rintro x ⟨hx,xa⟩
  exact ⟨_, r.eval_mem_piece A hx, r.single_eval_of_mem xa⟩

theorem cut_piece_of_le {S} (h : S ≤ (r.obj A).full) :
    r.cut _ (r.piece_good A S) = S := (r.cut_piece A S).trans (inf_eq_left.mpr h)

theorem exists_cut {S} (h : S ≤ (r.obj A).full) :
    ∃ (U : AddSubgroup (E A)) (hu : r.good U), r.cut U hu = S :=
  ⟨_, _, r.cut_piece_of_le h⟩

end Cuts

def arrow (f : E A →+ E B) (h : r.Admits f) : r.sheet.Arr :=
  ⟨r.obj A, r.obj B, r.block f, ⟨f,h,rfl⟩⟩

abbrev wireArr (f : E A →+ E B) (h : f ∈ r.wire A B) : r.sheet.Arr :=
  r.arrow f (r.admits_wire h)

/-- Matrix entry of an arrow. -/
def hom (A B) (f : r.sheet.Arr) : E A →+ E B := r.entry A B f.run

section Arrows
variable (f : E A →+ E B) (hf : r.Admits f)

@[simp] theorem src_arrow : (r.arrow f hf).src = r.obj A := rfl
@[simp] theorem tgt_arrow : (r.arrow f hf).tgt = r.obj B := rfl
theorem arrow_on : Arr.On (r.arrow f hf) (r.obj A) (r.obj B) := ⟨rfl,rfl⟩

theorem arrow_apply (x) : r.arrow f hf x = r.single B (f (r.eval A x)) := rfl

@[simp] theorem arrow_single (x) :
    r.arrow f hf (r.single A x) = r.single B (f x) := by simp [arrow_apply]

theorem arrow_congr {f g : E A →+ E B} {hf : r.Admits f} {hg : r.Admits g}
    (e : f = g) : r.arrow f hf = r.arrow g hg := by subst e; rfl

@[simp] theorem arrow_id (A) :
    r.arrow _ (r.admits_id A) = (r.obj A).id := rfl

@[simp] theorem arrow_zero (A B) :
    r.arrow _ (r.admits_zero A B) = (r.obj A).zero (r.obj B) :=
  Arr.ext rfl rfl fun _ => map_zero (r.single B)

theorem arrow_add (g : E A →+ E B) (hg : r.Admits g) :
    r.arrow _ (hf.add hg) = r.arrow f hf + r.arrow g hg := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.add_apply ((r.arrow_on f hf).par (r.arrow_on g hg))]
  simp [arrow_apply]

theorem arrow_neg : r.arrow _ hf.neg = -r.arrow f hf := by
  refine Arr.ext rfl rfl fun x => ?_
  simp [arrow_apply]

theorem arrow_comp (g : E C →+ E A) (hg : r.Admits g) :
    r.arrow _ (hf.comp hg) = Arr.comp (r.arrow f hf) (r.arrow g hg) := by
  refine Arr.ext rfl rfl fun x => ?_
  simp [arrow_apply]

@[simp] theorem arrow_fst (A B) :
    r.arrow _ (r.admits_wire (r.fst_wire A B)) = (r.obj A).fst (r.obj B) := rfl

@[simp] theorem arrow_snd (A B) :
    r.arrow _ (r.admits_wire (r.snd_wire A B)) = (r.obj A).snd (r.obj B) := rfl

@[simp] theorem arrow_inl (A B) :
    r.arrow _ (r.admits_wire (r.inl_wire A B)) = (r.obj A).inl (r.obj B) := rfl

@[simp] theorem arrow_inr (A B) :
    r.arrow _ (r.admits_wire (r.inr_wire A B)) = (r.obj A).inr (r.obj B) := rfl

theorem hom_apply (A B a x) : r.hom A B a x = r.eval B (a (r.single A x)) := rfl

@[simp] theorem hom_arrow : r.hom A B (r.arrow f hf) = f := r.entry_block f

@[simp] theorem arrow_inj (g : E A →+ E B) (hg : r.Admits g) :
    r.arrow f hf = r.arrow g hg ↔ f = g :=
  ⟨fun e => by simpa using congrArg (r.hom A B) e, fun e => r.arrow_congr e⟩

theorem exists_arrow {a} (ha : Arr.On a (r.obj A) (r.obj B)) :
    ∃ (f : E A →+ E B) (hf : r.Admits f), r.arrow f hf = a := by
  have h : a.run ∈ r.sheet.arrows (r.obj A) (r.obj B) := by
    rw [← ha.src, ← ha.tgt]
    exact a.good
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,hf, Arr.ext ha.src.symm ha.tgt.symm (DFunLike.congr_fun e)⟩

theorem admits_hom (A B a) : r.Admits (r.hom A B a) := by
  obtain ⟨f,hf,e⟩ := r.exists_arrow
    (a := Arr.comp (r.obj B).id (Arr.comp a (r.obj A).id)) (A := A) (B := B) ⟨rfl,rfl⟩
  suffices r.hom A B a = f from this ▸ hf
  ext x
  apply r.single_injective
  rw [← r.arrow_single f hf, e, Arr.comp_apply, Arr.comp_apply, Ob.id_apply (r.single_mem ..)]
  rfl

theorem arrow_hom_of_on {a} (ha : Arr.On a (r.obj A) (r.obj B)) :
    r.arrow _ (r.admits_hom A B a) = a := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  exact r.arrow_congr (r.hom_arrow f hf)

theorem arrow_hom (A B a) :
    r.arrow _ (r.admits_hom A B a) = Arr.comp (r.obj B).id (Arr.comp a (r.obj A).id) :=
  Arr.ext rfl rfl fun _ => rfl

theorem map_arrow (S) :
    (r.arrow f hf).map S = r.cut _ (hf.map (r.piece_good A S)) :=
  Cut.sg_injective (r.map_block S.sg f)

theorem comap_arrow (T) :
    (r.arrow f hf).comap T = r.cut _ (hf.comap (r.piece_good B T)) :=
  Cut.sg_injective (r.comap_block T.adm f)

theorem cut_map (U) (hu : r.good U) :
    r.cut _ (hf.map hu) = (r.arrow f hf).map (r.cut U hu) := by
  rw [map_arrow]
  exact r.cut_congr (by simp)

theorem cut_comap (V) (hv : r.good V) :
    r.cut _ (hf.comap hv) = (r.arrow f hf).comap (r.cut V hv) := by
  rw [comap_arrow]
  exact r.cut_congr (by simp)

theorem piece_map {a} (ha : Arr.On a (r.obj A) (r.obj B)) (S) :
    r.piece B (a.map S) = (r.piece A S).map (r.hom A B a) := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  rw [map_arrow, piece_cut, hom_arrow]

theorem piece_comap {a} (ha : Arr.On a (r.obj A) (r.obj B)) (T) :
    r.piece A (a.comap T) = (r.piece B T).comap (r.hom A B a) := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  rw [comap_arrow, piece_cut, hom_arrow]

theorem ker_arrow :
    (r.arrow f hf).ker = r.cut _ (hf.comap (r.good_bot B)) := by
  rw [r.cut_comap f hf _ (r.good_bot B), cut_bot]; rfl

theorem im_arrow :
    (r.arrow f hf).im = r.cut _ (hf.map (r.good_top A)) :=
  (r.cut_map f hf _ (r.good_top A)).symm

theorem mono_arrow : (r.arrow f hf).Mono ↔ Function.Injective f := by
  rw [Arr.Mono, ker_arrow, ← r.cut_bot A, cut_inj, ← le_bot_iff, injective_iff_map_eq_zero]
  exact ⟨fun h x hx => h (show x ∈ _ from hx), fun h x hx => h x hx⟩

theorem epi_arrow : (r.arrow f hf).Epi ↔ Function.Surjective f := by
  rw [Arr.Epi, im_arrow, tgt_arrow, ← cut_top, cut_inj]
  refine ⟨fun h y => ?_, AddSubgroup.map_top_of_surjective f⟩
  have hy : y ∈ (⊤ : AddSubgroup (E A)).map f := by rw [h]; trivial
  obtain ⟨x,_,e⟩ := hy
  exact ⟨x,e⟩

theorem Admits.both {r : Raw O E} {f : E A →+ E B} (hf : r.Admits f) {g : E A →+ E C} (hg : r.Admits g) :
    r.Admits (r.both f g) := by
  have e : r.both f g = (r.inl B C).comp f + (r.inr B C).comp g := by
    ext
    simp [both_apply, inl_add_inr]
  rw [e]
  exact ((r.admits_wire (r.inl_wire ..)).comp hf).add ((r.admits_wire (r.inr_wire ..)).comp hg)

theorem arrow_both (g : E A →+ E C) (hg : r.Admits g) :
    r.arrow _ (hf.both hg) = (r.arrow f hf).pair (r.arrow g hg) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [(r.arrow_on f hf).pair_apply (r.arrow_on g hg)]
  simp [arrow_apply, both_apply, obj_zip]

theorem cut_graph :
    r.cut (r.graph f) hf = (r.arrow f hf).graph := by
  rw [Arr.graph, src_arrow, ← arrow_id, ← arrow_both, im_arrow]
  exact r.cut_congr (r.graph_eq_map f)

theorem piece_graph {a} (ha : Arr.On a (r.obj A) (r.obj B)) :
    r.piece (r.plus A B) a.graph = r.graph (r.hom A B a) := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  rw [← cut_graph, hom_arrow]
  exact r.piece_cut _ (show r.good (r.graph f) from hf)

end Arrows
end Raw

end Conjectures.Bsd.SeedC03.Builder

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
  on_split (X Y) : Arr.On (split X Y) (ob (X.plus Y)) ((ob X).plus (ob Y))
  iso_split (X Y) : (split X Y).Iso
  zip {X Y x y} : x ∈ Ob.full X → y ∈ Ob.full Y →
    split X Y (el (X.plus Y) (X.zip Y x y)) = (ob X).zip (ob Y) (el X x) (el Y y)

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

theorem exists_arr {f : C.Arr} (hf : Arr.On f X Y) :
    ∃ g, (Arr.On g (r.ob X) (r.ob Y)) ∧ ∀ x ∈ X.full, g (r.el X x) = r.el Y (f x) := by
  let P := (r.split X Y).map (r.cut f.graph)
  have hP {x y} (hx : x ∈ X.full) (hy : y ∈ Y.full) :
      (r.ob X).zip (r.ob Y) (r.el X x) (r.el Y y) ∈ P ↔ f x = y := by
    have hz : r.el (X.plus Y) (X.zip Y x y) ∈ (r.split X Y).src.full := by
      rw [(r.on_split X Y).src]; exact r.el_mem (zip_mem ..)
    rw [← r.zip hx hy, (r.iso_split X Y).mono.apply_mem_map_iff hz,
        r.el_mem_cut hf.graph_le_full (zip_mem ..), hf.zip_mem_graph hy]

  have hle : P ≤ ((r.ob X).plus (r.ob Y)).full := by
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

theorem arr_on {f : C.Arr} (hf : Arr.On f X Y) :
    Arr.On (r.arr f) (r.ob X) (r.ob Y) := by
  rw [← hf.src, ← hf.tgt]
  exact (r.exists_arr f.on_self).choose_spec.1

theorem src_arr (f) : (r.arr f).src = r.ob f.src := (r.arr_on f.on_self).src
theorem tgt_arr (f) : (r.arr f).tgt = r.ob f.tgt := (r.arr_on f.on_self).tgt

theorem arr_el {f : C.Arr} (hf : Arr.On f X Y) (hx : x ∈ X.full) :
    r.arr f (r.el X x) = r.el Y (f x) := by
  rcases hf with ⟨rfl,rfl⟩
  exact (r.exists_arr f.on_self).choose_spec.2 _ hx

theorem arr_eq {f : C.Arr} (hf : Arr.On f X Y) {g : D.Arr}
    (hg : Arr.On g (r.ob X) (r.ob Y))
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
    refine r.arr_eq (X := X) (Y := X) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun x hx => ?_
    rw [id_apply hx, id_apply (r.el_mem hx)]
  arr_add' f g hp _ _ := by
    refine r.arr_eq (f := f+g) (g := r.arr f + r.arr g) (X := g.src) (Y := g.tgt) ⟨hp.src,hp.tgt⟩
      ⟨(r.src_arr f).trans (congrArg r.ob hp.src), (r.tgt_arr f).trans (congrArg r.ob hp.tgt)⟩ fun x hx => ?_
    have h : (r.arr f).Par (r.arr g) := (r.arr_on hp).par (r.arr_on g.on_self)
    rw [add_apply h, r.arr_el hp hx, r.arr_el g.on_self hx, add_apply hp, map_add]

  arr_comp' g f mid _ _ _ := by
    have hf : Arr.On f f.src g.src := ⟨rfl,mid⟩
    refine r.arr_eq (f := g.comp f) (g := (r.arr g).comp (r.arr f)) (X := f.src) (Y := g.tgt) ⟨rfl,rfl⟩ ⟨r.src_arr f,r.tgt_arr g⟩ fun x hx => ?_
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
  refine r.cut_ext (r.cut_le (comap_le_full f U)) (by rw [← r.src_arr]; exact comap_le_full ..) fun x hx => ?_
  rw [r.el_mem_cut (comap_le_full f U) hx, Arr.mem_comap, Arr.mem_comap, r.src_arr,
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
    r.F.arr (X.fst Y) = Arr.comp ((r.ob X).fst (r.ob Y)) (r.split X Y) := by
  have := r.on_split X Y
  refine r.arr_eq (X := X.plus Y) (Y := X) ⟨rfl,rfl⟩ ⟨this.src,rfl⟩ fun z hz => ?_
  obtain ⟨x,hx,y,hy,rfl⟩ := exists_zip hz
  rw [comp_apply, r.zip hx hy, fst_zip, fst_zip, id_apply hx, id_apply (r.el_mem hx)]

theorem F_snd (X Y) :
    r.F.arr (X.snd Y) = Arr.comp ((r.ob X).snd (r.ob Y)) (r.split X Y) := by
  have := r.on_split X Y
  refine r.arr_eq (X := X.plus Y) (Y := Y) ⟨rfl,rfl⟩ ⟨this.src,rfl⟩ fun z hz => ?_
  obtain ⟨x,hx,y,hy,rfl⟩ := exists_zip hz
  rw [comp_apply, r.zip hx hy, snd_zip, snd_zip, id_apply hy, id_apply (r.el_mem hy)]

theorem strictAdd (h₀ : r.ob 0 = 0)
    (hs : ∀ X Y, r.split X Y = ((r.ob X).plus (r.ob Y)).id) :
    r.F.StrictAdd where
  zero := h₀
  fst X Y _ _ := by rw [F_fst, hs, comp_id (src_fst ..)]; rfl
  snd X Y _ _ := by rw [F_snd, hs, comp_id (src_snd ..)]; rfl

theorem F_arr_el {f : C.Arr} (hf : Arr.On f X Y) (hx : x ∈ X.full) :
    r.F.arr f (r.el X x) = r.el Y (f x) := r.arr_el hf hx

theorem F_mem_cut (hu : U ≤ X.full) :
    y ∈ r.F.cut U ↔ ∃ x ∈ U, r.el X x = y := r.mem_cut hu

end ElCopy
end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Sheet
open Arr Ob

structure Relabel (C : Sheet) (O : Type 1) where
  ob : O → C.Ob
  zero : O
  plus : O → O → O
  split : O → O → C.Arr
  full_zero : (ob zero).full = ⊥
  on_split (X Y) : Arr.On (split X Y) (ob (plus X Y)) ((ob X).plus (ob Y))
  iso_split (X Y) : (split X Y).Iso

namespace Relabel
variable {C : Sheet} {O : Type 1} (r : Relabel C O)

theorem src_split (X Y) : (r.split X Y).src = r.ob (r.plus X Y) :=
  (r.on_split X Y).src

theorem tgt_split (X Y) : (r.split X Y).tgt = (r.ob X).plus (r.ob Y) :=
  (r.on_split X Y).tgt



abbrev E (X : O) : Type 1 := (r.ob X).full.sg

def pair (X Y : O) : r.E X × r.E Y ≃+ r.E (r.plus X Y) where
  toFun z := ⟨(r.split X Y).inv ((r.ob X).zip (r.ob Y) z.1 z.2),
    show _ ∈ (r.ob (r.plus X Y)).full from by
      have h := (r.split X Y).inv.apply_mem ((r.ob X).zip (r.ob Y) z.1 z.2)
      rwa [tgt_inv, r.src_split] at h⟩
  invFun z := (⟨(r.ob X).fst (r.ob Y) (r.split X Y z), fst_mem ..⟩,
               ⟨(r.ob X).snd (r.ob Y) (r.split X Y z), snd_mem ..⟩)
  left_inv := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    change x ∈ (r.ob X).full at hx
    change y ∈ (r.ob Y).full at hy
    dsimp
    rw [(r.iso_split X Y).apply_inv_apply (by rw [r.tgt_split]; exact zip_mem ..)]
    simp [id_apply hx, id_apply hy]
  right_inv z := by
    apply Subtype.ext
    dsimp
    have : z.val ∈ (r.ob (r.plus X Y)).full := z.2
    rw [unzip _ ((r.on_split X Y).apply_mem _), (r.iso_split X Y).inv_apply_apply (by rw [r.src_split]; exact this)]
  map_add' a b := by
    apply Subtype.ext
    change (r.split X Y).inv ((r.ob X).zip (r.ob Y)
      ((a.1 : C.El) + b.1) ((a.2 : C.El) + b.2)) = _
    rw [zip_add, map_add]
    rfl

def wire (X Y : O) : AddSubgroup (r.E X →+ r.E Y) := by
  refine ⟨⟨⟨{a | ∃ f, Arr.On f (r.ob X) (r.ob Y) ∧ ∀ x : r.E X, f x = (a x : C.El)}, ?_⟩,
    ⟨(r.ob X).zero (r.ob Y), ⟨rfl,rfl⟩, fun _ => rfl⟩⟩, ?_⟩
  · rintro a b ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨f+g, ⟨hf.src,hf.tgt⟩, fun x => ?_⟩
    rw [add_apply (hf.par hg), ef, eg]
    rfl
  · rintro a ⟨f,hf,e⟩
    refine ⟨-f, hf.neg, fun x => ?_⟩
    rw [neg_apply, e]
    rfl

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
  wire_id X := ⟨(r.ob X).id, ⟨rfl,rfl⟩, fun x => id_apply x.2⟩
  wire_comp := by
    rintro _ _ _ _ _ ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨f.comp g, hf.comp hg, fun x => ?_⟩
    rw [comp_apply, eg, ef]
    rfl
  wire_fst X Y :=
    ⟨Arr.comp ((r.ob X).fst (r.ob Y)) (r.split X Y), ⟨r.src_split X Y,rfl⟩, fun _ => rfl⟩
  wire_snd X Y :=
    ⟨Arr.comp ((r.ob X).snd (r.ob Y)) (r.split X Y), ⟨r.src_split X Y,rfl⟩, fun _ => rfl⟩
  wire_inl X Y :=
    ⟨(r.split X Y).inv.comp ((r.ob X).inl (r.ob Y)), ⟨rfl,(tgt_inv _).trans (r.src_split X Y)⟩, fun x => by
      change _ = (r.split X Y).inv ((r.ob X).zip (r.ob Y) x 0)
      rw [comp_apply, zip_zero_right]⟩
  wire_inr X Y :=
    ⟨(r.split X Y).inv.comp ((r.ob X).inr (r.ob Y)), ⟨rfl,(tgt_inv _).trans (r.src_split X Y)⟩, fun y => by
      change _ = (r.split X Y).inv ((r.ob X).zip (r.ob Y) 0 y)
      rw [comp_apply, zip_zero_left]⟩
  good_top _ := ⟨_,le_rfl, fun x => ⟨fun _ => x.2, fun _ => trivial⟩⟩
  good_bot _ := ⟨⊥,bot_le, fun x => by
    rw [AddSubgroup.mem_bot, Cut.mem_bot, Subtype.ext_iff]
    rfl⟩
  good_inf := by
    rintro X P Q ⟨U,hu,e⟩ ⟨V,_,e'⟩
    exact ⟨U ⊓ V, inf_le_left.trans hu, fun x => and_congr (e x) (e' x)⟩
  good_map := by
    rintro X Y a P ⟨f,hf,ef⟩ ⟨U,hu,e⟩
    refine ⟨f.map U, by rw [← hf.tgt]; exact map_le_full .., fun y => ?_⟩
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,(e x).mp hx,ef x⟩
    · rintro ⟨x,hx,eq⟩
      exact ⟨⟨x, hu hx⟩, (e _).mpr hx, Subtype.ext ((ef _).symm.trans eq)⟩
  good_comap := by
    rintro X Y a Q ⟨f,hf,ef⟩ ⟨V,_,e⟩
    refine ⟨f.comap V, by rw [← hf.src]; exact comap_le_full .., fun x => ?_⟩
    rw [Arr.mem_comap, ef, hf.src, and_iff_right (show (x : C.El) ∈ (r.ob X).full from x.2)]
    exact e _

def sheet : Sheet := r.raw.sheet

def obj (X : O) : r.sheet.Ob := X
def lab (X : r.sheet.Ob) : O := X

@[simp] theorem obj_lab (X : r.sheet.Ob) : r.obj (r.lab X) = X := rfl
@[simp] theorem lab_obj (X : O) : r.lab (r.obj X) = X := rfl
theorem obj_zero : r.obj r.zero = 0 := rfl
theorem obj_plus (X Y) : r.obj (r.plus X Y) = (r.obj X).plus (r.obj Y) := rfl
theorem lab_zero : r.lab 0 = r.zero := rfl
theorem lab_plus (X Y) : r.lab (X.plus Y) = r.plus (r.lab X) (r.lab Y) := rfl

def el (X : O) : r.sheet.El →+ C.El :=
  (r.ob X).full.sg.subtype.comp (r.raw.eval X)

theorem el_single (X : O) (x : r.E X) :
    r.el X (r.raw.single X x) = x :=
  congrArg Subtype.val (r.raw.eval_single ..)

theorem mem_of_eval (X : O) (U : r.sheet.Cut) {x : r.sheet.El}
    (hx : x ∈ (r.obj X).full) :
    r.raw.eval X x ∈ r.raw.piece X U ↔ x ∈ U := by
  apply (r.raw.mem_piece X U (r.raw.eval X x)).trans
  exact iff_of_eq (congrArg (fun y => y ∈ U) (r.raw.single_eval_of_mem (A := X) hx))


theorem adm_el (X : O) {U : r.sheet.Cut} (hu : U ≤ (r.obj X).full) :
    C.adm (U.sg.map (r.el X)) := by
  obtain ⟨V,hV,e⟩ := r.raw.piece_good X U
  suffices U.sg.map (r.el X) = V.sg by rw [this]; exact V.adm
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (e _).mp ((r.mem_of_eval X U (hu hx)).mpr hx)
  · intro hy
    let z : r.E X := ⟨y,hV hy⟩
    exact ⟨r.raw.single X z, (r.raw.mem_piece X U z).mp ((e z).mpr hy), r.el_single ..⟩

theorem exists_cut (X : O) (V : C.Cut) (hv : V ≤ (r.ob X).full) :
    ∃ U : r.sheet.Cut, U ≤ (r.obj X).full ∧
      ∀ x ∈ (r.obj X).full, x ∈ U ↔ r.el X x ∈ V := by
  let P := V.sg.comap (r.ob X).full.sg.subtype
  have h : r.raw.good (A := X) P := ⟨V,hv,fun _ => Iff.rfl⟩
  refine ⟨r.raw.cut P h, r.raw.cut_le h, fun x hx => ?_⟩
  exact (r.mem_of_eval X _ hx).symm.trans (by rw [r.raw.piece_cut]; rfl)

theorem el_zip (X Y : O) (x y : r.sheet.El) :
    r.split X Y (r.el (r.plus X Y) ((r.obj X).zip (r.obj Y) x y)) =
      (r.ob X).zip (r.ob Y) (r.el X x) (r.el Y y) := by
  have h : (r.obj X).zip (r.obj Y) x y =
      r.raw.single (r.plus X Y) (r.pair X Y (r.raw.eval X x, r.raw.eval Y y)) :=
    r.raw.obj_zip X Y x y
  rw [h, r.el_single]
  exact (r.iso_split X Y).apply_inv_apply (y := (r.ob X).zip (r.ob Y) ..) (by rw [r.tgt_split]; exact zip_mem ..)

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
    ⟨r.raw.single X ⟨y,hy⟩, r.raw.single_mem .., r.el_single ..⟩
  adm hu := r.adm_el _ hu
  on_split := r.on_split
  iso_split := r.iso_split
  zip _ _ := r.el_zip ..

def F : r.sheet.Map C := r.copy.F

instance : r.F.Total := inferInstanceAs r.copy.F.Total
instance : r.F.PP := inferInstanceAs r.copy.F.PP
instance : r.F.Embeds := r.copy.embeds r.exists_cut

theorem F_ob (X : r.sheet.Ob) : r.F.ob X = r.ob (r.lab X) := rfl
theorem F_ob_obj (X : O) : r.F.ob (r.obj X) = r.ob X := rfl

theorem F_fst (X Y : r.sheet.Ob) :
    r.F.arr (X.fst Y) =
      Arr.comp ((r.F.ob X).fst (r.F.ob Y)) (r.split (r.lab X) (r.lab Y)) :=
  r.copy.F_fst ..

theorem F_snd (X Y : r.sheet.Ob) :
    r.F.arr (X.snd Y) =
      Arr.comp ((r.F.ob X).snd (r.F.ob Y)) (r.split (r.lab X) (r.lab Y)) :=
  r.copy.F_snd ..

theorem isEquiv
    (h : ∀ Y : C.Ob, ∃ (X : O) (f : C.Arr), (Arr.On f (r.ob X) Y) ∧ f.Iso) :
    r.F.IsEquiv where
  ess_surj Y := by
    obtain ⟨X,f,hf,hi⟩ := h Y
    exact ⟨⟨r.obj X, Y, trivial, f, hf, hi⟩, rfl⟩

theorem isEquiv_of_surjective (h : Function.Surjective r.ob) :
    r.F.IsEquiv := by
  apply r.isEquiv
  intro Y
  obtain ⟨X,rfl⟩ := h Y
  exact ⟨X,(r.ob X).id, ⟨rfl,rfl⟩, iso_id _⟩

theorem strictAdd (h₀ : r.ob r.zero = 0)
    (hs : ∀ X Y, r.split X Y = ((r.ob X).plus (r.ob Y)).id) :
    r.F.StrictAdd :=
  r.copy.strictAdd h₀ hs

end Relabel
end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Arr Ob

variable {C D : Sheet} (F : C.Map D)

structure SubData where
  sub : C.Ob → D.Cut → C.Ob
  incl : C.Ob → D.Cut → D.Arr
  on_incl {X U} : U ≤ (F.ob X).full → Arr.On (incl X U) (F.ob (sub X U)) (F.ob X)
  mono_incl {X U} : U ≤ (F.ob X).full → (incl X U).Mono
  im_incl {X U} : U ≤ (F.ob X).full → (incl X U).im = U

structure QuotData where
  quot : C.Ob → D.Cut → C.Ob
  proj : C.Ob → D.Cut → D.Arr
  on_proj {X U} : U ≤ (F.ob X).full → Arr.On (proj X U) (F.ob X) (F.ob (quot X U))
  epi_proj {X U} : U ≤ (F.ob X).full → (proj X U).Epi
  ker_proj {X U} : U ≤ (F.ob X).full → (proj X U).ker = U

def SubData.ofStrict [D.Reg] (s : C.Ob → D.Cut → C.Ob)
    (h : ∀ X U, U ≤ (F.ob X).full → F.ob (s X U) = (F.ob X).sub U) :
    F.SubData where
  sub := s
  incl X U := (F.ob X).incl U
  on_incl hu := (h _ _ hu).symm ▸ incl_on ..
  mono_incl _ := Ob.mono_incl ..
  im_incl hu := Ob.im_incl hu

def QuotData.ofStrict [D.Coker] (q : C.Ob → D.Cut → C.Ob)
    (h : ∀ X U, U ≤ (F.ob X).full → F.ob (q X U) = (F.ob X).quot U) :
    F.QuotData where
  quot := q
  proj X U := (F.ob X).proj U
  on_proj hu := (h _ _ hu).symm ▸ proj_on ..
  epi_proj _ := Ob.epi_proj ..
  ker_proj hu := Ob.ker_proj hu

theorem exists_normal_subData [D.Reg] [F.EssSurj] :
    ∃ d : F.SubData, ∀ X, d.sub X (F.ob X).full = X ∧
      d.incl X (F.ob X).full = (F.ob X).id := by
  have h (X : C.Ob) (U : D.Cut) : ∃ Y i,
      (U ≤ (F.ob X).full →
        (Arr.On i (F.ob Y) (F.ob X)) ∧ i.Mono ∧ i.im = U) ∧
      (U = (F.ob X).full → Y = X ∧ i = (F.ob X).id) := by

    by_cases e : U = (F.ob X).full
    · subst U
      exact ⟨X, (F.ob X).id, fun _ => ⟨⟨rfl,rfl⟩, mono_id _, im_id _⟩, fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨l,hl⟩ := EssSurj.ess_surj (F := F) ((F.ob X).sub U)
    have hi := l.iso_on
    have hh := l.isIso
    have m : l.iso.tgt = ((F.ob X).incl U).src := hi.tgt.trans hl
    refine ⟨l.src, ((F.ob X).incl U).comp l.iso, fun hu => ⟨⟨hi.src, tgt_incl ..⟩, (mono_incl ..).comp hh.mono m,
      (hh.epi.im_comp m).trans (im_incl hu)⟩, fun e' => (e e').elim⟩
  choose s i h using h
  exact ⟨⟨s,i, fun hu => ((h _ _).1 hu).1, fun hu => ((h _ _).1 hu).2.1,
    fun hu => ((h _ _).1 hu).2.2⟩, fun X => (h X _).2 rfl⟩

theorem exists_normal_quotData [D.Coker] [F.EssSurj] :
    ∃ d : F.QuotData, ∀ X, d.quot X ⊥ = X ∧ d.proj X ⊥ = (F.ob X).id := by
  have h (X : C.Ob) (U : D.Cut) : ∃ Y i,
      (U ≤ (F.ob X).full →
        (Arr.On i (F.ob X) (F.ob Y)) ∧ i.Epi ∧ i.ker = U) ∧
      (U = ⊥ → Y = X ∧ i = (F.ob X).id) := by
    by_cases e : U = ⊥
    · subst U
      exact ⟨X, (F.ob X).id, fun _ => ⟨⟨rfl,rfl⟩, epi_id _, ker_id _⟩, fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨l,hl⟩ := EssSurj.ess_surj (F := F) ((F.ob X).quot U)
    have hi := l.iso_on
    have hh := l.isIso
    have m : ((F.ob X).proj U).tgt = l.iso.inv.src := (hi.tgt.trans hl).symm.trans (src_inv _).symm
    refine ⟨l.src, l.iso.inv.comp ((F.ob X).proj U), fun hu => ⟨⟨src_proj .., (tgt_inv _).trans hi.src⟩,
      hh.inv.epi.comp (epi_proj ..) m,
      (hh.inv.mono.ker_comp m).trans (ker_proj hu)⟩, fun e' => (e e').elim⟩
  choose s i h using h
  exact ⟨⟨s,i, fun hu => ((h _ _).1 hu).1, fun hu => ((h _ _).1 hu).2.1,
    fun hu => ((h _ _).1 hu).2.2⟩, fun X => (h X _).2 rfl⟩

section Aux
-- Small private facts here to keep imports light.
variable [F.PP] [F.Total]

private theorem leFull {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    F.cut U ≤ (F.ob X).full := by
  change PP.cut (F := F) U ≤ _
  rw [← PP.full X (F.dom_all _), ← sup_eq_right, ← PP.sup, sup_of_le_right hu]

private theorem injCut [F.Reflects] {X : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ X.full) (e : F.cut U = F.cut V) : U = V :=
  le_antisymm (Reflects.le_of (F.dom_all _) hu hv e.le)
    (Reflects.le_of (F.dom_all _) hv hu e.ge)

private theorem imCut (f : C.Arr) : F.cut f.im = (F.arr f).im := by
  unfold cut Arr.im
  rw [PP.map f _ (F.dom_all _) (F.dom_all _) le_rfl, PP.full _ (F.dom_all _), F.src_arr]

private theorem kerCut (f : C.Arr) : F.cut f.ker = (F.arr f).ker := by
  unfold cut Arr.ker
  rw [PP.comap f _ (F.dom_all _) (F.dom_all _) bot_le, PP.bot]

end Aux

variable {F} [F.PP] [F.Total] [F.Reflects] [F.Full]

namespace SubData

variable (d : F.SubData)

theorem exists_incl {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    ∃ f : C.Arr, (Arr.On f (d.sub X (F.cut U)) X) ∧ F.arr f = d.incl X (F.cut U) ∧
      f.Mono ∧ f.im = U := by
  have hv := leFull F hu
  obtain ⟨f,hf,e⟩ := Full.surj _ _ (F.dom_all _) (F.dom_all _) _ (d.on_incl hv)
  refine ⟨f,hf,e,injCut F (f.ker_le_full) bot_le ?_,injCut F (by rw [← hf.tgt]; exact f.im_le_full) hu ?_⟩
  · rw [kerCut, e, (d.mono_incl hv).ker]
    exact PP.bot.symm
  · rw [imCut, e, d.im_incl hv]

abbrev reg : C.Reg where
  incl _ _ hu := (d.exists_incl hu).choose
  incl_tgt _ _ hu := (d.exists_incl hu).choose_spec.1.tgt
  incl_mono _ _ hu := (d.exists_incl hu).choose_spec.2.2.1
  incl_im _ _ hu := (d.exists_incl hu).choose_spec.2.2.2

theorem sub_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.reg; X.sub U = d.sub X (F.cut U) :=
  ((d.exists_incl inf_le_right).choose_spec.1.src).trans
    (congrArg (fun W => d.sub X (F.cut W)) (inf_of_le_left hu))

theorem incl_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.reg; F.arr (X.incl U) = d.incl X (F.cut U) :=
  ((d.exists_incl inf_le_right).choose_spec.2.1).trans
    (congrArg (fun W => d.incl X (F.cut W)) (inf_of_le_left hu))

theorem strictSub [D.Reg]
    (h : ∀ X V, V ≤ (F.ob X).full → d.incl X V = (F.ob X).incl V) :
    letI := d.reg; F.StrictSub := by
  let := d.reg
  exact ⟨fun _ _ _ _ hu => (d.incl_eq hu).trans (h _ _ (leFull F hu))⟩

theorem incl_full [F.Faithful] (X : C.Ob)
    (h : d.sub X (F.ob X).full = X) (g : d.incl X (F.ob X).full = (F.ob X).id) :
    letI := d.reg; X.incl X.full = X.id := by
  let := d.reg
  have he : F.cut X.full = (F.ob X).full := PP.full _ (F.dom_all _)
  have s : X.sub X.full = X := by rw [d.sub_eq le_rfl, he, h]
  exact Faithful.inj ⟨s,tgt_incl ..⟩ (F.dom_all _) (F.dom_all _)
    (by rw [d.incl_eq le_rfl, he, g, F.arr_id (F.dom_all _)])

end SubData

namespace QuotData

variable (d : F.QuotData)

theorem exists_proj {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    ∃ f : C.Arr, (Arr.On f X (d.quot X (F.cut U))) ∧ F.arr f = d.proj X (F.cut U) ∧
      f.Epi ∧ f.ker = U := by
  have hv := leFull F hu
  obtain ⟨f,hf,e⟩ := Full.surj _ _ (F.dom_all _) (F.dom_all _) _ (d.on_proj hv)
  refine ⟨f,hf,e,injCut F (f.im_le_full) le_rfl ?_,injCut F (by rw [← hf.src]; exact f.ker_le_full) hu ?_⟩
  · have epi : (F.arr f).Epi := e.symm ▸ d.epi_proj hv
    rw [imCut, epi.im, F.tgt_arr]
    exact (PP.full _ (F.dom_all _)).symm
  · rw [kerCut, e, d.ker_proj hv]

abbrev coker : C.Coker where
  proj _ _ hu := (d.exists_proj hu).choose
  proj_src _ _ hu := (d.exists_proj hu).choose_spec.1.src
  proj_epi _ _ hu := (d.exists_proj hu).choose_spec.2.2.1
  proj_ker _ _ hu := (d.exists_proj hu).choose_spec.2.2.2

theorem quot_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.coker; X.quot U = d.quot X (F.cut U) :=
  ((d.exists_proj inf_le_right).choose_spec.1.tgt).trans
    (congrArg (fun W => d.quot X (F.cut W)) (inf_of_le_left hu))

theorem proj_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.coker; F.arr (X.proj U) = d.proj X (F.cut U) :=
  ((d.exists_proj inf_le_right).choose_spec.2.1).trans
    (congrArg (fun W => d.proj X (F.cut W)) (inf_of_le_left hu))

theorem strictQuot [D.Coker]
    (h : ∀ X V, V ≤ (F.ob X).full → d.proj X V = (F.ob X).proj V) :
    letI := d.coker; F.StrictQuot := by
  let := d.coker
  exact ⟨fun _ _ _ _ hu => (d.proj_eq hu).trans (h _ _ (leFull F hu))⟩

theorem proj_bot [F.Faithful] (X : C.Ob)
    (h : d.quot X ⊥ = X) (g : d.proj X ⊥ = (F.ob X).id) :
    letI := d.coker; X.proj ⊥ = X.id := by
  let := d.coker
  have he : F.cut ⊥ = ⊥ := PP.bot
  have s : X.quot ⊥ = X := by rw [d.quot_eq bot_le, he, h]
  exact Faithful.inj ⟨src_proj ..,s⟩ (F.dom_all _) (F.dom_all _)
    (by rw [d.proj_eq bot_le, he, g, F.arr_id (F.dom_all _)])

end QuotData

end Conjectures.Bsd.SeedC03.Sheet.Map

namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr
variable {C D : Sheet} [Monoid C.Ob] [D.Tensor]

namespace Splits
variable {F : C.Map D} (s : Splits F.Dom F.ob)

/-- Hypothesis for lifting in the non-full case. -/
class Liftable : Prop where
  mul (f g : C.Arr) :
    ∃ h, (Arr.On h (f.src * g.src) (f.tgt * g.tgt)) ∧
      F.arr h =
        (s.split f.tgt g.tgt).inv.comp (Arr.comp (F.arr f * F.arr g) (s.split f.src g.src))
  swap (X Y : C.Ob) :
    ∃ h, (Arr.On h (X * Y) (Y * X)) ∧
      F.arr h =
        (s.split Y X).inv.comp (Arr.comp ((F.ob X).swap (F.ob Y)) (s.split X Y))

instance [F.Total] [F.Full] : s.Liftable where
  mul f g := F.arr_surjT ⟨(s.split_on ..).src, (tgt_inv _).trans (s.split_on ..).src⟩
  swap X Y := F.arr_surjT ⟨(s.split_on ..).src, (tgt_inv _).trans (s.split_on ..).src⟩

def mulArr (f g : C.Arr) : C.Arr :=
  F.liftArr (f.src * g.src) (f.tgt * g.tgt)
    ((s.split f.tgt g.tgt).inv.comp (Arr.comp (F.arr f * F.arr g) (s.split f.src g.src)))

def swapArr (X Y : C.Ob) : C.Arr :=
  F.liftArr (X * Y) (Y * X)
    ((s.split Y X).inv.comp (Arr.comp ((F.ob X).swap (F.ob Y)) (s.split X Y)))

theorem src_mulArr (f g : C.Arr) : (s.mulArr f g).src = f.src * g.src :=
  F.src_liftArr ..
theorem tgt_mulArr (f g : C.Arr) : (s.mulArr f g).tgt = f.tgt * g.tgt :=
  F.tgt_liftArr ..
theorem src_swapArr (X Y : C.Ob) : (s.swapArr X Y).src = X * Y :=
  F.src_liftArr ..
theorem tgt_swapArr (X Y : C.Ob) : (s.swapArr X Y).tgt = Y * X :=
  F.tgt_liftArr ..

variable [F.Total] [s.Liftable]

theorem natural_mulArr (f g : C.Arr) :
    Arr.comp (F.arr f * F.arr g) (s.split f.src g.src) = (s.split f.tgt g.tgt).comp (F.arr (s.mulArr f g)) := by
  rw [mulArr, F.arr_liftArr_of_exists (Liftable.mul (s := s) f g),
    ← comp_assoc, (s.split_iso _ _ (F.dom_all _) (F.dom_all _)).comp_inv]
  symm
  exact id_comp (by rw [tgt_comp, Arr.tgt_mul, F.tgt_arr,F.tgt_arr, (s.split_on ..).tgt])

theorem natural_swapArr (X Y : C.Ob) :
    Arr.comp ((F.ob X).swap (F.ob Y)) (s.split X Y) = (s.split Y X).comp (F.arr (s.swapArr X Y)) := by
  rw [swapArr, F.arr_liftArr_of_exists (Liftable.swap (s := s) X Y),
    ← comp_assoc, (s.split_iso _ _ (F.dom_all _) (F.dom_all _)).comp_inv]
  symm
  exact id_comp (by rw [tgt_comp, tgt_swap, (s.split_on ..).tgt])

theorem arr_mulArr (l m n p : F.Link) {f g : C.Arr}
    (hf : Arr.On f l.src n.src) (hg : Arr.On g m.src p.src) :
    (s.mul l m).arr (s.mul n p) (s.mulArr f g) = l.arr n f * m.arr p g := by
  rw [s.arr_mul_iff l m n p hf hg ⟨by rw [s.src_mulArr,hf.src,hg.src],by rw [s.tgt_mulArr,hf.tgt,hg.tgt]⟩, ← hf.src, ← hf.tgt, ← hg.src, ← hg.tgt, natural_mulArr]

theorem arr_swapArr (l m : F.Link) {X Y} (h : X = l.src) (k : Y = m.src) :
    (s.mul l m).arr (s.mul m l) (s.swapArr X Y) = l.tgt.swap m.tgt := by
  rw [h, k, s.arr_swap_iff l m ⟨s.src_swapArr ..,s.tgt_swapArr ..⟩, natural_swapArr]

variable [F.Faithful]

theorem mulArr_assoc (f g h : C.Arr) :
    s.mulArr (s.mulArr f g) h = s.mulArr f (s.mulArr g h) := by
  focus (rewrite [← Link.arr_inj
    (s.mul (s.mul (F.link f.src) (F.link g.src)) (F.link h.src))
    (s.mul (s.mul (F.link f.tgt) (F.link g.tgt)) (F.link h.tgt)),
    arr_mulArr, arr_mulArr, s.mul_assoc, s.mul_assoc, arr_mulArr, arr_mulArr, Semigroup.mul_assoc]; all_goals
      first | rfl | assumption | exact ⟨rfl,rfl⟩ |
        (simp_all [Arr.on_iff, Arr.par_iff, src_mulArr,tgt_mulArr,src_swapArr,tgt_swapArr,Semigroup.mul_assoc]; done))

abbrev liftTensor : C.Tensor where
  arrMonoid := {
    mul := s.mulArr
    one := (1 : C.Ob).id
    mul_assoc := s.mulArr_assoc
    one_mul f := by
      change s.mulArr (1 : C.Ob).id f = f
      focus (rewrite [← Link.arr_inj (s.mul s.one (F.link f.src)) (s.mul s.one (F.link f.tgt)),
        arr_mulArr, Link.arr_id_of, tgt_one, id_one, Monoid.one_mul, s.one_mul, s.one_mul]; all_goals
      first | rfl | assumption | exact ⟨rfl,rfl⟩ |
        (simp_all [Arr.on_iff, Arr.par_iff, src_mulArr,tgt_mulArr,src_swapArr,tgt_swapArr,Semigroup.mul_assoc]; done))
    mul_one f := by
      change s.mulArr f (1 : C.Ob).id = f
      focus (rewrite [← Link.arr_inj (s.mul (F.link f.src) s.one) (s.mul (F.link f.tgt) s.one),
        arr_mulArr, Link.arr_id_of, tgt_one, id_one, Monoid.mul_one, s.mul_one, s.mul_one]; all_goals
      first | rfl | assumption | exact ⟨rfl,rfl⟩ |
        (simp_all [Arr.on_iff, Arr.par_iff, src_mulArr,tgt_mulArr,src_swapArr,tgt_swapArr,Semigroup.mul_assoc]; done))
  }
  braid := s.swapArr
  src_mul := s.src_mulArr
  tgt_mul := s.tgt_mulArr
  id_mul X Y := by
    change _ = s.mulArr X.id Y.id
    focus (rewrite [← Link.arr_inj (s.mul (F.link X) (F.link Y)) (s.mul (F.link X) (F.link Y)),
      Link.arr_id_of, arr_mulArr, Link.arr_id_of, Link.arr_id_of, tgt_mul, id_mul]; all_goals
      first | rfl | assumption | exact ⟨rfl,rfl⟩ |
        (simp_all [Arr.on_iff, Arr.par_iff, src_mulArr,tgt_mulArr,src_swapArr,tgt_swapArr,Semigroup.mul_assoc]; done))
  comp_mul_comp {f g h k} e e₁ := by
    change s.mulArr (f.comp g) (h.comp k) = (s.mulArr f h).comp (s.mulArr g k)
    focus (rewrite [← Link.arr_inj (s.mul (F.link g.src) (F.link k.src))
      (s.mul (F.link f.tgt) (F.link h.tgt)),
      Link.arr_comp _ (s.mul (F.link f.src) (F.link h.src)),
      arr_mulArr, arr_mulArr, arr_mulArr, Link.arr_comp _ (F.link f.src),
      Link.arr_comp _ (F.link h.src), comp_mul_comp]; all_goals
      first | rfl | assumption | exact ⟨rfl,rfl⟩ |
        (simp_all [Arr.on_iff, Arr.par_iff, src_mulArr,tgt_mulArr,src_swapArr,tgt_swapArr,Semigroup.mul_assoc]; done))
  id_one := rfl
  addMul {f g} e h := by
    change s.mulArr (f + g) h = s.mulArr f h + s.mulArr g h
    focus (rewrite [← Link.arr_inj (s.mul (F.link g.src) (F.link h.src))
      (s.mul (F.link g.tgt) (F.link h.tgt)),
      Link.arr_add, arr_mulArr, arr_mulArr, arr_mulArr, Link.arr_add, add_mul_arr]; all_goals
      first | rfl | assumption | exact ⟨rfl,rfl⟩ |
        (simp_all [Arr.on_iff, Arr.par_iff, src_mulArr,tgt_mulArr,src_swapArr,tgt_swapArr,Semigroup.mul_assoc]; done))
  braid_on _ _ := ⟨s.src_swapArr ..,s.tgt_swapArr ..⟩
  braid_braid X Y := by
    focus (rewrite [← Link.arr_inj (s.mul (F.link Y) (F.link X)) (s.mul (F.link Y) (F.link X)),
      Link.arr_comp _ (s.mul (F.link X) (F.link Y)),
      arr_swapArr, arr_swapArr, Link.arr_id_of, swap_swap, tgt_mul]; all_goals
      first | rfl | assumption | exact ⟨rfl,rfl⟩ |
        (simp_all [Arr.on_iff, Arr.par_iff, src_mulArr,tgt_mulArr,src_swapArr,tgt_swapArr,Semigroup.mul_assoc]; done))
  braid_nat f g := by
    change (s.swapArr f.tgt g.tgt).comp (s.mulArr f g) = (s.mulArr g f).comp (s.swapArr f.src g.src)
    focus (rewrite [← Link.arr_inj (s.mul (F.link f.src) (F.link g.src))
      (s.mul (F.link g.tgt) (F.link f.tgt)),
      Link.arr_comp _ (s.mul (F.link f.tgt) (F.link g.tgt)),
      Link.arr_comp _ (s.mul (F.link g.src) (F.link f.src)),
      arr_swapArr, arr_swapArr, arr_mulArr, arr_mulArr,
      swap_nat_of_tgt, Link.src_arr, Link.src_arr]; all_goals
      first | rfl | assumption | exact ⟨rfl,rfl⟩ |
        (simp_all [Arr.on_iff, Arr.par_iff, src_mulArr,tgt_mulArr,src_swapArr,tgt_swapArr,Semigroup.mul_assoc]; done))
  braid_mul X Y Z := by
    change _ = (s.mulArr (s.swapArr X Z) Y.id).comp (s.mulArr X.id (s.swapArr Y Z))
    focus (rewrite [← Link.arr_inj (s.mul (s.mul (F.link X) (F.link Y)) (F.link Z))
      (s.mul (F.link Z) (s.mul (F.link X) (F.link Y))),
      arr_swapArr, tgt_mul,
      ← s.mul_assoc,
      Link.arr_comp _ (s.mul (s.mul (F.link X) (F.link Z)) (F.link Y)),
      arr_mulArr, s.mul_assoc, s.mul_assoc, arr_mulArr, arr_swapArr, arr_swapArr,
      Link.arr_id_of, Link.arr_id_of, swap_mul_left]; all_goals
      first | rfl | assumption | exact ⟨rfl,rfl⟩ |
        (simp_all [Arr.on_iff, Arr.par_iff, src_mulArr,tgt_mulArr,src_swapArr,tgt_swapArr,Semigroup.mul_assoc]; done))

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
  unit_on := ⟨Arr.src_one.trans one.symm,Arr.tgt_one⟩
  split_on _ _ := ⟨(mul ..).symm,rfl⟩
  unit_iso := Arr.iso_one
  split_iso _ _ _ _ := iso_id _
  split_one_mul _ _ := by simp [one]; exact comp_id (src_id _)
  split_mul_one _ _ := by simp [one]; exact comp_id (src_id _)
  split_assoc _ _ _ _ _ _ := by simp [mul, ← id_mul, mul_assoc]

end
end Conjectures.Bsd.SeedC03.Sheet.Map

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

structure Keep (D : Sheet) where
  obj : D.Ob
  zero : obj.full = ⊥ → obj = 0

namespace Keep

theorem ext {D : Sheet} {a b : Keep D} (h : a.obj = b.obj) : a = b := by
  cases a
  cases b
  cases h
  rfl

variable {D : Sheet} (X Y : D.Ob) (a : Keep D)

instance : Zero (Keep D) := ⟨⟨0, fun _ => rfl⟩⟩

open Classical in
def q : Keep D := if h : X.full = ⊥ then 0 else ⟨X, fun e => (h e).elim⟩

theorem q_zero (h : X.full = ⊥) : q X = 0 := dite_eq_left h
theorem q_ne (h : X.full ≠ ⊥) : (q X).obj = X := by rw [q, dite_eq_right h]

theorem q_obj : q a.obj = a := by
  by_cases h : a.obj.full = ⊥
  · rw [q_zero _ h]; exact ext (a.zero h).symm
  · exact ext (q_ne _ h)

open Classical in
def π : D.Arr :=
  if (q X).obj = X then X.id else (q X).obj.zero X

theorem π_id (h : (q X).obj = X) : π X = X.id := ite_eq_left h

theorem π_obj : π a.obj = a.obj.id := π_id _ (by rw [q_obj])

theorem src_π : (π X).src = (q X).obj := by
  rw [π]; split
  · simp_all [Ob.src_id, Ob.tgt_id]
  · simp [Ob.src_zero, Ob.tgt_zero]
theorem tgt_π : (π X).tgt = X := by
  rw [π]; split
  · simp_all [Ob.src_id, Ob.tgt_id]
  · simp [Ob.src_zero, Ob.tgt_zero]

theorem iso_π : (π X).Iso := by
  by_cases h : X.full = ⊥
  · constructor
    · exact le_bot_iff.mp ((π X).ker_le_full.trans
        (by rw [src_π, q_zero _ h]; exact full_zero.le))
    · exact le_antisymm (π X).im_le_full (by rw [tgt_π, h]; exact bot_le)
  · rw [π_id _ (q_ne _ h)]; exact Ob.iso_id X

theorem eq_π {f : D.Arr} (h : X.full = ⊥) (t : f.Par (π X)) : f = π X := by
  apply Arr.ext t.src t.tgt
  intro x
  have hf := f.apply_mem x
  have hg := (π X).apply_mem x
  rw [t.tgt] at hf
  rw [tgt_π, h, Cut.mem_bot] at hf hg
  exact hf.trans hg.symm

variable [D.Tensor]

theorem q_left : q ((q X).obj * Y) = q (X * Y) := by
  by_cases h : X.full = ⊥
  · rw [q_zero _ h, q_zero _ (full_mul_of_bot_left h Y)]
    exact q_zero _ (full_mul_of_bot_left full_zero _)
  · rw [q_ne _ h]

theorem q_right : q (X * (q Y).obj) = q (X * Y) := by
  by_cases h : Y.full = ⊥
  · rw [q_zero _ h, q_zero _ (full_mul_of_bot_right X h)]
    exact q_zero _ (full_mul_of_bot_right _ full_zero)
  · rw [q_ne _ h]

instance : Monoid (Keep D) where
  one := q 1
  mul a b := q (a.obj * b.obj)
  one_mul a := (q_left 1 a.obj).trans (by rw [one_mul, q_obj])
  mul_one a := (q_right a.obj 1).trans (by rw [mul_one, q_obj])
  mul_assoc a b c := by
    refine (q_left (a.obj * b.obj) c.obj).trans ?_
    rw [mul_assoc, ← q_right]
    rfl

theorem q_mul : q (X * Y) = q X * q Y :=
  ((q_left ..).trans (q_right ..)).symm


theorem π_left : (π X * Y.id).comp (π ((q X).obj * Y)) = π (X * Y) := by
  by_cases h : X.full = ⊥
  · apply eq_π _ (full_mul_of_bot_left h Y)
    exact ⟨by rw [src_comp, src_π, src_π, q_left], by rw [tgt_comp, tgt_mul, tgt_π, tgt_id, tgt_π]⟩
  · rw [π_id _ (q_ne _ h), q_ne _ h, ← id_mul, id_comp (tgt_π _)]

theorem π_right : (X.id * π Y).comp (π (X * (q Y).obj)) = π (X * Y) := by
  by_cases h : Y.full = ⊥
  · apply eq_π _ (full_mul_of_bot_right X h)
    exact ⟨by rw [src_comp, src_π, src_π, q_right], by rw [tgt_comp, tgt_mul, tgt_id, tgt_π, tgt_π]⟩
  · rw [π_id _ (q_ne _ h), q_ne _ h, ← id_mul, id_comp (tgt_π _)]

theorem π_mul : (π X * π Y).comp (π ((q X).obj * (q Y).obj)) = π (X * Y) := by
  rw [← π_left X Y, ← π_right (q X).obj Y, ← comp_assoc,
    ← comp_mul_comp (src_π X).symm (tgt_π Y), comp_id (src_π X), id_comp (tgt_π Y)]

def splits : Map.Splits (fun _ => True) (obj (D := D)) where
  dom_one := trivial
  dom_mul _ _ := trivial
  unit := π 1
  split a b := π (a.obj * b.obj)
  unit_on := ⟨src_π _, tgt_π _⟩
  split_on _ _ := ⟨src_π _, tgt_π _⟩
  unit_iso := iso_π _
  split_iso _ _ _ _ := iso_π _
  split_one_mul a _ := (π_left 1 a.obj).trans (by rw [one_mul, π_obj])
  split_mul_one a _ := (π_right a.obj 1).trans (by rw [mul_one, π_obj])
  split_assoc a b c _ _ _ := by
    refine (π_left (a.obj * b.obj) c.obj).trans ?_
    rw [mul_assoc, ← π_right]
    rfl

end Keep
end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {D : Sheet} [D.Tensor]
structure TagData {ι : Type 1} [Monoid ι] (obj : ι → D.Ob) (split : ι → ι → D.Arr) where
  tag : ι → ℝ → ι
  enter : ι → ℝ → D.Arr
  enter_on (a r) : Arr.On (enter a r) (obj a) (obj (tag a r))
  enter_iso (a r) : (enter a r).Iso
  comm (a b) {r s} : r ≠ s → tag a r * tag b s = tag b s * tag a r
  swap (a b) {r s} : r ≠ s →
    ((obj (tag a r)).swap (obj (tag b s))).comp (split (tag a r) (tag b s)) = split (tag b s) (tag a r)

namespace Keep
variable (X Y : D.Ob)

theorem swap (h : X.Apart Y) :
    ((q X).obj.swap (q Y).obj).comp (splits.split (q X) (q Y)) =
      splits.split (q Y) (q X) := by
  change Arr.comp _ (π ((q X).obj * (q Y).obj)) = π ((q Y).obj * (q X).obj)
  have hi : (π Y * π X).Iso := (iso_π _).mul (iso_π _)
  apply hi.mono.cancel
  · rw [tgt_comp, tgt_swap, src_mul, src_π, src_π]
  · rw [tgt_π, src_mul, src_π, src_π]
  have hX : Arr.On (π X) (q X).obj X := ⟨src_π _,tgt_π _⟩
  have hY : Arr.On (π Y) (q Y).obj Y := ⟨src_π _,tgt_π _⟩
  rw [← comp_assoc, ← swap_nat_on hX hY, comp_assoc, π_mul, π_mul, h,
    id_comp (tgt_π _), h.commute.eq]

def t [D.Tag] : TagData (obj (D := D)) splits.split where
  tag a r := q (a.obj.tag r)
  enter a r := (π (a.obj.tag r)).inv.comp (a.obj.enter r)
  enter_on a r := ⟨src_enter _ _,by rw [tgt_comp,tgt_inv,src_π]⟩
  enter_iso a r := (iso_π _).inv.comp (iso_enter _ _) (by rw [tgt_enter, src_inv, tgt_π])
  comm a b _ _ h := by
    rw [← q_mul, ← q_mul, (tag_apart a.obj b.obj h).commute.eq]
  swap _ _ _ _ h := swap _ _ (tag_apart _ _ h)

theorem has_labels [D.Tag] :
    ∃ (ι : Type 1) (_ : Monoid ι) (p : ι → D.Ob) (s : Map.Splits (fun _ => True) p)
      (_ : TagData p s.split) (z : ι), (p z).full = ⊥ ∧ (∀ i, (p i).full = ⊥ → i = z) ∧
      ∀ X : D.Ob, ∃ i f, Arr.On f (p i) X ∧ f.Iso :=
  ⟨Keep D, inferInstance, obj, splits, t, 0, full_zero,
    fun i hi => Keep.ext (i.zero hi), fun X => ⟨q X, π X, ⟨src_π _,tgt_π _⟩,iso_π _⟩⟩

end Keep
end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.RadcomC09C10.UPBundle

def source_tag (U : Ultrafilter ℕ) (W : Coh) [W.Core] [UPTheory] :
    (source U W.G).D.Tag :=
  Conjectures.Bsd.SpineP677.C10.Canonical.chosenTag U (fun _ => W.G)

theorem normalized_labels (U : Ultrafilter ℕ) (W : Coh) [W.Core] [UPTheory] :
    let D := (source U W.G).D
    ∃ (ι : Type 1) (_ : Monoid ι) (p : ι → D.Ob) (s : Map.Splits (fun _ => True) p)
      (_ : TagData p s.split) (z : ι), (p z).full = ⊥ ∧ (∀ i, (p i).full = ⊥ → i = z) ∧
      ∀ X : D.Ob, ∃ i f, Arr.On f (p i) X ∧ f.Iso := by
  have : (source U W.G).D.Tag := source_tag U W
  exact Keep.has_labels (D := (source U W.G).D)

end Conjectures.Bsd.RadcomC09C10.UPBundle

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {D : Sheet} [D.Tensor]

namespace Map

variable {C : Sheet} [C.Tensor] (F : C.Map D) [F.Total] [F.PP] [F.Sym] [F.Embeds]
variable (t : TagData F.ob F.split)

abbrev liftTag (t : TagData F.ob F.split) : C.Tag where
  tagged := t.tag
  enter X r := F.liftArr X (t.tag X r) (t.enter X r)
  enter_on X r := ⟨F.src_liftArr .., F.tgt_liftArr ..⟩
  enter_iso X r := by rw [← F.iso_arr_iffT, F.arr_liftArrT (t.enter_on X r)]; exact t.enter_iso X r
  apart X Y {r s} h := by
    have c := t.comm X Y h
    unfold Apart
    apply (F.arr_injT ⟨src_swap ..,(tgt_swap ..).trans c.symm⟩).mp
    have hi : (F.split (t.tag Y s) (t.tag X r)).Iso := F.iso_split (F.dom_all _) (F.dom_all _)
    apply hi.mono.cancel
    · rw [F.tgt_arr,tgt_swap,(F.split_on ..).src]
    · rw [F.tgt_arr,tgt_id,c,(F.split_on ..).src]
    rw [← F.split_swap (F.dom_all _) (F.dom_all _), t.swap X Y h, F.arr_idT, c, comp_id (F.split_on ..).src]

theorem liftTag_enter (X r) : let := F.liftTag t; F.arr (X.enter r) = t.enter X r :=
  F.arr_liftArrT (t.enter_on X r)

end Map

theorem exists_tagged_of_labels [D.Ab]
    {ι : Type 1} [Monoid ι] (obj : ι → D.Ob)
    (s : Map.Splits (fun _ => True) obj)
    (t : TagData obj s.split)
    (ess : ∀ X : D.Ob, ∃ i f, (Arr.On f (obj i) X) ∧ f.Iso)
    (z : ι) (hz : (obj z).full = ⊥) :
    ∃ (C : Sheet) (_ : C.Ab) (_ : C.Tensor) (_ : C.Tag)
      (F : C.Map D) (_ : F.Total) (_ : F.PP) (_ : F.Sym) (_ : F.IsEquiv),
      (∀ i, (obj i).full = ⊥ → i = z) → C.StrictZero := by
  choose idx f hf using ess
  let r : D.Relabel ι := {
    ob := obj, zero := z, full_zero := hz
    plus i j := idx (Ob.plus (obj i) (obj j))
    split i j := f (Ob.plus (obj i) (obj j))
    on_split _ _ := (hf _).1
    iso_split _ _ := (hf _).2
  }
  have he : r.F.IsEquiv := r.isEquiv (fun X => ⟨_, _, hf X⟩)
  obtain ⟨d,hd⟩ := r.F.exists_normal_subData
  obtain ⟨q,hq⟩ := r.F.exists_normal_quotData
  let : r.sheet.Ab := { toReg := d.reg, toCoker := q.coker }
  let : Monoid r.sheet.Ob := inferInstanceAs (Monoid ι)
  let S : Map.Splits r.F.Dom r.F.ob := s
  let := S.liftTensor
  let := S.liftSym

  refine ⟨r.sheet, inferInstance, inferInstance, r.F.liftTag t, r.F,
    inferInstance, inferInstance, inferInstance, he, fun h => ?_⟩
  refine ⟨fun X hX => h X ?_, fun X => d.incl_full X (hd X).1 (hd X).2,
    fun X => q.proj_bot X (hq X).1 (hq X).2⟩
  change (r.F.ob X).full = ⊥
  rw [← r.F.cut_fullT, hX, r.F.cut_bot]

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
open Keep in
theorem exists_tagged_strictZero (D : Sheet) [D.Ab] [D.Tensor] [D.Tag] :
    ∃ (C : Sheet) (_ : C.Ab) (_ : C.Tensor) (_ : C.Tag) (_ : C.StrictZero)
      (F : C.Map D) (_ : F.Total) (_ : F.PP) (_ : F.Sym),
      F.IsEquiv := by
  obtain ⟨C,ca,ct,cg,F,ft,fp,fs,e,h⟩ := D.exists_tagged_of_labels
    obj splits t
    (fun X => ⟨q X, π X, ⟨src_π _, tgt_π _⟩, iso_π _⟩)
    0 full_zero
  exact ⟨C,ca,ct,cg,h (fun i hi => Keep.ext (i.zero hi)),F,ft,fp,fs,e⟩

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Sheet.Shape

variable {C : Sheet} [C.Ab] [C.Tensor] [C.Tag]
variable {ι : Type 1}

structure IsHom (S T : C.Shape) (p : S.Lab → T.Lab) : Prop where
  obj (a) : T.obj (p a) = S.obj a
  one : p 1 = 1
  mul (a b) : p (a*b) = p a * p b
  zero : p S.zero = T.zero
  plus (a b) : p (S.plus a b) = T.plus (p a) (p b)
  tag (a r) : p (S.tag a r) = T.tag (p a) r
  sub (a u) : p (S.sub a u) = T.sub (p a) u
  quot (a u) : p (S.quot a u) = T.quot (p a) u

structure Projective (T : C.Shape) (gen : ι → T.Lab) : Prop where
  lift (S : C.Shape) (p : S.Lab → T.Lab) (l : ι → S.Lab) :
    S.IsHom T p → (∀ i, p (l i) = gen i) →
    ∃ f, T.IsHom S f ∧ (∀ a, p (f a) = a) ∧ ∀ i, f (gen i) = l i

namespace TermModel

inductive Word (C : Sheet) (ι : Type 1)
  | gen : ι → Word C ι
  | one
  | mul : Word C ι → Word C ι → Word C ι
  | zero
  | plus : Word C ι → Word C ι → Word C ι
  | tag : Word C ι → ℝ → Word C ι
  | sub : Word C ι → C.Cut → Word C ι
  | quot : Word C ι → C.Cut → Word C ι

structure Test (g : ι → C.Ob) where
  S : C.Shape
  val : ι → S.Lab
  obj (i) : S.obj (val i) = g i

variable {g : ι → C.Ob} (t : Test g)

def eval : Word C ι → t.S.Lab
  | .gen i => t.val i
  | .one => 1
  | .mul a b => eval a * eval b
  | .zero => t.S.zero
  | .plus a b => t.S.plus (eval a) (eval b)
  | .tag a r => t.S.tag (eval a) r
  | .sub a u => t.S.sub (eval a) u
  | .quot a u => t.S.quot (eval a) u

theorem obj_eval (s : Test g) (a : Word C ι) :
    t.S.obj (eval t a) = s.S.obj (eval s a) := by
  induction a <;> simp [eval, Test.obj, obj_one, obj_mul, obj_zero, obj_plus,
    obj_tag, obj_sub, obj_quot, *]

def Q (g : ι → C.Ob) := Quot (fun a b => ∀ t : Test g, eval t a = eval t b)

def cl (g : ι → C.Ob) (a : Word C ι) : Q g := Quot.mk _ a

def read : Q g → t.S.Lab := Quot.lift (eval t) (fun _ _ h => h t)

theorem ext {a b : Q g} (h : ∀ t : Test g, read t a = read t b) : a = b := by
  induction a using Quot.inductionOn
  induction b using Quot.inductionOn
  exact Quot.sound h

instance : One (Q g) := ⟨cl g .one⟩

instance : Mul (Q g) :=
  ⟨Quot.map₂ Word.mul (fun _ _ _ h t => by rw [eval, eval, h t])
    (fun _ _ _ h t => by rw [eval, eval, h t])⟩

def zero (g : ι → C.Ob) : Q g := cl g .zero

def plus : Q g → Q g → Q g :=
  Quot.map₂ Word.plus (fun _ _ _ h t => by rw [eval, eval, h t])
    (fun _ _ _ h t => by rw [eval, eval, h t])

def tag (a : Q g) (r : ℝ) : Q g :=
  Quot.map (fun b => b.tag r) (fun _ _ h t => by rw [eval, eval, h t]) a

def sub (a : Q g) (u : C.Cut) : Q g :=
  Quot.map (fun b => b.sub u) (fun _ _ h t => by rw [eval, eval, h t]) a

def quot (a : Q g) (u : C.Cut) : Q g :=
  Quot.map (fun b => b.quot u) (fun _ _ h t => by rw [eval, eval, h t]) a

variable (a b : Q g)

theorem read_one : read t 1 = 1 := rfl

theorem read_mul : read t (a*b) = read t a * read t b := by
  induction a using Quot.inductionOn
  induction b using Quot.inductionOn
  rfl

theorem read_zero : read t (zero g) = t.S.zero := rfl

theorem read_plus : read t (plus a b) = t.S.plus (read t a) (read t b) := by
  induction a using Quot.inductionOn
  induction b using Quot.inductionOn
  rfl

theorem read_tag (r) : read t (tag a r) = t.S.tag (read t a) r := by
  induction a using Quot.inductionOn; rfl

theorem read_sub (u) : read t (sub a u) = t.S.sub (read t a) u := by
  induction a using Quot.inductionOn; rfl

theorem read_quot (u) : read t (quot a u) = t.S.quot (read t a) u := by
  induction a using Quot.inductionOn; rfl

instance : Monoid (Q g) where
  one_mul _ := ext (fun t => by rw [read_mul, read_one, one_mul])
  mul_one _ := ext (fun t => by rw [read_mul, read_one, mul_one])
  mul_assoc _ _ _ := ext (fun t => by simp only [read_mul, mul_assoc])

variable [C.StrictZero]

def base (g : ι → C.Ob) : Test g where
  S := {
    Lab := C.Ob
    obj X := X
    zero := 0
    plus X Y := Ob.plus X Y
    tag := Ob.tag
    sub := Ob.sub
    quot := Ob.quot
    obj_one := rfl
    obj_mul _ _ := rfl
    obj_zero := rfl
    obj_plus _ _ := rfl
    obj_tag _ _ := rfl
    obj_sub _ _ := rfl
    obj_quot _ _ := rfl
    eq_zero _ h := h
    commute_tag X Y _ _ h := (Ob.tag_apart X Y h).commute
    sub_inf := Ob.sub_inf
    quot_inf := Ob.quot_inf
    sub_full X := Ob.sub_full X
    quot_bot X := Ob.quot_bot X
  }
  val := g
  obj _ := rfl

def obj : C.Ob := read (base g) a

theorem obj_read : t.S.obj (read t a) = obj a := by
  induction a using Quot.inductionOn
  exact obj_eval t (base g) _

def shape (g : ι → C.Ob) : C.Shape where
  Lab := Q g
  obj a := TermModel.obj a
  zero := zero g
  plus := plus
  tag := tag
  sub := sub
  quot := quot
  obj_one := rfl
  obj_mul := read_mul (base g)
  obj_zero := rfl
  obj_plus := read_plus (base g)
  obj_tag := read_tag (base g)
  obj_sub := read_sub (base g)
  obj_quot := read_quot (base g)
  eq_zero _ h := ext (fun t => t.S.eq_zero _ ((obj_read t _).trans h))
  commute_tag a b _ _ h := by
    apply ext
    intro t
    simp only [read_mul, read_tag]
    exact (t.S.commute_tag _ _ h).eq
  sub_inf _ _ := ext (fun t => by rw [read_sub, read_sub, ← obj_read t, sub_inf])
  quot_inf _ _ := ext (fun t => by rw [read_quot, read_quot, ← obj_read t, quot_inf])
  sub_full _ := ext (fun t => by rw [read_sub, ← obj_read t, sub_full])
  quot_bot _ := ext (fun _ => by rw [read_quot, quot_bot])

theorem isHom : (shape g).IsHom t.S (read t) :=
  ⟨fun a => obj_read t a, read_one t, read_mul t, read_zero t, read_plus t,
    read_tag t, read_sub t, read_quot t⟩

theorem read_section (p : t.S.Lab → (shape g).Lab) (hp : t.S.IsHom (shape g) p)
    (hl : ∀ i, p (t.val i) = cl g (.gen i)) :
    p (read t a) = a := by
  induction a using Quot.inductionOn with
  | _ w =>
    change p (eval t w) = cl g w
    induction w <;>
      simp only [eval, hp.one, hp.mul, hp.zero, hp.plus, hp.tag, hp.sub, hp.quot, *] <;>
      rfl

end TermModel

open TermModel in
theorem exists_projective [C.StrictZero] (g : ι → C.Ob) :
    ∃ (S : C.Shape) (gen : ι → S.Lab), (∀ i, S.obj (gen i) = g i) ∧ S.Projective gen := by
  refine ⟨shape g, fun i => cl g (.gen i), fun _ => rfl, ⟨?_⟩⟩
  intro S p l hp hl
  have h (i : ι) : S.obj (l i) = g i := by rw [← hp.obj, hl]; rfl
  let t : Test g := ⟨S, l, h⟩
  exact ⟨read t, isHom t, fun a => read_section t a p hp hl, fun _ => rfl⟩

end Conjectures.Bsd.SeedC03.Sheet.Shape

namespace Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D : Sheet} [Monoid C.Ob] [D.Tensor]
section
variable (F : C.Map D) [F.Total]
    (one : F.ob 1 = 1)
    (mul : ∀ X Y, F.ob (X * Y) = F.ob X * F.ob Y)

theorem strictSplits_strictMul [F.Faithful] [(F.strictSplits one mul).Liftable] :
    letI := (F.strictSplits one mul).liftTensor
    let := (F.strictSplits one mul).liftSym
    F.StrictMul :=
  let := (F.strictSplits one mul).liftTensor
  let := (F.strictSplits one mul).liftSym
  ⟨rfl, fun _ _ _ _ => rfl⟩

end

end Conjectures.Bsd.SeedC03.Sheet.Map

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {C : Sheet} [C.Ab] [C.Tensor] [C.Tag] {ι : Type 1}

structure HasGenerators (g : ι → C.Ob) : Prop where
  section_lift (S : C.Shape) (l : ι → S.Lab) : (∀ i, S.obj (l i) = g i) →
    ∃ f, S.IsSection f ∧ ∀ i, f (g i) = l i

theorem HasGenerators.freeShape {g : ι → C.Ob} (h : HasGenerators g) :
    C.FreeShape where
  split S surj := by
    choose l hl using fun i => surj (g i)
    obtain ⟨f,hf,_⟩ := h.section_lift S l hl
    exact ⟨f,hf⟩

namespace Shape
variable (S : C.Shape)

def r : C.Relabel S.Lab where
  ob := S.obj
  zero := S.zero
  plus := S.plus
  split a b := (Ob.plus (S.obj a) (S.obj b)).id
  full_zero := by rw [S.obj_zero, full_zero]
  on_split a b := by rw [S.obj_plus]; exact ⟨rfl,rfl⟩
  iso_split _ _ := iso_id _

def sd : S.r.F.SubData :=
  .ofStrict S.r.F S.sub (fun X u _ => S.obj_sub X u)

def qd : S.r.F.QuotData :=
  .ofStrict S.r.F S.quot (fun X u _ => S.obj_quot X u)

instance : S.r.sheet.Ab where
  toReg := S.sd.reg
  toCoker := S.qd.coker

instance [C.StrictZero] : S.r.sheet.StrictZero where
  eq_zero X h := by
    apply S.eq_zero
    apply Ob.full_eq_bot.mp
    change (S.r.F.ob X).full = ⊥
    rw [← S.r.F.cut_fullT, h, S.r.F.cut_bot]
  incl_full X := S.sd.incl_full X (S.sub_full X) (incl_full (S.r.F.ob X))
  proj_bot X := S.qd.proj_bot X (S.quot_bot X) (proj_bot (S.r.F.ob X))

local instance : Monoid S.r.sheet.Ob := S.monoid

def splits : Map.Splits S.r.F.Dom S.r.F.ob :=
  S.r.F.strictSplits S.obj_one S.obj_mul

instance : S.r.sheet.Tensor := S.splits.liftTensor

instance : S.r.F.Sym := S.splits.liftSym

def t : TagData S.obj S.r.F.split where
  tag := S.tag
  enter a r := (S.obj a).enter r
  enter_on _ _ := by rw [S.obj_tag]; exact enter_on ..
  enter_iso _ _ := iso_enter ..
  comm a b _ _ h := (S.commute_tag a b h).eq
  swap a b r s h := by
    change Arr.comp _ (S.obj _ * S.obj _).id = (S.obj _ * S.obj _).id
    rw [S.obj_tag, S.obj_tag, comp_id (src_swap ..)]
    have ap := tag_apart (S.obj a) (S.obj b) h
    rw [ap, ap.commute.eq]

instance : S.r.sheet.Tag := S.r.F.liftTag S.t

instance : S.r.F.Strict where
  toStrictAdd := S.r.strictAdd S.obj_zero (fun _ _ => rfl)
  toStrictSub := S.sd.strictSub (fun _ _ _ => rfl)
  toStrictQuot := S.qd.strictQuot (fun _ _ _ => rfl)
  toStrictMul := S.r.F.strictSplits_strictMul S.obj_one S.obj_mul
  enter X r _ := S.r.F.liftTag_enter S.t X r

variable (X : S.r.sheet.Ob) (u : C.Cut)

def back : S.r.sheet.Cut :=
  S.r.F.liftCut X (u ⊓ (S.obj X).full)

theorem cut_back : S.r.F.cut (S.back X u) = u ⊓ (S.obj X).full :=
  S.r.F.cut_liftCutT inf_le_right

theorem back_inf : S.back X (u ⊓ (S.obj X).full) = S.back X u := by
  rw [back, back, inf_assoc, inf_idem]

theorem back_le : S.back X u ≤ X.full := S.r.F.liftCut_le_full ..

theorem back_cut {v : S.r.sheet.Cut} (hv : v ≤ X.full) :
    S.back X (S.r.F.cut v) = v := by
  have h : _ ≤ (S.obj X).full := S.r.F.cut_le_fullT hv
  rw [back, inf_of_le_left h, S.r.F.liftCut_cutT hv]

theorem back_full : S.back X (S.obj X).full = X.full := by
  have := S.back_cut X le_rfl
  rw [S.r.F.cut_fullT] at this
  exact this

theorem back_bot : S.back X ⊥ = ⊥ := by
  have := S.back_cut X bot_le
  rwa [S.r.F.cut_bot] at this

theorem sub_back : X.sub (S.back X u) = S.sub X u :=
  (S.sd.sub_eq (S.back_le X u)).trans (by rw [S.cut_back]; exact S.sub_inf X u)

theorem quot_back : X.quot (S.back X u) = S.quot X u :=
  (S.qd.quot_eq (S.back_le X u)).trans (by rw [S.cut_back]; exact S.quot_inf X u)

variable (K : S.r.sheet.Shape)

def push : C.Shape where
  Lab := K.Lab
  obj a := S.obj (K.obj a)
  zero := K.zero
  plus := K.plus
  tag := K.tag
  sub a u := K.sub a (S.back (K.obj a) u)
  quot a u := K.quot a (S.back (K.obj a) u)
  obj_one := by rw [K.obj_one]; exact S.obj_one
  obj_mul _ _ := by rw [K.obj_mul]; exact S.obj_mul ..
  obj_zero := by rw [K.obj_zero]; exact S.obj_zero

  obj_plus _ _ := by rw [K.obj_plus]; exact S.obj_plus ..
  obj_tag _ _ := by rw [K.obj_tag]; exact S.obj_tag ..
  obj_sub _ _ := by rw [K.obj_sub, S.sub_back]; exact S.obj_sub ..
  obj_quot _ _ := by rw [K.obj_quot, S.quot_back]; exact S.obj_quot ..
  eq_zero a h := K.eq_zero a (S.eq_zero _ h)
  commute_tag a b _ _ h := K.commute_tag a b h
  sub_inf _ _ := by rw [S.back_inf]
  quot_inf _ _ := by rw [S.back_inf]
  sub_full _ := by rw [S.back_full, K.sub_full]
  quot_bot _ := by rw [S.back_bot, K.quot_bot]

theorem push_hom : (S.push K).IsHom S K.obj where
  obj _ := rfl
  one := K.obj_one
  mul := K.obj_mul
  zero := K.obj_zero
  plus := K.obj_plus
  tag := K.obj_tag
  sub _ _ := (K.obj_sub ..).trans (S.sub_back ..)
  quot _ _ := (K.obj_quot ..).trans (S.quot_back ..)

theorem section_of_push {f : S.r.sheet.Ob → K.Lab} (hf : S.IsHom (S.push K) f)
    (h : ∀ X, K.obj (f X) = X) : K.IsSection f where
  obj := h
  one := hf.one
  mul := hf.mul
  zero := hf.zero
  plus := hf.plus
  tag := hf.tag
  sub X v := by
    have e : f (S.sub X (S.r.F.cut (v ⊓ X.full))) =
      K.sub (f X) (S.back (K.obj (f X)) (S.r.F.cut (v ⊓ X.full))) := hf.sub ..
    rw [← S.sub_back, h, S.back_cut X inf_le_right, Ob.sub_inf] at e
    exact e.trans (by simpa only [h] using K.sub_inf (f X) v)
  quot X v := by
    have e : f (S.quot X (S.r.F.cut (v ⊓ X.full))) =
      K.quot (f X) (S.back (K.obj (f X)) (S.r.F.cut (v ⊓ X.full))) := hf.quot ..
    rw [← S.quot_back, h, S.back_cut X inf_le_right, Ob.quot_inf] at e
    exact e.trans (by simpa only [h] using K.quot_inf (f X) v)

theorem hasGenerators {gen : ι → S.r.sheet.Ob} (hp : S.Projective gen) :
    HasGenerators gen where
  section_lift L l hl := by
    obtain ⟨f,hf,h,g⟩ := hp.lift (S.push L) L.obj l (S.push_hom L) hl
    exact ⟨f, S.section_of_push L hf h, g⟩

end Shape

theorem exists_free_generators [C.StrictZero] (g : ι → C.Ob) (hg : Function.Surjective g) :
    ∃ (A : Sheet) (_ : A.Ab) (_ : A.Tensor) (_ : A.Tag) (_ : A.StrictZero)
      (P : A.Map C) (_ : P.Total) (_ : P.PP) (_ : P.Sym) (_ : P.Strict) (_ : P.IsEquiv)
      (gen : ι → A.Ob),
      (∀ i, P.ob (gen i) = g i) ∧ HasGenerators gen := by
  obtain ⟨S, gen, ho, hp⟩ := Shape.exists_projective g
  have he : S.r.F.IsEquiv := by
    apply S.r.isEquiv_of_surjective
    intro X
    obtain ⟨i, rfl⟩ := hg X
    exact ⟨gen i, ho i⟩
  exact ⟨S.r.sheet, inferInstance, inferInstance, inferInstance, inferInstance, S.r.F,
    inferInstance, inferInstance, inferInstance, inferInstance, he, gen, ho, S.hasGenerators hp⟩

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.RadcomC09C10.UPBundle

/-- Replace the constant generic sheet by an equivalent one with normalized
    zero and free shape, preserving the symmetric comparison. -/
theorem free_source (U : Ultrafilter ℕ) (W : Coh) [W.Core] [UPTheory] :
    ∃ (A : Sheet) (_ : A.Ab) (_ : A.Tensor) (_ : A.Tag) (_ : A.StrictZero)
      (_ : A.FreeShape) (F : A.Map (source U W.G).D) (_ : F.Total) (_ : F.PP)
      (_ : F.Sym), F.IsEquiv := by
  have : (source U W.G).D.Tag := source_tag U W
  obtain ⟨E, ea, et, eg, ez, G, gt, gp, gs, ge⟩ :=
    exists_tagged_strictZero (source U W.G).D
  obtain ⟨A, aa, at', ag, az, P, pt, pp, ps, pk, pe, _, _, h⟩ :=
    exists_free_generators (fun X : E.Ob => X) (fun X => ⟨X,rfl⟩)
  exact ⟨A, aa, at', ag, az, h.freeShape, G.comp P, inferInstance,
    inferInstance, inferInstance, inferInstance⟩

end Conjectures.Bsd.RadcomC09C10.UPBundle

end
