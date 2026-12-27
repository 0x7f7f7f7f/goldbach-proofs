import Conjectures.Bsd.PortNeutralUnitary.A26

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Builder.Raw.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder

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
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.RawBasic.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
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
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.RawSheet.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

abbrev Amb (_r : Raw O E) := ∀ A, E A
open Classical in
def inj (A) : E A →+ r.Amb := AddMonoidHom.single E A

def atObj (A) : r.Amb →+ E A := Pi.evalAddMonoidHom E A

def pr (A : O) : r.Amb →+ r.Amb := (r.inj A).comp (r.atObj A)

def embed (U : AddSubgroup (E A)) : AddSubgroup r.Amb := U.map (r.inj A)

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

def arrows (A B : O) : AddSubgroup (r.Amb →+ r.Amb) := {
  carrier := {g | ∃ f : E A →+ E B, r.Admits f ∧ r.block f = g}
  zero_mem' := ⟨_, r.admits_zero A B, r.block_zero A B⟩
  , add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_, hf.add hg, r.block_add f g⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_, hf.neg, r.block_neg f⟩
}

theorem graph_rule (A B) (g : r.Amb →+ r.Amb)
    (hs : ∀ x, g (r.pr A x) = g x) (ht : ∀ x, g x ∈ r.fiber B)
    (h : r.Adm ((r.fiber A).map (r.block (r.inl A B) + (r.block (r.inr A B)).comp g))) :
    g ∈ r.arrows A B := by
  have e := r.block_entry A B g hs ht
  refine ⟨_, ?_, e⟩
  rw [← e, block_graph] at h
  simpa [Admits] using h.down_good (r.plus A B)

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
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.RawAPI.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}
open Sheet

def obj (A : O) : r.sheet.Ob := A

def lab (X : r.sheet.Ob) : O := X

@[simp] theorem lab_obj (A) : r.lab (r.obj A) = A := rfl

@[simp] theorem obj_lab (X) : r.obj (r.lab X) = X := rfl

theorem obj_injective : Function.Injective r.obj := fun _ _ h => h

theorem obj_surjective : Function.Surjective r.obj := fun X => ⟨r.lab X, rfl⟩

@[simp] theorem obj_inj (A B) : r.obj A = r.obj B ↔ A = B := .rfl

theorem obj_zero : r.obj r.zero = 0 := rfl

theorem obj_plus (A B) : r.obj (r.plus A B) = (Sheet.HasPlus.plus (r.obj A) (r.obj B)) := rfl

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

def hom (A B) (f : r.sheet.Arr) : E A →+ E B := r.entry A B f.run
section Arrows
variable (f : E A →+ E B) (hf : r.Admits f)

@[simp] theorem src_arrow : (r.arrow f hf).src = r.obj A := rfl

@[simp] theorem tgt_arrow : (r.arrow f hf).tgt = r.obj B := rfl

theorem arrow_on : (Sheet.Arr.On (r.arrow f hf) (r.obj A) (r.obj B)) := ⟨rfl,rfl⟩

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
    r.arrow _ (hf.comp hg) = (Sheet.Arr.comp (r.arrow f hf) (r.arrow g hg)) := by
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

theorem exists_arrow {a} (ha : (Sheet.Arr.On a (r.obj A) (r.obj B))) :
    ∃ (f : E A →+ E B) (hf : r.Admits f), r.arrow f hf = a := by
  have h : a.run ∈ r.sheet.arrows (r.obj A) (r.obj B) := by
    rw [← ha.src, ← ha.tgt]
    exact a.good
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,hf, Arr.ext ha.src.symm ha.tgt.symm (DFunLike.congr_fun e)⟩

theorem admits_hom (A B a) : r.Admits (r.hom A B a) := by
  obtain ⟨f,hf,e⟩ := r.exists_arrow
    (a := (Sheet.Arr.comp ((r.obj B).id) ((Sheet.Arr.comp a ((r.obj A).id))))) (A := A) (B := B) ⟨rfl,rfl⟩
  suffices r.hom A B a = f from this ▸ hf
  ext x
  apply r.single_injective
  rw [← r.arrow_single f hf, e, Arr.comp_apply, Arr.comp_apply, Ob.id_apply (r.single_mem ..)]
  rfl

theorem arrow_hom_of_on {a} (ha : (Sheet.Arr.On a (r.obj A) (r.obj B))) :
    r.arrow _ (r.admits_hom A B a) = a := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  exact r.arrow_congr (r.hom_arrow f hf)

theorem arrow_hom (A B a) :
    r.arrow _ (r.admits_hom A B a) = (Sheet.Arr.comp ((r.obj B).id) ((Sheet.Arr.comp a ((r.obj A).id)))) :=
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

theorem piece_map {a} (ha : (Sheet.Arr.On a (r.obj A) (r.obj B))) (S) :
    r.piece B (a.map S) = (r.piece A S).map (r.hom A B a) := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  rw [map_arrow, piece_cut, hom_arrow]

theorem piece_comap {a} (ha : (Sheet.Arr.On a (r.obj A) (r.obj B))) (T) :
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

theorem piece_graph {a} (ha : (Sheet.Arr.On a (r.obj A) (r.obj B))) :
    r.piece (r.plus A B) a.graph = r.graph (r.hom A B a) := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  erw [← cut_graph, piece_cut, hom_arrow] <;> rfl
end Arrows
end Raw
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Relabel.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Arr Ob

structure Relabel (C : Sheet) (O : Type 1) where
  ob : O → C.Ob
  zero : O
  plus : O → O → O
  split : O → O → C.Arr
  full_zero : (ob zero).full = ⊥
  on_split (X Y) : (Sheet.Arr.On (split X Y) (ob (plus X Y)) ((Sheet.HasPlus.plus (ob X) (ob Y))))
  iso_split (X Y) : (split X Y).Iso
namespace Relabel
variable {C : Sheet} {O : Type 1} (r : Relabel C O)

theorem src_split (X Y) : (r.split X Y).src = r.ob (r.plus X Y) :=
  (r.on_split X Y).src

theorem tgt_split (X Y) : (r.split X Y).tgt = (Sheet.HasPlus.plus (r.ob X) (r.ob Y)) :=
  (r.on_split X Y).tgt

abbrev E (X : O) : Type 1 := (r.ob X).full.sg

def pair (X Y : O) : r.E X × r.E Y ≃+ r.E (r.plus X Y) where
  toFun z := ⟨(r.split X Y).inv ((r.ob X).zip (r.ob Y) z.1 z.2),
    show _ ∈ (r.ob (r.plus X Y)).full from by exact Cut.wt_mem (apply_mem (r.split X Y).inv ((r.ob X).zip (r.ob Y) ↑z.1 ↑z.2)) (Eq.mpr (congrArg (fun x => x.full ≤ (r.ob (r.plus X Y)).full) (Eq.trans (tgt_inv (r.split X Y)) (src_split r X Y))) (le_refl (r.ob (r.plus X Y)).full))⟩
  invFun z := (⟨(r.ob X).fst (r.ob Y) (r.split X Y z), fst_memP ..⟩,
               ⟨(r.ob X).snd (r.ob Y) (r.split X Y z), snd_memP ..⟩)
  left_inv := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    change x ∈ (r.ob X).full at hx
    change y ∈ (r.ob Y).full at hy
    dsimp
    (focus (rewrite [(r.iso_split X Y).apply_inv_apply]; rotate_left; exact Cut.wt_mem (zip_memP (r.ob X) (r.ob Y) x y) (Eq.mpr (congrArg (fun x => (HasPlus.plus (r.ob X) (r.ob Y)).full ≤ x.full) (tgt_split r X Y)) (le_refl (HasPlus.plus (r.ob X) (r.ob Y)).full)); try with_reducible rfl))
    simp [id_apply hx, id_apply hy]
  right_inv z := by
    apply Subtype.ext
    dsimp
    have : z.val ∈ (r.ob (r.plus X Y)).full := z.2
    (focus (rewrite [unzipP, (r.iso_split X Y).inv_apply_apply]; rotate_left; exact Cut.wt_mem this (Eq.mpr (congrArg (fun x => (r.ob (r.plus X Y)).full ≤ x.full) (src_split r X Y)) (le_refl (r.ob (r.plus X Y)).full)); exact Cut.wt_mem (apply_mem (r.split X Y) ↑z) (Eq.mpr (congrArg (fun x => x.full ≤ (HasPlus.plus (r.ob X) (r.ob Y)).full) (tgt_split r X Y)) (le_refl (HasPlus.plus (r.ob X) (r.ob Y)).full)); try with_reducible rfl))
  map_add' a b := by
    apply Subtype.ext
    change (r.split X Y).inv ((r.ob X).zip (r.ob Y)
      ((a.1 : C.El) + b.1) ((a.2 : C.El) + b.2)) = _
    rw [zip_add, map_add]
    rfl

def wire (X Y : O) : AddSubgroup (r.E X →+ r.E Y) := {
  carrier := {a | ∃ f, ((Sheet.Arr.On f (r.ob X) (r.ob Y))) ∧ ∀ x : r.E X, f x = (a x : C.El)}
  zero_mem' := ⟨(r.ob X).zero (r.ob Y), by exact on_iff.mpr ⟨src_zero (r.ob X) (r.ob Y), tgt_zero (r.ob X) (r.ob Y)⟩, fun _ => rfl⟩
  , add_mem' := by
    rintro a b ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨f+g, by exact on_iff.mpr ⟨Eq.trans (src_add f g) (on_iff.mp hf).left, Eq.trans (tgt_add f g) (on_iff.mp hf).right⟩, fun x => ?_⟩
    (focus (rewrite [add_apply, ef, eg]; rotate_left; exact par_iff.mpr ⟨Eq.trans (on_iff.mp hf).left (Eq.symm (on_iff.mp hg).left), Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp hg).right)⟩; try with_reducible rfl))
    rfl
  neg_mem' := by
    rintro a ⟨f,hf,e⟩
    refine ⟨-f, by exact on_iff.mpr ⟨Eq.trans (src_neg f) (on_iff.mp hf).left, Eq.trans (tgt_neg f) (on_iff.mp hf).right⟩, fun x => ?_⟩
    rw [neg_apply, e]
    rfl
}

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
  wire_id X := ⟨(r.ob X).id, by exact on_iff.mpr ⟨src_id (r.ob X), tgt_id (r.ob X)⟩, fun x => id_apply x.2⟩
  wire_comp := by
    rintro _ _ _ _ _ ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨(Sheet.Arr.comp f g), by exact on_iff.mpr ⟨Eq.trans (src_comp f g) (on_iff.mp hg).left, Eq.trans (tgt_comp f g) (on_iff.mp hf).right⟩, fun x => ?_⟩
    rw [comp_apply, eg, ef]
    rfl
  wire_fst X Y :=
    ⟨(Sheet.Arr.comp ((r.ob X).fst (r.ob Y)) (r.split X Y)), by exact on_iff.mpr ⟨Eq.trans (src_comp ((r.ob X).fst (r.ob Y)) (r.split X Y)) (src_split r X Y), Eq.trans (tgt_comp ((r.ob X).fst (r.ob Y)) (r.split X Y)) (tgt_fst (r.ob X) (r.ob Y))⟩, fun _ => rfl⟩
  wire_snd X Y :=
    ⟨(Sheet.Arr.comp ((r.ob X).snd (r.ob Y)) (r.split X Y)), by exact on_iff.mpr ⟨Eq.trans (src_comp ((r.ob X).snd (r.ob Y)) (r.split X Y)) (src_split r X Y), Eq.trans (tgt_comp ((r.ob X).snd (r.ob Y)) (r.split X Y)) (tgt_snd (r.ob X) (r.ob Y))⟩, fun _ => rfl⟩
  wire_inl X Y :=
    ⟨(Sheet.Arr.comp ((r.split X Y).inv) ((r.ob X).inl (r.ob Y))), by exact on_iff.mpr ⟨Eq.trans (src_comp (r.split X Y).inv ((r.ob X).inl (r.ob Y))) (src_inl (r.ob X) (r.ob Y)), Eq.trans (tgt_comp (r.split X Y).inv ((r.ob X).inl (r.ob Y))) (Eq.trans (tgt_inv (r.split X Y)) (src_split r X Y))⟩, fun x => by
      change _ = (r.split X Y).inv ((r.ob X).zip (r.ob Y) x 0)
      rw [comp_apply, zip_zero_right]⟩
  wire_inr X Y :=
    ⟨(Sheet.Arr.comp ((r.split X Y).inv) ((r.ob X).inr (r.ob Y))), by exact on_iff.mpr ⟨Eq.trans (src_comp (r.split X Y).inv ((r.ob X).inr (r.ob Y))) (src_inr (r.ob X) (r.ob Y)), Eq.trans (tgt_comp (r.split X Y).inv ((r.ob X).inr (r.ob Y))) (Eq.trans (tgt_inv (r.split X Y)) (src_split r X Y))⟩, fun y => by
      change _ = (r.split X Y).inv ((r.ob X).zip (r.ob Y) 0 y)
      rw [comp_apply, zip_zero_left]⟩
  good_top _ := ⟨_,le_rfl, fun x => ⟨fun _ => x.2, fun _ => trivial⟩⟩
  good_bot _ := ⟨⊥,bot_le, fun x => by
    rw [AddSubgroup.mem_bot, Cut.mem_bot, Subtype.ext_iff]
    rfl⟩
  good_inf := by
    rintro X P Q ⟨U,_,e⟩ ⟨V,_,e'⟩
    exact ⟨U ⊓ V, by (expose_names; exact le_trans inf_le_left left), fun x => and_congr (e x) (e' x)⟩
  good_map := by
    rintro X Y a P ⟨f,hf,ef⟩ ⟨U,hu,e⟩
    refine ⟨f.map U, by exact le_trans (map_le_full f U) (Eq.mpr (congrArg (fun x => x.full ≤ (r.ob Y).full) (on_iff.mp hf).right) (le_refl (r.ob Y).full)), fun y => ?_⟩
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,(e x).mp hx,ef x⟩
    · rintro ⟨x,hx,eq⟩
      exact ⟨⟨x, hu hx⟩, (e _).mpr hx, Subtype.ext ((ef _).symm.trans eq)⟩
  good_comap := by
    rintro X Y a Q ⟨f,hf,ef⟩ ⟨V,_,e⟩
    refine ⟨f.comap V, by exact le_trans (comap_le_full f V) (Eq.mpr (congrArg (fun x => x.full ≤ (r.ob X).full) (on_iff.mp hf).left) (le_refl (r.ob X).full)), fun x => ?_⟩
    rw [mem_comap, ef, hf.src, and_iff_right (show (x : C.El) ∈ (r.ob X).full from x.2)]
    exact e _

def sheet : Sheet := r.raw.sheet

def obj (X : O) : r.sheet.Ob := X

def lab (X : r.sheet.Ob) : O := X

@[simp] theorem obj_lab (X : r.sheet.Ob) : r.obj (r.lab X) = X := rfl

@[simp] theorem lab_obj (X : O) : r.lab (r.obj X) = X := rfl

theorem obj_zero : r.obj r.zero = 0 := rfl

theorem obj_plus (X Y) : r.obj (r.plus X Y) = (Sheet.HasPlus.plus (r.obj X) (r.obj Y)) := rfl

theorem lab_zero : r.lab 0 = r.zero := rfl

theorem lab_plus (X Y) : r.lab ((Sheet.HasPlus.plus X Y)) = r.plus (r.lab X) (r.lab Y) := rfl

def el (X : O) : r.sheet.El →+ C.El :=
  (r.ob X).full.sg.subtype.comp (r.raw.eval X)

theorem el_single (X : O) (x : r.E X) :
    r.el X (r.raw.single X x) = x :=
  congrArg Subtype.val (r.raw.eval_single ..)

theorem mem_of_eval (X : O) (U : r.sheet.Cut) {x : r.sheet.El}
    (hx : x ∈ (r.obj X).full) :
    r.raw.eval X x ∈ r.raw.piece X U ↔ x ∈ U := by
  erw [r.raw.mem_piece, r.raw.single_eval_of_mem (A := X) hx] <;> rfl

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
  exact (r.iso_split X Y).apply_inv_apply (y := (r.ob X).zip (r.ob Y) ..) (by exact Cut.wt_mem (zip_memP (r.ob X) (r.ob Y) ↑((r.raw.eval X) x, (r.raw.eval Y) y).1 ↑((r.raw.eval X) x, (r.raw.eval Y) y).2) (Eq.mpr (congrArg (fun x => (HasPlus.plus (r.ob X) (r.ob Y)).full ≤ x.full) (tgt_split r X Y)) (le_refl (HasPlus.plus (r.ob X) (r.ob Y)).full)))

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
      (Sheet.Arr.comp ((r.F.ob X).fst (r.F.ob Y)) (r.split (r.lab X) (r.lab Y))) :=
  r.copy.F_fst ..

theorem F_snd (X Y : r.sheet.Ob) :
    r.F.arr (X.snd Y) =
      (Sheet.Arr.comp ((r.F.ob X).snd (r.F.ob Y)) (r.split (r.lab X) (r.lab Y))) :=
  r.copy.F_snd ..

theorem isEquiv
    (h : ∀ Y : C.Ob, ∃ (X : O) (f : C.Arr), ((Sheet.Arr.On f (r.ob X) Y)) ∧ f.Iso) :
    r.F.IsEquiv where
  ess_surj Y := by
    obtain ⟨X,f,hf,hi⟩ := h Y
    exact ⟨⟨r.obj X, Y, trivial, f, hf, hi⟩, rfl⟩

theorem isEquiv_of_surjective (h : Function.Surjective r.ob) :
    r.F.IsEquiv := by
  apply r.isEquiv
  intro Y
  obtain ⟨X,rfl⟩ := h Y
  exact ⟨X,(r.ob X).id, by exact on_iff.mpr ⟨src_id (r.ob X), tgt_id (r.ob X)⟩, by exact iso_id (r.ob X)⟩

theorem strictAdd (h₀ : r.ob r.zero = 0)
    (hs : ∀ X Y, r.split X Y = ((Sheet.HasPlus.plus (r.ob X) (r.ob Y))).id) :
    r.F.StrictAdd :=
  r.copy.strictAdd h₀ hs
end Relabel
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C03.Strict.Alias.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

theorem bot_of_mono {C : Sheet} {X Y} {f : C.Arr}
    (t : (Sheet.Arr.On f X Y)) (m : f.Mono) (h : Y.full = ⊥) : X.full = ⊥ := by
  have z : f.map X.full ≤ Y.full := by exact le_trans (map_le_full f X.full) (Eq.mpr (Eq.trans (congrArg (fun x => x ≤ Y.full) (Eq.trans (congrArg (fun x => x.full) (on_iff.mp t).right) h)) (congrArg (fun x => ⊥ ≤ x) h)) (le_refl ⊥))
  rw [h, le_bot_iff, ← f.map_bot] at z
  exact (m.map_inj (by exact Eq.mpr (congrArg (fun x => X.full ≤ x.full) (on_iff.mp t).left) (le_refl X.full)) bot_le).mp z
namespace New
open Label
variable (W : Coh) [Std W]

def relabel : W.C.Relabel (Label W) where
  ob x := x.l.src
  zero := 0
  plus x y := (Sheet.HasPlus.plus x y)
  split := Label.addator
  full_zero := by
    obtain ⟨f,h⟩ := cmp_zero (W := W)
    exact bot_of_mono h.on h.iso.mono (by simp)
  on_split _ _ := by (expose_names; exact on_iff.mpr ⟨src_addator x x_1, tgt_addator x x_1⟩)
  iso_split _ _ := by (expose_names; exact iso_addator x x_1)

def D : Sheet := (relabel W).sheet

def J : (D W).Map W.C := (relabel W).F

instance : (J W).Total := inferInstanceAs (relabel W).F.Total

instance : (J W).PP := inferInstanceAs (relabel W).F.PP

instance : (J W).IsEquiv := by
  apply (relabel W).isEquiv
  intro Y
  obtain ⟨x,f,h⟩ := exists_label (W.η.link Y)
  exact ⟨x,f,⟨h.on.src, by (focus (rewrite [h.on.tgt,Map.src_link]; rotate_left; exact Map.dom_all W.η Y; try with_reducible rfl))⟩,h.iso⟩
variable {W}

def lab (X : (D W).Ob) : Label W := X

def obj (x : Label W) : (D W).Ob := x

theorem lab_obj (x : Label W) : lab (obj x) = x := rfl

theorem obj_lab (X : (D W).Ob) : obj (lab X) = X := rfl
variable (X Y : (D W).Ob)

theorem lab_add : lab ((Sheet.HasPlus.plus X Y)) = (Sheet.HasPlus.plus (lab X) (lab Y)) := rfl

theorem J_ob : (J W).ob X = (lab X).l.src := rfl

theorem J_fst :
    (J W).arr (X.fst Y) =
    (Sheet.Arr.comp ((lab X).l.src.fst (lab Y).l.src) (addator (lab X) (lab Y))) :=
  (relabel W).F_fst X Y

theorem J_snd :
    (J W).arr (X.snd Y) =
    (Sheet.Arr.comp ((lab X).l.src.snd (lab Y).l.src) (addator (lab X) (lab Y))) :=
  (relabel W).F_snd X Y

theorem J_addator : (J W).addator X Y = addator (lab X) (lab Y) := by
  apply tgt_plus_ext (X := (J W).ob X) (Y := (J W).ob Y) (by exact Eq.trans (Eq.trans (Map.tgt_addator (J W) X Y) (Eq.trans (congrArg (fun x => HasPlus.plus x ((J W).ob Y)) (J_ob X)) (congrArg (fun x => HasPlus.plus (lab X).l.src x) (J_ob Y)))) (Eq.symm (Eq.trans (congrArg (fun x => HasPlus.plus x ((J W).ob Y)) (J_ob X)) (congrArg (fun x => HasPlus.plus (lab X).l.src x) (J_ob Y))))) (by exact Eq.trans (tgt_addator (lab X) (lab Y)) (Eq.symm (Eq.trans (congrArg (fun x => HasPlus.plus x ((J W).ob Y)) (J_ob X)) (congrArg (fun x => HasPlus.plus (lab X).l.src x) (J_ob Y)))))
  · rw [Map.fst_addator, J_fst, J_ob, J_ob]
  · rw [Map.snd_addator, J_snd, J_ob, J_ob]

def roof : (D W).Arr := (J W).liftArr (obj (lab X).top) X (lab X).p

theorem src_roof : (roof X).src = obj (lab X).top := Map.src_liftArr ..

theorem tgt_roof : (roof X).tgt = X := Map.tgt_liftArr ..

theorem J_roof : (J W).arr (roof X) = (lab X).p :=
  (J W).arr_liftArr (by exact Map.dom_all (J W) (obj (lab X).top)) (by exact Map.dom_all (J W) X) (lab X).on

theorem roof_src : W.Bundle ((J W).ob (roof X).src) := by
  rw [src_roof, J_ob, lab_obj]
  exact (lab X).bundle_top

theorem roof_epi : (roof X).Epi := by
  (focus (rewrite [← (J W).epi_arr_iff, J_roof]; rotate_left; exact Map.dom_all (J W) (roof X).src; exact Map.dom_all (J W) (roof X).tgt; try with_reducible rfl))
  exact (lab X).epi

theorem roof_id (b : W.Bundle ((J W).ob X)) : roof X = X.id := by
  rw [J_ob] at b
  have : obj (lab X).top = X := by rw [top_eq b, obj_lab]
  apply Map.Faithful.inj (F := J W) (by exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_roof X) this) (Eq.symm (src_id X)), Eq.trans (tgt_roof X) (Eq.symm (tgt_id X))⟩) (by exact Map.dom_all (J W) (roof X).src) (by exact Map.dom_all (J W) (roof X).tgt)
  (focus (rewrite [J_roof,p_eq b,Map.arr_id,J_ob]; rotate_left; exact Map.dom_all (J W) X; try with_reducible rfl))

theorem roof_add : roof ((Sheet.HasPlus.plus X Y)) = (Sheet.HasPlus.plus (roof X) (roof Y)) := by
  obtain ⟨e,s⟩ := Label.roof_add (lab X) (lab Y)
  have : obj (lab ((Sheet.HasPlus.plus X Y))).top = (Sheet.HasPlus.plus (obj (lab X).top) (obj (lab Y).top)) := congrArg obj e
  apply Map.Faithful.inj (F := J W) (by exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_roof (HasPlus.plus X Y)) this) (Eq.symm (Eq.trans (src_plusP (roof X) (roof Y)) (Eq.trans (congrArg (fun x => HasPlus.plus x (roof Y).src) (src_roof X)) (congrArg (fun x => HasPlus.plus (obj (lab X).top) x) (src_roof Y))))), Eq.trans (tgt_roof (HasPlus.plus X Y)) (Eq.symm (Eq.trans (tgt_plusP (roof X) (roof Y)) (Eq.trans (congrArg (fun x => HasPlus.plus x (roof Y).tgt) (tgt_roof X)) (congrArg (fun x => HasPlus.plus X x) (tgt_roof Y)))))⟩) (by exact Map.dom_all (J W) (roof (HasPlus.plus X Y)).src) (by exact Map.dom_all (J W) (roof (HasPlus.plus X Y)).tgt)
  have h := (J W).addator_plus (f := roof X) (g := roof Y) (by exact Map.dom_all (J W) (roof X).src) (by exact Map.dom_all (J W) (roof X).tgt) (by exact Map.dom_all (J W) (roof Y).src) (by exact Map.dom_all (J W) (roof Y).tgt)
  rw [tgt_roof, tgt_roof] at h
  apply ((J W).iso_addator (X := X) (Y := Y) (by exact Map.dom_all (J W) X) (by exact Map.dom_all (J W) Y)).mono.cancel
    (by exact Eq.trans ((J W).tgt_arr (roof (HasPlus.plus X Y))) (Eq.symm (Eq.trans (Map.src_addator (J W) X Y) (congrArg (fun x => (J W).5 x) (Eq.symm (tgt_roof (HasPlus.plus X Y))))))) (by exact Eq.trans ((J W).tgt_arr (HasPlus.plus (roof X) (roof Y))) (Eq.symm (Eq.trans (Map.src_addator (J W) X Y) (congrArg (fun x => (J W).5 x) (Eq.symm (Eq.trans (tgt_plusP (roof X) (roof Y)) (Eq.trans (congrArg (fun x => HasPlus.plus x (roof Y).tgt) (tgt_roof X)) (congrArg (fun x => HasPlus.plus X x) (tgt_roof Y)))))))))
  rw [h, J_roof, J_roof, J_roof, J_addator, J_addator, src_roof, src_roof, lab_add,
    lab_obj, lab_obj, s]

def generic (f : (D W).Arr) : W.G.Arr :=
  (lab f.src).l.arr (lab f.tgt).l ((J W).arr f)

theorem generic_fst :
    generic (X.fst Y) = (lab X).l.tgt.fst (lab Y).l.tgt := by
  have c := cmp_addator (lab X) (lab Y)
  (focus (rewrite [generic, J_fst, src_fstP, tgt_fst, lab_add,
    Map.Link.arr_comp _ _ _ c.on, Map.Link.arr_fst, c.eq, c.tgt, comp_id]; rotate_left; exact Eq.trans (src_fstP (lab X).l.tgt (lab Y).l.tgt) (Eq.symm (Map.Link.tgt_plusP (lab X).l (lab Y).l)); exact on_iff.mpr ⟨Eq.trans (src_fstP (lab X).l.src (lab Y).l.src) (Eq.symm (Map.Link.src_plusP (lab X).l (lab Y).l)), tgt_fst (lab X).l.src (lab Y).l.src⟩; try with_reducible rfl))

theorem generic_snd :
    generic (X.snd Y) = (lab X).l.tgt.snd (lab Y).l.tgt := by
  have c := cmp_addator (lab X) (lab Y)
  (focus (rewrite [generic, J_snd, src_sndP, tgt_snd, lab_add,
    Map.Link.arr_comp _ _ _ c.on, Map.Link.arr_snd, c.eq, c.tgt, comp_id]; rotate_left; exact Eq.trans (src_sndP (lab X).l.tgt (lab Y).l.tgt) (Eq.symm (Map.Link.tgt_plusP (lab X).l (lab Y).l)); exact on_iff.mpr ⟨Eq.trans (src_sndP (lab X).l.src (lab Y).l.src) (Eq.symm (Map.Link.src_plusP (lab X).l (lab Y).l)), tgt_snd (lab X).l.src (lab Y).l.src⟩; try with_reducible rfl))

theorem generic_zero : (lab (0 : (D W).Ob)).l.tgt = 0 := by
  obtain ⟨f,h⟩ := cmp_zero (W := W)
  exact h.tgt.trans (Map.Link.tgt_zero _)

theorem compare {f : (D W).Arr} (i : f.Iso)
    (g : generic f = (lab f.src).l.tgt.id)
    (q : ¬W.Bundle ((J W).ob f.src) → (Sheet.Arr.comp f (roof f.src)) = roof f.tgt) :
    f = f.src.id := by
  have c : Comp (lab f.src).l (lab f.tgt).l ((J W).arr f) := ⟨by exact on_iff.mpr ⟨Eq.trans ((J W).src_arr f) (J_ob f.src), Eq.trans ((J W).tgt_arr f) (J_ob f.tgt)⟩, by exact Map.iso_arr (J W) i (Map.dom_all (J W) f.src), g⟩
  obtain ⟨e,s⟩ := Label.compare c (fun nb => by
    have h := q nb
    constructor
    · simpa only [src_comp, src_roof, lab_obj] using
        congrArg (fun a => lab a.src) h
    · (focus (rewrite [← J_roof, ← Map.arr_comp, h, J_roof]; rotate_left; exact tgt_roof f.src; exact Map.dom_all (J W) (roof f.src).src; exact Map.dom_all (J W) (roof f.src).tgt; exact Map.dom_all (J W) f.tgt; try with_reducible rfl)))
  have : f.src = f.tgt := congrArg obj e
  apply Map.Faithful.inj (F := J W) (by exact par_iff.mpr ⟨Eq.trans this (Eq.symm (Eq.trans (src_id f.src) this)), Eq.symm (Eq.trans (tgt_id f.src) this)⟩) (by exact Map.dom_all (J W) f.src) (by exact Map.dom_all (J W) f.tgt)
  (focus (rewrite [s, Map.arr_id,J_ob]; rotate_left; exact Map.dom_all (J W) f.src; try with_reducible rfl))

theorem rename {p : (D W).Arr} {i : W.G.Arr}
    (e : p.Epi) (b : W.Bundle ((J W).ob p.src))
    (hi : i.Iso) (s : i.src = (lab p.tgt).l.tgt) :
    ∃ f : (D W).Arr, f.src = p.tgt ∧ f.Iso ∧ generic f = i ∧
      (¬W.Bundle ((J W).ob p.tgt) → (Sheet.Arr.comp f p) = roof f.tgt) := by
  let m : W.η.Link := ⟨(lab p.tgt).l.src, i.tgt, by exact (lab p.tgt).l.dom,
    (Sheet.Arr.comp i ((lab p.tgt).l.iso)), by exact on_iff.mpr ⟨Eq.trans (src_comp i (lab p.tgt).l.iso) (Map.Link.src_iso (lab p.tgt).l), tgt_comp i (lab p.tgt).l.iso⟩, by exact Iso.comp hi (lab p.tgt).l.isIso (Eq.trans (Map.Link.tgt_iso (lab p.tgt).l) (Eq.symm s))⟩
  have ms : m.src = (lab p.tgt).l.src := rfl
  obtain ⟨x,k,c,r⟩ := Label.rename m (lab p.src) ((J W).arr p)
    (by exact on_iff.mpr ⟨Eq.trans ((J W).src_arr p) (J_ob p.src), Eq.trans (Eq.trans ((J W).tgt_arr p) (J_ob p.tgt)) (Eq.symm ms)⟩) b (by exact Map.epi_arr (J W) e (Map.dom_all (J W) p.src) (Map.dom_all (J W) p.tgt))
  have t := c.inv.on
  obtain ⟨f,u,h⟩ := (J W).arr_surj (X := p.tgt) (Y := obj x) (by exact Map.dom_all (J W) p.tgt) (by exact Map.dom_all (J W) (obj x))
    (g := k.inv) (by rw [J_ob,J_ob,lab_obj,← ms]; exact t)
  refine ⟨f,u.src,?_,?_,?_⟩
  · (focus (rewrite [← (J W).iso_arr_iff, h]; rotate_left; exact Map.dom_all (J W) f.src; exact Map.dom_all (J W) f.tgt; try with_reducible rfl))
    exact c.inv.iso
  · rw [generic, h, u.src, u.tgt, lab_obj]
    exact Map.Link.arr_eq _ _ (by exact Eq.mpr (congrArg (fun x => x = (lab p.tgt).l.src) (src_inv k)) (Eq.symm (Eq.trans ms (Eq.trans (Eq.symm (on_iff.mp t).left) (src_inv k))))) s c.inv.iso_sq.symm
  · intro nb
    obtain ⟨a,q⟩ := r nb
    have : obj (lab f.tgt).top = p.src := by rw [u.tgt,lab_obj,a,obj_lab]
    apply Map.Faithful.inj (F := J W) (by exact par_iff.mpr ⟨Eq.trans (src_comp f p) (Eq.symm (Eq.trans (src_roof f.tgt) this)), Eq.trans (Eq.trans (tgt_comp f p) (on_iff.mp u).right) (Eq.symm (Eq.trans (tgt_roof f.tgt) (on_iff.mp u).right))⟩) (by exact Map.dom_all (J W) (f.comp p).src) (by exact Map.dom_all (J W) (f.comp p).tgt)
    have tk := c.on
    (focus (rewrite [Map.arr_comp,h,← q,← comp_assoc,c.iso.inv_comp,id_comp,J_roof,u.tgt,lab_obj]; rotate_left; exact Eq.trans (tgt_p x) (Eq.symm (on_iff.mp tk).left); exact Eq.symm (on_iff.mp u).left; exact Map.dom_all (J W) p.src; exact Map.dom_all (J W) p.tgt; exact Map.dom_all (J W) f.tgt; try with_reducible rfl))
end New
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end
end

-- C03.Strict.Tensor.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr
variable {W : Coh}

theorem Comp.mul {l m n p : W.η.Link} {f g : W.C.Arr}
    (h : Comp l m f) (k : Comp n p g) :
    Comp (l * n) (m * p) (f * g) := by
  have t := h.on
  have s := k.on
  exact ⟨by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul f g) (Eq.trans (congrArg (fun x => x * g.src) (on_iff.mp t).left) (congrArg (fun x => l.src * x) (on_iff.mp s).left))) (Eq.symm (Map.Link.src_mul l n)), Eq.trans (Eq.trans (tgt_mul f g) (Eq.trans (congrArg (fun x => x * g.tgt) (on_iff.mp t).right) (congrArg (fun x => m.src * x) (on_iff.mp s).right))) (Eq.symm (Map.Link.src_mul m p))⟩, h.iso.mul k.iso, by rw [Map.Link.arr_mul _ _ _ _ t s,
    h.eq,k.eq,Map.Link.tgt_mul,id_mul]⟩
namespace Label

structure Singer (x : Label W) (m n : W.η.Link) (p f : W.C.Arr) : Prop where
  cmp : Comp x.l m f
  on : (Sheet.Arr.On p n.src m.src)
  roof : m.src.full ≠ ⊥ → ∃ g,
    Comp x.top.l n g ∧ (Sheet.Arr.comp f x.p) = (Sheet.Arr.comp p g)

theorem sing (x : Label W) : Singer x x.l x.top.l x.p x.l.src.id :=
  ⟨Comp.refl _,by exact on_iff.mpr ⟨src_p x, tgt_p x⟩,fun _ => ⟨_,Comp.refl _,by (focus (rewrite [id_comp,comp_id]; rotate_left; exact src_p x; exact tgt_p x; try with_reducible rfl))⟩⟩
variable [Std W]

theorem Singer.unique {x y : Label W} {m n : W.η.Link} {p f g : W.C.Arr}
    (h : Singer x m n p f) (k : Singer y m n p g) :
    x = y ∧ f = g := by
  apply comp_unique h.cmp k.cmp
  intro nb
  have ne : m.src.full ≠ ⊥ := fun e => nb (Std.of_zero e)
  obtain ⟨a,ha,e⟩ := h.roof ne
  obtain ⟨b,hb,t⟩ := k.roof ne
  obtain ⟨s,rfl⟩ := comp_unique ha hb
    (fun u => (u (ha.bundle.mp x.bundle_top)).elim)
  exact ⟨s,e.trans t.symm⟩

instance : One (Label W) := ⟨(exists_label (W := W) 1).choose⟩

def unit : W.C.Arr := (exists_label (W := W) 1).choose_spec.choose

theorem cmp_unit : Comp (1 : Label W).l 1 unit :=
  (exists_label _).choose_spec.choose_spec

theorem bundle_one : W.Bundle (1 : Label W).l.src :=
  cmp_unit.bundle.mpr (by rw [Map.Link.src_one]; exact W.bundle_one)

theorem sing_one : Singer (1 : Label W) 1 1 1 unit := by
  refine ⟨cmp_unit,by exact on_iff.mpr ⟨Eq.trans src_one (Eq.symm (Map.Link.src_one W.η)), Eq.trans tgt_one (Eq.symm (Map.Link.src_one W.η))⟩,fun _ => ⟨unit,?_,?_⟩⟩
  · rw [top_eq bundle_one]
    exact cmp_unit
  · have t := (cmp_unit (W := W)).on
    (focus (rewrite [p_eq bundle_one,comp_id,one_comp]; rotate_left; exact Eq.trans (on_iff.mp t).right (Map.Link.src_one W.η); exact (on_iff.mp t).left; try with_reducible rfl))
variable (x y : Label W)

def mulSolution : Solution (x.l * y.l) (x.top.l * y.top.l) (x.p * y.p) :=
  solution _ _ _ (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul x.p y.p) (Eq.trans (congrArg (fun x => x * y.p.src) (src_p x)) (congrArg (fun x_1 => x.top.l.src * x_1) (src_p y)))) (Eq.symm (Map.Link.src_mul x.top.l y.top.l)), Eq.trans (Eq.trans (tgt_mul x.p y.p) (Eq.trans (congrArg (fun x => x * y.p.tgt) (tgt_p x)) (congrArg (fun x_1 => x.l.src * x_1) (tgt_p y)))) (Eq.symm (Map.Link.src_mul x.l y.l))⟩) (x.epi.mul y.epi) <| by
    rw [Map.Link.src_mul]
    exact x.bundle_top.mul y.bundle_top

instance : Mul (Label W) := ⟨fun x y => (mulSolution x y).x⟩

def split := (mulSolution x y).f

theorem cmp_split : Comp (x * y).l (x.l * y.l) (split x y) :=
  (mulSolution x y).cmp

theorem src_split : (split x y).src = (x * y).l.src := (cmp_split x y).on.src

theorem tgt_split : (split x y).tgt = x.l.src * y.l.src :=
  (cmp_split x y).on.tgt.trans (Map.Link.src_mul ..)

theorem roof_mul (nb : ¬W.Bundle (x * y).l.src) :
    (x * y).top = x.top * y.top ∧
    (Sheet.Arr.comp (split x y) ((x * y).p)) = (Sheet.Arr.comp (x.p * y.p) (split x.top y.top)) :=
  (mulSolution x y).roof nb _ _ (cmp_split ..)

theorem roof_mul_ne (ne : (x.l.src * y.l.src).full ≠ ⊥) :
    (x * y).top = x.top * y.top ∧
    (Sheet.Arr.comp (split x y) ((x * y).p)) = (Sheet.Arr.comp (x.p * y.p) (split x.top y.top)) := by
  by_cases b : W.Bundle (x * y).l.src
  · have h := (cmp_split x y).bundle.mp b
    rw [Map.Link.src_mul] at h
    obtain ⟨hx,hy⟩ := Std.of_mul h ne
    (focus (rewrite [top_eq b,top_eq hx,top_eq hy,p_eq b,p_eq hx,p_eq hy,← id_mul,comp_id,id_comp]; rotate_left; exact tgt_split x y; exact src_split x y; try with_reducible rfl))
    exact ⟨rfl,rfl⟩
  exact roof_mul x y b

theorem sing_split :
    Singer (x * y) (x.l * y.l) (x.top.l * y.top.l) (x.p * y.p) (split x y) := by
  refine ⟨cmp_split ..,by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul x.p y.p) (Eq.trans (congrArg (fun x => x * y.p.src) (src_p x)) (congrArg (fun x_1 => x.top.l.src * x_1) (src_p y)))) (Eq.symm (Map.Link.src_mul x.top.l y.top.l)), Eq.trans (Eq.trans (tgt_mul x.p y.p) (Eq.trans (congrArg (fun x => x * y.p.tgt) (tgt_p x)) (congrArg (fun x_1 => x.l.src * x_1) (tgt_p y)))) (Eq.symm (Map.Link.src_mul x.l y.l))⟩,fun ne => ?_⟩
  rw [Map.Link.src_mul] at ne
  obtain ⟨e,s⟩ := roof_mul_ne x y ne
  rw [e]
  exact ⟨_,cmp_split ..,s⟩

theorem Singer.mul {x y : Label W} {m n m' n' : W.η.Link} {p f q g : W.C.Arr}
    (h : Singer x m n p f) (k : Singer y m' n' q g) :
    Singer (x * y) (m * m') (n * n') (p * q) ((Sheet.Arr.comp (f * g) (split x y))) := by
  have tp := h.on
  have tq := k.on
  have c := h.cmp.mul k.cmp
  refine ⟨(cmp_split ..).trans c, by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul p q) (Eq.trans (congrArg (fun x => x * q.src) (on_iff.mp tp).left) (congrArg (fun x => n.src * x) (on_iff.mp tq).left))) (Eq.symm (Map.Link.src_mul n n')), Eq.trans (Eq.trans (tgt_mul p q) (Eq.trans (congrArg (fun x => x * q.tgt) (on_iff.mp tp).right) (congrArg (fun x => m.src * x) (on_iff.mp tq).right))) (Eq.symm (Map.Link.src_mul m m'))⟩, fun ne => ?_⟩
  obtain ⟨w,a,s⟩ := (sing_split x y).roof (fun e => ne <|
    bot_of_mono c.inv.on c.inv.iso.mono e)
  rw [Map.Link.src_mul] at ne
  obtain ⟨u,b,t⟩ := h.roof (fun e => ne (full_mul_of_bot_left e _))
  obtain ⟨v,d,r⟩ := k.roof (fun e => ne (full_mul_of_bot_right _ e))
  refine ⟨_,a.trans (b.mul d),?_⟩
  have tf := h.cmp.on
  have tg := k.cmp.on
  have tu := b.on
  have tv := d.on
  (focus (rewrite [comp_assoc, s, ← comp_assoc, ← comp_mul_comp, t, r, comp_mul_comp, comp_assoc]; rotate_left; exact Eq.trans (on_iff.mp tu).right (Eq.symm (on_iff.mp tp).left); exact Eq.trans (on_iff.mp tv).right (Eq.symm (on_iff.mp tq).left); exact Eq.trans (tgt_p x) (Eq.symm (on_iff.mp tf).left); exact Eq.trans (tgt_p y) (Eq.symm (on_iff.mp tg).left); try with_reducible rfl))

theorem unit_left :
    1 * x = x ∧ (Sheet.Arr.comp (unit * x.l.src.id) (split 1 x)) = x.l.src.id := by
  have h := sing_one.mul (sing x)
  rw [one_mul, one_mul, one_mul] at h
  exact h.unique (sing x)

theorem unit_right :
    x * 1 = x ∧ (Sheet.Arr.comp (x.l.src.id * unit) (split x 1)) = x.l.src.id := by
  have h := (sing x).mul sing_one
  rw [mul_one, mul_one, mul_one] at h
  exact h.unique (sing x)

theorem assoc (z : Label W) :
    x * y * z = x * (y * z) ∧
    (Sheet.Arr.comp (split x y * z.l.src.id) (split (x * y) z)) =
      (Sheet.Arr.comp (x.l.src.id * split y z) (split x (y * z))) := by
  have h := (sing_split x y).mul (sing z)
  rw [mul_assoc,mul_assoc,mul_assoc] at h
  exact h.unique ((sing x).mul (sing_split y z))

instance : Monoid (Label W) where
  one_mul x := (unit_left x).1
  mul_one x := (unit_right x).1
  mul_assoc x y z := (assoc x y z).1
end Label
namespace New
variable (W) [Std W]

abbrev monoid : Monoid (D W).Ob :=
  inferInstanceAs (Monoid (Label W))
section
local instance : Monoid (D W).Ob := monoid W

def splits : Map.Splits (J W).Dom (J W).ob where
  dom_one := by exact Map.dom_all (J W) 1
  dom_mul _ _ := by (expose_names; exact Map.dom_all (J W) (X * Y))
  unit := Label.unit
  split X Y := Label.split (lab X) (lab Y)
  unit_on := ⟨Label.cmp_unit.on.src,
    Label.cmp_unit.on.tgt.trans (Map.Link.src_one ..)⟩
  split_on X Y := ⟨Label.src_split .., Label.tgt_split ..⟩
  unit_iso := Label.cmp_unit.iso
  split_iso _ _ _ _ := (Label.cmp_split ..).iso
  split_one_mul X _ := (Label.unit_left (lab X)).2
  split_mul_one X _ := (Label.unit_right (lab X)).2
  split_assoc X Y Z _ _ _ := (Label.assoc (lab X) (lab Y) (lab Z)).2
end
end New
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end
end

-- Cat.Maps.TensorLift.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map.Splits
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr
variable {C D : Sheet} [Monoid C.Ob] [D.Tensor]
namespace Splits
variable {F : C.Map D} (s : Splits F.Dom F.ob)

class Liftable : Prop where
  mul (f g : C.Arr) :
    ∃ h, ((Sheet.Arr.On h (f.src * g.src) (f.tgt * g.tgt))) ∧
      F.arr h =
        (Sheet.Arr.comp ((s.split f.tgt g.tgt).inv) ((Sheet.Arr.comp (F.arr f * F.arr g) (s.split f.src g.src))))
  swap (X Y : C.Ob) :
    ∃ h, ((Sheet.Arr.On h (X * Y) (Y * X))) ∧
      F.arr h =
        (Sheet.Arr.comp ((s.split Y X).inv) ((Sheet.Arr.comp ((F.ob X).swap (F.ob Y)) (s.split X Y))))

instance [F.Total] [F.Full] : s.Liftable where
  mul _ _ := F.arr_surj (by (expose_names; exact dom_all F (x.src * x_1.src))) (by (expose_names; exact dom_all F (x.tgt * x_1.tgt))) (by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp (s.split x.tgt x_1.tgt).inv ((F.arr x * F.arr x_1).comp (s.split x.src x_1.src))) (Eq.trans (src_comp (F.arr x * F.arr x_1) (s.split x.src x_1.src)) (src_split s x.src x_1.src)), Eq.trans (tgt_comp (s.split x.tgt x_1.tgt).inv ((F.arr x * F.arr x_1).comp (s.split x.src x_1.src))) (Eq.trans (tgt_inv (s.split x.tgt x_1.tgt)) (src_split s x.tgt x_1.tgt))⟩))
  swap _ _ := F.arr_surj (by (expose_names; exact dom_all F (x * x_1))) (by (expose_names; exact dom_all F (x_1 * x))) (by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp (s.split x_1 x).inv (((F.ob x).swap (F.ob x_1)).comp (s.split x x_1))) (Eq.trans (src_comp ((F.ob x).swap (F.ob x_1)) (s.split x x_1)) (src_split s x x_1)), Eq.trans (tgt_comp (s.split x_1 x).inv (((F.ob x).swap (F.ob x_1)).comp (s.split x x_1))) (Eq.trans (tgt_inv (s.split x_1 x)) (src_split s x_1 x))⟩))

def mulArr (f g : C.Arr) : C.Arr :=
  F.liftArr (f.src * g.src) (f.tgt * g.tgt)
    ((Sheet.Arr.comp ((s.split f.tgt g.tgt).inv) ((Sheet.Arr.comp (F.arr f * F.arr g) (s.split f.src g.src)))))

def swapArr (X Y : C.Ob) : C.Arr :=
  F.liftArr (X * Y) (Y * X)
    ((Sheet.Arr.comp ((s.split Y X).inv) ((Sheet.Arr.comp ((F.ob X).swap (F.ob Y)) (s.split X Y)))))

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
    (Sheet.Arr.comp (F.arr f * F.arr g) (s.split f.src g.src)) = (Sheet.Arr.comp (s.split f.tgt g.tgt) (F.arr (s.mulArr f g))) := by
  (focus (rewrite [mulArr, F.arr_liftArr_of_exists (Liftable.mul (s := s) f g),
    ← comp_assoc, Iso.comp_inv, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_comp (F.arr f * F.arr g) (s.split f.src g.src)) (Eq.trans (Arr.tgt_mul (F.arr f) (F.arr g)) (Eq.trans (congrArg (fun x => x * (F.arr g).tgt) (F.tgt_arr f)) (congrArg (fun x => F.ob f.tgt * x) (F.tgt_arr g))))) (Eq.symm (tgt_split s f.tgt g.tgt)); exact s.split_iso f.tgt g.tgt (dom_all F f.tgt) (dom_all F g.tgt); try with_reducible rfl))

theorem natural_swapArr (X Y : C.Ob) :
    (Sheet.Arr.comp ((F.ob X).swap (F.ob Y)) (s.split X Y)) = (Sheet.Arr.comp (s.split Y X) (F.arr (s.swapArr X Y))) := by
  (focus (rewrite [swapArr, F.arr_liftArr_of_exists (Liftable.swap (s := s) X Y),
    ← comp_assoc, Iso.comp_inv, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_comp ((F.ob X).swap (F.ob Y)) (s.split X Y)) (tgt_swap (F.ob X) (F.ob Y))) (Eq.symm (tgt_split s Y X)); exact s.split_iso Y X (dom_all F Y) (dom_all F X); try with_reducible rfl))

theorem arr_mulArr (l m n p : F.Link) {f g : C.Arr}
    (hf : (Sheet.Arr.On f l.src n.src)) (hg : (Sheet.Arr.On g m.src p.src)) :
    (s.mul l m).arr (s.mul n p) (s.mulArr f g) = l.arr n f * m.arr p g := by
  (focus (rewrite [s.arr_mul_iff, ← hf.src, ← hf.tgt, ← hg.src, ← hg.tgt, natural_mulArr]; rotate_left; exact on_iff.mpr ⟨(on_iff.mp hf).left, (on_iff.mp hf).right⟩; exact on_iff.mpr ⟨(on_iff.mp hg).left, (on_iff.mp hg).right⟩; exact on_iff.mpr ⟨Eq.trans (src_mulArr s f g) (Eq.trans (congrArg (fun x => x * g.src) (on_iff.mp hf).left) (congrArg (fun x => l.src * x) (on_iff.mp hg).left)), Eq.trans (tgt_mulArr s f g) (Eq.trans (congrArg (fun x => x * g.tgt) (on_iff.mp hf).right) (congrArg (fun x => n.src * x) (on_iff.mp hg).right))⟩; try with_reducible rfl))

theorem arr_swapArr (l m : F.Link) {X Y} (h : X = l.src) (k : Y = m.src) :
    (s.mul l m).arr (s.mul m l) (s.swapArr X Y) = l.tgt.swap m.tgt := by
  (focus (rewrite [h, k, s.arr_swap_iff, natural_swapArr]; rotate_left; exact on_iff.mpr ⟨src_swapArr s l.src m.src, tgt_swapArr s l.src m.src⟩; try with_reducible rfl))
variable [F.Faithful]

theorem mulArr_assoc (f g h : C.Arr) :
    s.mulArr (s.mulArr f g) h = s.mulArr f (s.mulArr g h) := by
  (focus (rewrite [← Link.arr_inj
    (s.mul (s.mul (F.link f.src) (F.link g.src)) (F.link h.src))
    (s.mul (s.mul (F.link f.tgt) (F.link g.tgt)) (F.link h.tgt)),
    arr_mulArr, arr_mulArr, s.mul_assoc, s.mul_assoc, arr_mulArr, arr_mulArr, Base.mul_assoc]; rotate_left; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F g.src)), Eq.symm (src_link F (dom_all F g.tgt))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F h.src)), Eq.symm (src_link F (dom_all F h.tgt))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩; exact on_iff.mpr ⟨Eq.trans (src_mulArr s g h) (Eq.symm (Eq.trans (src_mul s (link F g.src) (link F h.src)) (Eq.trans (congrArg (fun x => x * (link F h.src).src) (src_link F (dom_all F g.src))) (congrArg (fun x => g.src * x) (src_link F (dom_all F h.src)))))), Eq.trans (tgt_mulArr s g h) (Eq.symm (Eq.trans (src_mul s (link F g.tgt) (link F h.tgt)) (Eq.trans (congrArg (fun x => x * (link F h.tgt).src) (src_link F (dom_all F g.tgt))) (congrArg (fun x => g.tgt * x) (src_link F (dom_all F h.tgt))))))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F g.src)), Eq.symm (src_link F (dom_all F g.tgt))⟩; exact on_iff.mpr ⟨Eq.trans (src_mulArr s f g) (Eq.symm (Eq.trans (src_mul s (link F f.src) (link F g.src)) (Eq.trans (congrArg (fun x => x * (link F g.src).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F g.src)))))), Eq.trans (tgt_mulArr s f g) (Eq.symm (Eq.trans (src_mul s (link F f.tgt) (link F g.tgt)) (Eq.trans (congrArg (fun x => x * (link F g.tgt).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_link F (dom_all F g.tgt))))))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F h.src)), Eq.symm (src_link F (dom_all F h.tgt))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mulArr s (mulArr s f g) h) (Eq.trans (congrArg (fun x => x * h.src) (src_mulArr s f g)) (Base.mul_assoc f.src g.src h.src))) (Eq.symm (Eq.trans (src_mul s (mul s (link F f.src) (link F g.src)) (link F h.src)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F h.src).src) (Eq.trans (src_mul s (link F f.src) (link F g.src)) (Eq.trans (congrArg (fun x => x * (link F g.src).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F g.src)))))) (congrArg (fun x => f.src * g.src * x) (src_link F (dom_all F h.src)))) (Base.mul_assoc f.src g.src h.src)))), Eq.trans (Eq.trans (tgt_mulArr s (mulArr s f g) h) (Eq.trans (congrArg (fun x => x * h.tgt) (tgt_mulArr s f g)) (Base.mul_assoc f.tgt g.tgt h.tgt))) (Eq.symm (Eq.trans (src_mul s (mul s (link F f.tgt) (link F g.tgt)) (link F h.tgt)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F h.tgt).src) (Eq.trans (src_mul s (link F f.tgt) (link F g.tgt)) (Eq.trans (congrArg (fun x => x * (link F g.tgt).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_link F (dom_all F g.tgt)))))) (congrArg (fun x => f.tgt * g.tgt * x) (src_link F (dom_all F h.tgt)))) (Base.mul_assoc f.tgt g.tgt h.tgt))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mulArr s f (mulArr s g h)) (congrArg (fun x => f.src * x) (src_mulArr s g h))) (Eq.symm (Eq.trans (src_mul s (mul s (link F f.src) (link F g.src)) (link F h.src)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F h.src).src) (Eq.trans (src_mul s (link F f.src) (link F g.src)) (Eq.trans (congrArg (fun x => x * (link F g.src).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F g.src)))))) (congrArg (fun x => f.src * g.src * x) (src_link F (dom_all F h.src)))) (Base.mul_assoc f.src g.src h.src)))), Eq.trans (Eq.trans (tgt_mulArr s f (mulArr s g h)) (congrArg (fun x => f.tgt * x) (tgt_mulArr s g h))) (Eq.symm (Eq.trans (src_mul s (mul s (link F f.tgt) (link F g.tgt)) (link F h.tgt)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F h.tgt).src) (Eq.trans (src_mul s (link F f.tgt) (link F g.tgt)) (Eq.trans (congrArg (fun x => x * (link F g.tgt).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_link F (dom_all F g.tgt)))))) (congrArg (fun x => f.tgt * g.tgt * x) (src_link F (dom_all F h.tgt)))) (Base.mul_assoc f.tgt g.tgt h.tgt))))⟩; try with_reducible rfl))

abbrev liftTensor : C.Tensor where
  arrMonoid := {
    mul := s.mulArr
    one := (1 : C.Ob).id
    mul_assoc := s.mulArr_assoc
    one_mul f := by
      change s.mulArr (1 : C.Ob).id f = f
      (focus (rewrite [← Link.arr_inj (s.mul s.one (F.link f.src)) (s.mul s.one (F.link f.tgt)),
        arr_mulArr, Link.arr_id_of, tgt_one, id_one, Base.one_mul, s.one_mul, s.one_mul]; rotate_left; exact Eq.symm (src_one s); exact on_iff.mpr ⟨Eq.trans (src_id 1) (Eq.symm (src_one s)), Eq.trans (tgt_id 1) (Eq.symm (src_one s))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mulArr s (Ob.id 1) f) (Eq.trans (congrArg (fun x => x * f.src) (src_id 1)) (Base.one_mul f.src))) (Eq.symm (Eq.trans (src_mul s (one s) (link F f.src)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F f.src).src) (src_one s)) (congrArg (fun x => 1 * x) (src_link F (dom_all F f.src)))) (Base.one_mul f.src)))), Eq.trans (Eq.trans (tgt_mulArr s (Ob.id 1) f) (Eq.trans (congrArg (fun x => x * f.tgt) (tgt_id 1)) (Base.one_mul f.tgt))) (Eq.symm (Eq.trans (src_mul s (one s) (link F f.tgt)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F f.tgt).src) (src_one s)) (congrArg (fun x => 1 * x) (src_link F (dom_all F f.tgt)))) (Base.one_mul f.tgt))))⟩; exact on_iff.mpr ⟨Eq.symm (Eq.trans (src_mul s (one s) (link F f.src)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F f.src).src) (src_one s)) (congrArg (fun x => 1 * x) (src_link F (dom_all F f.src)))) (Base.one_mul f.src))), Eq.symm (Eq.trans (src_mul s (one s) (link F f.tgt)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F f.tgt).src) (src_one s)) (congrArg (fun x => 1 * x) (src_link F (dom_all F f.tgt)))) (Base.one_mul f.tgt)))⟩; try with_reducible rfl))
    mul_one f := by
      change s.mulArr f (1 : C.Ob).id = f
      (focus (rewrite [← Link.arr_inj (s.mul (F.link f.src) s.one) (s.mul (F.link f.tgt) s.one),
        arr_mulArr, Link.arr_id_of, tgt_one, id_one, Base.mul_one, s.mul_one, s.mul_one]; rotate_left; exact Eq.symm (src_one s); exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩; exact on_iff.mpr ⟨Eq.trans (src_id 1) (Eq.symm (src_one s)), Eq.trans (tgt_id 1) (Eq.symm (src_one s))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mulArr s f (Ob.id 1)) (Eq.trans (congrArg (fun x => f.src * x) (src_id 1)) (Base.mul_one f.src))) (Eq.symm (Eq.trans (src_mul s (link F f.src) (one s)) (Eq.trans (Eq.trans (congrArg (fun x => x * (one s).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_one s))) (Base.mul_one f.src)))), Eq.trans (Eq.trans (tgt_mulArr s f (Ob.id 1)) (Eq.trans (congrArg (fun x => f.tgt * x) (tgt_id 1)) (Base.mul_one f.tgt))) (Eq.symm (Eq.trans (src_mul s (link F f.tgt) (one s)) (Eq.trans (Eq.trans (congrArg (fun x => x * (one s).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_one s))) (Base.mul_one f.tgt))))⟩; exact on_iff.mpr ⟨Eq.symm (Eq.trans (src_mul s (link F f.src) (one s)) (Eq.trans (Eq.trans (congrArg (fun x => x * (one s).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_one s))) (Base.mul_one f.src))), Eq.symm (Eq.trans (src_mul s (link F f.tgt) (one s)) (Eq.trans (Eq.trans (congrArg (fun x => x * (one s).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_one s))) (Base.mul_one f.tgt)))⟩; try with_reducible rfl))
  }
  braid := s.swapArr
  src_mul := s.src_mulArr
  tgt_mul := s.tgt_mulArr
  id_one := rfl
  id_mul X Y := by
    change _ = s.mulArr X.id Y.id
    (focus (rewrite [← Link.arr_inj (s.mul (F.link X) (F.link Y)) (s.mul (F.link X) (F.link Y)),
      Link.arr_id_of, arr_mulArr, Link.arr_id_of, Link.arr_id_of, tgt_mul, id_mul]; rotate_left; exact Eq.symm (src_link F (dom_all F Y)); exact Eq.symm (src_link F (dom_all F X)); exact on_iff.mpr ⟨Eq.trans (src_id X) (Eq.symm (src_link F (dom_all F X))), Eq.trans (tgt_id X) (Eq.symm (src_link F (dom_all F X)))⟩; exact on_iff.mpr ⟨Eq.trans (src_id Y) (Eq.symm (src_link F (dom_all F Y))), Eq.trans (tgt_id Y) (Eq.symm (src_link F (dom_all F Y)))⟩; exact Eq.symm (Eq.trans (src_mul s (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y))))); exact on_iff.mpr ⟨Eq.trans (src_id (X * Y)) (Eq.symm (Eq.trans (src_mul s (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))), Eq.trans (tgt_id (X * Y)) (Eq.symm (Eq.trans (src_mul s (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y))))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mulArr s X.id Y.id) (Eq.trans (congrArg (fun x => x * Y.id.src) (src_id X)) (congrArg (fun x => X * x) (src_id Y)))) (Eq.symm (Eq.trans (src_mul s (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))), Eq.trans (Eq.trans (tgt_mulArr s X.id Y.id) (Eq.trans (congrArg (fun x => x * Y.id.tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_id Y)))) (Eq.symm (Eq.trans (src_mul s (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y))))))⟩; try with_reducible rfl))
  comp_mul_comp {f g h k} _ _ := by
    change s.mulArr ((Sheet.Arr.comp f g)) ((Sheet.Arr.comp h k)) = (Sheet.Arr.comp (s.mulArr f h) (s.mulArr g k))
    (focus (rewrite [← Link.arr_inj (s.mul (F.link g.src) (F.link k.src))
      (s.mul (F.link f.tgt) (F.link h.tgt)),
      Link.arr_comp _ (s.mul (F.link f.src) (F.link h.src)),
      arr_mulArr, arr_mulArr, arr_mulArr, Link.arr_comp _ (F.link f.src),
      Link.arr_comp _ (F.link h.src), comp_mul_comp]; rotate_left; exact Eq.trans (Eq.trans (Link.tgt_arr (link F g.src) (link F f.src) g) (tgt_link F (dom_all F f.src))) (Eq.symm (Eq.trans (Link.src_arr (link F f.src) (link F f.tgt) f) (tgt_link F (dom_all F f.src)))); exact Eq.trans (Eq.trans (Link.tgt_arr (link F k.src) (link F h.src) k) (tgt_link F (dom_all F h.src))) (Eq.symm (Eq.trans (Link.src_arr (link F h.src) (link F h.tgt) h) (tgt_link F (dom_all F h.src)))); (expose_names; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F k.src)), Eq.trans h_2 (Eq.symm (src_link F (dom_all F h.src)))⟩); exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F h.src)), Eq.symm (src_link F (dom_all F h.tgt))⟩; (expose_names; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F g.src)), Eq.trans h_1 (Eq.symm (src_link F (dom_all F f.src)))⟩); exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩; (expose_names; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F g.src)), Eq.trans h_1 (Eq.symm (src_link F (dom_all F f.src)))⟩); (expose_names; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F k.src)), Eq.trans h_2 (Eq.symm (src_link F (dom_all F h.src)))⟩); exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F h.src)), Eq.symm (src_link F (dom_all F h.tgt))⟩; exact on_iff.mpr ⟨Eq.trans (src_comp f g) (Eq.symm (src_link F (dom_all F g.src))), Eq.trans (tgt_comp f g) (Eq.symm (src_link F (dom_all F f.tgt)))⟩; exact on_iff.mpr ⟨Eq.trans (src_comp h k) (Eq.symm (src_link F (dom_all F k.src))), Eq.trans (tgt_comp h k) (Eq.symm (src_link F (dom_all F h.tgt)))⟩; (expose_names; exact on_iff.mpr ⟨Eq.trans (src_mulArr s g k) (Eq.symm (Eq.trans (src_mul s (link F g.src) (link F k.src)) (Eq.trans (congrArg (fun x => x * (link F k.src).src) (src_link F (dom_all F g.src))) (congrArg (fun x => g.src * x) (src_link F (dom_all F k.src)))))), Eq.trans (Eq.trans (tgt_mulArr s g k) (Eq.trans (congrArg (fun x => x * k.tgt) h_1) (congrArg (fun x => f.src * x) h_2))) (Eq.symm (Eq.trans (src_mul s (link F f.src) (link F h.src)) (Eq.trans (congrArg (fun x => x * (link F h.src).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F h.src))))))⟩); exact on_iff.mpr ⟨Eq.trans (src_mulArr s f h) (Eq.symm (Eq.trans (src_mul s (link F f.src) (link F h.src)) (Eq.trans (congrArg (fun x => x * (link F h.src).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F h.src)))))), Eq.trans (tgt_mulArr s f h) (Eq.symm (Eq.trans (src_mul s (link F f.tgt) (link F h.tgt)) (Eq.trans (congrArg (fun x => x * (link F h.tgt).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_link F (dom_all F h.tgt))))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mulArr s (f.comp g) (h.comp k)) (Eq.trans (congrArg (fun x => x * (h.comp k).src) (src_comp f g)) (congrArg (fun x => g.src * x) (src_comp h k)))) (Eq.symm (Eq.trans (src_mul s (link F g.src) (link F k.src)) (Eq.trans (congrArg (fun x => x * (link F k.src).src) (src_link F (dom_all F g.src))) (congrArg (fun x => g.src * x) (src_link F (dom_all F k.src)))))), Eq.trans (Eq.trans (tgt_mulArr s (f.comp g) (h.comp k)) (Eq.trans (congrArg (fun x => x * (h.comp k).tgt) (tgt_comp f g)) (congrArg (fun x => f.tgt * x) (tgt_comp h k)))) (Eq.symm (Eq.trans (src_mul s (link F f.tgt) (link F h.tgt)) (Eq.trans (congrArg (fun x => x * (link F h.tgt).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_link F (dom_all F h.tgt))))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (mulArr s f h) (mulArr s g k)) (src_mulArr s g k)) (Eq.symm (Eq.trans (src_mul s (link F g.src) (link F k.src)) (Eq.trans (congrArg (fun x => x * (link F k.src).src) (src_link F (dom_all F g.src))) (congrArg (fun x => g.src * x) (src_link F (dom_all F k.src)))))), Eq.trans (Eq.trans (tgt_comp (mulArr s f h) (mulArr s g k)) (tgt_mulArr s f h)) (Eq.symm (Eq.trans (src_mul s (link F f.tgt) (link F h.tgt)) (Eq.trans (congrArg (fun x => x * (link F h.tgt).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_link F (dom_all F h.tgt))))))⟩; try with_reducible rfl))
  addMul {f g} _ h := by
    change s.mulArr (f + g) h = s.mulArr f h + s.mulArr g h
    (focus (rewrite [← Link.arr_inj (s.mul (F.link g.src) (F.link h.src))
      (s.mul (F.link g.tgt) (F.link h.tgt)),
      Link.arr_add, arr_mulArr, arr_mulArr, arr_mulArr, Link.arr_add, add_mul_arr]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Eq.trans (Link.src_arr (link F g.src) (link F g.tgt) f) (tgt_link F (dom_all F g.src))) (Eq.symm (Eq.trans (Link.src_arr (link F g.src) (link F g.tgt) g) (tgt_link F (dom_all F g.src)))), Eq.trans (Eq.trans (Link.tgt_arr (link F g.src) (link F g.tgt) f) (tgt_link F (dom_all F g.tgt))) (Eq.symm (Eq.trans (Link.tgt_arr (link F g.src) (link F g.tgt) g) (tgt_link F (dom_all F g.tgt))))⟩; (expose_names; exact on_iff.mpr ⟨Eq.trans (par_iff.mp h_1).left (Eq.symm (src_link F (dom_all F g.src))), Eq.trans (par_iff.mp h_1).right (Eq.symm (src_link F (dom_all F g.tgt)))⟩); exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F g.src)), Eq.symm (src_link F (dom_all F g.tgt))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F g.src)), Eq.symm (src_link F (dom_all F g.tgt))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F h.src)), Eq.symm (src_link F (dom_all F h.tgt))⟩; (expose_names; exact on_iff.mpr ⟨Eq.trans (par_iff.mp h_1).left (Eq.symm (src_link F (dom_all F g.src))), Eq.trans (par_iff.mp h_1).right (Eq.symm (src_link F (dom_all F g.tgt)))⟩); exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F h.src)), Eq.symm (src_link F (dom_all F h.tgt))⟩; (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_add f g) (par_iff.mp h_1).left) (Eq.symm (src_link F (dom_all F g.src))), Eq.trans (Eq.trans (tgt_add f g) (par_iff.mp h_1).right) (Eq.symm (src_link F (dom_all F g.tgt)))⟩); exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F h.src)), Eq.symm (src_link F (dom_all F h.tgt))⟩; (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mulArr s f h) (congrArg (fun x => x * h.src) (par_iff.mp h_1).left)) (Eq.symm (Eq.trans (src_mul s (link F g.src) (link F h.src)) (Eq.trans (congrArg (fun x => x * (link F h.src).src) (src_link F (dom_all F g.src))) (congrArg (fun x => g.src * x) (src_link F (dom_all F h.src)))))), Eq.trans (Eq.trans (tgt_mulArr s f h) (congrArg (fun x => x * h.tgt) (par_iff.mp h_1).right)) (Eq.symm (Eq.trans (src_mul s (link F g.tgt) (link F h.tgt)) (Eq.trans (congrArg (fun x => x * (link F h.tgt).src) (src_link F (dom_all F g.tgt))) (congrArg (fun x => g.tgt * x) (src_link F (dom_all F h.tgt))))))⟩); exact on_iff.mpr ⟨Eq.trans (src_mulArr s g h) (Eq.symm (Eq.trans (src_mul s (link F g.src) (link F h.src)) (Eq.trans (congrArg (fun x => x * (link F h.src).src) (src_link F (dom_all F g.src))) (congrArg (fun x => g.src * x) (src_link F (dom_all F h.src)))))), Eq.trans (tgt_mulArr s g h) (Eq.symm (Eq.trans (src_mul s (link F g.tgt) (link F h.tgt)) (Eq.trans (congrArg (fun x => x * (link F h.tgt).src) (src_link F (dom_all F g.tgt))) (congrArg (fun x => g.tgt * x) (src_link F (dom_all F h.tgt))))))⟩; (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mulArr s (f + g) h) (congrArg (fun x => x * h.src) (Eq.trans (src_add f g) (par_iff.mp h_1).left))) (Eq.symm (Eq.trans (src_mul s (link F g.src) (link F h.src)) (Eq.trans (congrArg (fun x => x * (link F h.src).src) (src_link F (dom_all F g.src))) (congrArg (fun x => g.src * x) (src_link F (dom_all F h.src)))))), Eq.trans (Eq.trans (tgt_mulArr s (f + g) h) (congrArg (fun x => x * h.tgt) (Eq.trans (tgt_add f g) (par_iff.mp h_1).right))) (Eq.symm (Eq.trans (src_mul s (link F g.tgt) (link F h.tgt)) (Eq.trans (congrArg (fun x => x * (link F h.tgt).src) (src_link F (dom_all F g.tgt))) (congrArg (fun x => g.tgt * x) (src_link F (dom_all F h.tgt))))))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_add (mulArr s f h) (mulArr s g h)) (Eq.trans (src_mulArr s f h) (congrArg (fun x => x * h.src) (par_iff.mp h_1).left))) (Eq.symm (Eq.trans (src_mul s (link F g.src) (link F h.src)) (Eq.trans (congrArg (fun x => x * (link F h.src).src) (src_link F (dom_all F g.src))) (congrArg (fun x => g.src * x) (src_link F (dom_all F h.src)))))), Eq.trans (Eq.trans (tgt_add (mulArr s f h) (mulArr s g h)) (Eq.trans (tgt_mulArr s f h) (congrArg (fun x => x * h.tgt) (par_iff.mp h_1).right))) (Eq.symm (Eq.trans (src_mul s (link F g.tgt) (link F h.tgt)) (Eq.trans (congrArg (fun x => x * (link F h.tgt).src) (src_link F (dom_all F g.tgt))) (congrArg (fun x => g.tgt * x) (src_link F (dom_all F h.tgt))))))⟩); try with_reducible rfl))
  braid_on _ _ := by (expose_names; exact on_iff.mpr ⟨src_swapArr s x x_1, tgt_swapArr s x x_1⟩)
  braid_braid X Y := by
    (focus (rewrite [← Link.arr_inj (s.mul (F.link Y) (F.link X)) (s.mul (F.link Y) (F.link X)),
      Link.arr_comp _ (s.mul (F.link X) (F.link Y)),
      arr_swapArr, arr_swapArr, Link.arr_id_of, swap_swap, tgt_mul]; rotate_left; exact Eq.symm (Eq.trans (src_mul s (link F Y) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F Y))) (congrArg (fun x => Y * x) (src_link F (dom_all F X))))); exact Eq.symm (src_link F (dom_all F Y)); exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (src_link F (dom_all F Y)); exact on_iff.mpr ⟨Eq.trans (src_swapArr s Y X) (Eq.symm (Eq.trans (src_mul s (link F Y) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F Y))) (congrArg (fun x => Y * x) (src_link F (dom_all F X)))))), Eq.trans (tgt_swapArr s Y X) (Eq.symm (Eq.trans (src_mul s (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y))))))⟩; exact on_iff.mpr ⟨Eq.trans (src_swapArr s X Y) (Eq.symm (Eq.trans (src_mul s (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))), Eq.trans (tgt_swapArr s X Y) (Eq.symm (Eq.trans (src_mul s (link F Y) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F Y))) (congrArg (fun x => Y * x) (src_link F (dom_all F X))))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (swapArr s X Y) (swapArr s Y X)) (src_swapArr s Y X)) (Eq.symm (Eq.trans (src_mul s (link F Y) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F Y))) (congrArg (fun x => Y * x) (src_link F (dom_all F X)))))), Eq.trans (Eq.trans (tgt_comp (swapArr s X Y) (swapArr s Y X)) (tgt_swapArr s X Y)) (Eq.symm (Eq.trans (src_mul s (link F Y) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F Y))) (congrArg (fun x => Y * x) (src_link F (dom_all F X))))))⟩; exact on_iff.mpr ⟨Eq.trans (src_id (Y * X)) (Eq.symm (Eq.trans (src_mul s (link F Y) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F Y))) (congrArg (fun x => Y * x) (src_link F (dom_all F X)))))), Eq.trans (tgt_id (Y * X)) (Eq.symm (Eq.trans (src_mul s (link F Y) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F Y))) (congrArg (fun x => Y * x) (src_link F (dom_all F X))))))⟩; try with_reducible rfl))
  braid_nat f g := by
    change (Sheet.Arr.comp (s.swapArr _ _) (s.mulArr f g)) = (Sheet.Arr.comp (s.mulArr g f) (s.swapArr _ _))
    (focus (rewrite [← Link.arr_inj (s.mul (F.link f.src) (F.link g.src))
      (s.mul (F.link g.tgt) (F.link f.tgt)),
      Link.arr_comp _ (s.mul (F.link f.tgt) (F.link g.tgt)),
      Link.arr_comp _ (s.mul (F.link g.src) (F.link f.src)),
      arr_swapArr, arr_swapArr, arr_mulArr, arr_mulArr,
      swap_nat_of_tgt, Link.src_arr, Link.src_arr]; rotate_left; exact Eq.trans (Eq.trans (Link.tgt_arr (link F f.src) (link F f.tgt) f) (tgt_link F (dom_all F f.tgt))) (Eq.symm (tgt_link F (dom_all F f.tgt))); exact Eq.trans (Eq.trans (Link.tgt_arr (link F g.src) (link F g.tgt) g) (tgt_link F (dom_all F g.tgt))) (Eq.symm (tgt_link F (dom_all F g.tgt))); exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F g.src)), Eq.symm (src_link F (dom_all F g.tgt))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F g.src)), Eq.symm (src_link F (dom_all F g.tgt))⟩; exact Eq.symm (src_link F (dom_all F f.src)); exact Eq.symm (src_link F (dom_all F g.src)); exact Eq.symm (src_link F (dom_all F f.tgt)); exact Eq.symm (src_link F (dom_all F g.tgt)); exact on_iff.mpr ⟨Eq.trans (src_swapArr s f.src g.src) (Eq.symm (Eq.trans (src_mul s (link F f.src) (link F g.src)) (Eq.trans (congrArg (fun x => x * (link F g.src).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F g.src)))))), Eq.trans (tgt_swapArr s f.src g.src) (Eq.symm (Eq.trans (src_mul s (link F g.src) (link F f.src)) (Eq.trans (congrArg (fun x => x * (link F f.src).src) (src_link F (dom_all F g.src))) (congrArg (fun x => g.src * x) (src_link F (dom_all F f.src))))))⟩; exact on_iff.mpr ⟨Eq.trans (src_mulArr s g f) (Eq.symm (Eq.trans (src_mul s (link F g.src) (link F f.src)) (Eq.trans (congrArg (fun x => x * (link F f.src).src) (src_link F (dom_all F g.src))) (congrArg (fun x => g.src * x) (src_link F (dom_all F f.src)))))), Eq.trans (tgt_mulArr s g f) (Eq.symm (Eq.trans (src_mul s (link F g.tgt) (link F f.tgt)) (Eq.trans (congrArg (fun x => x * (link F f.tgt).src) (src_link F (dom_all F g.tgt))) (congrArg (fun x => g.tgt * x) (src_link F (dom_all F f.tgt))))))⟩; exact on_iff.mpr ⟨Eq.trans (src_mulArr s f g) (Eq.symm (Eq.trans (src_mul s (link F f.src) (link F g.src)) (Eq.trans (congrArg (fun x => x * (link F g.src).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F g.src)))))), Eq.trans (tgt_mulArr s f g) (Eq.symm (Eq.trans (src_mul s (link F f.tgt) (link F g.tgt)) (Eq.trans (congrArg (fun x => x * (link F g.tgt).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_link F (dom_all F g.tgt))))))⟩; exact on_iff.mpr ⟨Eq.trans (src_swapArr s f.tgt g.tgt) (Eq.symm (Eq.trans (src_mul s (link F f.tgt) (link F g.tgt)) (Eq.trans (congrArg (fun x => x * (link F g.tgt).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_link F (dom_all F g.tgt)))))), Eq.trans (tgt_swapArr s f.tgt g.tgt) (Eq.symm (Eq.trans (src_mul s (link F g.tgt) (link F f.tgt)) (Eq.trans (congrArg (fun x => x * (link F f.tgt).src) (src_link F (dom_all F g.tgt))) (congrArg (fun x => g.tgt * x) (src_link F (dom_all F f.tgt))))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (swapArr s f.tgt g.tgt) (mulArr s f g)) (src_mulArr s f g)) (Eq.symm (Eq.trans (src_mul s (link F f.src) (link F g.src)) (Eq.trans (congrArg (fun x => x * (link F g.src).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F g.src)))))), Eq.trans (Eq.trans (tgt_comp (swapArr s f.tgt g.tgt) (mulArr s f g)) (tgt_swapArr s f.tgt g.tgt)) (Eq.symm (Eq.trans (src_mul s (link F g.tgt) (link F f.tgt)) (Eq.trans (congrArg (fun x => x * (link F f.tgt).src) (src_link F (dom_all F g.tgt))) (congrArg (fun x => g.tgt * x) (src_link F (dom_all F f.tgt))))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (mulArr s g f) (swapArr s f.src g.src)) (src_swapArr s f.src g.src)) (Eq.symm (Eq.trans (src_mul s (link F f.src) (link F g.src)) (Eq.trans (congrArg (fun x => x * (link F g.src).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F g.src)))))), Eq.trans (Eq.trans (tgt_comp (mulArr s g f) (swapArr s f.src g.src)) (tgt_mulArr s g f)) (Eq.symm (Eq.trans (src_mul s (link F g.tgt) (link F f.tgt)) (Eq.trans (congrArg (fun x => x * (link F f.tgt).src) (src_link F (dom_all F g.tgt))) (congrArg (fun x => g.tgt * x) (src_link F (dom_all F f.tgt))))))⟩; try with_reducible rfl))
  braid_mul X Y Z := by
    change _ = (Sheet.Arr.comp (s.mulArr (s.swapArr X Z) Y.id) (s.mulArr X.id (s.swapArr Y Z)))
    (focus (rewrite [← Link.arr_inj (s.mul (s.mul (F.link X) (F.link Y)) (F.link Z))
      (s.mul (F.link Z) (s.mul (F.link X) (F.link Y))),
      arr_swapArr, tgt_mul,
      ← s.mul_assoc,
      Link.arr_comp _ (s.mul (s.mul (F.link X) (F.link Z)) (F.link Y)),
      arr_mulArr, s.mul_assoc, s.mul_assoc, arr_mulArr, arr_swapArr, arr_swapArr,
      Link.arr_id_of, Link.arr_id_of, swap_mul_left]; rotate_left; exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (src_link F (dom_all F Y)); exact Eq.symm (src_link F (dom_all F Y)); exact Eq.symm (src_link F (dom_all F Z)); exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (src_link F (dom_all F Z)); exact on_iff.mpr ⟨Eq.trans (src_id X) (Eq.symm (src_link F (dom_all F X))), Eq.trans (tgt_id X) (Eq.symm (src_link F (dom_all F X)))⟩; exact on_iff.mpr ⟨Eq.trans (src_swapArr s Y Z) (Eq.symm (Eq.trans (src_mul s (link F Y) (link F Z)) (Eq.trans (congrArg (fun x => x * (link F Z).src) (src_link F (dom_all F Y))) (congrArg (fun x => Y * x) (src_link F (dom_all F Z)))))), Eq.trans (tgt_swapArr s Y Z) (Eq.symm (Eq.trans (src_mul s (link F Z) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F Z))) (congrArg (fun x => Z * x) (src_link F (dom_all F Y))))))⟩; exact on_iff.mpr ⟨Eq.trans (src_swapArr s X Z) (Eq.symm (Eq.trans (src_mul s (link F X) (link F Z)) (Eq.trans (congrArg (fun x => x * (link F Z).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Z)))))), Eq.trans (tgt_swapArr s X Z) (Eq.symm (Eq.trans (src_mul s (link F Z) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F Z))) (congrArg (fun x => Z * x) (src_link F (dom_all F X))))))⟩; exact on_iff.mpr ⟨Eq.trans (src_id Y) (Eq.symm (src_link F (dom_all F Y))), Eq.trans (tgt_id Y) (Eq.symm (src_link F (dom_all F Y)))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mulArr s X.id (swapArr s Y Z)) (Eq.trans (congrArg (fun x => x * (swapArr s Y Z).src) (src_id X)) (congrArg (fun x => X * x) (src_swapArr s Y Z)))) (Eq.symm (Eq.trans (src_mul s (mul s (link F X) (link F Y)) (link F Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F Z).src) (Eq.trans (src_mul s (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (congrArg (fun x => X * Y * x) (src_link F (dom_all F Z)))) (Base.mul_assoc X Y Z)))), Eq.trans (Eq.trans (tgt_mulArr s X.id (swapArr s Y Z)) (Eq.trans (congrArg (fun x => x * (swapArr s Y Z).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_swapArr s Y Z)))) (Eq.symm (Eq.trans (src_mul s (mul s (link F X) (link F Z)) (link F Y)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F Y).src) (Eq.trans (src_mul s (link F X) (link F Z)) (Eq.trans (congrArg (fun x => x * (link F Z).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Z)))))) (congrArg (fun x => X * Z * x) (src_link F (dom_all F Y)))) (Base.mul_assoc X Z Y))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mulArr s (swapArr s X Z) Y.id) (Eq.trans (Eq.trans (congrArg (fun x => x * Y.id.src) (src_swapArr s X Z)) (congrArg (fun x => X * Z * x) (src_id Y))) (Base.mul_assoc X Z Y))) (Eq.symm (Eq.trans (src_mul s (mul s (link F X) (link F Z)) (link F Y)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F Y).src) (Eq.trans (src_mul s (link F X) (link F Z)) (Eq.trans (congrArg (fun x => x * (link F Z).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Z)))))) (congrArg (fun x => X * Z * x) (src_link F (dom_all F Y)))) (Base.mul_assoc X Z Y)))), Eq.trans (Eq.trans (tgt_mulArr s (swapArr s X Z) Y.id) (Eq.trans (Eq.trans (congrArg (fun x => x * Y.id.tgt) (tgt_swapArr s X Z)) (congrArg (fun x => Z * X * x) (tgt_id Y))) (Base.mul_assoc Z X Y))) (Eq.symm (Eq.trans (src_mul s (mul s (link F Z) (link F X)) (link F Y)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F Y).src) (Eq.trans (src_mul s (link F Z) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F Z))) (congrArg (fun x => Z * x) (src_link F (dom_all F X)))))) (congrArg (fun x => Z * X * x) (src_link F (dom_all F Y)))) (Base.mul_assoc Z X Y))))⟩; exact Eq.symm (Eq.trans (src_mul s (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y))))); exact Eq.symm (src_link F (dom_all F Z)); exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_swapArr s (X * Y) Z) (Base.mul_assoc X Y Z)) (Eq.symm (Eq.trans (src_mul s (mul s (link F X) (link F Y)) (link F Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F Z).src) (Eq.trans (src_mul s (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (congrArg (fun x => X * Y * x) (src_link F (dom_all F Z)))) (Base.mul_assoc X Y Z)))), Eq.trans (tgt_swapArr s (X * Y) Z) (Eq.symm (Eq.trans (src_mul s (link F Z) (mul s (link F X) (link F Y))) (Eq.trans (congrArg (fun x => x * (mul s (link F X) (link F Y)).src) (src_link F (dom_all F Z))) (congrArg (fun x => Z * x) (Eq.trans (src_mul s (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (mulArr s (swapArr s X Z) Y.id) (mulArr s X.id (swapArr s Y Z))) (Eq.trans (src_mulArr s X.id (swapArr s Y Z)) (Eq.trans (congrArg (fun x => x * (swapArr s Y Z).src) (src_id X)) (congrArg (fun x => X * x) (src_swapArr s Y Z))))) (Eq.symm (Eq.trans (src_mul s (mul s (link F X) (link F Y)) (link F Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F Z).src) (Eq.trans (src_mul s (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (congrArg (fun x => X * Y * x) (src_link F (dom_all F Z)))) (Base.mul_assoc X Y Z)))), Eq.trans (Eq.trans (tgt_comp (mulArr s (swapArr s X Z) Y.id) (mulArr s X.id (swapArr s Y Z))) (Eq.trans (tgt_mulArr s (swapArr s X Z) Y.id) (Eq.trans (Eq.trans (congrArg (fun x => x * Y.id.tgt) (tgt_swapArr s X Z)) (congrArg (fun x => Z * X * x) (tgt_id Y))) (Base.mul_assoc Z X Y)))) (Eq.symm (Eq.trans (src_mul s (link F Z) (mul s (link F X) (link F Y))) (Eq.trans (congrArg (fun x => x * (mul s (link F X) (link F Y)).src) (src_link F (dom_all F Z))) (congrArg (fun x => Z * x) (Eq.trans (src_mul s (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))))))⟩; try with_reducible rfl))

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
  dom_one := by exact dom_all F 1
  dom_mul _ _ := by (expose_names; exact dom_all F (X * Y))
  unit := 1
  split X Y := (F.ob X * F.ob Y).id
  unit_on := by exact on_iff.mpr ⟨Eq.trans src_one (Eq.symm one), tgt_one⟩
  split_on _ _ := by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_id (F.ob x * F.ob x_1)) (Eq.symm (mul x x_1)), tgt_id (F.ob x * F.ob x_1)⟩)
  unit_iso := by exact iso_one
  split_iso _ _ _ _ := by (expose_names; exact iso_id (F.ob x * F.ob x_1))
  split_one_mul _ _ := by simp [one]
  split_mul_one _ _ := by simp [one]
  split_assoc _ _ _ _ _ _ := by simp [mul, ← id_mul, Base.mul_assoc]

theorem strictSplits_liftable
    (a : ∀ f g : C.Arr, ∃ h, ((Sheet.Arr.On h (f.src * g.src) (f.tgt * g.tgt))) ∧ F.arr h = F.arr f * F.arr g)
    (b : ∀ X Y, ∃ h, ((Sheet.Arr.On h (X * Y) (Y * X))) ∧ F.arr h = (F.ob X).swap (F.ob Y)) :
    (F.strictSplits one mul).Liftable := by
  have inv_id (Z : D.Ob) : Z.id.inv = Z.id :=
    (iso_id Z).inv_eq_of_right rfl (by simp)
  constructor
  · intro f g; simpa [strictSplits, inv_id] using a f g
  · intro X Y; simpa [strictSplits, inv_id] using b X Y

theorem strictSplits_strictMul [F.Faithful] [(F.strictSplits one mul).Liftable] :
    letI := (F.strictSplits one mul).liftTensor
    let := (F.strictSplits one mul).liftSym
    F.StrictMul :=
  let := (F.strictSplits one mul).liftTensor
  let := (F.strictSplits one mul).liftSym
  ⟨rfl, fun _ _ _ _ => rfl⟩
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end
