import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Cells

-- Four-shore argument from the public FiveFlow eleven-cut route.
open Finset CanonicalFlowPartitionSwitchingAux
open scoped Classical
namespace FourShore
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (c : E → Fin 4) (Z : Finset V)

structure World (m : M → V) (s : C → Finset V) (F : M → Finset V) (D : C → Finset M) : Prop where
  H : Hyp t h c Z
  W : Config t h c Z m s
  fl : ∀ z, 11 ≤ (F z).card
  fm : ∀ z, m z ∈ F z
  fr : ∀ z, RC t h c (F z)
  fd : ∀ z w, z ≠ w → Disjoint (F z) (F w)
  ds : ∀ i, (D i).card ≤ 2
  fix : ∀ z i, z ∉ D i → ∀ v ∈ F z, (v ∈ s i ↔ sig z i = true)

variable {t h : E → V} {c : E → Fin 4} {Z : Finset V} {m : M → V} {s : C → Finset V}
  {F : M → Finset V} {D : C → Finset M}

omit [Fintype V] [DecidableEq E] in
lemma mark_card (W : Config t h c Z m s) (S : Finset V) (l : Finset M)
    (mem : ∀ z, m z ∈ S ↔ z ∈ l) : (Z ∩ S).card = l.card := by
  have eq : Z ∩ S = l.image m := by
    ext v
    rw [mem_inter, W.onto, mem_image]
    constructor
    · rintro ⟨⟨z,rfl⟩,h'⟩
      exact ⟨z,(mem z).mp h',rfl⟩
    · rintro ⟨z,h',rfl⟩
      exact ⟨⟨z,rfl⟩,(mem z).mpr h'⟩
  rw [eq, card_image_of_injective _ W.inj]

omit [DecidableEq E] in
lemma side_mark (W : Config t h c Z m s) (i : C) (z w : M) :
    m w ∈ side s i z ↔ sig w i = sig z i := by
  rw [side_mem, W.code]
  cases sig w i <;> cases sig z i <;> simp

omit [DecidableEq E] in
lemma cell_count (W : Config t h c Z m s) (i j : C) (z : M) :
    (Z ∩ cell s i j z).card = (group i j z).card := by
  apply mark_card W
  intro w
  simp only [cell, mem_inter, side_mark W, group, mem_filter, mem_univ, true_and]

omit [DecidableEq E] in
lemma other_count (W : Config t h c Z m s) (i j : C) (z : M) :
    (Z ∩ other s i j z).card = (anti i j z).card := by
  apply mark_card W
  intro w
  simp [other, side_mark W, anti, not_or]

omit [DecidableEq E] in
lemma wing_count (W : Config t h c Z m s) (i j : C) (z : M) :
    (Z ∩ wing s i j z).card = (left i j z).card := by
  apply mark_card W
  intro w
  simp [wing, side_mark W, left, and_comm]

omit [DecidableEq E] in
lemma side_count (W : Config t h c Z m s) {i j : C} (hij : i ≠ j) (z : M) :
    (Z ∩ side s j z).card = 3 := by
  have eq : (Z ∩ side s j z) = (Z ∩ cell s i j z) ∪ (Z ∩ wing s i j z) := by
    ext
    simp only [wing, cell, mem_inter, mem_union, mem_sdiff]
    tauto
  have ds : Disjoint (Z ∩ cell s i j z) (Z ∩ wing s i j z) := by
    rw [disjoint_left]
    intro v hv h'
    exact (mem_sdiff.mp (mem_inter.mp h').2).2 (mem_inter.mp (mem_inter.mp hv).2).1
  rw [eq, card_union_of_disjoint ds, cell_count W, wing_count W]
  exact (sizes i j hij z).2.1

omit [DecidableEq E] in
lemma side_rc (W : Config t h c Z m s) (i : C) (z : M) :
    RC t h c (side s i z) := by
  unfold side
  split
  · exact W.closed i
  · exact rc_inv _ _ _ (W.closed i)

omit [DecidableEq E] in
lemma side_size (W : Config t h c Z m s) (i : C) (z : M) :
    (Cut t h (side s i z)).card = 11 := by
  unfold side
  split
  · exact W.size i
  · rw [cut_comp, W.size]

lemma same_cell {i j : C} {z w : M} (hw : w ∈ group i j z) :
    cell s i j w = cell s i j z ∧ other s i j w = other s i j z ∧
    group i j w = group i j z := by
  obtain ⟨_,a,b⟩ := mem_filter.mp hw
  simp only [cell, other, side, group, a, b, and_self]

lemma diff_cell {i j : C} {z w : M} (hw : w ∈ anti i j z) :
    cell s i j w = other s i j z ∧ other s i j w = cell s i j z := by
  obtain ⟨_,a,b⟩ := mem_filter.mp hw
  have e (k : C) (d : sig w k ≠ sig z k) : side s k w = univ \ side s k z := by
    ext
    simp only [mem_sdiff, mem_univ, true_and, side_mem]
    cases h1 : sig w k <;> cases h2 : sig z k <;> simp_all
  unfold other cell
  rw [e i a, e j b]
  constructor <;> ext <;> simp only [mem_inter, mem_sdiff, mem_univ, mem_union] <;> tauto

end FourShore
