import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Pattern

-- Four-shore argument from the public FiveFlow eleven-cut route.
open Finset CanonicalFlowPartitionSwitchingAux
open scoped Classical
namespace FourShore
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (c : E → Fin 4) (Z : Finset V)

def bridge (X Y : Finset V) : Finset E := univ.filter fun e =>
   (t e ∈ X ∧ h e ∈ Y) ∨ (t e ∈ Y ∧ h e ∈ X)

omit [Fintype V] [DecidableEq E] in
lemma br_mem {X Y : Finset V} {e : E} : e ∈ bridge t h X Y ↔
    (t e ∈ X ∧ h e ∈ Y) ∨ (t e ∈ Y ∧ h e ∈ X) := by simp [bridge]

omit [Fintype V] [DecidableEq E] in
lemma br_swap (X Y : Finset V) : bridge t h X Y = bridge t h Y X := by
  ext e
  rw [br_mem, br_mem, or_comm]

omit [Fintype V] [DecidableEq E] in
lemma cut_mem {X : Finset V} {e : E} :
    e ∈ Cut t h X ↔ ¬ (t e ∈ X ↔ h e ∈ X) := by simp [Cut]

lemma cross_id (X Y : Finset V) :
    (Cut t h X).card + (Cut t h Y).card =
      (Cut t h (X \ Y)).card + (Cut t h (Y \ X)).card +
        2 * (bridge t h (X ∩ Y) (univ \ (X ∪ Y))).card := by
  have conv (A : Finset E) : A.card = ∑ e : E, if e ∈ A then 1 else 0 := by simp
  simp only [conv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [cut_mem, br_mem, mem_sdiff, mem_inter, mem_univ, true_and, mem_union]
  by_cases a : t e ∈ X <;> by_cases b : h e ∈ X <;> by_cases d : t e ∈ Y <;>
    by_cases g : h e ∈ Y <;> simp [a,b,d,g]

omit [DecidableEq E] in
lemma cut_comp (X : Finset V) : Cut t h (univ \ X) = Cut t h X := by
  ext
  simp [cut_mem]
  tauto

lemma opp_id (X Y : Finset V) :
    (Cut t h X).card + (Cut t h Y).card =
      (Cut t h (X ∩ Y)).card + (Cut t h (univ \ (X ∪ Y))).card +
        2 * (bridge t h (X \ Y) (Y \ X)).card := by
  have e := cross_id t h X (univ \ Y)
  rw [cut_comp] at e
  rw [show X \ (univ \ Y) = X ∩ Y by ext; simp,
      show (univ \ Y) \ X = univ \ (X ∪ Y) by ext; simp; tauto,
      show X ∩ (univ \ Y) = X \ Y by ext; simp,
      show univ \ (X ∪ (univ \ Y)) = Y \ X by ext; simp; tauto] at e
  exact e

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma rc_cap {X Y : Finset V} (a : RC t h c X) (b : RC t h c Y) : RC t h c (X ∩ Y) :=
  fun e h1 => by simp only [mem_inter, a e h1, b e h1]

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma rc_sub {X Y : Finset V} (a : RC t h c X) (b : RC t h c Y) : RC t h c (X \ Y) :=
  fun e h1 => by simp only [mem_sdiff, a e h1, b e h1]

omit [Fintype E] [DecidableEq E] in
lemma rc_inv {X : Finset V} (a : RC t h c X) : RC t h c (univ \ X) :=
  fun e h1 => by simp only [mem_sdiff, mem_univ, a e h1]

omit [Fintype E] [DecidableEq E] in
lemma rc_opp {X Y : Finset V} (a : RC t h c X) (b : RC t h c Y) : RC t h c (univ \ (X ∪ Y)) :=
  fun e h1 => by simp only [mem_sdiff, mem_univ, mem_union, a e h1, b e h1]

lemma cut_split {X Y : Finset V} (s : X ⊆ Y) :
    (Cut t h X).card + (Cut t h (Y \ X)).card =
      (Cut t h Y).card + 2 * (bridge t h X (Y \ X)).card := by
  have h1 := opp_id t h X (Y \ X)
  rw [←cut_comp t h Y]
  have h2 : X ∩ (Y \ X) = ∅ := by ext; simp
  have h3 : X ∪ (Y \ X) = Y := union_sdiff_of_subset s
  have h4 : X \ (Y \ X) = X := by ext; simp; tauto
  have h5 : (Y \ X) \ X = Y \ X := by ext; simp
  rw [h2,h3,h4,h5] at h1
  simpa [show Cut t h ∅ = ∅ by simp [Cut]] using h1

end FourShore
