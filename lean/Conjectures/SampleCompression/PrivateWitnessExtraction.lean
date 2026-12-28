import Mathlib

namespace SCWitnessBasis

open Finset
open scoped Classical
abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Row (X : Type) := X → Bool
abbrev Learner (X : Type) := Sample X → Row X

def VC (X : Type) (H : Set (Row X)) (d : ℕ) : Prop :=
  ∀ D : Finset X, (∀ f : Row X, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d

variable {X : Type} {H : Set (Row X)} {S K B : Sample X}

def Hits (h : Row X) (p : X × Bool) : Prop := h p.1 = p.2

def Fits (h : Row X) (D : Sample X) : Prop :=
  ∀ x b, (x,b) ∈ D → h x = b

def Realized (G : Set (Row X)) (D : Sample X) : Prop :=
  ∃ h ∈ G, Fits h D

def Consistent (G : Set (Row X)) (L : Learner X) : Prop :=
  ∀ U, Realized G U → L U ∈ G ∧ Fits (L U) U

def Private (G : Set (Row X)) (A D : Sample X) : Prop :=
  ∀ p ∈ D, ∃ h ∈ G, Fits h A ∧ (∀ q ∈ D, q ≠ p → Hits h q) ∧ ¬ Hits h p

def Forces (G : Set (Row X)) (A D : Sample X) : Prop :=
  ∀ h ∈ G, Fits h A → Fits h D

lemma restrict {h : Row X} (hs : Fits h S) (hu : K ⊆ S) : Fits h K :=
  fun x b hx => hs x b (hu hx)

lemma hit {h : Row X} {p : X × Bool} (hs : Fits h S) (hp : p ∈ S) : Hits h p :=
  hs _ _ hp

lemma join {h : Row X} (hs : Fits h S) (hk : Fits h K) : Fits h (S ∪ K) := by
  intro x b hb
  rcases mem_union.mp hb with h1 | h2
  · exact hs _ _ h1
  · exact hk _ _ h2

theorem extract (G : Set (Row X)) (A D : Sample X) :
    ∃ W ⊆ D, Private G A W ∧ Forces G (A ∪ W) D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases ok : Private G A D
    · exact ⟨D, Subset.rfl, ok, fun _ _ h => restrict h subset_union_right⟩
    unfold Private at ok
    push Not at ok
    obtain ⟨p,hp,forced⟩ := ok
    obtain ⟨W,hw,pr,sub⟩ := ih (D.erase p) (erase_ssubset hp)
    refine ⟨W, hw.trans (erase_subset _ _), pr, ?_⟩
    intro h hg hfit x b hx
    have he := sub h hg hfit
    by_cases e : (x,b) = p
    · subst p
      exact forced h hg (restrict hfit subset_union_left)
        (fun q hq ne => hit he (mem_erase.mpr ⟨ne,hq⟩))
    · exact he x b (mem_erase.mpr ⟨e,hx⟩)

end SCWitnessBasis

theorem Conjectures.SampleCompression.PrivateWitnessExtraction : (by
  classical
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  exact ∀ (X : Type) (G : Set (X → Bool)) (K B : Finset (X × Bool)),
    ∃ W ⊆ B, star G K W ∧ ∀ h ∈ G, fits h (K ∪ W) → fits h B) := by
  exact fun _ G K B => SCWitnessBasis.extract G K B
