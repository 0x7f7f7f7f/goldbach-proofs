import Mathlib

namespace G9cSCUnion
open Finset
open scoped Classical

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Row (X : Type) := X → Bool
abbrev Learner (X : Type) := Sample X → Row X
variable {X : Type} {A B : Set (Row X)} {S T U : Sample X}
  {D E : Learner X} {k b : ℕ}

def Fits (f : Row X) (S : Sample X) : Prop := ∀ p ∈ S, f p.1 = p.2
def Real (A : Set (Row X)) (S : Sample X) : Prop := ∃ f ∈ A, Fits f S
def Proper (A : Set (Row X)) (D : Learner X) : Prop :=
  ∀ S, Real A S → D S ∈ A ∧ Fits (D S) S
def Exact (A : Set (Row X)) (D : Learner X) (k : ℕ) : Prop :=
  Proper A D ∧ ∀ S, Real A S → ∃ T ⊆ S, T.card ≤ k ∧ Fits (D T) S

lemma subfit {f : Row X} (h : Fits f S) (s : T ⊆ S) : Fits f T :=
  fun p hp => h p (s hp)

lemma subreal (h : Real A S) (s : T ⊆ S) : Real A T := by
  obtain ⟨f,hf,ok⟩ := h
  exact ⟨f,hf,subfit ok s⟩

theorem complete (A : Set (Row X)) (D : Learner X) (b : ℕ)
    (cover : ∀ S, Real A S → b < S.card →
      ∃ U ⊆ S, U.card ≤ b ∧ D U ∈ A ∧ Fits (D U) S) :
    ∃ L : Learner X, Exact A L b := by
  let L : Learner X := fun U =>
    if D U ∈ A ∧ Fits (D U) U then D U
    else if h : Real A U then h.choose else fun _ => false
  have ok : Proper A L := by
    intro U hu
    unfold L
    split
    · assumption
    · exact hu.choose_spec
  refine ⟨L,ok,?_⟩
  intro S hs
  by_cases small : S.card ≤ b
  · exact ⟨S,Subset.refl _,small,(ok S hs).2⟩
  obtain ⟨U,us,sz,m,f⟩ := cover S hs (by omega)
  exact ⟨U,us,sz,by unfold L; rw [ite_eq_left (And.intro m (subfit f us))]; exact f⟩

theorem merge (first : Exact A D k) 
    (le : k ≤ b) (select : Learner X)
    (extension : ∀ S, Real B S → ¬ Real A S → b < S.card →
      ∃ U ⊆ S, k < U.card ∧ U.card ≤ b ∧ select U ∈ B ∧ Fits (select U) S) :
    ∃ L : Learner X, Exact (A ∪ B) L b := by
  let F : Learner X := fun U => if U.card ≤ k then D U else select U
  apply complete _ F b
  intro S hS big
  by_cases ha : Real A S
  · obtain ⟨T,ts,sz,good⟩ := first.2 S ha
    refine ⟨T,ts,sz.trans le,?_⟩
    unfold F
    rw [ite_eq_left sz]
    exact ⟨Or.inl (first.1 T (subreal ha ts)).1,good⟩
  obtain ⟨f,hf,fit⟩ := hS
  have hb : Real B S := ⟨f,Or.resolve_left hf (fun mem => ha ⟨f,mem,fit⟩),fit⟩
  obtain ⟨U,us,lo,hi,m,ok⟩ := extension S hb ha big
  refine ⟨U,us,hi,?_⟩
  unfold F
  rw [ite_eq_right lo.not_ge]
  exact ⟨Or.inr m,ok⟩

def Pad (B : Set (Row X)) (E : Learner X) (k : ℕ) : Prop :=
  Proper B E ∧ ∀ S, Real B S → ∃ T ⊆ S, T.card ≤ k ∧
    ∀ U, T ⊆ U → U ⊆ S → Fits (E U) S

theorem padMerge (first : Exact A D k) (pad : Pad B E k) :
    ∃ L : Learner X, Exact (A ∪ B) L (k+1) := by
  apply merge first (by omega) E
  intro S hb _ big
  obtain ⟨T,ts,sz,ext⟩ := pad.2 S hb
  obtain ⟨U,tu,us,cu⟩ := exists_subsuperset_card_eq ts
    (show T.card ≤ k+1 by omega) (by omega)
  exact ⟨U,us,by omega,by omega,(pad.1 U (subreal hb us)).1,ext U tu us⟩

theorem pad_of_priority (second : Exact B E k) (w : Row X → ℕ) (inj : Set.InjOn w B)
    (least : ∀ S, ∀ f ∈ B, Fits f S → w (E S) ≤ w f) : Pad B E k := by
  refine ⟨second.1,?_⟩
  intro S hb
  obtain ⟨T,ts,sz,fit⟩ := second.2 S hb
  have mem := (second.1 T (subreal hb ts)).1
  refine ⟨T,ts,sz,?_⟩
  intro U tu us
  obtain ⟨m,g⟩ := second.1 U (subreal hb us)
  have e : E U = E T :=
    inj m mem (le_antisymm (least U _ mem (subfit fit us)) (least T _ m (subfit g tu)))
  rwa [e]
end G9cSCUnion

theorem Conjectures.SampleCompression.PaddingStableUnion : (by
  classical
  let fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ p ∈ S, f p.1 = p.2
  let real {X : Type} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ f ∈ H, fits f S
  let proper {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ S, real H S → D S ∈ H ∧ fits (D S) S
  let scheme {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool)
      (k : ℕ) : Prop :=
    proper H D ∧ ∀ S, real H S → ∃ T ⊆ S, T.card ≤ k ∧ fits (D T) S
  let has {X : Type} (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ D : Finset (X × Bool) → X → Bool, scheme H D k
  let stable {X : Type} (B : Set (X → Bool)) (E : Finset (X × Bool) → X → Bool)
      (k : ℕ) : Prop :=
    proper B E ∧ ∀ S, real B S → ∃ T ⊆ S, T.card ≤ k ∧
      ∀ U, T ⊆ U → U ⊆ S → fits (E U) S
  exact ∀ (X : Type) [Finite X] (A B : Set (X → Bool)) (k : ℕ)
      (E : Finset (X × Bool) → X → Bool),
    (has A k → stable B E k → has (A ∪ B) (k+1)) ∧
    (scheme B E k → ∀ w : (X → Bool) → ℕ, Set.InjOn w B →
      (∀ S, ∀ f ∈ B, fits f S → w (E S) ≤ w f) → stable B E k)) := by
  dsimp only
  intro X inst A B k E
  constructor
  · rintro ⟨D,d⟩ pad
    exact G9cSCUnion.padMerge (D := D) (E := E) (A := A) (B := B) (k := k) d pad
  · intro second w inj least
    exact G9cSCUnion.pad_of_priority (E := E) (B := B) (k := k) second w inj least
