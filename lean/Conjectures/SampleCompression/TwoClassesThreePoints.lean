import Mathlib

namespace G9aSCUnion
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

theorem oneMerge [Finite X] (first : Exact A D 1) (second : Exact B E 1) :
    ∃ L : Learner X, Exact (A ∪ B) L 3 := by
  let _ := Fintype.ofFinite (X × Bool)
  let idx (p : X × Bool) := (Fintype.equivFin (X × Bool) p).val
  have hinj : Function.Injective idx :=
    fun _ _ e => (Fintype.equivFin (X × Bool)).injective (Fin.ext e)
  let key (p : X × Bool) : ℕ ×ₗ ℕ :=
    toLex (if E ∅ p.1 = p.2 then 0 else 1, idx p)
  have best : ∀ S : Sample X, S.Nonempty → ∃ p ∈ S, ∀ q ∈ S, key q ≤ key p :=
    fun S ne => exists_max_image S key ne
  let pivot (S : Sample X) : Sample X :=
    if ne : S.Nonempty then {(best S ne).choose} else ∅
  have stable : ∀ S, ∀ p ∈ S, (∀ q ∈ S, key q ≤ key p) →
      ∀ U ⊆ S, p ∈ U → pivot U = {p} := by
    intro S p _ opt U us pu
    have ne : U.Nonempty := ⟨p,pu⟩
    obtain ⟨mem,h⟩ := (best U ne).choose_spec
    have eq := le_antisymm (opt _ (us mem)) (h _ pu)
    have e : (best U ne).choose = p := hinj
      (congrArg (fun a : ℕ ×ₗ ℕ => (ofLex a).2) eq)
    unfold pivot
    rw [dite_eq_left ne,e]
  let select : Learner X := fun U =>
    if Fits (E ∅) U then E ∅
    else if U.card = 2 then E (U \ pivot U) else E (pivot U)
  apply merge first (by decide) select
  intro S hb _ big
  have submem : ∀ T ⊆ S, E T ∈ B := fun T ts => (second.1 T (subreal hb ts)).1
  by_cases all : Fits (E ∅) S
  · obtain ⟨U,_,us,sz⟩ := exists_subsuperset_card_eq (empty_subset S) (by simp : (∅ : Sample X).card ≤ 2) (by omega)
    refine ⟨U,us,by omega,by omega,?_⟩
    unfold select
    rw [ite_eq_left (subfit all us)]
    exact ⟨submem _ (empty_subset _),all⟩
  obtain ⟨p,hp,opt⟩ := best S (card_pos.mp (by omega))
  have wrong : E ∅ p.1 ≠ p.2 := by
    by_contra ok
    apply all
    intro q hq
    have h := opt q hq
    by_contra bad
    simp [key,ok,bad,Prod.Lex.toLex_le_toLex] at h
  have fails : ∀ U : Sample X, p ∈ U → ¬ Fits (E ∅) U := fun _ pu h => wrong (h p pu)
  obtain ⟨T,ts,sz,fit⟩ := second.2 S hb
  have pos : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at fit
    exact all fit
  obtain ⟨u,hu⟩ := card_eq_one.mp (show T.card = 1 by have := card_pos.mpr pos; omega)
  subst T
  have hgood := submem _ ts
  by_cases eq : u = p
  · subst u
    obtain ⟨U,tu,us,cu⟩ := exists_subsuperset_card_eq ts
      (show ({p} : Sample X).card ≤ 3 by simp) (by omega)
    have pu : p ∈ U := tu (mem_singleton_self p)
    refine ⟨U,us,by omega,by omega,?_⟩
    unfold select
    rw [ite_eq_right (fails U pu),ite_eq_right (by omega : U.card ≠ 2),stable S p hp opt U us pu]
    exact ⟨hgood,fit⟩
  · let U : Sample X := insert p {u}
    have pu : p ∈ U := mem_insert_self ..
    have us : U ⊆ S := insert_subset hp ts
    have cu : U.card = 2 := by simp [U,Ne.symm eq]
    refine ⟨U,us,by omega,by omega,?_⟩
    unfold select
    rw [ite_eq_right (fails U pu),ite_eq_left cu,stable S p hp opt U us pu]
    have e : U \ {p} = ({u} : Sample X) := by
      ext q
      simp [U]
      grind
    rw [e]
    exact ⟨hgood,fit⟩
end G9aSCUnion

theorem Conjectures.SampleCompression.TwoClassesThreePoints : (by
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
  exact ∀ (X : Type) [Finite X] (A B : Set (X → Bool)),
    has A 1 → has B 1 → has (A ∪ B) 3) := by
  dsimp only
  intro X inst A B hA hB
  obtain ⟨D,d⟩ := hA
  obtain ⟨E,t⟩ := hB
  exact G9aSCUnion.oneMerge (D := D) (E := E) (A := A) (B := B) d t
