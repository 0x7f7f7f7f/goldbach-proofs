import Mathlib

/- A restricted version of Goldbach PW3b.
   The graph-ball model has the empty set and all singleton hypotheses.
   See LJT-TCS/linear-proper-graph-ball-compression, Research/Definitions.lean.
   For related minimal-generator arguments see patators-commits/
   warmuth-unlabeled-sample-compression, Core.lean, of_deletion_bound.
   Here both labels are allowed as padding, and the required length is EXACTLY two. -/

namespace PWEmptySingles
open Finset
open scoped Classical
noncomputable section
variable {X : Type}
abbrev Row (X : Type) := X → Bool
abbrev Key (X : Type) := Finset (X × Bool)

def Fits (f : Row X) (S : Key X) := ∀ x b, (x,b) ∈ S → f x = b

def Pairs (H : Set (Row X)) : Prop :=
  ∃ g : Key X → Row X, ∀ S : Key X, (∃ h ∈ H, Fits h S) → 2 ≤ S.card →
    ∃ T ∈ S.powersetCard 2, Fits (g T) S

def VC2 (H : Set (Row X)) : Prop :=
  ∀ D : Finset X, (∀ f : Row X, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ 2

def Above (a h : Row X) (D : Finset X) := ∀ x ∈ D, h x ≠ a x

/-- On any jointly flippable triple one coordinate is forced by the other two. -/
def Triple (H : Set (Row X)) (a : Row X) : Prop :=
  ∀ D : Finset X, D.card = 3 → (∃ h ∈ H, Above a h D) →
    ∃ x ∈ D, ∀ h ∈ H, (∀ y ∈ D, y ≠ x → h y ≠ a y) → h x ≠ a x

/-- Adjoin the Hamming ball of radius one around a common baseline. -/
def Aug (H : Set (Row X)) (a : Row X) : Set (Row X) :=
  {g | g ∈ H ∨ g = a ∨ ∃ x, g = fun y => if y = x then !a y else a y}

variable {H : Set (Row X)} {a : Row X}

lemma other {b c d : Bool} (hb : b ≠ d) (hc : c ≠ d) : b = c := by
  cases b <;> cases c <;> cases d <;> simp_all

lemma noStar (hd : VC2 (Aug H a)) : Triple H a := by
  intro D hD hex
  obtain ⟨g,hg,top⟩ := hex
  by_contra hn
  push Not at hn
  have small : D.card ≤ 2 := by
    apply hd
    intro f
    let P := D.filter fun y => f y ≠ a y
    have sub : P ⊆ D := filter_subset _ _
    by_cases lo : P.card ≤ 1
    · by_cases en : P.Nonempty
      · obtain ⟨x,hx⟩ := en
        refine ⟨fun y => if y = x then !a y else a y, Or.inr (Or.inr ⟨x,rfl⟩),?_⟩
        intro y hy
        change (if y = x then !a y else a y) = f y
        by_cases eq : y = x
        · subst y
          rw [ite_eq_left rfl]
          exact other (d := a x) (by cases a x <;> decide) (mem_filter.mp hx).2
        rw [ite_eq_right eq]
        by_contra bad
        exact eq (card_le_one.mp lo _ (mem_filter.mpr ⟨hy,Ne.symm bad⟩) _ hx)
      · refine ⟨a,Or.inr (Or.inl rfl),?_⟩
        intro y hy
        by_contra bad
        exact en ⟨y,mem_filter.mpr ⟨hy,Ne.symm bad⟩⟩
    have one : (D \ P).card ≤ 1 := by rw [card_sdiff_of_subset sub]; omega
    by_cases en : (D \ P).Nonempty
    · obtain ⟨x,hx⟩ := en
      obtain ⟨h,hH,hflip,hkeep⟩ := hn x (mem_sdiff.mp hx).1
      refine ⟨h,Or.inl hH,?_⟩
      intro y hy
      by_cases eq : y = x
      · subst y
        rw [hkeep]
        by_contra bad
        exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hy,Ne.symm bad⟩)
      apply other (hflip y hy eq)
      intro same
      exact eq (card_le_one.mp one _ (mem_sdiff.mpr ⟨hy,fun ht => (mem_filter.mp ht).2 same⟩) _ hx)
    · refine ⟨g,Or.inl hg,?_⟩
      intro y hy
      apply other (top y hy)
      intro same
      exact en ⟨y,mem_sdiff.mpr ⟨hy,fun ht => (mem_filter.mp ht).2 same⟩⟩
  omega

lemma shrink (ht : Triple H a) (D : Finset X) (pos : ∃ g ∈ H, Above a g D) :
    ∃ E ⊆ D, E.card ≤ 2 ∧ ∀ g ∈ H, Above a g E → Above a g D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hd : D.card ≤ 2
    · exact ⟨D,Subset.rfl,hd,fun _ _ h => h⟩
    obtain ⟨p,hp,hc⟩ := exists_subset_card_eq (show 3 ≤ D.card by omega)
    obtain ⟨g,hg,hpos⟩ := pos
    obtain ⟨x,hx,force⟩ := ht p hc ⟨g,hg,fun y hy => hpos y (hp hy)⟩
    obtain ⟨E,hE,he,red⟩ := ih (D.erase x) (erase_ssubset (hp hx))
      ⟨g,hg,fun y hy => hpos y (mem_erase.mp hy).2⟩
    refine ⟨E,hE.trans (erase_subset _ _),he,?_⟩
    intro f hf e y hy
    have rest := red f hf e
    by_cases h : y = x
    · subst y
      exact force f hf (fun z hz ne => rest z (mem_erase.mpr ⟨ne,hp hz⟩))
    exact rest y (mem_erase.mpr ⟨h,hy⟩)

def plus (a : Row X) (S : Key X) : Finset X :=
  (S.filter fun p => p.2 ≠ a p.1).image Prod.fst

def decode (H : Set (Row X)) (a : Row X) (T : Key X) (x : X) : Bool :=
  if ∀ h ∈ H, Above a h (plus a T) → h x ≠ a x then !a x else a x

lemma plusAbove {S : Key X} {g : Row X} (hg : Fits g S) : Above a g (plus a S) := by
  intro x hx
  obtain ⟨⟨y,b⟩,hp,e⟩ := mem_image.mp hx
  change y = x at e
  subst y
  rw [hg x b (mem_filter.mp hp).1]
  exact (mem_filter.mp hp).2

theorem of_triple (ht : Triple H a) : Pairs H := by
  refine ⟨decode H a,?_⟩
  rintro S ⟨g,hg,fit⟩ hsize
  obtain ⟨E,hE,he,red⟩ := shrink ht (plus a S) ⟨g,hg,plusAbove fit⟩
  let U := E.image (fun x => (x,g x))
  have sub : U ⊆ S := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨⟨y,b⟩,hy,e⟩ := mem_image.mp (hE hx)
    change y = x at e
    subst y
    rw [fit x b (mem_filter.mp hy).1]
    exact (mem_filter.mp hy).1
  obtain ⟨T,ut,ts,tc⟩ := exists_subsuperset_card_eq sub (card_image_le.trans he) hsize
  refine ⟨T,mem_powersetCard.mpr ⟨ts,tc⟩,?_⟩
  have et : E ⊆ plus a T := by
    intro x hx
    have hx' : (x,g x) ∈ T := ut (mem_image.mpr ⟨x,hx,rfl⟩)
    exact mem_image.mpr ⟨(x,g x), mem_filter.mpr ⟨hx',plusAbove (a := a) fit x (hE hx)⟩,rfl⟩
  intro x b hxb
  unfold decode
  split
  · rename_i forced
    have ht' : Fits g T := fun _ _ h => fit _ _ (ts h)
    rw [← fit x b hxb]
    exact other (d := a x) (by cases a x <;> decide) (forced g hg (plusAbove ht'))
  · rename_i notForced
    by_contra bad
    have xp : x ∈ plus a S := mem_image.mpr ⟨(x,b),mem_filter.mpr ⟨hxb,Ne.symm bad⟩,rfl⟩
    exact notForced fun f hf h => red f hf (fun y hy => h y (et hy)) x xp

theorem of_augmented_vc (hd : VC2 (Aug H a)) : Pairs H :=
  of_triple (noStar hd)

theorem of_empty_and_singletons (hd : VC2 H) (empty : (fun _ => false) ∈ H)
    (single : ∀ x : X, (fun y => if y = x then true else false) ∈ H) : Pairs H := by
  apply of_augmented_vc (a := fun _ => false)
  intro D sh
  apply hd D
  intro f
  obtain ⟨g,hg,ht⟩ := sh f
  refine ⟨g,?_,ht⟩
  rcases hg with hg | rfl | ⟨x,rfl⟩
  · exact hg
  · exact empty
  · exact single x

end
end PWEmptySingles

theorem Conjectures.SampleCompression.EmptySingletonsPairs : (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let Fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) :=
    ∀ x b, (x,b) ∈ S → f x = b
  let Pairs (X : Type) (H : Set (X → Bool)) :=
    ∃ g : Finset (X × Bool) → X → Bool, ∀ S : Finset (X × Bool),
      (∃ h ∈ H, Fits h S) → 2 ≤ S.card → ∃ T ∈ S.powersetCard 2, Fits (g T) S
  exact ∀ (X : Type), Finite X → ∀ H : Set (X → Bool), vc X H 2 →
    (fun _ : X => false) ∈ H →
    (∀ x : X, (fun y => if y = x then true else false) ∈ H) → Pairs X H) := by
  dsimp only
  intro X _ H
  exact PWEmptySingles.of_empty_and_singletons
