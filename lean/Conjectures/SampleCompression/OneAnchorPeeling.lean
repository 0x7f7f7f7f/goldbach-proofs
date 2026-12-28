import Mathlib

namespace SCWitnessOrder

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

def AnchorWorks {X : Type} (G : Set (Row X)) (L : Learner X)
    (S K : Sample X) (r : ℕ) : Prop :=
  ∀ W ⊆ S, Private G K W → r < W.card → ∃ p ∈ W, Hits (L K) p

def Anchors {X : Type} (G : Set (Row X)) (k r : ℕ) : Prop :=
  ∃ L : Learner X, Consistent G L ∧
    ∀ S, Realized G S → ∃ K ⊆ S, K.card ≤ k ∧ AnchorWorks G L S K r

end SCWitnessOrder

namespace SCWitnessOrder
open Finset
open scoped Classical
variable {X : Type} {G : Set (Row X)} {L : Learner X}
variable {S T A : Sample X} {r : ℕ}

theorem down (ok : AnchorWorks G L S A r) (sub : T ⊆ S) :
    AnchorWorks G L T A r :=
  fun W sw pr big => ok W (sw.trans sub) pr big

inductive Peels (H : Set (Row X)) (f : Learner X) (k : ℕ) : Sample X → Prop where
  | stop {D} : AnchorWorks H f D ∅ k → Peels H f k D
  | step {D} (p) : p ∈ D → AnchorWorks H f D {p} k →
      Peels H f k (D.erase p) → Peels H f k D

def AllParts (H : Set (Row X)) (f : Learner X) (D : Sample X) (k : ℕ) : Prop :=
  ∀ B ⊆ D, ∃ K ⊆ B, K.card ≤ 1 ∧ AnchorWorks H f B K k

theorem parts_of_peel (h : Peels G L r S) : AllParts G L S r := by
  induction h with
  | stop ok =>
    intro D sub
    exact ⟨∅,empty_subset _,by simp,down ok sub⟩
  | step p hp ok _ ih =>
    intro D sub
    by_cases mem : p ∈ D
    · exact ⟨{p},singleton_subset_iff.mpr mem,by simp,down ok sub⟩
    · exact ih D (fun x hx => mem_erase.mpr
        ⟨fun eq => mem (eq ▸ hx),sub hx⟩)

theorem peel_of_parts (h : AllParts G L S r) : Peels G L r S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨A,sub,sz,ok⟩ := h S Subset.rfl
    by_cases ha : A.Nonempty
    · obtain ⟨p,hp⟩ := ha
      have eq : A = {p} := by
        ext x
        rw [mem_singleton]
        exact ⟨fun hx => card_le_one.mp sz _ hx _ hp,fun e => e.symm ▸ hp⟩
      subst A
      refine Peels.step p (singleton_subset_iff.mp sub) ok
        (ih (S.erase p) (erase_ssubset (singleton_subset_iff.mp sub)) ?_)
      exact fun B hb => h B (hb.trans (erase_subset _ _))
    · rw [not_nonempty_iff_eq_empty.mp ha] at ok
      exact Peels.stop ok

theorem failure_survives {p : X × Bool}
    (fail : ¬ AllParts G L S r) (ok : AnchorWorks G L S {p} r) :
    ¬ AllParts G L (S.erase p) r := by
  intro rest
  apply fail
  intro D sub
  by_cases mem : p ∈ D
  · exact ⟨{p},singleton_subset_iff.mpr mem,by simp,down ok sub⟩
  · exact rest D (fun x hx => mem_erase.mpr ⟨fun eq => mem (eq ▸ hx),sub hx⟩)

noncomputable def graph [Fintype X] (h : Row X) : Sample X :=
  univ.image (fun x => (x,h x))

theorem fits_graph [Fintype X] (h : Row X) : Fits h (graph h) := by
  intro x b hx
  obtain ⟨y,_,e⟩ := mem_image.mp hx
  cases e
  rfl

theorem one_anchor_iff [Fintype X] (H : Set (Row X)) (k : ℕ) :
    Anchors H 1 k ↔
      ∃ f : Learner X, Consistent H f ∧ ∀ h ∈ H, Peels H f k (graph h) := by
  constructor
  · rintro ⟨f,ok,works⟩
    refine ⟨f,ok,?_⟩
    intro h hh
    apply peel_of_parts
    intro B sub
    exact works B ⟨h,hh,restrict (fits_graph h) sub⟩
  · rintro ⟨f,ok,peel⟩
    refine ⟨f,ok,?_⟩
    intro D hD
    obtain ⟨h,hh,fit⟩ := hD
    apply parts_of_peel (peel h hh) D
    rintro ⟨x,b⟩ hx
    exact mem_image.mpr ⟨x,mem_univ _,by simp [fit x b hx]⟩

end SCWitnessOrder

theorem Conjectures.SampleCompression.OneAnchorPeeling : (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  let works {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool)
      (S K : Finset (X × Bool)) (r : ℕ) : Prop :=
    ∀ W ⊆ S, star G K W → r < W.card → ∃ p ∈ W, L K p.1 = p.2
  let anchors (X : Type) (G : Set (X → Bool)) (r : ℕ) : Prop :=
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ 1 ∧ works G L S K r
  exact ∀ (X : Type) [Fintype X] (G : Set (X → Bool)) (r : ℕ),
    anchors X G r ↔ ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ h ∈ G, ∀ R : Finset (X × Bool) → Prop,
        (∀ S, works G L S ∅ r → R S) →
        (∀ S p, p ∈ S → works G L S {p} r → R (S.erase p) → R S) →
        R (Finset.univ.image (fun x => (x,h x)))) := by
  dsimp only
  intro X inst G k
  constructor
  · intro left
    obtain ⟨f,ok,peel⟩ := (SCWitnessOrder.one_anchor_iff G k).mp left
    refine ⟨f,ok,?_⟩
    intro h hh R stop step
    change R (SCWitnessOrder.graph h)
    have recursor : ∀ S, SCWitnessOrder.Peels G f k S → R S := by
      intro S hs
      induction hs with
      | stop done => exact stop _ done
      | step p mem good _ ih => exact step _ p mem good ih
    exact recursor _ (peel h hh)
  · rintro ⟨f,ok,all⟩
    apply (SCWitnessOrder.one_anchor_iff G k).mpr
    refine ⟨f,ok,?_⟩
    intro h hh
    exact all h hh (SCWitnessOrder.Peels G f k)
      (fun _ good => SCWitnessOrder.Peels.stop good)
      (fun _ p hp good rest => SCWitnessOrder.Peels.step p hp good rest)
