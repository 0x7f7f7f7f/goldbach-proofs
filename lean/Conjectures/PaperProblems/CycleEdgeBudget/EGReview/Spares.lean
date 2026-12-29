import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Boxes
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Cutting

namespace CyclePartitionProof

/-!
Reassemble internal nonspare edges on the original vertex set. The
remainder keeps every crossing edge and exactly the chosen spares.
-/

namespace EGReview
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {L : List (Finset V)}

private theorem shared_vertex (hd : L.Pairwise Disjoint)
    {A B : Finset V} (ha : A ∈ L) (hb : B ∈ L) {x : V} (hx : x ∈ A) (hy : x ∈ B) : A = B := by
  induction L with
  | nil => simp at ha
  | cons C L ih =>
    obtain ⟨hC, hl⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · exact ha'.trans hb'.symm
    · exact (Finset.disjoint_left.mp (hC _ hb') (ha' ▸ hx) hy).elim
    · exact (Finset.disjoint_left.mp (hC _ ha') (hb' ▸ hy) hx).elim
    · exact ih hl ha' hb'

private theorem supported {A : Finset V} (J : SimpleGraph (A : Set V)) :
    J.spanningCoe.support ⊆ (A : Set V) := by
  rw [support_spanningCoe]
  rintro _ ⟨u, _, rfl⟩
  exact u.property

private def selected (L : List (Finset V)) (Q : ∀ A : Finset V, SimpleGraph (A : Set V)) :=
  boxUnion (L.map fun A => (A, (Q A).spanningCoe))

private theorem selected_adj (L : List (Finset V)) (Q : ∀ A : Finset V, SimpleGraph (A : Set V))
    (u v : V) :
    (selected L Q).Adj u v ↔ ∃ A ∈ L, (Q A).spanningCoe.Adj u v := by
  change s(u, v) ∈ (selected L Q).edgeSet ↔ _
  unfold selected
  rw [boxUnion_mem]
  simp

private theorem selected_induce (hd : L.Pairwise Disjoint)
    (Q : ∀ A : Finset V, SimpleGraph (A : Set V)) {A : Finset V} (ha : A ∈ L) :
    (selected L Q).induce (A : Set V) = Q A := by
  ext u v
  have hi : (Q A).spanningCoe.Adj u v ↔ (Q A).Adj u v := by
    change ((Q A).spanningCoe.induce (A : Set V)).Adj u v ↔ _
    rw [induce_spanningCoe]
  rw [induce_adj, selected_adj]
  constructor
  · rintro ⟨B, hb, he⟩
    have hab := shared_vertex hd ha hb (x := u) u.property
      (supported (Q B) he.mem_support_left)
    subst B
    exact hi.mp he
  · exact fun h => ⟨A, ha, hi.mpr h⟩

variable [DecidableEq V]

private theorem selected_parts (hd : L.Pairwise Disjoint)
    (Q : ∀ A : Finset V, SimpleGraph (A : Set V)) (f : Finset V → ℕ)
    (hp : ∀ A ∈ L, Parts (Q A) (f A)) : Parts (selected L Q) (L.map f).sum := by
  induction L with
  | nil => exact Parts.empty
  | cons A L ih =>
    obtain ⟨hA, hl⟩ := List.pairwise_cons.mp hd
    have hsep : Disjoint (Q A).spanningCoe (selected L Q) := by
      apply disjoint_of_disjoint_support
      apply Set.disjoint_left.mpr
      rintro x hx ⟨y, he⟩
      obtain ⟨B, hb, hB⟩ := (selected_adj _ _ _ _).mp he
      exact Finset.disjoint_left.mp (hA B hb) (supported (Q A) hx) (supported (Q B) hB.mem_support_left)
    have hfirst : Parts (Q A).spanningCoe (f A) :=
      (hp A (by simp)).map (Function.Embedding.subtype _)
    exact hfirst.sup (ih hl (fun B hb => hp B (List.mem_cons_of_mem _ hb))) hsep

/-- A partition on each disjoint vertex set covers all the edges if
each edge has both ends in some set of the list. -/
theorem covered_parts (G : SimpleGraph V) (hd : L.Pairwise Disjoint)
    (hinside : ∀ u v, G.Adj u v → ∃ A ∈ L, u ∈ A ∧ v ∈ A)
    (f : Finset V → ℕ) (hp : ∀ A ∈ L, Parts (G.induce (A : Set V)) (f A)) :
    Parts G (L.map f).sum := by
  let Q (A : Finset V) := G.induce (A : Set V)
  have heq : selected L Q = G := by
    ext u v
    rw [selected_adj]
    constructor
    · rintro ⟨A, _, _, a, b, hab, rfl, rfl⟩
      exact hab
    · intro h
      obtain ⟨A, hA, hu, hv⟩ := hinside u v h
      exact ⟨A, hA, h.ne, ⟨u, hu⟩, ⟨v, hv⟩, h, rfl, rfl⟩
  exact heq ▸ selected_parts hd Q f hp

/-- On disjoint vertex sets, prescribe the edges to retain. Every edge
between sets or outside the sets is retained automatically. -/
theorem retain_on (G : SimpleGraph V) (hd : L.Pairwise Disjoint)
    (E : ∀ A : Finset V, SimpleGraph (A : Set V))
    (he : ∀ A ∈ L, E A ≤ G.induce (A : Set V)) :
    ∃ R : SimpleGraph V, R ≤ G ∧ (∀ A ∈ L, R.induce (A : Set V) = E A) ∧
      (∀ u v, G.Adj u v → (∀ A ∈ L, u ∈ A → v ∉ A) → R.Adj u v) ∧
      ∀ (f : Finset V → ℕ) (n : ℕ), Parts R n →
        (∀ A ∈ L, Parts (G.induce (A : Set V) \ E A) (f A)) → Parts G (n + (L.map f).sum) := by
  let Q (A : Finset V) := G.induce (A : Set V) \ E A
  have hle : selected L Q ≤ G := by
    intro u v he
    obtain ⟨A, _, ha⟩ := (selected_adj _ _ _ _).mp he
    obtain ⟨_, a, b, hab, rfl, rfl⟩ := ha
    exact ((sdiff_adj _ _ _ _).mp hab).1
  refine ⟨G \ selected L Q, sdiff_le, ?_, ?_, ?_⟩
  · intro A ha
    have hres : (G \ selected L Q).induce (A : Set V) =
        G.induce (A : Set V) \ (selected L Q).induce (A : Set V) := by ext; rfl
    rw [hres, selected_induce hd Q ha]
    exact sdiff_sdiff_eq_self (he A ha)
  · intro u v huv hcross
    refine (sdiff_adj _ _ _ _).mpr ⟨huv, fun hbad => ?_⟩
    obtain ⟨A, ha, hmem⟩ := (selected_adj _ _ _ _).mp hbad
    exact hcross _ ha (supported (Q A) hmem.mem_support_left)
      (supported (Q A) hmem.mem_support_right)
  · intro f n hr hp
    have h := hr.sup (selected_parts hd Q f hp) disjoint_sdiff_self_left
    rwa [sdiff_sup_cancel hle] at h

variable [Fintype V] [DecidableRel G.Adj]

/-- Pass the small leaves, all cut edges and a prescribed spare subgraph
on each expanding piece. The cut estimate controls the next average
degree and the disjoint partitions can be recombined additively. -/
theorem CutPlan.pass {S : Finset V} {h Y D : ℝ} (hp : CutPlan G S h L)
    (hsupp : G.support ⊆ (S : Set V)) (hh : 0 < h) (hy : h ≤ Y) (hs : (S.card : ℝ) ≤ Y)
    (hD : h * (2 + Real.logb 2 (Y / h)) + 2 ≤ D)
    (E : ∀ A : Finset V, SimpleGraph (A : Set V))
    (he : ∀ A ∈ L, E A ≤ G.induce (A : Set V))
    (hsize : ∀ A ∈ L, (E A).edgeSet.ncard ≤ A.card) :
    ∃ R : SimpleGraph V, R ≤ G ∧ R.support ⊆ (S : Set V) ∧
      (∀ A ∈ L, R.induce (A : Set V) = E A) ∧
      (∀ u v, G.Adj u v → (∀ A ∈ L, u ∈ A → v ∉ A) → R.Adj u v) ∧
      2 * (R.edgeSet.ncard : ℝ) ≤ D * S.card ∧
      ∀ (f : Finset V → ℕ) (n : ℕ), Parts R n →
        (∀ A ∈ L, Parts (G.induce (A : Set V) \ E A) (f A)) → Parts G (n + (L.map f).sum) := by
  classical
  obtain ⟨R, hr, hE, hcross, hparts⟩ := retain_on G hp.disjoint E he
  have hrS := (support_mono hr).trans hsupp
  refine ⟨R, hr, hrS, hE, hcross, ?_, hparts⟩
  have hspare (A : Finset V) (ha : A ∈ L) : (R.induce (A : Set V)).edgeFinset.card ≤ A.card := by
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard, hE A ha]
    exact hsize _ ha
  have hb := hp.next_average hh hy hs hD R hr hspare
  have hi := card_edgeFinset_induce_of_support_subset hrS
  simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hi hb
  rwa [hi] at hb

end EGReview

end CyclePartitionProof
