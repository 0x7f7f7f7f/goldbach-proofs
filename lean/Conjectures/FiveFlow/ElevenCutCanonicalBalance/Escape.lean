import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Mass
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Cuts

-- Common exits in the eleven-cut canonical balance route after Mazzuoccolo and Steffen.
open Finset CanonicalFlowPartitionSwitchingAux
open scoped Classical
namespace FourShore

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (c : E → Fin 4) (Z : Finset V)

private theorem fewInternal (H : Hyp t h c Z) {A Q B : Finset V}
    (rA : RC t h c A) (rQ : RC t h c Q) (rB : RC t h c B)
    (aQ : A ⊆ Q) (bQ : B ⊆ Q) (ab : Disjoint A B)
    (pa : 1 ≤ (Z ∩ A).card) (pb : 1 ≤ (Z ∩ B).card)
    (q8 : Q.card ≤ 8) (extQ : 9 ≤ (univ \ Q).card)
    (noB : (bridge t h A B).card = 0) :
    (Cut t h A \ Cut t h Q).card ≤ 1 := by
  let I := Q \ B
  have ai : A ⊆ I := fun _ hx =>
    mem_sdiff.mpr ⟨aQ hx, disjoint_left.mp ab hx⟩
  have bound : (bridge t h A (I \ A)).card ≤ 1 := by
    rcases (I \ A).eq_empty_or_nonempty with hz | hn
    · simp [hz, bridge]
    have rI : RC t h c I := rc_sub t h c rQ rB
    obtain ⟨ma, _, ca, _⟩ := mass t h c Z H rA
    have mb := (mass t h c Z H rB).1
    obtain ⟨_, _, cj, sj⟩ := mass t h c Z H (rc_sub t h c rI rA)
    have j2 := sj hn
    have isize : I.card + B.card = Q.card := card_sdiff_add_card_eq_card bQ
    have js := card_sdiff_add_card_eq_card ai
    have dI : 7 ≤ (Cut t h I).card := by
      by_cases hd : (Cut t h I).card ≤ 10
      · have pos : I.Nonempty := card_pos.mp (by omega)
        have large : 9 ≤ (univ \ I).card :=
          extQ.trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) sdiff_subset))
        have := small t h c Z H pos large hd
        omega
      · omega
    have := cut_split t h ai
    omega
  apply le_trans (card_le_card ?_) bound
  intro e he
  simp only [mem_sdiff, cut_mem, not_not] at he
  have nb : e ∉ bridge t h A B := by simp [card_eq_zero.mp noB]
  rw [br_mem] at nb ⊢
  by_cases u : t e ∈ A
  · have v : h e ∉ A := fun v => he.1 (iff_of_true u v)
    exact Or.inl ⟨u, mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨he.2.mp (aQ u), fun w => nb (.inl ⟨u, w⟩)⟩, v⟩⟩
  · have v : h e ∈ A := by
      by_contra nv
      exact he.1 (iff_of_false u nv)
    exact Or.inr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨he.2.mpr (aQ v), fun w => nb (.inr ⟨w, v⟩)⟩, u⟩, v⟩

theorem escape (H : Hyp t h c Z) {A Q P B D : Finset V}
    (rA : RC t h c A) (rQ : RC t h c Q) (rP : RC t h c P)
    (rB : RC t h c B) (rD : RC t h c D)
    (aQ : A ⊆ Q) (aP : A ⊆ P) (bQ : B ⊆ Q) (dP : D ⊆ P)
    (ab : Disjoint A B) (ad : Disjoint A D)
    (pa : 1 ≤ (Z ∩ A).card) (pb : 1 ≤ (Z ∩ B).card) (pd : 1 ≤ (Z ∩ D).card)
    (q8 : Q.card ≤ 8) (p8 : P.card ≤ 8)
    (extQ : 9 ≤ (Finset.univ \ Q).card) (extP : 9 ≤ (Finset.univ \ P).card)
    (noB : (bridge t h A B).card = 0) (noD : (bridge t h A D).card = 0) :
    3 ≤ ((Cut t h A ∩ Cut t h Q) ∩ Cut t h P).card := by
  have qa := fewInternal t h c Z H rA rQ rB aQ bQ ab pa pb q8 extQ noB
  have da := fewInternal t h c Z H rA rP rD aP dP ad pa pd p8 extP noD
  have dA : 5 ≤ (Cut t h A).card := by
    have ma := (mass t h c Z H rA).1
    by_cases hd : (Cut t h A).card ≤ 10
    · have pos : A.Nonempty := card_pos.mp (by omega)
      have large : 9 ≤ (univ \ A).card :=
        extQ.trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) aQ))
      have := small t h c Z H pos large hd
      omega
    · omega
  have lost : ((Cut t h A ∩ Cut t h Q) \ Cut t h P).card ≤ 1 :=
    (card_le_card (sdiff_subset_sdiff inter_subset_left (Subset.refl _))).trans da
  have first := card_sdiff_add_card_inter (Cut t h A) (Cut t h Q)
  have second := card_sdiff_add_card_inter (Cut t h A ∩ Cut t h Q) (Cut t h P)
  omega

end FourShore
