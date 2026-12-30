import Mathlib
import Conjectures.SampleCompression.LowVariationWeakVotes.GMGridLow
import Conjectures.SampleCompression.LowVariationWeakVotes.GMGridAvg
import Conjectures.SampleCompression.LowVariationWeakVotes.GMComplete
import Conjectures.SampleCompression.LowVariationWeakVotes.GEGMVotesMix

theorem Conjectures.SampleCompression.LowVariationWeakVotes : (by
  classical
  let fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ p ∈ S, f p.1 = p.2
  let real {X : Type} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ f ∈ H, fits f S
  let proper {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ S, real H S → D S ∈ H ∧ fits (D S) S
  let many {X : Type} [LinearOrder (X × Bool)] (P : Finset (X × Bool))
      (f : X → Bool) (n : ℕ) : Prop :=
    ∃ l u : Fin n → X × Bool,
      (∀ i, l i ∈ P ∧ u i ∈ P ∧ l i < u i ∧
        decide (f (l i).1 = (l i).2) ≠ decide (f (u i).1 = (u i).2)) ∧
      ∀ i j, i < j → u i < l j
  let votes {X : Type} (L : Finset (X × Bool) → X → Bool)
      (S : Finset (X × Bool)) (m : ℕ) : Prop :=
    ∃ K ⊆ S, K.card ≤ m ∧ ∃ v : Finset (X × Bool) → ℝ,
      (∀ U ∈ K.powerset, 0 ≤ v U) ∧ (∑ U ∈ K.powerset, v U) = 1 ∧
      ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset,
        if decide (L U p.1 = p.2) = true then v U else 0
  exact ∃ B : ℕ, 1 ≤ B ∧ ∀ (X : Type) [Finite X] (I : Type) [Fintype I] [Nonempty I] [LinearOrder (X × Bool)] (k : ℕ),
    1 ≤ k → Fintype.card I ≤ 2^(2*k) →
    ∀ (H : Set (X → Bool)) (D : I → Finset (X × Bool) → X → Bool),
      ∃ L : Finset (X × Bool) → X → Bool, proper H L ∧
        ∀ S C : Finset (X × Bool), real H S → C ⊆ S → C.card ≤ k →
          (∀ j : I, ∀ R ⊆ S, R.card ≤ k → ¬ many S (D j R) (2*(2*(128*k+2*k)+2*k))) →
          ∀ (F : Finset (I × Finset (X × Bool))) (w : I × Finset (X × Bool) → ℝ),
            (∀ x ∈ F, x.2 ⊆ C ∧ D x.1 x.2 ∈ H ∧ fits (D x.1 x.2) x.2) →
            (∀ x ∈ F, 0 ≤ w x) → (∑ x ∈ F, w x) = 1 →
            (∀ p ∈ S, (∑ x ∈ F, if D x.1 x.2 p.1 = p.2 then 0 else w x) ≤ 1/8) →
            votes L S (B*k)) := by
  classical
  refine ⟨33555, by decide, ?_⟩
  intro X _ I _ _ _ k hk _ H D
  obtain ⟨L,hl,ha,-⟩ := GM.complete H D k (fun _ => (Classical.arbitrary I, ∅))
  refine ⟨L,hl,?_⟩
  intro S C _ hc hkC hlow F w hf hw ht herr
  let M (U : Finset (X × Bool)) (x : I × Finset (X × Bool)) :=
    x.2 ∪ U.filter fun p => D x.1 x.2 p.1 = p.2
  let E (U : Finset (X × Bool)) (p : X × Bool) :=
    ∑ x ∈ F, if L (M U x) p.1 = p.2 then (0:ℝ) else w x
  let n := 2*(2*(128*k+2*k)+2*k)
  have hsub (U : Finset (X × Bool)) (x) (hx : x ∈ F) :
      M U x ⊆ U ∪ C := by
    exact Finset.union_subset (fun _ h => Finset.mem_union_right _ ((hf x hx).1 h))
      (fun _ h => Finset.mem_union_left _ (Finset.mem_filter.mp h).1)
  have hlegal (U : Finset (X × Bool)) (x) (hx : x ∈ F) :
      ∃ y, GM.eligible H D k (M U x) y ∧ L (M U x) = D y.1 y.2 := by
    obtain ⟨hxC,hxH,hfit⟩ := hf x hx
    refine ha _ ⟨x,Finset.subset_union_left, (Finset.card_le_card hxC).trans hkC,hxH,?_⟩
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hfit p hp
    exact (Finset.mem_filter.mp hp).2
  have herr' (U : Finset (X × Bool)) (hu : U ⊆ S) (p) (hp : p ∈ U) : E U p ≤ 1/8 := by
    refine le_trans (Finset.sum_le_sum ?_) (herr p (hu hp))
    intro x hx
    by_cases hg : D x.1 x.2 p.1 = p.2
    · obtain ⟨y,hy,he⟩ := hlegal U x hx
      have hmem : p ∈ M U x := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,hg⟩)
      rw [ite_eq_left hg,he,ite_eq_left (hy.2.2.2 p hmem)]
    · rw [ite_eq_right hg]
      split
      · exact hw x hx
      · exact le_rfl
  have hr (U : Finset (X × Bool)) (hu : U ⊆ S) :
      ∃ r : X × Bool → ℝ, (∀ i ∈ S, 0 ≤ r i ∧ r i ≤ ((2*n : ℕ) : ℝ)) ∧
        ∀ i ∈ S, ∀ j ∈ S, i < j → r i + |E U i - E U j| ≤ r j := by
    let d (x : I × Finset (X × Bool)) (p : X × Bool) := decide (L (M U x) p.1 = p.2)
    have hsmall (x) (hx : x ∈ F) : ¬ GV.Pairs.Many S (d x) n := by
      obtain ⟨y,hy,he⟩ := hlegal U x hx
      unfold d
      rw [he]
      exact hlow y.1 y.2 (hy.1.trans ((hsub U x hx).trans (Finset.union_subset hu hc))) hy.2.1
    simpa only [d, E, decide_eq_true_eq] using GV.Grid.avg S d n F w hw ht hsmall
  obtain ⟨K,hK,hcK,a,ha',hat,h⟩ := GV.Grid.low_real S E (2*n) herr' hr GV.cube
  refine ⟨K ∪ C,Finset.union_subset hK hc,?_,GMVotes.mix L S K C F w a M hw ht ha' hat ?_ h⟩
  · apply le_trans (Finset.card_union_le _ _)
    unfold n at hcK
    omega
  · exact fun U hu x hx => (hsub U x hx).trans (Finset.union_subset_union (Finset.mem_powerset.mp hu) (Finset.Subset.refl _))
