import Mathlib

open Finset
open scoped Classical

theorem Conjectures.SampleCompression.ClassSizeCapacityBound : (by
  classical
  let Sample (X : Type) := Finset (X × Bool)
  let Family (X : Type) := Finset (Sample X)
  let fits {X : Type} (f : X → Bool) (S : Sample X) : Prop :=
    ∀ x y, (x,y) ∈ S → f x = y
  let valid {X : Type} (H : Set (X → Bool)) (m : ℕ) (S : Sample X) : Prop :=
    (∃ h ∈ H, fits h S) ∧ S.card = m
  let keys (X : Type) [Fintype X] (k : ℕ) := (Finset.univ : Sample X).powersetCard k
  let wins {X : Type} (F : Family X) (T : Sample X) (f : X → Bool) :=
    F.filter fun S => T ⊆ S ∧ fits f S
  let cap {X : Type} [Fintype X] (F : Family X) (T : Sample X) :=
    Finset.univ.sup fun f : X → Bool => (wins F T f).card
  let total {X : Type} [Fintype X] (F : Family X) (k : ℕ) := ∑ T ∈ keys X k, cap F T
  let size {X : Type} [Fintype X] (H : Set (X → Bool)) : ℕ :=
    (Finset.univ.filter fun f : X → Bool => f ∈ H).card
  exact
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (m k : ℕ) (F : Family X),
      (∀ Q ∈ F, valid H m Q) →
      F.card * m.choose k ≤ size H * total F k ∧
      (size H ≤ m.choose k → F.card ≤ total F k)) := by
  classical
  intro Sample Family fits valid keys wins cap total size X inst H m k F hv
  let K := keys X k
  let R := (univ : Finset (X → Bool)).filter (fun h => h ∈ H)
  have messages (S : Sample X) (hs : S ∈ F) :
      (K.filter (fun T => T ⊆ S)).card = m.choose k := by
    have he : K.filter (fun T => T ⊆ S) = S.powersetCard k := by
      ext T
      rw [mem_filter]
      constructor
      · rintro ⟨ht,sub⟩
        exact mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp ht).2⟩
      · intro ht
        obtain ⟨sub,ct⟩ := mem_powersetCard.mp ht
        exact ⟨mem_powersetCard.mpr ⟨subset_univ T,ct⟩,sub⟩
    rw [he,card_powersetCard,(hv S hs).2]
  have covered (T : Sample X) :
      (F.filter (fun S => T ⊆ S)).card ≤ R.card * cap F T := by
    calc
      _ ≤ (R.biUnion (wins F T)).card := by
        apply card_le_card
        intro S hS
        obtain ⟨hs,sub⟩ := mem_filter.mp hS
        obtain ⟨h,hh,hfits⟩ := (hv S hs).1
        refine mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,hh⟩,?_⟩
        have addFit (q : Sample X → Prop) (hq : q S) :
            S ∈ F.filter (fun U => T ⊆ U ∧ q U) :=
          mem_filter.mpr ⟨hs,sub,hq⟩
        exact addFit (fits h) hfits
      _ ≤ ∑ h ∈ R, (wins F T h).card := card_biUnion_le
      _ ≤ ∑ _h ∈ R, cap F T := by
        apply sum_le_sum
        intro h _
        exact le_sup (f := fun g => (wins F T g).card) (mem_univ h)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have bound : F.card * m.choose k ≤ size H * total F k := by
    calc
      _ = ∑ _S ∈ F, m.choose k := by rw [sum_const,smul_eq_mul]
      _ = ∑ S ∈ F, (K.filter (fun T => T ⊆ S)).card :=
        sum_congr rfl fun S hs => (messages S hs).symm
      _ = ∑ T ∈ K, (F.filter (fun S => T ⊆ S)).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ ∑ T ∈ K, R.card * cap F T := sum_le_sum fun T _ => covered T
      _ = _ := by rw [← mul_sum]
  refine ⟨bound,?_⟩
  intro hs
  by_cases hn : F.Nonempty
  · obtain ⟨S,hS⟩ := hn
    obtain ⟨h,hh,_⟩ := (hv S hS).1
    have hp : 0 < size H := card_pos.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [Nat.mul_comm (size H) F.card]
    exact (Nat.mul_le_mul_left _ hs).trans bound
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

