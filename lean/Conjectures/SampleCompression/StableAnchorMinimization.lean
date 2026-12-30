import Mathlib
namespace G1W6Reduce
open Finset
open scoped Classical
abbrev Sample (X : Type) := Finset (X × Bool)
variable {X : Type}
theorem stableMin [Finite X] (cost : Sample X → ℕ) :
    ∃ pick : Sample X → Sample X, ∀ S, pick S ⊆ S ∧
      (pick S).card + cost (pick S) ≤ cost ∅ ∧
      (∀ T ⊆ S, T.Nonempty → cost (pick S) < T.card + cost (pick S ∪ T)) ∧
      ∀ U ⊆ S, pick S ⊆ U → pick U = pick S := by
  let _ := Fintype.ofFinite (Sample X)
  let idx (A : Sample X) := (Fintype.equivFin (Sample X) A).val
  have inj : Function.Injective idx :=
    fun _ _ eq => (Fintype.equivFin (Sample X)).injective (Fin.ext eq)
  let key (A : Sample X) : ℕ ×ₗ (ℕ ×ₗ ℕ) := toLex (A.card + cost A, toLex (cost A, idx A))
  have best : ∀ S : Sample X, ∃ A ∈ S.powerset, ∀ B ∈ S.powerset, key A ≤ key B :=
    fun S => exists_min_image S.powerset key ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  choose pick spec opt using best
  refine ⟨pick,?_⟩
  intro S
  have asub := mem_powerset.mp (spec S)
  refine ⟨asub,?_,?_,?_⟩
  · have h := opt S ∅ (mem_powerset.mpr (empty_subset _))
    simp only [key,Prod.Lex.toLex_le_toLex,card_empty] at h
    omega
  · intro T ts ne
    have h := opt S _ (mem_powerset.mpr (union_subset asub ts))
    have le := card_union_le (pick S) T
    have pos := card_pos.mpr ne
    simp only [key,Prod.Lex.toLex_le_toLex] at h
    omega
  · intro U us au
    have h := opt U _ (mem_powerset.mpr au)
    have g := opt S _ (mem_powerset.mpr ((mem_powerset.mp (spec U)).trans us))
    simp only [key,Prod.Lex.toLex_le_toLex] at h g
    apply inj
    omega

end G1W6Reduce

theorem Conjectures.SampleCompression.StableAnchorMinimization : (by
  classical
  exact ∀ (X : Type) [Finite X] (cost : Finset (X × Bool) → ℕ),
    ∃ pick : Finset (X × Bool) → Finset (X × Bool), ∀ S, pick S ⊆ S ∧
      (pick S).card + cost (pick S) ≤ cost ∅ ∧
      (∀ T ⊆ S, T.Nonempty → cost (pick S) < T.card + cost (pick S ∪ T)) ∧
      ∀ U ⊆ S, pick S ⊆ U → pick U = pick S) := by
  intro X inst cost
  exact G1W6Reduce.stableMin cost
