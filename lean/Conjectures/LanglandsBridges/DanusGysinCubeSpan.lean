import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.LinearAlgebra.Span.Basic

open scoped symmDiff

theorem Conjectures.LanglandsBridges.DanusGysinCubeSpan : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V]
      [Fintype I] [DecidableEq I] (d : ℕ) (c : Finset I → V) (a : Finset I),
      (∀ T, d < T.card → c T = 0) →
      let Q := fun S : Finset I => ∑ T ∈ S.powerset, c T
      Submodule.span k (Set.range Q) =
        Submodule.span k {v | ∃ S, ((S \ a) ∪ (a \ S)).card ≤ d ∧ Q S = v}) := by
  classical
  intro k V I instK instV instM instI instEq d c a hc
  let Q (e : Finset I → V) (S : Finset I) := ∑ T ∈ S.powerset, e T
  have tog (j : I) (S : Finset I) :
      S ∆ {j} = if j ∈ S then S.erase j else insert j S := by
    by_cases hj : j ∈ S
    · ext t
      by_cases ht : t = j
      · subst t
        simp [Finset.mem_symmDiff, hj]
      · simp [Finset.mem_symmDiff, hj, ht]
    · ext t
      by_cases ht : t = j
      · subst t
        simp [Finset.mem_symmDiff, hj]
      · simp [Finset.mem_symmDiff, hj, ht]
  have shiftOne (j : I) (e : Finset I → V) (he : ∀ T, d < T.card → e T = 0) :
      ∃ f : Finset I → V, (∀ T, d < T.card → f T = 0) ∧
        ∀ S, Q f S = Q e (S ∆ {j}) := by
    let f (T : Finset I) := if j ∈ T then - e T else e T + e (insert j T)
    refine ⟨f, ?_, ?_⟩
    · intro T hT
      have hh : d < (insert j T).card :=
        hT.trans_le (Finset.card_le_card (Finset.subset_insert _ _))
      simp [f, he T hT, he _ hh]
    · have ha (S : Finset I) (hj : j ∉ S) : Q f S = Q e (insert j S) := by
        change (∑ T ∈ S.powerset, f T) = ∑ T ∈ (insert j S).powerset, e T
        rw [Finset.sum_powerset_insert hj, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro T hT
        have hN : j ∉ T := fun h => hj ((Finset.mem_powerset.mp hT) h)
        simp [f, hN]
      have hb (S : Finset I) (hj : j ∉ S) : Q f (insert j S) = Q e S := by
        change (∑ T ∈ (insert j S).powerset, f T) = ∑ T ∈ S.powerset, e T
        rw [Finset.sum_powerset_insert hj, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro T hT
        have hN : j ∉ T := fun h => hj ((Finset.mem_powerset.mp hT) h)
        simp [f, hN]
      intro S
      by_cases hj : j ∈ S
      · have hv := hb (S.erase j) (Finset.notMem_erase _ _)
        simpa [tog, hj, Finset.insert_erase hj] using hv
      · simpa [tog, hj] using ha S hj
  have shift (A : Finset I) :
      ∃ e : Finset I → V, (∀ T, d < T.card → e T = 0) ∧
        ∀ S, Q e S = Q c (S ∆ A) := by
    induction A using Finset.induction_on with
    | empty =>
      refine ⟨c, hc, ?_⟩
      intro S
      rw [show (∅ : Finset I) = ⊥ from rfl, symmDiff_bot]
    | @insert j A hj ih =>
      obtain ⟨e, he, hq⟩ := ih
      obtain ⟨f, hf, hq'⟩ := shiftOne j e he
      refine ⟨f, hf, ?_⟩
      intro S
      have hv : A ∆ ({j} : Finset I) = insert j A := by simp [tog, hj]
      rw [hq', hq, symmDiff_assoc, symmDiff_comm ({j} : Finset I) A, hv]
  obtain ⟨e, he, hq⟩ := shift a
  let L : Submodule k V := Submodule.span k {v | ∃ S, (S ∆ a).card ≤ d ∧ Q c S = v}
  change Submodule.span k (Set.range (Q c)) = L
  have hsmall (T : Finset I) (hT : T.card ≤ d) : Q e T ∈ L := by
    apply Submodule.subset_span
    exact ⟨T ∆ a, by simpa using hT, (hq T).symm⟩
  have hcoef (T : Finset I) : e T ∈ L := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases hT : T.card ≤ d
      · have hs : (∑ U ∈ T.powerset.erase T, e U) ∈ L := by
          apply L.sum_mem
          intro U hU
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hU
          exact ih U (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hmem, hne⟩)
        have hQ : (∑ U ∈ T.powerset.erase T, e U) + e T = Q e T :=
          Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (by rfl))
        have hE := L.sub_mem (hsmall T hT) hs
        rw [← hQ, add_sub_cancel_left] at hE
        exact hE
      · rw [he T (lt_of_not_ge hT)]
        exact L.zero_mem
  have hall (T : Finset I) : Q e T ∈ L := by
    apply L.sum_mem
    intro U hU
    exact hcoef U
  refine le_antisymm ?_ ?_
  · apply Submodule.span_le.mpr
    rintro v ⟨S, rfl⟩
    have hh := hall (S ∆ a)
    rw [hq, symmDiff_symmDiff_cancel_right] at hh
    exact hh
  · apply Submodule.span_le.mpr
    rintro v ⟨S, hS, rfl⟩
    exact Submodule.subset_span ⟨S, rfl⟩
