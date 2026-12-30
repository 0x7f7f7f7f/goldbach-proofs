import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion

namespace GV.Grid

open Finset GV.Pairs

/-- Extend a two-colouring across any gaps in its domain, by making
it constant on every level of a nondecreasing integer rank. -/
theorem probe_extend_rank {P : Type} [LinearOrder P] {A : Finset P} {b : P → Bool} {n : ℕ}
    (h : ¬ Many A b n) :
    ∃ d : P → Bool, (∀ i ∈ A, d i = b i) ∧
      ∃ r : P → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ ((2*n : ℕ) : ℝ)) ∧
        ∀ i j, i < j → r i + (if d i = d j then 0 else 1) ≤ r j := by
  classical
  let a (i : P) := height (A.filter (· < i)) b
  let c (i : P) := height (A.filter (· ≤ i)) b
  let q (i : P) := a i + c i
  have ac (i : P) : a i ≤ c i := by
    apply height_mono
    intro x hx
    obtain ⟨hxs,hxi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxs,hxi.le⟩
  have ca (i j : P) (hlt : i < j) : c i ≤ a j := by
    apply height_mono
    intro x hx
    obtain ⟨hxs,hxi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxs,hxi.trans_lt hlt⟩
  have separate {i j : P} (hi : i ∈ A) (hj : j ∈ A) (hlt : i < j)
      (hne : b i ≠ b j) : q i < q j := by
    have hstep : a i + 1 ≤ c j :=
      le_height (append_pair hi hj hlt hne (height_spec _ _))
    have := ca i j hlt
    unfold q
    omega
  let d (i : P) := decide (∃ j ∈ A, q j = q i ∧ b j = true)
  refine ⟨d, ?_, fun i => (q i : ℝ), ?_, ?_⟩
  · intro i hi
    by_cases hb : b i = true
    · rw [hb]
      exact decide_eq_true ⟨i,hi,rfl,hb⟩
    · have hn : ¬ ∃ j ∈ A, q j = q i ∧ b j = true := by
        rintro ⟨j,hj,he,hbj⟩
        have hne : b i ≠ b j := fun hbij => hb (hbij.trans hbj)
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact (separate hi hj hlt hne).ne he.symm
        · exact hne (congrArg b heq)
        · exact (separate hj hi hgt hne.symm).ne he
      simp [d,hn,hb]
  · intro i
    have hs : height A b < n :=
      lt_of_not_ge fun hle => h ((height_spec A b).restrict (Subset.refl A) hle)
    have hc : c i ≤ height A b := height_mono b (filter_subset _ _)
    have ha := ac i
    unfold q
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (by omega)⟩
  · intro i j hij
    have hle : q i ≤ q j := by
      have h₁ := ca i j hij
      have h₂ := ac i
      have h₃ := ac j
      unfold q
      omega
    by_cases hbj : d i = d j
    · rw [ite_eq_left hbj, add_zero]
      exact Nat.cast_le.mpr hle
    · have hne : q i ≠ q j := by
        intro he
        apply hbj
        simp [d,he]
      rw [ite_eq_right hbj, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
      exact Nat.cast_le.mpr (by omega)

end GV.Grid
