import Mathlib
import Conjectures.TriangleLogSaving.Tl01.Glue

theorem Conjectures.TriangleLogSaving.Tl01 : (open scoped Classical in
let shape := fun (S : Finset ℕ) (H : ℕ → ℕ → ℂ) =>
 (∀ i ∈ S, H i i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
  H j i = star (H i j) ∧ ‖H i j‖ = 1
let tri := fun (S : Finset ℕ) (P : ℕ → ℕ → ℕ → Prop) =>
 ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i < j → j < l → P i j l
let val := fun (H : ℕ → ℕ → ℂ) (i j l : ℕ) => (H i j * H j l * H l i).re
let exactOn := fun (c : ℕ → ℕ → ℕ → ℝ) (S : Finset ℕ) =>
 ∃ H, shape S H ∧ tri S (fun i j l => val H i j l = c i j l)
let localOn := fun (c : ℕ → ℕ → ℕ → ℝ) (V : Finset ℕ) (r : ℕ) =>
 ∀ S : Finset ℕ, S ⊆ V → S.card ≤ r → exactOn c S
∀ r : ℕ, 4 ≤ r → ∃ N : ℕ, r < N ∧
 ∃ c : ℕ → ℕ → ℕ → ℝ,
  let V := Finset.range N
  tri V (fun i j l => |c i j l| ≤ 1/2) ∧ localOn c V r ∧
  ∀ H, shape V H → ∃ i ∈ V, ∃ j ∈ V, ∃ l ∈ V,
   i < j ∧ j < l ∧ 1/100 ≤ |val H i j l - c i j l|) := by
  classical
  intro shape tri val exactOn localOn r hr
  let m := 2*r+3
  have hm : 5 ≤ m := by unfold m; omega
  have ho : m % 2 = 1 := by unfold m; omega
  refine ⟨m+1, by unfold m; omega, TLS01.chart m, ?_⟩
  intro V
  refine ⟨?_, ?_, ?_⟩
  · intro i _ j _ k _ _ _
    exact TLS01.bound m i j k
  · intro S hs hcard
    have hlt : S.card < (Finset.Icc 1 m).card := by
      rw [Nat.card_Icc]
      unfold m
      omega
    obtain ⟨t,ht,htS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨ht1,ht2⟩ := Finset.mem_Icc.mp ht
    have ne (i : ℕ) (hi : i ∈ S) : i ≠ t := fun e => htS (e ▸ hi)
    refine ⟨TLS01.witness m t, ⟨?_,?_⟩, ?_⟩
    · intro i _
      simp [TLS01.witness]
    · intro i _ j _ h
      exact TLS01.herm m t i j h
    · intro i hi j hj k hk hij hjk
      have hk' : k < m+1 := Finset.mem_range.mp (hs hk)
      exact TLS01.realizable hm ho ht1 ht2 (ne i hi) (ne j hj) (ne k hk) (by omega) hij hjk
  · intro H h
    exact TLS01.obstruction m hm ho H h.2
