import Mathlib

theorem Conjectures.Goldbach.CenteredTriangleIncrement : (by
  classical
  exact ∀ N : ℕ,
    let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ)
    (∑ a ∈ Finset.Icc 1 (N + 1), ∑ b ∈ Finset.Icc 1 (N + 1 - a), z a * z b) =
      (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b) +
        ∑ a ∈ Finset.Icc 1 N, z a * z (N + 1 - a)) := by
  intro N z
  have hsplit : ∀ s : Finset ℕ, ∀ f g : ℕ → ℝ,
      (∑ a ∈ s, (f a + g a)) = (∑ a ∈ s, f a) + ∑ a ∈ s, g a := by
    intro s
    induction s using Finset.induction with
    | empty => intro f g; simp
    | insert a s ha ih =>
        intro f g
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih]
        ring
  have hkey : ∀ a ∈ Finset.Icc 1 N,
      (∑ b ∈ Finset.Icc 1 (N + 1 - a), z a * z b) =
        (∑ b ∈ Finset.Icc 1 (N - a), z a * z b) + z a * z (N + 1 - a) := by
    intro a ha
    obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha
    have h1 : N + 1 - a = (N - a) + 1 := by omega
    rw [h1, Finset.sum_Icc_succ_top (by omega)]
  calc (∑ a ∈ Finset.Icc 1 (N + 1), ∑ b ∈ Finset.Icc 1 (N + 1 - a), z a * z b)
      = ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N + 1 - a), z a * z b := by
        rw [Finset.sum_Icc_succ_top (by omega : (1 : ℕ) ≤ N + 1)]
        simp
    _ = ∑ a ∈ Finset.Icc 1 N,
          ((∑ b ∈ Finset.Icc 1 (N - a), z a * z b) + z a * z (N + 1 - a)) :=
        Finset.sum_congr rfl hkey
    _ = (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b) +
          ∑ a ∈ Finset.Icc 1 N, z a * z (N + 1 - a) :=
        hsplit (Finset.Icc 1 N) _ _
