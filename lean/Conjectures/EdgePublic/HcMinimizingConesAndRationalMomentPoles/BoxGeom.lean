import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Defs

namespace ConeGF

theorem boxGeom {r k : ℕ} (u : Fin k → N r) : ∃ P : Finset (N r),
    (∀ n, n ∈ P ↔ (∃ z : Fin k → ℝ, (∀ l, 0 ≤ z l ∧ z l < 1) ∧ X n = comb u z)) ∧
    ∀ n z, (∀ l, 0 ≤ z l) → X n = comb u z →
      ∃ e ∈ P, ∃ d : Fin k → ℕ, ∀ i, n i = e i + ∑ l, d l * u l i := by
  classical
  let inside := fun n : N r =>
    ∃ z : Fin k → ℝ, (∀ l, 0 ≤ z l ∧ z l < 1) ∧ X n = comb u z
  let top : N r := fun i => ∑ l, u l i
  let P := (Finset.Iic top).filter inside
  have mem (n : N r) : n ∈ P ↔ inside n := by
    refine Finset.mem_filter.trans ⟨And.right, fun hn => ⟨Finset.mem_Iic.mpr ?_, hn⟩⟩
    obtain ⟨z, hz, he⟩ := hn
    intro i
    have h : (n i : ℝ) ≤ ∑ l, (u l i : ℝ) := by
      change X n i ≤ _
      rw [he]
      exact Finset.sum_le_sum fun l _ =>
        mul_le_of_le_one_left (Nat.cast_nonneg _) (hz l).2.le
    exact_mod_cast h
  refine ⟨P, mem, ?_⟩
  intro n z hz he
  let d := fun l => ⌊z l⌋₊
  let y := fun l => z l - (d l : ℝ)
  have hy (l : Fin k) : 0 ≤ y l ∧ y l < 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le (hz l)),
      sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (z l))⟩
  let m : N r := fun i => ∑ l, d l * u l i
  have hs (i : Fin r) : comb u y i = (n i : ℝ) - (m i : ℝ) := by
    change _ = X n i - _
    rw [he]
    simp only [comb, X, m, y, sub_mul, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_mul]
  have hm (i : Fin r) : m i ≤ n i := by
    have h : 0 ≤ (n i : ℝ) - (m i : ℝ) := by
      rw [← hs]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (hy l).1 (Nat.cast_nonneg _)
    exact_mod_cast sub_nonneg.mp h
  refine ⟨n - m, (mem _).mpr ⟨y, hy, ?_⟩, d, fun i => Nat.sub_add_cancel (hm i) |>.symm⟩
  funext i
  change ((n i - m i : ℕ) : ℝ) = _
  rw [Nat.cast_sub (hm i), hs]

end ConeGF
