import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

theorem Conjectures.AiFoundations.SignedResidualCertificate : (by
  classical
  exact ∀ (I S : Type) [Fintype I] [Fintype S]
     (s : S → I → ℝ) (d : S → ℝ) (p : I → ℝ) (μ : S → ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∀ j, 0 ≤ μ j) → (∑ j, μ j) = 1 → (∀ j i, s j i ^ 2 = 1) →
    let H := ∑ j, μ j * d j ^ 2
    let u := fun i => ∑ j, μ j * d j * s j i
    let w := fun i => u i / H
    let f := fun j (k : I → ℝ) => ∑ i, p i * (s j i - d j * k i)^2
    let D := 1 - ∑ i, p i * u i ^ 2 / H
    0 < H →
    (∀ k, (∑ j, μ j * f j k) = D + H * ∑ i, p i * (k i - w i)^2) ∧
    (∀ k, ∃ j, D + H * (∑ i, p i * (k i - w i)^2) ≤ f j k) ∧
    (∀ ε : ℝ, 0 ≤ ε → (∀ j, f j w ≤ D + ε) →
      ∀ k, (∀ j, f j k ≤ D + ε) → H * (∑ i, p i * (k i - w i)^2) ≤ ε)) := by
  intro I S _ _ s d p μ hp0 hp1 hμ0 hμ1 hs H u w f D hH
  have hH0 : H ≠ 0 := ne_of_gt hH
  have h1 : ∀ k, (∑ j, μ j * f j k) = D + H * ∑ i, p i * (k i - w i) ^ 2 := by
    intro k
    have hinner : ∀ i, ∑ j, μ j * (s j i - d j * k i) ^ 2 =
        1 - u i ^ 2 / H + H * (k i - w i) ^ 2 := by
      intro i
      have hterm : ∀ j, μ j * (s j i - d j * k i) ^ 2 =
          μ j - 2 * k i * (μ j * d j * s j i) + k i ^ 2 * (μ j * d j ^ 2) := by
        intro j
        have hsji := hs j i
        calc
          μ j * (s j i - d j * k i) ^ 2
              = μ j * s j i ^ 2 - 2 * k i * (μ j * d j * s j i) + k i ^ 2 * (μ j * d j ^ 2) := by ring
          _ = μ j * 1 - 2 * k i * (μ j * d j * s j i) + k i ^ 2 * (μ j * d j ^ 2) := by rw [hsji]
          _ = μ j - 2 * k i * (μ j * d j * s j i) + k i ^ 2 * (μ j * d j ^ 2) := by ring
      calc
        ∑ j, μ j * (s j i - d j * k i) ^ 2
            = ∑ j, (μ j - 2 * k i * (μ j * d j * s j i) + k i ^ 2 * (μ j * d j ^ 2)) := by
              refine Finset.sum_congr rfl fun j _ => hterm j
        _ = (∑ j, μ j) - 2 * k i * (∑ j, μ j * d j * s j i) + k i ^ 2 * (∑ j, μ j * d j ^ 2) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 1 - 2 * k i * u i + k i ^ 2 * H := by
              rw [hμ1]
        _ = 1 - u i ^ 2 / H + H * (k i - w i) ^ 2 := by
              dsimp only [w]
              field_simp [hH0]
              ring
    calc
      ∑ j, μ j * f j k
          = ∑ j, ∑ i, μ j * (p i * (s j i - d j * k i) ^ 2) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [f]
            rw [Finset.mul_sum]
      _ = ∑ i, ∑ j, μ j * (p i * (s j i - d j * k i) ^ 2) := Finset.sum_comm
      _ = ∑ i, p i * ∑ j, μ j * (s j i - d j * k i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, p i * (1 - u i ^ 2 / H + H * (k i - w i) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hinner i]
      _ = ∑ i, (p i - p i * u i ^ 2 / H + H * (p i * (k i - w i) ^ 2)) := by
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, p i) - (∑ i, p i * u i ^ 2 / H) + H * ∑ i, p i * (k i - w i) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = D + H * ∑ i, p i * (k i - w i) ^ 2 := by
            dsimp only [D]
            rw [hp1]
  have h2 : ∀ k, ∃ j, D + H * (∑ i, p i * (k i - w i) ^ 2) ≤ f j k := by
    intro k
    by_contra h
    have hlt : ∀ j, f j k < D + H * (∑ i, p i * (k i - w i) ^ 2) := by
      intro j
      exact lt_of_not_ge fun hge => h ⟨j, hge⟩
    have hex : ∃ j : S, 0 < μ j := by
      by_contra hno
      have hzero : ∀ j : S, μ j = 0 := by
        intro j
        exact le_antisymm (le_of_not_gt fun hpos => hno ⟨j, hpos⟩) (hμ0 j)
      have hsum0 : (∑ j, μ j) = 0 := Finset.sum_eq_zero fun j _ => hzero j
      linarith
    rcases hex with ⟨j0, hj0⟩
    have hstrict :
        (∑ j, μ j * f j k) <
          ∑ j, μ j * (D + H * (∑ i, p i * (k i - w i) ^ 2)) := by
      refine Finset.sum_lt_sum ?_ ⟨j0, Finset.mem_univ j0, mul_lt_mul_of_pos_left (hlt j0) hj0⟩
      intro j _
      exact mul_le_mul_of_nonneg_left (le_of_lt (hlt j)) (hμ0 j)
    have havg :
        (∑ j, μ j * (D + H * (∑ i, p i * (k i - w i) ^ 2))) =
          D + H * (∑ i, p i * (k i - w i) ^ 2) := by
      rw [← Finset.sum_mul, hμ1, one_mul]
    rw [h1 k, havg] at hstrict
    exact lt_irrefl _ hstrict
  refine ⟨h1, h2, ?_⟩
  intro ε _ _ k hk
  rcases h2 k with ⟨j, hj⟩
  have hjk := hk j
  linarith
