import Mathlib

private theorem gram_bound {d : ℕ} (s : Finset ℕ) (a : Fin d → ℕ → ℝ) (c : Fin d → ℝ)
    (M E : ℝ) (h : ∀ i j, |(∑ p ∈ s, a i p * a j p) - (if i = j then M else 0)| ≤ E) :
    |(∑ p ∈ s, (∑ i, c i * a i p)^2) - M * ∑ i, (c i)^2| ≤ E * (∑ i, |c i|)^2 := by
  let B := fun i j => (∑ p ∈ s, a i p * a j p) - (if i = j then M else 0)
  have hsum : (∑ p ∈ s, (∑ i, c i * a i p)^2) =
      ∑ i, ∑ j, c i * c j * (∑ p ∈ s, a i p * a j p) := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hdiag : M * (∑ i, (c i)^2) =
      ∑ i, ∑ j, c i * c j * (if i = j then M else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_ite]
    ring
  have hid : (∑ p ∈ s, (∑ i, c i * a i p)^2) - M * (∑ i, (c i)^2) =
      ∑ i, ∑ j, c i * c j * B i j := by
    rw [hsum, hdiag]
    simp only [B, mul_sub, Finset.sum_sub_distrib]
  rw [hid, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, mul_comm E]
  exact mul_le_mul_of_nonneg_left (h i j) (by positivity)

theorem Conjectures.Goldbach.GlnMinorant : (by
  classical
  exact ∀ (N d : ℕ) (a : Fin d → ℕ → ℝ) (c : Fin d → ℝ) (M E : ℝ),
    let f := fun p => ∑ i, c i * a i p
    (∀ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), ¬ (N-p).Prime → f p ≤ 0) →
    (∀ i j, |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), a i p * a j p) - (if i = j then M else 0)| ≤ E) →
    0 < (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), f p) →
    (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), f p)^2 ≤ ((((Finset.range (N + 1)).filter Nat.Prime).filter fun p => (N-p).Prime).card : ℝ) *
      (M * (∑ i, (c i)^2) + E * (∑ i, |c i|)^2)) := by
  intro N d a c M E f hs hg hp
  let s := (Finset.range (N + 1)).filter Nat.Prime
  let t := s.filter fun p => (N - p).Prime
  have hsub : t ⊆ s := Finset.filter_subset _ _
  have hle : (∑ p ∈ s, f p) ≤ ∑ p ∈ t, f p := by
    refine Finset.sum_le_sum_of_subset_of_nonpos hsub fun p hmem hout => ?_
    exact hs p hmem fun hpr => hout (Finset.mem_filter.mpr ⟨hmem, hpr⟩)
  have hsquare : (∑ p ∈ t, (f p)^2) ≤ ∑ p ∈ s, (f p)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => sq_nonneg (f p)
  have bound : (∑ p ∈ s, (f p)^2) - M * (∑ i, (c i)^2) ≤ E * (∑ i, |c i|)^2 :=
    (le_abs_self _).trans (gram_bound s a c M E hg)
  calc
    (∑ p ∈ s, f p)^2 ≤ (∑ p ∈ t, f p)^2 := pow_le_pow_left₀ hp.le hle 2
    _ ≤ (t.card : ℝ) * (∑ p ∈ t, (f p)^2) := sq_sum_le_card_mul_sum_sq
    _ ≤ (t.card : ℝ) * (M * (∑ i, (c i)^2) + E * (∑ i, |c i|)^2) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact hsquare.trans (sub_le_iff_le_add'.mp bound)
