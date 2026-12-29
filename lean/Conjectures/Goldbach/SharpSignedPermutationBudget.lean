import Mathlib

private lemma zero_sum_interval_bound {α : Type} (s : Finset α) (f : α → ℝ) (r : ℝ)
    (hzero : ∑ i ∈ s, f i = 0) :
    (∀ x : α → ℝ, (∀ i ∈ s, |x i - r| ≤ 1 / 2) → |∑ i ∈ s, f i * x i| ≤ (∑ i ∈ s, |f i|) / 2) ∧
    ∃ x : α → ℝ, (∀ i ∈ s, |x i - r| ≤ 1 / 2) ∧ (∑ i ∈ s, f i * x i) = (∑ i ∈ s, |f i|) / 2 := by
  have hshift : ∀ x : α → ℝ, ∑ i ∈ s, f i * x i = ∑ i ∈ s, f i * (x i - r) := by
    intro x
    have h1 : ∀ i : α, f i * x i = f i * (x i - r) + f i * r := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hzero, zero_mul, add_zero]
  constructor
  · intro x hx
    rw [hshift x]
    calc
      |∑ i ∈ s, f i * (x i - r)| ≤ ∑ i ∈ s, |f i * (x i - r)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, |f i| * |x i - r| := by simp_rw [abs_mul]
      _ ≤ ∑ i ∈ s, |f i| * (1 / 2) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact mul_le_mul_of_nonneg_left (hx i hi) (abs_nonneg _)
      _ = (∑ i ∈ s, |f i|) / 2 := by
        rw [← Finset.sum_mul]
        ring
  · refine ⟨fun i => if 0 ≤ f i then r + 1 / 2 else r - 1 / 2, ?_, ?_⟩
    · intro i _
      dsimp only
      split_ifs <;> norm_num
    · rw [hshift]
      have hterm : ∀ i : α, f i * ((if 0 ≤ f i then r + 1 / 2 else r - 1 / 2) - r) = |f i| / 2 := by
        intro i
        split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · push Not at h
          rw [abs_of_neg h]; ring
      simp_rw [hterm, ← Finset.sum_div]

theorem Conjectures.Goldbach.SharpSignedPermutationBudget : (by
  classical
  exact (∀ (α : Type) (s : Finset α) (f : α → ℝ) (r : ℝ), (∑ i ∈ s, f i) = 0 →
    let B := (∑ i ∈ s, |f i|)/2
    (∀ x : α → ℝ, (∀ i ∈ s, |x i-r| ≤ 1/2) → |∑ i ∈ s, f i*x i| ≤ B) ∧
    ∃ x : α → ℝ, (∀ i ∈ s, |x i-r| ≤ 1/2) ∧ (∑ i ∈ s, f i*x i) = B) ∧
    (∀ (α β : Type) [Fintype α] [DecidableEq α] [Fintype β]
    (x y : β → α), (∀ b, x b ≠ y b) →
    let S := fun p : Equiv.Perm α => ((Equiv.Perm.sign p : ℤ) : ℝ)
    let B := ∑ _b : β, (∑ p : Equiv.Perm α, |S p|)/2
    (∀ (f : β → Equiv.Perm α → ℝ) (r : β → ℝ),
      let D := fun b p => f b p - f b (p * Equiv.swap (x b) (y b))
      (∀ b, 2 * (∑ p, S p * f b p) = ∑ p, S p * D b p) ∧
      2 * |∑ b, ∑ p, S p * f b p| ≤ ∑ b, ∑ p, |D b p| ∧
      ((∀ b p, |f b p-r b| ≤ 1/2) → |∑ b, ∑ p, S p * f b p| ≤ B)) ∧
    ∀ r : β → ℝ, ∃ f : β → Equiv.Perm α → ℝ,
      (∀ b p, |f b p-r b| ≤ 1/2) ∧ (∑ b, ∑ p, S p * f b p) = B)) := by
  classical
  constructor
  · intro α s f r hzero B
    exact zero_sum_interval_bound s f r hzero
  · intro α β _ _ _ x y hxy S B
    have hS_swap : ∀ (b : β) (p : Equiv.Perm α), S (p * Equiv.swap (x b) (y b)) = -S p := by
      intro b p
      dsimp only [S]
      rw [map_mul, Equiv.Perm.sign_swap (hxy b)]
      simp [Units.val_mul]
    have hS_abs : ∀ p : Equiv.Perm α, |S p| = 1 := by
      intro p
      dsimp only [S]
      rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h] <;> norm_num
    have hswap_sum : ∀ (b : β) (g : Equiv.Perm α → ℝ),
        ∑ p : Equiv.Perm α, S p * g (p * Equiv.swap (x b) (y b)) =
          -∑ p : Equiv.Perm α, S p * g p := by
      intro b g
      have heq := Equiv.sum_comp (Equiv.mulRight (Equiv.swap (x b) (y b)))
        (fun p : Equiv.Perm α => S p * g (p * Equiv.swap (x b) (y b)))
      rw [← heq]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro p _
      simp only [Equiv.coe_mulRight, mul_assoc, Equiv.swap_mul_self, mul_one, hS_swap b p]
      ring
    have hS_zero : ∀ b : β, ∑ p : Equiv.Perm α, S p = 0 := by
      intro b
      have h := hswap_sum b (fun _ => (1 : ℝ))
      simp only [mul_one] at h
      linarith
    have h2eq : ∀ (f : β → Equiv.Perm α → ℝ) (b : β),
        2 * (∑ p : Equiv.Perm α, S p * f b p) =
          ∑ p : Equiv.Perm α, S p * (f b p - f b (p * Equiv.swap (x b) (y b))) := by
      intro f b
      simp_rw [mul_sub, Finset.sum_sub_distrib, hswap_sum b (f b)]
      ring
    constructor
    · intro f r D
      refine ⟨fun b => h2eq f b, ?_, ?_⟩
      · calc
          2 * |∑ b : β, ∑ p : Equiv.Perm α, S p * f b p|
            = |2 * ∑ b : β, ∑ p : Equiv.Perm α, S p * f b p| := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ = |∑ b : β, ∑ p : Equiv.Perm α, S p * D b p| := by
              rw [Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl ?_
              intro b _
              exact h2eq f b
          _ ≤ ∑ b : β, |∑ p : Equiv.Perm α, S p * D b p| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b : β, ∑ p : Equiv.Perm α, |D b p| := by
              refine Finset.sum_le_sum ?_
              intro b _
              calc
                |∑ p : Equiv.Perm α, S p * D b p|
                  ≤ ∑ p : Equiv.Perm α, |S p * D b p| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ p : Equiv.Perm α, |D b p| := by
                  refine Finset.sum_congr rfl ?_
                  intro p _
                  rw [abs_mul, hS_abs p, one_mul]
      · intro hf
        calc
          |∑ b : β, ∑ p : Equiv.Perm α, S p * f b p|
            ≤ ∑ b : β, |∑ p : Equiv.Perm α, S p * f b p| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _b : β, (∑ p : Equiv.Perm α, |S p|) / 2 := by
              refine Finset.sum_le_sum ?_
              intro b _
              exact (zero_sum_interval_bound Finset.univ S (r b) (hS_zero b)).1 (f b) (fun p _ => hf b p)
    · intro r
      choose f hf_bd hf_eq using fun b : β =>
        (zero_sum_interval_bound Finset.univ S (r b) (hS_zero b)).2
      refine ⟨f, fun b p => hf_bd b p (Finset.mem_univ p), ?_⟩
      refine Finset.sum_congr rfl ?_
      intro b _
      exact hf_eq b
