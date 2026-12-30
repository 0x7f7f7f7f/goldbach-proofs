import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.Goldbach.PiDivisorKernel : (by
  classical
  exact
    ∀ (N : ℕ) (X : Finset ℕ), (∀ x ∈ X, x ≤ N) →
    ∀ (w C : ℕ → ℝ),
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let S := (Finset.Icc 1 N).filter Squarefree
    let F := fun x d : ℕ => if d ∈ x.divisors then w d else 0
    let A := fun d e : ℕ => ∑ x ∈ X, F x d * F (N-x) e * C e
    let H := fun (f : ℕ → ℝ) (n : ℕ) => ∑ d ∈ n.divisors, μ d * f d * w d
    let B := ∑ x ∈ X, H (fun _ => 1) x * H C (N-x)
    B = ∑ d ∈ S, ∑ e ∈ S, A d e * μ d * μ e) := by
  classical
  intro N X hx w C μ S F A H B
  have conv (f : ℕ → ℝ) (n : ℕ) (hn : n ≤ N) :
      H f n = ∑ d ∈ S, μ d * f d * F n d := by
    let T := n.divisors ∪ S
    have e : H f n = ∑ d ∈ T, μ d * f d * F n d := by
      have h := sum_subset (show n.divisors ⊆ T from subset_union_left)
        (f := fun d => μ d * f d * F n d) (by intro d _ hd; simp only [F,if_neg hd,mul_zero])
      rw [← h]
      apply sum_congr rfl
      intro d hd
      simp only [F,if_pos hd]
    rw [e]
    symm
    apply sum_subset subset_union_right
    intro d _ hd
    by_cases h : d ∈ n.divisors
    · obtain ⟨h1,h2⟩ := Nat.mem_divisors.mp h
      have ns : ¬ Squarefree d := fun he => hd (mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero h2),
          (Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1).trans hn⟩,he⟩)
      simp [μ, ArithmeticFunction.moebius_eq_zero_of_not_squarefree ns]
    · simp only [F,if_neg h,mul_zero]
  unfold B A
  simp only [sum_mul]
  conv_rhs =>
    enter [2,d]
    rw [sum_comm]
  rw [sum_comm (s := S) (t := X)]
  apply sum_congr rfl
  intro x h
  rw [conv _ _ (hx x h),conv _ _ (Nat.sub_le _ _),sum_mul]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  ring
