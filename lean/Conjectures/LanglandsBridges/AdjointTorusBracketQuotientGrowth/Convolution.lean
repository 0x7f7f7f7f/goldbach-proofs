import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Tilt

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

noncomputable section
open scoped Classical
namespace ATQ

/-- A convolution with the first input indexed starting at degree one. -/
def conv1 (c g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, c k * g (n-1-k)

/-- The powers contributed to the logarithmic derivative by one basis vector. -/
def gamma (j : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  if k < j then 0 else if k = j then p * ((j+1 : ℕ) : ℝ)
  else p * ((-1:ℝ)^(j+1)) * gamma j p (k-j-1)
termination_by k

theorem gamma_low {j k : ℕ} (h : k < j) (p : ℝ) : gamma j p k = 0 := by
  rw [gamma,ite_eq_left h]

theorem gamma_same (j : ℕ) (p : ℝ) : gamma j p j = p * ((j+1 : ℕ) : ℝ) := by
  rw [gamma,ite_eq_right (lt_irrefl _),ite_eq_left rfl]

theorem gamma_high {j k : ℕ} (h : j < k) (p : ℝ) :
    gamma j p k = p * ((-1:ℝ)^(j+1)) * gamma j p (k-j-1) := by
  rw [gamma,ite_eq_right h.not_gt,ite_eq_right h.ne']

theorem gamma_short {j k : ℕ} (h : j < k) (h' : k < j+j+1) (p : ℝ) :
    gamma j p k = 0 := by
  rw [gamma_high h,gamma_low (by omega : k-j-1 < j),mul_zero]

theorem conv_gamma (g T : ℕ → ℝ) (j : ℕ) (p : ℝ)
    (hz : ∀ n, n ≤ j → T n = 0)
    (hr : ∀ m, T (j+1+m) = p * (((-1:ℝ)^(j+1)) * T m + ((j+1:ℕ) : ℝ) * g m)) :
    ∀ n, conv1 (gamma j p) g n = T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ j
    · rw [hz n h]
      apply Finset.sum_eq_zero
      intro k hk
      rw [gamma_low ((Finset.mem_range.mp hk).trans_le h),zero_mul]
    obtain ⟨m,rfl⟩ : ∃ m, n = j+1+m := ⟨n-(j+1),by omega⟩
    rw [hr, ← ih m (by omega)]
    unfold conv1
    rw [Finset.sum_range_add, Finset.sum_range_succ]
    have he : ∑ k ∈ Finset.range j, gamma j p k * g (j+1+m-1-k) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [gamma_low (Finset.mem_range.mp hk),zero_mul]
    rw [he,zero_add,gamma_same,show j+1+m-1-j=m by omega]
    have hs : ∑ k ∈ Finset.range m, gamma j p (j+1+k) * g (j+1+m-1-(j+1+k)) =
        (p * (-1:ℝ)^(j+1)) * ∑ k ∈ Finset.range m, gamma j p k * g (m-1-k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gamma_high (by omega : j < j+1+k),show j+1+k-j-1=k by omega,
        show j+1+m-1-(j+1+k)=m-1-k by omega,mul_assoc]
    rw [hs]
    ring

end ATQ
