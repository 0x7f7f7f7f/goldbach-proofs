import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Psi

noncomputable section
open scoped Classical
namespace AQ

/-- A convolution with the first input indexed starting at degree one. -/
def conv1 (c g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, c k * g (n-1-k)

theorem conv1_inj {c d g : ℕ → ℂ} (hg : g 0 = 1) (he : ∀ n, conv1 c g n = conv1 d g n) :
    c = d := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := he (n+1)
    simp only [conv1,Finset.sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,hg,mul_one] at h
    have hs : ∑ k ∈ Finset.range n, c k * g (n-k) = ∑ k ∈ Finset.range n, d k * g (n-k) :=
      Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
    rw [hs] at h
    exact add_left_cancel h

/-- The powers contributed to the logarithmic derivative by one basis vector. -/
def gamma (j : ℕ) (p : ℂ) (k : ℕ) : ℂ :=
  if k < j then 0 else if k = j then p * ((j+1 : ℕ) : ℂ)
  else p * ((-1:ℂ)^(j+1)) * gamma j p (k-j-1)
termination_by k

theorem gamma_low {j k : ℕ} (h : k < j) (p : ℂ) : gamma j p k = 0 := by
  rw [gamma,ite_eq_left h]

theorem gamma_same (j : ℕ) (p : ℂ) : gamma j p j = p * ((j+1 : ℕ) : ℂ) := by
  rw [gamma,ite_eq_right (lt_irrefl _),ite_eq_left rfl]

theorem gamma_high {j k : ℕ} (h : j < k) (p : ℂ) :
    gamma j p k = p * ((-1:ℂ)^(j+1)) * gamma j p (k-j-1) := by
  rw [gamma,ite_eq_right h.not_gt,ite_eq_right h.ne']

theorem gamma_short {j k : ℕ} (h : j < k) (h' : k < j+j+1) (p : ℂ) :
    gamma j p k = 0 := by
  rw [gamma_high h,gamma_low (by omega : k-j-1 < j),mul_zero]

theorem norm_gamma (j k : ℕ) {p : ℂ} (hp : ‖p‖ = 1) :
    ‖gamma j p k‖ ≤ ((j+1:ℕ) : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_trichotomy k j with h | rfl | h
    · rw [gamma_low h,norm_zero]; positivity
    · rw [gamma_same,norm_mul,hp,one_mul,Complex.norm_natCast]
    · rw [gamma_high h,norm_mul,norm_mul, hp, norm_pow, norm_neg,norm_one,
        one_pow,one_mul,one_mul]
      exact ih _ (by omega)

theorem conv_gamma (g T : ℕ → ℂ) (j : ℕ) (p : ℂ)
    (hz : ∀ n, n ≤ j → T n = 0)
    (hr : ∀ m, T (j+1+m) = p * (((-1:ℂ)^(j+1)) * T m + ((j+1:ℕ) : ℂ) * g m)) :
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
        (p * (-1:ℂ)^(j+1)) * ∑ k ∈ Finset.range m, gamma j p k * g (m-1-k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gamma_high (by omega : j < j+1+k),show j+1+k-j-1=k by omega,
        show j+1+m-1-(j+1+k)=m-1-k by omega,mul_assoc]
    rw [hs]
    ring

end AQ
