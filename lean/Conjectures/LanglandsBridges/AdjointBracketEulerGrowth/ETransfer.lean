import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.EWalks
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Convolution

/-!
The complement of the allowed transition matrix is a rank-one perturbation.
A telescoping argument gives the logarithmic trace formula directly.
-/

noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG.Passage

variable (δ : Direction)

private theorem rank_sum (t : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), mass δ t (n-k) • (compM δ t ^ k * rowM δ t) =
      allM δ t ^ n * rowM δ t := by
  induction n with
  | zero => simp [H_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,pow_zero,one_mul,pow_succ' (compM δ t),
      Matrix.mul_assoc,← Matrix.mul_smul (R := ℝ) (compM δ t),← Matrix.mul_sum,ih]
    rw [← rowM_mul,← Matrix.mul_assoc,← Matrix.add_mul,← Matrix.add_mul]
    have he : compM δ t + rowM δ t = allM δ t := by
      rw [← rank_one,add_sub_cancel]
    rw [he,pow_succ']

private theorem rank_sum_trace (t : ℝ) (n r : ℕ) :
    ∑ k ∈ Finset.range (n+1),
      Matrix.trace (compM δ t ^ k * rowM δ t * allM δ t ^ r) * mass δ t (n-k) =
      mass δ t (n+r+1) := by
  have h := congrArg (fun z => Matrix.trace (z * allM δ t ^ r)) (rank_sum δ t n)
  simp only [Matrix.sum_mul, Matrix.smul_mul,Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul] at h
  rw [Matrix.trace_mul_cycle, ← pow_add,Nat.add_comm r n,Matrix.trace_mul_comm,
    ← H_trace] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  exact fun k _ => mul_comm _ _

private theorem rank_step (t : ℝ) (k r : ℕ) :
    Matrix.trace ((allM δ t^(k+1) - compM δ t^(k+1)) * allM δ t ^ r) =
      Matrix.trace ((allM δ t^k - compM δ t^k) * allM δ t ^ (r+1)) +
        Matrix.trace (compM δ t ^ k * rowM δ t * allM δ t ^ r) := by
  rw [← Matrix.trace_add, ← rank_one, pow_succ, pow_succ, pow_succ' (allM δ t) r,
    ← Matrix.mul_assoc, ← Matrix.add_mul, Matrix.sub_mul (allM δ t^k) (compM δ t^k), Matrix.mul_sub]
  congr 2
  abel

private theorem conv_trace (t : ℝ) (n r : ℕ) :
    ∑ k ∈ Finset.range n,
      Matrix.trace ((allM δ t^(k+1) - compM δ t^(k+1)) * allM δ t ^ r) * mass δ t (n-1-k) =
      (n:ℝ) * mass δ t (n+r) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    simp only [Nat.add_sub_cancel,rank_step δ t _ r, add_mul,Finset.sum_add_distrib]
    rw [rank_sum_trace,Finset.sum_range_succ']
    simp only [pow_zero,sub_self,zero_mul,Matrix.trace_zero,add_zero]
    have h : ∑ k ∈ Finset.range n, Matrix.trace
        ((allM δ t^(k+1) - compM δ t^(k+1)) * allM δ t ^ (r+1)) * mass δ t (n-(k+1)) =
        (n:ℝ) * mass δ t (n+(r+1)) := by
      simpa only [Nat.sub_sub, Nat.add_comm 1] using ih (r+1)
    rw [h,show n+1+r=n+r+1 by omega,Nat.add_assoc,Nat.cast_succ,add_mul,one_mul]

theorem conv1_inj {c d g : ℕ → ℝ} (hg : g 0 = 1) (he : ∀ n, conv1 c g n = conv1 d g n) :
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

theorem matrix_witt (t : ℝ) {w : ℕ → ℝ}
    (hc : ∀ n : ℕ, ∑ k ∈ Finset.range n, w k * mass δ t (n-1-k) = (n:ℝ) * mass δ t n)
    (k : ℕ) : w k = Matrix.trace (allM δ t^(k+1)) - Matrix.trace (compM δ t^(k+1)) := by
  suffices he : w = fun k => Matrix.trace (allM δ t^(k+1)) -
      Matrix.trace (compM δ t^(k+1)) from congrFun he k
  apply conv1_inj (H_zero δ t)
  intro n
  unfold conv1
  rw [hc]
  simpa only [pow_zero,mul_one,Matrix.trace_sub,Nat.add_zero] using (conv_trace δ t n 0).symm

end ABEG.Passage
