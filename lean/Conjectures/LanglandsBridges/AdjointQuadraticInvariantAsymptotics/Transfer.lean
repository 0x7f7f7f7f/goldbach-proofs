import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Walks
import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Witt

/-!
The complement of the allowed transition matrix is a rank-one perturbation.
A telescoping argument gives the logarithmic trace formula directly.
-/

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ

private theorem rank_sum (t : Ang) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), H t (n-k) • (compM t ^ k * rowM t) =
      allM t ^ n * rowM t := by
  induction n with
  | zero => simp [H_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,pow_zero,one_mul,pow_succ' (compM t),
      Matrix.mul_assoc,← Matrix.mul_smul (R := ℂ) (compM t),← Matrix.mul_sum,ih]
    rw [← rowM_mul,← Matrix.mul_assoc,← Matrix.add_mul,← Matrix.add_mul]
    have he : compM t + rowM t = allM t := by
      rw [← rank_one,add_sub_cancel]
    rw [he,pow_succ']

private theorem rank_sum_trace (t : Ang) (n r : ℕ) :
    ∑ k ∈ Finset.range (n+1),
      Matrix.trace (compM t ^ k * rowM t * allM t ^ r) * H t (n-k) =
      H t (n+r+1) := by
  have h := congrArg (fun z => Matrix.trace (z * allM t ^ r)) (rank_sum t n)
  simp only [Matrix.sum_mul, Matrix.smul_mul,Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul] at h
  rw [Matrix.trace_mul_cycle, ← pow_add,Nat.add_comm r n,Matrix.trace_mul_comm,
    ← H_trace] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  exact fun k _ => mul_comm _ _

private theorem rank_step (t : Ang) (k r : ℕ) :
    Matrix.trace ((allM t^(k+1) - compM t^(k+1)) * allM t ^ r) =
      Matrix.trace ((allM t^k - compM t^k) * allM t ^ (r+1)) +
        Matrix.trace (compM t ^ k * rowM t * allM t ^ r) := by
  rw [← Matrix.trace_add, ← rank_one, pow_succ, pow_succ, pow_succ' (allM t) r,
    ← Matrix.mul_assoc, ← Matrix.add_mul, Matrix.sub_mul (allM t^k) (compM t^k), Matrix.mul_sub]
  congr 2
  abel

private theorem conv_trace (t : Ang) (n r : ℕ) :
    ∑ k ∈ Finset.range n,
      Matrix.trace ((allM t^(k+1) - compM t^(k+1)) * allM t ^ r) * H t (n-1-k) =
      (n:ℂ) * H t (n+r) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    simp only [Nat.add_sub_cancel,rank_step t _ r, add_mul,Finset.sum_add_distrib]
    rw [rank_sum_trace,Finset.sum_range_succ']
    simp only [pow_zero,sub_self,zero_mul,Matrix.trace_zero,add_zero]
    have h : ∑ k ∈ Finset.range n, Matrix.trace
        ((allM t^(k+1) - compM t^(k+1)) * allM t ^ (r+1)) * H t (n-(k+1)) =
        (n:ℂ) * H t (n+(r+1)) := by
      simpa only [Nat.sub_sub, Nat.add_comm 1] using ih (r+1)
    rw [h,show n+1+r=n+r+1 by omega,Nat.add_assoc,Nat.cast_succ,add_mul,one_mul]

theorem matrix_witt {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
    (hf : Model K f) (t : Ang) (k : ℕ) :
    witt hf t k = Matrix.trace (allM t^(k+1)) - Matrix.trace (compM t^(k+1)) := by
  suffices he : witt hf t = fun k => Matrix.trace (allM t^(k+1)) -
      Matrix.trace (compM t^(k+1)) from congrFun he k
  apply conv1_inj (H_zero t)
  intro n
  rw [witt_conv]
  simpa only [pow_zero,mul_one,Matrix.trace_sub,Nat.add_zero,conv1] using (conv_trace t n 0).symm

end AQ
