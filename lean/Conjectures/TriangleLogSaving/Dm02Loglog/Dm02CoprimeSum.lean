import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02CoprimeCount

/-! 将互素计数分部求和，保留主项和对模数一致的误差。 -/

open Finset Real
namespace DM02
noncomputable section

variable {D M i : ℕ}

def coprimeSum (M D : ℕ) := ∑ n ∈ coprimeSet M D, n

theorem coprime_partial (M D : ℕ) :
    coprimeSum M D + (∑ i ∈ range D, (coprimeSet M i).card) =
      D * (coprimeSet M D).card := by
  have hp (i : ℕ) (hi : i ∈ range D) :
      (coprimeSet M i).card = ∑ n ∈ coprimeSet M D, if n ≤ i then (1:ℕ) else 0 := by
    rw [sum_boole]
    congr 1
    ext n
    simp only [coprimeSet,mem_filter,mem_Icc]
    have hi' := mem_range.mp hi
    omega
  rw [sum_congr rfl hp,sum_comm,coprimeSum,← sum_add_distrib,mul_comm,← smul_eq_mul,
    ← sum_const]
  refine sum_congr rfl fun n hn => ?_
  have h : (range D).filter (fun i => n ≤ i) = Ico n D := by
    ext i
    simp [and_comm]
  have hnD : n ≤ D := (mem_Icc.mp (mem_filter.mp hn).1).2
  rw [sum_boole,h,Nat.card_Ico]
  simpa using Nat.add_sub_of_le hnD

theorem sum_linear (D : ℕ) : (∑ i ∈ range D, (i:ℝ)) = (D:ℝ)*(D-1)/2 := by
  induction D with
  | zero => simp
  | succ D ih => rw [sum_range_succ,ih]; push_cast; ring

theorem coprime_sum_estimate (hm : 0 < M) (D : ℕ) :
    |(coprimeSum M D:ℝ) - (D:ℝ)^2/2*proportion M| ≤ 3*(D:ℝ)*2^M.primeFactors.card := by
  let E : ℝ := 2^M.primeFactors.card
  have hρ := density_bounds (S:=M.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  rw [density_factors hm] at hρ
  have hρ' := mul_le_mul_of_nonneg_left hρ.2 (Nat.cast_nonneg (α:=ℝ) D)
  have hE : (D:ℝ) ≤ D*E := le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hs : |∑ i ∈ range D, (((coprimeSet M i).card:ℝ) - i*proportion M)| ≤ D*E := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const,card_range,nsmul_eq_mul,E] using
      (sum_le_sum (s:=range D) fun i _ => coprime_estimate hm i)
  rw [sum_sub_distrib,← sum_mul,sum_linear] at hs
  have ht := abs_le.mp hs
  have hu := abs_le.mp (coprime_estimate hm D)
  have h1 := mul_le_mul_of_nonneg_left hu.1 (Nat.cast_nonneg (α:=ℝ) D)
  have h2 := mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg (α:=ℝ) D)
  have he := congrArg (fun n : ℕ => (n:ℝ)) (coprime_partial M D)
  push_cast at he
  have h0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) hρ.1
  unfold E at ht hE
  apply abs_le.mpr
  constructor <;> linarith

end
end DM02
