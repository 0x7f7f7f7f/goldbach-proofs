import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Base

/-! 把连续的等幂和条件变成加权整系数多项式在 1 处的重根。 -/

open Finset Polynomial
namespace DM02
noncomputable section

def mass (A : Finset ℕ) (j : ℕ) : ℕ := ∑ a ∈ A, a^j

def series (A : Finset ℕ) (j : ℕ) : ℤ[X] :=
  ∑ a ∈ A, C ((a:ℤ)^j) * X^a

def diff (A B : Finset ℕ) (j : ℕ) : ℤ[X] := series A j - series B j

theorem series_eval (A : Finset ℕ) (j : ℕ) : (series A j).eval 1 = (mass A j : ℤ) := by
  simp [mass,series,eval_finsetSum]

theorem series_next (A : Finset ℕ) (j : ℕ) :
    X * derivative (series A j) = series A (j+1) := by
  rw [series, derivative_sum, Finset.mul_sum, series]
  refine sum_congr rfl fun a _ => ?_
  rw [derivative_C_mul, derivative_X_pow, pow_succ (a:ℤ), map_mul]
  cases a with
  | zero => simp
  | succ a =>
    rw [Nat.succ_sub_one, pow_succ X]
    ring

theorem diff_next (A B : Finset ℕ) (j : ℕ) :
    X * derivative (diff A B j) = diff A B (j+1) := by
  simp only [diff, map_sub, mul_sub, series_next]

/-- 从相邻两阶的整除条件恢复多一阶的整除。 -/
private theorem lift_zero {F : ℤ[X]} {m : ℕ}
    (hf : (X-C (1:ℤ))^(m+1) ∣ F)
    (hg : (X-C (1:ℤ))^(m+1) ∣ X * derivative F) :
    (X-C (1:ℤ))^(m+2) ∣ F := by
  obtain ⟨G,rfl⟩ := hf
  rw [derivative_mul, derivative_X_sub_C_pow, Nat.succ_sub_one] at hg
  obtain ⟨H,hH⟩ := hg
  let L : ℤ[X] := X - C (1:ℤ)
  have hl : L ≠ 0 := X_sub_C_ne_zero _
  have h : X * (C (↑(m+1) : ℤ) * G + L * derivative G) = L * H := by
    apply mul_left_cancel₀ (pow_ne_zero m hl)
    change X * (C (↑(m+1) : ℤ) * L^m * G + L^(m+1)*derivative G) = L^(m+1)*H at hH
    rw [pow_succ] at hH
    linear_combination hH
  have he := congrArg (Polynomial.eval (1:ℤ)) h
  have hz : G.eval 1 = 0 := by
    simp only [L,eval_mul,eval_X,eval_add,eval_C,eval_sub,sub_self,one_mul,
      zero_mul,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  have hg' : L ∣ G := dvd_iff_isRoot.mpr hz
  obtain ⟨U,hU⟩ := hg'
  refine ⟨U, ?_⟩
  change L^(m+1)*G = L^(m+2)*U
  rw [hU,pow_succ L (m+1),mul_assoc]

variable {A B : Finset ℕ} {k j : ℕ}

theorem moments_dvd (h : ∀ i < k, mass A (j+i) = mass B (j+i)) :
    (X-1 : ℤ[X])^k ∣ diff A B j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      have he : mass A j = mass B j := by simpa using h 0 (by omega)
      rw [pow_one, ← (map_one (C : ℤ →+* ℤ[X]))]
      apply dvd_iff_isRoot.mpr
      simp only [IsRoot, diff,eval_sub,series_eval,he,sub_self]
    | succ m =>
      have hf := ih (j := j) (fun i hi => h i (by omega))
      have hg := ih (j := j+1) (fun i hi => by
        rw [show j+1+i=j+(i+1) by omega]; exact h (i+1) (by omega))
      rw [← diff_next] at hg
      have hl : (X-C (1:ℤ) : ℤ[X])^(m+1) ∣ diff A B j := by simpa only [map_one] using hf
      simpa only [map_one] using lift_zero hl (by simpa only [map_one] using hg)

theorem shifted_dvd {K : ℕ} (h : ∀ i < K, mass A i = mass B i) (hj : j+k ≤ K) :
    (X-1 : ℤ[X])^k ∣ diff A B j :=
  moments_dvd (fun i hi => h _ (by omega))

end
end DM02
