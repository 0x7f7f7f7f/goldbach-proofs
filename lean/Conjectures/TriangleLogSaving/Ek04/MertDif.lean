import Conjectures.TriangleLogSaving.Ek04.PrimeWindow
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset Real Filter

noncomputable section

namespace EK04.Mert

def primeBelow (n : ℕ) : Finset ℕ := (Ioc 0 n).filter Nat.Prime

def value (n : ℕ) : ℝ :=
  mass (primeBelow n) - Chebyshev.theta n * (1 / ((n:ℝ)*log n))

theorem theta_nat (n : ℕ) :
    Chebyshev.theta n = ∑ p ∈ primeBelow n, log p := by
  rw [Chebyshev.theta,Nat.floor_natCast]
  rfl

theorem jump (n : ℕ) :
    mass (primeBelow (n+1)) - mass (primeBelow n) =
    (Chebyshev.theta (n+1:ℕ) - Chebyshev.theta n) *
      (1 / (((n+1:ℕ):ℝ)*log (n+1:ℕ))) := by
  rw [theta_nat,theta_nat,mass,mass]
  by_cases h : (n+1).Prime
  · have he : primeBelow (n+1) = insert (n+1) (primeBelow n) := by
      ext p
      simp only [primeBelow,mem_insert,mem_filter,mem_Ioc]
      by_cases hp : p = n+1
      · subst p
        exact iff_of_true ⟨⟨by omega,le_rfl⟩,h⟩ (Or.inl rfl)
      · have hi : p ≤ n+1 ↔ p ≤ n := by omega
        simp only [hp,false_or,hi]
    have hn : n+1 ∉ primeBelow n := by simp [primeBelow]
    rw [he,sum_insert hn,sum_insert hn,add_sub_cancel_right,add_sub_cancel_right]
    have h1 : 1 < ((n+1:ℕ):ℝ) := by exact_mod_cast h.one_lt
    have hl := log_pos h1
    field_simp
  · have he : primeBelow (n+1) = primeBelow n := by
      ext p
      simp only [primeBelow,mem_filter,mem_Ioc]
      by_cases hp : p = n+1
      · subst p
        simp only [h,and_false]
      · rw [show p ≤ n+1 ↔ p ≤ n by omega]
    rw [he,sub_self,sub_self,zero_mul]

theorem value_step (n : ℕ) :
    value (n+1) - value n = Chebyshev.theta n *
      (1 / ((n:ℝ)*log n) - 1 / (((n+1:ℕ):ℝ)*log (n+1:ℕ))) := by
  unfold value
  linarith only [jump n]

private theorem log_step {x : ℝ} (hx : 1 < x) :
    log (x+1) - log x ≤ 1/x := by
  have hx0 : 0 < x := by linarith
  rw [← log_div (by positivity) hx0.ne']
  refine (log_le_sub_one_of_pos (by positivity : 0 < (x+1)/x)).trans_eq ?_
  rw [add_div,div_self hx0.ne']
  ring

theorem loglog_step {x : ℝ} (hx : 1 < x) :
    log (log (x+1)) - log (log x) ≤ 1/(x*log x) := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have hu := log_pos (show 1 < x+1 by linarith)
  rw [← log_div hu.ne' hl.ne']
  calc
    _ ≤ log (x+1)/log x - 1 := log_le_sub_one_of_pos (by positivity)
    _ = (log (x+1)-log x)/log x := by rw [sub_div,div_self hl.ne']
    _ ≤ (1/x)/log x := div_le_div_of_nonneg_right (log_step hx) hl.le
    _ = _ := by field_simp

theorem comparison {x θ : ℝ} (hx : 1000 ≤ x) (ht : (999/1000)*x ≤ θ) :
    (998/1000)*(log (log (x+1)) - log (log x)) ≤
    θ*(1/(x*log x) - 1/((x+1)*log (x+1))) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hl := log_pos hx1
  have him : 1/((x+1)*log x) ≤ 1/(x*log x) := by
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hl.le)
  have hu : 1/((x+1)*log (x+1)) ≤ 1/((x+1)*log x) := by
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (log_le_log hx0 (by linarith)) (by positivity))
  calc
    _ ≤ (998/1000)*(1/(x*log x)) := mul_le_mul_of_nonneg_left
      (loglog_step hx1) (by norm_num)
    _ ≤ (999/1000)*x*(1/(x*log x) - 1/((x+1)*log x)) := by
      field_simp
      linarith
    _ ≤ _ := mul_le_mul ht (sub_le_sub_left hu _) (sub_nonneg.mpr him)
      (by linarith)

end EK04.Mert
