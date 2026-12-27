import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests

open Conjectures.Bsd.SeedTests.Window
theorem Conjectures.Bsd.ClosureHwTentKernelMassBound : (∀ (S : Set Nat.Primes) (f : Conjectures.Bsd.SeedTests.Window.PPIdx → ℝ) (d : ℝ), (∀ x : ℝ, 0 ≤ Conjectures.Bsd.SeedTests.Window.tent x ∧ Conjectures.Bsd.SeedTests.Window.tent x ≤ Conjectures.Bsd.SeedTests.Window.width ∧ (Conjectures.Bsd.SeedTests.Window.width ≤ |x| → Conjectures.Bsd.SeedTests.Window.tent x = 0)) ∧ 0 ≤ Conjectures.Bsd.SeedTests.Window.mass S d ∧ |Conjectures.Bsd.SeedTests.Window.kernel S f d| ≤ Conjectures.Bsd.SeedTests.Window.width * (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q * |f q|) ∧ (∀ M : ℝ, 0 ≤ M → (∀ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, |f q| ≤ M) → |Conjectures.Bsd.SeedTests.Window.kernel S f d| ≤ Conjectures.Bsd.SeedTests.Window.width * M * Conjectures.Bsd.SeedTests.Window.mass S d)) := by
  intro S f d
  have hw : 0 ≤ width := by norm_num [width]
  have ht (x : ℝ) : 0 ≤ tent x ∧ tent x ≤ width ∧ (width ≤ |x| → tent x = 0) :=
    ⟨le_max_right _ _, max_le (sub_le_self _ (abs_nonneg x)) hw, fun h => max_eq_right (sub_nonpos.mpr h)⟩
  have w (q : PPIdx) : 0 ≤ weight q :=
    mul_nonneg (Real.log_nonneg (by exact_mod_cast q.1.property.one_le)) (Real.exp_pos _).le
  have hb : |kernel S f d| ≤ width * ∑ q ∈ patch S d, weight q * |f q| := by
    unfold kernel
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [abs_mul,abs_of_nonneg (mul_nonneg (w q) (ht _).1),← mul_assoc,mul_comm width]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ht _).2.1 (w q)) (abs_nonneg _)
  refine ⟨ht,Finset.sum_nonneg (fun q _ => w q),hb,fun M _ hM => hb.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  unfold mass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun q hq => (mul_le_mul_of_nonneg_left (hM q hq) (w q)).trans_eq (mul_comm _ _)
