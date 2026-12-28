import Conjectures.TriangleLogSaving.Bv02.Extremal
import Conjectures.TriangleLogSaving.Bv02.JetBound

open Finset

namespace BV

private theorem trunc_bound (f : ℝ → ℝ) (d : ℕ) (hf : ContDiff ℝ (d+1) f)
    {B t : ℝ} (hB : 0 < B) (ht : 0 < t) (ht' : t ≤ 1)
    (hb : ∀ z : ℝ, |z| ≤ 1 → |iteratedDeriv (d+1) f z| ≤ B)
    (x : ℝ) (hx : |x| ≤ t) :
    |f x - taylorWithinEval f d Set.univ 0 x| ≤ B * t^(d+1) := by
  by_cases he : 0 = x
  · subst x
    rw [taylorWithinEval_self, sub_self, abs_zero]
    positivity
  obtain ⟨z, hz, hz'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv he hf.contDiffOn
  have htay : taylorWithinEval f d Set.univ 0 x =
      taylorWithinEval f d (Set.uIcc 0 x) 0 x := by
    rw [taylor_within_apply, taylor_within_apply]
    apply sum_congr rfl
    intro k hk
    have hk' : ContDiffAt ℝ k f 0 :=
      (hf.of_le (by exact_mod_cast (mem_range.mp hk).le)).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_univ hk' (Set.mem_univ _),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he) hk' Set.left_mem_uIcc]
  have hz1 : |z| ≤ 1 := abs_le.mpr
    (Set.uIcc_subset_Icc (show (0:ℝ) ∈ Set.Icc (-1) 1 by norm_num)
      (abs_le.mp (hx.trans ht')) (show z ∈ Set.uIcc 0 x from ⟨hz.1.le, hz.2.le⟩))
  rw [htay, hz', sub_zero, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  apply le_trans (div_le_self (by positivity) (by exact_mod_cast (Nat.factorial_pos (d+1))))
  exact mul_le_mul (hb z hz1) (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity) hB.le

private theorem trunc_same {s : ℕ} (f : ℝ → ℝ) (d : ℕ) (hd : d+1 = s)
    (x y : Fin s → ℝ) (he : ∀ k : ℕ, k < s → ∑ i, x i ^ k = ∑ i, y i ^ k) :
    ∑ i, taylorWithinEval f d Set.univ 0 (x i) =
    ∑ i, taylorWithinEval f d Set.univ 0 (y i) := by
  simp only [taylor_within_apply, sub_zero, smul_eq_mul]
  rw [sum_comm, sum_comm (s := univ)]
  apply sum_congr rfl
  intro k hk
  rw [← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum, he k (hd ▸ mem_range.mp hk)]

private theorem sum_trunc_bound {s : ℕ} (f : ℝ → ℝ) (d : ℕ) (hf : ContDiff ℝ (d+1) f)
    {B t : ℝ} (hB : 0 < B) (ht : 0 < t) (ht' : t ≤ 1)
    (hb : ∀ z : ℝ, |z| ≤ 1 → |iteratedDeriv (d+1) f z| ≤ B)
    (x : Fin s → ℝ) (hx : ∀ i, |x i| ≤ t) :
    |(∑ i, f (x i)) - ∑ i, taylorWithinEval f d Set.univ 0 (x i)| ≤
      s * (B * t^(d+1)) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (fun i _ => trunc_bound f d hf hB ht ht' hb (x i) (hx i))).trans
    (by simp)

theorem upper (s : ℕ) (hs : 0 < s) (W : ℂ → ℂ) (hw : Differentiable ℂ W) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ x y : Fin s → ℝ, (Monotone x ∧ ∀ i, |x i| ≤ t) ∧
        (Monotone y ∧ ∀ i, |y i| ≤ t) ∧ (∃ i, c*t ≤ |x i-y i|) ∧
        ∀ n ∈ Icc 1 M,
        |(∑ i, obs W (step M) (freq M n) (Real.cos (a n)) (Real.sin (a n)) (x i)) -
           ∑ i, obs W (step M) (freq M n) (Real.cos (a n)) (Real.sin (a n)) (y i)| ≤ C*t^s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨x, y, mx, my, hx, hy, ⟨j, hj⟩, he⟩ := extremal (d+1) hs
  obtain ⟨B, hB, hb⟩ := jet_bound W hw (d+1)
  refine ⟨|x j-y j|, 2 * ((d+1:ℕ):ℝ) * B, hj, by positivity, ?_⟩
  intro M hM t ht ht'
  let scale (u : Fin (d+1) → ℝ) := fun i => u i * t
  have bd (u : Fin (d+1) → ℝ) (hu : ∀ i, |u i| ≤ 1) (i : Fin (d+1)) :
      |scale u i| ≤ t := by
    rw [show scale u i = u i * t from rfl, abs_mul, abs_of_pos ht]
    exact mul_le_of_le_one_left ht.le (hu i)
  have eqpow (k : ℕ) (hk : k < d+1) :
      ∑ i, scale x i ^ k = ∑ i, scale y i ^ k := by
    simp only [scale, mul_pow, ← sum_mul, he k hk]
  refine ⟨scale x, scale y, ⟨fun _ _ h => mul_le_mul_of_nonneg_right (mx h) ht.le, bd x hx⟩,
    ⟨fun _ _ h => mul_le_mul_of_nonneg_right (my h) ht.le, bd y hy⟩, ⟨j, ?_⟩, ?_⟩
  · simp only [scale, ← sub_mul, abs_mul, abs_of_pos ht, le_refl]
  intro n hn
  let f := obs W (step M) (freq M n) (Real.cos (a n)) (Real.sin (a n))
  have hf : ContDiff ℝ (d+1) f := by
    exact_mod_cast smooth W hw (d+1) (step M) (freq M n) (Real.cos (a n)) (Real.sin (a n))
  have hjet : ∀ z : ℝ, |z| ≤ 1 → |iteratedDeriv (d+1) f z| ≤ B :=
    hb M n hM (mem_Icc.mp hn).2 (d+1) le_rfl
  have h₁ := sum_trunc_bound f d hf hB ht ht' hjet (scale x) (bd x hx)
  have h₂ := sum_trunc_bound f d hf hB ht ht' hjet (scale y) (bd y hy)
  rw [trunc_same f d rfl _ _ eqpow] at h₁
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  apply le_of_eq
  rw [Nat.succ_eq_add_one]
  ring

end BV
