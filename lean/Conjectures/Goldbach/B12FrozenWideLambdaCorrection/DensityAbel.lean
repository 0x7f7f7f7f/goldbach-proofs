import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Scale

open Finset
noncomputable section
namespace FWL

/-- Abel summation with the increment bounded by C / (x+1) at each step. -/
theorem density_abel {u t : ℕ} (hu : 0 < u) {C : ℝ} (hc : 0 ≤ C) (g : ℕ → ℂ)
    (hg : ∀ x, u ≤ x → x ≤ t → ‖∑ i ∈ Icc 1 x, g i‖ ≤ C * x) :
    ‖∑ i ∈ Ioc u t, g i / i‖ ≤ C * (2 + Elementary.harmonicBox t) := by
  by_cases hut : u ≤ t
  · let F (x : ℕ) : ℂ := ∑ i ∈ Icc 1 x, g i
    let A (x : ℕ) : ℂ := ∑ i ∈ Ioc u x, g i / i
    have hF (x : ℕ) (hx : u ≤ x) (hxt : x ≤ t) : ‖F x / x‖ ≤ C := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_iff₀ (by exact_mod_cast hu.trans_le hx : (0:ℝ) < x)).mpr (hg x hx hxt)
    have hA (x : ℕ) (hx : u ≤ x) (hxt : x ≤ t) :
        ‖A x - F x / x‖ ≤ C * (1 + Elementary.harmonicBox x) := by
      induction x, hx using Nat.le_induction with
      | base =>
        rw [show A u = 0 by simp [A], zero_sub, norm_neg]
        exact (hF u le_rfl hxt).trans (le_mul_of_one_le_right hc
          (le_add_of_nonneg_right (Elementary.harmonicBox_nonneg _)))
      | succ x hx ih =>
        have hxt' : x ≤ t := Nat.le_of_succ_le hxt
        have hi : Icc 1 (x + 1) = insert (x + 1) (Icc 1 x) := by
          ext i
          simp only [mem_Icc, mem_insert]
          omega
        have hj : Ioc u (x + 1) = insert (x + 1) (Ioc u x) := by
          ext i
          simp only [mem_Ioc, mem_insert]
          omega
        have hi' : x + 1 ∉ Icc 1 x := by simp
        have hj' : x + 1 ∉ Ioc u x := by simp
        have hf : F (x + 1) = g (x + 1) + F x := by
          unfold F
          rw [hi, sum_insert hi']
        have ha : A (x + 1) = g (x + 1) / ↑(x + 1) + A x := by
          unfold A
          rw [hj, sum_insert hj']
        have hh : Elementary.harmonicBox (x + 1) =
            ((x + 1 : ℕ) : ℝ)⁻¹ + Elementary.harmonicBox x := by
          unfold Elementary.harmonicBox
          rw [hi, sum_insert hi']
        have he : A (x + 1) - F (x + 1) / ↑(x + 1) =
            (A x - F x / x) + (F x / x) / ↑(x + 1) := by
          have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (hu.trans_le hx).ne'
          have hx1 : (x : ℂ) + 1 ≠ 0 := by
            exact_mod_cast (show x + 1 ≠ 0 by omega)
          rw [ha, hf, Nat.cast_add, Nat.cast_one]
          field_simp
          ring
        rw [he, hh]
        refine (norm_add_le _ _).trans ?_
        rw [norm_div (F x / x), Complex.norm_natCast]
        exact (add_le_add (ih hxt') (div_le_div_of_nonneg_right (hF x hx hxt')
          (by positivity : (0:ℝ) ≤ ↑(x + 1 : ℕ)))).trans_eq (by ring)
    change ‖A t‖ ≤ _
    calc
      _ = ‖A t - F t / t + F t / t‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans
        ((add_le_add (hA t hut le_rfl) (hF t hut le_rfl)).trans_eq (by ring))
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hut), sum_empty, norm_zero]
    exact mul_nonneg hc (add_nonneg (by norm_num) (Elementary.harmonicBox_nonneg _))

end FWL
