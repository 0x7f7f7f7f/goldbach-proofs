import Mathlib

theorem Conjectures.LanglandsBridges.DanusSlopeCharacterGap : (by
  classical
  exact
    ∀ (p : ℕ → ℝ) (z : ℂ), (∀ n, 0 ≤ p n) → 0 < p 1 → 0 < p 2 →
      HasSum p 1 → ‖z‖ = 1 → z ≠ 1 →
      Summable (fun n => (p n : ℂ)*z^n) ∧ ‖∑' n, (p n : ℂ)*z^n‖ < 1) := by
  intro p z h h1 h2 hp hz hn
  let f := fun n => (p n : ℂ) * z^n
  have he (n : ℕ) : ‖f n‖ = p n := by
    simp [f, hz, Real.norm_eq_abs, abs_of_nonneg (h n)]
  have hs : Summable fun n => ‖f n‖ := by
    simp_rw [he]
    exact hp.summable
  have hre : z.re < 1 := by
    have hle : z.re ≤ 1 := (Complex.re_le_norm z).trans hz.le
    refine hle.lt_of_ne fun heq => hn ?_
    have hi := Complex.sq_norm_sub_sq_re z
    rw [hz, heq, sub_self] at hi
    exact Complex.ext heq (by simpa using (sq_eq_zero_iff.mp hi.symm))
  have small : ‖(p 1 : ℂ) + (p 2 : ℂ) * z‖ < p 1 + p 2 := by
    have eq := Complex.sq_norm_sub_sq_re z
    rw [hz] at eq
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, zero_add, add_zero]
    nlinarith [mul_pos (mul_pos h1 h2) (sub_pos.mpr hre),
      congrArg (fun y => p 2 ^ 2 * y) eq]
  let S : Finset ℕ := {1,2}
  have pair : ‖∑ i ∈ S, f i‖ < ∑ i ∈ S, p i := by
    have key : f 1 + f 2 = ((p 1 : ℂ) + (p 2 : ℂ) * z) * z := by
      dsimp [f]
      ring
    simp only [S, Finset.sum_insert (show 1 ∉ ({2} : Finset ℕ) by decide),
      Finset.sum_singleton, key, norm_mul, hz, mul_one]
    exact small
  refine ⟨hs.of_norm, ?_⟩
  change ‖∑' i, f i‖ < 1
  rw [← hs.of_norm.sum_add_tsum_compl (s := S), ← hp.tsum_eq, ← hp.summable.sum_add_tsum_compl (s := S)]
  apply lt_of_le_of_lt (norm_add_le _ _)
  apply add_lt_add_of_lt_of_le pair
  have ht := norm_tsum_le_tsum_norm (hs.subtype (fun n => n ∈ (↑S : Set ℕ)ᶜ))
  simpa only [he] using ht
