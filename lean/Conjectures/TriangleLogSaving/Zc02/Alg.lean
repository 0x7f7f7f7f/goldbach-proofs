import Conjectures.TriangleLogSaving.Zc02.Defs

/- Adapted from allezgavin's earlier ZC01 work (Codex, GPT-6.3 Astra). -/

open scoped Classical
noncomputable section
namespace ZDensityWindow

theorem unit_can (g : ℝ) : Can g 0 1 (fun _ => 0) := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [jet, wave]
  · simp

private theorem wave_sum (y t u : ℝ) :
    wave y (t + u) = wave y t * wave y u := by
  simp only [wave, mul_add, Complex.ofReal_add, Complex.exp_add]

private theorem jet_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → ℂ) (t : ι → ℝ) (b : κ → ℂ) (u : κ → ℝ) (y : ℝ) (j : ℕ) :
    jet (fun p : ι × κ => a p.1 * b p.2) (fun p => t p.1 + u p.2) y j =
      ∑ k ∈ Finset.range (j + 1), jet a t y k * jet b u y (j-k) * (j.choose k : ℂ) := by
  simp only [jet, Complex.ofReal_add, add_pow, wave_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem mul_can {g R S M N : ℝ} {m n : ℝ → ℕ} (a : Can g R M m) (b : Can g S N n) :
    Can g (R+S) (M*N) (fun y => m y+n y) := by
  obtain ⟨ι, fi, c, t, ht, hc, hc0, hcm⟩ := a
  obtain ⟨κ, fk, d, u, hu, hd, hd0, hdn⟩ := b
  refine ⟨ι × κ, inferInstance, fun p => c p.1 * d p.2, fun p => t p.1 + u p.2,
    fun p => (abs_add_le _ _).trans (add_le_add (ht p.1) (hu p.2)), ?_, ?_, ?_⟩
  · have hM : 0 ≤ M := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hc
    refine le_trans ?_ (mul_le_mul hc hd (Finset.sum_nonneg fun _ _ => norm_nonneg _) hM)
    simp only [Fintype.sum_prod_type, norm_mul, Finset.sum_mul, Finset.mul_sum]
    exact le_of_eq Finset.sum_comm
  · simp [jet_sum, hc0, hd0]
  · intro y j hj
    change j < m y + n y at hj
    rw [jet_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := Finset.mem_range.mp hk
    by_cases h : k < m y
    · rw [hcm y k h, zero_mul, zero_mul]
    · rw [hdn y (j-k) (by omega), mul_zero, zero_mul]

theorem prod_can {α : Type} (s : Finset α) (g : ℝ) (R M : α → ℝ) (m : α → ℝ → ℕ)
    (h : ∀ i ∈ s, Can g (R i) (M i) (m i)) :
    Can g (∑ i ∈ s, R i) (∏ i ∈ s, M i) (fun y => ∑ i ∈ s, m i y) := by
  induction s using Finset.induction_on with
  | empty => simpa using unit_can g
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul_can (h i (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private theorem chord (x : ℝ) (hx : |x| ≤ 1) :
    |x| / 2 ≤ ‖Complex.exp (Complex.I * x) - 1‖ := by
  have hpi : (1:ℝ)/2 ≤ 2 / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have hu : |x / 2| = |x| / 2 := by rw [abs_div, Nat.abs_ofNat]
  have hs := Real.mul_abs_le_abs_sin (x := x/2) (by rw [hu]; linarith [Real.pi_gt_three])
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  calc
    _ = 2 * ((1/2) * |x/2|) := by rw [hu]; ring
    _ ≤ 2 * |Real.sin (x/2)| := by
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpi (abs_nonneg _)).trans hs)
        (by norm_num)
    _ = _ := by simp

theorem near_can (g y : ℝ) (hne : y ≠ g) (hle : |g-y| ≤ 1) :
    Can g 1 (4/|g-y|) (near y) := by
  let D := Complex.exp (Complex.I * (↑(g-y) : ℂ)) - 1
  have hd : |g-y| / 2 ≤ ‖D‖ := chord _ hle
  have hp : 0 < |g-y| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hd' : 0 < ‖D‖ := by linarith
  let a : Bool → ℂ := fun i => if i then wave (-y) 1 / D else -(1 / D)
  let t : Bool → ℝ := fun i => if i then 1 else 0
  have he (x : ℝ) : jet a t x 0 = (Complex.exp (Complex.I * (↑(x-y) : ℂ)) - 1) / D := by
    have hw : wave (-y) 1 * wave x 1 = Complex.exp (Complex.I * (↑(x-y) : ℂ)) := by
      unfold wave
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hw]
    have hz : wave x 0 = 1 := by simp [wave]
    simp only [jet, Fintype.sum_bool, a, t, Bool.false_eq_true, ite_false, ite_true, pow_zero,
      mul_one, hz]
    ring
  refine ⟨Bool, inferInstance, a, t, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i <;> simp [t]
  · have hw : ‖wave (-y) 1‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    simp [a, hw, -one_div]
    rw [← add_div, div_le_div_iff₀ hd' hp]
    linarith
  · rw [he]
    exact div_self (norm_pos_iff.mp hd')
  · intro x j hj
    unfold near at hj
    split at hj
    · subst x
      have hj0 : j = 0 := by omega
      rw [hj0, he]
      simp
    · omega

end ZDensityWindow
