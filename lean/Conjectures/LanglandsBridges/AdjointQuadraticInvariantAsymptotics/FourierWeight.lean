import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.FourierGaussian

/-! The rescaled Weyl density has a homogeneous polynomial limit. -/
noncomputable section
open scoped Classical
open Filter Topology ACG EIC
namespace AQ.Walk

theorem exp_first (z : ℂ) :
    Tendsto (fun n : ℕ => (n : ℂ) * s n * (Complex.exp (s n * z) - 1)) atTop (𝓝 z) := by
  have h := ((tendsto_const_nhds (x := z)).add (s_zero.mul_const (z ^ 2 / 2))).add
    (s_zero.mul (jet_exp z).err)
  simp only [zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold pol
  linear_combination -(z + s n * (z ^ 2 / 2)) * s_sq hn

theorem single_limit (x : Ang) (a : L) :
    Tendsto (fun n : ℕ => (n : ℝ) * ‖1 - psi (scale n • x) a‖ ^ 2) atTop (𝓝 (ang x a ^ 2)) := by
  have h := (exp_first (↑(ang x a) * Complex.I)).norm.pow 2
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : ‖(n : ℂ) * s n‖ ^ 2 = (n : ℝ) := by
    rw [norm_mul, Complex.norm_natCast, s, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      pow_two (n : ℝ), mul_assoc, scale_sq hn, mul_one]
  rw [norm_mul, mul_pow, he, norm_sub_rev, psi_scale]

theorem single_le (x : Ang) (a : L) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * ‖1 - psi (scale n • x) a‖ ^ 2 ≤ ang x a ^ 2 := by
  have hh : ‖1 - psi (scale n • x) a‖ ≤ ‖scale n * ang x a‖ := by
    change ‖1 - Complex.exp (↑(ang (scale n • x) a) * Complex.I)‖ ≤ _
    rw [ang_smul, norm_sub_rev, mul_comm _ Complex.I]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [Real.norm_eq_abs, sq_abs, mul_pow, ← mul_assoc, scale_sq hn, one_mul]

def weightPoly (x : Ang) := ∏ a ∈ posList.toFinset, ang x a ^ 2

theorem count_pos : posList.toFinset.card = 120 := by
  rw [List.toFinset_card_of_nodup posList_nodup, posList_length]

theorem density_eq (n : ℕ) (x : Ang) :
    (n : ℝ) ^ 120 * delta (scale n • x) =
      ∏ a ∈ posList.toFinset, ((n : ℝ) * ‖1 - psi (scale n • x) a‖ ^ 2) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, count_pos, delta]

theorem density_limit (x : Ang) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 120 * delta (scale n • x)) atTop (𝓝 (weightPoly x)) := by
  simp only [density_eq, weightPoly]
  exact tendsto_finsetProd _ (fun a _ => single_limit x a)

theorem delta_nn (t : Ang) : 0 ≤ delta t := Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem density_le (x : Ang) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ 120 * delta (scale n • x) ≤ weightPoly x := by
  rw [density_eq, weightPoly]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun a _ => single_le x a hn)

theorem poly_nn (x : Ang) : 0 ≤ weightPoly x := Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem ang_pos (a : L) (ha : a ∈ posList.toFinset) : 0 < ang (fun _ => 1) a := by
  have hp := (mem_posList.mp (List.mem_toFinset.mp ha)).2
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hp.2
  have hj' : 0 < a j := lt_of_le_of_ne (hp.1 j) (Ne.symm hj)
  simp only [ang, mul_one]
  exact Finset.sum_pos' (fun i _ => by exact_mod_cast hp.1 i)
    ⟨j, Finset.mem_univ _, by exact_mod_cast hj'⟩

set_option maxRecDepth 8000 in
theorem poly_pos_any (x : Ang) (h : ∀ a ∈ posList.toFinset, 0 < ang x a) : 0 < weightPoly x :=
  Finset.prod_pos (fun a ha => pow_pos (h a ha) _)

set_option maxRecDepth 8000 in
theorem poly_pos : 0 < weightPoly (fun _ => 1) := poly_pos_any _ ang_pos

theorem poly_cts : Continuous weightPoly := by
  unfold weightPoly ang
  exact continuous_finsetProd _ fun _ _ => by fun_prop

def coeffSize (a : L) : ℝ := ∑ i, |(a i : ℝ)|

theorem ang_le (x : Ang) (a : L) : |ang x a| ≤ coeffSize a * ‖x‖ := by
  rw [← Real.norm_eq_abs, ang, coeffSize, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)

def weightCoeff : ℝ := ∏ a ∈ posList.toFinset, coeffSize a ^ 2

theorem coeff_nn : 0 ≤ weightCoeff := Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem poly_le (x : Ang) : weightPoly x ≤ weightCoeff * ‖x‖ ^ 240 := by
  unfold weightPoly
  calc
    _ ≤ ∏ a ∈ posList.toFinset, (coeffSize a * ‖x‖) ^ 2 := by
      refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun a _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ang_le x a) 2
    _ = _ := by
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, count_pos, weightCoeff,
        ← pow_mul]

end AQ.Walk
