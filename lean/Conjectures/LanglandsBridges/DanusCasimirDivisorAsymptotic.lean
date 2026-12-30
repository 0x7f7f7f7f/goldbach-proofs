import Mathlib

open Filter

private theorem danusDecay (q : ℝ) (hq : 0 ≤ q) (hlt : q < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * q^n) atTop (nhds 0) := by
  simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hq hlt

private theorem danusBound (x : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q) (hlt : q < 1)
    (step : ∀ n : ℕ, n ≠ 0 → ∀ K : ℝ, 0 ≤ K → (∀ d < n, |x d| ≤ K) →
      |x n - 1| ≤ 21 * q^n + K * ((n : ℝ) * q^n)) :
    Tendsto x atTop (nhds 1) := by
  have ht := danusDecay q hq hlt
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  let K := 44 + ∑ i ∈ Finset.range (N+1), |x i|
  have hK : 44 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hk : 0 ≤ K := by linarith
  have bound (n : ℕ) : |x n| ≤ K := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n ≤ N
      · have hm : n ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
        exact (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) hm).trans
          (le_add_of_nonneg_left (by norm_num))
      have he := step n (by omega) K hk ih
      have hs : (n : ℝ) * q^n < 1/2 := hN n (by omega)
      have ha := abs_add_le (x n - 1) 1
      rw [sub_add_cancel, abs_one] at ha
      have hq1 : q^n ≤ 1 := pow_le_one₀ hq hlt.le
      linarith [mul_le_mul_of_nonneg_left hs.le hk]
  have hz : Tendsto (fun n : ℕ => 21 * q^n + K * ((n : ℝ) * q^n)) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).const_mul (21 : ℝ)).add
      (ht.const_mul K)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hz.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℕ)] with n hn hp
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (step n hp.ne' K hk (fun d _ => bound d)) hn

private theorem danusProper (n : ℕ) (b r K : ℝ) (hr : 1 ≤ r) (hb : b ≤ r^2)
    (hk : 0 ≤ K) (f : ℕ → ℝ) (hf : ∀ d < n, |f d| ≤ K * b^d) (hp : 0 ≤ b) :
    |∑ d ∈ n.divisors.erase n, f d| ≤ (n : ℝ) * (K * r^n) := by
  have small (d : ℕ) (hd : d ∈ n.divisors.erase n) : d < n ∧ 2*d ≤ n := by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hd
    obtain ⟨hdv, hn⟩ := Nat.mem_divisors.mp hm
    have hlt := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdv) hne
    refine ⟨hlt, ?_⟩
    obtain ⟨k, he⟩ := hdv
    have htwo : 2 ≤ k := by
      by_contra! hl
      interval_cases k
      · simp [he] at hn
      · simp [he] at hlt
    rw [he, mul_comm 2]
    exact Nat.mul_le_mul_left d htwo
  have sub : n.divisors.erase n ⊆ Finset.range n := fun d hd =>
    Finset.mem_range.mpr (small d hd).1
  have card : ((n.divisors.erase n).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_card sub).trans_eq (Finset.card_range n)
  calc
    _ ≤ ∑ d ∈ n.divisors.erase n, |f d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors.erase n, K * r^n := by
      apply Finset.sum_le_sum
      intro d hd
      refine (hf d (small d hd).1).trans (mul_le_mul_of_nonneg_left ?_ hk)
      refine (pow_le_pow_left₀ hp hb d).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ hr (small d hd).2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right card (mul_nonneg hk (pow_nonneg (by linarith) _))

theorem Conjectures.LanglandsBridges.DanusCasimirDivisorAsymptotic : (by
  classical
  exact
    ∀ (b c : ℝ) (h : ℕ → ℝ),
      1 < c → c < b →
      (∀ n : ℕ, n ≠ 0 →
        (∑ d ∈ n.divisors, (-1 : ℝ)^(d-1) * d * h d) =
        17 + (-1 : ℝ)^(n-1) * (1 + b^n + (b^n)⁻¹ + c^n + (c^n)⁻¹)) →
      Filter.Tendsto (fun n : ℕ => n * h n / b^n) Filter.atTop (nhds 1)) := by
  classical
  intro b c h hc hcb H
  have hb : 1 < b := hc.trans hcb
  have bp : 0 < b := by linarith
  have cp : 0 < c := by linarith
  let r := max c (Real.sqrt b)
  have cr : c ≤ r := le_max_left _ _
  have hr : 1 ≤ r := hc.le.trans cr
  have rb : r < b := by
    apply max_lt hcb
    nlinarith [Real.sq_sqrt bp.le, Real.sqrt_nonneg b]
  have br : b ≤ r^2 := by
    calc
      b = (Real.sqrt b)^2 := (Real.sq_sqrt bp.le).symm
      _ ≤ r^2 := pow_le_pow_left₀ (Real.sqrt_nonneg b) (le_max_right _ _) _
  let f := fun d : ℕ => (-1 : ℝ)^(d-1) * d * h d
  have sign (n : ℕ) : |(-1 : ℝ)^(n-1)| = 1 := by simp [abs_pow]
  refine danusBound _ (r/b) (div_nonneg (by linarith) bp.le) ((div_lt_one bp).mpr rb) ?_
  intro n hn K hk ih
  have hf (d : ℕ) (hd : d < n) : |f d| ≤ K * b^d := by
    have hi : |(d : ℝ) * h d / b^d| ≤ K := ih d hd
    rw [abs_div, abs_of_pos (pow_pos bp d)] at hi
    unfold f
    rw [mul_assoc, abs_mul, sign, one_mul]
    exact (div_le_iff₀ (pow_pos bp d)).mp hi
  have hs := danusProper n b r K hr br hk f hf bp.le
  have hm : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hn⟩
  have he := (Finset.add_sum_erase n.divisors f hm).trans (H n hn)
  let u := 1 + (b^n)⁻¹ + c^n + (c^n)⁻¹
  have hu : |u| ≤ 4 * r^n := by
    have h1 : 1 ≤ r^n := one_le_pow₀ hr
    have h2 : c^n ≤ r^n := pow_le_pow_left₀ cp.le cr n
    have h3 : (b^n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb.le)
    have h4 : (c^n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hc.le)
    unfold u
    rw [abs_of_pos (by positivity)]
    linarith
  have eq : (-1 : ℝ)^(n-1) * ((n : ℝ) * h n - b^n) =
      (17 + (-1 : ℝ)^(n-1) * u) - ∑ d ∈ n.divisors.erase n, f d := by
    change (-1 : ℝ)^(n-1) * n * h n + (∑ d ∈ n.divisors.erase n, f d) = _ at he
    unfold u
    linear_combination he
  have err : |(n : ℝ) * h n - b^n| ≤ 21 * r^n + n * (K * r^n) := by
    have ht := abs_add_le (17 + (-1 : ℝ)^(n-1) * u) (-(∑ d ∈ n.divisors.erase n, f d))
    rw [← sub_eq_add_neg, abs_neg, ← eq, abs_mul, sign, one_mul] at ht
    have ha := abs_add_le (17 : ℝ) ((-1 : ℝ)^(n-1) * u)
    rw [abs_mul, sign, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 17)] at ha
    linarith [show 1 ≤ r^n from one_le_pow₀ hr]
  change |(n : ℝ) * h n / b^n - 1| ≤ _
  rw [div_sub_one (pow_pos bp n).ne', abs_div, abs_of_pos (pow_pos bp n), div_pow]
  refine (div_le_div_of_nonneg_right err (pow_pos bp n).le).trans_eq ?_
  ring
