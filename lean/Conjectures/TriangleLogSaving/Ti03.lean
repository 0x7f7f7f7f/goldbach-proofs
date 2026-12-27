import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

private noncomputable def tiF (u : ℝ) : ℝ :=
  ((1 + u / 2) * Real.log (1 + u / 2) + (1 - u / 2) * Real.log (1 - u / 2)) / 2

private lemma tiF_neg (u : ℝ) : tiF (-u) = tiF u := by
  unfold tiF
  ring_nf

private lemma tiF_abs (u : ℝ) : tiF |u| = tiF u := by
  rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, tiF_neg]

private lemma tiF_zero : tiF 0 = 0 := by
  unfold tiF
  simp

private lemma tiF_continuousOn : ContinuousOn tiF (Set.Icc 0 2) := by
  unfold tiF
  have h1 : Continuous (fun u : ℝ => (1 + u / 2) * Real.log (1 + u / 2)) :=
    Real.continuous_mul_log.comp (continuous_const.add (continuous_id.div_const 2))
  have h2 : Continuous (fun u : ℝ => (1 - u / 2) * Real.log (1 - u / 2)) :=
    Real.continuous_mul_log.comp (continuous_const.sub (continuous_id.div_const 2))
  exact ((h1.add h2).div_const 2).continuousOn

private lemma tiF_hasDerivAt {u : ℝ} (hu : u ∈ Set.Ioo (-2 : ℝ) 2) :
    HasDerivAt tiF (Real.log ((2 + u) / (2 - u)) / 4) u := by
  have hp : 0 < 1 + u / 2 := by linarith [hu.1]
  have hm : 0 < 1 - u / 2 := by linarith [hu.2]
  have hd1 : HasDerivAt (fun x : ℝ => 1 + x / 2) (1 / 2) u :=
    (((hasDerivAt_id u).div_const 2).const_add (1 : ℝ))
  have hd2 : HasDerivAt (fun x : ℝ => 1 - x / 2) (-(1 / 2)) u :=
    ((((hasDerivAt_id u).div_const 2).const_sub (1 : ℝ)).congr_deriv (by ring))
  have hlog1 : HasDerivAt (fun x : ℝ => Real.log (1 + x / 2)) ((1 / 2) / (1 + u / 2)) u :=
    hd1.log (ne_of_gt hp)
  have hlog2 : HasDerivAt (fun x : ℝ => Real.log (1 - x / 2)) (-(1 / 2) / (1 - u / 2)) u :=
    hd2.log (ne_of_gt hm)
  have h := ((hd1.mul hlog1).add (hd2.mul hlog2)).div_const 2
  have hfun : tiF = fun x : ℝ =>
      ((1 + x / 2) * Real.log (1 + x / 2) + (1 - x / 2) * Real.log (1 - x / 2)) / 2 := rfl
  rw [hfun]
  refine h.congr_deriv ?_
  have h2p : 0 < 2 + u := by linarith [hu.1]
  have h2m : 0 < 2 - u := by linarith [hu.2]
  have hratio : (2 + u) / (2 - u) = (1 + u / 2) / (1 - u / 2) := by
    field_simp
  rw [hratio, Real.log_div (ne_of_gt hp) (ne_of_gt hm)]
  field_simp [ne_of_gt hp, ne_of_gt hm]
  ring

private lemma tiF'_hasDerivAt {u : ℝ} (hu : u ∈ Set.Ioo (-2 : ℝ) 2) :
    HasDerivAt (fun x : ℝ => Real.log ((2 + x) / (2 - x)) / 4) (1 / (4 - u ^ 2)) u := by
  have h2p : 0 < 2 + u := by linarith [hu.1]
  have h2m : 0 < 2 - u := by linarith [hu.2]
  have h4 : (4 : ℝ) - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  have h1 : HasDerivAt (fun x : ℝ => 2 + x) 1 u := (hasDerivAt_id u).const_add 2
  have h2 : HasDerivAt (fun x : ℝ => 2 - x) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub 2
  have hq : HasDerivAt (fun x : ℝ => (2 + x) / (2 - x))
      ((1 * (2 - u) - (2 + u) * (-1)) / (2 - u) ^ 2) u :=
    h1.div h2 (ne_of_gt h2m)
  have hlog := (hq.log (ne_of_gt (div_pos h2p h2m))).div_const 4
  refine hlog.congr_deriv ?_
  have hprod : (2 + u) * (2 - u) = 4 - u ^ 2 := by ring
  field_simp [ne_of_gt h2p, ne_of_gt h2m, h4]
  nlinarith [hprod]

private lemma tiF'_pos {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 2) :
    0 < Real.log ((2 + u) / (2 - u)) / 4 := by
  have h2m : 0 < 2 - u := by linarith [hu.2]
  have hgt : 1 < (2 + u) / (2 - u) := by
    rw [lt_div_iff₀ h2m]; linarith [hu.1]
  exact div_pos (Real.log_pos hgt) (by norm_num)

private lemma tiF_strictMonoOn : StrictMonoOn tiF (Set.Icc 0 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 2) tiF_continuousOn ?_
  intro u hu
  rw [interior_Icc] at hu
  rw [(tiF_hasDerivAt ⟨by linarith [hu.1], hu.2⟩).deriv]
  exact tiF'_pos hu

private lemma tiF_pos {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 2) : 0 < tiF u := by
  rw [← tiF_zero]
  exact tiF_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hu, hu2⟩ hu

private lemma tiF_nonneg {u : ℝ} (hu : u ∈ Set.Icc 0 2) : 0 ≤ tiF u := by
  rw [← tiF_zero]
  exact tiF_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ hu hu.1

private lemma tiF_lower {u : ℝ} (hu : u ∈ Set.Icc 0 2) : u ^ 2 / 8 ≤ tiF u := by
  have hderiv1 : ∀ x ∈ Set.Ico (0 : ℝ) 2,
      HasDerivAt (fun t : ℝ => Real.log ((2 + t) / (2 - t)) / 4 - t / 4)
        (1 / (4 - x ^ 2) - 1 / 4) x := fun x hx =>
    (tiF'_hasDerivAt ⟨by linarith [hx.1], hx.2⟩).sub ((hasDerivAt_id x).div_const 4)
  have hg'_mono : MonotoneOn (fun t : ℝ => Real.log ((2 + t) / (2 - t)) / 4 - t / 4) (Set.Ico 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 2) ?_ ?_ ?_
    · exact fun x hx => (hderiv1 x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hderiv1 x ⟨le_of_lt hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hderiv1 x ⟨le_of_lt hx.1, hx.2⟩).deriv]
      have hpos : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hle : (1 : ℝ) / 4 ≤ 1 / (4 - x ^ 2) :=
        one_div_le_one_div_of_le hpos (by nlinarith)
      linarith
  have hderiv0 : ∀ x ∈ Set.Ioo (0 : ℝ) 2,
      HasDerivAt (fun t : ℝ => tiF t - t ^ 2 / 8)
        (Real.log ((2 + x) / (2 - x)) / 4 - x / 4) x := fun x hx => by
    have h := (tiF_hasDerivAt ⟨by linarith [hx.1], hx.2⟩).sub ((hasDerivAt_pow 2 x).div_const 8)
    exact h.congr_deriv (by ring)
  have hg_mono : MonotoneOn (fun t : ℝ => tiF t - t ^ 2 / 8) (Set.Icc 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
      (tiF_continuousOn.sub ((continuous_pow 2).div_const 8).continuousOn) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv0 x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv0 x hx).deriv]
      have := hg'_mono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hx.1, hx.2⟩ (le_of_lt hx.1)
      simpa using this
  have := hg_mono ⟨le_rfl, by norm_num⟩ hu hu.1
  simp only [tiF_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at this
  linarith

private lemma tiF_upper_small {α u : ℝ} (hα : 0 ≤ α) (hα2 : α < 2) (hu : u ∈ Set.Icc 0 α) :
    tiF u ≤ u ^ 2 / (2 * (4 - α ^ 2)) := by
  have hc_pos : 0 < 4 - α ^ 2 := by nlinarith
  set c : ℝ := 1 / (4 - α ^ 2)
  have hderiv1 : ∀ x ∈ Set.Icc (0 : ℝ) α,
      HasDerivAt (fun t : ℝ => c * t - Real.log ((2 + t) / (2 - t)) / 4)
        (c - 1 / (4 - x ^ 2)) x := fun x hx => by
    have h1 : HasDerivAt (fun t : ℝ => c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    exact h1.sub (tiF'_hasDerivAt ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hg'_mono : MonotoneOn (fun t : ℝ => c * t - Real.log ((2 + t) / (2 - t)) / 4) (Set.Icc 0 α) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 α) ?_ ?_ ?_
    · exact fun x hx => (hderiv1 x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
      have hle : 1 / (4 - x ^ 2) ≤ 1 / (4 - α ^ 2) :=
        one_div_le_one_div_of_le hc_pos (by nlinarith [hx.1, hx.2])
      have : c = 1 / (4 - α ^ 2) := rfl
      linarith
  have hderiv0 : ∀ x ∈ Set.Ioo (0 : ℝ) α,
      HasDerivAt (fun t : ℝ => c * t ^ 2 / 2 - tiF t)
        (c * x - Real.log ((2 + x) / (2 - x)) / 4) x := fun x hx => by
    have h := (((hasDerivAt_pow 2 x).const_mul c).div_const 2).sub
      (tiF_hasDerivAt ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact h.congr_deriv (by ring)
  have hg_mono : MonotoneOn (fun t : ℝ => c * t ^ 2 / 2 - tiF t) (Set.Icc 0 α) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 α)
      ((((continuous_pow 2).const_mul c).div_const 2).continuousOn.sub
        (tiF_continuousOn.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv0 x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv0 x hx).deriv]
      have := hg'_mono ⟨le_rfl, hα⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ (le_of_lt hx.1)
      simpa using this
  have hres := hg_mono ⟨le_rfl, hα⟩ hu hu.1
  simp only [tiF_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, sub_self] at hres
  have hval : c * u ^ 2 / 2 = u ^ 2 / (2 * (4 - α ^ 2)) := by
    dsimp [c]; field_simp [ne_of_gt hc_pos]
  linarith [hres, hval]

private lemma tiF_scale_le {r v : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hv : v ∈ Set.Icc 0 2) :
    tiF (r * v) ≤ r ^ 2 * tiF v := by
  have hg_cont : ContinuousOn (fun t : ℝ => r ^ 2 * tiF t - tiF (r * t)) (Set.Icc 0 2) :=
    (tiF_continuousOn.const_smul (r ^ 2)).sub
      (tiF_continuousOn.comp (continuous_const.mul continuous_id).continuousOn
        fun x hx => ⟨mul_nonneg hr0 hx.1, by nlinarith [hx.1, hx.2]⟩)
  have hderiv1 : ∀ x ∈ Set.Ico (0 : ℝ) 2,
      HasDerivAt (fun t : ℝ =>
        r ^ 2 * (Real.log ((2 + t) / (2 - t)) / 4) -
        r * (Real.log ((2 + r * t) / (2 - r * t)) / 4))
        (r ^ 2 / (4 - x ^ 2) - r ^ 2 / (4 - (r * x) ^ 2)) x := fun x hx => by
    have hx_ioo : x ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith [hx.1], hx.2⟩
    have hrx_ioo : r * x ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by nlinarith [hx.1], by nlinarith [hx.1, hx.2]⟩
    have hmul : HasDerivAt (fun t : ℝ => r * t) r x := by
      simpa using (hasDerivAt_id x).const_mul r
    have h1 := (tiF'_hasDerivAt hx_ioo).const_mul (r ^ 2)
    have h2 := ((tiF'_hasDerivAt hrx_ioo).comp x hmul).const_mul r
    exact (h1.sub h2).congr_deriv (by ring)
  have hg'_mono : MonotoneOn (fun t : ℝ =>
      r ^ 2 * (Real.log ((2 + t) / (2 - t)) / 4) -
      r * (Real.log ((2 + r * t) / (2 - r * t)) / 4)) (Set.Ico 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 2) ?_ ?_ ?_
    · exact fun x hx => (hderiv1 x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hderiv1 x ⟨le_of_lt hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hderiv1 x ⟨le_of_lt hx.1, hx.2⟩).deriv]
      have hpx : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hrx_sq : (r * x) ^ 2 ≤ x ^ 2 := by
        have : r ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg x]
      have hle : 1 / (4 - (r * x) ^ 2) ≤ 1 / (4 - x ^ 2) :=
        one_div_le_one_div_of_le hpx (by linarith)
      have := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
      have heq1 : r ^ 2 * (1 / (4 - x ^ 2)) = r ^ 2 / (4 - x ^ 2) := by ring
      have heq2 : r ^ 2 * (1 / (4 - (r * x) ^ 2)) = r ^ 2 / (4 - (r * x) ^ 2) := by ring
      linarith
  have hderiv0 : ∀ x ∈ Set.Ioo (0 : ℝ) 2,
      HasDerivAt (fun t : ℝ => r ^ 2 * tiF t - tiF (r * t))
        (r ^ 2 * (Real.log ((2 + x) / (2 - x)) / 4) -
         r * (Real.log ((2 + r * x) / (2 - r * x)) / 4)) x := fun x hx => by
    have hx_ioo : x ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith [hx.1], hx.2⟩
    have hrx_ioo : r * x ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by nlinarith [hx.1], by nlinarith [hx.1, hx.2]⟩
    have hmul : HasDerivAt (fun t : ℝ => r * t) r x := by
      simpa using (hasDerivAt_id x).const_mul r
    have h1 := (tiF_hasDerivAt hx_ioo).const_mul (r ^ 2)
    have h2 := (tiF_hasDerivAt hrx_ioo).comp x hmul
    exact (h1.sub h2).congr_deriv (by ring)
  have hg_mono : MonotoneOn (fun t : ℝ => r ^ 2 * tiF t - tiF (r * t)) (Set.Icc 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2) hg_cont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv0 x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv0 x hx).deriv]
      have := hg'_mono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hx.1, hx.2⟩ (le_of_lt hx.1)
      simpa using this
  have hres := hg_mono ⟨le_rfl, by norm_num⟩ hv hv.1
  simp only [mul_zero, tiF_zero, sub_self] at hres
  linarith

private lemma tiF_lip_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 2) :
    tiF b - tiF a ≤ 3 * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont : ContinuousOn tiF (Set.Icc a b) :=
    tiF_continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdiff : DifferentiableOn ℝ tiF (Set.Ioo a b) := fun x hx =>
    (tiF_hasDerivAt ⟨by linarith [hx.1], by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope tiF hlt hcont hdiff
  rw [(tiF_hasDerivAt ⟨by linarith [hξ.1], by linarith [hξ.2]⟩).deriv] at hslope
  have h2m : 0 < 2 - ξ := by linarith [hξ.2]
  have hpos : 0 < (2 + ξ) / (2 - ξ) := div_pos (by linarith [hξ.1]) h2m
  have hlog : Real.log ((2 + ξ) / (2 - ξ)) ≤ (2 + ξ) / (2 - ξ) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  have hbd : (2 + ξ) / (2 - ξ) - 1 ≤ 6 := by
    rw [show (2 + ξ) / (2 - ξ) - 1 = 2 * ξ / (2 - ξ) by field_simp; ring]
    rw [div_le_iff₀ h2m]
    linarith [hξ.2]
  have hf'_le : Real.log ((2 + ξ) / (2 - ξ)) / 4 ≤ 3 := by linarith
  have hsub_pos : 0 < b - a := sub_pos.mpr hlt
  have := (div_le_iff₀ hsub_pos).mp (hslope ▸ hf'_le)
  linarith

private lemma exists_dyadic_Icc {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    ∃ x : ℝ, (|x| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, x = (j : ℝ) / 2 ^ l) ∧ a ≤ x ∧ x ≤ b := by
  have hgap : 0 < b - a := sub_pos.mpr hab
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hgap (show (1 / 2 : ℝ) < 1 by norm_num)
  have hpow_pos : (0 : ℝ) < 2 ^ l := by positivity
  have hstep : 1 / (2 ^ l : ℝ) < b - a := by
    have : ((1 / 2 : ℝ) ^ l) = 1 / (2 ^ l : ℝ) := one_div_pow 2 l
    rwa [← this]
  let j : ℤ := ⌈a * (2 ^ l : ℝ)⌉
  have ha_le : a ≤ (j : ℝ) / 2 ^ l := by
    rw [le_div_iff₀ hpow_pos]; exact Int.le_ceil _
  have hle_b : (j : ℝ) / 2 ^ l ≤ b := by
    rw [div_le_iff₀ hpow_pos]
    have h1 : (j : ℝ) < a * (2 ^ l : ℝ) + 1 := Int.ceil_lt_add_one _
    have h2 : 1 < (b - a) * (2 ^ l : ℝ) := by
      have := mul_lt_mul_of_pos_right hstep hpow_pos
      field_simp [ne_of_gt hpow_pos] at this
      linarith
    linarith
  exact ⟨(j : ℝ) / 2 ^ l, ⟨abs_le.mpr ⟨by linarith, by linarith⟩, j, l, rfl⟩, ha_le, hle_b⟩

private lemma tiF_sep_of_lt {u v : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 < v) (hv2 : v ≤ 2)
    (hlt : u < v / Real.sqrt 2) : tiF u < tiF v / 2 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by nlinarith
  have hr0 : 0 ≤ u / v := div_nonneg hu0 (le_of_lt hv0)
  have hr_lt : u / v < 1 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ hv0 hs2_pos, one_mul]
    exact (lt_div_iff₀ hs2_pos).mp hlt
  have hinv_lt1 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one hs2_pos]; exact hs2_gt1
  have hr1 : u / v ≤ 1 := by linarith
  have h1 : tiF ((u / v) * v) ≤ (u / v) ^ 2 * tiF v :=
    tiF_scale_le hr0 hr1 ⟨le_of_lt hv0, hv2⟩
  rw [div_mul_cancel₀ _ (ne_of_gt hv0)] at h1
  have hsq_lt : (u / v) ^ 2 < 1 / 2 := by
    have : (u / v) ^ 2 < (1 / Real.sqrt 2) ^ 2 := by nlinarith
    rwa [one_div_pow, hs2_sq] at this
  have hfv_pos : 0 < tiF v := tiF_pos hv0 hv2
  nlinarith

private lemma ti_upper_witness {M0 a0 b0 a1 b1 γu d : ℝ}
    (hM0_gt1 : 1 < M0) (ha0_pos : 0 < a0) (hb0_pos : 0 < b0)
    (ha1_pos : 0 < a1) (ha0_lt_a1 : a0 < a1)
    (hb1_eq : b1 = M0 * a1) (hγu_pos : 0 < γu) (hγu_le1 : γu ≤ 1 / 2)
    (hγu_b : b1 < b0 * (1 - γu))
    (ha0_def : a0 = (2 - Real.sqrt 2) / 3) (hb0_def : b0 = 2 + Real.sqrt 2)
    (hd : 0 < d) (hd1 : d < 1) :
    let K := ⌈Real.log (1 / d) / Real.log M0⌉₊
    ∃ t : Fin (K + 1) → ℝ,
      (∀ i, |t i| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, t i = (j : ℝ) / 2 ^ l) ∧
      ∀ cp cm : ℝ, d ≤ cp → cp ≤ 1 → -1 ≤ cm → cm ≤ -d →
        ∃ i, tiF |cp - t i| < tiF |cm - t i| / 2 ∨ tiF |cm - t i| < tiF |cp - t i| / 2 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by nlinarith
  have hlogM0_pos : 0 < Real.log M0 := Real.log_pos hM0_gt1
  have hdy0 : |(0 : ℝ)| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, (0 : ℝ) = (j : ℝ) / 2 ^ l :=
    ⟨by norm_num, 0, 0, by simp⟩
  have hdy1 : |(1 : ℝ)| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, (1 : ℝ) = (j : ℝ) / 2 ^ l :=
    ⟨by norm_num, 1, 0, by simp⟩
  set K : ℕ := ⌈Real.log (1 / d) / Real.log M0⌉₊
  have hMK : 1 ≤ M0 ^ K * d := by
    have hmul_le : Real.log (1 / d) ≤ (K : ℝ) * Real.log M0 :=
      (div_le_iff₀ hlogM0_pos).mp (Nat.le_ceil _)
    have hexp : 1 / d ≤ M0 ^ K := by
      calc 1 / d = Real.exp (Real.log (1 / d)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((K : ℝ) * Real.log M0) := Real.exp_le_exp.mpr hmul_le
      _ = Real.exp (Real.log (M0 ^ K)) := by rw [Real.log_pow]
      _ = M0 ^ K := Real.exp_log (by positivity)
    have := mul_le_mul_of_nonneg_right hexp (le_of_lt hd)
    rwa [one_div_mul_cancel (ne_of_gt hd)] at this
  have hdy_choice : ∀ k : ℕ,
      ∃ x : ℝ, (|x| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, x = (j : ℝ) / 2 ^ l) ∧
        ((d / a1) * M0 ^ k ≤ 1 → (d / a1) * M0 ^ k * (1 - γu) ≤ x ∧ x ≤ (d / a1) * M0 ^ k) ∧
        (1 < (d / a1) * M0 ^ k → x = 1) := by
    intro k
    have hs_pos : 0 < (d / a1) * M0 ^ k := by positivity
    by_cases hs : (d / a1) * M0 ^ k ≤ 1
    · obtain ⟨x, hxdy, hx1, hx2⟩ := exists_dyadic_Icc
        (a := (d / a1) * M0 ^ k * (1 - γu)) (b := (d / a1) * M0 ^ k)
        (by nlinarith) (by nlinarith) hs
      exact ⟨x, hxdy, fun _ => ⟨hx1, hx2⟩, fun h => absurd hs (not_le.mpr h)⟩
    · exact ⟨1, hdy1, fun h => absurd h hs, fun _ => rfl⟩
  choose td htd_dy htd_le htd_gt using hdy_choice
  let t : Fin (K + 1) → ℝ := fun i => if i.1 = 0 then 0 else td (i.1 - 1)
  refine ⟨t, ?_, ?_⟩
  · intro i
    by_cases hi : i.1 = 0
    · change |if i.1 = 0 then (0 : ℝ) else td (i.1 - 1)| ≤ 1 ∧
        ∃ j : ℤ, ∃ l : ℕ, (if i.1 = 0 then (0 : ℝ) else td (i.1 - 1)) = (j : ℝ) / 2 ^ l
      simp only [hi, ↓reduceIte]; exact hdy0
    · change |if i.1 = 0 then (0 : ℝ) else td (i.1 - 1)| ≤ 1 ∧
        ∃ j : ℤ, ∃ l : ℕ, (if i.1 = 0 then (0 : ℝ) else td (i.1 - 1)) = (j : ℝ) / 2 ^ l
      simp only [hi, ↓reduceIte]; exact htd_dy (i.1 - 1)
  · intro cp cm hcp_lo hcp_hi hcm_lo hcm_hi
    set y : ℝ := -cm
    have hy_lo : d ≤ y := by linarith
    have hy_hi : y ≤ 1 := by linarith
    by_cases hrat_hi : Real.sqrt 2 * cp < y
    · refine ⟨⟨0, Nat.zero_lt_succ K⟩, Or.inl ?_⟩
      change tiF |cp - if (0 : ℕ) = 0 then 0 else td (0 - 1)| <
        tiF |cm - if (0 : ℕ) = 0 then 0 else td (0 - 1)| / 2
      simp only [↓reduceIte, sub_zero]
      rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
      exact tiF_sep_of_lt (by linarith) (by linarith) (by linarith)
        (by rw [lt_div_iff₀ hs2_pos]; linarith)
    by_cases hrat_lo : Real.sqrt 2 * y < cp
    · refine ⟨⟨0, Nat.zero_lt_succ K⟩, Or.inr ?_⟩
      change tiF |cm - if (0 : ℕ) = 0 then 0 else td (0 - 1)| <
        tiF |cp - if (0 : ℕ) = 0 then 0 else td (0 - 1)| / 2
      simp only [↓reduceIte, sub_zero]
      rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
      exact tiF_sep_of_lt (by linarith) (by linarith) (by linarith)
        (by rw [lt_div_iff₀ hs2_pos]; linarith)
    have hy_ge : cp / Real.sqrt 2 ≤ y := by
      rw [div_le_iff₀ hs2_pos]; linarith
    have hK_pos : 0 < K := by
      by_contra hK0
      have : K = 0 := Nat.eq_zero_of_not_pos hK0
      rw [this, pow_zero, one_mul] at hMK
      linarith
    have hex_k : ∃ k : ℕ, k < K ∧ (d / a1) * M0 ^ k * a1 ≤ cp ∧ cp ≤ (d / a1) * M0 ^ k * b1 := by
      have hcov : ∀ n : ℕ, n ≤ K → 0 < n → cp ≤ d * M0 ^ n →
          ∃ k : ℕ, k < n ∧ d * M0 ^ k ≤ cp ∧ cp ≤ d * M0 ^ (k + 1) := by
        intro n
        induction n with
        | zero => intro _ h0; omega
        | succ n ih =>
          intro hn _ hle
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · exact ⟨0, Nat.zero_lt_one, by simpa using hcp_lo, hle⟩
          · by_cases hprev : cp ≤ d * M0 ^ n
            · obtain ⟨k, hk, h1, h2⟩ := ih (Nat.le_of_succ_le hn) hn_pos hprev
              exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
            · exact ⟨n, Nat.lt_succ_self n, le_of_not_ge hprev, hle⟩
      obtain ⟨k, hkK, hk1, hk2⟩ := hcov K le_rfl hK_pos (by linarith)
      refine ⟨k, hkK, ?_, ?_⟩
      · have : (d / a1) * M0 ^ k * a1 = d * M0 ^ k := by field_simp [ne_of_gt ha1_pos]
        linarith
      · have : (d / a1) * M0 ^ k * b1 = d * M0 ^ (k + 1) := by
          rw [hb1_eq, pow_succ]; field_simp [ne_of_gt ha1_pos]
        linarith
    obtain ⟨k, hkK, hcp_k1, hcp_k2⟩ := hex_k
    refine ⟨⟨k + 1, Nat.succ_lt_succ hkK⟩, Or.inl ?_⟩
    change tiF |cp - if k + 1 = 0 then 0 else td (k + 1 - 1)| <
      tiF |cm - if k + 1 = 0 then 0 else td (k + 1 - 1)| / 2
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    set s : ℝ := (d / a1) * M0 ^ k
    set tk : ℝ := td k
    have hs_pos : 0 < s := by positivity
    have htk_pos : 0 < tk := by
      by_cases hs : s ≤ 1
      · have := (htd_le k hs).1; nlinarith
      · have : tk = 1 := htd_gt k (lt_of_not_ge hs); rw [this]; norm_num
    have htk_le1 : tk ≤ 1 := (abs_le.mp (htd_dy k).1).2
    have hcp_lo_a0 : a0 * tk < cp := by
      by_cases hs : s ≤ 1
      · have := (htd_le k hs).2; nlinarith
      · have htk1 : tk = 1 := htd_gt k (lt_of_not_ge hs)
        rw [htk1]
        have hs1 : 1 < s := lt_of_not_ge hs
        nlinarith
    have hcp_hi_b0 : cp < b0 * tk := by
      by_cases hs : s ≤ 1
      · have := (htd_le k hs).1
        calc cp ≤ s * b1 := hcp_k2
        _ < s * (b0 * (1 - γu)) := mul_lt_mul_of_pos_left hγu_b hs_pos
        _ = b0 * (s * (1 - γu)) := by ring
        _ ≤ b0 * tk := mul_le_mul_of_nonneg_left this (le_of_lt hb0_pos)
      · have htk1 : tk = 1 := htd_gt k (lt_of_not_ge hs)
        rw [htk1, hb0_def]; linarith
    have habs_lt : |cp - tk| < (tk + y) / Real.sqrt 2 := by
      have hy_s2 : cp ≤ y * Real.sqrt 2 := (div_le_iff₀ hs2_pos).mp hy_ge
      have h1 : cp - tk < (tk + y) / Real.sqrt 2 := by
        rw [lt_div_iff₀ hs2_pos]
        have hstep2 : b0 * tk = tk * (Real.sqrt 2 + 1) * Real.sqrt 2 := by
          rw [hb0_def]
          calc (2 + Real.sqrt 2) * tk = tk * ((Real.sqrt 2) ^ 2 + Real.sqrt 2) := by rw [hs2_sq]; ring
          _ = tk * (Real.sqrt 2 + 1) * Real.sqrt 2 := by ring
        have hstep3 : cp * Real.sqrt 2 = cp / Real.sqrt 2 + cp / Real.sqrt 2 := by
          have : cp * Real.sqrt 2 * Real.sqrt 2 = cp * 2 := by rw [mul_assoc, ← sq, hs2_sq]
          rw [← two_mul, mul_div_assoc', eq_div_iff (ne_of_gt hs2_pos)]
          linarith [this]
        have hstep4 : cp / Real.sqrt 2 < tk * (Real.sqrt 2 + 1) := by
          rw [div_lt_iff₀ hs2_pos]
          linarith [hcp_hi_b0, hstep2]
        have hstep5 : cp / Real.sqrt 2 ≤ y := hy_ge
        linarith [hstep3, hstep4, hstep5]
      have h2 : tk - cp < (tk + y) / Real.sqrt 2 := by
        rw [lt_div_iff₀ hs2_pos]
        have h3a0 : (Real.sqrt 2 - 1) * Real.sqrt 2 = 3 * a0 := by
          rw [ha0_def]
          calc (Real.sqrt 2 - 1) * Real.sqrt 2 = (Real.sqrt 2) ^ 2 - Real.sqrt 2 := by ring
          _ = 3 * ((2 - Real.sqrt 2) / 3) := by rw [hs2_sq]; ring
        have hmul1 : (Real.sqrt 2 - 1) * tk * Real.sqrt 2 < 3 * cp := by
          have : (Real.sqrt 2 - 1) * tk * Real.sqrt 2 = 3 * (a0 * tk) := by
            calc (Real.sqrt 2 - 1) * tk * Real.sqrt 2 = ((Real.sqrt 2 - 1) * Real.sqrt 2) * tk := by ring
            _ = (3 * a0) * tk := by rw [h3a0]
            _ = 3 * (a0 * tk) := by ring
          linarith [hcp_lo_a0, this]
        have hmul2 : (Real.sqrt 2 - 1) * tk < 3 * cp / Real.sqrt 2 :=
          (lt_div_iff₀ hs2_pos).mpr hmul1
        have h3cp : 3 * cp / Real.sqrt 2 = cp * Real.sqrt 2 + cp / Real.sqrt 2 := by
          rw [div_eq_iff (ne_of_gt hs2_pos)]
          have : (cp * Real.sqrt 2 + cp / Real.sqrt 2) * Real.sqrt 2 = cp * (Real.sqrt 2) ^ 2 + cp := by
            rw [add_mul, mul_assoc, ← sq, div_mul_cancel₀ _ (ne_of_gt hs2_pos)]
          rw [hs2_sq] at this
          linarith [this]
        linarith [hmul2, h3cp, hy_ge]
      exact abs_lt.mpr ⟨by linarith, h1⟩
    have hcm_abs : |cm - tk| = tk + y := by
      rw [abs_of_neg (by linarith)]; linarith
    rw [hcm_abs]
    exact tiF_sep_of_lt (abs_nonneg _) (by linarith) (by linarith) habs_lt

private lemma ti_corner_step {p q s s' γ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs0 : 0 < s) (hs_lt : s < s') (hs'1 : s' < 1)
    (hγ0 : 0 < γ) (hγ_eq : γ = (s' - s) / 2)
    {x' y' : ℝ}
    (hxlo : (p + s' * q) / (1 - s') ≤ x')
    (hxhi : x' ≤ (1 + γ) * ((p + s' * q) / (1 - s')))
    (hylo : (q + s' * p) / (1 - s') ≤ y')
    (hyhi : y' ≤ (1 + γ) * ((q + s' * p) / (1 - s'))) :
    (1 + s) * p + s * y' ≤ x' ∧ (1 + s) * q + s * x' ≤ y' := by
  have hs1 : s < 1 := lt_trans hs_lt hs'1
  have h1s' : 0 < 1 - s' := by linarith
  have h1s'_ne : 1 - s' ≠ 0 := ne_of_gt h1s'
  have hsg_le : s * γ ≤ s' - s := by
    have : s * γ ≤ 1 * γ := mul_le_mul_of_nonneg_right (le_of_lt hs1) (le_of_lt hγ0)
    linarith [hγ_eq]
  have hside : ∀ (a b u v : ℝ), 0 < a → 0 < b →
      (a + s' * b) / (1 - s') ≤ u → v ≤ (1 + γ) * ((b + s' * a) / (1 - s')) →
      (1 + s) * a + s * v ≤ u := by
    intro a b u v ha hb hu hv
    have hid : (a + s' * b) / (1 - s') - s * ((b + s' * a) / (1 - s')) =
        (1 + s) * a + (s' - s) / (1 - s') * (a + b) := by
      field_simp [h1s'_ne]; ring
    have hnum : b + s' * a ≤ a + b := by
      have : s' * a ≤ 1 * a := mul_le_mul_of_nonneg_right (le_of_lt hs'1) (le_of_lt ha)
      linarith
    have hbd1 : (b + s' * a) / (1 - s') ≤ (a + b) / (1 - s') :=
      div_le_div_of_nonneg_right hnum (le_of_lt h1s')
    have hbd2 : s * γ * ((b + s' * a) / (1 - s')) ≤ (s' - s) / (1 - s') * (a + b) := by
      calc s * γ * ((b + s' * a) / (1 - s'))
          ≤ s * γ * ((a + b) / (1 - s')) :=
            mul_le_mul_of_nonneg_left hbd1 (mul_nonneg (le_of_lt hs0) (le_of_lt hγ0))
      _ = s * γ / (1 - s') * (a + b) := by ring
      _ ≤ (s' - s) / (1 - s') * (a + b) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsg_le (le_of_lt h1s')) (by linarith)
    have hsv : s * v ≤ s * ((b + s' * a) / (1 - s')) + s * γ * ((b + s' * a) / (1 - s')) := by
      have := mul_le_mul_of_nonneg_left hv (le_of_lt hs0)
      linarith
    linarith [hu, hid, hbd2, hsv]
  exact ⟨hside p q x' y' hp hq hxlo hyhi, hside q p y' x' hq hp hylo hxhi⟩

private lemma ti_low_params_ex (ε : ℝ) (hε : 0 < ε) :
    let M : ℝ := 3 * (3 + 2 * Real.sqrt 2)
    ∃ η1 s s' γ : ℝ,
      0 < η1 ∧ s = Real.sqrt (1 + η1) / Real.sqrt 2 ∧ s < s' ∧ s' < 1 ∧
      0 < γ ∧ γ = (s' - s) / 2 ∧
      1 / Real.log ((1 + γ) * ((1 + s * s') / ((1 - s) * (1 - s')))) > 1 / Real.log M - ε / 2 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by nlinarith
  set M : ℝ := 3 * (3 + 2 * Real.sqrt 2) with hM_def
  have hM_gt1 : 1 < M := by linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM_gt1
  have hM_expr : (1 + (1 / Real.sqrt 2) * (1 / Real.sqrt 2)) /
      ((1 - 1 / Real.sqrt 2) * (1 - 1 / Real.sqrt 2)) = M := by
    rw [hM_def]
    field_simp [ne_of_gt hs2_pos, show Real.sqrt 2 - 1 ≠ 0 by linarith]
    nlinarith [hs2_sq]
  have hs0 : Real.sqrt (1 + (0 : ℝ)) / Real.sqrt 2 = 1 / Real.sqrt 2 := by simp
  have hden_ne : (1 - 1 / Real.sqrt 2) ≠ 0 := by
    have : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one hs2_pos]; exact hs2_gt1
    linarith
  have hc_s : ContinuousAt (fun t : ℝ => Real.sqrt (1 + t) / Real.sqrt 2) 0 :=
    (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousAt.div_const _
  have hc_s' : ContinuousAt (fun t : ℝ => Real.sqrt (1 + t) / Real.sqrt 2 + t) 0 :=
    hc_s.add continuousAt_id
  have hden0 : (1 - Real.sqrt (1 + 0) / Real.sqrt 2) *
      (1 - (Real.sqrt (1 + 0) / Real.sqrt 2 + 0)) ≠ 0 := by
    rw [add_zero, Real.sqrt_one, add_zero]
    exact mul_ne_zero hden_ne hden_ne
  have hc_val : ContinuousAt (fun t : ℝ => (1 + t / 2) *
      ((1 + (Real.sqrt (1 + t) / Real.sqrt 2) * (Real.sqrt (1 + t) / Real.sqrt 2 + t)) /
       ((1 - Real.sqrt (1 + t) / Real.sqrt 2) * (1 - (Real.sqrt (1 + t) / Real.sqrt 2 + t))))) 0 :=
    (continuousAt_const.add (continuousAt_id.div_const 2)).mul
      ((continuousAt_const.add (hc_s.mul hc_s')).div
        ((continuousAt_const.sub hc_s).mul (continuousAt_const.sub hc_s')) hden0)
  have hval0 : (1 + (0 : ℝ) / 2) *
      ((1 + (Real.sqrt (1 + 0) / Real.sqrt 2) * (Real.sqrt (1 + 0) / Real.sqrt 2 + 0)) /
       ((1 - Real.sqrt (1 + 0) / Real.sqrt 2) * (1 - (Real.sqrt (1 + 0) / Real.sqrt 2 + 0)))) = M := by
    simpa [hs0] using hM_expr
  have hc_rate : ContinuousAt (fun t : ℝ => 1 / Real.log ((1 + t / 2) *
      ((1 + (Real.sqrt (1 + t) / Real.sqrt 2) * (Real.sqrt (1 + t) / Real.sqrt 2 + t)) /
       ((1 - Real.sqrt (1 + t) / Real.sqrt 2) * (1 - (Real.sqrt (1 + t) / Real.sqrt 2 + t)))))) 0 :=
    continuousAt_const.div (hc_val.log (by rw [hval0]; linarith))
      (by rw [hval0]; exact ne_of_gt hlogM_pos)
  have h1 : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      1 / Real.log M - ε / 2 < 1 / Real.log ((1 + t / 2) *
        ((1 + (Real.sqrt (1 + t) / Real.sqrt 2) * (Real.sqrt (1 + t) / Real.sqrt 2 + t)) /
         ((1 - Real.sqrt (1 + t) / Real.sqrt 2) * (1 - (Real.sqrt (1 + t) / Real.sqrt 2 + t))))) :=
    (hc_rate.continuousWithinAt (s := Set.Ioi 0)).eventually
      (Ioi_mem_nhds (by dsimp only; rw [hval0]; linarith))
  have h2 : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := eventually_mem_nhdsWithin
  have h3 : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), Real.sqrt (1 + t) / Real.sqrt 2 + t < 1 :=
    hc_s'.continuousWithinAt.eventually (Iio_mem_nhds (by
      simp only [add_zero, Real.sqrt_one]; rw [div_lt_one hs2_pos]; exact hs2_gt1))
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨t, Real.sqrt (1 + t) / Real.sqrt 2, Real.sqrt (1 + t) / Real.sqrt 2 + t, t / 2,
    ht2, rfl, by linarith, ht3, by linarith, by ring, ht1⟩

private lemma ti_far_fail {δ1 δ0 tv x y : ℝ}
    (hδ1_pos : 0 < δ1) (hδ0_pos : 0 < δ0) (hδ0_le_half : δ0 ≤ δ1 / 2) (hδ0_le_sq : δ0 ≤ δ1 ^ 2 / 400)
    (hδ1_le : δ1 ≤ 1 / 2)
    (ht_lo : δ1 ≤ |tv|) (ht_hi : |tv| ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ δ0) (hy0 : 0 ≤ y) (hy1 : y ≤ δ0) :
    ¬ (tiF |x - tv| < tiF |(-y) - tv| / 2 ∨ tiF |(-y) - tv| < tiF |x - tv| / 2) := by
  have hbd_pair : ∀ u v : ℝ, |tv| - δ0 ≤ u → u ≤ |tv| + δ0 → |tv| - δ0 ≤ v → v ≤ |tv| + δ0 →
      ¬ (tiF u < tiF v / 2) := by
    intro u v hu1 hu2 hv1 hv2 hlt
    have ha0 : 0 ≤ |tv| - δ0 := by linarith
    have hb_le : |tv| + δ0 ≤ 3 / 2 := by linarith
    have hfu : tiF (|tv| - δ0) ≤ tiF u :=
      tiF_strictMonoOn.monotoneOn ⟨ha0, by linarith⟩ ⟨by linarith, by linarith⟩ hu1
    have hfv : tiF v ≤ tiF (|tv| + δ0) :=
      tiF_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hv2
    have hlip : tiF (|tv| + δ0) - tiF (|tv| - δ0) ≤ 3 * (2 * δ0) := by
      have := tiF_lip_le ha0 (by linarith) hb_le; linarith
    have hfl : (|tv| - δ0) ^ 2 / 8 ≤ tiF (|tv| - δ0) := tiF_lower ⟨ha0, by linarith⟩
    have ha_ge : δ1 / 2 ≤ |tv| - δ0 := by linarith
    have hsq : δ1 ^ 2 / 32 ≤ tiF (|tv| - δ0) := by
      have h1 : (δ1 / 2) ^ 2 ≤ (|tv| - δ0) ^ 2 := pow_le_pow_left₀ (by positivity) ha_ge 2
      have h2 : (δ1 / 2) ^ 2 / 8 = δ1 ^ 2 / 32 := by ring
      linarith
    have h6 : 6 * δ0 < δ1 ^ 2 / 32 := by
      have hpos2 : 0 < δ1 ^ 2 := sq_pos_of_pos hδ1_pos
      linarith [hδ0_le_sq]
    linarith
  have hx_bd : |tv| - δ0 ≤ |x - tv| ∧ |x - tv| ≤ |tv| + δ0 := by
    have h1 : |tv| - |x| ≤ |tv - x| := abs_sub_abs_le_abs_sub tv x
    rw [abs_sub_comm tv x, abs_of_nonneg hx0] at h1
    have h2 : |x - tv| ≤ |x| + |tv| := abs_sub x tv
    rw [abs_of_nonneg hx0] at h2
    exact ⟨by linarith, by linarith⟩
  have hy_bd : |tv| - δ0 ≤ |(-y) - tv| ∧ |(-y) - tv| ≤ |tv| + δ0 := by
    have h1 : |tv| - |-y| ≤ |tv - (-y)| := abs_sub_abs_le_abs_sub tv (-y)
    rw [abs_sub_comm tv (-y), abs_neg, abs_of_nonneg hy0] at h1
    have h2 : |(-y) - tv| ≤ |-y| + |tv| := abs_sub (-y) tv
    rw [abs_neg, abs_of_nonneg hy0] at h2
    exact ⟨by linarith, by linarith⟩
  rintro (h1 | h2)
  · exact hbd_pair _ _ hx_bd.1 hx_bd.2 hy_bd.1 hy_bd.2 h1
  · exact hbd_pair _ _ hy_bd.1 hy_bd.2 hx_bd.1 hx_bd.2 h2

private lemma ti_near_fail {η1 s α δ1 δ0 tv x y : ℝ}
    (hη1_pos : 0 < η1) (hs_def : s = Real.sqrt (1 + η1) / Real.sqrt 2) (hs_pos : 0 < s)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) (hα_sq : α ^ 2 ≤ 2 * η1)
    (hδ1_def : δ1 = α / 2) (hδ0_le_half : δ0 ≤ δ1 / 2)
    (ht : |tv| ≤ δ1) (hx0 : 0 ≤ x) (hx1 : x ≤ δ0) (hy0 : 0 ≤ y) (hy1 : y ≤ δ0)
    (hlo : s * |(-y) - tv| ≤ |x - tv|) (hhi : |x - tv| ≤ |(-y) - tv| / s) :
    ¬ (tiF |x - tv| < tiF |(-y) - tv| / 2 ∨ tiF |(-y) - tv| < tiF |x - tv| / 2) := by
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_sq : s ^ 2 = (1 + η1) / 2 := by
    rw [hs_def, div_pow, Real.sq_sqrt (by linarith), hs2_sq]
  have hf_up_α : ∀ u : ℝ, u ∈ Set.Icc 0 α → tiF u ≤ (1 + η1) * u ^ 2 / 8 := by
    intro u hu
    have h1 := tiF_upper_small (le_of_lt hα_pos) (by linarith) hu
    have hcoef : 1 / (2 * (4 - α ^ 2)) ≤ (1 + η1) / 8 := by
      rw [div_le_div_iff₀ (by nlinarith [hα_pos, hα_le1]) (by norm_num)]
      have hsq_le1 : α ^ 2 ≤ 1 := by
        have := mul_le_mul hα_le1 hα_le1 (le_of_lt hα_pos) (by norm_num)
        linarith [sq α]
      have hprod : 2 * η1 * α ^ 2 ≤ 2 * η1 := by
        have := mul_le_mul_of_nonneg_left hsq_le1 (by linarith : 0 ≤ 2 * η1); linarith
      have hpoly : (1 + η1) * (2 * (4 - α ^ 2)) = 8 + 8 * η1 - 2 * α ^ 2 - 2 * η1 * α ^ 2 := by ring
      linarith [hα_sq, hprod, hpoly]
    calc tiF u ≤ u ^ 2 / (2 * (4 - α ^ 2)) := h1
    _ = u ^ 2 * (1 / (2 * (4 - α ^ 2))) := by ring
    _ ≤ u ^ 2 * ((1 + η1) / 8) := mul_le_mul_of_nonneg_left hcoef (sq_nonneg u)
    _ = (1 + η1) * u ^ 2 / 8 := by ring
  have hbd_x : |x - tv| ≤ α := by
    calc |x - tv| ≤ |x| + |tv| := abs_sub x tv
    _ ≤ δ0 + δ1 := by rw [abs_of_nonneg hx0]; linarith
    _ ≤ α := by linarith
  have hbd_y : |(-y) - tv| ≤ α := by
    calc |(-y) - tv| ≤ |-y| + |tv| := abs_sub (-y) tv
    _ ≤ δ0 + δ1 := by rw [abs_neg, abs_of_nonneg hy0]; linarith
    _ ≤ α := by linarith
  have hchk : ∀ u v : ℝ, 0 ≤ u → u ≤ α → 0 ≤ v → v ≤ α → s * v ≤ u → ¬ (tiF u < tiF v / 2) := by
    intro u v hu0 huα hv0 hvα hle hlt
    have hfu : u ^ 2 / 8 ≤ tiF u := tiF_lower ⟨hu0, by linarith⟩
    have hfv : tiF v ≤ (1 + η1) * v ^ 2 / 8 := hf_up_α v ⟨hv0, hvα⟩
    have hsq : (1 + η1) / 2 * v ^ 2 ≤ u ^ 2 := by
      calc (1 + η1) / 2 * v ^ 2 = s ^ 2 * v ^ 2 := by rw [hs_sq]
      _ = (s * v) ^ 2 := by ring
      _ ≤ u ^ 2 := pow_le_pow_left₀ (mul_nonneg (le_of_lt hs_pos) hv0) hle 2
    linarith
  rintro (h1 | h2)
  · exact hchk _ _ (abs_nonneg _) hbd_x (abs_nonneg _) hbd_y hlo h1
  · exact hchk _ _ (abs_nonneg _) hbd_y (abs_nonneg _) hbd_x
      (by have := mul_le_mul_of_nonneg_left hhi (le_of_lt hs_pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt hs_pos)] at this) h2

private lemma ti_single_step {η1 s s' γ α δ1 δ0 G d p q x0 y0 x' y' tv : ℝ}
    (hη1_pos : 0 < η1)
    (hs_def : s = Real.sqrt (1 + η1) / Real.sqrt 2)
    (hs_pos : 0 < s) (hs_lt_s' : s < s') (hs'_lt1 : s' < 1)
    (hγ_pos : 0 < γ) (hγ_def : γ = (s' - s) / 2)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) (hα_sq : α ^ 2 ≤ 2 * η1)
    (hδ1_def : δ1 = α / 2) (hδ0_pos : 0 < δ0)
    (hδ0_le_half : δ0 ≤ δ1 / 2) (hδ0_le_sq : δ0 ≤ δ1 ^ 2 / 400)
    (hG_def : G = (1 + γ) * ((1 + s * s') / ((1 - s) * (1 - s'))))
    (hd : 0 < d) (hp : d ≤ p) (hq : d ≤ q)
    (hx0_def : x0 = (p + s' * q) / (1 - s'))
    (hy0_def : y0 = (q + s' * p) / (1 - s'))
    (hxmax : (1 + γ) * x0 ≤ δ0) (hymax : (1 + γ) * y0 ≤ δ0)
    (hx'lo : x0 ≤ x') (hx'hi : x' ≤ (1 + γ) * x0)
    (hy'lo : y0 ≤ y') (hy'hi : y' ≤ (1 + γ) * y0)
    (htv_bd : |tv| ≤ 1)
    (hi_sep : tiF |x' - tv| < tiF |-y' - tv| / 2 ∨ tiF |-y' - tv| < tiF |x' - tv| / 2) :
    ¬ (tv ≤ p ∧ -tv ≤ q) ∧
    ((p < tv ∧ tv + q ≤ G * (p + q)) ∨ (q < -tv ∧ p + (-tv) ≤ G * (p + q))) := by
  have hs_lt1 : s < 1 := lt_trans hs_lt_s' hs'_lt1
  have hδ1_pos : 0 < δ1 := by linarith
  have hδ1_le : δ1 ≤ 1 / 2 := by linarith
  have ⟨hx'_ge_p, hy'_ge_q⟩ := ti_corner_step (by linarith : 0 < p) (by linarith : 0 < q)
    hs_pos hs_lt_s' hs'_lt1 hγ_pos hγ_def (hx0_def ▸ hx'lo) (hx0_def ▸ hx'hi)
    (hy0_def ▸ hy'lo) (hy0_def ▸ hy'hi)
  have hx'_ge_d : d ≤ x' := by
    have hsp : 0 ≤ s * p := mul_nonneg (le_of_lt hs_pos) (by linarith)
    have hsy : 0 ≤ s * y' := by
      have : 0 ≤ y0 := by rw [hy0_def]; exact div_nonneg (by nlinarith) (by linarith)
      exact mul_nonneg (le_of_lt hs_pos) (by linarith)
    linarith [hx'_ge_p, hsp, hsy, hp]
  have hy'_ge_d : d ≤ y' := by
    have hsq : 0 ≤ s * q := mul_nonneg (le_of_lt hs_pos) (by linarith)
    have hsx : 0 ≤ s * x' := by
      have : 0 ≤ x0 := by rw [hx0_def]; exact div_nonneg (by nlinarith) (by linarith)
      exact mul_nonneg (le_of_lt hs_pos) (by linarith)
    linarith [hy'_ge_q, hsq, hsx, hq]
  have hi_near : |tv| ≤ δ1 := by
    by_contra hfar; push Not at hfar
    exact ti_far_fail hδ1_pos hδ0_pos hδ0_le_half hδ0_le_sq hδ1_le (le_of_lt hfar) htv_bd
      (by linarith [hx'_ge_d, hd]) (by linarith [hx'hi, hxmax])
      (by linarith [hy'_ge_d, hd]) (by linarith [hy'hi, hymax]) hi_sep
  have hnot_in_box : ¬ (tv ≤ p ∧ -tv ≤ q) := by
    rintro ⟨ht_le_p, hnt_le_q⟩
    have hxp : 0 < x' - tv := by
      have hsp : 0 < s * p := mul_pos hs_pos (by linarith)
      have hsy : 0 < s * y' := mul_pos hs_pos (by linarith [hy'_ge_d, hd])
      linarith [hx'_ge_p, hsp, hsy, ht_le_p]
    have hyp : -y' - tv < 0 := by
      have hsq : 0 < s * q := mul_pos hs_pos (by linarith)
      have hsx : 0 < s * x' := mul_pos hs_pos (by linarith [hx'_ge_d, hd])
      linarith [hy'_ge_q, hsq, hsx, hnt_le_q]
    have hlow1 : s * |(-y') - tv| ≤ |x' - tv| := by
      rw [abs_of_neg hyp, abs_of_pos hxp]
      by_cases ht0 : 0 ≤ tv
      · have h1 : s * tv ≤ 1 * tv := mul_le_mul_of_nonneg_right (le_of_lt hs_lt1) ht0
        have h2 : (1 + s) * tv ≤ (1 + s) * p := mul_le_mul_of_nonneg_left ht_le_p (by linarith)
        linarith [hx'_ge_p, h1, h2]
      · push Not at ht0
        have hstv : s * tv < 0 := mul_neg_of_pos_of_neg hs_pos ht0
        have hsp : 0 ≤ s * p := mul_nonneg (le_of_lt hs_pos) (by linarith)
        linarith [hx'_ge_p, hstv, hsp, hp, hd, ht0]
    have hlow2 : s * |x' - tv| ≤ |(-y') - tv| := by
      rw [abs_of_neg hyp, abs_of_pos hxp]
      by_cases ht0 : 0 ≤ tv
      · have h1 : 0 ≤ s * tv := mul_nonneg (le_of_lt hs_pos) ht0
        have hsq : 0 ≤ s * q := mul_nonneg (le_of_lt hs_pos) (by linarith)
        linarith [hy'_ge_q, h1, hsq, hq, hd, ht0]
      · push Not at ht0
        have h1 : (1 + s) * (-tv) ≤ (1 + s) * q := mul_le_mul_of_nonneg_left hnt_le_q (by linarith)
        linarith [hy'_ge_q, h1]
    exact ti_near_fail hη1_pos hs_def hs_pos hα_pos hα_le1 hα_sq hδ1_def hδ0_le_half hi_near
      (by linarith [hx'_ge_d, hd]) (by linarith [hx'hi, hxmax])
      (by linarith [hy'_ge_d, hd]) (by linarith [hy'hi, hymax])
      hlow1 (by rw [le_div_iff₀ hs_pos]; linarith) hi_sep
  refine ⟨hnot_in_box, ?_⟩
  by_cases hpos_t : 0 ≤ tv
  · have hti_gt_p : p < tv := by
      by_contra hle; push Not at hle; exact hnot_in_box ⟨hle, by linarith⟩
    have hti_ub : tv ≤ (x' + s * y') / (1 - s) := by
      by_contra hgt; push Not at hgt
      have htx : x' < tv := by
        have : x' ≤ (x' + s * y') / (1 - s) := by
          rw [le_div_iff₀ (by linarith)]
          linarith [mul_nonneg (le_of_lt hs_pos) (by linarith [hy'_ge_d, hd] : 0 ≤ y'),
                    mul_nonneg (le_of_lt hs_pos) (by linarith [hx'_ge_d, hd] : 0 ≤ x')]
        linarith
      have h1 : s * (tv + y') < tv - x' := by
        have := (div_lt_iff₀ (by linarith : 0 < 1 - s)).mp hgt; linarith
      have h2 : s * (tv - x') ≤ tv + y' := by
        have ha : s * (tv - x') ≤ tv - x' := by
          have := mul_le_mul_of_nonneg_right (le_of_lt hs_lt1) (by linarith : 0 ≤ tv - x')
          linarith
        linarith [ha, hx'_ge_d, hy'_ge_d, hd]
      exact ti_near_fail hη1_pos hs_def hs_pos hα_pos hα_le1 hα_sq hδ1_def hδ0_le_half hi_near
        (by linarith [hx'_ge_d, hd]) (by linarith [hx'hi, hxmax])
        (by linarith [hy'_ge_d, hd]) (by linarith [hy'hi, hymax])
        (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith)
        (by rw [le_div_iff₀ hs_pos, abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith)
        hi_sep
    left
    refine ⟨hti_gt_p, ?_⟩
    have hxy_ub : (x' + s * y') / (1 - s) ≤ (1 + γ) * ((x0 + s * y0) / (1 - s)) := by
      have hnum : x' + s * y' ≤ (1 + γ) * (x0 + s * y0) := by
        linarith [hx'hi, mul_le_mul_of_nonneg_left hy'hi (le_of_lt hs_pos)]
      calc (x' + s * y') / (1 - s) ≤ ((1 + γ) * (x0 + s * y0)) / (1 - s) :=
            div_le_div_of_nonneg_right hnum (by linarith)
      _ = (1 + γ) * ((x0 + s * y0) / (1 - s)) := by ring
    have heq1 : q + (x0 + s * y0) / (1 - s) =
        ((1 + s * s') / ((1 - s) * (1 - s'))) * (p + q) := by
      rw [hx0_def, hy0_def]
      field_simp [show 1 - s ≠ 0 by linarith, show 1 - s' ≠ 0 by linarith]; ring
    have hqγ : 0 ≤ γ * q := mul_nonneg (le_of_lt hγ_pos) (by linarith)
    rw [hG_def, mul_assoc, ← heq1]
    linarith [hti_ub, hxy_ub, hqγ]
  · push Not at hpos_t
    have hnti_gt_q : q < -tv := by
      by_contra hle; push Not at hle; exact hnot_in_box ⟨by linarith, hle⟩
    have hnti_ub : -tv ≤ (s * x' + y') / (1 - s) := by
      by_contra hgt; push Not at hgt
      have hty : y' < -tv := by
        have : y' ≤ (s * x' + y') / (1 - s) := by
          rw [le_div_iff₀ (by linarith)]
          linarith [mul_nonneg (le_of_lt hs_pos) (by linarith [hy'_ge_d, hd] : 0 ≤ y'),
                    mul_nonneg (le_of_lt hs_pos) (by linarith [hx'_ge_d, hd] : 0 ≤ x')]
        linarith
      have h1 : s * (x' - tv) < -tv - y' := by
        have := (div_lt_iff₀ (by linarith : 0 < 1 - s)).mp hgt; linarith
      have h2 : s * (-tv - y') ≤ x' - tv := by
        have ha : s * (-tv - y') ≤ -tv - y' := by
          have := mul_le_mul_of_nonneg_right (le_of_lt hs_lt1) (by linarith : 0 ≤ -tv - y')
          linarith
        linarith [ha, hx'_ge_d, hy'_ge_d, hd]
      exact ti_near_fail hη1_pos hs_def hs_pos hα_pos hα_le1 hα_sq hδ1_def hδ0_le_half hi_near
        (by linarith [hx'_ge_d, hd]) (by linarith [hx'hi, hxmax])
        (by linarith [hy'_ge_d, hd]) (by linarith [hy'hi, hymax])
        (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
        (by rw [le_div_iff₀ hs_pos, abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
        hi_sep
    right
    refine ⟨hnti_gt_q, ?_⟩
    have hxy_ub : (s * x' + y') / (1 - s) ≤ (1 + γ) * ((s * x0 + y0) / (1 - s)) := by
      have hnum : s * x' + y' ≤ (1 + γ) * (s * x0 + y0) := by
        linarith [hy'hi, mul_le_mul_of_nonneg_left hx'hi (le_of_lt hs_pos)]
      calc (s * x' + y') / (1 - s) ≤ ((1 + γ) * (s * x0 + y0)) / (1 - s) :=
            div_le_div_of_nonneg_right hnum (by linarith)
      _ = (1 + γ) * ((s * x0 + y0) / (1 - s)) := by ring
    have heq1 : p + (s * x0 + y0) / (1 - s) =
        ((1 + s * s') / ((1 - s) * (1 - s'))) * (p + q) := by
      rw [hx0_def, hy0_def]
      field_simp [show 1 - s ≠ 0 by linarith, show 1 - s' ≠ 0 by linarith]; ring
    have hpγ : 0 ≤ γ * p := mul_nonneg (le_of_lt hγ_pos) (by linarith)
    rw [hG_def, mul_assoc, ← heq1]
    linarith [hnti_ub, hxy_ub, hpγ]

private lemma ti_lower_bound {η1 s s' γ α δ1 δ0 G d : ℝ} {m : ℕ} {t : Fin m → ℝ}
    (hη1_pos : 0 < η1)
    (hs_def : s = Real.sqrt (1 + η1) / Real.sqrt 2)
    (hs_pos : 0 < s) (hs_lt_s' : s < s') (hs'_lt1 : s' < 1)
    (hγ_pos : 0 < γ) (hγ_def : γ = (s' - s) / 2)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) (hα_sq : α ^ 2 ≤ 2 * η1)
    (hδ1_def : δ1 = α / 2) (hδ0_pos : 0 < δ0)
    (hδ0_le_half : δ0 ≤ δ1 / 2) (hδ0_le_sq : δ0 ≤ δ1 ^ 2 / 400)
    (hG_def : G = (1 + γ) * ((1 + s * s') / ((1 - s) * (1 - s'))))
    (hd : 0 < d) (hd_lt_δ0 : d < δ0)
    (ht_bd : ∀ i, |t i| ≤ 1)
    (hsep : ∀ cp cm : ℝ,
      (|cp| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, cp = (j : ℝ) / 2 ^ l) →
      (|cm| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, cm = (j : ℝ) / 2 ^ l) →
      d ≤ cp → d ≤ -cm →
      ∃ i, tiF |cp - t i| < tiF |cm - t i| / 2 ∨ tiF |cm - t i| < tiF |cp - t i| / 2) :
    δ0 * (1 - s') / (2 * (1 + γ)) ≤ G ^ m * d := by
  have hs_lt1 : s < 1 := lt_trans hs_lt_s' hs'_lt1
  have hG_gt1 : 1 < G := by
    rw [hG_def]
    have h1 : 1 < (1 + s * s') / ((1 - s) * (1 - s')) := by
      rw [one_lt_div (mul_pos (by linarith) (by linarith))]; nlinarith
    nlinarith
  have hδ1_pos : 0 < δ1 := by linarith
  have hδ1_le : δ1 ≤ 1 / 2 := by linarith
  have hinv_aux : ∀ r : ℕ, ∀ (S : Finset (Fin m)) (p q : ℝ),
      m - S.card = r → d ≤ p → d ≤ q →
      (∀ i ∈ S, t i ≤ p ∧ -t i ≤ q) →
      δ0 * (1 - s') / (1 + γ) ≤ G ^ r * (p + q) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro S p q hr hp hq hIn
      by_cases hdone : δ0 * (1 - s') / (1 + γ) ≤ p + q
      · calc δ0 * (1 - s') / (1 + γ) ≤ p + q := hdone
        _ ≤ G ^ r * (p + q) := by
            have : 1 ≤ G ^ r := one_le_pow₀ (le_of_lt hG_gt1); nlinarith
      push Not at hdone
      have hpq_lt : (1 + γ) * (p + q) / (1 - s') < δ0 := by
        rw [div_lt_iff₀ (by linarith)]
        have := (lt_div_iff₀ (by linarith : 0 < 1 + γ)).mp hdone; linarith
      set x0 : ℝ := (p + s' * q) / (1 - s')
      set y0 : ℝ := (q + s' * p) / (1 - s')
      have hx0_pos : 0 < x0 := div_pos (by nlinarith) (by linarith)
      have hy0_pos : 0 < y0 := div_pos (by nlinarith) (by linarith)
      have hxmax : (1 + γ) * x0 ≤ δ0 := by
        have hle1 : x0 ≤ (p + q) / (1 - s') := div_le_div_of_nonneg_right (by nlinarith) (by linarith)
        have hle2 := mul_le_mul_of_nonneg_left hle1 (by linarith : 0 ≤ 1 + γ)
        have heq : (1 + γ) * ((p + q) / (1 - s')) = (1 + γ) * (p + q) / (1 - s') := by ring
        linarith [hle2, heq, hpq_lt]
      have hymax : (1 + γ) * y0 ≤ δ0 := by
        have hle1 : y0 ≤ (p + q) / (1 - s') :=
          div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right (le_of_lt hs'_lt1) (by linarith : 0 ≤ p)]) (by linarith)
        have hle2 := mul_le_mul_of_nonneg_left hle1 (by linarith : 0 ≤ 1 + γ)
        have heq : (1 + γ) * ((p + q) / (1 - s')) = (1 + γ) * (p + q) / (1 - s') := by ring
        linarith [hle2, heq, hpq_lt]
      obtain ⟨x', hx'dy, hx'lo, hx'hi⟩ :=
        exists_dyadic_Icc (a := x0) (b := (1 + γ) * x0) (le_of_lt hx0_pos)
          (lt_mul_of_one_lt_left hx0_pos (by linarith)) (by linarith [hxmax, hδ0_le_half, hα_le1, hδ1_def])
      obtain ⟨y', hy'dy, hy'lo, hy'hi⟩ :=
        exists_dyadic_Icc (a := y0) (b := (1 + γ) * y0) (le_of_lt hy0_pos)
          (lt_mul_of_one_lt_left hy0_pos (by linarith)) (by linarith [hymax, hδ0_le_half, hα_le1, hδ1_def])
      have hcm_dy : |-y'| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, -y' = (j : ℝ) / 2 ^ l := by
        obtain ⟨hb, j, l, hjl⟩ := hy'dy
        exact ⟨by rwa [abs_neg], -j, l, by rw [Int.cast_neg, neg_div, ← hjl]⟩
      have ⟨hx'_ge_p, hy'_ge_q⟩ := ti_corner_step (by linarith : 0 < p) (by linarith : 0 < q)
        hs_pos hs_lt_s' hs'_lt1 hγ_pos hγ_def hx'lo hx'hi hy'lo hy'hi
      have hx'_ge_d : d ≤ x' := by
        have hsp : 0 ≤ s * p := mul_nonneg (le_of_lt hs_pos) (by linarith)
        have hsy : 0 ≤ s * y' := mul_nonneg (le_of_lt hs_pos) (by linarith [hy0_pos, hy'lo])
        linarith [hx'_ge_p, hsp, hsy, hp]
      have hy'_ge_d : d ≤ y' := by
        have hsq : 0 ≤ s * q := mul_nonneg (le_of_lt hs_pos) (by linarith)
        have hsx : 0 ≤ s * x' := mul_nonneg (le_of_lt hs_pos) (by linarith [hx0_pos, hx'lo])
        linarith [hy'_ge_q, hsq, hsx, hq]
      obtain ⟨i, hi_sep⟩ := hsep x' (-y') hx'dy hcm_dy hx'_ge_d (by linarith [hy'_ge_d])
      obtain ⟨hnot_in_box, hstep⟩ := ti_single_step hη1_pos hs_def hs_pos hs_lt_s' hs'_lt1
        hγ_pos hγ_def hα_pos hα_le1 hα_sq hδ1_def hδ0_pos hδ0_le_half hδ0_le_sq hG_def
        hd hp hq rfl rfl hxmax hymax hx'lo hx'hi hy'lo hy'hi (ht_bd i) hi_sep
      have hi_out : i ∉ S := fun hiS => hnot_in_box (hIn i hiS)
      have hr_pos : 0 < r := by
        have hlt_card : S.card < m := by
          have := Finset.card_lt_card (show S ⊂ Finset.univ from
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
              hi_out (heq ▸ Finset.mem_univ i)⟩)
          simpa using this
        omega
      rcases hstep with ⟨hgt, hsum⟩ | ⟨hgt, hsum⟩
      · let S' : Finset (Fin m) := insert i S
        have hcard_lt : m - S'.card < r := by rw [Finset.card_insert_of_notMem hi_out]; omega
        have hcard_le : m - S'.card ≤ r - 1 := by omega
        have hrec := ih (m - S'.card) hcard_lt S' (t i) q rfl (by linarith) hq
          (fun j hj => by
            rcases Finset.mem_insert.mp hj with rfl | hjS
            · exact ⟨le_rfl, by linarith⟩
            · exact ⟨by linarith [(hIn j hjS).1], (hIn j hjS).2⟩)
        calc δ0 * (1 - s') / (1 + γ) ≤ G ^ (m - S'.card) * (t i + q) := hrec
        _ ≤ G ^ (r - 1) * (t i + q) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hG_gt1) hcard_le) (by linarith)
        _ ≤ G ^ (r - 1) * (G * (p + q)) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = G ^ ((r - 1) + 1) * (p + q) := by rw [pow_succ]; ring
        _ = G ^ r * (p + q) := by rw [Nat.sub_add_cancel hr_pos]
      · let S' : Finset (Fin m) := insert i S
        have hcard_lt : m - S'.card < r := by rw [Finset.card_insert_of_notMem hi_out]; omega
        have hcard_le : m - S'.card ≤ r - 1 := by omega
        have hrec := ih (m - S'.card) hcard_lt S' p (-t i) rfl hp (by linarith)
          (fun j hj => by
            rcases Finset.mem_insert.mp hj with rfl | hjS
            · exact ⟨by linarith, le_rfl⟩
            · exact ⟨(hIn j hjS).1, by linarith [(hIn j hjS).2]⟩)
        calc δ0 * (1 - s') / (1 + γ) ≤ G ^ (m - S'.card) * (p + (-t i)) := hrec
        _ ≤ G ^ (r - 1) * (p + (-t i)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hG_gt1) hcard_le) (by linarith)
        _ ≤ G ^ (r - 1) * (G * (p + q)) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = G ^ ((r - 1) + 1) * (p + q) := by rw [pow_succ]; ring
        _ = G ^ r * (p + q) := by rw [Nat.sub_add_cancel hr_pos]
  let S0 : Finset (Fin m) := Finset.univ.filter (fun j => t j ≤ d ∧ -t j ≤ d)
  have hres := hinv_aux (m - S0.card) S0 d d rfl le_rfl le_rfl
    (fun j hj => (Finset.mem_filter.mp hj).2)
  have hres2 : δ0 * (1 - s') / (1 + γ) ≤ G ^ m * (d + d) :=
    le_trans hres (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_of_lt hG_gt1) (Nat.sub_le m S0.card)) (by linarith))
  have heq : δ0 * (1 - s') / (2 * (1 + γ)) = (δ0 * (1 - s') / (1 + γ)) / 2 := by
    rw [show (2 : ℝ) * (1 + γ) = (1 + γ) * 2 by ring, div_mul_eq_div_div]
  linarith [hres2, heq]

theorem Conjectures.TriangleLogSaving.Ti03 : (open scoped Classical in
let dy := fun t : ℝ => |t| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, t = (j:ℝ)/2^l
let J := fun c t : ℝ =>
 let r := (c-t)/2
 ((1+r)*Real.log (1+r)+(1-r)*Real.log (1-r))/2
let ok := fun (d : ℝ) (m : ℕ) =>
 ∃ t : Fin m → ℝ, (∀ i, dy (t i)) ∧ ∃ ans : (Fin m → ℝ) → Bool,
  ∀ c : ℝ, dy c → d ≤ |c| → ∀ h : Fin m → ℝ,
   (∀ i, J c (t i)/2 ≤ h i ∧ h i ≤ J c (t i)) →
   (ans h = true ↔ 0 < c)
∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
 ∀ d : ℝ, 0 < d → d < δ →
 ∃ m : ℕ, ok d m ∧ (∀ k : ℕ, ok d k → m ≤ k) ∧
 |(m:ℝ)/Real.log (1/d) - 1/Real.log (3*(3+2*Real.sqrt 2))| ≤ ε) := by
  classical
  dsimp only
  intro ε hε
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by nlinarith
  have hs2_lt2 : Real.sqrt 2 < 2 := by nlinarith
  set M : ℝ := 3 * (3 + 2 * Real.sqrt 2) with hM_def
  have hM_gt1 : 1 < M := by linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM_gt1
  have hJ_eq : ∀ c t : ℝ,
      (((1 + (c - t) / 2) * Real.log (1 + (c - t) / 2) +
        (1 - (c - t) / 2) * Real.log (1 - (c - t) / 2)) / 2) = tiF |c - t| := by
    intro c t; rw [tiF_abs]; rfl
  -- Upper bound parameters
  set a0 : ℝ := (2 - Real.sqrt 2) / 3 with ha0_def
  set b0 : ℝ := 2 + Real.sqrt 2 with hb0_def
  have ha0_pos : 0 < a0 := by linarith
  have hb0_pos : 0 < b0 := by linarith
  have hratio_eq : b0 / a0 = M := by
    rw [ha0_def, hb0_def, hM_def]
    field_simp [show (2 - Real.sqrt 2) ≠ 0 by linarith]
    nlinarith [hs2_sq]
  have hM0_ex : ∃ M0 : ℝ, 1 < M0 ∧ M0 < M ∧ 1 / Real.log M0 < 1 / Real.log M + ε / 2 := by
    have hc : ContinuousAt (fun x : ℝ => 1 / Real.log x) M :=
      continuousAt_const.div (Real.continuousAt_log (ne_of_gt (by linarith))) (ne_of_gt hlogM_pos)
    have h1 : ∀ᶠ x : ℝ in nhdsWithin M (Set.Iio M), 1 < x :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hM_gt1)
    have h2 : ∀ᶠ x : ℝ in nhdsWithin M (Set.Iio M), x < M := eventually_mem_nhdsWithin
    have h3 : ∀ᶠ x : ℝ in nhdsWithin M (Set.Iio M), 1 / Real.log x < 1 / Real.log M + ε / 2 :=
      hc.continuousWithinAt.eventually (Iio_mem_nhds (by linarith))
    have : (nhdsWithin M (Set.Iio M)).NeBot := nhdsWithin_Iio_neBot le_rfl
    obtain ⟨M0, ⟨hM01, hM02⟩, hM03⟩ := ((h1.and h2).and h3).exists
    exact ⟨M0, hM01, hM02, hM03⟩
  obtain ⟨M0, hM0_gt1, hM0_ltM, hM0_rate⟩ := hM0_ex
  have hlogM0_pos : 0 < Real.log M0 := Real.log_pos hM0_gt1
  set a1 : ℝ := (a0 + b0 / M0) / 2 with ha1_def
  have ha0_lt_M0 : a0 * M0 < b0 := by
    have := mul_lt_mul_of_pos_right hM0_ltM ha0_pos
    rw [← hratio_eq, div_mul_cancel₀ _ (ne_of_gt ha0_pos)] at this; linarith
  have ha0_lt_a1 : a0 < a1 := by
    have : a0 < b0 / M0 := by rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  set b1 : ℝ := M0 * a1 with hb1_def
  have hb1_lt_b0 : b1 < b0 := by
    rw [hb1_def, ha1_def]
    have : M0 * ((a0 + b0 / M0) / 2) = (M0 * a0 + b0) / 2 := by
      field_simp [show M0 ≠ 0 by linarith]
    linarith
  have ha1_pos : 0 < a1 := by linarith
  have ha1_lt_b1 : a1 < b1 := by rw [hb1_def]; nlinarith
  set γu : ℝ := min (1 / 2) (min ((a1 - a0) / (2 * a0)) ((b0 - b1) / (2 * b0))) with hγu_def
  have hγu_pos : 0 < γu :=
    lt_min (by norm_num) (lt_min (div_pos (by linarith) (by positivity))
      (div_pos (by linarith) (by positivity)))
  have hγu_le1 : γu ≤ 1 / 2 := min_le_left _ _
  have hγu_b : b1 < b0 * (1 - γu) := by
    have hle : γu ≤ (b0 - b1) / (2 * b0) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul : γu * (2 * b0) ≤ b0 - b1 := (le_div_iff₀ (by positivity)).mp hle
    linarith
  obtain ⟨η1, s, s', γ, hη1_pos, hs_def, hs_lt_s', hs'_lt1, hγ_pos, hγ_def, hrate_lo⟩ :=
    ti_low_params_ex ε hε
  have hs_pos : 0 < s := by
    rw [hs_def]; exact div_pos (Real.sqrt_pos.mpr (by linarith)) hs2_pos
  set G : ℝ := (1 + γ) * ((1 + s * s') / ((1 - s) * (1 - s'))) with hG_def
  have hG_gt1 : 1 < G := by
    rw [hG_def]
    have h1 : 1 < (1 + s * s') / ((1 - s) * (1 - s')) := by
      rw [one_lt_div (mul_pos (by linarith) (by linarith))]; nlinarith
    nlinarith
  have hlogG_pos : 0 < Real.log G := Real.log_pos hG_gt1
  set α : ℝ := min 1 (Real.sqrt (2 * η1)) with hα_def
  have hα_pos : 0 < α := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_sq : α ^ 2 ≤ 2 * η1 := by
    have := min_le_right (1 : ℝ) (Real.sqrt (2 * η1))
    calc α ^ 2 ≤ (Real.sqrt (2 * η1)) ^ 2 := pow_le_pow_left₀ (le_of_lt hα_pos) this 2
    _ = 2 * η1 := Real.sq_sqrt (by positivity)
  set δ1 : ℝ := α / 2 with hδ1_def
  set δ0 : ℝ := min (δ1 / 2) (δ1 ^ 2 / 400) with hδ0_def
  have hδ0_pos : 0 < δ0 := lt_min (by positivity) (by positivity)
  have hδ0_lt1 : δ0 < 1 := by
    have := min_le_left (δ1 / 2) (δ1 ^ 2 / 400); linarith
  set C_lo : ℝ := δ0 * (1 - s') / (2 * (1 + γ)) with hClo_def
  have hClo_pos : 0 < C_lo := by positivity
  have hClo_lt1 : C_lo < 1 := by
    rw [hClo_def, div_lt_one (by linarith)]
    have h1 : δ0 * (1 - s') ≤ δ0 * 1 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ0_pos)
    linarith [hδ0_lt1, hγ_pos, h1]
  have hneglogClo_pos : 0 < -Real.log C_lo := by linarith [Real.log_neg hClo_pos hClo_lt1]
  set δ : ℝ := min δ0 (min (Real.exp (-(4 / ε))) (Real.exp (-(2 * (-Real.log C_lo) / (ε * Real.log G)))))
  have hδ_pos : 0 < δ := lt_min hδ0_pos (lt_min (Real.exp_pos _) (Real.exp_pos _))
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) hδ0_lt1
  refine ⟨δ, hδ_pos, hδ_lt1, ?_⟩
  intro d hd hdδ
  have hd_lt_δ0 : d < δ0 := lt_of_lt_of_le hdδ (min_le_left _ _)
  have hd_lt_1 : d < 1 := lt_trans hd_lt_δ0 hδ0_lt1
  have hlogd_pos : 0 < Real.log (1 / d) := Real.log_pos (by rw [one_lt_div hd]; exact hd_lt_1)
  have hlogd_ge_up : 4 / ε ≤ Real.log (1 / d) := by
    have hle : d < Real.exp (-(4 / ε)) := lt_of_lt_of_le hdδ ((min_le_right _ _).trans (min_le_left _ _))
    have hexp : Real.exp (4 / ε) < 1 / d := by
      rw [lt_div_iff₀ hd]
      calc Real.exp (4 / ε) * d < Real.exp (4 / ε) * Real.exp (-(4 / ε)) :=
            mul_lt_mul_of_pos_left hle (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp
    have := Real.log_le_log (Real.exp_pos _) (le_of_lt hexp); rwa [Real.log_exp] at this
  have hlogd_ge_lo : 2 * (-Real.log C_lo) / (ε * Real.log G) ≤ Real.log (1 / d) := by
    have hle : d < Real.exp (-(2 * (-Real.log C_lo) / (ε * Real.log G))) :=
      lt_of_lt_of_le hdδ ((min_le_right _ _).trans (min_le_right _ _))
    have hexp : Real.exp (2 * (-Real.log C_lo) / (ε * Real.log G)) < 1 / d := by
      rw [lt_div_iff₀ hd]
      calc Real.exp (2 * (-Real.log C_lo) / (ε * Real.log G)) * d
          < Real.exp (2 * (-Real.log C_lo) / (ε * Real.log G)) *
            Real.exp (-(2 * (-Real.log C_lo) / (ε * Real.log G))) :=
            mul_lt_mul_of_pos_left hle (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp
    have := Real.log_le_log (Real.exp_pos _) (le_of_lt hexp); rwa [Real.log_exp] at this
  let K : ℕ := ⌈Real.log (1 / d) / Real.log M0⌉₊
  obtain ⟨t_up, ht_up_dy, ht_up_sep⟩ :=
    ti_upper_witness hM0_gt1 ha0_pos hb0_pos ha1_pos ha0_lt_a1 hb1_def hγu_pos hγu_le1 hγu_b
      ha0_def hb0_def hd hd_lt_1
  have hok_up : ∃ t : Fin (K + 1) → ℝ,
      (∀ i, |t i| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, t i = (j : ℝ) / 2 ^ l) ∧
      ∃ ans : (Fin (K + 1) → ℝ) → Bool,
        ∀ c : ℝ, (|c| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, c = (j : ℝ) / 2 ^ l) → d ≤ |c| →
        ∀ h : Fin (K + 1) → ℝ,
          (∀ i, (((1 + (c - t i) / 2) * Real.log (1 + (c - t i) / 2) +
            (1 - (c - t i) / 2) * Real.log (1 - (c - t i) / 2)) / 2) / 2 ≤ h i ∧
            h i ≤ (((1 + (c - t i) / 2) * Real.log (1 + (c - t i) / 2) +
            (1 - (c - t i) / 2) * Real.log (1 - (c - t i) / 2)) / 2)) →
          (ans h = true ↔ 0 < c) := by
    let ans : (Fin (K + 1) → ℝ) → Bool := fun h =>
      decide (∃ cp : ℝ, (|cp| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, cp = (j : ℝ) / 2 ^ l) ∧ d ≤ cp ∧
        ∀ i, tiF |cp - t_up i| / 2 ≤ h i ∧ h i ≤ tiF |cp - t_up i|)
    refine ⟨t_up, ht_up_dy, ans, ?_⟩
    intro c hc hcd h hh
    simp only [ans, decide_eq_true_eq]
    constructor
    · rintro ⟨cp, hcp_dy, hcp_d, hcp_h⟩
      by_contra hneg
      have hcm_d : c ≤ -d := by
        rw [abs_of_nonpos (le_of_not_gt hneg)] at hcd; linarith
      obtain ⟨i, hi⟩ := ht_up_sep cp c hcp_d (abs_le.mp hcp_dy.1).2 (abs_le.mp hc.1).1 hcm_d
      have hhi := hh i; rw [hJ_eq] at hhi
      have hcpi := hcp_h i
      rcases hi with h1 | h2 <;> linarith
    · intro hpos
      refine ⟨c, hc, by rwa [abs_of_pos hpos] at hcd, fun i => by simpa [hJ_eq] using hh i⟩
  let okP : ℕ → Prop := fun m =>
    ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, t i = (j : ℝ) / 2 ^ l) ∧
      ∃ ans : (Fin m → ℝ) → Bool,
        ∀ c : ℝ, (|c| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, c = (j : ℝ) / 2 ^ l) → d ≤ |c| →
        ∀ h : Fin m → ℝ,
          (∀ i, (((1 + (c - t i) / 2) * Real.log (1 + (c - t i) / 2) +
            (1 - (c - t i) / 2) * Real.log (1 - (c - t i) / 2)) / 2) / 2 ≤ h i ∧
            h i ≤ (((1 + (c - t i) / 2) * Real.log (1 + (c - t i) / 2) +
            (1 - (c - t i) / 2) * Real.log (1 - (c - t i) / 2)) / 2)) →
          (ans h = true ↔ 0 < c)
  have hex_m : ∃ m : ℕ, okP m := ⟨K + 1, hok_up⟩
  let m : ℕ := Nat.find hex_m
  have hm_ok : okP m := Nat.find_spec hex_m
  refine ⟨m, hm_ok, fun k hk => Nat.find_min' hex_m hk, ?_⟩
  have hm_le_up : (m : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.find_min' hex_m hok_up)
  have hup_bound : (m : ℝ) / Real.log (1 / d) ≤ 1 / Real.log M + ε := by
    have hK_le : (K : ℝ) < Real.log (1 / d) / Real.log M0 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (le_of_lt hlogd_pos) (le_of_lt hlogM0_pos))
    have hm_cast : (m : ℝ) ≤ Real.log (1 / d) / Real.log M0 + 2 := by
      have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := Nat.cast_succ K
      linarith [hm_le_up, hK_le, hcast]
    have h1 : (m : ℝ) / Real.log (1 / d) ≤ 1 / Real.log M0 + 2 / Real.log (1 / d) := by
      have hdiv_eq : Real.log (1 / d) / Real.log M0 / Real.log (1 / d) = 1 / Real.log M0 := by
        rw [div_right_comm, div_self (ne_of_gt hlogd_pos)]
      have hstep := div_le_div_of_nonneg_right hm_cast (le_of_lt hlogd_pos)
      rw [add_div, hdiv_eq] at hstep
      exact hstep
    have h2 : 2 / Real.log (1 / d) ≤ ε / 2 := by
      rw [div_le_iff₀ hlogd_pos]
      have hmul : 4 ≤ Real.log (1 / d) * ε := (div_le_iff₀ hε).mp hlogd_ge_up
      linarith [hmul]
    linarith [h1, h2, hM0_rate]
  have hlo_bound : 1 / Real.log M - ε ≤ (m : ℝ) / Real.log (1 / d) := by
    obtain ⟨t, ht_dy, ans, hans⟩ := hm_ok
    have hsep : ∀ cp cm : ℝ,
        (|cp| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, cp = (j : ℝ) / 2 ^ l) →
        (|cm| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, cm = (j : ℝ) / 2 ^ l) →
        d ≤ cp → d ≤ -cm →
        ∃ i, tiF |cp - t i| < tiF |cm - t i| / 2 ∨ tiF |cm - t i| < tiF |cp - t i| / 2 := by
      intro cp cm hcp_dy hcm_dy hcp_d hcm_d
      by_contra hno; push Not at hno
      let h : Fin m → ℝ := fun i => min (tiF |cp - t i|) (tiF |cm - t i|)
      have hh_cp : ∀ i, tiF |cp - t i| / 2 ≤ h i ∧ h i ≤ tiF |cp - t i| := fun i => by
        refine ⟨le_min ?_ (hno i).2, min_le_left _ _⟩
        have hnn : 0 ≤ tiF |cp - t i| := tiF_nonneg ⟨abs_nonneg _, by
          have hab := abs_sub cp (t i); linarith [hcp_dy.1, (ht_dy i).1, hab]⟩
        linarith [hnn]
      have hh_cm : ∀ i, tiF |cm - t i| / 2 ≤ h i ∧ h i ≤ tiF |cm - t i| := fun i => by
        refine ⟨le_min (hno i).1 ?_, min_le_right _ _⟩
        have hnn : 0 ≤ tiF |cm - t i| := tiF_nonneg ⟨abs_nonneg _, by
          have hab := abs_sub cm (t i); linarith [hcm_dy.1, (ht_dy i).1, hab]⟩
        linarith [hnn]
      have h1 : ans h = true ↔ 0 < cp :=
        hans cp hcp_dy (by rwa [abs_of_pos (by linarith)]) h (fun i => by simpa [hJ_eq] using hh_cp i)
      have h2 : ans h = true ↔ 0 < cm :=
        hans cm hcm_dy (by rw [abs_of_neg (by linarith)]; linarith) h (fun i => by simpa [hJ_eq] using hh_cm i)
      linarith [(h1.symm.trans h2).mp (by linarith)]
    have hG_pow : C_lo ≤ G ^ m * d :=
      ti_lower_bound hη1_pos hs_def hs_pos hs_lt_s' hs'_lt1 hγ_pos hγ_def hα_pos hα_le1 hα_sq
        hδ1_def hδ0_pos (min_le_left _ _) (min_le_right _ _) hG_def hd hd_lt_δ0
        (fun i => (ht_dy i).1) hsep
    have hlog_G : Real.log (C_lo / d) ≤ (m : ℝ) * Real.log G := by
      have := Real.log_le_log (by positivity) ((div_le_iff₀ hd).mpr hG_pow)
      rwa [Real.log_pow] at this
    have hlog_split : Real.log (C_lo / d) = Real.log (1 / d) + Real.log C_lo := by
      rw [show C_lo / d = (1 / d) * C_lo by ring, Real.log_mul (by positivity) (ne_of_gt hClo_pos)]
    have hm_ge : (Real.log (1 / d) + Real.log C_lo) / Real.log G ≤ (m : ℝ) := by
      rw [div_le_iff₀ hlogG_pos]; linarith
    have hratio_ge : 1 / Real.log G + Real.log C_lo / (Real.log (1 / d) * Real.log G) ≤
        (m : ℝ) / Real.log (1 / d) := by
      calc 1 / Real.log G + Real.log C_lo / (Real.log (1 / d) * Real.log G)
          = (Real.log (1 / d) + Real.log C_lo) / Real.log G / Real.log (1 / d) := by
            field_simp [ne_of_gt hlogd_pos, ne_of_gt hlogG_pos]
      _ ≤ (m : ℝ) / Real.log (1 / d) := div_le_div_of_nonneg_right hm_ge (le_of_lt hlogd_pos)
    have hneg_C : -Real.log C_lo / (Real.log (1 / d) * Real.log G) ≤ ε / 2 := by
      rw [div_le_iff₀ (mul_pos hlogd_pos hlogG_pos)]
      have := (div_le_iff₀ (mul_pos hε hlogG_pos)).mp hlogd_ge_lo; linarith
    have hsign_eq : Real.log C_lo / (Real.log (1 / d) * Real.log G) =
        -(-Real.log C_lo / (Real.log (1 / d) * Real.log G)) := by ring
    linarith [hrate_lo, hratio_ge, hneg_C, hsign_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩
