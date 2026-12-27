import Conjectures.Cuts.Refute00d052e310529964f4462881.Slow.Scale

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Slow

variable {T x y : ℝ}

theorem phaseD_diff (h : 1 ≤ T) (hx : 0 ≤ x) (hu : |y-x| ≤ rad T x / 20) :
    |phaseD T y-phaseD T x| * rad T x ^ 14 ≤ 120 * |y-x| := by
  have hr := rad_pos h x
  have hs := rad_pos h y
  rcases le_total |x| (4*T/3) with hg|hg
  · obtain ⟨h1,h2⟩ := plateau_both h hu hg
    rw [phaseD_flat h h1, phaseD_flat h h2, sub_self, abs_zero, zero_mul]
    positivity
  have hy := close_right h hx hu hg
  have hz : max (rad T x) (rad T y) ≤ 2*rad T y :=
    max_le (close_rad h hu) (by linarith)
  have hb := pow_step hr.le hs.le (close_rad h hu) (by linarith : rad T y ≤ 2*rad T y) 6
  norm_num at hb
  have hd : dist T y * |rad T y^7-rad T x^7| / rad T y^7 ≤ 448 * |rad T y-rad T x| := by
    rw [div_le_iff₀ (pow_pos hs _)]
    refine (mul_le_mul (dist_le h y) hb (abs_nonneg _) hs.le).trans ?_
    exact le_of_eq (by ring)
  have he : (phaseD T y-phaseD T x) * rad T x ^ 14 = rad T x^7/4 *
      ((rad T x-rad T y) + dist T y*(rad T y^7-rad T x^7)/rad T y^7) := by
    rw [phaseD_posarg h hx, phaseD_posarg h hy]
    unfold dist
    field_simp
    ring
  rw [← abs_of_pos (pow_pos hr 14), ← abs_mul, he, abs_mul,
    abs_of_pos (by positivity : 0 < rad T x^7/4)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [abs_div, abs_mul, abs_of_nonneg (dist_nn h y), abs_of_pos (pow_pos hs 7), abs_sub_comm]
  have he' := mul_le_mul_of_nonneg_left hd (pow_pos hr 7).le
  linarith [dist_rad_left h x y, abs_nonneg (y-x)]

theorem slot_diff (h : 1 ≤ T) (x y : ℝ) :
    |y/rad T y^8 - x/rad T x^8| * rad T x ^ 8 ≤ 2*|y-x| := by
  have hr := rad_pos h x
  have hs := rad_pos h y
  have he : (y/rad T y^8 - x/rad T x^8)*rad T x^8 =
      (y-x) - y/rad T y^8*(rad T y^8-rad T x^8) := by field_simp; ring
  conv_lhs => rhs; rw [← abs_of_pos (pow_pos hr 8)]
  rw [← abs_mul, he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have ht := mul_le_mul (slot_abs h y) (dist_slot h x y) (abs_nonneg _) zero_le_one
  linarith

private theorem ratio_rad (h : 1 ≤ T) (x y : ℝ) :
    |rad T x / rad T y - 1| ≤ |y-x| / base T := by
  rw [div_sub_one (rad_pos h y).ne', abs_div, abs_of_pos (rad_pos h y), abs_sub_comm]
  exact (div_le_div_of_nonneg_right (rad_lip h x y) (rad_pos h y).le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (base_pos h) (base_le h y))

private theorem ratio_gap (h : 1 ≤ T) (x y : ℝ) :
    |gap T x / gap T y - 1| ≤ |y-x| / base T := by
  rw [div_sub_one (gap_pos h y).ne', abs_div, abs_of_pos (gap_pos h y)]
  exact (div_le_self (abs_nonneg _) (gap_one h y)).trans (dist_gap h x y)

private theorem factor_diff {r s w : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr2 : r ≤ 2) (hs2 : s ≤ 2) (h1 : |r-1| ≤ w) (h2 : |s-1| ≤ w) :
    |r^10 * s^48 - 1| ≤ 2^70*w := by
  have ha := pow_step zero_le_one hr (by norm_num : (1:ℝ) ≤ 2) hr2 9
  have hb := pow_step zero_le_one hs (by norm_num : (1:ℝ) ≤ 2) hs2 47
  norm_num at ha hb
  have hc := (abs_nonneg _).trans h1
  rw [show r^10 * s^48 - 1 = r^10*(s^48-1) + (r^10-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg hr 10)]
  have hh := mul_le_mul (pow_le_pow_left₀ hr hr2 10) hb (abs_nonneg _) (by norm_num)
  linarith

theorem size_diff (h : 1 ≤ T) (hu : |y-x| ≤ rad T x / 20) :
    |size T y - size T x| ≤ 2^70 * (|y-x|/base T) * size T x := by
  have hr := rad_pos h x
  have hs := rad_pos h y
  have hg := gap_pos h x
  have hj := gap_pos h y
  have hf := factor_diff (div_nonneg hr.le hs.le) (div_nonneg hg.le hj.le)
    ((div_le_iff₀ hs).mpr (close_rad h hu)) ((div_le_iff₀ hj).mpr (diff_gap h hu))
    (ratio_rad h x y) (ratio_gap h x y)
  have hq : size T y - size T x =
      ((rad T x/rad T y)^10 * (gap T x/gap T y)^48 - 1) * size T x := by
    unfold size
    field_simp
  rw [hq, abs_mul, abs_of_pos (size_pos h x)]
  exact mul_le_mul_of_nonneg_right hf (size_pos h x).le

theorem knob_diff (h : 1 ≤ T) (hu : |y-x| ≤ rad T x / 20) :
    |knob T y - knob T x| ≤ 2^71 * |y-x| * (size T x / base T) := by
  have hs := size_pos h x
  have hb := base_pos h
  have he : knob T y - knob T x = (size T y-size T x) * (y / rad T y^8) +
      size T x * (y/rad T y^8-x/rad T x^8) := by unfold knob; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hs]
  have ht : |y/rad T y^8-x/rad T x^8| ≤ 2 * (|y-x| / base T) := by
    rw [← mul_div_assoc, le_div_iff₀ hb]
    have hle := (base_le h x).trans (by
      simpa using pow_le_pow_right₀ (rad_one h x) (show 1 ≤ (8:ℕ) by decide) :
        rad T x ≤ rad T x^8)
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans (slot_diff h x y)
  refine (add_le_add (mul_le_mul (size_diff h hu) (slot_abs h y) (abs_nonneg _)
    (by positivity)) (mul_le_mul_of_nonneg_left ht hs.le)).trans ?_
  have hp : 0 ≤ |y-x| * (size T x/base T) := by positivity
  simp only [div_eq_mul_inv] at hp ⊢
  linarith

theorem adjust_abs (h : 1 ≤ T) (x : ℝ) : |adjust T x| ≤ 10 / rad T x ^ 6 := by
  have hr := rad_pos h x
  have hs := (knob_abs h x).trans ((size_le h x).trans
    (one_div_le_one_div_of_le (pow_pos hr _) (pow_le_pow_right₀ (rad_one h x)
      (show 6 ≤ (10 : ℕ) by decide))))
  unfold adjust
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ)<2*π),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hp := mul_le_mul (show 2*π ≤ 8 by linarith [Real.pi_lt_four]) hs
    (abs_nonneg _) (by norm_num)
  have hd := phaseD_abs h x
  have hz : 0 ≤ 1/rad T x^6 := by positivity
  rw [show (10:ℝ)/rad T x^6 = 10*(1/rad T x^6) by ring]
  linarith

end Mesh.Slow

end

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Slow

variable {T x y : ℝ}

theorem close_cost (h : 1 ≤ T) (hg : 4*T/3 ≤ |x|) :
    1 / rad T x^12 ≤ size T x / base T := by
  have hr := rad_pos h x
  have hb := base_pos h
  rw [size, gap_flat hg, one_pow, mul_one]
  have hl : base T ≤ rad T x^2 := (base_le h x).trans (by nlinarith [rad_one h x])
  field_simp
  nlinarith

theorem close_error (h : 1 ≤ T) (hx : 0 ≤ x) (hu : |y-x| ≤ rad T x / 20) :
    |amp T y / amp T x - (1 + phaseD T x*(y-x))| ≤
      13 * |y-x|^2 * (size T x/base T) := by
  have hr := rad_pos h x
  have hb := base_pos h
  rcases le_total |x| (4*T/3) with hg|hg
  · obtain ⟨h1,h2⟩ := plateau_both h hu hg
    rw [amp_flat h h1, amp_flat h h2, phaseD_flat h h1]
    have := size_pos h x
    simp only [div_one, zero_mul, add_zero, sub_self, abs_zero]
    positivity
  have ht := close_cost h hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos hr _)]
  exact exp_remainder h hx hu

theorem close_phaseD (h : 1 ≤ T) (hx : 0 ≤ x) (hu : |y-x| ≤ rad T x / 20) :
    |phaseD T y - phaseD T x| ≤ 120*|y-x| * (size T x/base T) := by
  have hr := rad_pos h x
  have hb := base_pos h
  rcases le_total |x| (4*T/3) with hg|hg
  · obtain ⟨h1,h2⟩ := plateau_both h hu hg
    rw [phaseD_flat h h1, phaseD_flat h h2, sub_self, abs_zero]
    have := size_pos h x
    positivity
  have ht := (one_div_le_one_div_of_le (pow_pos hr _)
    (pow_le_pow_right₀ (rad_one h x) (show 12 ≤ (14:ℕ) by decide))).trans (close_cost h hg)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos hr _)]
  exact phaseD_diff h hx hu

theorem close_adjust (h : 1 ≤ T) (hx : 0 ≤ x) (hu : |y-x| ≤ rad T x / 20) :
    |adjust T y-adjust T x| ≤ 2^75 * |y-x| * (size T x/base T) := by
  have hb := base_pos h
  have hs := size_pos h x
  rw [show adjust T y - adjust T x = (phaseD T y-phaseD T x)/2 -
    2*π*(knob T y-knob T x) by unfold adjust; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
  have hp := mul_le_mul (show 2*π ≤ 8 by linarith [Real.pi_lt_four]) (knob_diff h hu)
    (abs_nonneg _) (by norm_num)
  have hn : 0 ≤ |y-x| * (size T x/base T) := by positivity
  linarith [close_phaseD h hx hu]

private theorem product_cost (h : 1 ≤ T) (hu : |y-x| ≤ rad T x / 20) :
    |amp T y / amp T x - 1| * |adjust T y| ≤ 2560 * |y-x| * (size T x/base T) := by
  have hr := rad_pos h x
  have hs := rad_pos h y
  have ht := base_pos h
  have hz := size_pos h x
  rcases le_total |x| (4*T/3) with hg|hg
  · obtain ⟨h1,h2⟩ := plateau_both h hu hg
    rw [amp_flat h h1, amp_flat h h2, div_one, sub_self, abs_zero, zero_mul]
    positivity
  have h1 : |amp T y / amp T x - 1| ≤ 4*|y-x| / rad T x^6 := by
    rw [amp_ratio, le_div_iff₀ (pow_pos hr 6)]
    have he := mul_le_mul_of_nonneg_right (Real.abs_exp_sub_one_le (close_log h hu))
      (pow_pos hr 6).le
    linarith [angle_bound h x y]
  have h2 : |adjust T y| ≤ 640 / rad T x ^ 6 := by
    refine (adjust_abs h y).trans ?_
    rw [div_le_div_iff₀ (pow_pos hs 6) (pow_pos hr 6)]
    linarith [pow_le_pow_left₀ hr.le (close_rad h hu) 6]
  refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (close_cost h hg) (by positivity))
  exact le_of_eq (by ring)

theorem close_adjunct (h : 1 ≤ T) (hx : 0 ≤ x) (hu : |y-x| ≤ rad T x / 20) :
    |adjunct T y / amp T x - adjust T x| ≤ 2^76 * |y-x| * (size T x/base T) := by
  have he : adjunct T y / amp T x - adjust T x =
      (amp T y / amp T x - 1)*adjust T y + (adjust T y - adjust T x) := by
    unfold adjunct
    ring
  have hb := base_pos h
  have hs := size_pos h x
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hn : 0 ≤ |y-x| * (size T x/base T) := by positivity
  linarith [product_cost h hu, close_adjust h hx hu]

end Mesh.Slow

end

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Slow

/- Outside the region of linear approximation a single exponential
   majorant suffices for use with the fixed Gaussian. -/
def expense : ℝ := 2^76 + 20*(2^48 * 20^347)

theorem expense_lb : 2^76 ≤ expense :=
  le_add_of_nonneg_right (by positivity)
set_option maxRecDepth 4096 in
theorem expense_pos : 0 < expense := (pow_pos (by norm_num : (0:ℝ) < 2) 76).trans_le expense_lb

variable {T x y : ℝ}

theorem adjust_ten (h : 1 ≤ T) (x : ℝ) : |adjust T x| ≤ 10 :=
  (adjust_abs h x).trans (div_le_self (by norm_num) (one_le_pow₀ (rad_one h x)))

theorem abs_exp (u : ℝ) : |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]

private theorem far_gain (h : 1 ≤ T) (hu : rad T x / 20 ≤ |y-x|) :
    20 ≤ expense * Real.exp (347*|y-x|) * (size T x / base T) := by
  have hp := base_pos h
  have hr := rad_pos h x
  have hg := gap_pos h x
  have hm : rad T x ≤ 20*Real.exp |y-x| := by linarith [abs_exp (y-x)]
  have hn : 20 * (rad T x^10 * gap T x^48 * base T) ≤ expense * Real.exp (347*|y-x|) := by
    have hg' := (gap_small h x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le (base_le h x) 7) (by norm_num : (0:ℝ) ≤ 2))
    calc
      _ ≤ 20 * (rad T x^10 * (2*rad T x^7)^48 * rad T x) := by gcongr; exact base_le h x
      _ = 20 * 2^48 * rad T x^347 := by ring
      _ ≤ 20 * 2^48 * (20*Real.exp |y-x|)^347 := by gcongr
      _ = (20*(2^48*20^347))*Real.exp (347*|y-x|) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        rw [show ((347:ℕ):ℝ) = 347 by norm_num, ← mul_assoc, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (Real.exp_pos _).le
  unfold size
  field_simp
  linarith

private theorem cost_rough (h : 1 ≤ T) (x y : ℝ) :
    |amp T y / amp T x - (1 + phaseD T x*(y-x))| ≤ 20 * Real.exp (2*|y-x|) ∧
    |adjunct T y / amp T x - adjust T x| ≤ 20 * Real.exp (2*|y-x|) := by
  have he : |amp T y / amp T x| ≤ Real.exp (2*|y-x|) := by
    rw [amp_ratio, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (logRatio_abs h x y))
  have ht := Real.one_le_exp (show 0 ≤ 2*|y-x| by positivity)
  have hf : |y-x| ≤ Real.exp (2*|y-x|) :=
    (abs_exp _).trans (Real.exp_le_exp.mpr (by linarith [abs_nonneg (y-x)]))
  constructor
  · refine (abs_sub _ _).trans ((add_le_add he (abs_add_le _ _)).trans ?_)
    rw [abs_one, abs_mul]
    have hd := (phaseD_abs h x).trans (div_le_self zero_le_one (one_le_pow₀ (rad_one h x)))
    linarith [mul_le_mul hd hf (abs_nonneg _) zero_le_one]
  · refine (abs_sub _ _).trans ?_
    rw [show adjunct T y / amp T x = amp T y / amp T x * adjust T y by unfold adjunct; ring,
      abs_mul]
    linarith [mul_le_mul he (adjust_ten h y) (abs_nonneg _) (Real.exp_pos _).le,
      adjust_ten h x]

theorem global_control (h : 1 ≤ T) (hx : 0 ≤ x) (y : ℝ) :
    |amp T y / amp T x - (1 + phaseD T x*(y-x))| ≤
      expense * Real.exp (349*|y-x|) * (size T x/base T) ∧
    |adjunct T y / amp T x - adjust T x| ≤
      expense * Real.exp (349*|y-x|) * (size T x/base T) := by
  have hp := base_pos h
  have he := size_pos h x
  rcases le_total |y-x| (rad T x/20) with hu|hu
  · have hl : |y-x| ≤ Real.exp (349*|y-x|) :=
      (abs_exp _).trans (Real.exp_le_exp.mpr (by linarith [abs_nonneg (y-x)]))
    have hq : |y-x|^2 ≤ Real.exp (349*|y-x|) := by
      refine (pow_le_pow_left₀ (abs_nonneg _) (abs_exp _) _).trans ?_
      rw [← Real.exp_nat_mul]
      push_cast
      exact Real.exp_le_exp.mpr (by linarith [abs_nonneg (y-x)])
    exact ⟨(close_error h hx hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul ((show (13:ℝ) ≤ 2^76 by norm_num).trans expense_lb) hq
      (by positivity) expense_pos.le) (by positivity)),
      (close_adjunct h hx hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul expense_lb hl (abs_nonneg _) expense_pos.le) (by positivity))⟩
  · have hg := mul_le_mul_of_nonneg_right (far_gain h hu) (Real.exp_pos (2*|y-x|)).le
    rw [show 349*|y-x| = 347*|y-x| + 2*|y-x| by ring, Real.exp_add]
    obtain ⟨h1,h2⟩ := cost_rough h x y
    exact ⟨h1.trans (hg.trans (le_of_eq (by ring))), h2.trans (hg.trans (le_of_eq (by ring)))⟩

end Mesh.Slow

end

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Slow

variable {T x y : ℝ}

/- Estimates needed at the transition from exact correction to sign selection. -/
theorem rad_cost (h : 1 ≤ T) (hx : 9*T/10 ≤ x) : rad T x^8 ≤ 2*x := by
  rw [rad_pow h, abs_of_pos (by linarith)]
  exact max_le (by linarith) (by linarith)

theorem size_unit (h : 1 ≤ T) (x : ℝ) : size T x ≤ 1 :=
  (size_le h x).trans (div_le_self zero_le_one (one_le_pow₀ (rad_one h x)))

theorem gain_large (h : 1 ≤ T) (hx : T ≤ x) :
    1 / x ^ 44 ≤ 2^92 * (size T x / base T) := by
  have hr := rad_pos h x
  have hb := base_pos h
  have hg := gap_pos h x
  have hx' : 0 < x := by linarith
  have hu := gap_small h x
  have hv := base_le h x
  have he : rad T x^10 * gap T x^48 * base T ≤ 2^92*x^44 := by
    calc
      _ ≤ rad T x^10 * (2*rad T x^7)^48 * rad T x := by
        have hgap := hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hv 7)
          (by norm_num : (0:ℝ) ≤ 2))
        gcongr
      _ = 2^48 * rad T x^347 := by ring
      _ ≤ 2^48 * rad T x^(8*44) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (rad_one h x) (by decide : 347 ≤ 8*44)) (by norm_num)
      _ ≤ 2^48 * (2*x)^44 := by
        rw [pow_mul]
        gcongr
        exact rad_cost h (by linarith)
      _ = _ := by ring
  unfold size
  field_simp
  linarith

def smallC : ℝ := 8^48 * (3/2)^6

theorem smallC_pos : 0 < smallC := by unfold smallC; positivity

theorem size_small (h : 1 ≤ T) (hx : |x| ≤ 6*T/5) :
    size T x ≤ smallC / T^42 := by
  have ht : 0 < T := by linarith
  have hb := base_pos h
  have hg := gap_pos h x
  have hg' : T/(8*base T) ≤ gap T x := by
    rw [show T/(8*base T) = T/8/base T by ring, gap]
    refine le_add_of_nonneg_of_le zero_le_one (div_le_div_of_nonneg_right ?_ hb.le)
    exact le_max_of_le_left (by linarith)
  have hn : size T x ≤ 1 / (T/(8*base T))^48 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_left₀ (by positivity) hg' 48).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (rad_one h x)))
  apply hn.trans
  have he : base T^48 = (3/2)^6 * T^6 := by
    rw [show base T^48 = (base T^8)^6 by ring, base_pow h]
    ring
  unfold smallC
  field_simp
  nlinarith

theorem size_local (h : 1 ≤ T) (hx : |x| ≤ 6*T/5) : size T x / base T ≤ smallC / T^42 :=
  (div_le_self (size_pos h x).le (base_one h)).trans (size_small h hx)

theorem adjust_small (h : 1 ≤ T) (hx : |x| ≤ 6*T/5) :
    |adjust T x| ≤ 8 * (smallC/T^42) := by
  rw [adjust, phaseD_flat h (by linarith : |x| ≤ 3*T/2), zero_div, zero_sub, abs_neg,
    abs_mul, abs_of_pos (by positivity : 0<2*π)]
  exact mul_le_mul (by linarith [Real.pi_lt_four]) ((knob_abs h x).trans (size_small h hx))
    (abs_nonneg _) (by norm_num)

theorem adjust_square (h : 1 ≤ T) (x : ℝ) :
    |adjust T x|^2 ≤ 100*(size T x/base T) := by
  have hs := size_pos h x
  have hr := rad_pos h x
  have hb := base_pos h
  rcases le_total |x| (4*T/3) with hx|hx
  · have ht : |adjust T x| ≤ 8 * size T x := by
      rw [adjust, phaseD_flat h (by linarith : |x| ≤ 3*T/2), zero_div, zero_sub, abs_neg,
        abs_mul, abs_of_pos (by positivity : 0<2*π)]
      exact mul_le_mul (by linarith [Real.pi_lt_four]) (knob_abs h x) (abs_nonneg _) (by norm_num)
    have hv := (size_le h x).trans (one_div_le_one_div_of_le hb
      ((base_le h x).trans (by simpa using pow_le_pow_right₀ (rad_one h x) (by decide : 1 ≤ (10:ℕ)))))
    refine (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans ?_
    have hm := mul_le_mul_of_nonneg_left hv hs.le
    have hh := div_pos hs hb
    simp only [div_eq_mul_inv] at hm hh ⊢
    linarith
  · refine (pow_le_pow_left₀ (abs_nonneg _) (adjust_abs h x) 2).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (close_cost h hx) (by norm_num))
    exact le_of_eq (by ring)

theorem adjust_linear (h : 1 ≤ T) (hx : T ≤ x) :
    |adjust T x| / x ≤ 20*(size T x/base T) := by
  have hr := rad_pos h x
  have hb := base_pos h
  have hl : 0 < x := by linarith
  rcases le_total |x| (4*T/3) with ha|ha
  · have ht : |adjust T x| ≤ 8*size T x := by
      rw [adjust, phaseD_flat h (by linarith : |x| ≤ 3*T/2), zero_div, zero_sub, abs_neg,
        abs_mul, abs_of_pos (by positivity : 0<2*π)]
      exact mul_le_mul (by linarith [Real.pi_lt_four]) (knob_abs h x) (abs_nonneg _) (by norm_num)
    have hp := size_pos h x
    refine (div_le_div_of_nonneg_right ht hl.le).trans ?_
    have hu : base T ≤ 2*x := by linarith [rad_le_t h]
    field_simp
    nlinarith
  · refine (div_le_div_of_nonneg_right (adjust_abs h x) hl.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (close_cost h ha) (by norm_num))
    have ht := pow_le_pow_right₀ (rad_one h x) (by decide : 6 ≤ (8:ℕ))
    have hu := rad_cost h (x:=x) (by linarith)
    field_simp
    linarith

end Mesh.Slow

end
