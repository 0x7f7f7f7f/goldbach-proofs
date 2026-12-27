import Conjectures.Cuts.Refute00d052e310529964f4462881.Wave

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Slow

/- The auxiliary parameters are uniform in the plateau radius T.
   R is an eighth root, so all losses below have integral powers. -/
def rad (T x : ℝ) := (max (3*T/2) |x|) ^ (1/8:ℝ)
def base (T : ℝ) := rad T 0
def dist (T x : ℝ) := rad T x - base T
def gap (T x : ℝ) := 1 + max (4*T/3-|x|) 0 / base T
def amp (T x : ℝ) := Real.exp (-(dist T x)^2)
def phaseD (T x : ℝ) := -(dist T x * x) / (4 * rad T x ^ 15)
def size (T x : ℝ) := 1 / (rad T x ^ 10 * gap T x ^ 48)
def knob (T x : ℝ) := size T x * (x / rad T x ^ 8)
def adjust (T x : ℝ) := phaseD T x / 2 - 2*π*knob T x
def adjunct (T x : ℝ) := amp T x * adjust T x

variable {T x y : ℝ}

theorem rad_pow (h : 1 ≤ T) (x : ℝ) : rad T x ^ 8 = max (3*T/2) |x| := by
  have hT : 0 < T := by linarith
  unfold rad
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem rad_pos (h : 1 ≤ T) (x : ℝ) : 0 < rad T x := by
  have hT : 0 < T := by linarith
  unfold rad
  positivity

theorem base_pow (h : 1 ≤ T) : base T ^ 8 = 3*T/2 := by
  rw [base, rad_pow h, abs_zero, max_eq_left (by linarith)]

theorem base_one (h : 1 ≤ T) : 1 ≤ base T := by
  by_contra! ht
  have hs := pow_lt_pow_left₀ ht (rad_pos h 0).le (by decide : 8 ≠ 0)
  rw [base_pow h, one_pow] at hs
  linarith

theorem base_pos (h : 1 ≤ T) : 0 < base T := zero_lt_one.trans_le (base_one h)

theorem base_le (h : 1 ≤ T) (x : ℝ) : base T ≤ rad T x := by
  by_contra! hl
  have hs := pow_lt_pow_left₀ hl (rad_pos h x).le (by decide : 8 ≠ 0)
  rw [base_pow h, rad_pow h] at hs
  exact (not_lt_of_ge (le_max_left _ _)) hs

theorem rad_one (h : 1 ≤ T) (x : ℝ) : 1 ≤ rad T x := (base_one h).trans (base_le h x)

theorem abs_le_rad (h : 1 ≤ T) (x : ℝ) : |x| ≤ rad T x ^ 8 := by
  rw [rad_pow h]
  exact le_max_right _ _

theorem rad_flat (h : 1 ≤ T) (hx : |x| ≤ 3*T/2) : rad T x = base T := by
  unfold base rad
  rw [max_eq_left hx, abs_zero, max_eq_left (by linarith : 0 ≤ 3*T/2)]

theorem dist_nn (h : 1 ≤ T) (x : ℝ) : 0 ≤ dist T x := sub_nonneg.mpr (base_le h x)
theorem dist_le (h : 1 ≤ T) (x : ℝ) : dist T x ≤ rad T x := sub_le_self _ (base_pos h).le

theorem gap_one (h : 1 ≤ T) (x : ℝ) : 1 ≤ gap T x :=
  le_add_of_nonneg_right (div_nonneg (le_max_right _ _) (base_pos h).le)

theorem gap_pos (h : 1 ≤ T) (x : ℝ) : 0 < gap T x := zero_lt_one.trans_le (gap_one h x)

theorem gap_flat (h : 4*T/3 ≤ |x|) : gap T x = 1 := by
  rw [gap, max_eq_right (sub_nonpos.mpr h)]
  simp

theorem gap_small (h : 1 ≤ T) (x : ℝ) : gap T x ≤ 2 * base T ^ 7 := by
  have hm : max (4*T/3-|x|) 0 ≤ base T^8 := by
    rw [base_pow h]
    exact max_le (by linarith [abs_nonneg x]) (by linarith)
  have hs := div_le_div_of_nonneg_right hm (base_pos h).le
  rw [show base T^8/base T=base T^7 by have := base_pos h; field_simp] at hs
  unfold gap
  linarith [one_le_pow₀ (base_one h) (n:=7)]

theorem size_pos (h : 1 ≤ T) (x : ℝ) : 0 < size T x := by
  have := rad_pos h x
  have := gap_pos h x
  unfold size
  positivity

theorem size_le (h : 1 ≤ T) (x : ℝ) : size T x ≤ 1 / rad T x^10 := by
  exact one_div_le_one_div_of_le (pow_pos (rad_pos h x) _)
    (le_mul_of_one_le_right (pow_pos (rad_pos h x) _).le (one_le_pow₀ (gap_one h x)))

theorem amp_pos (T x : ℝ) : 0 < amp T x := Real.exp_pos _
theorem amp_le (T x : ℝ) : amp T x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
theorem amp_flat (h : 1 ≤ T) (hx : |x| ≤ 3*T/2) : amp T x = 1 := by
  simp [amp, dist, rad_flat h hx]

theorem phaseD_flat (h : 1 ≤ T) (hx : |x| ≤ 3*T/2) : phaseD T x = 0 := by
  simp [phaseD, dist, rad_flat h hx]

theorem phaseD_posarg (h : 1 ≤ T) (hx : 0 ≤ x) :
    phaseD T x = -dist T x / (4 * rad T x ^ 7) := by
  by_cases ha : |x| ≤ 3*T/2
  · rw [phaseD_flat h ha, dist, rad_flat h ha]
    simp
  have hb : rad T x ^ 8 = x := by
    rw [rad_pow h, max_eq_right (le_of_not_ge ha), abs_of_nonneg hx]
  have hr := rad_pos h x
  unfold phaseD
  have he : -(dist T x * x) = -(dist T x * rad T x ^ 8) := by rw [hb]
  rw [he]
  field_simp

theorem slot_abs (h : 1 ≤ T) (x : ℝ) : |x / rad T x ^ 8| ≤ 1 := by
  rw [abs_div, abs_of_pos (pow_pos (rad_pos h x) 8), div_le_iff₀ (pow_pos (rad_pos h x) 8),
    one_mul]
  exact abs_le_rad h x

theorem knob_abs (h : 1 ≤ T) (x : ℝ) : |knob T x| ≤ size T x := by
  rw [knob, abs_mul, abs_of_pos (size_pos h x)]
  exact mul_le_of_le_one_right (size_pos h x).le (slot_abs h x)

theorem knob_lower (h : 1 ≤ T) (hx : T ≤ x) : size T x / 2 ≤ knob T x := by
  have hr : rad T x ^ 8 ≤ 2*x := by
    rw [rad_pow h, abs_of_pos (by linarith)]
    exact max_le (by linarith) (by linarith)
  rw [knob, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos (rad_pos h x) _)).mpr
    (by linarith)) (size_pos h x).le

theorem phaseD_abs (h : 1 ≤ T) (x : ℝ) : |phaseD T x| ≤ 1 / rad T x^6 := by
  have hr := rad_pos h x
  rw [phaseD, abs_div, abs_neg, abs_mul, abs_of_nonneg (dist_nn h x),
    abs_of_pos (by positivity : 0 < 4*rad T x ^ 15)]
  have hl := mul_le_mul (dist_le h x) (abs_le_rad h x) (abs_nonneg x) hr.le
  refine (div_le_div_of_nonneg_right hl (by positivity)).trans ?_
  field_simp
  norm_num

theorem rad_neg (T x : ℝ) : rad T (-x) = rad T x := by simp [rad]
theorem amp_even (T x : ℝ) : amp T (-x) = amp T x := by simp [amp, dist, rad_neg]
theorem adjunct_odd (T x : ℝ) : adjunct T (-x) = -adjunct T x := by
  simp only [adjunct, amp_even, adjust, phaseD, dist, knob, size, gap, rad_neg, abs_neg]
  ring

end Mesh.Slow

end

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Slow

variable {x y T r s z : ℝ}

theorem pow_step (hr : 0 ≤ r) (hs : 0 ≤ s) (hrz : r ≤ z) (hsz : s ≤ z)
    (n : ℕ) : |s^(n+1)-r^(n+1)| ≤ (n+1:ℝ)*z^n*|s-r| := by
  have hz := hs.trans hsz
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show s^(n+1+1)-r^(n+1+1) =
      s*(s^(n+1)-r^(n+1)) + r^(n+1)*(s-r) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (pow_nonneg hr _)]
    refine (add_le_add (mul_le_mul hsz ih (abs_nonneg _) hz)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrz _) (abs_nonneg _))).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem pow_step₂ (hr : 0 ≤ r) (hs : 0 ≤ s) (hrz : r ≤ z) (hsz : s ≤ z)
    (n : ℕ) : |s^(n+2)-r^(n+2)-(n+2:ℝ)*r^(n+1)*(s-r)| ≤
      ((n+1:ℝ)*(n+2)/2)*z^n*|s-r|^2 := by
  have hz := hs.trans hsz
  induction n with
  | zero =>
    norm_num
    rw [show s^2-r^2-2*r*(s-r) = (s-r)^2 by ring, abs_pow]
    rw [sq_abs]
  | succ n ih =>
    push_cast
    rw [show s^(n+1+2)-r^(n+1+2)-(n+1+2:ℝ)*r^(n+1+1)*(s-r) =
      s*(s^(n+2)-r^(n+2)-(n+2:ℝ)*r^(n+1)*(s-r)) +
        (n+2:ℝ)*r^(n+1)*(s-r)^2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (by positivity :
      0 ≤ (n+2:ℝ)*r^(n+1)), abs_pow]
    refine (add_le_add (mul_le_mul hsz ih (abs_nonneg _) hz)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr hrz _) (by positivity)) (by positivity))).trans ?_
    exact le_of_eq (by ring)

private theorem pow_sharp (hr : 0 ≤ r) (h : r ≤ s) :
    s^7*|s-r| ≤ |s^8-r^8| := by
  rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr
    (pow_le_pow_left₀ hr h 8))]
  have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h 7) hr
  linarith

theorem dist_slot (h : 1 ≤ T) (x y : ℝ) : |rad T y^8-rad T x^8| ≤ |y-x| := by
  rw [rad_pow h, rad_pow h, max_comm _ |y|, max_comm _ |x|]
  exact (abs_max_sub_max_le_abs _ _ _).trans (abs_abs_sub_abs_le_abs_sub y x)

theorem dist_rad (h : 1 ≤ T) (x y : ℝ) :
    max (rad T x) (rad T y) ^ 7 * |rad T y-rad T x| ≤ |y-x| := by
  refine le_trans ?_ (dist_slot h x y)
  rcases le_total (rad T x) (rad T y) with hl|hl
  · rw [max_eq_right hl]
    exact pow_sharp (rad_pos h x).le hl
  · rw [max_eq_left hl, abs_sub_comm, abs_sub_comm (_^8)]
    exact pow_sharp (rad_pos h y).le hl

theorem dist_rad_left (h : 1 ≤ T) (x y : ℝ) :
    rad T x ^ 7 * |rad T y-rad T x| ≤ |y-x| :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rad_pos h x).le
    (le_max_left _ (rad T y)) _) (abs_nonneg _)).trans (dist_rad h x y)

theorem rad_lip (h : 1 ≤ T) (x y : ℝ) : |rad T y-rad T x| ≤ |y-x| :=
  (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (rad_one h x) (n:=7))).trans
    (dist_rad_left h x y)

theorem close_rad (h : 1 ≤ T) (hu : |y-x| ≤ rad T x / 20) : rad T x ≤ 2*rad T y := by
  linarith [rad_lip h x y, neg_le_abs (rad T y-rad T x), rad_pos h x]

theorem rad_le_t (h : 1 ≤ T) : base T ≤ 2*T := by
  have hl := pow_le_pow_right₀ (base_one h) (show 1 ≤ (8:ℕ) by decide)
  rw [pow_one, base_pow h] at hl
  linarith

theorem plateau_both (h : 1 ≤ T) (hu : |y-x| ≤ rad T x / 20)
    (hg : |x| ≤ 4*T/3) : |x| ≤ 3*T/2 ∧ |y| ≤ 3*T/2 := by
  have ha : |x| ≤ 3*T/2 := by linarith
  rw [rad_flat h ha] at hu
  exact ⟨ha, by linarith [rad_le_t h, abs_abs_sub_abs_le_abs_sub y x, le_abs_self (|y|-|x|)]⟩

theorem close_right (h : 1 ≤ T) (hx : 0 ≤ x) (hu : |y-x| ≤ rad T x / 20)
    (hg : 4*T/3 ≤ |x|) : 0 ≤ y := by
  have hl := pow_le_pow_right₀ (rad_one h x) (show 1 ≤ (8:ℕ) by decide)
  rw [abs_of_nonneg hx] at hg
  rw [pow_one, rad_pow h, abs_of_nonneg hx] at hl
  have hm : max (3*T/2) x ≤ 2*x := max_le (by linarith) (by linarith)
  linarith [neg_le_abs (y-x)]

theorem dist_gap (h : 1 ≤ T) (x y : ℝ) :
    |gap T x - gap T y| ≤ |y-x| / base T := by
  unfold gap
  rw [add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos (base_pos h)]
  apply div_le_div_of_nonneg_right _ (base_pos h).le
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 4*T/3-|x|-(4*T/3-|y|)=|y|-|x| by ring]
  exact abs_abs_sub_abs_le_abs_sub y x

theorem diff_gap (h : 1 ≤ T) (hu : |y-x| ≤ rad T x / 20) :
    gap T x ≤ 2 * gap T y := by
  rcases le_total (4*T/3) |x| with hx|hx
  · rw [gap_flat hx]
    linarith [gap_one h y]
  rw [rad_flat h (by linarith : |x| ≤ 3*T/2)] at hu
  have he : |y-x| / base T ≤ 1 := (div_le_iff₀ (base_pos h)).mpr (by linarith [base_pos h])
  linarith [dist_gap h x y, le_abs_self (gap T x-gap T y), gap_one h y]

end Mesh.Slow

end

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Slow

variable {x y T : ℝ}

def logRatio (T x y : ℝ) := dist T x^2 - dist T y^2

theorem amp_ratio (T x y : ℝ) : amp T y / amp T x = Real.exp (logRatio T x y) := by
  rw [amp, amp, ← Real.exp_sub, logRatio]
  congr 1
  ring

theorem angle_bound (h : 1 ≤ T) (x y : ℝ) :
    |logRatio T x y| * rad T x^6 ≤ 2*|y-x| := by
  let Z := max (rad T x) (rad T y)
  have hx : rad T x ≤ Z := le_max_left _ _
  have hy : rad T y ≤ Z := le_max_right _ _
  have hz := (rad_pos h x).trans_le hx
  have he : logRatio T x y = -(rad T y-rad T x) * (dist T x + dist T y) := by
    unfold logRatio dist
    ring
  rw [he, abs_mul, abs_neg, abs_of_nonneg (add_nonneg (dist_nn h x) (dist_nn h y))]
  calc
    _ ≤ |rad T y-rad T x| * (2*Z) * Z^6 :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (by linarith [dist_le h x, dist_le h y]) (abs_nonneg _))
          (pow_le_pow_left₀ (rad_pos h x).le hx _) (pow_nonneg (rad_pos h x).le _)
          (by positivity)
    _ = 2 * (Z^7 * |rad T y-rad T x|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (dist_rad h x y) (by norm_num)

theorem logRatio_abs (h : 1 ≤ T) (x y : ℝ) : |logRatio T x y| ≤ 2*|y-x| :=
  (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (rad_one h x) (n:=6))).trans
    (angle_bound h x y)

theorem close_log (h : 1 ≤ T) (hu : |y-x| ≤ rad T x / 20) :
    |logRatio T x y| ≤ 1 := by
  have hp := pow_le_pow_right₀ (rad_one h x) (show 1 ≤ (6:ℕ) by decide)
  rw [pow_one] at hp
  apply le_of_mul_le_mul_right _ (pow_pos (rad_pos h x) 6)
  linarith [angle_bound h x y, rad_pos h x]

private theorem clipped_loss (h : 1 ≤ T) (hx : 0 ≤ x) (y : ℝ) :
    rad T x^7 * dist T x * |(y-x) - (rad T y^8-rad T x^8)| ≤ 2*|y-x|^2 := by
  have hr := rad_pos h x
  by_cases hn : |x| ≤ 3*T/2
  · rw [dist, rad_flat h hn, sub_self, mul_zero, zero_mul]
    positivity
  rw [abs_of_nonneg hx] at hn
  rcases le_total (3*T/2) y with hy|hy
  · rw [rad_pow h, rad_pow h, abs_of_nonneg hx, abs_of_nonneg (by linarith : 0 ≤ y),
      max_eq_right (le_of_not_ge hn), max_eq_right hy, sub_self, abs_zero, mul_zero]
    positivity
  have h1 : rad T x^7 * dist T x ≤ |y-x| := by
    have hr' := pow_le_pow_left₀ (base_pos h).le (base_le h x) 7
    have hu : rad T x^8 = x := by
      rw [rad_pow h, abs_of_nonneg hx, max_eq_right (le_of_not_ge hn)]
    unfold dist
    linarith [mul_le_mul_of_nonneg_right hr' (base_pos h).le,
      base_pow h, neg_le_abs (y-x)]
  have h2 : |(y-x) - (rad T y^8-rad T x^8)| ≤ 2*|y-x| :=
    (abs_sub _ _).trans (by linarith [dist_slot h x y])
  exact (mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)).trans (by linarith [sq_abs (y-x)])

private theorem power_loss (h : 1 ≤ T) (x y : ℝ) :
    rad T x^7 * dist T x *
      |rad T y^8-rad T x^8-8*rad T x^7*(rad T y-rad T x)| ≤ 28*|y-x|^2 := by
  let Z := max (rad T x) (rad T y)
  have hr := rad_pos h x
  have hs := rad_pos h y
  have hx : rad T x ≤ Z := le_max_left _ _
  have hy : rad T y ≤ Z := le_max_right _ _
  have hz := hr.trans_le hx
  have he := pow_step₂ hr.le hs.le hx hy 6
  norm_num at he
  rw [← sq_abs (rad T y-rad T x)] at he
  have hd := (dist_le h x).trans hx
  calc
    _ ≤ Z^7 * Z * (28*Z^6*|rad T y-rad T x|^2) :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ hr.le hx _) hd
        (dist_nn h x) (by positivity)) he (abs_nonneg _) (by positivity)
    _ = 28*(Z^7*|rad T y-rad T x|)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (dist_rad h x y) _) (by norm_num)

set_option maxHeartbeats 1000000 in
theorem angle_remainder (h : 1 ≤ T) (hx : 0 ≤ x) (y : ℝ) :
    |logRatio T x y - phaseD T x * (y-x)| * rad T x ^ 14 ≤ 9*|y-x|^2 := by
  have hr := rad_pos h x
  let D := rad T y - rad T x
  let e := rad T y^8 - rad T x^8
  have he : (logRatio T x y - phaseD T x * (y-x))*rad T x^14 =
      -(rad T x^7*D)^2 + (rad T x^7 * dist T x)/4 * ((e - 8*rad T x^7*D) + (y-x-e)) := by
    rw [phaseD_posarg h hx]
    unfold logRatio dist
    dsimp [D,e]
    field_simp
    ring
  have hd : |rad T x^7*D| ≤ |y-x| := by
    rw [abs_mul, abs_of_pos (pow_pos hr 7)]
    exact dist_rad_left h x y
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h3 := power_loss h x y
  have h4 := clipped_loss h hx y
  rw [← abs_of_pos (pow_pos hr 14), ← abs_mul, he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_pow, abs_mul (rad T x^7 * dist T x/4), abs_of_nonneg (by
    have := dist_nn h x
    positivity : 0 ≤ rad T x^7 * dist T x /4)]
  refine (add_le_add h2 (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by
    have := dist_nn h x
    positivity))).trans ?_
  dsimp [e,D]
  linarith [sq_nonneg |y-x|]

theorem exp_remainder (h : 1 ≤ T) (hx : 0 ≤ x) (hu : |y-x| ≤ rad T x / 20) :
    |amp T y / amp T x - (1 + phaseD T x*(y-x))| * rad T x ^ 12 ≤ 13 * |y-x|^2 := by
  have hr := rad_pos h x
  rw [amp_ratio, show Real.exp (logRatio T x y) - (1 + phaseD T x*(y-x)) =
    (Real.exp (logRatio T x y) - 1 - logRatio T x y) +
      (logRatio T x y - phaseD T x*(y-x)) by ring]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
  rw [add_mul]
  have h1 := mul_le_mul_of_nonneg_right (Real.abs_exp_sub_one_sub_id_le (close_log h hu))
    (pow_pos hr 12).le
  have h2 := pow_le_pow_left₀ (by positivity) (angle_bound h x y) 2
  rw [mul_pow, sq_abs] at h2
  have h3 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (rad_one h x)
    (show 12 ≤ (14 : ℕ) by decide)) (abs_nonneg _)).trans (angle_remainder h hx y)
  linarith

end Mesh.Slow

end

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Slow

variable {T x y : ℝ}

/- Gaussian decay dominates every power after taking eighth roots. -/
theorem rapid_decay (c : ℝ) (hc : 0 < c) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → Real.exp (-c*r^2) * r^(8*j) ≤ C := by
  have hf : 0 < ((4*j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  refine ⟨((4*j).factorial:ℝ) / c^(4*j), by positivity, fun r _ => ?_⟩
  have he := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _
    (show 0 ≤ c*r^2 by positivity) (4*j))
  rw [mul_pow, ← pow_mul, show 2*(4*j)=8*j by omega] at he
  rw [neg_mul, Real.exp_neg]
  have hp := Real.exp_pos (c*r^2)
  field_simp
  nlinarith

theorem relative_tail (h : 1 ≤ T) (hx : 9*T/10 ≤ x) (hy : 2*x ≤ y) :
    amp T y / amp T x ≤ Real.exp (-(1/10201)*rad T y^2) := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hb : rad T x^8 ≤ 5*x/3 := by
    rw [rad_pow h, abs_of_pos hx']
    exact max_le (by linarith) (by linarith)
  have hr : rad T y ^ 8 = y := by
    rw [rad_pow h, abs_of_pos hy', max_eq_right (by linarith)]
  have hsep : 101*rad T x ≤ 100*rad T y := by
    by_contra! ha
    have ht := pow_lt_pow_left₀ ha (mul_nonneg (by norm_num) (rad_pos h y).le)
      (by decide : 8 ≠ 0)
    rw [mul_pow, mul_pow, hr] at ht
    linarith
  rw [amp_ratio, Real.exp_le_exp, logRatio]
  have hL : 0 ≤ dist T x := dist_nn h x
  have hstep : dist T x + rad T y/101 ≤ dist T y := by unfold dist; linarith
  have he := pow_le_pow_left₀ (by have := rad_pos h y; positivity) hstep 2
  nlinarith [mul_nonneg hL (rad_pos h y).le]

theorem amp_tail (h : 1 ≤ T) (hy : 9*T/5 ≤ y) :
    amp T y ≤ Real.exp (-(1/10201)*rad T y^2) := by
  have he := relative_tail h (le_refl (9*T/10)) (show 2*(9*T/10) ≤ y by linarith)
  rwa [amp_flat h (by rw [abs_of_pos (by linarith)]; linarith : |9*T/10| ≤ 3*T/2),
    div_one] at he

theorem amp_moment (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ x : ℝ, amp T x * (1+|x|)^j ≤ C*T^j := by
  obtain ⟨C,hC,hg⟩ := rapid_decay (1/10201) (by norm_num) j
  refine ⟨3^j + 2^j*C, by positivity, fun T h x => ?_⟩
  have ht : 0 < T := by linarith
  rw [add_mul]
  rcases le_total |x| (9*T/5) with hs|hs
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ ≤ 1 * (3*T)^j := mul_le_mul (amp_le T x)
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) zero_le_one
      _ = _ := by rw [one_mul, mul_pow]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have hf : amp T x ≤ Real.exp (-(1/10201)*rad T x^2) := by
      have he := amp_tail h hs
      simpa [rad, amp, dist] using he
    have hv : 1 + |x| ≤ 2 * rad T x ^ 8 := by linarith [abs_le_rad h x]
    calc
      _ ≤ Real.exp (-(1/10201)*rad T x^2) * (2 * rad T x^8)^j :=
        mul_le_mul hf (pow_le_pow_left₀ (by positivity) hv _) (by positivity) (by positivity)
      _ = 2^j * (Real.exp (-(1/10201)*rad T x^2) * rad T x^(8*j)) := by
        rw [mul_pow, pow_mul]; ring
      _ ≤ 2^j * C := mul_le_mul_of_nonneg_left (hg _ (rad_pos h x).le) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)

theorem amp_env (h : 1 ≤ T) : Envelope (amp T) := by
  constructor
  · have hr : Continuous (rad T) := by
      unfold rad
      exact (continuous_const.max continuous_id.abs).rpow_const
        (fun x => Or.inr (by norm_num))
    unfold amp dist
    fun_prop
  intro j
  obtain ⟨C,hC,hj⟩ := amp_moment j
  have ht : 0 < T := by linarith
  refine ⟨C*T^j, by positivity, fun x => ?_⟩
  rw [abs_of_pos (amp_pos T x)]
  exact hj T h x

end Mesh.Slow

end
