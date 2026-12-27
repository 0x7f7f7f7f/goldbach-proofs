import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.BernsteinCert

section
namespace ScalarMasterCubicG

open BernsteinCert

noncomputable def chi1 (H : ℝ) : ℝ :=
  if H ≤ 0 then Real.exp H
  else if H ≤ 1 then 1 + H
  else 2 * H * Real.exp (1 - H)

noncomputable def psiB (H b : ℝ) : ℝ :=
  Real.exp ((3 / 4) * b) * (1 + H - b)

noncomputable def phiB (H : ℝ) : ℝ :=
  if H ≤ 2 / 3 then (4 / 3) * Real.exp ((3 / 4) * (H - 1 / 3))
  else 2 * H * Real.exp ((3 / 4) * (1 - H))

noncomputable def rhsCubic (cU w T H : ℝ) : ℝ :=
  1 + (2 * T + H) + (1 - Real.exp (-(3 / 5) * w)) * max (-(2 * T + H)) 0 +
    Real.exp (-(3 / 5) * w) *
      ((5 / 8) * (H + (7 / 5) * T) ^ 2 + cU * (max (T + H - 69 / 100) 0) ^ 2)

noncomputable def rhsCubicZero (cU T H : ℝ) : ℝ :=
  1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 + cU * (max (T + H - 69 / 100) 0) ^ 2

theorem rhsCubic_zero (cU T H : ℝ) : rhsCubic cU 0 T H = rhsCubicZero cU T H := by
  unfold rhsCubic rhsCubicZero; simp; ring

theorem chi1_nonneg (H : ℝ) : 0 ≤ chi1 H := by
  unfold chi1; split_ifs with h1 h2
  · exact le_of_lt (Real.exp_pos H)
  · linarith
  · have : 0 ≤ H := by linarith
    positivity

theorem mul_le_div_of_le_one_div {a b d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1 / d) :
    a * b ≤ a / d := by
  have := mul_le_mul_of_nonneg_left hb ha
  rwa [mul_one_div] at this

theorem div_le_mul_of_one_div_le {a b d : ℝ} (ha : 0 ≤ a) (hb : 1 / d ≤ b) :
    a / d ≤ b * a := by
  have := mul_le_mul_of_nonneg_right hb ha
  rwa [one_div, inv_mul_eq_div] at this

theorem le_of_scale_sub_nonneg {k a b : ℝ} (hk : 0 < k) (h : 0 ≤ k * (b - a)) : a ≤ b :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right h hk)

private theorem le_of_sub_nonneg_eq {a b c : ℝ} (hid : b - a = c) (hc : 0 ≤ c) : a ≤ b :=
  sub_nonneg.mp (hid.symm ▸ hc)

private theorem le_half_of_sub_two_mul {a b : ℝ} (h : 0 ≤ a - 2 * b) : b ≤ a / 2 := by
  linarith only [h]

theorem trans_add_le {L A C Q R : ℝ} (h1 : L ≤ A) (h2 : Q ≤ R) (h3 : A ≤ C + Q) :
    L ≤ C + R := le_trans h1 (le_trans h3 (add_le_add le_rfl h2))

private theorem le_add_of_le_of_sub_sub_nonneg {a b c d : ℝ} (h1 : a ≤ b) (h2 : 0 ≤ c - b - d) :
    a + d ≤ c := by linarith only [h1, h2]

private theorem le_add_add_of_le_of_sub_sub_nonneg {a b c d e : ℝ} (h1 : a ≤ b)
    (h2 : 0 ≤ c - b - d) (he : 0 ≤ e) : a + d ≤ c + e := by linarith only [h1, h2, he]

theorem zero_div_le {q : ℕ} {x : ℝ} (h : 0 ≤ x) : ((0 : ℤ) : ℝ) / (q : ℝ) ≤ x := by
  rw [Int.cast_zero, zero_div]; exact h

theorem le_one_div_one {x : ℝ} (h : x ≤ 1) : x ≤ ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := by
  rw [Int.cast_one, Nat.cast_one, div_one]; exact h

theorem one_div_ofNat_le {q : ℕ} [Nat.AtLeastTwo q] {x : ℝ}
    (h : (1 : ℝ) / (OfNat.ofNat q : ℝ) ≤ x) :
    ((1 : ℤ) : ℝ) / ((OfNat.ofNat q : ℕ) : ℝ) ≤ x := by
  rw [Int.cast_one, Nat.cast_ofNat]; exact h

private theorem le_one_div_ofNat {q : ℕ} [Nat.AtLeastTwo q] {x : ℝ}
    (h : x ≤ (1 : ℝ) / (OfNat.ofNat q : ℝ)) :
    x ≤ ((1 : ℤ) : ℝ) / ((OfNat.ofNat q : ℕ) : ℝ) := by
  rw [Int.cast_one, Nat.cast_ofNat]; exact h

theorem ofNat_div_le {p q : ℕ} [Nat.AtLeastTwo p] [Nat.AtLeastTwo q] {x : ℝ}
    (h : (OfNat.ofNat p : ℝ) / (OfNat.ofNat q : ℝ) ≤ x) :
    ((OfNat.ofNat p : ℤ) : ℝ) / ((OfNat.ofNat q : ℕ) : ℝ) ≤ x := by
  rw [Int.cast_ofNat, Nat.cast_ofNat]; exact h

theorem le_ofNat_div {p q : ℕ} [Nat.AtLeastTwo p] [Nat.AtLeastTwo q] {x : ℝ}
    (h : x ≤ (OfNat.ofNat p : ℝ) / (OfNat.ofNat q : ℝ)) :
    x ≤ ((OfNat.ofNat p : ℤ) : ℝ) / ((OfNat.ofNat q : ℕ) : ℝ) := by
  rw [Int.cast_ofNat, Nat.cast_ofNat]; exact h

theorem le_ofNat_div_one {p : ℕ} [Nat.AtLeastTwo p] {x : ℝ}
    (h : x ≤ (OfNat.ofNat p : ℝ)) :
    x ≤ ((OfNat.ofNat p : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := by
  rw [Int.cast_ofNat, Nat.cast_one, div_one]; exact h

theorem le_self_div_ofNat {q : ℕ} [Nat.AtLeastTwo q] {x : ℝ} (h : x ≤ 1) :
    x ≤ ((OfNat.ofNat q : ℤ) : ℝ) / ((OfNat.ofNat q : ℕ) : ℝ) := by
  rw [Int.cast_ofNat, Nat.cast_ofNat, div_self (OfNat.ofNat_ne_zero q)]; exact h

theorem four_div_six_le {x : ℝ} (h : 2 / 3 ≤ x) : ((4 : ℤ) : ℝ) / ((6 : ℕ) : ℝ) ≤ x := by
  have heq : ((4 : ℤ) : ℝ) / ((6 : ℕ) : ℝ) = 2 / 3 := by norm_num
  rwa [heq]

theorem le_eight_div_four {x : ℝ} (h : x ≤ 2) : x ≤ ((8 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := by
  have heq : ((8 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = 2 := by norm_num
  rwa [heq]

theorem two00_div_300_le {x : ℝ} (h : 2 / 3 ≤ x) : ((200 : ℤ) : ℝ) / ((300 : ℕ) : ℝ) ≤ x := by
  have heq : ((200 : ℤ) : ℝ) / ((300 : ℕ) : ℝ) = 2 / 3 := by norm_num
  rwa [heq]

theorem le_two07_div_300 {x : ℝ} (h : x ≤ 69 / 100) : x ≤ ((207 : ℤ) : ℝ) / ((300 : ℕ) : ℝ) := by
  have heq : ((207 : ℤ) : ℝ) / ((300 : ℕ) : ℝ) = 69 / 100 := by norm_num
  rwa [heq]

theorem two07_div_300_le {x : ℝ} (h : 69 / 100 ≤ x) : ((207 : ℤ) : ℝ) / ((300 : ℕ) : ℝ) ≤ x := by
  have heq : ((207 : ℤ) : ℝ) / ((300 : ℕ) : ℝ) = 69 / 100 := by norm_num
  rwa [heq]

theorem le_250_div_300 {x : ℝ} (h : x ≤ 5 / 6) : x ≤ ((250 : ℤ) : ℝ) / ((300 : ℕ) : ℝ) := by
  have heq : ((250 : ℤ) : ℝ) / ((300 : ℕ) : ℝ) = 5 / 6 := by norm_num
  rwa [heq]

theorem seven00_div_1300_le {x : ℝ} (h : 7 / 13 ≤ x) : ((700 : ℤ) : ℝ) / ((1300 : ℕ) : ℝ) ≤ x := by
  have heq : ((700 : ℤ) : ℝ) / ((1300 : ℕ) : ℝ) = 7 / 13 := by norm_num
  rwa [heq]

theorem le_897_div_1300 {x : ℝ} (h : x ≤ 69 / 100) : x ≤ ((897 : ℤ) : ℝ) / ((1300 : ℕ) : ℝ) := by
  have heq : ((897 : ℤ) : ℝ) / ((1300 : ℕ) : ℝ) = 69 / 100 := by norm_num
  rwa [heq]

theorem eight97_div_1300_le {x : ℝ} (h : 69 / 100 ≤ x) : ((897 : ℤ) : ℝ) / ((1300 : ℕ) : ℝ) ≤ x := by
  have heq : ((897 : ℤ) : ℝ) / ((1300 : ℕ) : ℝ) = 69 / 100 := by norm_num
  rwa [heq]

theorem le_1000_div_1300 {x : ℝ} (h : x ≤ 10 / 13) : x ≤ ((1000 : ℤ) : ℝ) / ((1300 : ℕ) : ℝ) := by
  have heq : ((1000 : ℤ) : ℝ) / ((1300 : ℕ) : ℝ) = 10 / 13 := by norm_num
  rwa [heq]

theorem hasDerivAt_affine (a b x : ℝ) :
    HasDerivAt (fun y : ℝ => a + b * y) b x := by
  have h := (hasDerivAt_const x a).fun_add ((hasDerivAt_id' x).const_mul b)
  convert h using 1; ring

theorem hasDerivAt_sub_mul (a b x : ℝ) :
    HasDerivAt (fun y : ℝ => a - b * y) (-b) x := by
  have h := (hasDerivAt_const x a).fun_sub ((hasDerivAt_id' x).const_mul b)
  convert h using 1; ring

theorem hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (c * y)) (c * Real.exp (c * x)) x := by
  have h := ((hasDerivAt_id' x).const_mul c).exp
  convert h using 1; ring

theorem chi1_eq_neg {H : ℝ} (h : H ≤ 0) : chi1 H = Real.exp H := by
  unfold chi1; split_ifs; rfl

theorem chi1_eq_mid {H : ℝ} (h0 : 0 ≤ H) (h1 : H ≤ 1) : chi1 H = 1 + H := by
  by_cases h : H = 0
  · subst h; unfold chi1; norm_num
  · have hpos : 0 < H := lt_of_le_of_ne h0 (Ne.symm h)
    unfold chi1; split_ifs <;> linarith

theorem chi1_eq_hi {H : ℝ} (h1 : 1 ≤ H) : chi1 H = 2 * H * Real.exp (1 - H) := by
  by_cases h : H = 1
  · subst h; unfold chi1; norm_num
  · have hgt : 1 < H := lt_of_le_of_ne h1 (Ne.symm h)
    unfold chi1; split_ifs <;> linarith

theorem chi1_le_one_add {H : ℝ} (hH : 0 ≤ H) : chi1 H ≤ 1 + H := by
  by_cases h1 : H ≤ 1
  · rw [chi1_eq_mid hH h1]
  · rw [chi1_eq_hi (le_of_not_ge h1)]
    have hexp : H ≤ Real.exp (H - 1) := by
      have := Real.add_one_le_exp (H - 1); linarith
    have hmul : 2 * H ≤ (1 + H) * Real.exp (H - 1) := by
      have h1' : H * (1 + H) ≤ (1 + H) * Real.exp (H - 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ 1 + H)]
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.exp_pos (1 - H)))
    have hR : (1 + H) * Real.exp (H - 1) * Real.exp (1 - H) = 1 + H := by
      rw [mul_assoc, ← Real.exp_add]
      have : H - 1 + (1 - H) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    rw [hR] at h2
    exact h2

theorem chi1_le_two {H : ℝ} (hH : 0 ≤ H) : chi1 H ≤ 2 := by
  by_cases h1 : H ≤ 1
  · rw [chi1_eq_mid hH h1]; linarith
  · rw [chi1_eq_hi (le_of_not_ge h1)]
    have hexp : H ≤ Real.exp (H - 1) := by
      have := Real.add_one_le_exp (H - 1); linarith
    have hmul := mul_le_mul_of_nonneg_right (by linarith : 2 * H ≤ 2 * Real.exp (H - 1))
      (le_of_lt (Real.exp_pos (1 - H)))
    have hR : 2 * Real.exp (H - 1) * Real.exp (1 - H) = 2 := by
      rw [mul_assoc, ← Real.exp_add]
      have : H - 1 + (1 - H) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    rw [hR] at hmul
    exact hmul

theorem chi1_ge_three_ub {H : ℝ} (hH : 3 ≤ H) : chi1 H ≤ 6 / 7 := by
  rw [chi1_eq_hi (by linarith)]
  set u := H - 1
  set s := H - 3
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hu_eq : u = s + 2 := by dsimp [u, s]; ring
  have hH_eq : H = s + 3 := by dsimp [s]; ring
  have hD5 := exp_ge_D5 hu0
  have hpoly : 2 * H ≤ (6 / 7) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) := by
    have hid : (6 / 7) * (1 + (s + 2) + (s + 2) ^ 2 / 2 + (s + 2) ^ 3 / 6 +
        (s + 2) ^ 4 / 24 + (s + 2) ^ 5 / 120) - 2 * (s + 3) =
        8 / 35 + 4 * s + (19 / 7) * s ^ 2 + (5 / 7) * s ^ 3 +
          (3 / 28) * s ^ 4 + (1 / 140) * s ^ 5 := by ring
    have hnn : 0 ≤ 8 / 35 + 4 * s + (19 / 7) * s ^ 2 + (5 / 7) * s ^ 3 +
        (3 / 28) * s ^ 4 + (1 / 140) * s ^ 5 := by positivity
    rw [hu_eq, hH_eq]; exact le_of_sub_nonneg_eq hid hnn
  have hle : 2 * H ≤ (6 / 7) * Real.exp u := le_trans hpoly (mul_le_mul_of_nonneg_left hD5 (by norm_num))
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (1 - H)))
  have hR : (6 / 7) * Real.exp u * Real.exp (1 - H) = 6 / 7 := by
    rw [mul_assoc, ← Real.exp_add]
    have : u + (1 - H) = 0 := by dsimp [u]; ring
    rw [this, Real.exp_zero, mul_one]
  rw [hR] at hmul
  exact hmul

theorem psiB_le_chi1_of_le_third {H b : ℝ} (hb0 : 0 ≤ b) (hH_hi : H ≤ 1 / 3) :
    psiB H b ≤ chi1 H := by
  unfold psiB
  by_cases hH0 : H ≤ 0
  · rw [chi1_eq_neg hH0]
    have h1 : 1 + H - b ≤ Real.exp (H - b) := by
      have := Real.add_one_le_exp (H - b); linarith
    have h2 : Real.exp ((3 / 4) * b) * (1 + H - b) ≤ Real.exp ((3 / 4) * b) * Real.exp (H - b) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at h2
    exact le_trans h2 (Real.exp_le_exp.mpr (by linarith))
  · have hH_ge : 0 ≤ H := le_of_not_ge hH0
    rw [chi1_eq_mid hH_ge (by linarith)]
    have h1 : 1 - (3 / 4) * b ≤ Real.exp (-(3 / 4) * b) := by
      have := Real.add_one_le_exp (-(3 / 4) * b); linarith
    have h2 : 1 + H - b ≤ (1 + H) * (1 - (3 / 4) * b) := by nlinarith
    have h3 : 1 + H - b ≤ (1 + H) * Real.exp (-(3 / 4) * b) :=
      le_trans h2 (mul_le_mul_of_nonneg_left h1 (by linarith))
    have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos ((3 / 4) * b)))
    have hR : Real.exp ((3 / 4) * b) * ((1 + H) * Real.exp (-(3 / 4) * b)) = 1 + H := by
      have : Real.exp ((3 / 4) * b) * ((1 + H) * Real.exp (-(3 / 4) * b)) =
          (1 + H) * (Real.exp ((3 / 4) * b) * Real.exp (-(3 / 4) * b)) := by ring
      rw [this, ← Real.exp_add]
      have hz : (3 / 4) * b + -(3 / 4) * b = 0 := by ring
      rw [hz, Real.exp_zero, mul_one]
    rwa [hR] at h4

theorem psiB_le_phiB {H b : ℝ} (hHb : H ≤ 1 - b) (_hH_lo : 1 / 3 ≤ H) :
    psiB H b ≤ phiB H := by
  unfold psiB phiB
  split_ifs with h23
  · have h1 : (3 / 4) * (1 + H - b) ≤ Real.exp ((3 / 4) * (1 + H - b) - 1) := by
      have := Real.add_one_le_exp ((3 / 4) * (1 + H - b) - 1); linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos ((3 / 4) * b)))
    rw [← Real.exp_add] at hmul
    have hexp : (3 / 4) * b + ((3 / 4) * (1 + H - b) - 1) = (3 / 4) * (H - 1 / 3) := by ring
    rw [hexp] at hmul
    linarith
  · set t := 1 - H - b
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have h1 : 1 + (3 / 4) * t ≤ Real.exp ((3 / 4) * t) := by
      have := Real.add_one_le_exp ((3 / 4) * t); linarith
    have h2 : 1 + H - b ≤ 2 * H * (1 + (3 / 4) * t) := by dsimp [t]; nlinarith
    have h3 : 1 + H - b ≤ 2 * H * Real.exp ((3 / 4) * t) :=
      le_trans h2 (mul_le_mul_of_nonneg_left h1 (by linarith))
    have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos ((3 / 4) * b)))
    have hR : Real.exp ((3 / 4) * b) * (2 * H * Real.exp ((3 / 4) * t)) =
        2 * H * Real.exp ((3 / 4) * (1 - H)) := by
      have : Real.exp ((3 / 4) * b) * (2 * H * Real.exp ((3 / 4) * t)) =
          2 * H * (Real.exp ((3 / 4) * b) * Real.exp ((3 / 4) * t)) := by ring
      rw [this, ← Real.exp_add]
      have hexp : (3 / 4) * b + (3 / 4) * t = (3 / 4) * (1 - H) := by dsimp [t]; ring
      rw [hexp]
    rwa [hR] at hmul

theorem phiB_le_two {H : ℝ} (h1 : 1 / 3 ≤ H) (h2 : H ≤ 1) : phiB H ≤ 2 := by
  unfold phiB
  split_ifs with h23
  · have hexp := exp_le_deg3_on_quarter (by linarith : 0 ≤ (3 / 4) * (H - 1 / 3))
      (by linarith : (3 / 4) * (H - 1 / 3) ≤ 1 / 4)
    nlinarith [sq_nonneg ((3 / 4) * (H - 1 / 3))]
  · set t := 1 - H
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have hexp := exp_le_deg3_on_quarter (by linarith : 0 ≤ (3 / 4) * (1 - H))
      (by linarith : (3 / 4) * (1 - H) ≤ 1 / 4)
    have hmul := mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ 2 * H)
    have hid : 2 - 2 * H * (1 + (3 / 4) * (1 - H) + ((3 / 4) * (1 - H)) ^ 2 / 2 +
        ((3 / 4) * (1 - H)) ^ 3 / 5) =
        t * (1 / 2 + (15 / 16) * t + (63 / 160) * t ^ 2 + (27 / 160) * t ^ 3) := by
      dsimp [t]; ring
    have hnn : 0 ≤ t * (1 / 2 + (15 / 16) * t + (63 / 160) * t ^ 2 + (27 / 160) * t ^ 3) := by
      positivity
    exact le_trans hmul (le_of_sub_nonneg_eq hid hnn)

private def r1A_lo_poly : List (List ℤ) := [[0, 0, 4761], [0, -2760, -13800], [3600, -7040, 10000], [0, 16000]]
private def r1A_lo_cert : Cert2D := .leaf

private def r1A_hi_discr_poly : List ℤ := [4761, -16560, 10560, 12000, -8000]
private def r1A_hi_discr_cert : Cert1D := .split .leaf (.split .leaf .leaf)

private def phiB_rat1_poly : List ℤ := [-7019, 404856, -465750, -108000, -30375]
private def phiB_rat1_cert : Cert1D := .leaf

private def phiB_rat2_poly : List ℤ := [363968, -1125657, 1113000, -407250, 90000, -10125]
private def phiB_rat2_cert : Cert1D := .split (.split .leaf (.split (.split .leaf .leaf) .leaf)) .leaf

private def r1B_wexc_poly : List (List ℤ) :=
  [[19845000, -245133000, 5399900100, 3039100020, 611385003, 75816000, 5248800],
   [0, 10994697000, -14255677800, -19084928940, -5377944348, -884520000, -73483200],
   [0, -6079920000, -16199943900, 35411620860, 17071788258, 4127760000, 428652000],
   [0, -42559440000, 34047552000, -10518595780, -21874576668, -9631440000, -1333584000],
   [0, 0, 29791608000, -9930536000, 6801848123, 11236680000, 2333772000],
   [0, 0, 0, -13902750400, 1390275040, -5243784000, -2178187200],
   [0, 0, 0, 0, 4865962640, 0, 847072800]]
private def r1B_wexc_cert : Cert2D := .splitY (.splitY .leaf .leaf) .leaf

private def phiB_q_mid_poly : List ℤ := [704, -1584, -132, -27]
private def phiB_q_mid_cert : Cert1D := .leaf

private def phiB_q_hi_poly : List ℤ := [176, 396, 105, 27]
private def phiB_q_hi_cert : Cert1D := .leaf

private def r1B_1_poly : List (List ℤ) :=
  [[49028000, 107000000, 22898000, -3675129], [-60000000, -364200000, -197094000, 23562042],
   [-78000000, -76800000, 530853000, -28520529], [0, 720000000, -347400000, -61427700],
   [0, 0, -270000000, 75330000], [0, 0, 0, 81000000]]
private def r1B_1_cert : Cert2D := .leaf

private def r1B_2_poly : List (List ℤ) :=
  [[175250871, -9274713, 266413, 1029], [-597731958, 416473674, -23091474, -130242],
   [347532471, -819288513, 511349613, 5406429], [311172300, 234863100, -476243100, -69792300],
   [-194670000, 233010000, 117990000, -156330000], [81000000, -243000000, 243000000, -81000000]]
private def r1B_2_cert : Cert2D := .leaf

private def r1B_3_poly : List (List ℤ) :=
  [[44601, -109300, 182500, -22500], [-166800, 255000, -105000, -45000], [147500, -157500, -52500, -22500]]
private def r1B_3_cert : Cert2D := .leaf

private def r1B_4a_poly : List (List ℤ) :=
  [[33205600000, 1855000000, 162190000, -1131900, 7203],
   [-37200000000, -82230000000, -13675620000, 143266200, -1220394],
   [-70200000000, 112695000000, 278609190000, -5947071900, 76917603],
   [0, 184500000000, 406098000000, 76771530000, -2110474800],
   [0, 0, 207900000000, 171963000000, 19843380000],
   [0, 0, 0, 89100000000, 46332000000], [0, 0, 0, 0, 24300000000]]
private def r1B_4a_cert : Cert2D := .leaf

private def r1B_4b_poly : List (List ℤ) :=
  [[3913518367, 3212209832, 3960840302, -287423568, 24935067],
   [-14773730466, -13107421536, 32643647404, -3678108336, 371612934],
   [35026003967, -118501752568, 96230733902, -18580225968, 2225240667],
   [73917672800, -173236401200, 139503166800, -46967821200, 6783382800],
   [44411820000, -129188280000, 136093920000, -62270280000, 10952820000],
   [15048000000, -53892000000, 71388000000, -41292000000, 8748000000],
   [2700000000, -10800000000, 16200000000, -10800000000, 2700000000]]
private def r1B_4b_cert : Cert2D := .leaf

private def r1B_4c_poly : List (List ℤ) :=
  [[252101, -798050, 861250, -213750, 33750], [248200, -1122500, 1252500, -427500, 67500],
   [355000, -846250, 626250, -213750, 33750]]
private def r1B_4c_cert : Cert2D := .leaf

private def r1B_5_poly : List (List ℤ) :=
  [[44871, -109300, 182500, -22500], [-166800, 255000, -105000, -45000], [147500, -157500, -52500, -22500]]
private def r1B_5_cert : Cert2D := .splitX .leaf .leaf

private def r1B_6_poly : List (List ℤ) :=
  [[252371, -798050, 861250, -213750, 33750], [248200, -1122500, 1252500, -427500, 67500],
   [355000, -846250, 626250, -213750, 33750]]
private def r1B_6_cert : Cert2D := .splitY (.splitY (.splitY .leaf .leaf) .leaf) .leaf

private def r2_A1_poly : List (List ℤ) :=
  [[81915, -282000, 337500], [1411830, -279000, 675000], [4683330, 1044000, 675000],
   [6669420, 2157600, 450000], [5555450, 1772720, 225000], [3320644, 952240, 90000],
   [1461160, 314080], [416880, 24480], [61920, 4320], [10368, 576], [1152]]
private def r2_A1_cert : Cert2D := .splitY .leaf .leaf

private def r2_A2_poly : List (List ℤ) :=
  [[3297960, 41529960, 76780980, 37365660, 12959415, 2943000, 337500],
   [43387920, 143971920, 213357960, 98683320, 32911830, 6891000, 675000],
   [153655920, 279655920, 287571960, 127657320, 41214330, 7950000, 675000],
   [222648480, 324715680, 252876240, 108503280, 34078620, 6052800, 450000],
   [181276080, 242086320, 164313240, 68506120, 21010290, 3433760, 225000],
   [104709216, 133334496, 84591408, 34408016, 10334724, 1552720, 90000],
   [42605760, 50351040, 29255520, 11042720, 3083400, 322720],
   [10592640, 11180160, 5883840, 2059200, 539280, 24480],
   [1589760, 1693440, 898560, 316800, 83520, 4320],
   [262656, 276480, 145152, 50688, 13248, 576], [27648, 27648, 13824, 4608, 1152]]
private def r2_A2_cert : Cert2D := .leaf

private def r2_B1_poly : List (List ℤ) :=
  [[383565, -177000, 375000, -1350000], [13070130, 4326000, -1140000, -3510000],
   [46127130, 17295000, -447000, -3213000], [66751220, 24839800, 1562600, -1344600],
   [55871470, 18850160, 1533520, -349920], [33449604, 9875720, 781240, -68040],
   [14733160, 3239160, -22680, -9720], [4208800, 244800], [619200, 43200], [103680, 5760], [11520]]
private def r2_B1_cert : Cert2D := .leaf

private def r2_B2_poly : List (List ℤ) :=
  [[12833565, -41502000, 41100000, -12825000, 2025000],
   [45440130, -103119000, 104745000, -33345000, 5265000],
   [75758130, -81058500, 96478500, -30523500, 4819500],
   [79151420, -16319900, 42124700, -12773700, 2016900],
   [59098510, 8138720, 12089440, -3324240, 524880],
   [34077084, 7792940, 2833780, -646380, 102060],
   [14822800, 2941620, 270540, -92340, 14580],
   [4208800, 244800], [619200, 43200], [103680, 5760], [11520]]
private def r2_B2_cert : Cert2D := .splitY (.splitY (.splitY .leaf .leaf) .leaf) .leaf

def r3B_comp_poly : List (List ℤ) :=
  [[4800000000, 18240000000, 32256000000, 35280000000, 26260080000, 13829760000, 5163110400, 1327080720, 214944723, 17294403],
   [-13440000000, -58016000000, -94371200000, -68673920000, -12605936000, 16059260000, 13786542000, 4705960000, 705894000],
   [18080000000, 56032000000, 44406400000, -39020960000, -101363388000, -88112192000, -42029848000, -11217472000, -1411788000],
   [-8240000000, -16496000000, 27940800000, 115956880000, 143605414000, 89588856000, 31894884000, 6857256000, 705894000]]
private def r3B_comp_cert : Cert2D := .splitX .leaf (.splitX (.splitX .leaf .leaf) .leaf)

def r3B_tail_rows : List (List ℤ) :=
  [[15206973238092, 24963988896000, -94524540928000, 79606265344000],
   [28683275393715, 59129733712000, -190586700032000, 148920495616000],
   [24296202193032, 58116713914000, -166697138624000, 121168805952000],
   [12129440669892, 31617323080000, -82894741040000, 56171582560000],
   [3933074274864, 10539017314000, -25702424748000, 16275773494000],
   [859087101474, 2220955184000, -5099375120000, 3027029880000],
   [126421581720, 290496990000, -633367336000, 353782548000],
   [12089140644, 21647416000, -45100384000, 23798712000],
   [681893604, 705894000, -1411788000, 705894000], [17294403]]

def r4a_s1_poly : List (List ℤ) := [[4608, 6400, 4000], [0, 31360, -24000, 5000], [0, 0, 19600, -35000, 15625]]
private def r4a_s1_cert : Cert2D := .leaf

def r4a_s2_poly : List (List ℤ) := [[4000, 5000, 15625], [6400, -24000, -35000], [4608, 31360, 19600]]
private def r4a_s2_cert : Cert2D := .splitX .leaf .leaf

def r4b_comp_poly : List (List ℤ) :=
  [[33750, 221250, -1875, -112500, 46875], [645000, 1027500, 112500, -401250, 93750],
   [2159250, 2030250, 424125, -591000, 93750], [3082100, 2365300, 650450, -532200, 62500],
   [2560920, 1905560, 609840, -342940, 31250], [1527400, 1163680, 409860, -171980, 12500],
   [668180, 551140, 214890, -60680], [188440, 176200, 81980, -6120],
   [30960, 28800, 13320, -1080], [5184, 4896, 2304, -144], [576, 576, 288]]
private def r4b_comp_cert : Cert2D := .leaf

def r4c_s1_poly : List (List ℤ) :=
  [[390625, -3125000, 17500000], [11328125, -107187500, 355000000, 33750000],
   [0, 288437500, -2158875000, 4841500000, 981625000],
   [0, 0, 3102625000, -17144925000, 23829550000, 10426920000],
   [0, 0, 0, 18412175000, -71039547500, 55916420000, 38552416000],
   [0, 0, 0, 0, 66168922500, -168735700000, 70719936000, 70930204800],
   [0, 0, 0, 0, 0, 149314760000, -240885568000, 55736128000, 77540006880],
   [0, 0, 0, 0, 0, 0, 212632560000, -208039104000, 22127616000, 49017279360],
   [0, 0, 0, 0, 0, 0, 0, 182860160000, -86359168000, 0, 13282101504],
   [0, 0, 0, 0, 0, 0, 0, 0, 75295360000]]
private def r4c_s1_cert : Cert2D := .splitY .leaf .leaf

def r4c_s2_poly : List (List ℤ) :=
  [[17500000, 33750000, 981625000, 10426920000, 38552416000, 70930204800, 77540006880, 49017279360, 13282101504],
   [-3125000, 355000000, 4841500000, 23829550000, 55916420000, 70719936000, 55736128000, 22127616000],
   [390625, -107187500, -2158875000, -17144925000, -71039547500, -168735700000, -240885568000, -208039104000, -86359168000],
   [0, 11328125, 288437500, 3102625000, 18412175000, 66168922500, 149314760000, 212632560000, 182860160000, 75295360000]]
private def r4c_s2_cert : Cert2D := .leaf

def r4c_tail_rows : List (List ℤ) :=
  [[1670846350516224, -3149179456000000, 5446816972800000, -2900321600000000],
   [2882505890734080, -4631335462400000, 8107335992320000, -4332706880000000],
   [2252380112916480, -2993182634240000, 5297053960192000, -2838098464000000],
   [1049644253952000, -1110561524800000, 1984815600128000, -1065314075200000],
   [323033389996800, -258782721960000, 466632380800000, -250768190760000],
   [68597416161792, -38788058960000, 70504628880000, -37926854560000],
   [10179030664320, -3652785360000, 6687555280000, -3600923760000],
   [1042198036320, -197650320000, 364189168000, -196305760000],
   [70465868550, -4705960000, 8720432000, -4705960000], [2841223350], [51883209]]

def p2_35_1_a_poly : List (List ℤ) :=
  [[-38400, -26496, 71415], [12800, 5832, -207000], [274800, 33952, 150000], [-230400, -139776], [0, 230400]]
private def p2_35_1_a_cert : Cert2D := .leaf

def p2_35_1_b_poly : List (List ℤ) :=
  [[32595, 261330, 135501], [-941840, 304840, 874200], [2293760, -1765760, 1410000],
   [-1850880, -453120], [1152000, -1152000]]
private def p2_35_1_b_cert : Cert2D := .splitY (.splitY .leaf .leaf) .leaf

def p2_35_1_c_poly : List (List ℤ) :=
  [[61113, -551400, 705000], [-423400, 542000], [1017000, -48000], [-576000, -576000]]
private def p2_35_1_c_cert : Cert2D := .splitY (.splitY .leaf (.splitY .leaf .leaf)) .leaf

def p2_35_1_13_poly : List (List ℤ) :=
  [[1717704, 14154504, 24503652, 14000684, 5428371, 1458200, 235000],
   [948800, 14628800, 23498400, 10112800, 3098200, 570000],
   [7752000, 7752000, 4260000, 1420000, 355000], [-9216000, -9216000]]
private def p2_35_1_13_cert : Cert2D := .leaf

def p2_35_1_n1_poly : List (List ℤ) :=
  [[-192, 0, 150, 150, 375], [64, 300, -900, -1050], [1374, 1470, 735], [-1152]]
private def p2_35_1_n1_cert : Cert2D := .leaf

def p2_35_1_n2_poly : List (List ℤ) :=
  [[-192, 0, 150, 350, 175, 125], [64, 300, -900, -650, -350], [1374, 1470, 735, 245], [-1152]]
private def p2_35_1_n2_cert : Cert2D := .leaf

def p2_35_1_Bm_poly : List (List ℤ) :=
  [[63579, -486300, 582300, -78300], [-550000, 910200, -306600, -131400],
   [1075200, -37800, -12600, -5400], [-597600, -453600, -151200, -64800]]
private def p2_35_1_Bm_cert : Cert2D := .leaf

def p2_35_1_Bh_poly : List (List ℤ) :=
  [[785679, -2883150, 2944350, -743850, 117450], [661800, -3112100, 3657300, -1248300, 197100],
   [1125000, -203100, 150300, -51300, 8100], [0, -2437200, 1803600, -615600, 97200]]
private def p2_35_1_Bh_cert : Cert2D := .leaf

def p2_35_2_0_poly : List (List ℤ) :=
  [[252371, 48200, 235000], [248200, 570000], [-2257480, -2612480],
   [2941440, 2941440], [-1405440, -1405440], [276480, 276480]]
private def p2_35_2_0_cert : Cert2D :=
  .splitY (.splitY .leaf (.splitY (.splitY (.splitX .leaf .leaf) (.splitX (.splitX .leaf .leaf) .leaf)) (.splitX .leaf .leaf))) .leaf

def p2_35_2_13_poly : List (List ℤ) :=
  [[12853704, 25290504, 24503652, 14000684, 5428371, 1458200, 235000],
   [19636800, 33316800, 23498400, 10112800, 3098200, 570000],
   [-116879040, -116879040, 4260000, 1420000, 355000],
   [141189120, 141189120], [-67461120, -67461120], [13271040, 13271040]]
private def p2_35_2_13_cert : Cert2D := .leaf

def p2_35_2_n1_poly : List (List ℤ) :=
  [[10000, 0, 1250, 1250, 3125], [20000, 2500, -7500, -8750], [-118374, 12250, 6125],
   [147072], [-70272], [13824]]
private def p2_35_2_n1_cert : Cert2D := .leaf

def p2_35_2_n2_poly : List (List ℤ) :=
  [[30000, 0, 3750, 8750, 4375, 3125], [60000, 7500, -22500, -16250, -8750],
   [-355122, 36750, 18375, 6125], [441216], [-210816], [41472]]
private def p2_35_2_n2_cert : Cert2D := .leaf

def p2_35_2_Bm_poly : List (List ℤ) :=
  [[261893, 20600, 255000], [220600, 610000], [-2335448, -2057328, -685776, -293904],
   [3051744, 2316384, 772128, 330912], [-1458144, -1106784, -368928, -158112],
   [286848, 217728, 72576, 31104]]
private def p2_35_2_Bm_cert : Cert2D := .leaf

def p2_35_2_Bh_poly : List (List ℤ) :=
  [[261893, 20600, 255000], [220600, 610000], [375000, -11054056, 8180328, -2792088, 440856],
   [0, 12445968, -9210384, 3143664, -496368], [0, -5946768, 4400784, -1502064, 237168],
   [0, 1169856, -865728, 295488, -46656]]
private def p2_35_2_Bh_cert : Cert2D := .leaf

def p2_1320_1_a_poly : List (List ℤ) :=
  [[-37122400, -25614456, 60345675], [108326400, 76884616, -174915000],
   [7503600, -223865616, 126750000], [-28121600, 221522496], [-68546400, -19175416], [0, 68546400]]
private def p2_1320_1_a_cert : Cert2D := .leaf

def p2_1320_1_b_poly : List (List ℤ) :=
  [[-2391181, 42715706, 32644209], [10296016, 77071784, 210607800],
   [-89612016, -270560784, 339690000], [193400896, -249644096],
   [-87721816, -49370984], [68546400, -68546400]]
private def p2_1320_1_b_cert : Cert2D := .splitY (.splitY (.splitY .leaf .leaf) .leaf) .leaf

def p2_1320_1_c_poly : List (List ℤ) :=
  [[32129167, -165489800, 169845000], [-92765400, 241753200], [110221800, -120463200],
   [-14060800, -14060800], [-34273200, -34273200]]
private def p2_1320_1_c_cert : Cert2D := .splitY (.splitY (.splitY .leaf (.splitY .leaf .leaf)) .leaf) .leaf

def p2_1320_1_13_poly : List (List ℤ) :=
  [[291874936, 2645166136, 4817678268, 2903947956, 1163730789, 324513800, 56615000],
   [1191902400, 4315022400, 4908165600, 2156575200, 669273800, 130130000],
   [-81931200, -81931200, 922740000, 307580000, 76895000],
   [-224972800, -224972800], [-548371200, -548371200]]
private def p2_1320_1_13_cert : Cert2D := .leaf

def p2_1320_1_n1_poly : List (List ℤ) :=
  [[-185612, 0, 126750, 126750, 316875], [541632, 253500, -760500, -887250],
   [37518, 1242150, 621075], [-140608], [-342732]]
private def p2_1320_1_n1_cert : Cert2D := .leaf

def p2_1320_1_n2_poly : List (List ℤ) :=
  [[-185612, 0, 126750, 295750, 147875, 105625], [541632, 253500, -760500, -549250, -295750],
   [37518, 1242150, 621075, 207025], [-140608], [-342732]]
private def p2_1320_1_n2_cert : Cert2D := .leaf

def p2_1320_2_0_poly : List (List ℤ) :=
  [[899943, -269400, 1005000], [330600, 2310000], [-7404532, -8769532],
   [11183328, 11183328], [-6720792, -6720792], [2249728, 2249728], [-342732, -342732]]
private def p2_1320_2_0_cert : Cert2D :=
  .splitY (.splitY (.splitY .leaf (.splitY (.splitX .leaf .leaf) (.splitX .leaf .leaf))) .leaf) .leaf

def p2_1320_2_13_poly : List (List ℤ) :=
  [[13084344, 27009144, 28506972, 17183124, 6885981, 1920200, 335000],
   [21124800, 39604800, 29042400, 12760800, 3960200, 770000],
   [-129392512, -129392512, 5460000, 1820000, 455000],
   [178933248, 178933248], [-107532672, -107532672], [35995648, 35995648], [-5483712, -5483712]]
private def p2_1320_2_13_cert : Cert2D := .leaf

def p2_1320_2_n1_poly : List (List ℤ) :=
  [[150000, 0, 18750, 18750, 46875], [300000, 37500, -112500, -131250],
   [-2008633, 183750, 91875], [2795832], [-1680198], [562432], [-85683]]
private def p2_1320_2_n1_cert : Cert2D := .leaf

def p2_1320_2_n2_poly : List (List ℤ) :=
  [[150000, 0, 18750, 43750, 21875, 15625], [300000, 37500, -112500, -81250, -43750],
   [-2008633, 183750, 91875, 30625], [2795832], [-1680198], [562432], [-85683]]
private def p2_1320_2_n2_cert : Cert2D := .leaf

private theorem chk_r1A_lo : check2DCert r1A_lo_poly 50 69 100 0 1 1 r1A_lo_cert = true := by decide
private theorem chk_r1A_hi_discr : check1DCert r1A_hi_discr_poly 0 1 1 r1A_hi_discr_cert = true := by decide
private theorem chk_phiB_rat1 : check1DCert phiB_rat1_poly 1 2 3 phiB_rat1_cert = true := by decide
private theorem chk_phiB_rat2 : check1DCert phiB_rat2_poly 2 3 3 phiB_rat2_cert = true := by decide
private theorem chk_r1B_wexc : check2DCert r1B_wexc_poly 0 3 7 0 1 1 r1B_wexc_cert = true := by decide
private theorem chk_phiB_q_mid : check1DCert phiB_q_mid_poly 0 1 3 phiB_q_mid_cert = true := by decide
private theorem chk_phiB_q_hi : check1DCert phiB_q_hi_poly 0 1 3 phiB_q_hi_cert = true := by decide
private theorem chk_r1B_1 : check2DCert r1B_1_poly 0 107 300 0 1 1 r1B_1_cert = true := by decide
private theorem chk_r1B_2 : check2DCert r1B_2_poly 0 107 300 0 1 1 r1B_2_cert = true := by decide
private theorem chk_r1B_3 : check2DCert r1B_3_poly 749 900 2100 1 2 3 r1B_3_cert = true := by decide
private theorem chk_r1B_4a : check2DCert r1B_4a_poly 0 7 300 0 1 1 r1B_4a_cert = true := by decide
private theorem chk_r1B_4b : check2DCert r1B_4b_poly 0 7 300 0 1 1 r1B_4b_cert = true := by decide
private theorem chk_r1B_4c : check2DCert r1B_4c_poly 49 900 2100 2 3 3 r1B_4c_cert = true := by decide
private theorem chk_r1B_5 : check2DCert r1B_5_poly 3 7 7 1 2 3 r1B_5_cert = true := by decide
private theorem chk_r1B_6 : check2DCert r1B_6_poly 3 7 7 2 3 3 r1B_6_cert = true := by decide
private theorem chk_r2_A1 : check2DCert r2_A1_poly 0 6 5 0 1 1 r2_A1_cert = true := by decide
private theorem chk_r2_A2 : check2DCert r2_A2_poly 0 6 5 0 2 1 r2_A2_cert = true := by decide
private theorem chk_r2_B1 : check2DCert r2_B1_poly 0 6 5 1 2 3 r2_B1_cert = true := by decide
private theorem chk_r2_B2 : check2DCert r2_B2_poly 0 6 5 2 3 3 r2_B2_cert = true := by decide
theorem chk_r3B_comp : check2DCert r3B_comp_poly 0 1 1 0 3 1 r3B_comp_cert = true := by decide
theorem chk_r3B_tail : checkTailBox r3B_tail_rows 0 1 1 = true := by decide
theorem chk_r4a_s1 : check2DCert r4a_s1_poly 0 1 1 0 1 1 r4a_s1_cert = true := by decide
theorem chk_r4a_s2 : check2DCert r4a_s2_poly 0 1 1 0 1 1 r4a_s2_cert = true := by decide
theorem chk_r4b_comp : check2DCert r4b_comp_poly 0 6 5 0 5 4 r4b_comp_cert = true := by decide
theorem chk_r4c_s1 : check2DCert r4c_s1_poly 0 1 1 0 1 1 r4c_s1_cert = true := by decide
theorem chk_r4c_s2 : check2DCert r4c_s2_poly 0 1 1 0 1 1 r4c_s2_cert = true := by decide
theorem chk_r4c_tail : checkTailBox r4c_tail_rows 0 1 1 = true := by decide
theorem chk_p2_35_1_a : check2DCert p2_35_1_a_poly 200 207 300 0 1 1 p2_35_1_a_cert = true := by decide
theorem chk_p2_35_1_b : check2DCert p2_35_1_b_poly 200 207 300 0 1 1 p2_35_1_b_cert = true := by decide
theorem chk_p2_35_1_c : check2DCert p2_35_1_c_poly 207 250 300 0 1 1 p2_35_1_c_cert = true := by decide
theorem chk_p2_35_1_13 : check2DCert p2_35_1_13_poly 4 5 6 0 2 1 p2_35_1_13_cert = true := by decide
theorem chk_p2_35_1_n1 : check2DCert p2_35_1_n1_poly 4 5 6 0 5 4 p2_35_1_n1_cert = true := by decide
theorem chk_p2_35_1_n2 : check2DCert p2_35_1_n2_poly 4 5 6 5 8 4 p2_35_1_n2_cert = true := by decide
theorem chk_p2_35_1_Bm : check2DCert p2_35_1_Bm_poly 4 5 6 1 2 3 p2_35_1_Bm_cert = true := by decide
theorem chk_p2_35_1_Bh : check2DCert p2_35_1_Bh_poly 4 5 6 2 3 3 p2_35_1_Bh_cert = true := by decide
theorem chk_p2_35_2_0 : check2DCert p2_35_2_0_poly 5 6 6 0 1 1 p2_35_2_0_cert = true := by decide
theorem chk_p2_35_2_13 : check2DCert p2_35_2_13_poly 5 6 6 0 2 1 p2_35_2_13_cert = true := by decide
theorem chk_p2_35_2_n1 : check2DCert p2_35_2_n1_poly 5 6 6 0 5 4 p2_35_2_n1_cert = true := by decide
theorem chk_p2_35_2_n2 : check2DCert p2_35_2_n2_poly 5 6 6 5 8 4 p2_35_2_n2_cert = true := by decide
theorem chk_p2_35_2_Bm : check2DCert p2_35_2_Bm_poly 5 6 6 1 2 3 p2_35_2_Bm_cert = true := by decide
theorem chk_p2_35_2_Bh : check2DCert p2_35_2_Bh_poly 5 6 6 2 3 3 p2_35_2_Bh_cert = true := by decide
theorem chk_p2_1320_1_a : check2DCert p2_1320_1_a_poly 700 897 1300 0 1 1 p2_1320_1_a_cert = true := by decide
theorem chk_p2_1320_1_b : check2DCert p2_1320_1_b_poly 700 897 1300 0 1 1 p2_1320_1_b_cert = true := by decide
theorem chk_p2_1320_1_c : check2DCert p2_1320_1_c_poly 897 1000 1300 0 1 1 p2_1320_1_c_cert = true := by decide
theorem chk_p2_1320_1_13 : check2DCert p2_1320_1_13_poly 7 10 13 0 2 1 p2_1320_1_13_cert = true := by decide
theorem chk_p2_1320_1_n1 : check2DCert p2_1320_1_n1_poly 7 10 13 0 5 4 p2_1320_1_n1_cert = true := by decide
theorem chk_p2_1320_1_n2 : check2DCert p2_1320_1_n2_poly 7 10 13 5 8 4 p2_1320_1_n2_cert = true := by decide
theorem chk_p2_1320_2_0 : check2DCert p2_1320_2_0_poly 10 13 13 0 1 1 p2_1320_2_0_cert = true := by decide
theorem chk_p2_1320_2_13 : check2DCert p2_1320_2_13_poly 10 13 13 0 2 1 p2_1320_2_13_cert = true := by decide
theorem chk_p2_1320_2_n1 : check2DCert p2_1320_2_n1_poly 10 13 13 0 5 4 p2_1320_2_n1_cert = true := by decide
theorem chk_p2_1320_2_n2 : check2DCert p2_1320_2_n2_poly 10 13 13 5 8 4 p2_1320_2_n2_cert = true := by decide

noncomputable def phiB_mid3 (H : ℝ) : ℝ :=
  (4 / 3) * (1 + (3 / 4) * (H - 1 / 3) + ((3 / 4) * (H - 1 / 3)) ^ 2 / 2 +
    ((3 / 4) * (H - 1 / 3)) ^ 3 / 5)

noncomputable def phiB_hi3 (H : ℝ) : ℝ :=
  2 * H * (1 + (3 / 4) * (1 - H) + ((3 / 4) * (1 - H)) ^ 2 / 2 + ((3 / 4) * (1 - H)) ^ 3 / 5)

noncomputable def phiB_mid4 (H : ℝ) : ℝ :=
  (4 / 3) * (1 + (3 / 4) * (H - 1 / 3) + ((3 / 4) * (H - 1 / 3)) ^ 2 / 2 +
    ((3 / 4) * (H - 1 / 3)) ^ 3 / 6 + ((3 / 4) * (H - 1 / 3)) ^ 4 / 22)

noncomputable def phiB_hi4 (H : ℝ) : ℝ :=
  2 * H * (1 + (3 / 4) * (1 - H) + ((3 / 4) * (1 - H)) ^ 2 / 2 +
    ((3 / 4) * (1 - H)) ^ 3 / 6 + ((3 / 4) * (1 - H)) ^ 4 / 22)

theorem phiB_le_mid3 {H : ℝ} (h1 : 1 / 3 ≤ H) (h2 : H ≤ 2 / 3) :
    phiB H ≤ phiB_mid3 H := by
  unfold phiB phiB_mid3; split_ifs with h
  · exact mul_le_mul_of_nonneg_left
      (exp_le_deg3_on_quarter (by linarith) (by linarith)) (by norm_num)
  · linarith

theorem phiB_le_hi3 {H : ℝ} (h1 : 2 / 3 ≤ H) (h2 : H ≤ 1) :
    phiB H ≤ phiB_hi3 H := by
  by_cases h : H = 2 / 3
  · subst h; unfold phiB phiB_hi3; norm_num
    have hexp := exp_le_deg3_on_quarter (x := 1 / 4) (by norm_num) (by norm_num)
    linarith
  · have hgt : 2 / 3 < H := lt_of_le_of_ne h1 (Ne.symm h)
    unfold phiB phiB_hi3; split_ifs with h23
    · linarith
    · exact mul_le_mul_of_nonneg_left
        (exp_le_deg3_on_quarter (by linarith) (by linarith)) (by linarith)

private theorem phiB_le_mid4 {H : ℝ} (h1 : 1 / 3 ≤ H) (h2 : H ≤ 2 / 3) :
    phiB H ≤ phiB_mid4 H := by
  unfold phiB phiB_mid4; split_ifs with h
  · exact mul_le_mul_of_nonneg_left
      (exp_le_deg4_on_quarter (by linarith) (by linarith)) (by norm_num)
  · linarith

private theorem phiB_le_hi4 {H : ℝ} (h1 : 2 / 3 ≤ H) (h2 : H ≤ 1) :
    phiB H ≤ phiB_hi4 H := by
  by_cases h : H = 2 / 3
  · subst h; unfold phiB phiB_hi4; norm_num
    have hexp := exp_le_deg4_on_quarter (x := 1 / 4) (by norm_num) (by norm_num)
    linarith
  · have hgt : 2 / 3 < H := lt_of_le_of_ne h1 (Ne.symm h)
    unfold phiB phiB_hi4; split_ifs with h23
    · linarith
    · exact mul_le_mul_of_nonneg_left
        (exp_le_deg4_on_quarter (by linarith) (by linarith)) (by linarith)

theorem phiB_le_517_500 {H : ℝ} (h1 : 1 / 3 ≤ H) (h2 : H ≤ 1) :
    phiB H ≤ (517 / 500) * (1 + H) := by
  by_cases h23 : H ≤ 2 / 3
  · have hnn := check1DCert_sound (x := H) (by decide) (by decide) chk_phiB_rat1
      (one_div_ofNat_le h1) (le_ofNat_div h23)
    have hid : eval1D phiB_rat1_poly H = 1584000 * ((517 / 500) * (1 + H) - phiB_mid4 H) := by
      dsimp only [phiB_rat1_poly, eval1D, phiB_mid4]; push_cast; ring
    rw [hid] at hnn
    exact le_trans (phiB_le_mid4 h1 h23) (le_of_scale_sub_nonneg (by positivity) hnn)
  · have hge : 2 / 3 ≤ H := le_of_not_ge h23
    have hnn := check1DCert_sound (x := H) (by decide) (by decide) chk_phiB_rat2
      (ofNat_div_le hge) (le_self_div_ofNat h2)
    have hid : eval1D phiB_rat2_poly H = 352000 * ((517 / 500) * (1 + H) - phiB_hi4 H) := by
      dsimp only [phiB_rat2_poly, eval1D, phiB_hi4]; push_cast; ring
    rw [hid] at hnn
    exact le_trans (phiB_le_hi4 hge h2) (le_of_scale_sub_nonneg (by positivity) hnn)

theorem phiB_le_quad {H : ℝ} (h1 : 1 / 3 ≤ H) (h2 : H ≤ 1) :
    phiB H ≤ 3 / 4 + 2 * H - (3 / 4) * H ^ 2 := by
  by_cases h23 : H ≤ 2 / 3
  · set s := H - 1 / 3
    have hs0 : 0 ≤ s := by dsimp [s]; linarith only [h1]
    have hs1 : s ≤ 1 / 3 := by dsimp [s]; linarith only [h23]
    have hnn := check1DCert_sound (x := s) (by decide) (by decide) chk_phiB_q_mid
      (zero_div_le hs0) (le_one_div_ofNat hs1)
    have hid : 3 / 4 + 2 * (1 / 3 + s) - (3 / 4) * (1 / 3 + s) ^ 2 - phiB_mid4 (1 / 3 + s) =
        s * (eval1D phiB_q_mid_poly s / 1408) := by
      dsimp only [phiB_q_mid_poly, eval1D, phiB_mid4]; push_cast; ring
    have hH_eq : H = 1 / 3 + s := by dsimp [s]; ring
    have hdiff : 0 ≤ 3 / 4 + 2 * H - (3 / 4) * H ^ 2 - phiB_mid4 H := by
      rw [hH_eq, hid]; exact mul_nonneg hs0 (div_nonneg hnn (by positivity))
    exact le_trans (phiB_le_mid4 h1 h23) (sub_nonneg.mp hdiff)
  · have hge : 2 / 3 ≤ H := le_of_not_ge h23
    set s := 1 - H
    have hs0 : 0 ≤ s := by dsimp [s]; linarith only [h2]
    have hs1 : s ≤ 1 / 3 := by dsimp [s]; linarith only [hge]
    have hnn := check1DCert_sound (x := s) (by decide) (by decide) chk_phiB_q_hi
      (zero_div_le hs0) (le_one_div_ofNat hs1)
    have hid : 3 / 4 + 2 * (1 - s) - (3 / 4) * (1 - s) ^ 2 - phiB_hi4 (1 - s) =
        s ^ 2 * (eval1D phiB_q_hi_poly s * 3 / 2816) := by
      dsimp only [phiB_q_hi_poly, eval1D, phiB_hi4]; push_cast; ring
    have hH_eq : H = 1 - s := by dsimp [s]; ring
    have hdiff : 0 ≤ 3 / 4 + 2 * H - (3 / 4) * H ^ 2 - phiB_hi4 H := by
      rw [hH_eq, hid]; exact mul_nonneg (sq_nonneg s) (div_nonneg (mul_nonneg hnn (by positivity)) (by positivity))
    exact le_trans (phiB_le_hi4 hge h2) (sub_nonneg.mp hdiff)

theorem hasDerivAt_gFactor (T w : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(7 / 5) * x) * (1 + T + x) ^ 2)
      (Real.exp (-(7 / 5) * w) * (1 + T + w) * (3 / 5 - (7 / 5) * (T + w))) w := by
  have hE : HasDerivAt (fun x : ℝ => Real.exp (-(7 / 5) * x))
      (-(7 / 5) * Real.exp (-(7 / 5) * w)) w := by
    have h1 : HasDerivAt (fun x : ℝ => -(7 / 5) * x) (-(7 / 5)) w := by
      simpa using (hasDerivAt_id w).const_mul (-(7 / 5) : ℝ)
    convert h1.exp using 1; ring
  have hP : HasDerivAt (fun x : ℝ => (1 + T + x) ^ 2) (2 * (1 + T + w)) w := by
    have h1 : HasDerivAt (fun x : ℝ => (1 + T) + x) 1 w := by
      simpa using (hasDerivAt_const w (1 + T)).fun_add (hasDerivAt_id w)
    convert h1.pow 2 using 1; ring
  convert hE.fun_mul hP using 1; ring

private theorem r1A_lo_id (T s : ℝ) :
    eval2D r1A_lo_poly T s =
      16000 * (1 + 2 * T + s * (69 / 100 - T) +
        (5 / 8) * (s * (69 / 100 - T) + (7 / 5) * T) ^ 2 -
        (1 + T) ^ 2 * (1 + s * (69 / 100 - T))) := by
  dsimp only [r1A_lo_poly, eval2D, eval1D]; push_cast; ring

private theorem r1A_hi_discr_id (T : ℝ) :
    eval1D r1A_hi_discr_poly T =
      -8000 * ((T ^ 2 - (3 / 4) * T + 69 / 100) ^ 2 +
        (9 / 2) * ((1 + T) ^ 2 - 1 - 2 * T - (49 / 40) * T ^ 2 - (1 / 2) * (T - 69 / 100) ^ 2)) := by
  dsimp only [r1A_hi_discr_poly, eval1D]; push_cast; ring

private theorem r1A_w0 {T H : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hH0 : 0 ≤ H) :
    (1 + T) ^ 2 * (1 + H) ≤ rhsCubicZero (1 / 2) T H := by
  unfold rhsCubicZero
  by_cases hTH : T + H ≤ 69 / 100
  · have hmax : 0 ≤ (1 / 2) * (max (T + H - 69 / 100) 0) ^ 2 := by positivity
    suffices h : (1 + T) ^ 2 * (1 + H) ≤ 1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 by
      linarith only [h, hmax]
    by_cases hT_half : T ≤ 1 / 2
    ·
      have hid : 1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 - (1 + T) ^ 2 * (1 + H) =
          (5 / 8) * (H - (T + 4 * T ^ 2) / 5) ^ 2 + (1 / 5) * T ^ 2 * (1 - 2 * T) * (T + 1) := by
        ring
      have hnn : 0 ≤ (5 / 8) * (H - (T + 4 * T ^ 2) / 5) ^ 2 +
          (1 / 5) * T ^ 2 * (1 - 2 * T) * (T + 1) := by
        have h1 : 0 ≤ 1 - 2 * T := by linarith only [hT_half]
        positivity
      linarith only [hid, hnn]
    · have hT_ge : 1 / 2 ≤ T := le_of_not_ge hT_half
      have hT_le : T ≤ 69 / 100 := by linarith only [hTH, hH0]
      obtain ⟨s, hs0, hs1, hHeq⟩ := exists_unit_param hH0 (by linarith only [hTH] : H ≤ 69 / 100 - T)
      have hnn := check2DCert_sound (x := T) (y := s)
        (by decide) (by decide) (by decide) (by decide) chk_r1A_lo
        (by norm_num; exact hT_ge) (le_ofNat_div hT_le)
        (zero_div_le hs0) (le_one_div_one hs1)
      rw [r1A_lo_id] at hnn
      have hH' : H = s * (69 / 100 - T) := by linarith only [hHeq]
      rw [hH']; linarith only [hnn]
  ·
    have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hTH])
    rw [hmax]
    set B := T ^ 2 - (3 / 4) * T + 69 / 100
    set C := (1 + T) ^ 2 - 1 - 2 * T - (49 / 40) * T ^ 2 - (1 / 2) * (T - 69 / 100) ^ 2
    have hnn := check1DCert_sound (x := T) (by decide) (by decide) chk_r1A_hi_discr
      (zero_div_le hT0) (le_one_div_one hT1)
    rw [r1A_hi_discr_id] at hnn
    have hdiscr : B ^ 2 + (9 / 2) * C ≤ 0 := by dsimp [B, C]; linarith only [hnn]
    have hid : 1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (1 / 2) * (T + H - 69 / 100) ^ 2 - (1 + T) ^ 2 * (1 + H) =
        (9 / 8) * (H - (4 / 9) * B) ^ 2 - (2 / 9) * (B ^ 2 + (9 / 2) * C) := by
      dsimp [B, C]; ring
    have hsq : 0 ≤ (9 / 8) * (H - (4 / 9) * B) ^ 2 := by positivity
    linarith only [hid, hsq, hdiscr]

theorem regime1_caseA {w T H : ℝ} (hw : 0 ≤ w) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hH0 : 0 ≤ H) :
    Real.exp (-2 * w) * (1 + T + w) ^ 2 * chi1 H ≤ rhsCubic (1 / 2) w T H := by
  have hchi : chi1 H ≤ 1 + H := chi1_le_one_add hH0
  have hmaxL : max (-(2 * T + H)) 0 = 0 := max_eq_right (by linarith only [hT0, hH0])
  suffices hmul : Real.exp (-(7 / 5) * w) * (1 + T + w) ^ 2 * (1 + H) -
      Real.exp ((3 / 5) * w) * (1 + 2 * T + H) ≤
      (5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (max (T + H - 69 / 100) 0) ^ 2 by
    have h1 : Real.exp (-2 * w) * (1 + T + w) ^ 2 * chi1 H ≤
        Real.exp (-2 * w) * (1 + T + w) ^ 2 * (1 + H) :=
      mul_le_mul_of_nonneg_left hchi (by positivity)
    refine le_trans h1 ?_
    unfold rhsCubic; rw [hmaxL, mul_zero, add_zero]
    have hsc := mul_le_mul_of_nonneg_left hmul (le_of_lt (Real.exp_pos (-(3 / 5) * w)))
    have hE1 : Real.exp (-(3 / 5) * w) * (Real.exp (-(7 / 5) * w) * (1 + T + w) ^ 2 * (1 + H)) =
        Real.exp (-2 * w) * (1 + T + w) ^ 2 * (1 + H) := by
      have : Real.exp (-(3 / 5) * w) * (Real.exp (-(7 / 5) * w) * (1 + T + w) ^ 2 * (1 + H)) =
          (Real.exp (-(3 / 5) * w) * Real.exp (-(7 / 5) * w)) * (1 + T + w) ^ 2 * (1 + H) := by ring
      rw [this, ← Real.exp_add]
      have : -(3 / 5) * w + -(7 / 5) * w = -2 * w := by ring
      rw [this]
    have hE2 : Real.exp (-(3 / 5) * w) * (Real.exp ((3 / 5) * w) * (1 + 2 * T + H)) = 1 + 2 * T + H := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -(3 / 5) * w + (3 / 5) * w = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [mul_sub, hE1, hE2] at hsc
    linarith only [hsc]

  let h : ℝ → ℝ := fun x =>
    Real.exp (-(7 / 5) * x) * (1 + T + x) ^ 2 * (1 + H) - Real.exp ((3 / 5) * x) * (1 + 2 * T + H)
  have hanti : AntitoneOn h (Set.Ici 0) := by
    apply antitoneOn_Ici_of_hasDerivAt_nonpos
      (f' := fun x =>
        Real.exp (-(7 / 5) * x) * (1 + T + x) * (3 / 5 - (7 / 5) * (T + x)) * (1 + H) -
        (3 / 5) * Real.exp ((3 / 5) * x) * (1 + 2 * T + H))
    · intro x _
      have h1 := (hasDerivAt_gFactor T x).mul_const (1 + H)
      have h2 := (hasDerivAt_exp_mul (3 / 5) x).mul_const (1 + 2 * T + H)
      exact h1.fun_sub h2
    · intro x hx
      have hx0 : 0 ≤ x := hx
      by_cases h37 : 3 / 7 ≤ T + x
      · have h1 : Real.exp (-(7 / 5) * x) * (1 + T + x) * (3 / 5 - (7 / 5) * (T + x)) * (1 + H) ≤ 0 := by
          have ha : 0 ≤ Real.exp (-(7 / 5) * x) * (1 + T + x) := by positivity
          have hb : 3 / 5 - (7 / 5) * (T + x) ≤ 0 := by linarith only [h37]
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha hb) (by linarith only [hH0])
        have h2 : 0 ≤ (3 / 5) * Real.exp ((3 / 5) * x) * (1 + 2 * T + H) := by positivity
        linarith only [h1, h2]
      · set u := T + x
        have hu0 : 0 ≤ u := by dsimp [u]; linarith only [hT0, hx0]
        have hprod : (1 + u) * (3 / 5 - (7 / 5) * u) ≤ 3 / 5 := by
          have h1 : 3 / 5 - (1 + u) * (3 / 5 - (7 / 5) * u) = (4 / 5) * u + (7 / 5) * u ^ 2 := by ring
          have h2 : 0 ≤ (4 / 5) * u + (7 / 5) * u ^ 2 := by positivity
          linarith only [h1, h2]
        have hE : Real.exp (-(7 / 5) * x) ≤ Real.exp ((3 / 5) * x) :=
          Real.exp_le_exp.mpr (by linarith only [hx0])
        have hA : Real.exp (-(7 / 5) * x) * (1 + T + x) * (3 / 5 - (7 / 5) * (T + x)) ≤
            (3 / 5) * Real.exp ((3 / 5) * x) := by
          have hrew : Real.exp (-(7 / 5) * x) * (1 + T + x) * (3 / 5 - (7 / 5) * (T + x)) =
              Real.exp (-(7 / 5) * x) * ((1 + u) * (3 / 5 - (7 / 5) * u)) := by dsimp [u]; ring
          rw [hrew]
          calc Real.exp (-(7 / 5) * x) * ((1 + u) * (3 / 5 - (7 / 5) * u))
              ≤ Real.exp (-(7 / 5) * x) * (3 / 5) :=
                mul_le_mul_of_nonneg_left hprod (le_of_lt (Real.exp_pos _))
            _ ≤ Real.exp ((3 / 5) * x) * (3 / 5) :=
                mul_le_mul_of_nonneg_right hE (by positivity)
            _ = (3 / 5) * Real.exp ((3 / 5) * x) := by ring
        have hB := mul_le_mul_of_nonneg_right hA (by linarith only [hH0] : 0 ≤ 1 + H)
        have hC : (3 / 5) * Real.exp ((3 / 5) * x) * (1 + H) ≤
            (3 / 5) * Real.exp ((3 / 5) * x) * (1 + 2 * T + H) :=
          mul_le_mul_of_nonneg_left (by linarith only [hT0]) (by positivity)
        linarith only [hB, hC]
  have hw0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
  have hbase := r1A_w0 hT0 hT1 hH0
  unfold rhsCubicZero at hbase
  simp only [h, mul_zero, Real.exp_zero, one_mul, add_zero] at hw0
  linarith only [hw0, hbase]

private theorem r1B_wexc_id (T s : ℝ) :
    let w := s * (3 / 7 - T)
    let D4 := 1 + (7 / 5) * w + ((7 / 5) * w) ^ 2 / 2 + ((7 / 5) * w) ^ 3 / 6 + ((7 / 5) * w) ^ 4 / 24
    eval2D r1B_wexc_poly T s =
      14700000000 * ((27 / 20000) * D4 -
        2 * ((517 / 500) * ((1 + T + w) ^ 2 - (1 + T) ^ 2 * D4) -
          ((3 / 5) * w + (9 / 50) * w ^ 2) * D4)) := by
  dsimp only [r1B_wexc_poly, eval2D, eval1D]; push_cast; ring

private theorem r1B_1_id (T s : ℝ) :
    let H := 1 / 3 + s * (107 / 300 - T)
    eval2D r1B_1_poly T s =
      720000000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 -
        (1 + T) ^ 2 * phiB_mid3 H - 27 / 20000) := by
  dsimp only [r1B_1_poly, eval2D, eval1D, phiB_mid3]; push_cast; ring

private theorem r1B_2_id (T s : ℝ) :
    let H := (69 / 100 - T) + s * (T - 7 / 300)
    eval2D r1B_2_poly T s =
      720000000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (11 / 20) * (T + H - 69 / 100) ^ 2 - (1 + T) ^ 2 * phiB_mid3 H - 27 / 20000) := by
  dsimp only [r1B_2_poly, eval2D, eval1D, phiB_mid3]; push_cast; ring

private theorem r1B_3_id (T H : ℝ) :
    eval2D r1B_3_poly T H =
      200000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (11 / 20) * (T + H - 69 / 100) ^ 2 - (1 + T) ^ 2 * phiB_mid3 H - 27 / 20000) := by
  dsimp only [r1B_3_poly, eval2D, eval1D, phiB_mid3]; push_cast; ring

private theorem r1B_4a_id (T s : ℝ) :
    let H := 2 / 3 + s * (7 / 300 - T)
    eval2D r1B_4a_poly T s =
      144000000000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 -
        (1 + T) ^ 2 * phiB_hi3 H - 27 / 20000) := by
  dsimp only [r1B_4a_poly, eval2D, eval1D, phiB_hi3]; push_cast; ring

private theorem r1B_4b_id (T s : ℝ) :
    let H := (69 / 100 - T) + s * (31 / 100 + T)
    eval2D r1B_4b_poly T s =
      16000000000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (11 / 20) * (T + H - 69 / 100) ^ 2 - (1 + T) ^ 2 * phiB_hi3 H - 27 / 20000) := by
  dsimp only [r1B_4b_poly, eval2D, eval1D, phiB_hi3]; push_cast; ring

private theorem r1B_4c_id (T H : ℝ) :
    eval2D r1B_4c_poly T H =
      200000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (11 / 20) * (T + H - 69 / 100) ^ 2 - (1 + T) ^ 2 * phiB_hi3 H - 27 / 20000) := by
  dsimp only [r1B_4c_poly, eval2D, eval1D, phiB_hi3]; push_cast; ring

private theorem r1B_5_id (T H : ℝ) :
    eval2D r1B_5_poly T H =
      200000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (11 / 20) * (T + H - 69 / 100) ^ 2 - (1 + T) ^ 2 * phiB_mid3 H) := by
  dsimp only [r1B_5_poly, eval2D, eval1D, phiB_mid3]; push_cast; ring

private theorem r1B_6_id (T H : ℝ) :
    eval2D r1B_6_poly T H =
      200000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (11 / 20) * (T + H - 69 / 100) ^ 2 - (1 + T) ^ 2 * phiB_hi3 H) := by
  dsimp only [r1B_6_poly, eval2D, eval1D, phiB_hi3]; push_cast; ring

private theorem r1B_w0_lo {T H : ℝ} (hT0 : 0 ≤ T) (hT37 : T ≤ 3 / 7)
    (hH1 : 1 / 3 ≤ H) (hH2 : H ≤ 1) :
    (1 + T) ^ 2 * phiB H + 27 / 20000 ≤ rhsCubicZero (11 / 20) T H := by
  unfold rhsCubicZero
  have hsq_nn : 0 ≤ (1 + T) ^ 2 := sq_nonneg _
  by_cases h23 : H ≤ 2 / 3
  · have hphi := mul_le_mul_of_nonneg_left (phiB_le_mid3 hH1 h23) hsq_nn
    by_cases hT107 : T ≤ 107 / 300
    · by_cases hTH : T + H ≤ 69 / 100
      · have hmax_nn : 0 ≤ (11 / 20) * (max (T + H - 69 / 100) 0) ^ 2 := by positivity
        obtain ⟨s, hs0, hs1, hHeq⟩ := exists_unit_param hH1 (by linarith only [hTH] : H ≤ 69 / 100 - T)
        have hnn := check2DCert_sound (x := T) (y := s)
          (by decide) (by decide) (by decide) (by decide) chk_r1B_1
          (zero_div_le hT0) (le_ofNat_div hT107)
          (zero_div_le hs0) (le_one_div_one hs1)
        have hid := r1B_1_id T s; dsimp only at hid
        have hH' : H = 1 / 3 + s * (107 / 300 - T) := by linarith only [hHeq]
        rw [hid, ← hH'] at hnn; clear hid
        have hle := nonneg_of_mul_nonneg_right hnn (by positivity)
        exact le_add_add_of_le_of_sub_sub_nonneg hphi hle hmax_nn
      · have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hTH])
        rw [hmax]
        obtain ⟨s, hs0, hs1, hHeq⟩ := exists_unit_param (by linarith only [hTH] : 69 / 100 - T ≤ H) h23
        have hnn := check2DCert_sound (x := T) (y := s)
          (by decide) (by decide) (by decide) (by decide) chk_r1B_2
          (zero_div_le hT0) (le_ofNat_div hT107)
          (zero_div_le hs0) (le_one_div_one hs1)
        have hid := r1B_2_id T s; dsimp only at hid
        have hH' : H = (69 / 100 - T) + s * (T - 7 / 300) := by linarith only [hHeq]
        rw [hid, ← hH'] at hnn; clear hid
        have hle := nonneg_of_mul_nonneg_right hnn (by positivity)
        exact le_add_of_le_of_sub_sub_nonneg hphi hle
    · have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hT107, hH1])
      rw [hmax]
      have hnn := check2DCert_sound (x := T) (y := H)
        (by decide) (by decide) (by decide) (by decide) chk_r1B_3
        (by norm_num; linarith only [hT107]) (by norm_num; exact hT37)
        (one_div_ofNat_le hH1) (le_ofNat_div h23)
      rw [r1B_3_id] at hnn
      have hle := nonneg_of_mul_nonneg_right hnn (by positivity)
      exact le_add_of_le_of_sub_sub_nonneg hphi hle
  · have hge : 2 / 3 ≤ H := le_of_not_ge h23
    have hphi := mul_le_mul_of_nonneg_left (phiB_le_hi3 hge hH2) hsq_nn
    by_cases hT7 : T ≤ 7 / 300
    · by_cases hTH : T + H ≤ 69 / 100
      · have hmax_nn : 0 ≤ (11 / 20) * (max (T + H - 69 / 100) 0) ^ 2 := by positivity
        obtain ⟨s, hs0, hs1, hHeq⟩ := exists_unit_param hge (by linarith only [hTH] : H ≤ 69 / 100 - T)
        have hnn := check2DCert_sound (x := T) (y := s)
          (by decide) (by decide) (by decide) (by decide) chk_r1B_4a
          (zero_div_le hT0) (le_ofNat_div hT7)
          (zero_div_le hs0) (le_one_div_one hs1)
        have hid := r1B_4a_id T s; dsimp only at hid
        have hH' : H = 2 / 3 + s * (7 / 300 - T) := by linarith only [hHeq]
        rw [hid, ← hH'] at hnn; clear hid
        have hle := nonneg_of_mul_nonneg_right hnn (by positivity)
        exact le_add_add_of_le_of_sub_sub_nonneg hphi hle hmax_nn
      · have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hTH])
        rw [hmax]
        obtain ⟨s, hs0, hs1, hHeq⟩ := exists_unit_param (by linarith only [hTH] : 69 / 100 - T ≤ H) hH2
        have hnn := check2DCert_sound (x := T) (y := s)
          (by decide) (by decide) (by decide) (by decide) chk_r1B_4b
          (zero_div_le hT0) (le_ofNat_div hT7)
          (zero_div_le hs0) (le_one_div_one hs1)
        have hid := r1B_4b_id T s; dsimp only at hid
        have hH' : H = (69 / 100 - T) + s * (31 / 100 + T) := by linarith only [hHeq]
        rw [hid, ← hH'] at hnn; clear hid
        have hle := nonneg_of_mul_nonneg_right hnn (by positivity)
        exact le_add_of_le_of_sub_sub_nonneg hphi hle
    · have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hT7, hge])
      rw [hmax]
      have hnn := check2DCert_sound (x := T) (y := H)
        (by decide) (by decide) (by decide) (by decide) chk_r1B_4c
        (by norm_num; linarith only [hT7]) (by norm_num; exact hT37)
        (ofNat_div_le hge) (le_self_div_ofNat hH2)
      rw [r1B_4c_id] at hnn
      have hle := nonneg_of_mul_nonneg_right hnn (by positivity)
      exact le_add_of_le_of_sub_sub_nonneg hphi hle

private theorem r1B_w0_hi {T H : ℝ} (hT37 : 3 / 7 ≤ T) (hT1 : T ≤ 1)
    (hH1 : 1 / 3 ≤ H) (hH2 : H ≤ 1) :
    (1 + T) ^ 2 * phiB H ≤ rhsCubicZero (11 / 20) T H := by
  unfold rhsCubicZero
  have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hT37, hH1])
  rw [hmax]
  have hsq_nn : 0 ≤ (1 + T) ^ 2 := sq_nonneg _
  by_cases h23 : H ≤ 2 / 3
  · have hphi := mul_le_mul_of_nonneg_left (phiB_le_mid3 hH1 h23) hsq_nn
    have hnn := check2DCert_sound (x := T) (y := H)
      (by decide) (by decide) (by decide) (by decide) chk_r1B_5
      (ofNat_div_le hT37) (le_self_div_ofNat hT1)
      (one_div_ofNat_le hH1) (le_ofNat_div h23)
    rw [r1B_5_id] at hnn
    exact le_trans hphi (le_of_scale_sub_nonneg (by positivity) hnn)
  · have hge : 2 / 3 ≤ H := le_of_not_ge h23
    have hphi := mul_le_mul_of_nonneg_left (phiB_le_hi3 hge hH2) hsq_nn
    have hnn := check2DCert_sound (x := T) (y := H)
      (by decide) (by decide) (by decide) (by decide) chk_r1B_6
      (ofNat_div_le hT37) (le_self_div_ofNat hT1)
      (ofNat_div_le hge) (le_self_div_ofNat hH2)
    rw [r1B_6_id] at hnn
    exact le_trans hphi (le_of_scale_sub_nonneg (by positivity) hnn)

theorem regime1_caseB {w T H : ℝ} (hw : 0 ≤ w) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hH1 : 1 / 3 ≤ H) (hH2 : H ≤ 1) :
    Real.exp (-2 * w) * (1 + T + w) ^ 2 * phiB H ≤ rhsCubic (11 / 20) w T H := by
  have hmaxL : max (-(2 * T + H)) 0 = 0 := max_eq_right (by linarith only [hT0, hH1])
  have hphi_nn : 0 ≤ phiB H := by
    unfold phiB; split_ifs <;> positivity
  suffices hmul : Real.exp (-(7 / 5) * w) * (1 + T + w) ^ 2 * phiB H -
      Real.exp ((3 / 5) * w) * (1 + 2 * T + H) ≤
      (5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (max (T + H - 69 / 100) 0) ^ 2 by
    unfold rhsCubic; rw [hmaxL, mul_zero, add_zero]
    have hsc := mul_le_mul_of_nonneg_left hmul (le_of_lt (Real.exp_pos (-(3 / 5) * w)))
    have hE1 : Real.exp (-(3 / 5) * w) * (Real.exp (-(7 / 5) * w) * (1 + T + w) ^ 2 * phiB H) =
        Real.exp (-2 * w) * (1 + T + w) ^ 2 * phiB H := by
      have : Real.exp (-(3 / 5) * w) * (Real.exp (-(7 / 5) * w) * (1 + T + w) ^ 2 * phiB H) =
          (Real.exp (-(3 / 5) * w) * Real.exp (-(7 / 5) * w)) * (1 + T + w) ^ 2 * phiB H := by ring
      rw [this, ← Real.exp_add]
      have : -(3 / 5) * w + -(7 / 5) * w = -2 * w := by ring
      rw [this]
    have hE2 : Real.exp (-(3 / 5) * w) * (Real.exp ((3 / 5) * w) * (1 + 2 * T + H)) = 1 + 2 * T + H := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -(3 / 5) * w + (3 / 5) * w = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [mul_sub, hE1, hE2] at hsc
    linarith only [hsc]
  let g : ℝ → ℝ := fun x => Real.exp (-(7 / 5) * x) * (1 + T + x) ^ 2
  have hg_anti : ∀ a : ℝ, 0 ≤ a → 3 / 7 ≤ T + a → AntitoneOn g (Set.Ici a) := by
    intro a ha0 hTa
    apply antitoneOn_Ici_of_hasDerivAt_nonpos
      (f' := fun x => Real.exp (-(7 / 5) * x) * (1 + T + x) * (3 / 5 - (7 / 5) * (T + x)))
    · intro x _; exact hasDerivAt_gFactor T x
    · intro x hx
      have hx_ge : a ≤ x := hx
      have h1 : 0 ≤ Real.exp (-(7 / 5) * x) * (1 + T + x) := by
        have : 0 ≤ 1 + T + x := by linarith only [hT0, ha0, hx_ge]
        positivity
      have h2 : 3 / 5 - (7 / 5) * (T + x) ≤ 0 := by linarith only [hTa, hx_ge]
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  by_cases hT37 : 3 / 7 ≤ T
  · have hgw : g w ≤ g 0 := hg_anti 0 le_rfl (by linarith only [hT37]) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
    have hexp1 : 1 ≤ Real.exp ((3 / 5) * w) := Real.one_le_exp (by linarith only [hw])
    have h0 := r1B_w0_hi hT37 hT1 hH1 hH2
    unfold rhsCubicZero at h0
    simp only [g, mul_zero, Real.exp_zero, one_mul, add_zero] at hgw
    have h1 : g w * phiB H ≤ (1 + T) ^ 2 * phiB H := mul_le_mul_of_nonneg_right hgw hphi_nn
    have h2 : 1 + 2 * T + H ≤ Real.exp ((3 / 5) * w) * (1 + 2 * T + H) := by
      simpa using mul_le_mul_of_nonneg_right hexp1 (by linarith only [hT0, hH1] : 0 ≤ 1 + 2 * T + H)
    dsimp [g] at h1; linarith only [h1, h2, h0]
  · have hT_lt : T ≤ 3 / 7 := le_of_not_ge hT37

    set w' := min w (3 / 7 - T)
    have hw'0 : 0 ≤ w' := le_min hw (by linarith only [hT_lt])
    have hw'1 : w' ≤ 3 / 7 - T := min_le_right _ _
    have hred : g w * phiB H - Real.exp ((3 / 5) * w) * (1 + 2 * T + H) ≤
        g w' * phiB H - Real.exp ((3 / 5) * w') * (1 + 2 * T + H) := by
      by_cases hle : w ≤ 3 / 7 - T
      · have : w' = w := min_eq_left hle; rw [this]
      · have hw'_eq : w' = 3 / 7 - T := min_eq_right (le_of_not_ge hle)
        have hgw : g w ≤ g w' := by
          rw [hw'_eq]
          exact hg_anti (3 / 7 - T) (by linarith only [hT_lt]) (by linarith only [])
            (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_not_ge hle)) (le_of_not_ge hle)
        have hexp : Real.exp ((3 / 5) * w') ≤ Real.exp ((3 / 5) * w) :=
          Real.exp_le_exp.mpr (by linarith only [min_le_left w (3 / 7 - T)])
        have h1 := mul_le_mul_of_nonneg_right hgw hphi_nn
        have h2 := mul_le_mul_of_nonneg_right hexp (by linarith only [hT0, hH1] : 0 ≤ 1 + 2 * T + H)
        linarith only [h1, h2]

    have hg_mono : g 0 ≤ g w' := by
      have hm : MonotoneOn g (Set.Icc 0 (3 / 7 - T)) := by
        apply monotoneOn_Icc_of_hasDerivAt_nonneg
          (f' := fun x => Real.exp (-(7 / 5) * x) * (1 + T + x) * (3 / 5 - (7 / 5) * (T + x)))
        · intro x _; exact hasDerivAt_gFactor T x
        · intro x hx
          have h1 : 0 ≤ Real.exp (-(7 / 5) * x) * (1 + T + x) := by
            have : 0 ≤ 1 + T + x := by linarith only [hT0, hx.1]
            positivity
          exact mul_nonneg h1 (by linarith only [hx.2])
      exact hm ⟨le_rfl, by linarith only [hT_lt]⟩ ⟨hw'0, hw'1⟩ hw'0
    have hexcess : (g w' - g 0) * phiB H - (Real.exp ((3 / 5) * w') - 1) * (1 + 2 * T + H) ≤
        27 / 20000 := by
      have hrat := phiB_le_517_500 hH1 hH2
      have h1 : (g w' - g 0) * phiB H ≤ (g w' - g 0) * ((517 / 500) * (1 + H)) :=
        mul_le_mul_of_nonneg_left hrat (by linarith only [hg_mono])
      have h2 : (Real.exp ((3 / 5) * w') - 1) * (1 + H) ≤
          (Real.exp ((3 / 5) * w') - 1) * (1 + 2 * T + H) := by
        have hpos : 0 ≤ Real.exp ((3 / 5) * w') - 1 := by
          linarith only [Real.one_le_exp (by linarith only [hw'0] : 0 ≤ (3 / 5) * w')]
        exact mul_le_mul_of_nonneg_left (by linarith only [hT0]) hpos

      set D4 := 1 + (7 / 5) * w' + ((7 / 5) * w') ^ 2 / 2 + ((7 / 5) * w') ^ 3 / 6 + ((7 / 5) * w') ^ 4 / 24
      have hD4_pos : 0 < D4 := by dsimp [D4]; positivity
      have hD4_le : D4 ≤ Real.exp ((7 / 5) * w') := exp_ge_D4 (by linarith only [hw'0])
      have hgw'_ub : g w' ≤ (1 + T + w') ^ 2 / D4 := by
        dsimp [g]
        have heq : -(7 / 5) * w' = -((7 / 5) * w') := by ring
        rw [heq, Real.exp_neg, mul_comm, ← div_eq_mul_inv]
        exact div_le_div₀ (sq_nonneg _) le_rfl hD4_pos hD4_le
      have hexp_lb : (3 / 5) * w' + (9 / 50) * w' ^ 2 ≤ Real.exp ((3 / 5) * w') - 1 := by
        have hD2 := exp_ge_D2 (x := (3 / 5) * w') (by linarith only [hw'0])
        linarith only [hD2]
      have hg0_eq : g 0 = (1 + T) ^ 2 := by simp [g]
      have hbrack : (517 / 500) * (g w' - g 0) - (Real.exp ((3 / 5) * w') - 1) ≤
          ((517 / 500) * ((1 + T + w') ^ 2 - (1 + T) ^ 2 * D4) -
            ((3 / 5) * w' + (9 / 50) * w' ^ 2) * D4) / D4 := by
        rw [le_div_iff₀ hD4_pos]
        have hA : (g w' - (1 + T) ^ 2) * D4 ≤ (1 + T + w') ^ 2 - (1 + T) ^ 2 * D4 := by
          have h' := (le_div_iff₀ hD4_pos).mp hgw'_ub; linarith only [h']
        have hB : ((3 / 5) * w' + (9 / 50) * w' ^ 2) * D4 ≤ (Real.exp ((3 / 5) * w') - 1) * D4 :=
          mul_le_mul_of_nonneg_right hexp_lb (le_of_lt hD4_pos)
        rw [hg0_eq]; linarith only [hA, hB]
      obtain ⟨s, hs0, hs1, hweq⟩ := exists_unit_param hw'0 hw'1
      have hnn := check2DCert_sound (x := T) (y := s)
        (by decide) (by decide) (by decide) (by decide) chk_r1B_wexc
        (zero_div_le hT0) (le_ofNat_div hT_lt)
        (zero_div_le hs0) (le_one_div_one hs1)
      have hid := r1B_wexc_id T s; dsimp only at hid
      have hw'_eq : w' = s * (3 / 7 - T) := by linarith only [hweq]
      rw [hid, ← hw'_eq] at hnn; clear hid
      have hnn' := nonneg_of_mul_nonneg_right hnn (by positivity)
      have hbrack_le : (517 / 500) * (g w' - g 0) - (Real.exp ((3 / 5) * w') - 1) ≤
          (27 / 20000) / 2 := by
        have hstep : ((517 / 500) * ((1 + T + w') ^ 2 - (1 + T) ^ 2 * D4) -
            ((3 / 5) * w' + (9 / 50) * w' ^ 2) * D4) / D4 ≤ (27 / 20000) / 2 := by
          rw [div_le_iff₀ hD4_pos]
          exact (div_mul_eq_mul_div (27 / 20000) 2 D4).symm ▸ le_half_of_sub_two_mul hnn'
        exact le_trans hbrack hstep
      by_cases hsign : 0 ≤ (517 / 500) * (g w' - g 0) - (Real.exp ((3 / 5) * w') - 1)
      · have hH_le2 : 1 + H ≤ 2 := by linarith only [hH2]
        have hmul2 := mul_le_mul hbrack_le hH_le2 (by linarith only [hH1] : 0 ≤ 1 + H) (by positivity)
        linarith only [h1, h2, hmul2]
      · have hneg : ((517 / 500) * (g w' - g 0) - (Real.exp ((3 / 5) * w') - 1)) * (1 + H) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) (by linarith only [hH1])
        linarith only [h1, h2, hneg]
    have h0 := r1B_w0_lo hT0 hT_lt hH1 hH2
    unfold rhsCubicZero at h0
    have hg0_eq : g 0 = (1 + T) ^ 2 := by simp [g]
    rw [hg0_eq] at hexcess
    dsimp only [g] at hred hexcess
    linarith only [hred, hexcess, h0]

private theorem r2_tail_A_id (s : ℝ) :
    let u := 6 / 5 + s
    let D4 := 1 + (2 * u) + (2 * u) ^ 2 / 2 + (2 * u) ^ 3 / 6 + (2 * u) ^ 4 / 24
    (3 + 2 * u) * D4 - 8 * (1 + u) ^ 2 =
      47183 / 3125 + (1936 / 25) * s + (2354 / 25) * s ^ 2 +
        (248 / 5) * s ^ 3 + (38 / 3) * s ^ 4 + (4 / 3) * s ^ 5 := by ring

private theorem r2_A1_id (u H : ℝ) :
    let T := 1 + u
    let D5 := 1 + 2 * u + (2 * u) ^ 2 / 2 + (2 * u) ^ 3 / 6 + (2 * u) ^ 4 / 24 + (2 * u) ^ 5 / 120
    let E4 := 1 + (3 / 5) * u + ((3 / 5) * u) ^ 2 / 2 + ((3 / 5) * u) ^ 3 / 6 + ((3 / 5) * u) ^ 4 / 18
    eval2D r2_A1_poly u H =
      300000 * ((1 + 2 * T + H) * D5 * E4 +
        ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) * D5 -
        4 * T ^ 2 * (1 + H) * E4) := by
  dsimp only [r2_A1_poly, eval2D, eval1D]; push_cast; ring

private theorem r2_A2_id (u h : ℝ) :
    let T := 1 + u
    let H := 1 + h
    let D5 := 1 + 2 * u + (2 * u) ^ 2 / 2 + (2 * u) ^ 3 / 6 + (2 * u) ^ 4 / 24 + (2 * u) ^ 5 / 120
    let D4h := 1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24
    let E4 := 1 + (3 / 5) * u + ((3 / 5) * u) ^ 2 / 2 + ((3 / 5) * u) ^ 3 / 6 + ((3 / 5) * u) ^ 4 / 18
    eval2D r2_A2_poly u h =
      7200000 * (((1 + 2 * T + H) * E4 +
        (5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) * D5 * D4h -
        4 * T ^ 2 * (2 * H) * E4) := by
  dsimp only [r2_A2_poly, eval2D, eval1D]; push_cast; ring

private theorem r2_B1_id (u H : ℝ) :
    let T := 1 + u
    let D5 := 1 + 2 * u + (2 * u) ^ 2 / 2 + (2 * u) ^ 3 / 6 + (2 * u) ^ 4 / 24 + (2 * u) ^ 5 / 120
    let E4 := 1 + (3 / 5) * u + ((3 / 5) * u) ^ 2 / 2 + ((3 / 5) * u) ^ 3 / 6 + ((3 / 5) * u) ^ 4 / 18
    eval2D r2_B1_poly u H =
      3000000 * ((1 + 2 * T + H) * D5 * E4 +
        ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2) * D5 -
        4 * T ^ 2 * phiB_mid3 H * E4) := by
  dsimp only [r2_B1_poly, eval2D, eval1D, phiB_mid3]; push_cast; ring

private theorem r2_B2_id (u H : ℝ) :
    let T := 1 + u
    let D5 := 1 + 2 * u + (2 * u) ^ 2 / 2 + (2 * u) ^ 3 / 6 + (2 * u) ^ 4 / 24 + (2 * u) ^ 5 / 120
    let E4 := 1 + (3 / 5) * u + ((3 / 5) * u) ^ 2 / 2 + ((3 / 5) * u) ^ 3 / 6 + ((3 / 5) * u) ^ 4 / 18
    eval2D r2_B2_poly u H =
      3000000 * ((1 + 2 * T + H) * D5 * E4 +
        ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2) * D5 -
        4 * T ^ 2 * phiB_hi3 H * E4) := by
  dsimp only [r2_B2_poly, eval2D, eval1D, phiB_hi3]; push_cast; ring

theorem regime2_reduce_to_bdry {cU w T H Ψ : ℝ} (hT1 : 1 ≤ T) (hwT : T - 1 ≤ w)
    (hL0 : 0 ≤ 2 * T + H) (hΨ0 : 0 ≤ Ψ)
    (hbdry : 4 * T ^ 2 * Real.exp (-2 * (T - 1)) * Ψ ≤ rhsCubic cU (T - 1) T H) :
    Real.exp (-2 * w) * (1 + T + w) ^ 2 * Ψ ≤ rhsCubic cU w T H := by
  have hmaxL : max (-(2 * T + H)) 0 = 0 := max_eq_right (by linarith only [hL0])

  let g : ℝ → ℝ := fun x => Real.exp (-(7 / 5) * x) * (1 + T + x) ^ 2
  have hg_anti : AntitoneOn g (Set.Ici (T - 1)) := by
    apply antitoneOn_Ici_of_hasDerivAt_nonpos
      (f' := fun x => Real.exp (-(7 / 5) * x) * (1 + T + x) * (3 / 5 - (7 / 5) * (T + x)))
    · intro x _; exact hasDerivAt_gFactor T x
    · intro x hx
      have hx_ge : T - 1 ≤ x := hx
      have h1 : 0 ≤ Real.exp (-(7 / 5) * x) * (1 + T + x) := by
        have : 0 ≤ 1 + T + x := by linarith only [hT1, hx_ge]
        positivity
      exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith only [hT1, hx_ge])
  have hgw : g w ≤ g (T - 1) := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hwT) hwT
  have hexp_le : Real.exp ((3 / 5) * (T - 1)) ≤ Real.exp ((3 / 5) * w) :=
    Real.exp_le_exp.mpr (by linarith only [hwT])

  unfold rhsCubic at hbdry ⊢
  rw [hmaxL, mul_zero, add_zero] at hbdry ⊢
  have hbdry_mul : g (T - 1) * Ψ ≤
      Real.exp ((3 / 5) * (T - 1)) * (1 + 2 * T + H) +
        ((5 / 8) * (H + (7 / 5) * T) ^ 2 + cU * (max (T + H - 69 / 100) 0) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hbdry (le_of_lt (Real.exp_pos ((3 / 5) * (T - 1))))
    have hL : Real.exp ((3 / 5) * (T - 1)) * (4 * T ^ 2 * Real.exp (-2 * (T - 1)) * Ψ) =
        g (T - 1) * Ψ := by
      dsimp [g]
      have h2T : 1 + T + (T - 1) = 2 * T := by ring
      rw [h2T]
      have hmul : Real.exp ((3 / 5) * (T - 1)) * (4 * T ^ 2 * Real.exp (-2 * (T - 1)) * Ψ) =
          (Real.exp ((3 / 5) * (T - 1)) * Real.exp (-2 * (T - 1))) * (2 * T) ^ 2 * Ψ := by ring
      rw [hmul, ← Real.exp_add]
      have : (3 / 5) * (T - 1) + -2 * (T - 1) = -(7 / 5) * (T - 1) := by ring
      rw [this]
    have hR : Real.exp ((3 / 5) * (T - 1)) * (Real.exp (-(3 / 5) * (T - 1)) *
        ((5 / 8) * (H + (7 / 5) * T) ^ 2 + cU * (max (T + H - 69 / 100) 0) ^ 2)) =
        (5 / 8) * (H + (7 / 5) * T) ^ 2 + cU * (max (T + H - 69 / 100) 0) ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      have : (3 / 5) * (T - 1) + -(3 / 5) * (T - 1) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hL, mul_add, hR] at h1
    linarith only [h1]
  have hw_mul : g w * Ψ ≤ Real.exp ((3 / 5) * w) * (1 + 2 * T + H) +
      ((5 / 8) * (H + (7 / 5) * T) ^ 2 + cU * (max (T + H - 69 / 100) 0) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hgw hΨ0
    have h2 := mul_le_mul_of_nonneg_right hexp_le (by linarith only [hL0] : 0 ≤ 1 + 2 * T + H)
    linarith only [hbdry_mul, h1, h2]
  have hsc := mul_le_mul_of_nonneg_left hw_mul (le_of_lt (Real.exp_pos (-(3 / 5) * w)))
  have hL : Real.exp (-(3 / 5) * w) * (g w * Ψ) = Real.exp (-2 * w) * (1 + T + w) ^ 2 * Ψ := by
    dsimp [g]
    have : Real.exp (-(3 / 5) * w) * (Real.exp (-(7 / 5) * w) * (1 + T + w) ^ 2 * Ψ) =
        (Real.exp (-(3 / 5) * w) * Real.exp (-(7 / 5) * w)) * (1 + T + w) ^ 2 * Ψ := by ring
    rw [this, ← Real.exp_add]
    have : -(3 / 5) * w + -(7 / 5) * w = -2 * w := by ring
    rw [this]
  have hR : Real.exp (-(3 / 5) * w) * (Real.exp ((3 / 5) * w) * (1 + 2 * T + H)) = 1 + 2 * T + H := by
    rw [← mul_assoc, ← Real.exp_add]
    have : -(3 / 5) * w + (3 / 5) * w = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hL, mul_add, hR] at hsc
  linarith only [hsc]

private theorem regime2_tail {cU T H Ψ : ℝ} (hcU : 0 ≤ cU) (hT : 11 / 5 ≤ T)
    (hH0 : 0 ≤ H) (hΨ2 : Ψ ≤ 2) :
    4 * T ^ 2 * Real.exp (-2 * (T - 1)) * Ψ ≤ rhsCubic cU (T - 1) T H := by
  set u := T - 1
  set s := u - 6 / 5
  have hu0 : 0 ≤ u := by dsimp [u]; linarith only [hT]
  have hs0 : 0 ≤ s := by dsimp [s, u]; linarith only [hT]
  have hu_eq : u = 6 / 5 + s := by dsimp [s]; ring
  have hT_eq : T = 1 + u := by dsimp [u]; ring
  have hD4 := exp_ge_D4 (x := 2 * u) (by linarith only [hu0])
  have hpoly : 8 * (1 + u) ^ 2 ≤ (3 + 2 * u) *
      (1 + 2 * u + (2 * u) ^ 2 / 2 + (2 * u) ^ 3 / 6 + (2 * u) ^ 4 / 24) := by
    have hid := r2_tail_A_id s; dsimp only at hid
    have hnn : 0 ≤ 47183 / 3125 + (1936 / 25) * s + (2354 / 25) * s ^ 2 +
        (248 / 5) * s ^ 3 + (38 / 3) * s ^ 4 + (4 / 3) * s ^ 5 := by positivity
    rw [hu_eq]; linarith only [hid, hnn]
  have h1 : 8 * T ^ 2 ≤ (1 + 2 * T) * Real.exp (2 * u) := by
    have h32 : 3 + 2 * u = 1 + 2 * T := by rw [hT_eq]; ring
    rw [← hT_eq, h32] at hpoly
    exact le_trans hpoly (mul_le_mul_of_nonneg_left hD4 (by linarith only [hT]))
  have h2 : 4 * T ^ 2 * Real.exp (-2 * u) * Ψ ≤ 1 + 2 * T := by
    have hA : 4 * T ^ 2 * Real.exp (-2 * u) * Ψ ≤ 8 * T ^ 2 * Real.exp (-2 * u) := by
      have : 0 ≤ 4 * T ^ 2 * Real.exp (-2 * u) := by positivity
      nlinarith only [hΨ2, this]
    have hB := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-2 * u)))
    have hR : (1 + 2 * T) * Real.exp (2 * u) * Real.exp (-2 * u) = 1 + 2 * T := by
      rw [mul_assoc, ← Real.exp_add]
      have : 2 * u + -2 * u = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    rw [hR] at hB
    exact le_trans hA hB
  unfold rhsCubic
  have hmaxL : max (-(2 * T + H)) 0 = 0 := max_eq_right (by linarith only [hT, hH0])
  rw [hmaxL, mul_zero, add_zero]
  have hnn : 0 ≤ Real.exp (-(3 / 5) * (T - 1)) *
      ((5 / 8) * (H + (7 / 5) * T) ^ 2 + cU * (max (T + H - 69 / 100) 0) ^ 2) := by positivity
  dsimp [u] at h2
  linarith only [h2, hH0, hnn]

theorem regime2_caseA {w T H : ℝ} (hT1 : 1 ≤ T) (hwT : T - 1 ≤ w) (hH0 : 0 ≤ H) :
    Real.exp (-2 * w) * (1 + T + w) ^ 2 * chi1 H ≤ rhsCubic (1 / 2) w T H := by
  have hchi_nn : 0 ≤ chi1 H := chi1_nonneg H
  refine regime2_reduce_to_bdry hT1 hwT (by linarith only [hT1, hH0]) hchi_nn ?_
  by_cases hT_hi : 11 / 5 ≤ T
  · exact regime2_tail (by positivity) hT_hi hH0 (chi1_le_two hH0)
  · set u := T - 1
    have hu0 : 0 ≤ u := by dsimp [u]; linarith only [hT1]
    have hu1 : u ≤ 6 / 5 := by dsimp [u]; linarith only [hT_hi]
    have hT_eq : T = 1 + u := by dsimp [u]; ring
    have hmaxL : max (-(2 * T + H)) 0 = 0 := max_eq_right (by linarith only [hT1, hH0])
    have hmaxU : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hT1, hH0])
    unfold rhsCubic; rw [hmaxL, hmaxU, mul_zero, add_zero]
    set D5 := 1 + 2 * u + (2 * u) ^ 2 / 2 + (2 * u) ^ 3 / 6 + (2 * u) ^ 4 / 24 + (2 * u) ^ 5 / 120
    set E4 := 1 + (3 / 5) * u + ((3 / 5) * u) ^ 2 / 2 + ((3 / 5) * u) ^ 3 / 6 + ((3 / 5) * u) ^ 4 / 18
    have hD5_pos : 0 < D5 := by dsimp [D5]; positivity
    have hE4_pos : 0 < E4 := by dsimp [E4]; positivity
    have hD5_le : D5 ≤ Real.exp (2 * u) := exp_ge_D5 (by linarith only [hu0])
    have hE4_ge : Real.exp ((3 / 5) * u) ≤ E4 :=
      exp_le_deg4_on_18_25 (by linarith only [hu0]) (by linarith only [hu1])
    have hexp_neg2 : Real.exp (-2 * u) ≤ 1 / D5 := by
      have : -2 * u = -(2 * u) := by ring
      rw [this, Real.exp_neg, one_div]
      exact inv_anti₀ hD5_pos hD5_le
    have hexp_neg35 : 1 / E4 ≤ Real.exp (-(3 / 5) * u) := by
      have : -(3 / 5) * u = -((3 / 5) * u) := by ring
      rw [this, Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) hE4_ge
    by_cases hH1 : H ≤ 1
    · rw [chi1_eq_mid hH0 hH1]
      have hnn := check2DCert_sound (x := u) (y := H)
        (by decide) (by decide) (by decide) (by decide) chk_r2_A1
        (zero_div_le hu0) (le_ofNat_div hu1)
        (zero_div_le hH0) (le_one_div_one hH1)
      have hid := r2_A1_id u H; dsimp only at hid
      rw [hid, ← hT_eq] at hnn; clear hid
      have h1 : 4 * T ^ 2 * Real.exp (-2 * u) * (1 + H) ≤ 4 * T ^ 2 * (1 + H) / D5 := by
        have h' := mul_le_div_of_le_one_div (by positivity : 0 ≤ 4 * T ^ 2 * (1 + H)) hexp_neg2
        linarith only [h']
      have h2 : ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) / E4 ≤
          Real.exp (-(3 / 5) * u) * ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) :=
        div_le_mul_of_one_div_le (by positivity) hexp_neg35
      have h3 : 4 * T ^ 2 * (1 + H) / D5 ≤ 1 + 2 * T + H +
          ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) / E4 := by
        rw [div_le_iff₀ hD5_pos]
        have hmul : 4 * T ^ 2 * (1 + H) * E4 ≤
            (1 + 2 * T + H) * D5 * E4 +
              ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) * D5 :=
          le_of_scale_sub_nonneg (by positivity) hnn
        have hdiv := (le_div_iff₀ hE4_pos).mpr hmul
        have hrew : ((1 + 2 * T + H) * D5 * E4 +
            ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) * D5) / E4 =
            (1 + 2 * T + H +
              ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) / E4) * D5 := by
          field_simp [ne_of_gt hE4_pos]
        rw [hrew] at hdiv
        exact hdiv
      dsimp only [u] at h1 h2; rw [← add_assoc (1 : ℝ) (2 * T) H]; exact trans_add_le h1 h2 h3
    · by_cases hH3 : H ≤ 3
      · rw [chi1_eq_hi (le_of_not_ge hH1)]
        set h := H - 1
        have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hH1]
        have hh2 : h ≤ 2 := by dsimp [h]; linarith only [hH3]
        have hH_eq : H = 1 + h := by dsimp [h]; ring
        set D4h := 1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24
        have hD4h_pos : 0 < D4h := by dsimp [D4h]; positivity
        have hD4h_le : D4h ≤ Real.exp h := exp_ge_D4 hh0
        have hexp_negH : Real.exp (1 - H) ≤ 1 / D4h := by
          have : 1 - H = -h := by dsimp [h]; ring
          rw [this, Real.exp_neg, one_div]
          exact inv_anti₀ hD4h_pos hD4h_le
        have hnn := check2DCert_sound (x := u) (y := h)
          (by decide) (by decide) (by decide) (by decide) chk_r2_A2
          (zero_div_le hu0) (le_ofNat_div hu1)
          (zero_div_le hh0) (le_ofNat_div_one hh2)
        have hid := r2_A2_id u h; dsimp only at hid
        rw [hid, ← hT_eq, ← hH_eq] at hnn; clear hid
        have h1 : 4 * T ^ 2 * Real.exp (-2 * u) * (2 * H * Real.exp (1 - H)) ≤
            4 * T ^ 2 * (2 * H) / (D5 * D4h) := by
          have hA := mul_le_mul hexp_neg2 hexp_negH (le_of_lt (Real.exp_pos _)) (by positivity)
          have hB := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 4 * T ^ 2 * (2 * H))
          have hL : 4 * T ^ 2 * (2 * H) * (Real.exp (-2 * u) * Real.exp (1 - H)) =
              4 * T ^ 2 * Real.exp (-2 * u) * (2 * H * Real.exp (1 - H)) := by ring
          have hR : 4 * T ^ 2 * (2 * H) * (1 / D5 * (1 / D4h)) = 4 * T ^ 2 * (2 * H) / (D5 * D4h) := by
            field_simp [ne_of_gt hD5_pos, ne_of_gt hD4h_pos]
          rwa [hL, hR] at hB
        have h2 : ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) / E4 ≤
            Real.exp (-(3 / 5) * u) * ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) :=
          div_le_mul_of_one_div_le (by positivity) hexp_neg35
        have h3 : 4 * T ^ 2 * (2 * H) / (D5 * D4h) ≤ 1 + 2 * T + H +
            ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) / E4 := by
          rw [div_le_iff₀ (mul_pos hD5_pos hD4h_pos)]
          have hmul : 4 * T ^ 2 * (2 * H) * E4 ≤
              ((1 + 2 * T + H) * E4 +
                (5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) * D5 * D4h := by
            have h' := le_of_scale_sub_nonneg (by positivity) hnn
            dsimp only [D5, D4h, E4]
            rw [hH_eq] at h' ⊢
            exact h'
          have hdiv := (le_div_iff₀ hE4_pos).mpr hmul
          have hrew : (((1 + 2 * T + H) * E4 +
              (5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) * D5 * D4h) / E4 =
              (1 + 2 * T + H +
                ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) / E4) * (D5 * D4h) := by
            field_simp [ne_of_gt hE4_pos]; ring
          rw [hrew] at hdiv
          exact hdiv
        dsimp only [u] at h1 h2; rw [← add_assoc (1 : ℝ) (2 * T) H]; exact trans_add_le h1 h2 h3
      ·
        have hTe : T * Real.exp (-(T - 1)) ≤ 1 := by
          have : T ≤ Real.exp (T - 1) := by have h := Real.add_one_le_exp (T - 1); linarith only [h]
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          exact this
        have hT2e : T ^ 2 * Real.exp (-2 * (T - 1)) ≤ 1 := by
          have hsq : (T * Real.exp (-(T - 1))) ^ 2 ≤ 1 ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (by linarith only [hT1] : 0 ≤ T) (le_of_lt (Real.exp_pos _))) hTe 2
          have heq : (T * Real.exp (-(T - 1))) ^ 2 = T ^ 2 * Real.exp (-2 * (T - 1)) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
          linarith only [hsq, heq]
        have hchi := chi1_ge_three_ub (le_of_not_ge hH3)
        have hLHS : 4 * T ^ 2 * Real.exp (-2 * (T - 1)) * chi1 H ≤ 24 / 7 := by
          have hA : 4 * T ^ 2 * Real.exp (-2 * (T - 1)) ≤ 4 := by linarith only [hT2e]
          have hB : 0 ≤ 4 * T ^ 2 * Real.exp (-2 * (T - 1)) := by positivity
          nlinarith only [hA, hB, hchi]
        have hnn : 0 ≤ Real.exp (-(3 / 5) * (T - 1)) *
            ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (1 / 2) * (T + H - 69 / 100) ^ 2) := by positivity
        linarith only [hLHS, hT1, hH3, hnn]

theorem regime2_caseB {w T H : ℝ} (hT1 : 1 ≤ T) (hwT : T - 1 ≤ w)
    (hH1 : 1 / 3 ≤ H) (hH2 : H ≤ 1) :
    Real.exp (-2 * w) * (1 + T + w) ^ 2 * phiB H ≤ rhsCubic (11 / 20) w T H := by
  have hphi_nn : 0 ≤ phiB H := by unfold phiB; split_ifs <;> positivity
  refine regime2_reduce_to_bdry hT1 hwT (by linarith only [hT1, hH1]) hphi_nn ?_
  by_cases hT_hi : 11 / 5 ≤ T
  · exact regime2_tail (by positivity) hT_hi (by linarith only [hH1]) (phiB_le_two hH1 hH2)
  · set u := T - 1
    have hu0 : 0 ≤ u := by dsimp [u]; linarith only [hT1]
    have hu1 : u ≤ 6 / 5 := by dsimp [u]; linarith only [hT_hi]
    have hT_eq : T = 1 + u := by dsimp [u]; ring
    have hmaxL : max (-(2 * T + H)) 0 = 0 := max_eq_right (by linarith only [hT1, hH1])
    have hmaxU : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hT1, hH1])
    unfold rhsCubic; rw [hmaxL, hmaxU, mul_zero, add_zero]
    set D5 := 1 + 2 * u + (2 * u) ^ 2 / 2 + (2 * u) ^ 3 / 6 + (2 * u) ^ 4 / 24 + (2 * u) ^ 5 / 120
    set E4 := 1 + (3 / 5) * u + ((3 / 5) * u) ^ 2 / 2 + ((3 / 5) * u) ^ 3 / 6 + ((3 / 5) * u) ^ 4 / 18
    have hD5_pos : 0 < D5 := by dsimp [D5]; positivity
    have hE4_pos : 0 < E4 := by dsimp [E4]; positivity
    have hexp_neg2 : Real.exp (-2 * u) ≤ 1 / D5 := by
      have : -2 * u = -(2 * u) := by ring
      rw [this, Real.exp_neg, one_div]
      exact inv_anti₀ hD5_pos (exp_ge_D5 (by linarith only [hu0]))
    have hexp_neg35 : 1 / E4 ≤ Real.exp (-(3 / 5) * u) := by
      have : -(3 / 5) * u = -((3 / 5) * u) := by ring
      rw [this, Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (exp_le_deg4_on_18_25 (by linarith only [hu0]) (by linarith only [hu1]))
    have h2 : ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2) / E4 ≤
        Real.exp (-(3 / 5) * u) * ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2) :=
      div_le_mul_of_one_div_le (by positivity) hexp_neg35
    by_cases h23 : H ≤ 2 / 3
    · have hphi := phiB_le_mid3 hH1 h23
      have h1 : 4 * T ^ 2 * Real.exp (-2 * u) * phiB H ≤ 4 * T ^ 2 * phiB_mid3 H / D5 := by
        have hA := mul_le_div_of_le_one_div (by positivity : 0 ≤ 4 * T ^ 2) hexp_neg2
        have hB := mul_le_mul hA hphi hphi_nn (by positivity)
        simpa only [div_mul_eq_mul_div] using hB
      have hnn := check2DCert_sound (x := u) (y := H)
        (by decide) (by decide) (by decide) (by decide) chk_r2_B1
        (zero_div_le hu0) (le_ofNat_div hu1)
        (one_div_ofNat_le hH1) (le_ofNat_div h23)
      have hid := r2_B1_id u H; dsimp only at hid
      rw [hid, ← hT_eq] at hnn; clear hid
      have h3 : 4 * T ^ 2 * phiB_mid3 H / D5 ≤ 1 + 2 * T + H +
          ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2) / E4 := by
        rw [div_le_iff₀ hD5_pos]
        have hmul : 4 * T ^ 2 * phiB_mid3 H * E4 ≤
            (1 + 2 * T + H) * D5 * E4 +
              ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2) * D5 :=
          le_of_scale_sub_nonneg (by positivity) hnn
        have hdiv := (le_div_iff₀ hE4_pos).mpr hmul
        have hrew : ((1 + 2 * T + H) * D5 * E4 +
            ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2) * D5) / E4 =
            (1 + 2 * T + H +
              ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2) / E4) * D5 := by
          field_simp [ne_of_gt hE4_pos]
        rw [hrew] at hdiv; exact hdiv
      dsimp only [u] at h1 h2; rw [← add_assoc (1 : ℝ) (2 * T) H]; exact trans_add_le h1 h2 h3
    · have hge : 2 / 3 ≤ H := le_of_not_ge h23
      have hphi := phiB_le_hi3 hge hH2
      have h1 : 4 * T ^ 2 * Real.exp (-2 * u) * phiB H ≤ 4 * T ^ 2 * phiB_hi3 H / D5 := by
        have hA := mul_le_div_of_le_one_div (by positivity : 0 ≤ 4 * T ^ 2) hexp_neg2
        have hB := mul_le_mul hA hphi hphi_nn (by positivity)
        simpa only [div_mul_eq_mul_div] using hB
      have hnn := check2DCert_sound (x := u) (y := H)
        (by decide) (by decide) (by decide) (by decide) chk_r2_B2
        (zero_div_le hu0) (le_ofNat_div hu1)
        (ofNat_div_le hge) (le_self_div_ofNat hH2)
      have hid := r2_B2_id u H; dsimp only at hid
      rw [hid, ← hT_eq] at hnn; clear hid
      have h3 : 4 * T ^ 2 * phiB_hi3 H / D5 ≤ 1 + 2 * T + H +
          ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2) / E4 := by
        rw [div_le_iff₀ hD5_pos]
        have hmul : 4 * T ^ 2 * phiB_hi3 H * E4 ≤
            (1 + 2 * T + H) * D5 * E4 +
              ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2) * D5 :=
          le_of_scale_sub_nonneg (by positivity) hnn
        have hdiv := (le_div_iff₀ hE4_pos).mpr hmul
        have hrew : ((1 + 2 * T + H) * D5 * E4 +
            ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2) * D5) / E4 =
            (1 + 2 * T + H +
              ((5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2) / E4) * D5 := by
          field_simp [ne_of_gt hE4_pos]
        rw [hrew] at hdiv; exact hdiv
      dsimp only [u] at h1 h2; rw [← add_assoc (1 : ℝ) (2 * T) H]; exact trans_add_le h1 h2 h3

end ScalarMasterCubicG
end
