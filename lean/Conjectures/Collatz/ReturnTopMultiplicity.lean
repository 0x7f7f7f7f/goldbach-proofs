import Mathlib
import Conjectures.Collatz.InverseSublinearBias

namespace TopMultiplicityCore

/-- binomial ratio bound in ℕ -/
theorem choose_ratio_nat (n d : ℕ) (hdn : d ≤ n) :
    ∀ j k : ℕ, k + j = d → Nat.choose n k * (n + 1 - d) ^ j ≤ Nat.choose n d * d ^ j := by
  intro j
  induction j with
  | zero => intro k hk; simp at hk; subst hk; simp
  | succ j ih =>
    intro k hk
    have h1 := ih (k+1) (by omega)
    have h2 := Nat.choose_succ_right_eq n k
    have h3 : n + 1 - d ≤ n - k := by omega
    have h4 : k + 1 ≤ d := by omega
    calc Nat.choose n k * (n + 1 - d) ^ (j+1)
        = (Nat.choose n k * (n + 1 - d)) * (n + 1 - d) ^ j := by ring
      _ ≤ (Nat.choose n k * (n - k)) * (n + 1 - d) ^ j := by gcongr
      _ = (Nat.choose n (k+1) * (n + 1 - d) ^ j) * (k+1) := by rw [← h2]; ring
      _ ≤ (Nat.choose n d * d ^ j) * d := by gcongr
      _ = Nat.choose n d * d ^ (j+1) := by ring

theorem choose_ratio_real (n d k : ℕ) (hkd : k ≤ d) (hdn : d ≤ n) :
    (Nat.choose n k : ℝ) ≤ (Nat.choose n d : ℝ) * ((d : ℝ) / ((n : ℝ) + 1 - d)) ^ (d - k) := by
  have h := choose_ratio_nat n d hdn (d - k) k (by omega)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 - d := by
    have : (d : ℝ) ≤ n := by exact_mod_cast hdn
    linarith
  have hc : ((n + 1 - d : ℕ) : ℝ) = (n : ℝ) + 1 - d := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h' : (Nat.choose n k : ℝ) * ((n : ℝ) + 1 - d) ^ (d - k) ≤
      (Nat.choose n d : ℝ) * (d : ℝ) ^ (d - k) := by
    rw [← hc]; exact_mod_cast h
  rw [div_pow, mul_div_assoc']
  rw [le_div_iff₀ (by positivity)]
  exact h'

theorem choose_pred_ratio (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    (Nat.choose n (d-1) : ℝ) * ((n : ℝ) + 1 - d) = (Nat.choose n d : ℝ) * d := by
  have h2 := Nat.choose_succ_right_eq n (d-1)
  have e : d - 1 + 1 = d := by omega
  rw [e] at h2
  have hc : ((n - (d - 1) : ℕ) : ℝ) = (n : ℝ) + 1 - d := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hd]; push_cast; ring
  have h3 : ((Nat.choose n d * d : ℕ) : ℝ) = ((Nat.choose n (d-1) * (n - (d-1)) : ℕ) : ℝ) := by
    rw [h2]
  push_cast at h3
  rw [hc] at h3
  linarith

/-- case k = d -/
theorem case_top (q1 q2 g C1 x1 x2 u : ℝ) (hC1 : 0 < C1)
    (hx1 : x1 = 2 * x2) (hx1u : 0 ≤ x1) (hu : x1 ≤ u)
    (h1 : |q1 - 1 - g * x1| ≤ C1 * x1 ^ 2) (h2 : |q2 - 1 - g * x2| ≤ C1 * x2 ^ 2) :
    |2 * q2 - q1 - 1| ≤ 2 * C1 * u ^ 2 := by
  have e : 2 * q2 - q1 - 1 = 2 * (q2 - 1 - g * x2) - (q1 - 1 - g * x1) := by
    rw [hx1]; ring
  rw [e]
  have hx2 : x2 ^ 2 ≤ u ^ 2 / 4 := by
    have : x2 = x1 / 2 := by linarith
    rw [this]
    have : x1 ^ 2 ≤ u ^ 2 := by nlinarith
    nlinarith
  have hx1' : x1 ^ 2 ≤ u ^ 2 := by nlinarith
  calc |2 * (q2 - 1 - g * x2) - (q1 - 1 - g * x1)|
      ≤ |2 * (q2 - 1 - g * x2)| + |q1 - 1 - g * x1| := abs_sub _ _
    _ = 2 * |q2 - 1 - g * x2| + |q1 - 1 - g * x1| := by
        rw [abs_mul]; norm_num
    _ ≤ 2 * (C1 * x2 ^ 2) + C1 * x1 ^ 2 := by linarith
    _ ≤ 2 * (C1 * (u ^ 2 / 4)) + C1 * u ^ 2 := by gcongr
    _ ≤ 2 * C1 * u ^ 2 := by nlinarith [sq_nonneg u]

/-- crude bound on q -/
theorem q_dev (q g C1 x u : ℝ) (hC1 : 0 < C1) (hg : |g| ≤ 7) (hx0 : 0 ≤ x) (hxu : x ≤ u) (hu1 : u ≤ 1)
    (h : |q - 1 - g * x| ≤ C1 * x ^ 2) : |q - 1| ≤ (7 + C1) * u := by
  have hgx : |g * x| ≤ 7 * u := by
    rw [abs_mul, abs_of_nonneg hx0]
    nlinarith [abs_nonneg g]
  have hx2 : C1 * x ^ 2 ≤ C1 * u := by
    have : x ^ 2 ≤ u := by nlinarith
    nlinarith
  calc |q - 1| = |(q - 1 - g * x) + g * x| := by ring_nf
    _ ≤ |q - 1 - g * x| + |g * x| := abs_add_le _ _
    _ ≤ (7 + C1) * u := by linarith

/-- case k = d - 1 -/
theorem case_next (q1 q2 r1 r2 d L C1 u : ℝ) (hC1 : 0 < C1) (hd1 : 1 ≤ d) (hL : 0 < L)
    (hdL : 6 * d ≤ L) (hu : d / L ≤ u)
    (hr1 : r1 * (L + 1 - d) = d) (hr2 : r2 * (2 * L + 1 - d) = d)
    (hq1 : |q1 - 1| ≤ (7 + C1) * u) (hq2 : |q2 - 1| ≤ (7 + C1) * u) :
    |2 * (3 * r2 * q2) - 3 * r1 * q1| ≤ (6 + 12 * (7 + C1)) * u ^ 2 := by
  have hd : 0 ≤ d := by linarith
  have a1 : L / 2 ≤ L + 1 - d := by linarith
  have a2 : L ≤ 2 * L + 1 - d := by linarith
  have a1p : 0 < L + 1 - d := by linarith
  have a2p : 0 < 2 * L + 1 - d := by linarith
  have hdu : d ≤ u * L := by rwa [div_le_iff₀ hL] at hu
  have hu0 : 0 ≤ u := le_trans (div_nonneg hd hL.le) hu
  have er1 : r1 = d / (L + 1 - d) := by field_simp; linarith
  have er2 : r2 = d / (2 * L + 1 - d) := by field_simp; linarith
  have r1n : 0 ≤ r1 := by rw [er1]; positivity
  have r2n : 0 ≤ r2 := by rw [er2]; positivity
  have r1b : r1 ≤ 2 * u := by
    rw [er1, div_le_iff₀ a1p]; nlinarith
  have r2b : r2 ≤ u := by
    rw [er2, div_le_iff₀ a2p]; nlinarith
  have diff : 2 * r2 - r1 = d * (1 - d) / ((L + 1 - d) * (2 * L + 1 - d)) := by
    rw [er1, er2]; field_simp; ring
  have diffb : |2 * r2 - r1| ≤ 2 * u ^ 2 := by
    rw [diff, abs_div, abs_of_pos (by positivity : (0:ℝ) < (L + 1 - d) * (2 * L + 1 - d))]
    rw [div_le_iff₀ (by positivity)]
    have hab : |d * (1 - d)| ≤ d ^ 2 := by
      rw [abs_mul, abs_of_nonneg hd, abs_of_nonpos (by linarith : 1 - d ≤ 0)]
      nlinarith
    have hprod : L ^ 2 / 2 ≤ (L + 1 - d) * (2 * L + 1 - d) := by nlinarith
    have hd2 : d ^ 2 ≤ u ^ 2 * L ^ 2 := by
      have : d ^ 2 ≤ (u * L) ^ 2 := by gcongr
      nlinarith
    nlinarith [sq_nonneg u]
  have e : 2 * (3 * r2 * q2) - 3 * r1 * q1 =
      3 * (2 * r2 - r1) + 6 * r2 * (q2 - 1) - 3 * r1 * (q1 - 1) := by ring
  rw [e]
  have t1 : |3 * (2 * r2 - r1)| ≤ 6 * u ^ 2 := by
    rw [abs_mul]; norm_num; linarith
  have t2 : |6 * r2 * (q2 - 1)| ≤ 6 * u * ((7 + C1) * u) := by
    rw [abs_mul, abs_mul, abs_of_nonneg r2n]; norm_num
    have := abs_nonneg (q2 - 1)
    nlinarith
  have t3 : |3 * r1 * (q1 - 1)| ≤ 3 * (2 * u) * ((7 + C1) * u) := by
    rw [abs_mul, abs_mul, abs_of_nonneg r1n]; norm_num
    have := abs_nonneg (q1 - 1)
    nlinarith
  calc |3 * (2 * r2 - r1) + 6 * r2 * (q2 - 1) - 3 * r1 * (q1 - 1)|
      ≤ |3 * (2 * r2 - r1) + 6 * r2 * (q2 - 1)| + |3 * r1 * (q1 - 1)| := abs_sub _ _
    _ ≤ |3 * (2 * r2 - r1)| + |6 * r2 * (q2 - 1)| + |3 * r1 * (q1 - 1)| := by
        linarith [abs_add_le (3 * (2 * r2 - r1)) (6 * r2 * (q2 - 1))]
    _ ≤ (6 + 12 * (7 + C1)) * u ^ 2 := by nlinarith


theorem a_eq (n d k Fv : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) (hkn : k ≤ n) :
    ((2 * 3 ^ (d-1) * Fv : ℕ) : ℝ) / (Nat.choose n d : ℝ) =
      (3 : ℝ) ^ (d - k) * ((Nat.choose n k : ℝ) / (Nat.choose n d : ℝ)) *
        (((2 * 3 ^ (k-1) * Fv : ℕ) : ℝ) / (Nat.choose n k : ℝ)) := by
  have hc : (0 : ℝ) < Nat.choose n k := by exact_mod_cast Nat.choose_pos hkn
  have e : d - 1 = (d - k) + (k - 1) := by omega
  push_cast
  rw [e, pow_add]
  field_simp

theorem ratio_small (n d k L D : ℕ) (hkd : k ≤ d) (hdD : d ≤ D) (hL : L ≤ n) (h6 : 6 * D ≤ L)
    (hLp : 0 < L) :
    (3 : ℝ) ^ (d - k) * ((Nat.choose n k : ℝ) / (Nat.choose n d : ℝ)) ≤
      (6 * ((D : ℝ) / L)) ^ (d - k) := by
  have hdn : d ≤ n := by omega
  have hcd : (0 : ℝ) < Nat.choose n d := by exact_mod_cast Nat.choose_pos hdn
  have hr := choose_ratio_real n d k hkd hdn
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLp
  have hnL : (L : ℝ) ≤ n := by exact_mod_cast hL
  have hdD' : (d : ℝ) ≤ D := by exact_mod_cast hdD
  have h6' : 6 * (D : ℝ) ≤ L := by exact_mod_cast h6
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hpos : (0 : ℝ) < (n : ℝ) + 1 - d := by linarith
  have hr' : (Nat.choose n k : ℝ) / (Nat.choose n d : ℝ) ≤ ((d : ℝ) / ((n : ℝ) + 1 - d)) ^ (d - k) := by
    rw [div_le_iff₀ hcd]; linarith
  have hb : 3 * ((d : ℝ) / ((n : ℝ) + 1 - d)) ≤ 6 * ((D : ℝ) / L) := by
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hpos hLr]
    nlinarith
  calc (3 : ℝ) ^ (d - k) * ((Nat.choose n k : ℝ) / (Nat.choose n d : ℝ))
      ≤ (3 : ℝ) ^ (d - k) * ((d : ℝ) / ((n : ℝ) + 1 - d)) ^ (d - k) := by gcongr
    _ = (3 * ((d : ℝ) / ((n : ℝ) + 1 - d))) ^ (d - k) := by rw [mul_pow]
    _ ≤ (6 * ((D : ℝ) / L)) ^ (d - k) := by
        apply pow_le_pow_left₀ (by positivity) hb

theorem pred_ratio (n d L D : ℕ) (hd : 1 ≤ d) (hdD : d ≤ D) (hL : L ≤ n) (h6 : 6 * D ≤ L) :
    ((Nat.choose n (d-1) : ℝ) / (Nat.choose n d : ℝ)) * ((n : ℝ) + 1 - d) = d := by
  have hdn : d ≤ n := by omega
  have hcd : (0 : ℝ) < Nat.choose n d := by exact_mod_cast Nat.choose_pos hdn
  have := choose_pred_ratio n d hd hdn
  field_simp
  linarith

/-- case k ≤ d - 2 -/
theorem case_low (a1 a2 q1 q2 s1 s2 C1 u : ℝ) (hC1 : 0 < C1) (hu0 : 0 ≤ u)
    (ha1 : a1 = s1 * q1) (ha2 : a2 = s2 * q2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (hs1b : s1 ≤ 36 * u ^ 2) (hs2b : s2 ≤ 36 * u ^ 2)
    (hq1 : |q1| ≤ 8 + C1) (hq2 : |q2| ≤ 8 + C1) :
    |2 * a2 - a1| ≤ 108 * (8 + C1) * u ^ 2 := by
  have t1 : |a1| ≤ 36 * u ^ 2 * (8 + C1) := by
    rw [ha1, abs_mul, abs_of_nonneg hs1]
    have := abs_nonneg q1
    nlinarith
  have t2 : |a2| ≤ 36 * u ^ 2 * (8 + C1) := by
    rw [ha2, abs_mul, abs_of_nonneg hs2]
    have := abs_nonneg q2
    nlinarith
  calc |2 * a2 - a1| ≤ |2 * a2| + |a1| := abs_sub _ _
    _ = 2 * |a2| + |a1| := by rw [abs_mul]; norm_num
    _ ≤ 108 * (8 + C1) * u ^ 2 := by nlinarith

theorem q_abs (q g C1 x : ℝ) (hC1 : 0 < C1) (hg : |g| ≤ 7) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : |q - 1 - g * x| ≤ C1 * x ^ 2) : |q| ≤ 8 + C1 := by
  have hgx : |g * x| ≤ 7 := by
    rw [abs_mul, abs_of_nonneg hx0]
    nlinarith [abs_nonneg g]
  have hx2 : C1 * x ^ 2 ≤ C1 := by
    have : x ^ 2 ≤ 1 := by nlinarith
    nlinarith
  rw [abs_le] at h hgx ⊢
  constructor <;> linarith [h.1, h.2, hgx.1, hgx.2]


theorem term_bound (F : ℕ → ℕ → ℕ → ℕ) (g : ℕ → ℝ) (M : ℕ) (C1 : ℝ) (hM : 1 ≤ M) (hC1 : 0 < C1)
    (hg : ∀ z, |g z| ≤ 7)
    (hb : ∀ n k z : ℕ, 2 ≤ k → M * k ≤ n → z % 3 ≠ 0 →
      |((2 * 3 ^ (k-1) * F n k z : ℕ) : ℝ) / (Nat.choose n k : ℝ) - 1 - g z * ((k : ℝ) / (n : ℝ))|
        ≤ C1 * ((k : ℝ) / (n : ℝ)) ^ 2)
    (L D d k z : ℕ) (hk : 2 ≤ k) (hkd : k ≤ d) (hdD : d ≤ D) (hz : z % 3 ≠ 0)
    (hL : 6 * M * D ≤ L) :
    |2 * (((2 * 3 ^ (d-1) * F (2*L) k z : ℕ) : ℝ) / (Nat.choose (2*L) d : ℝ))
      - ((2 * 3 ^ (d-1) * F L k z : ℕ) : ℝ) / (Nat.choose L d : ℝ)
      - (if k = d then 1 else 0)| ≤ 108 * (8 + C1) * ((D : ℝ) / L) ^ 2 := by
  have h6 : 6 * D ≤ L := by nlinarith
  have hLp : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLp
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast (le_trans hk (le_trans hkd hdD))
  have h6r : 6 * (D : ℝ) ≤ L := by exact_mod_cast h6
  have hkr : (k : ℝ) ≤ D := by exact_mod_cast (le_trans hkd hdD)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  set u : ℝ := (D : ℝ) / L with hu
  have hu0 : 0 ≤ u := by positivity
  have hu6 : 6 * u ≤ 1 := by rw [hu, mul_div_assoc', div_le_one hLr]; linarith
  have hu1 : u ≤ 1 := by linarith
  have hMk : M * k ≤ L := by
    have : M * k ≤ M * D := Nat.mul_le_mul_left _ (le_trans hkd hdD)
    nlinarith
  have b1 := hb L k z hk hMk hz
  have b2 := hb (2*L) k z hk (by omega) hz
  have hx1 : (k : ℝ) / L ≤ u := by
    rw [hu]; exact div_le_div_of_nonneg_right hkr hLr.le
  have hx2 : (k : ℝ) / ((2*L : ℕ) : ℝ) ≤ u := by
    rw [hu]; push_cast
    rw [div_le_div_iff₀ (by positivity) hLr]; nlinarith
  have hx10 : (0 : ℝ) ≤ (k : ℝ) / L := by positivity
  have hx20 : (0 : ℝ) ≤ (k : ℝ) / ((2*L : ℕ) : ℝ) := by positivity
  rw [a_eq (2*L) d k _ (by omega) hkd (by omega), a_eq L d k _ (by omega) hkd (by omega)]
  set q1 := ((2 * 3 ^ (k-1) * F L k z : ℕ) : ℝ) / (Nat.choose L k : ℝ) with hq1
  set q2 := ((2 * 3 ^ (k-1) * F (2*L) k z : ℕ) : ℝ) / (Nat.choose (2*L) k : ℝ) with hq2
  have hK : 0 ≤ 108 * (8 + C1) * u ^ 2 := by positivity
  rcases Nat.lt_or_ge k d with hlt | hge
  · rw [if_neg (by omega)]
    rcases Nat.lt_or_ge (k + 1) d with hlt2 | hge2
    · -- low layers
      have hs1 := ratio_small L d k L D hkd hdD le_rfl h6 hLp
      have hs2 := ratio_small (2*L) d k L D hkd hdD (by omega) h6 hLp
      have hpow : (6 * u) ^ (d - k) ≤ 36 * u ^ 2 := by
        have : (6 * u) ^ (d - k) ≤ (6 * u) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) hu6 (by omega)
        nlinarith
      have hc1 : (0 : ℝ) < Nat.choose L d := by exact_mod_cast Nat.choose_pos (by omega)
      have hc2 : (0 : ℝ) < Nat.choose (2*L) d := by exact_mod_cast Nat.choose_pos (by omega)
      have := case_low ((3 : ℝ) ^ (d - k) * ((Nat.choose L k : ℝ) / (Nat.choose L d : ℝ)) * q1)
        ((3 : ℝ) ^ (d - k) * ((Nat.choose (2*L) k : ℝ) / (Nat.choose (2*L) d : ℝ)) * q2) q1 q2
        ((3 : ℝ) ^ (d - k) * ((Nat.choose L k : ℝ) / (Nat.choose L d : ℝ)))
        ((3 : ℝ) ^ (d - k) * ((Nat.choose (2*L) k : ℝ) / (Nat.choose (2*L) d : ℝ)))
        C1 u hC1 hu0 rfl rfl (by positivity) (by positivity)
        (le_trans hs1 hpow) (le_trans hs2 hpow)
        (q_abs q1 (g z) C1 _ hC1 (hg z) hx10 (le_trans hx1 hu1) b1)
        (q_abs q2 (g z) C1 _ hC1 (hg z) hx20 (le_trans hx2 hu1) b2)
      simpa using this
    · -- next layer k = d - 1
      have hkd1 : k = d - 1 := by omega
      have hdk : d - k = 1 := by omega
      rw [hdk, pow_one]
      have hd1 : 1 ≤ d := by omega
      have r1 := pred_ratio L d L D hd1 hdD le_rfl h6
      have r2 := pred_ratio (2*L) d L D hd1 hdD (by omega) h6
      rw [← hkd1] at r1 r2
      have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have hdDr : (d : ℝ) ≤ D := by exact_mod_cast hdD
      have h6d : 6 * (d : ℝ) ≤ L := by linarith
      have hdu : (d : ℝ) / L ≤ u := by rw [hu]; exact div_le_div_of_nonneg_right hdDr hLr.le
      push_cast at r2
      have := case_next q1 q2 ((Nat.choose L k : ℝ) / (Nat.choose L d : ℝ))
        ((Nat.choose (2*L) k : ℝ) / (Nat.choose (2*L) d : ℝ)) d L C1 u hC1 hdr hLr h6d hdu
        r1 r2
        (q_dev q1 (g z) C1 _ u hC1 (hg z) hx10 hx1 hu1 b1)
        (q_dev q2 (g z) C1 _ u hC1 (hg z) hx20 hx2 hu1 b2)
      have hcmp : (6 + 12 * (7 + C1)) * u ^ 2 ≤ 108 * (8 + C1) * u ^ 2 := by
        have : 0 ≤ u ^ 2 := sq_nonneg u
        nlinarith
      have e : 2 * (3 * ((Nat.choose (2*L) k : ℝ) / (Nat.choose (2*L) d : ℝ)) * q2)
          - 3 * ((Nat.choose L k : ℝ) / (Nat.choose L d : ℝ)) * q1 - 0 =
          2 * (3 * ((Nat.choose (2*L) k : ℝ) / (Nat.choose (2*L) d : ℝ)) * q2)
          - 3 * ((Nat.choose L k : ℝ) / (Nat.choose L d : ℝ)) * q1 := by ring
      rw [e]
      linarith
  · have hkd' : k = d := le_antisymm hkd hge
    subst hkd'
    rw [if_pos rfl]
    have hc1 : (Nat.choose L k : ℝ) ≠ 0 := by
      have : (0 : ℝ) < Nat.choose L k := by exact_mod_cast Nat.choose_pos (by omega)
      exact this.ne'
    have hc2 : (Nat.choose (2*L) k : ℝ) ≠ 0 := by
      have : (0 : ℝ) < Nat.choose (2*L) k := by exact_mod_cast Nat.choose_pos (by omega)
      exact this.ne'
    simp only [Nat.sub_self, pow_zero, one_mul, div_self hc1, div_self hc2]
    have hxx : (k : ℝ) / L = 2 * ((k : ℝ) / ((2*L : ℕ) : ℝ)) := by
      push_cast; field_simp
    have := case_top q1 q2 (g z) C1 _ _ u hC1 hxx hx10 hx1 b1 b2
    have hcmp : 2 * C1 * u ^ 2 ≤ 108 * (8 + C1) * u ^ 2 := by
      have : 0 ≤ u ^ 2 := sq_nonneg u
      nlinarith
    linarith


theorem assemble (F : ℕ → ℕ → ℕ → ℕ) (g : ℕ → ℝ) (M : ℕ) (C1 : ℝ) (hM : 1 ≤ M) (hC1 : 0 < C1)
    (hg : ∀ z, |g z| ≤ 7)
    (hb : ∀ n k z : ℕ, 2 ≤ k → M * k ≤ n → z % 3 ≠ 0 →
      |((2 * 3 ^ (k-1) * F n k z : ℕ) : ℝ) / (Nat.choose n k : ℝ) - 1 - g z * ((k : ℝ) / (n : ℝ))|
        ≤ C1 * ((k : ℝ) / (n : ℝ)) ^ 2) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (L D : ℕ) (S : Finset (ℕ × ℕ)),
      (∀ t ∈ S, 2 ≤ t.1 ∧ t.1 ≤ D ∧ t.2 % 3 ≠ 0) → C * (S.card+1) * D^2 ≤ L^2 →
      let W : ℕ → ℕ := fun n => ∑ t ∈ S, F n t.1 t.2;
      let Z : ℕ → ℕ → ℚ := fun n d => ((2 * 3^(d-1) * W n : ℕ) : ℚ) / (Nat.choose n d : ℚ);
      ∀ d : ℕ, 2 ≤ d → d ≤ D → (∀ t ∈ S, t.1 ≤ d) →
        |2 * Z (2*L) d - Z L d - (((S.filter (fun t => t.1 = d)).card : ℕ) : ℚ)| ≤ 1/4 := by
  set K : ℝ := 108 * (8 + C1) with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨36 * M ^ 2 + Nat.ceil (4 * K) + 1, by omega, ?_⟩
  intro L D S hS hC W Z d hd2 hdD hdk
  have hD2 : 2 ≤ D := le_trans hd2 hdD
  have hsq : (6 * M * D) ^ 2 ≤ L ^ 2 := by
    have h1 : (6 * M * D) ^ 2 = 36 * M ^ 2 * D ^ 2 := by ring
    have h2 : 36 * M ^ 2 * D ^ 2 ≤ (36 * M ^ 2 + Nat.ceil (4 * K) + 1) * (S.card + 1) * D ^ 2 := by
      have : 36 * M ^ 2 ≤ (36 * M ^ 2 + Nat.ceil (4 * K) + 1) * (S.card + 1) := by
        nlinarith
      exact Nat.mul_le_mul_right _ this
    omega
  have hL : 6 * M * D ≤ L := (Nat.pow_le_pow_iff_left (by norm_num)).mp hsq
  have hLp : 0 < L := by nlinarith
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLp
  have hCr : ((36 * M ^ 2 + Nat.ceil (4 * K) + 1 : ℕ) : ℝ) * ((S.card : ℝ) + 1) * (D : ℝ) ^ 2
      ≤ (L : ℝ) ^ 2 := by exact_mod_cast hC
  have hceil : 4 * K ≤ ((36 * M ^ 2 + Nat.ceil (4 * K) + 1 : ℕ) : ℝ) := by
    push_cast
    have := Nat.le_ceil (4 * K)
    have : (0 : ℝ) ≤ 36 * (M : ℝ) ^ 2 := by positivity
    linarith
  have hmain : (S.card : ℝ) * (K * ((D : ℝ) / L) ^ 2) ≤ 1 / 4 := by
    rw [div_pow, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
    have hD0 : (0 : ℝ) ≤ (D : ℝ) ^ 2 := by positivity
    have hS0 : (0 : ℝ) ≤ S.card := by positivity
    have : 4 * K * (S.card : ℝ) * (D : ℝ) ^ 2 ≤
        ((36 * M ^ 2 + Nat.ceil (4 * K) + 1 : ℕ) : ℝ) * ((S.card : ℝ) + 1) * (D : ℝ) ^ 2 := by
      have a : 4 * K * (S.card : ℝ) ≤
          ((36 * M ^ 2 + Nat.ceil (4 * K) + 1 : ℕ) : ℝ) * ((S.card : ℝ) + 1) := by
        nlinarith
      exact mul_le_mul_of_nonneg_right a hD0
    nlinarith
  have expand : ((2 * Z (2*L) d - Z L d - (((S.filter (fun t => t.1 = d)).card : ℕ) : ℚ) : ℚ) : ℝ)
      = ∑ t ∈ S, (2 * (((2 * 3 ^ (d-1) * F (2*L) t.1 t.2 : ℕ) : ℝ) / (Nat.choose (2*L) d : ℝ))
        - ((2 * 3 ^ (d-1) * F L t.1 t.2 : ℕ) : ℝ) / (Nat.choose L d : ℝ)
        - (if t.1 = d then 1 else 0)) := by
    simp only [Z, W]
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro x _
    split_ifs <;> simp
  have key : |((2 * Z (2*L) d - Z L d - (((S.filter (fun t => t.1 = d)).card : ℕ) : ℚ) : ℚ) : ℝ)|
      ≤ 1 / 4 := by
    rw [expand]
    calc _ ≤ ∑ t ∈ S, |2 * (((2 * 3 ^ (d-1) * F (2*L) t.1 t.2 : ℕ) : ℝ) / (Nat.choose (2*L) d : ℝ))
        - ((2 * 3 ^ (d-1) * F L t.1 t.2 : ℕ) : ℝ) / (Nat.choose L d : ℝ)
        - (if t.1 = d then 1 else 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ S, K * ((D : ℝ) / L) ^ 2 := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨h1, h2, h3⟩ := hS t ht
        exact term_bound F g M C1 hM hC1 hg hb L D d t.1 t.2 h1 (hdk t ht) hdD h3 hL
      _ = (S.card : ℝ) * (K * ((D : ℝ) / L) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / 4 := hmain
  have key2 : ((|2 * Z (2*L) d - Z L d - (((S.filter (fun t => t.1 = d)).card : ℕ) : ℚ)| : ℚ) : ℝ)
      ≤ ((1 / 4 : ℚ) : ℝ) := by
    rw [Rat.cast_abs]
    have e : ((1 / 4 : ℚ) : ℝ) = 1 / 4 := by norm_num
    rw [e]; exact key
  exact_mod_cast key2


theorem bias_g_bound (z : ℕ) :
    |(fun z : ℕ => let A := (Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ));
      (7 - (A.sum (fun b => (b : ℝ)))) / 2) z| ≤ 7 := by
  simp only
  set A := (Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ))
  have h0 : (0 : ℝ) ≤ A.sum (fun b => (b : ℝ)) := Finset.sum_nonneg (fun _ _ => by positivity)
  have h1 : A.sum (fun b => (b : ℝ)) ≤ (Finset.Icc 1 6 : Finset ℕ).sum (fun b => (b : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have h2 : (Finset.Icc 1 6 : Finset ℕ).sum (fun b => (b : ℝ)) = 21 := by
    rw [← Nat.cast_sum]; norm_num [Finset.sum_Icc_succ_top]
  rw [abs_le]; constructor <;> linarith

end TopMultiplicityCore

theorem Conjectures.Collatz.ReturnTopMultiplicity : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let F : ℕ → ℕ → ℕ → ℕ := fun n k z => ((Finset.Icc 1 (2 ^ n * z)).filter (fun x => V n x = z ∧ ((Finset.range n).filter (fun j => V j x % 2 = 1)).card = k)).card; 
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (L D : ℕ) (S : Finset (ℕ × ℕ)),
      (∀ t ∈ S, 2 ≤ t.1 ∧ t.1 ≤ D ∧ t.2 % 3 ≠ 0) → C * (S.card+1) * D^2 ≤ L^2 →
      let W : ℕ → ℕ := fun n => ∑ t ∈ S, F n t.1 t.2;
      let Z : ℕ → ℕ → ℚ := fun n d => ((2 * 3^(d-1) * W n : ℕ) : ℚ) / (Nat.choose n d : ℚ);
      ∀ d : ℕ, 2 ≤ d → d ≤ D → (∀ t ∈ S, t.1 ≤ d) →
        |2 * Z (2*L) d - Z L d - (((S.filter (fun t => t.1 = d)).card : ℕ) : ℚ)| ≤ 1/4)) := by
  obtain ⟨M, C1, hM, hC1, hbias⟩ := Conjectures.Collatz.InverseSublinearBias
  intro T V F
  exact TopMultiplicityCore.assemble F _ M C1 hM hC1 TopMultiplicityCore.bias_g_bound
    (fun n k z h1 h2 h3 => hbias n k z h1 h2 h3)
