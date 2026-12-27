import Conjectures.Cuts.Refute9d23e16de781e80561548adf.FrequencyBounds
import Mathlib.Algebra.Field.GeomSum

namespace P61.Base

variable (B : Base)

private theorem pair_norm {d : ℕ} (hd : 0 < d) (k u : ℤ)
    (hne : k ≠ 0 ∨ u ≠ 0) :
    1 ≤ |(k : ℝ) - (-B.α)^d * u| * |(k : ℝ) - B.q^d * u| := by
  have hk : (k : ℝ) - (-B.α)^d * u ≠ 0 := by
    by_cases hu : u = 0
    · have hh := hne.resolve_right (not_not.mpr hu)
      simpa [hu] using (Int.cast_ne_zero.mpr hh : (k : ℝ) ≠ 0)
    intro h
    apply (B.irrational_neg_alpha_pow hd).ne_rational k u
    exact (eq_div_iff (Int.cast_ne_zero.mpr hu)).mpr (sub_eq_zero.mp h).symm
  have hq : (k : ℝ) - B.q^d * u ≠ 0 := by
    by_cases hu : u = 0
    · have hh := hne.resolve_right (not_not.mpr hu)
      simpa [hu] using (Int.cast_ne_zero.mpr hh : (k : ℝ) ≠ 0)
    intro h
    apply (B.irrational_neg_alpha_pow hd).ne_rational (B.freqTrace d * u - k) u
    apply (eq_div_iff (Int.cast_ne_zero.mpr hu)).mpr
    push_cast
    rw [B.freqTrace_eq, add_mul]
    linarith
  let n : ℤ := k^2 - B.freqTrace d * k * u + (-(B.b : ℤ))^d * u^2
  have he : ((k : ℝ) - (-B.α)^d * u) * ((k : ℝ) - B.q^d * u) = (n : ℝ) := by
    dsimp [n]
    push_cast
    rw [B.freqTrace_eq, ← B.hmul, ← neg_mul, mul_pow]
    ring
  have hn : n ≠ 0 := by
    intro h
    exact mul_ne_zero hk hq (by rw [he, h, Int.cast_zero])
  rw [← abs_mul, he]
  have hh : (1 : ℤ) ≤ |n| := Int.add_one_le_of_lt (abs_pos.mpr hn)
  exact_mod_cast hh

private theorem layer_gap_of_lt {j l : ℕ} (hlt : j < l) (k u : ℤ)
    (hne : k ≠ 0 ∨ u ≠ 0) :
    1 ≤ |B.lam (j,k) - B.lam (l,u)| * (|(k : ℝ)| + |(u : ℝ)|) := by
  have h := B.pair_norm (Nat.sub_pos_of_lt hlt) k u hne
  have hleft : |(k : ℝ) - (-B.α)^(l-j) * u| ≤ |B.lam (j,k) - B.lam (l,u)| := by
    have he : B.lam (j,k) - B.lam (l,u) =
        (-B.α)^j * ((k : ℝ) - (-B.α)^(l-j) * u) := by
      simp only [lam, mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
    rw [he, abs_mul, abs_pow, abs_neg, abs_of_pos B.alpha_pos]
    exact le_mul_of_one_le_left (abs_nonneg _)
      (one_le_pow₀ (by linarith [B.alpha_ge]))
  have hright : |(k : ℝ) - B.q^(l-j) * u| ≤ |(k : ℝ)| + |(u : ℝ)| := by
    refine (abs_sub _ _).trans (add_le_add (le_refl _) ?_)
    rw [abs_mul, abs_pow, abs_of_pos B.q_pos]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ B.q_pos.le B.q_lt_one.le)
  exact h.trans (mul_le_mul hleft hright (abs_nonneg _) (abs_nonneg _))

theorem interpolation_gap {j l : ℕ} (hne : j ≠ l) {k : ℤ} (hk : k ≠ 0) (u : ℤ) :
    1 ≤ |B.lam (j,k) - B.lam (l,u)| * (|(k : ℝ)| + |(u : ℝ)|) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact B.layer_gap_of_lt h k u (.inl hk)
  rw [abs_sub_comm, add_comm]
  exact B.layer_gap_of_lt h u k (.inr hk)

theorem interpolation_sine {i : ℕ × ℤ} (hi : B.Valid i) {l : ℕ} (hl : i.1 ≠ l)
    (ha : B.α^l ≤ 2 * B.mass i) :
    1 ≤ 3 * B.mass i ^ 2 * |Real.sin (Real.pi * (B.lam i / (-B.α)^l))| := by
  let x := B.lam i / (-B.α)^l
  let u := round x
  have hx : |x - (u : ℝ)| ≤ 1/2 := abs_sub_round x
  have hα : 1 ≤ B.α^l := one_le_pow₀ (by linarith [B.alpha_ge])
  have hm : 1 ≤ B.mass i := B.one_le_mass hi
  have hp : 0 ≤ B.mass i := by linarith
  have habs : |(-B.α)^l| = B.α^l := by rw [abs_pow, abs_neg, abs_of_pos B.alpha_pos]
  have hu : |(u : ℝ)| ≤ 2 * B.mass i := by
    have hxx : |x| ≤ B.mass i := by
      dsimp [x]
      rw [abs_div, habs]
      exact div_le_self (abs_nonneg _) hα
    have hle := abs_sub x (x - (u : ℝ))
    rw [sub_sub_cancel] at hle
    linarith
  have hk : |(i.2 : ℝ)| ≤ B.mass i := by
    rw [B.mass_eq]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith [B.alpha_ge]))
  have hgap := B.interpolation_gap hl hi.1 u
  have he : B.lam (i.1,i.2) - B.lam (l,u) = (-B.α)^l * (x - (u : ℝ)) := by
    have hn : (-B.α)^l ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr B.alpha_pos.ne')
    dsimp [x]
    rw [mul_sub, mul_div_cancel₀ _ hn]
    rfl
  rw [he, abs_mul, habs] at hgap
  have hh : 1 ≤ 6 * B.mass i ^ 2 * |x - (u : ℝ)| := by
    refine hgap.trans ?_
    calc
      _ ≤ (2 * B.mass i * |x - (u : ℝ)|) * (3 * B.mass i) :=
        mul_le_mul (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
          (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hb : |Real.pi * (x - (u : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hs := Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at hs
  have hsin : |Real.sin (Real.pi * (x - (u : ℝ)))| = |Real.sin (Real.pi * x)| := by
    rw [mul_sub, mul_comm Real.pi (u : ℝ), Real.sin_sub_int_mul_pi, abs_mul,
      abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hsin] at hs
  refine hh.trans ?_
  change 6 * B.mass i ^ 2 * |x - (u : ℝ)| ≤ 3 * B.mass i ^ 2 * |Real.sin (Real.pi * x)|
  nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (B.mass i))]

end P61.Base

namespace P61.Interpolation

private theorem e_pow_mul (x : ℝ) (n : ℕ) : e x ^ n = e (x * n) := by
  induction n with
  | zero => simp [e]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, e_add]

private theorem e_ne_one {x : ℝ} (hn : x ≠ 0) (hs : |x| < 1) : e x ≠ 1 := by
  intro he
  have hz : ‖e x - 1‖ = 0 := by simp [he]
  rw [e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_eq_zero] at hz
  have hzero : Real.sin (Real.pi * x) = 0 := by
    rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring] at hz
    linarith
  have hb := abs_lt.mp hs
  have h₀ := Real.pi_pos
  exact mul_ne_zero h₀.ne' hn ((Real.sin_eq_zero_iff_of_lt_of_lt
    (by nlinarith : -Real.pi < Real.pi * x) (by nlinarith)).mp hzero)

noncomputable def grid (M : ℕ) (x : ℝ) : ℂ :=
  ∑ v ∈ Finset.range M, e ((x / M) * (v - ((M : ℝ) - 1) / 2))

theorem grid_origin (M : ℕ) : grid M 0 = M := by
  simp [grid, e]

theorem grid_zero {M : ℕ} {k : ℤ} (hk : k ≠ 0) (hM : |(k : ℝ)| < M) :
    grid M k = 0 := by
  have hpos : (0 : ℝ) < M := lt_of_le_of_lt (abs_nonneg _) hM
  let x := (k : ℝ) / M
  have hx : |x| < 1 := by
    dsimp [x]
    rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos, one_mul]
    exact hM
  have hne := e_ne_one (x := x) (div_ne_zero (Int.cast_ne_zero.mpr hk) hpos.ne') hx
  have hgeom := geom_sum_mul (e x) M
  rw [e_pow_mul, show x * M = (k : ℝ) by exact div_mul_cancel₀ _ hpos.ne',
    e_int, sub_self] at hgeom
  have hsum := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)
  calc
    grid M k = (∑ v ∈ Finset.range M, (e x)^v) * e (-x * ((M : ℝ) - 1) / 2) := by
      rw [grid, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      rw [e_pow_mul, ← e_add]
      dsimp [x]
      congr 1
      ring
    _ = 0 := by rw [hsum, zero_mul]

end P61.Interpolation
