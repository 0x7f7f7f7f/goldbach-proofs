import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Compact

namespace Wave173
noncomputable section
open Real Filter Topology MeasureTheory

def U (a t y : ℝ) := ∑' n : ℤ,
  Complex.exp (Complex.I*((Real.pi*(1/2)*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
    ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))
def I (a p : ℝ) :=
  (∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2),
      ‖U a t y‖^p)/(2*Real.pi*Real.sqrt a)
def a (β : ℝ) := (Real.log β+2*Real.log (Real.log β))/(2*Real.pi)
def q (u : ℝ) := Real.exp (-Real.pi*u)
def D (u y : ℝ) :=
  12 * q u ^ 2 + 2 * q u * (Real.exp (2 * Real.pi * Real.sqrt u * |y|) - 1)
def amp (u t y : ℝ) := ‖U u t y‖ / Real.exp (-Real.pi * y^2)
def cell (u : ℝ) : Set ℝ := Set.Icc (-Real.sqrt u/2) (Real.sqrt u/2)
def strip (u : ℝ) := {p : ℝ × ℝ | p.2 ∈ cell u}
def close : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop,
  ∀ t y : ℝ, y ∈ cell (a β) → |amp (a β) t y - 1| ≤ ε * (β⁻¹ + y^2)

end
end Wave173

namespace Wave173.Pair

open Real MeasureTheory
noncomputable section

def term (u t y n : ℝ) : ℂ :=
  Complex.exp (((π / 2 * n^2 + n*t : ℝ) : ℂ) * Complex.I) *
    ((Real.exp (-π*u*n^2 - 2*π*√u*n*y)) : ℂ)

def tail (u t y s : ℝ) : ℂ := ∑' k : ℕ, term u t y (s * (k + 2))

theorem term_norm (u t y n : ℝ) :
    ‖term u t y n‖ = Real.exp (-π*u*n^2 - 2*π*√u*n*y) := by
  rw [term, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem term_upper (u t y s : ℝ) (hu : 1 ≤ u) (hy : y ∈ cell u)
    (hs : s = 1 ∨ s = -1) (k : ℕ) : ‖term u t y (s * (k + 2))‖ ≤ q u ^ (k+2) := by
  have hu' : 0 < u := by linarith
  have hsy : -(√u)/2 ≤ s*y := by
    rcases hs with rfl | rfl <;> linarith [hy.1, hy.2]
  have hsq : s^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hx := mul_le_mul_of_nonneg_left hsy
    (show 0 ≤ 2*π*√u*((k : ℝ)+2) by positivity)
  have hk : 0 ≤ π*u*((k : ℝ)+2)*k := by positivity
  rw [term_norm, q, ← Real.exp_nat_mul, Real.exp_le_exp, mul_pow, hsq, one_mul]
  push_cast
  have ht := Real.sq_sqrt hu'.le
  linear_combination hx + hk + (π * ((k : ℝ) + 2)) * ht

theorem q_bound (u : ℝ) (hu : 1 ≤ u) : q u ≤ 1/2 := by
  rw [q, neg_mul, Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
  have h := mul_le_mul_of_nonneg_left hu Real.pi_pos.le
  norm_num
  linarith [Real.add_one_le_exp (π*u), Real.pi_gt_three]

theorem geom (u : ℝ) (hu : 1 ≤ u) :
    HasSum (fun k : ℕ => q u ^ (k+2)) ((1-q u)⁻¹ * q u ^ 2) := by
  simp_rw [pow_add]
  exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le
    (show q u < 1 by linarith [q_bound u hu])).mul_right _

theorem tail_sum (u t y s : ℝ) (hu : 1 ≤ u) (hy : y ∈ cell u)
    (hs : s = 1 ∨ s = -1) :
    HasSum (fun k : ℕ => term u t y (s * (k + 2))) (tail u t y s) :=
  (Summable.of_norm_bounded (geom u hu).summable (term_upper u t y s hu hy hs)).hasSum

theorem tail_bound (u t y s : ℝ) (hu : 1 ≤ u) (hy : y ∈ cell u)
    (hs : s = 1 ∨ s = -1) : ‖tail u t y s‖ ≤ 2 * q u ^ 2 := by
  apply le_trans ((tail_sum u t y s hu hy hs).norm_le_of_bounded
    (geom u hu) (term_upper u t y s hu hy hs))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [inv_le_comm₀ (by linarith [q_bound u hu]) (by norm_num)]
  linarith [q_bound u hu]

theorem tail_cont (u s : ℝ) (hu : 1 ≤ u) (hs : s = 1 ∨ s = -1) :
    ContinuousOn (fun p : ℝ × ℝ => tail u p.1 p.2 s) (strip u) := by
  apply continuousOn_tsum (f := fun (k : ℕ) (p : ℝ × ℝ) =>
      term u p.1 p.2 (s * (k+2))) _ (geom u hu).summable
  · exact fun k p hp => term_upper u _ _ _ hu hp hs k
  · intro k
    unfold term
    fun_prop

def center (u t y : ℝ) : ℂ :=
  1 + (term u t y 1 + term u t y (-1)) + (tail u t y 1 + tail u t y (-1))

theorem sum (u t y : ℝ) (hu : 1 ≤ u) (hy : y ∈ cell u) :
    HasSum (fun n : ℤ => term u t y n) (center u t y) := by
  have hp : HasSum (fun k : ℕ => term u t y k)
      (tail u t y 1 + (1 + term u t y 1)) := by
    have h : HasSum (fun k : ℕ => term u t y ((k+2 : ℕ) : ℝ)) (tail u t y 1) := by
      simpa only [one_mul, Nat.cast_add, Nat.cast_ofNat] using
        tail_sum u t y 1 hu hy (.inl rfl)
    have h0 : term u t y 0 = 1 := by simp [term]
    simpa [Finset.sum_range_succ, h0] using
      (hasSum_nat_add_iff (f := fun k : ℕ => term u t y k) 2).mp h
  have hn : HasSum (fun k : ℕ => term u t y (-(k+1 : ℝ)))
      (tail u t y (-1) + term u t y (-1)) := by
    have h : HasSum (fun k : ℕ => term u t y (-(((k+1 : ℕ) : ℝ)+1)))
        (tail u t y (-1)) := by
      refine (tail_sum u t y (-1) hu hy (.inr rfl)).congr_fun ?_
      intro k
      push_cast
      congr 1
      ring
    simpa using (hasSum_nat_add_iff (f := fun k : ℕ => term u t y (-(k+1 : ℝ))) 1).mp h
  rw [show center u t y = (tail u t y 1 + (1 + term u t y 1)) +
      (tail u t y (-1) + term u t y (-1)) by unfold center; ring]
  refine (hp.int_rec hn).congr_fun ?_
  intro n
  cases n <;> simp

theorem U_eq (u t y : ℝ) (hu : 1 ≤ u) (hy : y ∈ cell u) :
    U u t y = ((Real.exp (-π*y^2)) : ℂ) * center u t y := by
  apply HasSum.tsum_eq
  refine ((sum u t y hu hy).mul_left ((Real.exp (-π*y^2)) : ℂ)).congr_fun ?_
  intro n
  unfold term
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  have he : (↑(√u) : ℂ)^2 = ↑u := by exact_mod_cast Real.sq_sqrt (show 0 ≤ u by linarith)
  linear_combination - (π : ℂ) * (n : ℂ)^2 * he

theorem cont (u : ℝ) (hu : 1 ≤ u) :
    ContinuousOn (fun p : ℝ × ℝ => U u p.1 p.2) (strip u) := by
  have h : ContinuousOn (fun p : ℝ × ℝ => ((Real.exp (-π*p.2^2)) : ℂ) *
      center u p.1 p.2) (strip u) := by
    unfold center
    apply ContinuousOn.mul
    · fun_prop
    apply ContinuousOn.add
    · unfold term
      fun_prop
    · exact (tail_cont u 1 hu (.inl rfl)).add (tail_cont u (-1) hu (.inr rfl))
  exact h.congr (fun p hp => U_eq u p.1 p.2 hu hp)

theorem amp_eq (u t y : ℝ) (hu : 1 ≤ u) (hy : y ∈ cell u) : amp u t y = ‖center u t y‖ := by
  rw [amp, U_eq u t y hu hy, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

theorem exp_err (z : ℝ) : |Real.exp z - 1| ≤ Real.exp |z| - 1 := by
  apply abs_le.mpr
  exact ⟨by linarith [Real.add_one_le_exp z, Real.add_one_le_exp |z|, neg_le_abs z],
    by linarith [Real.exp_le_exp.mpr (le_abs_self z)]⟩

theorem err (u t y s : ℝ) (hs : s = 1 ∨ s = -1) :
    ‖term u t y s - term u t 0 s‖ ≤ q u * (Real.exp (2*π*√u*|y|) - 1) := by
  have hsq : s^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hab : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have he : term u t y s - term u t 0 s =
      term u t 0 s * ((Real.exp (-(2*π*√u*s*y)) - 1 : ℝ) : ℂ) := by
    unfold term
    rw [mul_zero, sub_zero, sub_eq_add_neg (-π*u*s^2), Real.exp_add, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [he, norm_mul, term_norm, hsq, mul_one, mul_zero, sub_zero, Complex.norm_real,
    Real.norm_eq_abs, q]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h := exp_err (-(2*π*√u*s*y))
  rwa [abs_neg, abs_mul, abs_mul _ s, abs_of_nonneg (by positivity : 0 ≤ 2*π*√u),
    hab, mul_one] at h

theorem first (u t : ℝ) :
    term u t 0 1 + term u t 0 (-1) = (((2 * q u * cos t : ℝ)) : ℂ) * Complex.I := by
  have hp : term u t 0 1 = Complex.I * Complex.exp ((t : ℂ)*Complex.I) * (q u : ℂ) := by
    simp only [term, one_pow, mul_one, mul_zero, sub_zero, one_mul,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat, add_mul, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I, q]
  have hn : term u t 0 (-1) = Complex.I * Complex.exp ((-t : ℝ)*Complex.I) * (q u : ℂ) := by
    simp only [term, neg_sq, one_pow, mul_one, mul_zero, sub_zero, neg_one_mul,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat, add_mul, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I, q]
  rw [hp, hn, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

theorem center_bound (u t : ℝ) :
    |‖1 + (term u t 0 1 + term u t 0 (-1))‖ - 1| ≤ 4*q u ^ 2 := by
  rw [first]
  let z : ℂ := 1 + ((2 * q u * cos t : ℝ) : ℂ) * Complex.I
  have he : ‖z‖^2 = 1 + (2 * q u * cos t)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hv (v : ℝ) : ((1 + (v : ℂ) * Complex.I).re * (1 + (v : ℂ) * Complex.I).re +
        (1 + (v : ℂ) * Complex.I).im * (1 + (v : ℂ) * Complex.I).im) = 1 + v^2 := by
      simp [sq]
    exact hv _
  have hn : 1 ≤ ‖z‖ := by nlinarith [norm_nonneg z, sq_nonneg (2*q u*cos t)]
  change |‖z‖-1| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hn)]
  have hc : (cos t)^2 ≤ 1 := by nlinarith [cos_sq_add_sin_sq t, sq_nonneg (sin t)]
  nlinarith [sq_nonneg (‖z‖-1), mul_le_mul_of_nonneg_left hc (sq_nonneg (q u))]

theorem two (u : ℝ) (hu : 1 ≤ u) :
    ContinuousOn (fun p : ℝ × ℝ => U u p.1 p.2) (strip u) ∧
    ∀ t y : ℝ, y ∈ cell u → |amp u t y - 1| ≤ D u y := by
  refine ⟨cont u hu, ?_⟩
  intro t y hy
  rw [amp_eq u t y hu hy]
  let z : ℂ := 1 + (term u t 0 1 + term u t 0 (-1))
  have hz : |‖z‖ - 1| ≤ 4*q u ^ 2 := center_bound u t
  have hw : ‖center u t y - z‖ ≤
      2 * (q u * (Real.exp (2*π*√u*|y|)-1)) + 4 * q u ^ 2 := by
    have he : center u t y - z =
        ((term u t y 1 - term u t 0 1) + (term u t y (-1) - term u t 0 (-1))) +
          (tail u t y 1 + tail u t y (-1)) := by
      unfold center z
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_add_le _ _).trans
      linarith only [err u t y 1 (.inl rfl), err u t y (-1) (.inr rfl)]
    · apply (norm_add_le _ _).trans
      linarith only [tail_bound u t y 1 hu hy (.inl rfl), tail_bound u t y (-1) hu hy (.inr rfl)]
  apply (abs_sub_le ‖center u t y‖ ‖z‖ 1).trans
  unfold D
  linarith only [hz, hw, abs_norm_sub_norm_le (center u t y) z, sq_nonneg (q u)]

end
end Wave173.Pair

namespace Wave173.Bound
open Real Filter Topology

theorem growing : Tendsto a atTop atTop := by
  have h := Real.tendsto_log_atTop
  exact (h.atTop_add_atTop
    ((h.comp h).const_mul_atTop (by norm_num : (0:ℝ) < 2))).atTop_div_const (by positivity)

theorem params (β : ℝ) (hb : 0 < β) (hl : 1 ≤ log β) :
    a β ≤ log β ∧ q (a β) = 1 / (√β * log β) := by
  have hl' : 0 < log β := by linarith
  constructor
  · unfold a
    apply (div_le_iff₀ (by positivity : 0 < 2 * π)).mpr
    linarith [Real.log_le_sub_one_of_pos hl',
      mul_le_mul_of_nonneg_left Real.pi_gt_three.le hl'.le]
  · unfold q a
    rw [show -π * ((log β + 2 * log (log β)) / (2 * π)) =
            -(log β / 2 + log (log β)) by field_simp,
        Real.exp_neg, Real.exp_add, Real.exp_half, Real.exp_log hb,
        Real.exp_log hl', one_div]

theorem expRest (x : ℝ) (hx : 0 ≤ x) : exp x - 1 ≤ x + x^2 * exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x))
    (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hi : exp x - 1 ≤ x * exp x := by linarith
  linarith [mul_le_mul_of_nonneg_left hi hx]

theorem expTail (u ε : ℝ) (hu : 0 < u) (hε : 0 < ε) (hl : 256 ≤ ε*u) :
    8 * π^2 * u * exp (-(π*u/2)) ≤ ε/2 := by
  have h1 : π*u/4 ≤ exp (π*u/4) := by linarith [Real.add_one_le_exp (π*u/4)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [sq (exp _), ← Real.exp_add, show π*u/4+π*u/4=π*u/2 by ring] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith [mul_le_mul_of_nonneg_left h2 hε.le,
    mul_le_mul_of_nonneg_right hl (show 0 ≤ π^2*u by positivity)]

theorem linearPart (ε β y : ℝ) (hε : 0 < ε) (hb : 0 < β) (hl : 1 ≤ log β)
    (ha : 0 < a β) (h1 : 256 ≤ ε * a β) (h2 : 4 * π ≤ ε * √(a β)) :
    12 * q (a β)^2 ≤ (ε/2) * β⁻¹ ∧
    2 * q (a β) * (2 * π * √(a β) * |y|) ≤ (ε/2) * (β⁻¹ + y^2) := by
  obtain ⟨hal,hq⟩ := params β hb hl
  have hl' : 0 < log β := by linarith
  have hs : 4 * π * √(a β) ≤ ε * log β := by
    have h := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (a β))
    rw [mul_assoc ε, Real.mul_self_sqrt ha.le] at h
    exact h.trans (mul_le_mul_of_nonneg_left hal hε.le)
  have hc : 24 ≤ ε * (log β)^2 := by
    have hll : log β ≤ (log β)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left (hal.trans hll) hε.le]
  rw [hq]
  constructor
  · rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hb.le]
    field_simp
    linarith
  · have hsy : |y| / √β ≤ (β⁻¹ + y^2)/2 := by
      have h := sq_nonneg ((√β)⁻¹ - |y|)
      rw [sub_sq, inv_pow, Real.sq_sqrt hb.le, sq_abs] at h
      rw [div_eq_mul_inv]
      linarith
    calc
      _ = (4 * π * √(a β) / log β) * (|y| / √β) := by ring
      _ ≤ ε * ((β⁻¹ + y^2)/2) :=
        mul_le_mul ((div_le_iff₀ hl').mpr hs) hsy (by positivity) hε.le
      _ = _ := by ring

theorem remainder (ε u y : ℝ) (hε : 0 < ε) (hu : 0 < u)
    (h1 : 256 ≤ ε * u) (hy : y ∈ cell u) :
    2 * q u * (exp (2 * π * √u * |y|) - 1) ≤
    2 * q u * (2 * π * √u * |y|) + (ε/2) * y^2 := by
  let x := 2 * π * √u * |y|
  have hx : 0 ≤ x := by unfold x; positivity
  have hq : 0 ≤ 2 * q u := by unfold q; positivity
  by_cases h : |y| ≤ √u / 4
  · have hv : x ≤ π * u / 2 := by
      apply le_trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*π*√u))
      rw [show 2 * π * √u * (√u / 4) = π * (√u)^2 / 2 by ring, Real.sq_sqrt hu.le]
    have he : q u * exp x ≤ exp (-(π*u/2)) := by
      unfold q
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    have hb : 8 * π^2 * u * (q u * exp x) ≤ ε/2 :=
      (mul_le_mul_of_nonneg_left he (by positivity)).trans (expTail u ε hu hε h1)
    calc
      _ ≤ 2 * q u * (x + x^2*exp x) := mul_le_mul_of_nonneg_left (expRest x hx) hq
      _ = 2 * q u * x + (8 * π^2 * u * (q u * exp x)) * y^2 := by
        rw [mul_add, show x^2 = (2 * π)^2 * u * y^2 by
          unfold x
          rw [mul_pow, mul_pow, Real.sq_sqrt hu.le, sq_abs]]
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (sq_nonneg y))
  · have h' : |y| ≤ √u / 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    have hv : x ≤ π*u := by
      apply le_trans (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2*π*√u))
      rw [show 2 * π * √u * (√u / 2) = π * (√u)^2 by ring, Real.sq_sqrt hu.le]
    have he : q u * exp x ≤ 1 := by
      unfold q
      rw [← Real.exp_add, Real.exp_le_one_iff]
      linarith
    have hh := pow_le_pow_left₀ (by positivity) (le_of_not_ge h) 2
    rw [div_pow, Real.sq_sqrt hu.le, sq_abs] at hh
    have hb : 2 ≤ (ε / 2) * y^2 := by
      linarith [mul_le_mul_of_nonneg_left hh hε.le]
    change 2 * q u * (exp x - 1) ≤ 2 * q u * x + _
    linarith [mul_nonneg hq hx]

theorem narrow (ε : ℝ) (hε : 0 < ε) : ∀ᶠ β : ℝ in atTop, ∀ y : ℝ, y ∈ cell (a β) →
    D (a β) y ≤ ε * (β⁻¹ + y^2) := by
  filter_upwards [eventually_gt_atTop (0:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), growing.eventually (eventually_gt_atTop 0),
    (growing.const_mul_atTop hε).eventually (eventually_ge_atTop 256),
    ((Real.tendsto_sqrt_atTop.comp growing).const_mul_atTop hε).eventually
      (eventually_ge_atTop (4 * π))] with β hb hl ha h1 h2
  intro y hy
  obtain ⟨hc,hd⟩ := linearPart ε β y hε hb hl ha h1 h2
  unfold D
  linarith [remainder ε (a β) y hε ha h1 hy]

end Wave173.Bound

namespace Wave173.Laplace
open MeasureTheory Filter Topology

noncomputable abbrev angle : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) (2*Real.pi))

noncomputable abbrev plane : Measure (ℝ × ℝ) := angle.prod volume

def band (β : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 / Real.sqrt β ∈ cell (a β)}

noncomputable def clipped (c β : ℝ) : ℝ × ℝ → ℝ :=
  (band β).indicator (fun p => ‖U (a β) p.1 (p.2 / Real.sqrt β)‖^(c*β))

theorem bandMeas (β : ℝ) : MeasurableSet (band β) :=
  (measurable_snd.div_const (Real.sqrt β)) measurableSet_Icc

theorem clippedMeas {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hU : ContinuousOn (fun p : ℝ × ℝ => U (a β) p.1 p.2) (strip (a β))) :
    AEStronglyMeasurable (clipped c β) plane := by
  apply (aestronglyMeasurable_indicator_iff (bandMeas β)).mpr
  have hmap : Continuous (fun p : ℝ × ℝ => (p.1, p.2 / Real.sqrt β)) :=
    continuous_fst.prodMk (continuous_snd.div_const _)
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ => (p.1, p.2 / Real.sqrt β)) (band β) (strip (a β)) :=
    fun _ hp => hp
  have hcomp := hU.comp' hmap.continuousOn hmaps
  exact (hcomp.norm.rpow_const (fun _ _ => Or.inr (mul_nonneg hc.le hβ.le))).aestronglyMeasurable
    (bandMeas β)

theorem row (c β t : ℝ) :
    (∫ x : ℝ, clipped c β (t, x)) = Real.sqrt β *
      ∫ y in (-Real.sqrt (a β)/2)..(Real.sqrt (a β)/2), ‖U (a β) t y‖^(c*β) := by
  let f := fun y => ‖U (a β) t y‖^(c*β)
  have he : (fun x => clipped c β (t, x)) =
      (fun x => (cell (a β)).indicator f (x / Real.sqrt β)) := by
    funext x
    by_cases hx : x / Real.sqrt β ∈ cell (a β)
    · have hh : (t, x) ∈ band β := hx
      rw [clipped, Set.indicator_of_mem hh, Set.indicator_of_mem hx]
    · have hh : (t, x) ∉ band β := hx
      rw [clipped, Set.indicator_of_notMem hh, Set.indicator_of_notMem hx]
  have hle : -Real.sqrt (a β) / 2 ≤ Real.sqrt (a β) / 2 := by
    linarith [Real.sqrt_nonneg (a β)]
  rw [he, Measure.integral_comp_div, abs_of_nonneg (Real.sqrt_nonneg β), smul_eq_mul,
    integral_indicator (show MeasurableSet (cell (a β)) from measurableSet_Icc),
    intervalIntegral.integral_of_le hle, setIntegral_congr_set Ioc_ae_eq_Icc]
  rfl

theorem normalization (c β : ℝ) (hβ : 1 ≤ a β) (hi : Integrable (clipped c β) plane) :
    (∫ p, clipped c β p ∂plane) / (2*Real.pi) =
      I (a β) (c*β) * Real.sqrt (a β) * Real.sqrt β := by
  have hπ : 0 < 2*Real.pi := by positivity
  have hs : 0 < Real.sqrt (a β) := Real.sqrt_pos.mpr (zero_lt_one.trans_le hβ)
  rw [integral_prod _ hi]
  simp_rw [row]
  rw [integral_const_mul, I, intervalIntegral.integral_of_le hπ.le]
  unfold angle
  field_simp

theorem gaussMean (c : ℝ) :
    (∫ p, Real.exp (-(c*Real.pi)*p.2^2) ∂plane) / (2*Real.pi) = 1 / Real.sqrt c := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hmass : angle.real Set.univ = 2 * Real.pi := by
    unfold angle Measure.real
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hπ.le]
  have hdiv : Real.pi / (c * Real.pi) = 1 / c := by
    rw [mul_comm c, ← div_div, div_self Real.pi_ne_zero]
  rw [integral_fun_snd (fun x : ℝ => Real.exp (-(c*Real.pi)*x^2)), integral_gaussian,
    hmass, smul_eq_mul, hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp

theorem enters (ha : Tendsto a atTop atTop) (p : ℝ × ℝ) :
    ∀ᶠ β : ℝ in atTop, p ∈ band β := by
  have hx := Real.tendsto_sqrt_atTop.const_div_atTop p.2
  filter_upwards [ha.eventually (eventually_ge_atTop 1),
    hx.eventually (Ioo_mem_nhds (by norm_num : -(1:ℝ)/2 < 0) (by norm_num : (0:ℝ) < 1/2))]
    with β hβ hp
  have hsq := Real.one_le_sqrt.mpr hβ
  change -(1:ℝ)/2 < p.2 / Real.sqrt β ∧ p.2 / Real.sqrt β < 1/2 at hp
  change -Real.sqrt (a β)/2 ≤ p.2 / Real.sqrt β ∧ p.2 / Real.sqrt β ≤ Real.sqrt (a β)/2
  constructor <;> linarith [hp.1, hp.2]

noncomputable def majorant (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp c * Real.exp (-(c*Real.pi/2)*p.2^2)

theorem majorantInt (c : ℝ) (hc : 0 < c) : Integrable (majorant c) plane := by
  have h := integrable_exp_neg_mul_sq (by positivity : 0 < c * Real.pi / 2)
  exact (h.const_mul (Real.exp c)).comp_snd angle

theorem clippedBound (c β : ℝ)
    (hb : ∀ t x : ℝ, x / Real.sqrt β ∈ cell (a β) →
      ‖U (a β) t (x / Real.sqrt β)‖^(c*β) ≤ Real.exp c * Real.exp (-(c*Real.pi/2)*x^2))
    (p : ℝ × ℝ) : ‖clipped c β p‖ ≤ majorant c p := by
  by_cases hp : p ∈ band β
  · rw [clipped, Set.indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hb p.1 p.2 hp
  · rw [clipped, Set.indicator_of_notMem hp, norm_zero]
    unfold majorant
    positivity

theorem scaled (c : ℝ) (hc : 0 < c) (ha : Tendsto a atTop atTop)
    (hU : ∀ u : ℝ, 1 ≤ u → ContinuousOn (fun p : ℝ × ℝ => U u p.1 p.2) (strip u))
    (hb : ∀ᶠ β : ℝ in atTop, ∀ t x : ℝ, x / Real.sqrt β ∈ cell (a β) →
      ‖U (a β) t (x / Real.sqrt β)‖^(c*β) ≤ Real.exp c * Real.exp (-(c*Real.pi/2)*x^2))
    (hp : ∀ t x : ℝ, Tendsto (fun β : ℝ => ‖U (a β) t (x / Real.sqrt β)‖^(c*β))
      atTop (𝓝 (Real.exp (-(c*Real.pi)*x^2)))) :
    Tendsto (fun β : ℝ => I (a β) (c*β) * Real.sqrt (a β) * Real.sqrt β)
      atTop (𝓝 (1 / Real.sqrt c)) := by
  have ha₁ := ha.eventually (eventually_ge_atTop 1)
  have hm : ∀ᶠ β : ℝ in atTop, AEStronglyMeasurable (clipped c β) plane := by
    filter_upwards [ha₁, eventually_gt_atTop (0:ℝ)] with β hu hβ
    exact clippedMeas hc hβ (hU _ hu)
  have hd : ∀ᶠ β : ℝ in atTop, ∀ᵐ p ∂plane, ‖clipped c β p‖ ≤ majorant c p :=
    hb.mono fun β h => ae_of_all _ (clippedBound c β h)
  have hi := majorantInt c hc
  have hl : Tendsto (fun β => ∫ p, clipped c β p ∂plane) atTop
      (𝓝 (∫ p, Real.exp (-(c*Real.pi)*p.2^2) ∂plane)) := by
    refine tendsto_integral_filter_of_dominated_convergence (majorant c) hm hd hi ?_
    apply ae_of_all
    intro p
    refine (hp p.1 p.2).congr' ?_
    filter_upwards [enters ha p] with β hβ
    rw [clipped, Set.indicator_of_mem hβ]
  have hlim := hl.div_const (2*Real.pi)
  rw [gaussMean] at hlim
  refine hlim.congr' ?_
  filter_upwards [ha₁, hm, hd] with β hu hmeas hdom
  exact normalization c β hu (hi.mono' hmeas hdom)

end Wave173.Laplace

namespace Wave173.Asymp
open Real Filter Topology

theorem inside (ha : Tendsto a atTop atTop) (x : ℝ) :
    ∀ᶠ β : ℝ in atTop, x / Real.sqrt β ∈ cell (a β) := by
  have hs := (Real.tendsto_sqrt_atTop.comp ha).eventually (eventually_ge_atTop 2)
  have hx : Tendsto (fun β => x / Real.sqrt β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  filter_upwards [hs, hx.eventually_le_const (by norm_num : (0:ℝ) < 1),
    hx.eventually_const_le (by norm_num : (-1:ℝ) < 0)] with β hβ hr hl
  change 2 ≤ Real.sqrt (a β) at hβ
  exact ⟨by linarith, by linarith⟩

theorem err (ha : Tendsto a atTop atTop) (hc : close) (t x : ℝ) :
    Tendsto (fun β => β * (amp (a β) t (x / Real.sqrt β) - 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : 0 < 1 + x^2 := by positivity
  filter_upwards [inside ha x, eventually_gt_atTop (0:ℝ), hc (ε/2/(1+x^2)) (by positivity)]
    with β hin hβ he
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hβ]
  refine (mul_le_mul_of_nonneg_left (he t _ hin) hβ.le).trans_lt ?_
  rw [div_pow, Real.sq_sqrt hβ.le]
  calc
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

theorem logAmp (ha : Tendsto a atTop atTop) (hc : close) (t x : ℝ) :
    (∀ᶠ β : ℝ in atTop, 0 < amp (a β) t (x / Real.sqrt β)) ∧
    Tendsto (fun β => β * Real.log (amp (a β) t (x / Real.sqrt β))) atTop (𝓝 0) := by
  let w := fun β => amp (a β) t (x / Real.sqrt β)
  have he := err ha hc t x
  have hw : Tendsto w atTop (𝓝 1) := by
    have h := (he.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).add_const 1
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
    change β * (w β - 1) / β + 1 = w β
    field_simp
    ring
  have hp := hw.eventually (lt_mem_nhds zero_lt_one)
  refine ⟨hp,?_⟩
  have h := he.div hw one_ne_zero
  rw [zero_div] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h he
  · filter_upwards [hp, eventually_gt_atTop (0:ℝ)] with β hwβ hβ
    change β * (w β - 1) / w β ≤ β * Real.log (w β)
    rw [mul_div_assoc, sub_div, div_self hwβ.ne', one_div]
    exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hwβ) hβ.le
  · filter_upwards [hp, eventually_gt_atTop (0:ℝ)] with β hwβ hβ
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hwβ) hβ.le

theorem point (ha : Tendsto a atTop atTop) (hc : close) (c t x : ℝ) :
    Tendsto (fun β : ℝ => ‖U (a β) t (x / Real.sqrt β)‖^(c*β)) atTop
      (𝓝 (Real.exp (-(c*Real.pi)*x^2))) := by
  obtain ⟨hp,hh⟩ := logAmp ha hc t x
  have h := ((hh.const_mul c).sub_const (c*Real.pi*x^2)).rexp
  rw [mul_zero, zero_sub, ← neg_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),hp] with β hb hv
  let y := x / Real.sqrt β
  have hu : 0 < ‖U (a β) t y‖ :=
    by
      change 0 < ‖U (a β) t y‖ / Real.exp (-Real.pi * y^2) at hv
      simpa using (lt_div_iff₀ (Real.exp_pos _)).mp hv
  dsimp [amp,y] at *
  rw [Real.rpow_def_of_pos hu, Real.log_div hu.ne' (Real.exp_pos _).ne',
    Real.log_exp, div_pow, Real.sq_sqrt hb.le]
  congr 1
  field_simp
  ring

theorem major (hc : close) (c : ℝ) (h : 0 < c) :
    ∀ᶠ β : ℝ in atTop, ∀ t x : ℝ, x / Real.sqrt β ∈ cell (a β) →
      ‖U (a β) t (x / Real.sqrt β)‖^(c*β) ≤
        Real.exp c * Real.exp (-(c*Real.pi/2)*x^2) := by
  filter_upwards [hc 1 one_pos, eventually_gt_atTop (0:ℝ)] with β hh hb
  intro t x hx
  let y := x / Real.sqrt β
  have he : amp (a β) t y ≤ Real.exp (β⁻¹ + y^2) := by
    have h1 : amp (a β) t y - 1 ≤ 1 * (β⁻¹ + y^2) :=
      (le_abs_self _).trans (hh t _ hx)
    linarith [Real.add_one_le_exp (β⁻¹ + y^2)]
  have h2 : ‖U (a β) t y‖ ≤ Real.exp (β⁻¹+y^2) * Real.exp (-Real.pi*y^2) :=
    (div_le_iff₀ (Real.exp_pos _)).mp he
  refine (Real.rpow_le_rpow (norm_nonneg _) h2 (by positivity : 0 ≤ c*β)).trans ?_
  rw [← Real.exp_add, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  unfold y
  rw [div_pow, Real.sq_sqrt hb.le]
  calc
    _ = c + c*x^2*(1-Real.pi) := by field_simp; ring
    _ ≤ _ := by
      have hv := mul_nonneg (show 0 ≤ c*x^2 by positivity)
        (show 0 ≤ Real.pi/2-1 by linarith [Real.pi_gt_three])
      linarith


theorem ratio (ha : Tendsto a atTop atTop) :
    Tendsto (fun β : ℝ => Real.sqrt (Real.log β / (4*Real.pi*a β))) atTop
      (𝓝 (1 / Real.sqrt 2)) := by
  have h : Tendsto (fun β => Real.log (Real.log β) / Real.log β) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hu := (((h.const_mul 2).const_add 1).const_mul 2)
  norm_num at hu
  have hv := (tendsto_const_nhds (x := (1:ℝ))).div hu (by norm_num)
  have hr := hv.sqrt
  rw [Real.sqrt_div one_pos.le, Real.sqrt_one] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),ha.eventually (eventually_gt_atTop 0)] with β hb ha'
  have hl := Real.log_pos hb
  congr 1
  have haeq : 4 * Real.pi * a β =
      2 * (1 + 2 * (Real.log (Real.log β) / Real.log β)) * Real.log β := by
    unfold a
    field_simp
    ring
  rw [haeq, Pi.div_apply, mul_comm _ (Real.log β), ← div_div (Real.log β) (Real.log β), div_self hl.ne']

theorem last (ha : Tendsto a atTop atTop)
    (hs : ∀ c : ℝ, 0 < c → Tendsto (fun β : ℝ =>
      I (a β) (c*β) * Real.sqrt (a β) * Real.sqrt β) atTop (𝓝 (1 / Real.sqrt c))) :
    Tendsto (fun β => I (a β) β ^ 2 / I (a β) (2*β) *
      Real.sqrt (β*Real.log β/(4*Real.pi))) atTop (𝓝 1) := by
  have h1 := hs 1 one_pos
  simp only [Real.sqrt_one, one_mul, div_one] at h1
  have h2 := hs 2 (by norm_num)
  have hp : 0 < (1:ℝ)/Real.sqrt 2 := by positivity
  have hr := (((h1.pow 2).div h2 hp.ne').mul (ratio ha))
  rw [one_pow, div_mul_cancel₀ _ hp.ne'] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),ha.eventually (eventually_gt_atTop 0)] with β hb ha'
  have hl := Real.log_pos hb
  have hb' : 0 < β := by linarith
  have he : Real.sqrt (β*Real.log β/(4*Real.pi)) =
      Real.sqrt (a β) * Real.sqrt β * Real.sqrt (Real.log β/(4*Real.pi*a β)) := by
    rw [← Real.sqrt_mul ha'.le, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [he, Pi.div_apply]
  by_cases hI : I (a β) (2*β) = 0
  · simp [hI]
  · field_simp
end Wave173.Asymp

theorem Long173.Old.staggered : (by
  classical
  exact (let U := fun (a σ t y : ℝ) => ∑' n : ℤ,
 Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
  ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))
let I := fun (a σ p : ℝ) =>
 (∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2),
    ‖U a σ t y‖^p)/(2*Real.pi*Real.sqrt a)
let G := fun (a σ p : ℝ) => I a σ p ^ 2 / I a σ (2*p)
let _tri := Real.sqrt 3/2
let _reduced := fun a σ : ℝ => 0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2

let a := fun β : ℝ => (Real.log β+2*Real.log (Real.log β))/(2*Real.pi)
Filter.Tendsto (fun β => G (a β) (1/2) β*Real.sqrt (β*Real.log β/(4*Real.pi)))
 Filter.atTop (nhds 1))) := by
  have ha := Wave173.Bound.growing
  have hc : Wave173.close := by
    intro ε hε
    filter_upwards [Wave173.Bound.narrow ε hε, ha.eventually (Filter.eventually_ge_atTop 1)]
      with β hβ he
    intro t y hy
    exact ((Wave173.Pair.two _ he).2 t y hy).trans (hβ y hy)
  exact Wave173.Asymp.last ha (fun c hc' =>
    Wave173.Laplace.scaled c hc' ha (fun u hu => (Wave173.Pair.two u hu).1)
      (Wave173.Asymp.major hc c hc') (Wave173.Asymp.point ha hc c))

namespace Long173.Base
open MeasureTheory Filter Topology

theorem raw_eq (a σ p : ℝ) (ha : 0 < a) (hp : 0 ≤ p) :
    (let U := fun (a σ t y : ℝ) => ∑' n : ℤ,
 Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
  ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))
let I := fun (a σ p : ℝ) =>
 (∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2),
    ‖U a σ t y‖^p)/(2*Real.pi*Real.sqrt a)
let G0 := fun (a σ p : ℝ) => I a σ p ^ 2 / I a σ (2*p)
G0 a σ p = Long173.G a σ p) := by
  intro U I G0
  let τ : ℂ := ⟨σ,a⟩
  have he (r : ℝ) (hr : 0 ≤ r) : I a σ r = Long173.I a σ r := by
    have hrow := (Short173.Rect.rows τ ha _ (Short173.Rect.up_cont τ ha r hr)).1
    have h : I a σ r = Short173.mom τ r / a := Short173.Convert.eq_mom a σ r ha hrow
    rw [h, Short173.mom, hrow]
    simp only [Short173.Rect.xy, Short173.u, Short173.th, τ, Long173.I,
      Long173.U, Long173.θ, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im,
      Complex.ofReal_re, zero_add]
  unfold G0 Long173.G
  rw [he p hp, he (2*p) (by positivity)]

theorem compact : ∀ M : ℝ, 1 ≤ M → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ a σ p : ℝ, (0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2) → a ≤ M → 2 ≤ p →
      G a σ p ≤ C*p^(-(1:ℝ)/2-δ) := by
  intro M hM
  obtain ⟨C,δ,hC,hδ,h⟩ := Long173.Old.compactRaw M hM
  refine ⟨C,δ,hC,hδ,?_⟩
  intro a σ p ha hM' hp
  exact (raw_eq a σ p ha.1 (by linarith)).symm.le.trans (h a σ p ha hM' hp)

theorem trial : ∃ a : ℝ → ℝ,
    (∀ᶠ p : ℝ in atTop, 0 < a p ∧ |(1:ℝ)/2| ≤ 1/2 ∧ 1 ≤ (1/2:ℝ)^2+(a p)^2) ∧
    Tendsto (fun p => G (a p) (1/2) p * unit p) atTop (𝓝 1) := by
  refine ⟨Wave173.a, ?_, ?_⟩
  · filter_upwards [Wave173.Bound.growing.eventually (eventually_ge_atTop 1)] with p hp
    exact ⟨by linarith, by norm_num, by nlinarith⟩
  · apply Long173.Old.staggered.congr'
    filter_upwards [Wave173.Bound.growing.eventually (eventually_gt_atTop 0),
      eventually_ge_atTop (0:ℝ)] with p ha hp
    exact congrArg (fun t => t * unit p) (raw_eq (Wave173.a p) (1/2) p ha hp)

end Long173.Base
