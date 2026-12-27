import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockTargets

open MeasureTheory Finset

namespace P61.Base.Seed
noncomputable section

def d (B : Base) : ℝ := 1 + B.q
def c (B : Base) : ℝ := d B / 2
def s (B : Base) : ℝ := d B / B.q

variable {B : Base} {v : ℝ → ℝ} {h δ κ : ℝ}

theorem d_pos (B : Base) : 0 < d B := by unfold d; linarith [B.q_pos]
theorem s_pos (B : Base) : 0 < s B := div_pos (d_pos B) B.q_pos
theorem qs (B : Base) : B.q * s B = d B := by
  unfold s
  exact mul_div_cancel₀ _ B.q_pos.ne'

def ray (h : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, v (x + n * h)

def period (h : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ := ray h v x + ray h v (h - x)

theorem summable_ray (hv : ∀ x, v x ≠ 0 → |x| ≤ 7) (hh : 0 < h) (x : ℝ) :
    Summable (fun n : ℕ => v (x + n * h)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((7 - x) / h)
  apply summable_of_ne_finset_zero (s := range N)
  intro n hn
  have hle : (N : ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_lt (mt mem_range.mpr hn)
  by_contra he
  have hu := le_trans (le_abs_self _) (hv _ he)
  linarith [(div_lt_iff₀ hh).mp (hN.trans_le hle)]

theorem ray_step (hv : ∀ x, v x ≠ 0 → |x| ≤ 7) (hh : 0 < h) (x : ℝ) :
    ray h v x = v x + ray h v (x+h) := by
  unfold ray
  rw [(summable_ray hv hh x).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  congr 1
  apply tsum_congr
  intro n
  push_cast
  ring_nf

theorem ray_measurable (hv : Measurable v) (h : ℝ) : Measurable (ray h v) := by
  unfold ray
  apply Measurable.tsum
  intro n
  exact hv.comp (measurable_id.add_const _)

def flow (B : Base) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  B.q * ray (d B) v (c B - B.q * x) - ray (s B) v (s B - x)

def prob (B : Base) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  if v x = 0 then (if x < 0 then 0 else 1) else flow B v x / v x

def kernel (B : Base) (v : ℝ → ℝ) (a : Bool) (x : ℝ) : ℝ :=
  if a then prob B v x else 1 - prob B v x

structure Balance (B : Base) (v : ℝ → ℝ) : Prop where
  even : ∀ x, v (-x) = v x
  support : ∀ x, v x ≠ 0 → |x| ≤ 7
  pd : ∀ x, period (d B) v x = 1 / d B
  ps : ∀ x, period (s B) v x = 1 / s B

namespace Balance

theorem mass_eq (B : Base) : B.q * (1 / d B) = 1 / s B := by
  have hd := d_pos B
  have hq := B.q_pos
  unfold s
  field_simp

theorem split (b : Balance B v) (x : ℝ) : flow B v x + flow B v (-x) = v x := by
  have hd := b.pd (c B - B.q * x)
  have hs := b.ps x
  unfold period at hd hs
  rw [show d B - (c B - B.q * x) = c B - B.q * (-x) by unfold c; ring] at hd
  rw [ray_step b.support (s_pos B) x, show x + s B = s B - (-x) by ring] at hs
  unfold flow
  linear_combination B.q * hd - hs + mass_eq B

theorem reflect (b : Balance B v) (x : ℝ) :
    flow B v x + flow B v (s B - x) = B.q * v (c B - B.q * x) := by
  have hd := b.pd (c B - B.q * x)
  have hs := b.ps x
  unfold period at hd hs
  rw [show d B - (c B - B.q * x) = c B - B.q * (s B - x) + d B by
    rw [mul_sub, qs]; unfold c; ring] at hd
  have hl := ray_step b.support (d_pos B) (c B - B.q * (s B - x))
  have he : v (c B - B.q * (s B - x)) = v (c B - B.q * x) := by
    rw [show c B - B.q * (s B - x) = -(c B - B.q * x) by rw [mul_sub, qs]; unfold c; ring,
      b.even]
  unfold flow
  rw [sub_sub_cancel]
  linear_combination B.q * hd - hs + mass_eq B + B.q * (hl + he)

end Balance

structure Shape (B : Base) (v : ℝ → ℝ) (κ : ℝ) : Prop extends Balance B v where
  density : ∀ x, 0 ≤ v x
  κpos : 0 < κ
  lo : ∀ z, 0 ≤ z → v (z + s B) ≤ B.q * v (c B + B.q * z)
  mid : ∀ z, 0 ≤ z → z ≤ 5/4 →
    κ * v z + v (z + s B) ≤ B.q * v (c B + B.q * z)
  hi : ∀ z, 0 ≤ z → B.q * v (c B + B.q * z) + κ * v z ≤ v z

namespace Shape

variable (b : Shape B v κ)
include b

private theorem shifted (y : ℝ) (hy : 0 ≤ y) :
    ray (s B) v (y + s B) ≤ B.q * ray (d B) v (c B + B.q * y) ∧
    B.q * ray (d B) v (c B + B.q * y) ≤ ray (s B) v y := by
  unfold ray
  rw [← tsum_mul_left]
  have hu := (summable_ray b.support (d_pos B) (c B + B.q * y)).mul_left B.q
  have hy' (n : ℕ) := add_nonneg hy (mul_nonneg (Nat.cast_nonneg n) (s_pos B).le)
  have he (n : ℕ) : c B + B.q * (y + (n : ℝ) * s B) =
      c B + B.q * y + n * d B := by
    linear_combination (n : ℝ) * qs B
  constructor
  · refine (summable_ray b.support (s_pos B) _).tsum_le_tsum (fun n => ?_) hu
    rw [← he, show y + s B + (n : ℝ) * s B = y + n * s B + s B by ring]
    exact b.lo _ (hy' _)
  · refine hu.tsum_le_tsum (fun n => ?_) (summable_ray b.support (s_pos B) _)
    rw [← he]
    exact (le_add_of_nonneg_right (mul_nonneg b.κpos.le (b.density _))).trans (b.hi _ (hy' _))

theorem neg_flow (y : ℝ) (hy : 0 ≤ y) :
    0 ≤ flow B v (-y) ∧ flow B v (-y) + κ * v y ≤ v y ∧
    (y ≤ 5/4 → κ * v y ≤ flow B v (-y)) := by
  have ha := (b.shifted y hy).1
  have hb := b.shifted (y + s B) (add_nonneg hy (s_pos B).le)
  rw [show c B + B.q * (y + s B) = c B + B.q * y + d B by rw [mul_add, qs]; ring] at hb
  unfold flow
  rw [mul_neg, sub_neg_eq_add, sub_neg_eq_add, add_comm (s B) y]
  refine ⟨sub_nonneg.mpr ha, ?_⟩
  rw [ray_step b.support (d_pos B), ray_step b.support (s_pos B)]
  constructor
  · linarith [b.hi y hy, hb.2, ray_step b.support (s_pos B) (y + s B)]
  · intro h
    linarith [b.mid y hy h, hb.1]

theorem flow_nonneg (x : ℝ) : 0 ≤ flow B v x := by
  rcases le_total 0 x with h|h
  · linarith [b.split x, (b.neg_flow x h).2.1, mul_nonneg b.κpos.le (b.density x)]
  · simpa only [neg_neg] using (b.neg_flow _ (neg_nonneg.mpr h)).1

theorem flow_lower (x : ℝ) (hx : -(5/4) ≤ x) : κ * v x ≤ flow B v x := by
  rcases le_total 0 x with h|h
  · linarith [b.split x, (b.neg_flow x h).2.1]
  · simpa only [neg_neg, b.even] using
      (b.neg_flow _ (neg_nonneg.mpr h)).2.2 (by linarith)

theorem weighted (x : ℝ) : v x * prob B v x = flow B v x := by
  unfold prob
  split_ifs with h <;> first
    | rw [h, zero_mul]; linarith [b.flow_nonneg x, b.flow_nonneg (-x), b.split x]
    | exact mul_div_cancel₀ _ h

theorem weighted_false (x : ℝ) : v x * (1 - prob B v x) = flow B v (-x) := by
  rw [mul_sub, mul_one, b.weighted]
  linarith [b.split x]

theorem stationary (y : ℝ) :
    (∑ a, v (B.prestate a y) * kernel B v a (B.prestate a y)) = B.q * v y := by
  simp only [Fintype.sum_bool, kernel, ite_true, Bool.false_eq_true, ite_false,
    b.weighted, b.weighted_false]
  have hq := B.q_pos
  have he : -B.prestate false y = s B - B.prestate true y := by
    norm_num [prestate, bit, s, d]
    field_simp
    ring
  have hf : c B - B.q * B.prestate true y = y := by
    norm_num [prestate, bit, c, d]
    field_simp
    ring
  rw [he, b.reflect, hf]

theorem nonneg (a : Bool) (x : ℝ) : 0 ≤ kernel B v a x := by
  by_cases h : v x = 0
  · cases a <;> simp only [kernel, prob, h] <;> split_ifs <;> norm_num
  have hpos := (b.density _).lt_of_ne (Ne.symm h)
  apply nonneg_of_mul_nonneg_right _ hpos
  cases a
  · exact (b.weighted_false x).symm ▸ b.flow_nonneg (-x)
  · exact (b.weighted x).symm ▸ b.flow_nonneg x

theorem lower {x : ℝ} (hx : 0 < v x) (a : Bool)
    (h : if a then -(5/4) ≤ x else x ≤ 5/4) : κ ≤ kernel B v a x := by
  apply le_of_mul_le_mul_left _ hx
  rw [mul_comm (v x) κ]
  cases a with
  | true =>
    change κ * v x ≤ v x * prob B v x
    rw [b.weighted]
    exact b.flow_lower x h
  | false =>
    change x ≤ 5/4 at h
    change κ * v x ≤ v x * (1 - prob B v x)
    rw [b.weighted_false]
    simpa only [b.even] using b.flow_lower (-x) (by linarith)

end Shape

theorem measurable_kernel (B : Base) (hm : Measurable v) (a : Bool) :
    Measurable (kernel B v a) := by
  have hf : Measurable (flow B v) :=
    (measurable_const.mul ((ray_measurable hm _).comp
      (measurable_const.sub (measurable_const.mul measurable_id)))).sub
        ((ray_measurable hm _).comp (measurable_const.sub measurable_id))
  have hp : Measurable (prob B v) :=
    Measurable.ite (hm (measurableSet_singleton 0))
      (Measurable.ite (measurableSet_Iio (a := 0)) measurable_const measurable_const)
      (hf.div hm)
  cases a
  · exact measurable_const.sub hp
  · exact hp

theorem Shape.initial (b : Shape B v κ) (hm : Measurable v) (hi : Integrable v)
    (ht : (∫ x, v x) = 1) (hδ : 0 < δ) (hd : ∀ x, |x| ≤ 2 → δ ≤ v x) :
    B.Initial v (kernel B v) δ κ where
  density := b.density
  support := b.support
  integrable := hi
  meas_v := hm
  mass := ht
  meas_p := measurable_kernel B hm
  nonneg := b.nonneg
  total x := by simp [kernel]
  stationary := b.stationary
  δpos := hδ
  κpos := b.κpos
  v_lower := hd
  enter a x hx := by
    apply b.lower (hδ.trans_le (hd x (B.enter_bound a x hx))) a
    have hy := abs_le.mp hx
    cases a <;> norm_num [advance, bit] at hy ⊢
    · by_contra! h
      nlinarith [hy.1, B.q_pos]
    · by_contra! h
      nlinarith [hy.2, B.q_pos]
  inside a x hx := by
    apply b.lower (hδ.trans_le (hd x (abs_le.mpr (by constructor <;> linarith [hx.1, hx.2]))))
    cases a <;> simp <;> linarith [hx.1, hx.2]

end
end P61.Base.Seed
