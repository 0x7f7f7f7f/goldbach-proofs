import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedPeriodBox

open MeasureTheory intervalIntegral

namespace P61.Base.Seed
noncomputable section

structure Bell (v : ℝ → ℝ) (R : ℝ) : Prop where
  cont : Continuous v
  even : ∀ x, v (-x) = v x
  radius : Radius v R
  nn : ∀ x, 0 ≤ v x
  dec : ∀ x y, 0 ≤ x → x ≤ y → v y ≤ v x
  mass : (∫ x, v x) = 1

namespace Bell
variable {v : ℝ → ℝ} {R h : ℝ} (b : Bell v R)
include b

theorem abs_eq (x : ℝ) : v |x| = v x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, b.even]

theorem radial {x y : ℝ} (hxy : |x| ≤ |y|) : v y ≤ v x := by
  simpa only [b.abs_eq] using b.dec _ _ (abs_nonneg x) hxy

theorem box_dec (hh : 0 < h) (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
    box h v y ≤ box h v x := by
  have hm : (∫ t in x..y, v (t + h/2)) ≤ (∫ t in x..y, v (t - h/2)) := by
    refine integral_mono_on hy
      ((show Continuous (fun t => v (t + h/2)) from
        b.cont.comp (continuous_id.add_const _)).intervalIntegrable _ _)
      ((show Continuous (fun t => v (t - h/2)) from
        b.cont.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _) ?_
    intro t ht
    apply b.radial
    rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t + h/2)]
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
  rw [integral_comp_add_right, integral_comp_sub_right] at hm
  apply div_le_div_of_nonneg_right _ hh.le
  have ha : (∫ t in x - h/2..x + h/2, v t) + (∫ t in x + h/2..y + h/2, v t) =
      (∫ t in x - h/2..y - h/2, v t) + ∫ t in y - h/2..y + h/2, v t := by
    rw [integral_add_adjacent_intervals (b.cont.intervalIntegrable _ _) (b.cont.intervalIntegrable _ _),
      integral_add_adjacent_intervals (b.cont.intervalIntegrable _ _) (b.cont.intervalIntegrable _ _)]
  linarith

theorem box_period (hh : 0 < h) (x : ℝ) : period h (box h v) x = 1/h := by
  rw [period_box b.cont b.radius b.even hh, b.mass]

theorem average (hh : 0 < h) : Bell (box h v) (R + h/2) where
  cont := box_continuous b.cont _
  even := box_even b.even _
  radius := b.radius.box hh
  nn := box_nonneg b.nn hh
  dec := b.box_dec hh
  mass := mass_of_period (box_continuous b.cont _) (b.radius.box hh)
    (box_even b.even _) hh (b.box_period hh)

theorem box_le (hh : 0 < h) (x : ℝ) : box h v x ≤ 1/h := by
  unfold box
  rw [integral_of_le (by linarith)]
  apply div_le_div_of_nonneg_right _ hh.le
  rw [← b.mass]
  exact setIntegral_le_integral (b.cont.integrable_of_hasCompactSupport b.radius.compact)
    (Filter.Eventually.of_forall b.nn)

theorem half (hr : R < 1) : box 1 v (1/2) = 1/2 := by
  have hm : (∫ t in (-1 : ℝ)..1, v t) = 1 := by
    rw [integral_eq_integral_of_support_subset, b.mass]
    intro x hx
    obtain ⟨ha, hb⟩ := abs_le.mp (b.radius x hx)
    exact ⟨by linarith, by linarith⟩
  have hr' := integral_comp_neg (a := 0) (b := 1) v
  simp only [b.even, neg_zero] at hr'
  rw [← integral_add_adjacent_intervals (b.cont.intervalIntegrable (-1) 0)
    (b.cont.intervalIntegrable 0 1)] at hm
  unfold box
  norm_num
  linarith

theorem box_lower (hh : 0 < h) {x a z A : ℝ} (ha : x - h/2 ≤ a) (haz : a ≤ z)
    (hz : z ≤ x + h/2) (hb : ∀ u ∈ Set.Icc a z, A ≤ v u) :
    (z - a) * A / h ≤ box h v x := by
  have hn : (∫ _ in a..z, A) ≤ ∫ u in a..z, v u :=
    integral_mono_on haz (continuous_const.intervalIntegrable _ _)
      (b.cont.intervalIntegrable _ _) hb
  rw [intervalIntegral.integral_const, smul_eq_mul] at hn
  apply div_le_div_of_nonneg_right _ hh.le
  exact hn.trans (integral_mono_interval ha haz hz
    (Filter.Eventually.of_forall b.nn) (b.cont.intervalIntegrable _ _))

theorem edge_lower (hh : 0 < h) {z ε A : ℝ} (ha : A ≤ v z) (hε : 0 ≤ ε)
    (he : ε ≤ z) (heh : ε ≤ h) :
    ε * A / h ≤ box h v (z + h/2 - ε) := by
  have ht := b.box_lower (x := z + h/2 - ε) hh (a := z - ε) (z := z) (A := A)
    (by linarith) (by linarith) (by linarith)
    (fun t ht => ha.trans (b.dec _ _ (by linarith [ht.1]) ht.2))
  simpa only [sub_sub_cancel] using ht

theorem edge_upper (hh : 0 < h) {x u A : ℝ} (hu : R < u)
    (hl : 0 ≤ x - h/2) (hx : x - h/2 ≤ u) (hu' : u ≤ x + h/2)
    (ha : v (x - h/2) ≤ A) :
    box h v x ≤ (u - (x - h/2)) * A / h := by
  have hz : (∫ t in u..x + h/2, v t) = 0 := by
    rw [integral_congr (g := fun _ => 0) ?_]
    · simp
    intro t ht
    rw [Set.uIcc_of_le hu'] at ht
    by_contra hn
    exact hu.not_ge (ht.1.trans ((le_abs_self _).trans (b.radius _ hn)))
  have ht : (∫ t in x - h/2..u, v t) ≤ ∫ _ in x - h/2..u, A :=
    integral_mono_on hx (b.cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun t ht => (b.dec _ _ hl ht.1).trans ha)
  rw [intervalIntegral.integral_const, smul_eq_mul] at ht
  unfold box
  rw [← integral_add_adjacent_intervals (b.cont.intervalIntegrable _ u)
    (b.cont.intervalIntegrable u _), hz, add_zero]
  exact div_le_div_of_nonneg_right ht hh.le

end Bell

end
end P61.Base.Seed
