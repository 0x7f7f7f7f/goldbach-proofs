import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedPeriodKernel

open scoped ContDiff

namespace P61.Base.Seed
noncomputable section

def mirror (v : ℝ → ℝ) (x : ℝ) : ℝ := v (-x)

def symmPart (v : ℝ → ℝ) (x : ℝ) : ℝ := (v x + v (-x))/2

def diff (t : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ := v (x - t/2) - v (x + t/2)

def fullPeriod (h : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ray h v x + ray h (mirror v) (h - x)

def lift (B : Base) (g : ℝ → ℝ) : ℝ → ℝ :=
  symmPart (diff (d B) (diff (s B) (cutoff * g)))

variable {h t r : ℝ} {v g : ℝ → ℝ} {B : Base}

theorem Radius.mirror (hv : Radius v r) : Radius (mirror v) r := by
  intro x hx
  simpa using hv (-x) hx

theorem Radius.symmPart (hv : Radius v r) : Radius (symmPart v) r := by
  intro x hx
  by_contra hn
  have ha : v x = 0 := by by_contra he; exact hn (hv x he)
  have hb : v (-x) = 0 := by by_contra he; exact hn (hv.mirror x he)
  exact hx (by simp [Seed.symmPart, ha, hb])

theorem Radius.diff (hv : Radius v r) (ht : 0 < t) : Radius (diff t v) (r + t/2) := by
  intro x hx
  by_cases he : v (x - t/2) = 0
  · have hn : v (x + t/2) ≠ 0 := by
      intro hn
      exact hx (by simp [Seed.diff, he, hn])
    obtain ⟨ha, hb⟩ := abs_le.mp (hv _ hn)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨ha, hb⟩ := abs_le.mp (hv _ he)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem fullPeriod_periodic (hv : Radius v 7) (hh : 0 < h) :
    Function.Periodic (fullPeriod h v) h := by
  intro x
  unfold fullPeriod
  rw [show h - (x + h) = -x by ring, ray_step hv hh x,
    ray_step hv.mirror hh (-x), show -x + h = h - x by ring]
  simp only [mirror, neg_neg]
  ring

theorem fullPeriod_symm (hv : Radius v 7) (hh : 0 < h) :
    period h (symmPart v) = symmPart (fullPeriod h v) := by
  have hr (x : ℝ) : ray h (symmPart v) x = (ray h v x + ray h (mirror v) x) / 2 := by
    unfold ray symmPart
    rw [tsum_div_const]
    congr 1
    exact (summable_ray hv hh x).tsum_add (summable_ray hv.mirror hh x)
  funext x
  rw [period, hr, hr, symmPart, ← (fullPeriod_periodic hv hh).sub_eq' (x := x)]
  unfold fullPeriod
  rw [sub_sub_cancel]
  ring

theorem fullPeriod_diff (hv : Radius v 7) (hh : 0 < h) (t : ℝ) :
    fullPeriod h (diff t v) = diff t (fullPeriod h v) := by
  have ha (x : ℝ) : ray h (diff t v) x = ray h v (x - t/2) - ray h v (x + t/2) := by
    unfold ray
    rw [← (summable_ray hv hh _).tsum_sub (summable_ray hv hh _)]
    apply tsum_congr
    intro n
    unfold diff
    ring_nf
  have hb (x : ℝ) : ray h (mirror (diff t v)) x =
      ray h (mirror v) (x + t/2) - ray h (mirror v) (x - t/2) := by
    unfold ray
    rw [← (summable_ray hv.mirror hh _).tsum_sub (summable_ray hv.mirror hh _)]
    apply tsum_congr
    intro n
    unfold mirror diff
    ring_nf
  funext x
  rw [fullPeriod, ha, hb, diff]
  unfold fullPeriod
  ring_nf

theorem fullPeriod_zero (hv : Radius v 7) (hh : 0 < h) :
    fullPeriod h (diff h v) = 0 := by
  funext x
  rw [fullPeriod_diff hv hh, diff, show x + h/2 = x - h/2 + h by ring,
    fullPeriod_periodic hv hh (x - h/2), sub_self]
  rfl

theorem fullPeriod_cutoff (hg : Function.Periodic g 1) :
    fullPeriod 1 (cutoff * g) = g := by
  funext x
  have ha : ray 1 (cutoff * g) x = ray 1 cutoff x * g x := by
    unfold ray
    rw [← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [Pi.mul_apply, hg.nat_mul n x]
  have hb : ray 1 (mirror (cutoff * g)) (1 - x) = ray 1 cutoff (1 - x) * g x := by
    unfold ray
    rw [← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [mirror, Pi.mul_apply, cutoff_spec.2.1.even,
      show -(1 - x + (n:ℝ) * 1) = x - 1 - n * 1 by ring, (hg.nat_mul n).sub_eq, hg.sub_eq]
  rw [fullPeriod, ha, hb, ← add_mul, ← period, cutoff_spec.2.2, one_mul]

theorem cutoff_radius (g : ℝ → ℝ) : Radius (cutoff * g) 0.52 := by
  intro x hx
  exact cutoff_spec.2.1.radius x (fun h => hx (by simp [h]))

theorem lift_radius (B : Base) (g : ℝ → ℝ) : Radius (lift B g) (inner B) := by
  unfold lift inner core
  convert (((cutoff_radius g).diff (s_pos B)).diff (d_pos B)).symmPart using 1
  ring

theorem lift_even (B : Base) (g : ℝ → ℝ) (x : ℝ) : lift B g (-x) = lift B g x := by
  unfold lift symmPart
  rw [neg_neg, add_comm]

theorem lift_periods (B : Base) (g : ℝ → ℝ) :
    (∀ x, period (d B) (lift B g) x = 0) ∧ (∀ x, period (s B) (lift B g) x = 0) := by
  have hu : Radius (cutoff * g) 7 := (cutoff_radius g).mono (by norm_num)
  have hv : Radius (diff (s B) (cutoff * g)) 7 :=
    ((cutoff_radius g).diff (s_pos B)).mono (by linarith [(s_range B).2])
  have hw : Radius (diff (d B) (diff (s B) (cutoff * g))) 7 :=
    (((cutoff_radius g).diff (s_pos B)).diff (d_pos B)).mono
      (by linarith [(d_range B).2, (s_range B).2])
  constructor
  · intro x
    rw [lift, fullPeriod_symm hw (d_pos B), fullPeriod_zero hv (d_pos B)]
    simp [symmPart]
  · intro x
    rw [lift, fullPeriod_symm hw (s_pos B), fullPeriod_diff hv (s_pos B),
      fullPeriod_zero hu (s_pos B)]
    simp [symmPart, diff]

theorem lift_period_one (B : Base) (hg : Function.Periodic g 1) :
    period 1 (lift B g) = symmPart (diff (d B) (diff (s B) g)) := by
  have hu : Radius (cutoff * g) 7 := (cutoff_radius g).mono (by norm_num)
  have hv : Radius (diff (s B) (cutoff * g)) 7 :=
    ((cutoff_radius g).diff (s_pos B)).mono (by linarith [(s_range B).2])
  have hw : Radius (diff (d B) (diff (s B) (cutoff * g))) 7 :=
    (((cutoff_radius g).diff (s_pos B)).diff (d_pos B)).mono
      (by linarith [(d_range B).2, (s_range B).2])
  have hp : (0:ℝ) < 1 := by norm_num
  rw [lift, fullPeriod_symm hw hp, fullPeriod_diff hv hp, fullPeriod_diff hu hp,
    fullPeriod_cutoff hg]

theorem lift_smooth (B : Base) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lift B g) := by
  have hd {f : ℝ → ℝ} (t : ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (diff t f) :=
    (hf.comp (contDiff_id.sub contDiff_const)).sub (hf.comp (contDiff_id.add contDiff_const))
  have hf := hd (d B) (hd (s B) (cutoff_spec.1.mul hg))
  exact (hf.add (hf.comp contDiff_id.neg)).div_const _

theorem lift_size (B : Base) {A : ℝ} (hg : ∀ x, |g x| ≤ A) (x : ℝ) : |lift B g x| ≤ 4*A := by
  have hu (y : ℝ) : |(cutoff * g) y| ≤ A := by
    have h : cutoff y ≤ 1 := by
      simpa [cutoff] using (bump_bell (by norm_num : (0:ℝ) < 0.02)).box_le
        (h := 1) (by norm_num) y
    rw [Pi.mul_apply, abs_mul, abs_of_nonneg (cutoff_spec.2.1.nn y)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (hg y)
  have hd {f : ℝ → ℝ} {a : ℝ} (t : ℝ) (hf : ∀ y, |f y| ≤ a) (y : ℝ) :
      |diff t f y| ≤ a + a :=
    (abs_sub _ _).trans (add_le_add (hf _) (hf _))
  have hf := hd (d B) (hd (s B) hu)
  unfold lift symmPart
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (abs_add_le _ _).trans
  linarith [hf x, hf (-x)]

theorem lift_perturb (B : Base) (hg : ContDiff ℝ ∞ g) (hs : ∀ x, |g x| ≤ tolerance (bump 0.04)/4) :
    Perturb B (bump 0.04) (lift B g) where
  cont := (lift_smooth B hg).continuous
  even := lift_even B g
  radius := lift_radius B g
  pd := (lift_periods B g).1
  ps := (lift_periods B g).2
  size x := (lift_size B hs x).trans (by linarith)

theorem lift_initial (B : Base) (hg : ContDiff ℝ ∞ g) (hs : ∀ x, |g x| ≤ tolerance (bump 0.04)/4) :
    B.Initial (seed B (bump 0.04) + lift B g) (kernel B (seed B (bump 0.04) + lift B g))
      (floorVal (bump 0.04) / 2) 0.0001 :=
  concrete_perturbed (lift_perturb B hg hs)

end
end P61.Base.Seed
