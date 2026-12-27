import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedStartTwo

namespace P61.Base.Seed
noncomputable section

open scoped ContDiff

variable {B : Base} {v w f g : ℝ → ℝ}

def move (B : Base) (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x - B.α⁻¹) - f x
def drift (B : Base) (f : ℝ → ℝ) (x : ℝ) : ℝ := move B f x + move B f (-x)
def defect (B : Base) (v : ℝ → ℝ) : ℝ → ℝ := period 1 (two B v) - period 1 v

theorem Radius.sub {R : ℝ} (hv : Radius v R) (hw : Radius w R) : Radius (v - w) R := by
  intro x hx
  by_contra hn
  have ha : v x = 0 := by by_contra he; exact hn (hv x he)
  have hb : w x = 0 := by by_contra he; exact hn (hw x he)
  exact hx (by simp [ha, hb])

theorem period_sub (hv : Radius v 7) (hw : Radius w 7) (x : ℝ) :
    period 1 (v - w) x = period 1 v x - period 1 w x := by
  have hr (y : ℝ) : ray 1 (v - w) y = ray 1 v y - ray 1 w y :=
    (summable_ray hv (by norm_num) y).tsum_sub (summable_ray hw (by norm_num) y)
  unfold period
  rw [hr, hr]
  ring

theorem drift_even (B : Base) (f : ℝ → ℝ) (x : ℝ) : drift B f (-x) = drift B f x := by
  unfold drift
  rw [neg_neg, add_comm]

theorem drift_sub (B : Base) (f g : ℝ → ℝ) :
    drift B (f - g) = drift B f - drift B g := by
  funext x
  simp only [drift, move, Pi.sub_apply]
  ring

namespace Prepared

variable (p : Prepared B v)
include p

theorem two_sub : two B v - v = drift B (pair B v false true) := by
  funext x
  rw [Pi.sub_apply]
  have hm := pair_marginal B v x
  have hr (y : ℝ) : pair B v true false y = pair B v false true (-y) :=
    (p.pair_neg false true y).symm
  simp only [two, Fintype.sum_bool, offset, bit, Bool.false_eq_true, ite_false, ite_true,
    sub_self, mul_zero, sub_zero, mul_one, zero_sub, mul_neg, sub_neg_eq_add, add_zero, hr,
    drift, move] at hm ⊢
  rw [show -(x + B.α⁻¹) = -x - B.α⁻¹ by ring]
  linarith

theorem drift_radius : Radius (drift B (pair B v false true)) 3 := by
  rw [← p.two_sub]
  exact p.two_radius.sub (p.radius.mono (by linarith [outer_max B]))

theorem defect_eq : defect B v = period 1 (drift B (pair B v false true)) := by
  rw [← p.two_sub]
  funext x
  exact (period_sub (p.two_radius.mono (by norm_num)) p.balance.support x).symm

theorem defect_sub (q : Prepared B w) :
    defect B v - defect B w =
      period 1 (drift B (pair B v false true - pair B w false true)) := by
  rw [p.defect_eq, q.defect_eq, drift_sub]
  funext x
  exact (period_sub (p.drift_radius.mono (by norm_num))
    (q.drift_radius.mono (by norm_num)) x).symm

end Prepared

theorem gStar_eq (B : Base) :
    gStar B = period 1 (drift B (pair B (seed B (bump 0.04)) false true)) := by
  rw [← (prepared_seed B).defect_eq]
  funext x
  rw [defect, Pi.sub_apply, bump_four.seed_period]
  rfl

theorem lift_neg (B : Base) (g : ℝ → ℝ) : lift B (-g) = -lift B g := by
  funext x
  simp only [lift, symmPart, diff, Pi.neg_apply, Pi.mul_apply]
  ring

theorem prepared_corrected (B : Base) (hg : ContDiff ℝ ∞ g)
    (hs : ∀ x, |g x| ≤ tolerance (bump 0.04)/4) :
    Prepared B (seed B (bump 0.04) - lift B g) := by
  have hp := lift_perturb (g := -g) B hg.neg (fun x => by simpa using hs x)
  have hu := prepared_perturb hp (lift_smooth B hg.neg)
  rw [lift_neg, ← sub_eq_add_neg] at hu
  exact hu

theorem corrected_error (B : Base) (hp : Function.Periodic g 1) :
    twoError B (seed B (bump 0.04) - lift B g) =
      gStar B - symmPart (diff (d B) (diff (s B) g)) +
        (defect B (seed B (bump 0.04) - lift B g) - defect B (seed B (bump 0.04))) := by
  have hr : Radius (lift B g) 7 := (lift_radius B g).mono
    ((inner_le_outer B).trans (by linarith [outer_max B]))
  funext x
  simp only [gStar, twoError, defect, Pi.sub_apply, Pi.add_apply]
  rw [period_sub (bump_four.balance B).support hr, lift_period_one B hp]
  ring

end
end P61.Base.Seed
