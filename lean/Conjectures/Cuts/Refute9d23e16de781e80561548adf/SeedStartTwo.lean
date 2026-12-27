import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedStartPeriod

open MeasureTheory Finset
open scoped ContDiff

namespace P61.Base.Seed
noncomputable section

def pair (B : Base) (v : ℝ → ℝ) (a b : Bool) (x : ℝ) : ℝ :=
  v x * kernel B v a x * kernel B v b (B.advance a x)

def offset (B : Base) (a b : Bool) : ℝ := B.α⁻¹ * (bit b - bit a)

def two (B : Base) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, pair B v a b (x - offset B a b)

def twoError (B : Base) (v : ℝ → ℝ) (x : ℝ) : ℝ := period 1 (two B v) x - 1

def gStar (B : Base) : ℝ → ℝ := twoError B (seed B (bump 0.04))

structure Prepared (B : Base) (v : ℝ → ℝ) : Prop where
  initial : B.Initial v (kernel B v) (floorVal (bump 0.04)/2) 0.0001
  balance : Balance B v
  radius : Radius v (outer B)
  smooth : ContDiff ℝ ∞ v
  probSmooth : ∀ a, ContDiff ℝ ∞ (kernel B v a)

variable {B : Base} {v u : ℝ → ℝ}

theorem prepared_seed (B : Base) : Prepared B (seed B (bump 0.04)) :=
  ⟨concrete_initial B, bump_four.balance B, (bump_four.three B).radius,
    seed_smooth B, unperturbed_smooth B⟩

theorem prepared_perturb (p : Perturb B (bump 0.04) u) (hu : ContDiff ℝ ∞ u) :
    Prepared B (seed B (bump 0.04) + u) :=
  ⟨concrete_perturbed p, Perturb.balance bump_four p, Perturb.bound bump_four p,
    (seed_smooth B).add hu, perturbed_smooth p hu⟩

theorem pair_path (B : Base) (v : ℝ → ℝ) (a b : Bool) (x : ℝ) :
    pair B v a b x = v x * (B.alternating v (kernel B v) 0).path [a,b] x := by
  simp [pair, BlockKernel.path, alternating, mul_assoc]

theorem pair_marginal (B : Base) (v : ℝ → ℝ) (x : ℝ) :
    (∑ a : Bool, ∑ b : Bool, pair B v a b x) = v x := by
  simp [pair, kernel]
  ring

theorem offset_bound (B : Base) (a b : Bool) : |offset B a b| ≤ B.α⁻¹ := by
  unfold offset
  rw [abs_mul, abs_of_pos B.r_pos]
  apply mul_le_of_le_one_right B.r_pos.le
  cases a <;> cases b <;> norm_num [bit]

theorem offset_small (B : Base) (a b : Bool) : |offset B a b| ≤ 0.01 := by
  apply (offset_bound B a b).trans
  rw [inv_le_comm₀ B.alpha_pos (by norm_num : (0:ℝ) < 0.01)]
  norm_num
  exact B.alpha_ge

theorem advance_neg (B : Base) (a : Bool) (x : ℝ) :
    B.advance a (-x) = -B.advance (!a) x := by
  cases a <;> norm_num [advance, bit] <;> ring

namespace Prepared

variable (p : Prepared B v)
include p

theorem nonzero : v 0 ≠ 0 :=
  (p.initial.δpos.trans_le (p.initial.v_lower _ (by norm_num : |(0:ℝ)| ≤ 2))).ne'

theorem kernel_neg (a : Bool) (x : ℝ) : kernel B v a (-x) = kernel B v (!a) x := by
  cases a <;> simp [kernel, prob_reflect p.balance p.nonzero]

theorem pair_neg (a b : Bool) (x : ℝ) : pair B v a b (-x) = pair B v (!a) (!b) x := by
  rw [pair, p.balance.even, p.kernel_neg, advance_neg, p.kernel_neg, pair]

theorem pair_smooth (a b : Bool) : ContDiff ℝ ∞ (pair B v a b) := by
  have ha : ContDiff ℝ ∞ (B.advance a) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact (p.smooth.mul (p.probSmooth a)).mul ((p.probSmooth b).comp ha)

theorem pair_radius (a b : Bool) : Radius (pair B v a b) (outer B) := by
  intro x hx
  exact p.radius x (fun h => hx (by simp [pair, h]))

theorem pair_shift_radius (a b : Bool) :
    Radius (fun x => pair B v a b (x - offset B a b)) 3 := by
  intro x hx
  have he := p.pair_radius a b (x - offset B a b) hx
  have ha := abs_add_le (x - offset B a b) (offset B a b)
  rw [sub_add_cancel] at ha
  linarith [outer_max B, offset_small B a b]

theorem two_radius : Radius (two B v) 3 := by
  intro x hx
  by_contra h
  have he (a b : Bool) : pair B v a b (x - offset B a b) = 0 :=
    Classical.byContradiction fun hn => h (p.pair_shift_radius a b x hn)
  exact hx (by simp [two, he])

theorem two_nonneg (x : ℝ) : 0 ≤ two B v x := by
  apply sum_nonneg
  intro a _
  exact sum_nonneg fun b _ => mul_nonneg (mul_nonneg (p.initial.density _)
    (p.initial.nonneg _ _)) (p.initial.nonneg _ _)

theorem two_even (x : ℝ) : two B v (-x) = two B v x := by
  have he (a b : Bool) :
      pair B v a b (-x - offset B a b) =
      pair B v (!a) (!b) (x - offset B (!a) (!b)) := by
    rw [show -x - offset B a b = -(x - offset B (!a) (!b)) by
      cases a <;> cases b <;> norm_num [offset, bit] <;> ring, p.pair_neg]
  simp only [two, Fintype.sum_bool, he, Bool.not_false, Bool.not_true]
  ring

theorem two_smooth : ContDiff ℝ ∞ (two B v) := by
  apply ContDiff.sum
  intro a _
  apply ContDiff.sum
  intro b _
  exact (p.pair_smooth a b).comp (contDiff_id.sub contDiff_const)

theorem two_mass : (∫ x, two B v x) = 1 := by
  have hi (a b : Bool) : Integrable (pair B v a b) :=
    (p.pair_smooth a b).continuous.integrable_of_hasCompactSupport (p.pair_radius a b).compact
  have hs (a b : Bool) : Integrable (fun x => pair B v a b (x - offset B a b)) :=
    (show Continuous (fun x => pair B v a b (x - offset B a b)) from
      (p.pair_smooth a b).continuous.comp (continuous_id.sub continuous_const))
      |>.integrable_of_hasCompactSupport (p.pair_shift_radius a b).compact
  calc
    _ = ∑ a : Bool, ∑ b : Bool, ∫ x, pair B v a b x := by
      unfold two
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hs a b))]
      apply sum_congr rfl
      intro a _
      rw [integral_finsetSum _ (fun b _ => hs a b)]
      exact sum_congr rfl fun b _ => integral_sub_right_eq_self _ _
    _ = ∫ x, ∑ a : Bool, ∑ b : Bool, pair B v a b x := by
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
      exact sum_congr rfl fun a _ => (integral_finsetSum _ (fun b _ => hi a b)).symm
    _ = 1 := by simp only [pair_marginal, p.initial.mass]

theorem twoError_spec :
    Function.Periodic (twoError B v) 1 ∧
      (∀ x, twoError B v (-x) = twoError B v x) ∧
      (∫ x in (0:ℝ)..1, twoError B v x) = 0 ∧ ContDiff ℝ ∞ (twoError B v) := by
  have hr : Radius (two B v) 7 := p.two_radius.mono (by norm_num)
  have hs := period_smooth hr p.two_smooth
  refine ⟨fun x => ?_, fun x => ?_, ?_, hs.sub contDiff_const⟩
  · rw [twoError, twoError, period_periodic hr p.two_even x]
  · rw [twoError, twoError, period_even hr p.two_even]
  · unfold twoError
    rw [intervalIntegral.integral_sub (hs.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), period_integral hr p.two_even p.two_smooth.continuous,
      p.two_mass, intervalIntegral.integral_const]
    norm_num

end Prepared

theorem gStar_spec (B : Base) :
    Function.Periodic (gStar B) 1 ∧ (∀ x, gStar B (-x) = gStar B x) ∧
      (∫ x in (0:ℝ)..1, gStar B x) = 0 ∧ ContDiff ℝ ∞ (gStar B) :=
  (prepared_seed B).twoError_spec

end
end P61.Base.Seed
