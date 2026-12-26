import Conjectures.Bsd.ClosurePatchUpperBalletAirV4.AirV4

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI.NumberTheory.RankCircuits.Assembly.{Register,Price,Ledger,Sink}.
   Uses the canonical Assembly.Layout, Gear, Tracks and AirBudgetV4. -/
noncomputable section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
open Real
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window

open MeasureTheory

def topWeight (q : Strip) := q.m * q.b * exp (q.x / 2) * q.ℓ
def botWeight (q : Strip) := q.m * q.b * exp (-(q.x / 2)) * q.ℓ

theorem moment_nn (q : Strip) (a : ℝ) : 0 ≤ q.moment a := by
  have hm := q.weight
  have hb := zero_lt_one.trans_le q.bank_one
  unfold Strip.moment Strip.f Strip.bankAt
  exact integral_nonneg fun _ => by positivity

theorem moment_le (q : Strip) (a : ℝ) (ha : a ≤ 1/2) :
    q.moment a ≤ q.m * q.b * exp (a * q.x) * q.ℓ := by
  let c := q.m * q.b * exp (a * q.x)
  have const : (∫ _ : ℝ in q.band, c) = c * q.ℓ := by
    rw [Strip.band, ← intervalIntegral.integral_of_le (by linarith only [q.pos]),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  change _ ≤ c * q.ℓ
  rw [← const]
  unfold Strip.moment Strip.f Strip.bankAt Strip.band
  apply setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop))
    (Continuous.integrableOn_Ioc (by fun_prop)) measurableSet_Ioc
  intro x hx
  have eq : q.m * exp (q.x - x) * (q.b * exp ((x - q.x) / 2)) * exp (a * x) =
      q.m * q.b * exp ((q.x - x) + (x - q.x) / 2 + a * x) := by
    rw [Real.exp_add, Real.exp_add]
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx.1.le)]))
    (mul_nonneg q.weight.le (zero_le_one.trans q.bank_one))

theorem upper_moment (q : Strip) : q.moment (1/2) ≤ topWeight q := by
  have h := moment_le q (1/2) le_rfl
  rwa [show (1:ℝ)/2 * q.x = q.x / 2 by ring] at h

theorem lower_moment (q : Strip) : q.moment (-1/2) ≤ botWeight q := by
  have h := moment_le q (-1/2) (by norm_num)
  rwa [show (-1:ℝ)/2 * q.x = -(q.x / 2) by ring] at h

theorem pair_weights {q q' : Strip} {e : Return} (h : e.Pair q q') :
    botWeight q' = botWeight q ∧ topWeight q' ≤ topWeight q := by
  have hg : 0 ≤ e.gap := by
    have hp : 0 ≤ logp e.p := by linarith only [half_le_logp e.p]
    unfold Return.gap
    positivity
  unfold botWeight topWeight
  rw [h.m, h.b, h.x, h.ℓ]
  have eq (a : ℝ) :
      q.m * exp (-e.gap/2) * q.b * exp a * q.ℓ =
      q.m * q.b * exp (-e.gap/2 + a) * q.ℓ := by
    rw [exp_add]
    ring
  rw [eq, eq, show -e.gap / 2 + -((q.x - e.gap) / 2) = -(q.x / 2) by ring]
  exact ⟨rfl, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hg]))
      (mul_nonneg q.weight.le (zero_le_one.trans q.bank_one))) q.pos.le⟩

theorem pair_diagonal {q q' : Strip} {e : Return} (h : e.Pair q q') :
    (q.moment (-1/2) + q'.moment (-1/2)) * (q.moment (1/2) + q'.moment (1/2)) ≤
    4 * (q.ℓ * (q.b * q.m)^2) := by
  obtain ⟨a,b⟩ := pair_weights h
  have lo : q.moment (-1/2) + q'.moment (-1/2) ≤ 2 * botWeight q := by
    rw [two_mul]
    exact add_le_add (lower_moment q) ((lower_moment q').trans_eq a)
  have hi : q.moment (1/2) + q'.moment (1/2) ≤ 2 * topWeight q := by
    rw [two_mul]
    exact add_le_add (upper_moment q) ((upper_moment q').trans b)
  have nn (a : ℝ) := add_nonneg (moment_nn q a) (moment_nn q' a)
  refine (mul_le_mul lo hi (nn _) ((nn _).trans lo)).trans ?_
  have red : 2 * botWeight q * (2 * topWeight q) =
      4 * (q.ℓ * (q.b * q.m)^2) * q.ℓ := by
    unfold botWeight topWeight
    rw [exp_neg]
    field_simp
    <;> ring
  rw [red]
  have hn : 0 ≤ q.ℓ := q.pos.le
  exact mul_le_of_le_one_right (by positivity) (by linarith only [q.short])

theorem error_bounds (e : Return) (d : Recipe) (θ : Nat.Primes → ℝ) :
    0 ≤ e.error d θ ∧ e.error d θ ≤ 3 := by
  let a := 2 * e.k * θ e.p
  have hh : 1 + e.ζ * cos a ≤ 4 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (abs_cos_le_one a)
    rcases e.sign with h | h <;> rw [h] <;> linarith only [hl, hu]
  have hu : √(1 + e.ζ * cos a) ≤ 2 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact hh⟩)
  have rem : 0 ≤ (1 - e.ζ) / 2 * d.η ∧ (1 - e.ζ) / 2 * d.η ≤ 1 := by
    rcases e.sign with h | h <;> rw [h] <;> constructor <;> linarith only [d.jitter, d.small]
  exact ⟨add_nonneg (Real.sqrt_nonneg _) rem.1, (add_le_add hu rem.2).trans_eq (by norm_num)⟩

end Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
