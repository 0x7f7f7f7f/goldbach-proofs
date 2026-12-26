import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_05Allocation
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_03Restrict
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_04Moments

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI.NumberTheory.RankCircuits.Assembly.{Register,Price,Ledger,Sink}.
   Uses the canonical Assembly.Layout, Gear, Tracks and AirBudgetV4. -/
noncomputable section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
open Real
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window

/- The enlarged recipe leaves the integrand, η and the twist condition
   unchanged. Only rank games allow a larger register count. -/

def widen (d : Recipe) : Recipe where
  rank := d.rank
  N := if d.rank then 30 * d.N else d.N
  η := d.η
  pos := by have := d.pos; split <;> omega
  test := by intro h; simp [h, d.test h]
  jitter := d.jitter
  small := d.small
  integer := d.integer

def scale (d : Recipe) : ℝ := if d.rank then 1 else 6

theorem scale_ge (d : Recipe) : 1 ≤ scale d := by
  unfold scale
  split <;> norm_num

theorem wide_size (d : Recipe) :
    (d.N : ℝ) ≤ (widen d).N ∧ ((widen d).N : ℝ) ≤ 30 * d.N := by
  have h : d.N ≤ (widen d).N ∧ (widen d).N ≤ 30 * d.N := by
    simp only [widen]
    split <;> omega
  exact_mod_cast h

theorem wide_tax (d : Recipe) (q : Strip) : q.taxLog (widen d) ≤ 2 * q.taxLog d := by
  have hn := num_pos d
  have hp := num_pos (widen d)
  have hℓ := q.pos
  have he := d.jitter
  have den := mul_pos he hℓ
  have w := (wide_size d).2
  change log (2 * ((widen d).N : ℝ) / (d.η * q.ℓ)) ≤ _
  calc
    _ ≤ log (30 * (2 * (d.N : ℝ) / (d.η * q.ℓ))) := by
      refine Real.log_le_log (by positivity) ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [w]) den.le
    _ ≤ _ := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      change log 30 + q.taxLog d ≤ _
      linarith only [tax_ge q d]

theorem wide_diag (d : Recipe) (q : Strip) :
    ((widen d).N : ℝ) * q.diag (widen d) ≤ 60 * (d.N * q.diag d) := by
  have h : q.diag (widen d) ≤ 2 * q.diag d := by
    unfold Strip.diag
    rw [mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (wide_tax d q) (mul_nonneg q.pos.le (sq_nonneg _))
  exact (mul_le_mul (wide_size d).2 h (diag_nn q _) (by positivity)).trans_eq (by ring)

theorem wide_lin (d : Recipe) (q : Strip) : q.lin (widen d) ≤ q.lin d := by
  have hb := zero_le_one.trans q.bank_one
  have h := div_le_div_of_nonneg_left hb (num_pos d) (wide_size d).1
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h le_rfl) le_rfl)
    (mul_nonneg (mul_nonneg q.pos.le q.weight.le) hb)

theorem wide_expense (d : Recipe) (q : Strip) {a n : ℝ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    expense (widen d) (a * n) q / n ≤
      a^2 * (60 * n * (buy q * loss q d) + d.fee / n) := by
  have nn := zero_lt_one.trans_le hn
  have aa := zero_lt_one.trans_le ha
  have h1 := mul_le_mul_of_nonneg_left (wide_diag d q) (show 0 ≤ a^2 * n by positivity)
  have h2 : a * q.lin (widen d) ≤ a^2 * (60*n) * q.lin d := by
    have h : a ≤ a^2 * (60*n) :=
      (le_self_pow₀ ha (by decide : (2:ℕ) ≠ 0)).trans
        (le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hn]))
    exact mul_le_mul h (wide_lin d q) (lin_nn _ _) (by positivity)
  have h3 : d.fee / n ≤ a^2 * (d.fee / n) :=
    le_mul_of_one_le_left (div_nonneg (fee_nn d) nn.le) (one_le_pow₀ ha)
  have h4 := mul_nonneg (show 0 ≤ a^2*n*(d.N:ℝ) by positivity) (diag_nn q d)
  unfold expense
  rw [buy_loss, show (widen d).fee = d.fee from rfl,
    show ((a * n)^2 * (((widen d).N:ℝ) * q.diag (widen d)) +
        a * n * q.lin (widen d) + d.fee) / n =
        a^2 * n * (((widen d).N:ℝ) * q.diag (widen d)) +
        a * q.lin (widen d) + d.fee/n by field_simp; try ring]
  linarith only [h1, h2, h3, h4]

variable {I E : Type} [Fintype I] [Fintype E] {r : ℝ}
    {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (L : Layout I E) (G : Gear r) (R : Tracks S θ) (χ : Color)

theorem wide_total {a n : ℝ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    (∑ i, expense (widen L.d) (a*n) (L.slot i)) / n ≤
      a^2 * (60*n * price L + fees L / n) := by
  unfold price fees
  rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => wide_expense _ _ ha hn

theorem diagonal_price (h : L.Legal S) :
    (∑ i, block L (fun q => q.moment (-1/2)) i * block L (fun q => q.moment (1/2)) i) ≤
    4 * price L := by
  unfold price
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hd (q : Strip) : q.ℓ * (q.b*q.m)^2 ≤ buy q * loss q L.d := by
    have h₁ : q.ℓ * (q.b*q.m)^2 ≤ q.diag L.d :=
      le_mul_of_one_le_right (mul_nonneg q.pos.le (sq_nonneg _)) (tax_one _ _)
    rw [buy_loss]
    have u : (1:ℝ) ≤ 8 * L.d.N := by linarith only [L.d.casts]
    exact h₁.trans ((le_mul_of_one_le_left (diag_nn q L.d) u).trans
      (le_add_of_nonneg_right (lin_nn q L.d)))
  simp only [block, Fintype.sum_bool]
  rw [add_comm ((L.slot (i,true)).moment (-1/2)), add_comm ((L.slot (i,true)).moment (1/2))]
  exact (pair_diagonal (h.pairs i)).trans (mul_le_mul_of_nonneg_left
    ((hd (L.slot (i,false))).trans (le_add_of_nonneg_left (paid_nn (L.slot (i,true)) L.d))) (by norm_num))

theorem cover_nn : 0 ≤ L.cover :=
  mul_nonneg (Finset.sum_nonneg fun _ _ => moment_nn _ _)
    (Finset.sum_nonneg fun _ _ => moment_nn _ _)

end Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
