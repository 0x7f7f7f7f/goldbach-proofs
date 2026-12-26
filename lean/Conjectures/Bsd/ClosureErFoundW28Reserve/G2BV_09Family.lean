import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_06Sampling
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_07Pricing
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_08Balance

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI.NumberTheory.RankCircuits.Assembly.{Register,Price,Ledger,Sink}.
   Uses the canonical Assembly.Layout, Gear, Tracks and AirBudgetV4. -/
noncomputable section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
open Real
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window

variable {I E : Type} [Fintype I] [Fintype E] {r : ℝ}
    {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (L : Layout I E) (G : Gear r) (R : Tracks S θ) (χ : Color)

theorem wide_charge (d : Recipe) (hr : 0 < r) :
    G.charge * (1 + 30 / (widen d).N) ≤
    scale d ^ 2 * (G.charge * margin d) := by
  rw [mul_left_comm (scale d ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (G.charge_nonneg hr)
  have hn := num_pos d
  cases h : d.rank with
  | false =>
    norm_num [widen, h, d.test h, scale, margin]
  | true =>
    simp only [widen, h, if_true, Nat.cast_mul, Nat.cast_ofNat, scale, margin, one_pow, one_mul]
    field_simp
    <;> norm_num

theorem wide_mass :
    scale L.d ^ 2 * (recipeEdge L.d G * L.mass) ≤
      wind L.d * (rate G (widen L.d) * (scale L.d * L.mass)) := by
  have hn := num_pos L.d
  cases h : L.d.rank with
  | false => simp [recipeEdge, widen, rate, h]
  | true =>
    simp only [widen, h, if_true, Nat.cast_mul, Nat.cast_ofNat, scale, recipeEdge,
      rate, one_pow, one_mul]
    have fac : (1:ℝ) ≤ wind L.d * (2 - 2 / (30 * (L.d.N : ℝ))) := by
      unfold wind
      field_simp
      linarith only [L.d.casts]
    exact (le_mul_of_one_le_left (mul_nonneg G.hg.le (mass_nn L)) fac).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
theorem score_layout (hr : 0 < r) {K : ℝ} (hk : 0 ≤ K) (n : ℕ) [NeZero n]
    (fund : K ≤ 16 * G.charge * n)
    (h : Budget G R χ K) (legal : L.Legal S) (color : L.d.rank = true → χ = clear) :
    ∃ scores, ledgerFields L G R χ (inflate K n) scores := by
  classical
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs := scale_ge L.d
  have pos := zero_lt_one.trans_le hs
  have b := sampled_budget L G R χ h legal color (widen L.d) rfl rfl (scale L.d) pos n
  obtain ⟨hw, hu⟩ := wind_range L.d
  obtain ⟨he, he'⟩ := error_bounds L.ret L.d θ
  apply allocate L G R χ hr (hk.trans (inflate_ge hk hn))
  exact balance hk hn (G.charge_nonneg hr) fund hw hu (sq_pos_of_pos pos)
    (cover_nn L) (price_nn L) (fees_nn L) he he' (diagonal_price L legal)
    (wide_charge G L.d hr) (wide_mass L G) (wide_total L hs hn) b

/-- Use a single coefficient for every color and every layout supported
    by the original tracks. The choice of coefficient precedes both. -/
theorem common_limit (hr : 0 < r) {K : ℝ} (one : 1 ≤ K) :
    ∃ T : ℝ, 3200 ≤ T ∧ G.charge ≤ T ∧ K ≤ T ∧
      ∀ χ : Color, Budget G R χ K →
        ∀ {I E : Type} [Fintype I] [Fintype E] (M : Layout I E),
        M.Legal S → (M.d.rank = true → χ = clear) →
        ∃ scores, ledgerFields M G R χ T scores := by
  have hk := zero_le_one.trans one
  have hp := charge_pos G hr
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max 3200 G.charge) (K / (16 * G.charge)))
  obtain ⟨hbig, hfund⟩ := max_lt_iff.mp hn
  obtain ⟨big, charge⟩ := max_lt_iff.mp hbig
  have pos := hp.trans charge
  haveI : NeZero n := ⟨Nat.ne_of_gt (by exact_mod_cast pos)⟩
  have fund : K ≤ 16 * G.charge * (n : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < 16 * G.charge)).mp hfund).le
  have large : (n : ℝ) ≤ inflate K n := by
    unfold inflate
    linarith only [pos, hk, mul_nonneg pos.le hk]
  refine ⟨inflate K n, big.le.trans large, charge.le.trans large,
    inflate_ge hk (by linarith only [big]), ?_⟩
  intro c B J D fj fd M leg cond
  exact score_layout M G R c hr hk n fund B leg cond

end Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
