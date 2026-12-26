import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_01Clutch

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI.NumberTheory.RankCircuits.Assembly.{Register,Price,Ledger,Sink}.
   Uses the canonical Assembly.Layout, Gear, Tracks and AirBudgetV4. -/
noncomputable section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
open Real
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window

/- Saturate every bank row independently. The uniform part of the sweep
   uses the surplus between peak² and load². The construction also works
   for empty layouts and never divides by the number of slots. -/

variable {I E : Type} [Fintype I] [Fintype E] {r : ℝ}
    {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (L : Layout I E) (G : Gear r) (R : Tracks S θ) (χ : Color)

def fees := ∑ _i : I × Bool, L.d.fee
def price := ∑ i : I × Bool, buy (L.slot i) * loss (L.slot i) L.d

theorem price_nn : 0 ≤ price L :=
  Finset.sum_nonneg fun _ _ => paid_nn _ _

theorem fee_nn (d : Recipe) : 0 ≤ d.fee := by
  unfold Recipe.fee
  split <;> positivity

theorem fees_nn : 0 ≤ fees L := Finset.sum_nonneg fun _ _ => fee_nn _

theorem mass_nn : 0 ≤ L.mass := by
  refine Finset.sum_nonneg fun i _ => ?_
  exact MeasureTheory.integral_nonneg fun x => mul_nonneg (L.slot i).weight.le (exp_pos _).le

theorem wind_range (d : Recipe) : 0 < wind d ∧ wind d ≤ 1 := by
  have hn := num_pos d
  unfold wind
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith only [d.casts])⟩

def sufficient (K : ℝ) : Prop :=
  wind L.d * (L.reward R χ - L.cover - K * layoutError L θ - G.charge * margin L.d) +
    recipeEdge L.d G * L.mass ≤ G.charge * 16 * fees L + K * price L

theorem allocate (hr : 0 < r) {K : ℝ} (hk : 0 ≤ K) (h : sufficient L G R χ K) :
    ∃ scores, ledgerFields L G R χ K scores := by
  let cap (i : I × Bool) :=
    G.charge * rush L.d none + K * (buy (L.slot i) * loss (L.slot i) L.d) -
      recipeEdge L.d G * (L.slot i).mass
  let A (i : I × Bool) := cap i / wind L.d
  have hw := (wind_range L.d).1
  have total : L.reward R χ - L.cover - K * layoutError L θ - G.charge * margin L.d ≤
      ∑ i, A i := by
    unfold A
    rw [← Finset.sum_div, le_div_iff₀ hw]
    have eq : ∑ i, cap i = G.charge * 16 * fees L + K * price L -
        recipeEdge L.d G * L.mass := by
      unfold fees price Layout.mass cap
      simp only [rush, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [eq, mul_comm]
    exact le_sub_iff_add_le.mpr h
  let scores (i : I × Bool) : Reg L.d → ℝ :=
    fun j => match j with
      | none => wind L.d * (A i / buy (L.slot i))
      | some k => -(load L.d k ^ 2 / tag L.d k) * (A i / buy (L.slot i))
  refine ⟨scores, ?_, ?_, ?_⟩
  · intro i
    rw [Fintype.sum_option]
    change -(wind L.d * (A i / buy (L.slot i)) +
      ∑ j : Run L.d, -(load L.d j ^ 2 / tag L.d j) * (A i / buy (L.slot i))) ≤ _
    rw [← Finset.sum_mul, Finset.sum_neg_distrib, load_sum, neg_mul, add_neg_cancel, neg_zero]
    exact mul_nonneg hk (loss_nn _ _)
  · intro i
    dsimp only
    change buy (L.slot i) * (wind L.d * (A i / buy (L.slot i))) ≤ _
    rw [mul_left_comm, mul_div_cancel₀ _ (buy_pos _).ne']
    unfold A
    rw [mul_div_cancel₀ _ hw.ne']
    unfold cap
    linarith only [mul_nonneg hk (blemish_nonneg (L.slot i))]
  · intro j
    have ht := tag_pos L.d j
    have hb : 0 ≤ layoutBlemish L := Finset.sum_nonneg fun _ _ => blemish_nonneg _
    have hp : 0 ≤ pulse L.d (some j) := by
      change 0 ≤ tag L.d j / (L.d.N : ℝ) / 4
      positivity
    have he : tag L.d j * (∑ i, buy (L.slot i) * scores i (some j)) =
        -(load L.d j ^ 2) * ∑ i, A i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change tag L.d j * (buy (L.slot i) *
        (-(load L.d j ^ 2 / tag L.d j) * (A i / buy (L.slot i)))) = _
      have hi := buy_pos (L.slot i)
      field_simp
      <;> ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (peak_bound L.d j) (G.charge_nonneg hr)
    have ha := mul_le_mul_of_nonneg_left total (sq_nonneg (load L.d j))
    have hp' := mul_nonneg hp (mul_nonneg hk hb)
    change _ ≤ G.charge * peak L.d j ^ 2 + _ + _
    linarith only [hh, ha, hp']

end Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
