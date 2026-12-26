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

/- Numerical definitions agree by reduction with the real ledger.
   The three proof obligations are kept as separate conjuncts so consumers can
   use their own constructor without importing any of the SQ interface packs. -/

abbrev Run (d : Recipe) := Fin d.N
abbrev Reg (d : Recipe) := Option (Run d)
def tag (d : Recipe) (j : Run d) : ℝ := (j.val : ℝ) + 1
def load (d : Recipe) (j : Run d) := tag d j / d.N
def peak (d : Recipe) (j : Run d) := (tag d j + 3) / d.N
def wind (d : Recipe) := ((d.N : ℝ) + 1) / (2 * (d.N : ℝ))
def pulse (d : Recipe) : Reg d → ℝ
  | none => 1 / 4
  | some j => load d j / 4
def rush (d : Recipe) : Reg d → ℝ
  | none => 16 * d.fee
  | some j => peak d j ^ 2
def recipeEdge (d : Recipe) {r : ℝ} (G : Gear r) := if d.rank then G.g else 0
def invWidth (q : Strip) := q.s⁻¹ - (Real.exp (q.x + q.ℓ))⁻¹
def hor (q : Strip) := q.amp * invWidth q
def blemish (q : Strip) := q.amp * hor q * Real.log (2 / q.ℓ)
def buy (q : Strip) := q.m * q.s * q.ℓ
def store (q : Strip) := q.b / Real.sqrt q.s
def premium (q : Strip) (d : Recipe) := (d.N : ℝ) * q.amp / q.s * q.taxLog d
def loss (q : Strip) (d : Recipe) :=
  store q * (premium q d + (q.b / d.N + q.tail + Real.sqrt d.η) / Real.sqrt q.s)

variable {I E : Type} [Fintype I] [Fintype E] {r : ℝ}
    {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (L : Layout I E) (G : Gear r) (R : Tracks S θ) (χ : Color)

def layoutBlemish := ∑ i : I × Bool, blemish (L.slot i)
def layoutError (θ : Nat.Primes → ℝ) := L.ret.error L.d θ * L.cover

def ledgerFields (K : ℝ) (scores : I × Bool → Reg L.d → ℝ) : Prop :=
  (∀ i : I × Bool, -(∑ j : Reg L.d, scores i j) ≤ K * loss (L.slot i) L.d) ∧
  (∀ i : I × Bool, let q := L.slot i
    buy q * scores i none ≤
      G.charge * rush L.d none + K * (blemish q + buy q * loss q L.d) -
        recipeEdge L.d G * q.mass) ∧
  (∀ j : Run L.d,
    tag L.d j * (∑ i : I × Bool, buy (L.slot i) * scores i (some j)) ≤
      G.charge * rush L.d (some j) + pulse L.d (some j) * (K * layoutBlemish L) +
        load L.d j ^ 2 * (L.cover + K * layoutError L θ - L.reward R χ))

theorem tags (n : ℕ) :
    ∑ j : Fin n, ((j.val : ℝ) + 1) = n * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

theorem num_pos (d : Recipe) : 0 < (d.N : ℝ) := lt_of_lt_of_le zero_lt_one d.casts

theorem tag_pos (d : Recipe) (j : Run d) : 0 < tag d j := by
  unfold tag
  positivity

theorem load_sum (d : Recipe) : ∑ j : Run d, load d j ^ 2 / tag d j = wind d := by
  have hn := num_pos d
  calc
    _ = ∑ j : Run d, tag d j / (d.N : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := tag_pos d j
      unfold load
      field_simp
    _ = _ := by
      rw [← Finset.sum_div]
      unfold wind tag Run
      rw [tags]
      field_simp

def margin (d : Recipe) := 1 + 1 / (d.N : ℝ)

theorem peak_bound (d : Recipe) (j : Run d) :
    load d j ^ 2 * margin d ≤ peak d j ^ 2 := by
  have ht := tag_pos d j
  have hu : tag d j ≤ (d.N : ℝ) := by
    unfold tag
    exact_mod_cast (show j.val + 1 ≤ d.N from j.isLt)
  have hn := num_pos d
  unfold load margin peak
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hu ht.le, mul_pos ht hn, hn]

theorem buy_pos (q : Strip) : 0 < buy q := mul_pos (mul_pos q.weight q.s_pos) q.pos

theorem buy_loss (q : Strip) (d : Recipe) :
    buy q * loss q d = 8 * d.N * q.diag d + q.lin d := by
  have hs := q.s_pos
  have hr := Real.sqrt_pos.2 hs
  have hn := num_pos d
  unfold buy loss store premium Strip.amp Strip.diag Strip.lin
  field_simp
  rw [Real.sq_sqrt hs.le]
  ring

theorem blemish_nonneg (q : Strip) : 0 ≤ blemish q := by
  have hw : 0 ≤ invWidth q := by
    apply sub_nonneg.mpr
    apply inv_anti₀ q.s_pos
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right q.pos.le)
  have hl : 0 ≤ Real.log (2 / q.ℓ) :=
    Real.log_nonneg ((le_div_iff₀ q.pos).mpr (by linarith only [q.short]))
  exact mul_nonneg (mul_nonneg q.amp_pos.le (mul_nonneg q.amp_pos.le hw)) hl

theorem tax_ge (q : Strip) (d : Recipe) : Real.log 30 ≤ q.taxLog d := by
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ (mul_pos d.jitter q.pos)]
  have t := mul_le_mul d.small q.short q.pos.le (by norm_num)
  linarith only [t, d.casts]

theorem tax_one (q : Strip) (d : Recipe) : 1 ≤ q.taxLog d :=
  le_trans (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 30) |>.mpr
    (by linarith only [Real.exp_one_lt_d9])) (tax_ge q d)

theorem diag_nn (q : Strip) (d : Recipe) : 0 ≤ q.diag d :=
  mul_nonneg (mul_nonneg q.pos.le (sq_nonneg _)) (zero_le_one.trans (tax_one q d))

theorem lin_nn (q : Strip) (d : Recipe) : 0 ≤ q.lin d := by
  have hb := zero_lt_one.trans_le q.bank_one
  have hm := q.weight
  have hl := q.pos
  unfold Strip.lin Strip.tail
  positivity

theorem paid_nn (q : Strip) (d : Recipe) : 0 ≤ buy q * loss q d := by
  rw [buy_loss]
  exact add_nonneg (mul_nonneg (by positivity) (diag_nn q d)) (lin_nn q d)

theorem loss_nn (q : Strip) (d : Recipe) : 0 ≤ loss q d :=
  nonneg_of_mul_nonneg_right (paid_nn q d) (buy_pos q)

theorem charge_pos (hr : 0 < r) : 0 < G.charge := by
  have hm := zero_lt_one.trans_le G.hm
  exact mul_pos (mul_pos hm hr) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

end Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
