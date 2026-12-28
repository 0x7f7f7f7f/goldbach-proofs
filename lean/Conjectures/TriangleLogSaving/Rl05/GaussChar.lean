import Conjectures.TriangleLogSaving.Rl05.Core

noncomputable section
namespace Twist.RL.Char
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
open scoped Classical

variable {K r : ℕ} {S : Many.Spec K} {b : Base} {j : ℝ} {g : Many.Grid K}

def cost (b : Base) := stake (b.w 38)

lemma cost_nn (b : Base) (r : ℕ) : 0 ≤ cost b r :=
  mul_nonneg (mul_nonneg zero_le_two (b.nn _)) (by positivity)

lemma right_large (h : Many.Ready g b) (hr : r ∈ g.right) :
    b.w 1200000 ≤ Real.sqrt r := by
  have hq : (1:ℝ) ≤ Many.step g.Q := by exact_mod_cast Many.step_pos _
  have h0 : 0 ≤ Real.log K := zero_le_one.trans g.log
  rw [← h.sqrt]
  apply Real.sqrt_le_sqrt
  exact (le_mul_of_one_le_left h0 hq).trans
    (g.room.trans (Nat.cast_le.mpr (g.size.trans (mem_filter.mp hr).2)))

lemma right_small (h : Many.Ready g b) (hr : r ∈ g.right) :
    cost b r ≤ b.w (-1199900) := by
  have hm := right_large h hr
  have hh := (inv_le_inv₀ ((b.p _).trans_le hm) (b.p _)).mpr hm
  rw [b.inv] at hh
  unfold cost stake
  exact b.mul_le (b.mul_le b.w2 le_rfl (b.nn _) (k := 39) le_rfl)
    hh (by positivity) (by decide)

lemma right_squares (h : Many.Ready g b) :
    ∑ r ∈ g.right, (cost b r)^2 ≤ b.w 79 := by
  unfold cost
  rw [stake_sq]
  have hs := b.mul_le b.w2 (le_refl (b.w 38)) (b.nn _) (k := 39) le_rfl
  have ha := (pow_le_pow_left₀ (mul_nonneg zero_le_two (b.nn _)) hs 2).trans_eq (b.pow _ _)
  exact b.mul_le ha (g.right_cost.trans h.debt) (by positivity) (by decide)

lemma right_total (h : Many.Ready g b) :
    ∑ r ∈ g.right, Osc.toll (cost b r) ≤ b.w (-1000000) := by
  refine (sum_le_sum (fun r hr => Osc.toll_le (cost_nn b r) (right_small h hr)
    (b.small (by decide)))).trans ?_
  rw [← mul_sum]
  exact b.mul_le (b.mul_le (h.toRich.num (by norm_num)) le_rfl (b.nn _)
    (k := -1199899) (by decide)) (right_squares h) (by positivity) (by decide)

lemma price (t : ℝ) (h : Many.Ready g b) :
    ∑ r ∈ g.right, Osc.toll (|t| * cost b r) ≤ (1 + |t|)^4 * b.w (-1000000) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (right_total h)
    (by positivity : 0 ≤ (1 + |t|)^4))
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  have hd := cost_nn b r
  have h1 : |t|^3 ≤ (1 + |t|)^4 :=
    (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) 3).trans
      (pow_le_pow_right₀ (by simp) (by decide))
  have h2 : |t|^4 ≤ (1 + |t|)^4 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) 4
  unfold Osc.toll
  calc
    _ = |t|^3 * (cost b r)^3 + |t|^4 * (2 * ((cost b r)^2)^2) := by ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
        (mul_le_mul_of_nonneg_right h2 (by positivity))

lemma axis (hs : Pointwise S b j) (t : ℝ) (r : ℕ) :
    Axis (fun x => t • Many.play S.g (S.peg b j) r x) (|t| * cost b r) := by
  have ha : Axis (Many.play S.g (S.peg b j) r) (cost b r) := by
    apply Many.play_axis
    rw [hs.ready.sqrt,b.inv]
    exact b.mul_le (b.mul_le hs.ready.scale le_rfl (b.nn _) (k := -1199999) le_rfl)
      (hs.peg r) (norm_nonneg _) (by decide)
  constructor
  · exact (continuous_const (y := t)).smul ha.ct
  · intro x
    dsimp only
    rw [ha.flip x,smul_neg]
  · intro x
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ha.bound _) (abs_nonneg _)

lemma variance {s : Finset ℕ} {u : ℕ → ℝ → Draw} {v : ℕ → ℝ}
    (hs : s ⊆ odds K) (hu : ∀ r, Axis (u r) (v r)) :
    (∑ i ∈ s, stats (u i)).1 =
      (∫ x, (draws s (ix K) u x).1^2 ∂law K) / 2 := by
  let f (i : ℕ) (x : ℝ) := (u i x).1
  have h0 (i : ℕ) : Anti (f i) := by
    intro t
    unfold f
    rw [(hu i).flip]
    rfl
  have he := orth_inj hs f (fun i => (hu i).ct.fst) (fun i => (h0 i).zero)
  simp only [stats, Prod.fst_sum, integral_div, ← sum_div, draws]
  exact congrArg (fun x : ℝ => x / 2) he.symm

/-- The first component of the characteristic-function estimate is valid
at arbitrary frequencies. Its error grows at most quartically. -/
lemma bound (hs : Pointwise S b j) (t : ℝ) :
    ‖(∫ x, cis (t * S.bias b j x) ∂law K) -
      (Real.exp (-(t^2 * energy S b j / 2)) : ℂ)‖ ≤
        (1 + |t|)^4 * b.w (-1000000) := by
  let u (r : ℕ) (x : ℝ) := t • Many.play S.g (S.peg b j) r x
  have ha (r : ℕ) : Axis (u r) (|t| * cost b r) := axis hs t r
  have ho := S.g.right_sub.trans (Many.axes_odd S.g.lo)
  have hj := (ix_inj (K := K)).mono (show (S.g.right:Set ℕ) ⊆ odds K from ho)
  have hm := (jet_sum hj (fun r _ => ha r)).error.pt
  have hd (x : X K) : (draws S.g.right (ix K) u x).1 = t * S.bias b j x := by
    simp only [u,Many.Spec.bias,Many.stream,draws,Prod.fst_sum,Prod.smul_fst,smul_eq_mul,
      mul_sum]
  have hv := variance ho ha
  simp only [hd,mul_pow,integral_const_mul] at hv
  simp only [Jet.diff, actual, avgJet, token, normal, hd, hv] at hm
  exact hm.trans (price t hs.ready)

end Twist.RL.Char
end
