import Conjectures.TriangleLogSaving.Rv01.CLowScale
import Conjectures.TriangleLogSaving.Rv01.SievePrime

noncomputable section
namespace TriangleRv01.Low
open PrimeRows Finset Real MeasureTheory
open scoped Classical

abbrev Small (c : Case) := Many.Pr c.p
abbrev Index (c : Case) := Many.Digit c.p (depth c)
abbrev radii (c : Case) (l : Small c) := radius c l.val

def cost (m : ℕ) := (10:ℝ)^30*(1+budget m)^2

namespace Room
variable {c : Case} (d : Room c)
include d

lemma radii_sq {l : ℕ} (hl : l.Prime) (hu : l ≤ c.p) :
    radius c l ^ 2 ≤ (if l=c.p then 1 else 0) + 2*(l:ℝ)⁻¹ := by
  by_cases h : l=c.p
  · rw [if_pos h]
    have he := d.radius_le hl hu
    nlinarith only [he,d.radius_pos hl,inv_nonneg.mpr (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  rw [radius,if_neg h,if_neg h,zero_add,mul_pow, inv_pow,Real.sq_sqrt (Nat.cast_nonneg l),mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (exp_pos _).le (d.shift hl hu) 2).trans (by norm_num)) (by positivity)

lemma radii_sum : ∑ l : Small c, radii c l ^ 2 ≤ 1 + 2*∑ l ∈ P c.p, (l:ℝ)⁻¹ := by
  rw [sum_coe_sort (P c.p) (fun l => radius c l ^ 2)]
  have h : ∀ l ∈ P c.p, l.Prime ∧ l ≤ c.p := by
    intro l hl
    exact ⟨Many.prime ⟨l,hl⟩,Many.upto ⟨l,hl⟩⟩
  refine (sum_le_sum (fun l hl => d.radii_sq (h l hl).1 (h l hl).2)).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_ite_eq']
  split <;> linarith

lemma moment_cost {m : ℕ} (ha : cost m ≤ Real.log d.b.x) :
    Real.exp (25 * budget m * ∑ l : Small c, radii c l ^ 2) ≤ d.b.x := by
  have hb := budget_nn m
  let t := (10:ℝ)^20*(1+budget m)
  have ht : 0 < t := by unfold t; positivity
  have hr := Sieve.prime_split d.legal.prime.pos ht
  rw [← Real.log_le_log_iff (Real.exp_pos _) d.b.pos,Real.log_exp]
  have hs : ∑ l : Small c, radii c l ^ 2 ≤
      3+2*t+(4*Real.log c.p)/t := by
    rw [mul_div_assoc] at hr ⊢
    linarith only [d.radii_sum,hr]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 25*budget m)).trans ?_
  rw [mul_add]
  refine le_trans (add_le_add (b := Real.log d.b.x/2) (d := Real.log d.b.x/2) ?_ ?_) (by linarith)
  · unfold t
    unfold cost at ha
    nlinarith only [ha,hb,sq_nonneg (budget m)]
  rw [← mul_div_assoc,div_le_iff₀ ht]
  have hp : Real.log c.p ≤ 400*5760000000000*Real.log d.b.x := by
    linarith only [d.log_prime,d.log_eq]
  unfold t
  nlinarith only [mul_le_mul_of_nonneg_left hp hb,d.big,
    mul_nonneg hb (show 0 ≤ Real.log d.b.x by linarith [d.big])]

set_option maxHeartbeats 260000 in
lemma account_le {m : ℕ} (ha : cost m ≤ Real.log d.b.x) (hm : 0 < m)
    {u : Index c → ℂ} (hu : ∀ a, ‖u a‖ ≤ weights (radii c) a)
    (N : ℕ) :
    (∫ x, account powers u Many.part N m x ∂Osc.cube (Small c)) ≤
      (N:ℝ) * d.b.x :=
  (account_product (ι := Small c) (T := depth c) (c := u) (r := radii c) (fun i => d.radius_pos (Many.prime i))
    (fun i => d.radius_le (Many.prime i) (Many.upto i)) hm hu Many.part N).trans
    (mul_le_mul_of_nonneg_left (d.moment_cost ha) (Nat.cast_nonneg _))

end Room
end TriangleRv01.Low
