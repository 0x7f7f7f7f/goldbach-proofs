import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.WalkTail

open Finset Real

variable {Ω : Type*} [Fintype Ω]

def var (p x : Ω → ℝ) := ∑ i, p i * x i ^ 2

structure Step (p x : Ω → ℝ) (r : ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1
  center : ∑ i, p i * x i = 0
  small : ∀ i, |x i| ≤ r

theorem Step.mgf {p x : Ω → ℝ} {r t : ℝ} (h : Step p x r) (ht : |t| * r ≤ 1) :
    ∑ i, p i * exp (t * x i) ≤ exp (t ^ 2 * var p x) := by
  calc
    _ ≤ ∑ i, (p i + t * (p i * x i) + t^2 * (p i * x i ^ 2)) := by
        refine sum_le_sum (fun i _ => ?_)
        have hb : |t * x i| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (h.small i) (abs_nonneg t)).trans ht
        have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hb)
        have := mul_le_mul_of_nonneg_left he (h.pos i)
        linarith only [this]
    _ = t ^ 2 * var p x + 1 := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h.norm, h.center]
        unfold var
        ring
    _ ≤ _ := add_one_le_exp _

inductive Tree (Ω : Type*) where
  | leaf : Tree Ω
  | node (p x : Ω → ℝ) (child : Ω → Tree Ω) : Tree Ω

open Tree

inductive Valid (r : ℝ) : Tree Ω → ℝ → Prop where
  | leaf {V : ℝ} (hv : 0 ≤ V) : Valid r Tree.leaf V
  | node {p x : Ω → ℝ} {child : Ω → Tree Ω} {V : ℝ}
      (step : Step p x r) (hv : var p x ≤ V)
      (next : ∀ i, Valid r (child i) (V - var p x)) : Valid r (.node p x child) V

def hit (y : ℝ) : Tree Ω → ℝ → ℝ
  | .leaf, s => if y ≤ |s| then 1 else 0
  | .node p x next, s =>
      if y ≤ |s| then 1 else ∑ i, p i * hit y (next i) (s + x i)

def envelope (t y V s : ℝ) :=
  exp (t * (s-y) + t^2*V) + exp ((-t) * (s+y) + t^2*V)

lemma envelope_large {t y V s : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ V) (hb : y ≤ |s|) :
    1 ≤ envelope t y V s := by
  unfold envelope
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs] at hb
    have hi := mul_nonneg ht (sub_nonneg.mpr hb)
    have ha := Real.one_le_exp_iff.mpr (add_nonneg hi (mul_nonneg (sq_nonneg t) hv))
    exact le_add_of_le_of_nonneg ha (exp_pos _).le
  · rw [abs_of_nonpos hs] at hb
    have hi := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht)
      (show s+y ≤ 0 by linarith)
    have ha := Real.one_le_exp_iff.mpr (add_nonneg hi (mul_nonneg (sq_nonneg t) hv))
    exact le_add_of_nonneg_of_le (exp_pos _).le ha

lemma Step.compensate {p x : Ω → ℝ} {r t : ℝ} (h : Step p x r)
    (ht : |t| * r ≤ 1) (z V : ℝ) :
    ∑ i, p i * exp (z + t * x i + t^2 * (V - var p x)) ≤
       exp (z + t^2 * V) := by
  calc
    _ = exp (z + t^2*(V - var p x)) * ∑ i, p i * exp (t*x i) := by
        rw [mul_sum]
        refine sum_congr rfl (fun i _ => ?_)
        rw [add_right_comm z, exp_add (_ + _)]
        ring
    _ ≤ exp (z + t^2*(V - var p x)) * exp (t^2 * var p x) :=
        mul_le_mul_of_nonneg_left (h.mgf ht) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

lemma Step.envelope_le {p x : Ω → ℝ} {r t : ℝ} (h : Step p x r)
    (ht : |t| * r ≤ 1) (s V y : ℝ) :
    ∑ i, p i * envelope t y (V - var p x) (s + x i) ≤ envelope t y V s := by
  unfold envelope
  simp only [mul_add (p _), sum_add_distrib]
  apply add_le_add
  · simp_rw [show ∀ i, t * (s + x i - y) = t * (s - y) + t * x i from fun i => by ring]
    exact h.compensate ht _ _
  · have hn : |-t| * r ≤ 1 := by simpa using ht
    simp_rw [show ∀ i, -t * (s + x i + y) = -t * (s + y) + -t * x i from fun i => by ring]
    simpa only [neg_sq] using h.compensate hn ((-t)*(s+y)) V

theorem Valid.hit_le {w : Tree Ω} {r V t : ℝ} (h : Valid r w V)
    (ht : 0 ≤ t) (ht' : t*r ≤ 1) (y s : ℝ) :
    hit y w s ≤ envelope t y V s := by
  induction h generalizing s with
  | leaf hv =>
    rw [hit]
    split
    · exact envelope_large ht hv ‹_›
    · exact add_nonneg (exp_pos _).le (exp_pos _).le
  | @node p x next V step hv _ ih =>
    rw [hit]
    have hv' : 0 ≤ V :=
      (sum_nonneg (s:=univ) (fun i _ => mul_nonneg (step.pos i) (sq_nonneg (x i)))).trans hv
    split
    · exact envelope_large ht hv' ‹_›
    · have hh : |t| * r ≤ 1 := by rwa [abs_of_nonneg ht]
      exact (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih i _) (step.pos i))).trans
          (step.envelope_le hh s V y)

theorem maximal {w : Tree Ω} {r V y : ℝ} (h : Valid r w V)
    (hr : 0 < r) (hV : 0 ≤ V) (hy : 0 < y) :
    hit y w 0 ≤ 2 * exp (-(y^2) / (4 * (V+r*y))) := by
  let t := y / (2 * (V+r*y))
  have HD : 0 < V+r*y := by positivity
  have ht : 0 < t := by unfold t; positivity
  have htr : t*r ≤ 1 := by
    unfold t
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have he : -(t*y) + t^2*V ≤ -(y^2) / (4 * (V+r*y)) := by
    have htD : t * (2 * (V+r*y)) = y := div_mul_cancel₀ _ (by positivity)
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (-(t*y) + t^2*(V+r*y)) * (4 * (V+r*y)) :=
        mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (mul_pos hr hy).le) (sq_nonneg t))) (by positivity)
      _ = (t * (2 * (V+r*y)))^2 - 2*y*(t * (2 * (V+r*y))) := by ring
      _ = _ := by rw [htD]; ring
  refine (h.hit_le ht.le htr y 0).trans ?_
  unfold envelope
  rw [zero_sub, mul_neg, zero_add, neg_mul, ← two_mul]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by norm_num)

end SampleCompression.WalkTail
end
