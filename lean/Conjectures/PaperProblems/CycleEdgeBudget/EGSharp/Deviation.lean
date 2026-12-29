import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Law

namespace CyclePartitionProof

/-!
# Bounded weighted sums under a product law

A single signed exponential moment estimate works for the upper and
lower events, including when only a one-sided bound on the mean is known.
-/

open Finset Real

namespace EGSharp.Law

noncomputable section

variable {C V : Type*} [Fintype C] [Fintype V] [DecidableEq C]
    (d : Law C) (c : C) {t K : ℝ}

def value (w : V → ℝ) (f : V → C) := ∑ v, if f v = c then w v else 0

def bucket (f : V → C) : Finset V := univ.filter fun v => f v = c

theorem row {x : ℝ} (hK : 0 < K) (ht : |t| ≤ 1) (hx : 0 ≤ x) (h : x ≤ K) :
    (∑ a, d.wt a * Real.exp (t * (if a = c then x else 0) / K)) ≤
      Real.exp ((t + t^2) * d.wt c * x / K) := by
  have heq (a) : d.wt a * Real.exp (t * (if a = c then x else 0) / K) =
      d.wt a + if a = c then d.wt c * (Real.exp (t*x/K) - 1) else 0 := by
    by_cases he : a = c
    · subst a
      simp
      ring
    · simp [he]
  have hi : |t*x/K| ≤ 1 := by
    rw [abs_div,abs_mul,abs_of_nonneg hx,abs_of_pos hK]
    exact (div_le_one hK).mpr ((mul_le_of_le_one_left hx ht).trans h)
  have hu : Real.exp (t*x/K) - 1 ≤ (t + t^2)*x/K := by
    have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hi)).2
    have h2 : (t*x/K)^2 ≤ t^2*x/K := by
      field_simp
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) hx) (sub_nonneg.mpr h)]
    rw [add_mul,add_div]
    linarith
  simp only [heq,sum_add_distrib,d.total,sum_ite_eq',mem_univ,ite_true]
  have hval := mul_le_mul_of_nonneg_left hu (d.nonneg c)
  apply le_trans _ (Real.add_one_le_exp _)
  simp only [div_eq_mul_inv] at hval ⊢
  linarith only [hval]

variable [DecidableEq V]

theorem moment (w : V → ℝ) (hK : 0 < K) (ht : |t| ≤ 1)
    (hw : ∀ v, 0 ≤ w v ∧ w v ≤ K) :
    ∑ f : V → C, d.mass f * Real.exp (t * value c w f / K) ≤
      Real.exp ((t+t^2)*d.wt c * (∑ v, w v) / K) := by
  let g (v : V) (a : C) := d.wt a * Real.exp (t * (if a = c then w v else 0) / K)
  have product (f : V → C) :
      d.mass f * Real.exp (t * value c w f / K) = ∏ v, g v (f v) := by
    unfold g mass value
    rw [prod_mul_distrib,← Real.exp_sum,Finset.mul_sum,Finset.sum_div]
  simp_rw [product]
  rw [← Fintype.prod_sum g,Finset.mul_sum,Finset.sum_div,Real.exp_sum]
  refine prod_le_prod₀ (fun v _ => sum_nonneg fun a _ =>
    mul_nonneg (d.nonneg _) (Real.exp_pos _).le) ?_
  exact fun v _ => row d c hK ht (hw v).1 (hw v).2

theorem deviation (w : V → ℝ) (hK : 0 < K) (ht : |t| ≤ 1)
    (hw : ∀ v, 0 ≤ w v ∧ w v ≤ K)
    (P : (V → C) → Prop) {B : ℝ} (event : ∀ f, P f → B ≤ t * value c w f) :
    d.prob P ≤ Real.exp (((t+t^2)*d.wt c*(∑ v, w v)-B)/K) := by
  classical
  rw [sub_div,Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (moment d c w hK ht hw)
  unfold prob
  rw [sum_mul]
  refine sum_le_sum fun f _ => ?_
  by_cases h : P f
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (event _ h) hK.le)) (d.positive f)
  · rw [ite_eq_right h,zero_mul]
    exact mul_nonneg (d.positive f) (Real.exp_pos _).le

theorem count_deviation (S : Finset V) (ht : |t| ≤ 1)
    (P : (V → C) → Prop) {B : ℝ}
    (event : ∀ f, P f → B ≤ t * ((S ∩ bucket c f).card : ℝ)) :
    d.prob P ≤ Real.exp ((t+t^2)*d.wt c*S.card-B) := by
  let w (v : V) : ℝ := if v ∈ S then 1 else 0
  have bounds (v) : 0 ≤ w v ∧ w v ≤ 1 := by unfold w; split <;> norm_num
  have value_eq (f) : value c w f = ((S ∩ bucket c f).card : ℝ) := by
    rw [value,← sum_filter]
    change ∑ v ∈ bucket c f, w v = _
    unfold w
    rw [← sum_filter,show (bucket c f).filter (· ∈ S) = S ∩ bucket c f from
      by ext; simp [and_comm]]
    simp
  have sum_eq : ∑ v, w v = (S.card : ℝ) := by
    unfold w
    rw [← sum_filter]
    simp
  simpa only [sum_eq,div_one] using deviation d c w zero_lt_one ht bounds P
    (B := B) (fun f h => by rw [value_eq]; exact event f h)

end
end EGSharp.Law

end CyclePartitionProof
