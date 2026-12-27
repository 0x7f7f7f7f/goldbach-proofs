import Conjectures.SampleCompression.QuadraticBound.WalkTail
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.History
open Real Finset WalkTail

variable {I J X : Type*} [Fintype I] [Fintype J]
variable {p : I → ℝ} {D : I → X → ℝ} {v : I → ℝ} {t : ℝ}

structure Bound (p : I → ℝ) (D : I → X → ℝ) (v : I → ℝ) (t : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  prob : ∑ i, p i = 1
  mgf : ∀ x, ∑ i, p i * exp (t * D i x - t^2 * v i) ≤ 1

theorem initial (X : Type*) (t : ℝ) :
    Bound (fun _ : Unit => 1) (fun _ (_ : X) => (0 : ℝ)) (fun _ => 0) t := by
  constructor <;> simp

theorem Bound.refine (h : Bound p D v t)
    (q : I → J → ℝ) (z : I → J → X → ℝ) (u : I → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hn : ∀ i, ∑ j, q i j = 1)
    (hz : ∀ i x, ∑ j, q i j * z i j x = 0)
    (hs : ∀ i j x, |t * z i j x| ≤ 1)
    (hv : ∀ i x, var (q i) (fun j => z i j x) ≤ u i) :
    Bound (fun a : I × J => p a.1 * q a.1 a.2)
      (fun a x => D a.1 x + z a.1 a.2 x) (fun a => v a.1 + u a.1) t := by
  refine ⟨fun a => mul_nonneg (h.nonneg a.1) (hq _ _), ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, hn, mul_one]
    exact h.prob
  intro x
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (h.mgf x)
  refine sum_le_sum (fun i _ => ?_)
  simp_rw [mul_assoc (p i), ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg i)
  by_cases ht : t = 0
  · simp [ht, hn]
  have step : Step (q i) (fun j => z i j x) (1/|t|) := by
    refine ⟨hq i, hn i, hz i x, fun j => ?_⟩
    rw [le_div_iff₀ (abs_pos.mpr ht), mul_comm, ← abs_mul]
    exact hs i j x
  have hc := step.compensate (t := t)
    (by rw [mul_one_div, div_self (abs_ne_zero.mpr ht)]) (t * D i x) (-v i)
  rw [mul_neg, ← sub_eq_add_neg] at hc
  refine le_trans ?_ hc
  refine sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) (hq i j))
  linarith only [mul_le_mul_of_nonneg_left (hv i x) (sq_nonneg t)]

lemma tangent (a y : ℝ) : exp a * (1 + (y-a)) ≤ exp y := by
  rw [add_comm 1]
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp (y-a)) (exp_pos a).le).trans ?_
  rw [← exp_add, add_sub_cancel]

structure Projection (p : I → ℝ) (D : I → X → ℝ) (v : I → ℝ)
    (signal : I → J) (q : J → ℝ) (E : J → X → ℝ) (u : J → ℝ) : Prop where
  push : ∀ f : J → ℝ, ∑ i, p i * f (signal i) = ∑ j, q j * f j
  mean : ∀ (f : J → ℝ) (x : X),
    ∑ i, p i * f (signal i) * (D i x - E (signal i) x) = 0
  elapsed : ∀ i, v i = u (signal i)

theorem Bound.project (h : Bound p D v t)
    {signal : I → J} {q : J → ℝ} {E : J → X → ℝ} {u : J → ℝ}
    (pr : Projection p D v signal q E u) : Bound q E u t := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have he := pr.push (fun k => if k = j then 1 else 0)
    have hh : 0 ≤ ∑ i, p i * (if signal i = j then 1 else 0) := by
      exact sum_nonneg (fun i _ => mul_nonneg (h.nonneg i) (by split <;> norm_num))
    rw [he] at hh
    simpa using hh
  · simpa [h.prob] using (pr.push (fun _ => 1)).symm
  intro x
  let f (j : J) := exp (t * E j x - t^2 * u j)
  change ∑ j, q j * f j ≤ 1
  rw [← pr.push f]
  calc
    _ = ∑ i, (p i * f (signal i) +
           t * (p i * f (signal i) * (D i x - E (signal i) x))) := by
        rw [sum_add_distrib, ← mul_sum, pr.mean f x, mul_zero, add_zero]
    _ ≤ ∑ i, p i * exp (t * D i x - t ^ 2 * v i) := by
        refine sum_le_sum (fun i _ => ?_)
        have ht := mul_le_mul_of_nonneg_left
          (tangent (t * E (signal i) x - t^2 * u (signal i))
            (t * D i x - t^2 * v i)) (h.nonneg i)
        unfold f
        rw [pr.elapsed i] at ht ⊢
        linarith only [ht]
    _ ≤ 1 := h.mgf x

theorem Bound.atom (h : Bound p D v t) {δ V : ℝ} (ht : 0 ≤ t)
    {i : I} (hv : v i ≤ V) {x : X} (hx : δ ≤ D i x) :
    p i ≤ exp (t^2 * V - t*δ) := by
  have he : p i * exp (t * D i x - t^2 * v i) ≤ 1 :=
    (single_le_sum (f := fun j => p j * exp (t * D j x - t^2 * v j))
      (fun j _ => mul_nonneg (h.nonneg j) (exp_pos _).le) (mem_univ i)).trans (h.mgf x)
  have hp := exp_pos (t * D i x - t^2 * v i)
  apply (le_of_mul_le_mul_right _ hp)
  rw [← exp_add]
  exact he.trans (one_le_exp_iff.mpr (by
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg t),
      mul_le_mul_of_nonneg_left hx ht]))

theorem Bound.select (h : Bound p D v t)
    {δ : ℝ} (valid : I → Prop) (U fail cost : I → ℝ) {target M : ℝ}
    (hm : target ≤ M) (hu : ∀ i, U i ≤ M)
    (hf : ∀ i, 0 ≤ fail i) (hbad : ∀ i, ¬valid i → p i ≤ fail i)
    (hc : ∀ i, 0 ≤ cost i)
    (hcovers : ∀ i x, δ < D i x → p i ≤ cost i)
    (hgap : target + (M - target) * (∑ i, (fail i + cost i)) <
        ∑ i, p i * U i) :
    ∃ i, 0 < p i ∧ valid i ∧ target < U i ∧ ∀ x, D i x ≤ δ := by
  by_contra hex
  have hmt : 0 ≤ M - target := sub_nonneg.mpr hm
  suffices ∑ i, p i * U i ≤ ∑ i, (p i * target +
      (M - target) * (fail i + cost i)) by
    rw [sum_add_distrib, ← sum_mul, h.prob, one_mul, ← mul_sum] at this
    exact not_lt.mpr this hgap
  refine sum_le_sum (fun i _ => ?_)
  by_cases hi : p i ≤ fail i + cost i
  · linarith only [mul_le_mul_of_nonneg_left hi hmt,
      mul_le_mul_of_nonneg_left (hu i) (h.nonneg i)]
  have hp : 0 < p i := (add_nonneg (hf i) (hc i)).trans_lt (not_le.mp hi)
  have hv : valid i := by
    by_contra hn
    exact hi ((hbad i hn).trans (le_add_of_nonneg_right (hc i)))
  have hd : ∀ x, D i x ≤ δ := by
    intro x
    by_contra hn
    exact hi ((hcovers i x (not_le.mp hn)).trans (le_add_of_nonneg_left (hf i)))
  have hl : U i ≤ target := le_of_not_gt (fun hgt => hex ⟨i,hp,hv,hgt,hd⟩)
  exact (mul_le_mul_of_nonneg_left hl hp.le).trans
    (le_add_of_nonneg_right (mul_nonneg hmt (add_nonneg (hf i) (hc i))))

theorem Bound.uniform (h : Bound p D v t)
    {δ V : ℝ} (ht : 0 ≤ t) (hv : ∀ i, v i ≤ V)
    (valid : I → Prop) (U fail : I → ℝ) {target M : ℝ}
    (hm : target ≤ M) (hu : ∀ i, U i ≤ M)
    (hf : ∀ i, 0 ≤ fail i) (hbad : ∀ i, ¬valid i → p i ≤ fail i)
    (hgap : target + (M - target) *
      ((∑ i, fail i) + Fintype.card I * exp (t^2 * V - t*δ)) <
        ∑ i, p i * U i) :
    ∃ i, 0 < p i ∧ valid i ∧ target < U i ∧ ∀ x, D i x ≤ δ := by
  apply h.select valid U fail (fun _ => exp (t^2 * V - t*δ)) hm hu hf hbad
    (fun _ => (exp_pos _).le) (fun i _ hx => h.atom ht (hv i) hx.le)
  simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] using hgap

theorem Bound.information (h : Bound p D v t)
    {δ V : ℝ} (ht : 0 ≤ t) (hv : ∀ i, v i ≤ V)
    (hr : 0 < t*δ - t^2 * V)
    (valid : I → Prop) (U fail : I → ℝ) {target M : ℝ}
    (hm : target ≤ M) (hu : ∀ i, U i ≤ M)
    (hf : ∀ i, 0 ≤ fail i) (hbad : ∀ i, ¬valid i → p i ≤ fail i)
    (hgap : target + (M - target) *
      ((∑ i, fail i) + (∑ i, p i * (-log (p i))) / (t*δ - t^2 * V)) <
        ∑ i, p i * U i) :
    ∃ i, 0 < p i ∧ valid i ∧ target < U i ∧ ∀ x, D i x ≤ δ := by
  apply h.select valid U fail (fun i => p i * (-log (p i)) / (t*δ - t^2 * V)) hm hu hf hbad
  · intro i
    have hh : p i ≤ 1 := (single_le_sum (fun i _ => h.nonneg i)
      (mem_univ i)).trans h.prob.le
    exact div_nonneg (mul_nonneg (h.nonneg i)
      (neg_nonneg.mpr (log_nonpos (h.nonneg i) hh))) hr.le
  · intro i x hx
    rcases (h.nonneg i).eq_or_lt with he | hp
    · simp [← he]
    have hi := log_le_log hp (h.atom ht (hv i) hx.le)
    rw [log_exp] at hi
    exact (le_div_iff₀ hr).mpr (mul_le_mul_of_nonneg_left (by linarith only [hi]) hp.le)
  · simp_rw [sum_add_distrib, div_eq_mul_inv, ← sum_mul]
    simpa only [div_eq_mul_inv] using hgap

end SampleCompression.History
end
