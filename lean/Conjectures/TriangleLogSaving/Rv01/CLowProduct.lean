import Conjectures.TriangleLogSaving.Rv01.CLowLocal

noncomputable section
namespace TriangleRv01.Low
open Finset MeasureTheory
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T m : ℕ}

abbrev Digits (ι : Type) (T : ℕ) := ι → Fin (T+1)
def powers (a : Digits ι T) (i : ι) := (a i).val
def weights (r : ι → ℝ) (a : Digits ι T) := ∏ i, r i ^ (a i).val

lemma weights_nn {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (a : Digits ι T) :
    0 ≤ weights r a :=
  prod_nonneg fun i _ => pow_nonneg (hr i) _

lemma product_poly (T : ℕ) (r : ι → ℝ) (x : ι → ℝ) :
    poly powers (fun a : Digits ι T => (weights r a : ℂ)) x =
      ∏ i, localSum T (r i) (x i) := by
  unfold localSum poly
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [weights,wave,Complex.ofReal_prod,Complex.ofReal_pow,prod_mul_distrib,tone,powers]

lemma product_mean (m T : ℕ) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, r i ≤ 4/5) :
    (∫ x, ‖poly powers (fun a : Digits ι T => (weights r a : ℂ)) x‖^(m*2) ∂Osc.cube ι) ≤
      Real.exp (25 * budget m * ∑ i, (r i)^2) := by
  simp only [product_poly,norm_prod,← prod_pow]
  rw [Osc.cube,integral_fintype_prod_eq_prod
    (fun i (t : ℝ) => ‖localSum T (r i) t‖^(m*2)),Finset.mul_sum,Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) ?_
  intro i _
  refine (local_mean m T (hr i) (hu i)).trans ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

lemma account_product {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, r i ≤ 4/5)
    (hm : 0 < m) {c : Digits ι T → ℂ} (hc : ∀ a, ‖c a‖ ≤ weights r a)
    (n : Digits ι T → ℕ) (N : ℕ) :
    (∫ x, account powers c n N m x ∂Osc.cube ι) ≤
      (N:ℝ) * Real.exp (25 * budget m * ∑ i, (r i)^2) :=
  (account_int powers hc n N hm).trans
    (mul_le_mul_of_nonneg_left (product_mean m T hr hu) (Nat.cast_nonneg N))

lemma below_account {n : Digits ι T → ℕ} {N : ℕ} (hm : 0 < m)
    {c : Digits ι T → ℂ} {A : ℝ} (hA : 0 ≤ A) {x : ι → ℝ}
    (ha : account powers c n N m x ≤ A^(m*2)) (t : ℕ) (ht : t < 2^N) :
    ‖∑ a : Digits ι T, if n a < t then c a * wave (powers a) x else 0‖ ≤ (N:ℝ)*A := by
  simpa only [poly,before,ite_mul,zero_mul] using account_bound hA hm ha ht

end TriangleRv01.Low
