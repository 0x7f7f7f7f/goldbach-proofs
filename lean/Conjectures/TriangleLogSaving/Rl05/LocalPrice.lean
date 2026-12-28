import Conjectures.TriangleLogSaving.Rl05.LocalPriceCrop
import Conjectures.TriangleLogSaving.Rl05.LocalPriceActual
import Conjectures.TriangleLogSaving.Rl05.Gauss

noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
open scoped Classical ComplexConjugate

variable {K : ℕ} {S : Many.Spec K} {b : Base} {T l j : ℝ} {k : ℤ}

namespace LocalPrice

lemma model_mean (hs : Pointwise S b j) {R : Ruler b} (hg : Good R) (hr : Ruler.Stocks b)
    (c : ℝ) :
    |(∫ p, RL.pred R (localJet S b j c R.s p) ∂skyLaw K) -
      (-RL.fee R)*shape (energy S b j) 1| ≤ b.w (-235195) := by
  have hh : |(-RL.fee R)*(∫ x, W (S.bias b j x) ∂law K) -
      (-RL.fee R)*shape (energy S b j) 1| ≤ b.w (-258998) := by
    rw [← mul_sub,abs_mul,abs_neg,abs_of_pos hg.fee_pos]
    exact b.mul_le hg.fee_upper (gauss hs) (abs_nonneg _) (by decide)
  have hb := (abs_sub_le ..).trans (b.add_le (bill_mean hr hg S j) hh
    (k := -235196) (by decide) (by decide))
  exact (abs_sub_le ..).trans (b.add_le (local_bill R hs c) hb (by decide) (by decide))

lemma sample_price (hs : Pointwise S b k) {R : Ruler b} (hg : Good R) (hr : Ruler.Stocks b)
    (T : ℝ) :
    |(∫ p, sampleReal S T k R p ∂skyLaw K) -
      (-(bell (k/T)^2 * (RL.rate R * shape (energy S b k) 1)))| ≤ b.w (-176194) := by
  let F (n : ℤ) (p : X K × Trio) := RL.pred R (train S R k p n)
  let c (n : ℤ) := Ruler.frozen k T (R.point k n)
  have hi (n : ℤ) : Integrable (F n) (skyLaw K) :=
    localJet_int (pred_test R) S b k (R.point k n) R.s
  let m := (-RL.fee R)*shape (energy S b k) 1
  have he : -(bell (k/T)^2 * (RL.rate R * shape (energy S b k) 1)) =
      ∑ n ∈ R.nodes, c n * m := by
    unfold c Ruler.frozen Ruler.point RL.rate Ruler.grip m
    simp only [add_sub_cancel_left,← sum_mul,← mul_sum,mul_assoc,neg_mul,mul_neg,sum_neg_distrib]
  change |(∫ p, ∑ n ∈ R.nodes, c n*F n p ∂skyLaw K) - _| ≤ _
  rw [he,integral_finsetSum _ (fun n _ => (hi n).const_mul (c n)),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine b.sum_bound R.nodes_num (j := -235195) (fun n hn => ?_) (by decide)
  rw [integral_const_mul,← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ c n from Ruler.frozen_nn ..)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Ruler.frozen_le ..)).trans (model_mean hs hg hr _)

end LocalPrice

lemma local_price (h : Many.Hall S b T l) (hk : k ∈ indices T)
    (hs : Pointwise S b k) (R : Ruler b) (hg : Good R) (hr : Ruler.Stocks b) :
    |avgRow S T R.L k + bell (k/T)^2 * (RL.rate R * shape (energy S b k) 1)| ≤ b.w (-174000) := by
  rw [← sub_neg_eq_add]
  exact (abs_sub_le ..).trans (b.add_le (LocalPrice.real_price h hk hs R)
    (LocalPrice.sample_price hs hg hr T) (by decide) (by decide))

end Twist.RL
end
