import Conjectures.TriangleLogSaving.Rl05.RealReaderLocal
import Conjectures.TriangleLogSaving.Rl05.RealReaderTotal

noncomputable section
namespace Twist.RL

open Osc Many MeasureTheory Finset Filter
open PrimeRows (X)
open scoped Classical ComplexConjugate

variable {K : ℕ} {S : Many.Spec K} {b : Base} {T l L : ℝ} {j k : ℤ}

def realRoster (S : Many.Spec K) (j : ℤ) (x : X K) :=
  (roster S j 1 x).filter fun z => z.im = 0

lemma realRoster_mass (h : Many.Bench S b j) (x : X K) :
    ∑ z ∈ realRoster S j x, (mult S x z:ℝ) ≤ wall S j x :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => Nat.cast_nonneg _)).trans (roster_mass h x)

lemma real_read (h : Many.Bench S b j) (x : X K) (ht : 1 ≤ T) (hl : 2 ≤ l) :
    waveAt S T l j x = ∑ z ∈ realRoster S j x, (mult S x z:ℂ) * piece j T l z := by
  have hs := (onlyReal_support _).trans ((weigh_piece j ht hl).support.trans Set.inter_subset_left)
  refine (roster_read h x 1 (by norm_num) hs).trans ?_
  rw [realRoster,sum_filter]
  exact sum_congr rfl fun z _ => by simp [onlyReal,mul_ite]

lemma real_expand (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (p : Pulse b L) (x : X K) :
    localPairAt S T L j k x =
      ∑ z ∈ realRoster S j x, ∑ y ∈ realRoster S k x, entry S x T L j k z y := by
  let f (z y : ℂ) (v : ℝ) := ((mult S x z:ℂ)*piece j T (L*v) z) *
    conj ((mult S x y:ℂ)*piece k T (L*v) y)
  have hc (z y) : Continuous (f z y) :=
    (continuous_const.mul (piece_ct j T L z)).mul
      (continuous_star.comp (continuous_const.mul (piece_ct k T L y)))
  let s := realRoster S j x
  let t := realRoster S k x
  apply Eq.trans (b := sample (fun v => ∑ z ∈ s, ∑ y ∈ t, f z y v))
  · refine sample_same fun v hv => ?_
    rw [real_read (h.bench hj) x h.large (p.high hv),real_read (h.bench hk) x h.large
      (p.high hv),map_sum,sum_mul]
    exact sum_congr rfl fun z _ => mul_sum ..
  rw [sample_sum s (fun z v => ∑ y ∈ t, f z y v)
    (fun z _ => (continuous_finsetSum _ fun y _ => hc z y).continuousOn)]
  refine sum_congr rfl fun z _ => ?_
  rw [sample_sum t (f z) fun y _ => (hc z y).continuousOn]
  exact sum_congr rfl fun y _ => sample_entry ..

lemma real_apart (R : Ruler b) {z y : ℂ} (hz : z ∈ tile j 1) (hy : y ∈ tile k 1)
    (hx : z.im = 0) (ht : y.im = 0) (hd : 4 ≤ distAt j k) :
    ‖kernel R.L z y‖ ≤ b.w (-11999999) := by
  have hs : distAt j k ≤ 1 + |z.re-y.re| + 1 := by
    rw [distAt,abs_le]
    constructor <;> linarith [abs_le.mp hz.1,abs_le.mp hy.1,
      le_abs_self (z.re-y.re),neg_le_abs (z.re-y.re)]
  have he := R.decay.real (R.L*(z.re-y.re))
  have hl : b.w 60000 ≤ |R.L*(z.re-y.re)| := by
    rw [abs_mul,abs_of_pos R.Lp,← R.rate]
    exact le_mul_of_one_le_right R.Lp.le (by linarith)
  have hi := pow_le_pow_left₀ (b.nn _) hl 200
  rw [b.pow] at hi
  have hu : sky 0 0 (R.L*(z.re-y.re)) = fun v => cis (R.L*(z.re-y.re)*v) :=
    funext (sky_plain _)
  rw [kernel,hx,ht,mul_zero,hu]
  exact Ruler.waive b ((mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans he) (by decide)

lemma real_entry (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (R : Ruler b) (x : X K) (hd : 4 ≤ distAt j k) {z y : ℂ}
    (hz : z ∈ realRoster S j x) (hy : y ∈ realRoster S k x) :
    ‖entry S x T R.L j k z y‖ ≤ (mult S x z:ℝ)*(mult S x y:ℝ)*b.w (-11999999) := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hy
  have he := real_apart R ((roster_mem (h.bench hj) x (by norm_num)).mp h₁).1
    ((roster_mem (h.bench hk) x (by norm_num)).mp h₃).1 h₂ h₄ hd
  simp only [entry,norm_mul,Complex.norm_natCast,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (mul_le_of_le_one_left (by positivity) (side_le ..)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (side_le ..)).trans he)

lemma real_tail (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (R : Ruler b) (x : X K) (hd : 4 ≤ distAt j k) :
    ‖localPairAt S T R.L j k x‖ ≤ wall S j x * wall S k x * b.w (-11999999) := by
  rw [real_expand h hj hk R.pulse x]
  have hm : ‖∑ z ∈ realRoster S j x, ∑ y ∈ realRoster S k x, entry S x T R.L j k z y‖ ≤
      ∑ z ∈ realRoster S j x, ∑ y ∈ realRoster S k x,
        (mult S x z:ℝ)*(mult S x y:ℝ)*b.w (-11999999) := by
    apply (norm_sum_le ..).trans
    refine sum_le_sum fun z hz => (norm_sum_le ..).trans (sum_le_sum fun y hy => ?_)
    exact real_entry h hj hk R x hd hz hy
  apply hm.trans
  simp_rw [← sum_mul,← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (realRoster_mass (h.bench hj) x) (realRoster_mass (h.bench hk) x)
      (sum_nonneg fun _ _ => Nat.cast_nonneg _) (norm_nonneg _)) (b.nn _)

lemma real_far (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (R : Ruler b) (hd : 4 ≤ distAt j k) : ‖meanPairAt S T R.L j k‖ ≤ b.w (-11999995) := by
  rw [(pair_average h hj hk R.pulse).1,ev]
  have hw := wall_price h hj hk
  apply (norm_integral_le_of_norm_le (hw.int.mul_const (b.w (-11999999)))
    (Eventually.of_forall fun x => real_tail h hj hk R x hd)).trans
  rw [integral_mul_const]
  exact b.mul_le ((le_abs_self _).trans hw.mean) le_rfl (b.nn _) (by decide)

lemma near_decomposition (h : Many.Hall S b T l) (hj : j ∈ indices T) (R : Ruler b) :
    |avgRow S T R.L j - ((∑ k ∈ neighbors T j, (meanPairAt S T R.L j k).re) -
      (meanDiagAt S T R.L j).re)| ≤ b.w (-5000000) := by
  let s := (indices T).filter fun k => ¬ distAt j k < 4
  have hc : (s.card:ℝ) ≤ b.w 2400002 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans h.count
  have ht : ‖∑ k ∈ s, meanPairAt S T R.L j k‖ ≤ b.w (-5000000) :=
    b.sum_norm hc (fun k hk => real_far h hj (mem_filter.mp hk).1 R
      (le_of_not_gt (mem_filter.mp hk).2)) (by decide)
  have he : (∑ k ∈ neighbors T j, meanPairAt S T R.L j k) +
      (∑ k ∈ s, meanPairAt S T R.L j k) = ∑ k ∈ indices T, meanPairAt S T R.L j k :=
    sum_filter_add_sum_filter_not ..
  rw [avgRow_eq h hj R.pulse,← he,Complex.sub_re,Complex.add_re,
    Complex.re_sum (neighbors T j),sub_sub_sub_cancel_right,add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans ht

lemma act_mean (h : Many.Hall S b T l) (hk : k ∈ indices T) (R : Ruler b) :
    |avgRow S T R.L k - ∫ x, act R k T (tickets S k x) ∂law K| ≤ b.w (-5000000) := by
  rw [act_average h hk R]
  exact near_decomposition h hk R

end Twist.RL
end
