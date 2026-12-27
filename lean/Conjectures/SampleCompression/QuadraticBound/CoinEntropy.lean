import Conjectures.SampleCompression.QuadraticBound.SegmentBudget

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.CoinEntropy

open Finset Real SampleCompression.Potential SampleCompression.Prices
  SampleCompression.Prefix SampleCompression.SegmentBudget

variable {A H : Type*} {n : ℕ} {M : ℝ}

lemma log_lower {x : ℝ} (hx : |x| ≤ 1/2) :
    x - 2*x^2 ≤ log (1+x) := by
  have hp := Drift.mul_pos_of_bound hx
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have he : x - 2*x^2 ≤ 1 - (1+x)⁻¹ := by
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ hp]
    nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (abs_le.mp hx).1)]
  linarith

def bet (M m z : ℝ) := (m / (4*M^2)) * z

lemma bet_small (hp : 0 < M) {m z : ℝ} (hm : |m| ≤ M) (hz : |z| ≤ M) :
    |bet M m z| ≤ 1/2 := by
  have he : bet M m z = m*z/(4*M^2) := by unfold bet; ring
  rw [he,abs_div,abs_of_pos (show 0 < 4*M^2 by positivity),abs_mul,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul hm hz (abs_nonneg _) hp.le,sq_nonneg M]

lemma bet_payoff (hp : 0 < M) {m z : ℝ} (hm : |m| ≤ M) (hz : |z| ≤ M) :
    2*m*z - m^2 ≤ 8*M^2 * log (1 + bet M m z) := by
  have hb := log_lower (bet_small hp hm hz)
  have hz2 := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs] at hz2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  unfold bet
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hz2 (sq_nonneg m)]

section Finite
variable [Fintype A]

def avg (q : Law A) (z : A → ℝ) := ∑ a, q.prob a * z a

lemma avg_abs (q : Law A) {z : A → ℝ} (hz : ∀ a, |z a| ≤ M) :
    |avg q z| ≤ M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, q.prob a * M := sum_le_sum fun a _ => by
      rw [abs_mul,abs_of_nonneg (q.nonneg a)]
      exact mul_le_mul_of_nonneg_left (hz a) (q.nonneg a)
    _ = _ := by rw [← sum_mul,q.total,one_mul]

lemma mean_payoff (q : Law A) (hp : 0 < M) {z : A → ℝ} (hz : ∀ a, |z a| ≤ M) :
    (avg q z)^2 ≤ 8*M^2 * ∑ a, q.prob a * log (1 + bet M (avg q z) (z a)) := by
  have he : (avg q z)^2 = ∑ a, q.prob a * (2 * avg q z * z a - (avg q z)^2) := by
    simp only [mul_sub,sum_sub_distrib]
    have hl : ∑ a, q.prob a * (2 * avg q z * z a) = 2 * avg q z * avg q z := by
      nth_rw 3 [avg]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hl,← sum_mul,q.total]
    ring
  rw [he,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm (8*M^2)]
  exact mul_le_mul_of_nonneg_left (bet_payoff hp (avg_abs q hz) (hz a)) (q.nonneg a)

lemma variational (q : Law A) {R W : A → ℝ} (hr : ∀ a, 0 < R a)
    (hw : ∀ a, 0 < W a) (ht : ∑ a, R a * W a = 1) :
    ∑ a, q.prob a * log (W a) ≤ kl q.prob R := by
  have hc := kl_lower q.nonneg (r := fun a => R a * W a)
    (fun a => (mul_pos (hr a) (hw a)).le) (fun a _ => mul_pos (hr a) (hw a))
  have he : kl q.prob (fun a => R a * W a) = kl q.prob R - ∑ a, q.prob a * log (W a) := by
    rw [kl,kl,← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [log_mul (hr a).ne' (hw a).ne']
    ring
  rw [he,mass,mass,q.total,ht] at hc
  linarith

lemma entropy_of_ratio (q : Law A) {R : A → ℝ} (hr : ∀ a, 0 < R a) {B : ℝ}
    (hle : ∀ a, q.prob a ≤ exp B * R a) : kl q.prob R ≤ B := by
  calc
    _ ≤ ∑ a, q.prob a * B := by
      refine sum_le_sum fun a _ => ?_
      rcases (q.nonneg a).eq_or_lt with he | hp
      · simp [← he]
      have ht := log_le_log hp (hle a)
      rw [log_mul (exp_pos _).ne' (hr a).ne',log_exp] at ht
      exact mul_le_mul_of_nonneg_left (by linarith only [ht]) hp.le
    _ = _ := by rw [← sum_mul,q.total,one_mul]

theorem squared_mean (q : Law A) {R : A → ℝ} (hr : ∀ a, 0 < R a)
    (hp : 0 < M) {z : Fin n → A → ℝ} (hz : ∀ i a, |z i a| ≤ M)
    (ht : ∀ t : Fin n → ℝ, (∑ a, R a * ∏ i, (1 + t i * z i a)) = 1) :
    ∑ i, (avg q (z i))^2 ≤ 8*M^2 * kl q.prob R := by
  let W (a : A) := ∏ i, (1 + bet M (avg q (z i)) (z i a))
  have hpos (a : A) (i : Fin n) : 0 < 1 + bet M (avg q (z i)) (z i a) :=
    Drift.mul_pos_of_bound (bet_small hp (avg_abs q (hz i)) (hz i a))
  have hw (a : A) : 0 < W a := prod_pos (fun i _ => hpos a i)
  have he : ∑ a, R a * W a = 1 := ht (fun i => avg q (z i) / (4*M^2))
  have ht' := variational q hr hw he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 8*M^2))
  have hl (a : A) : log (W a) = ∑ i, log (1 + bet M (avg q (z i)) (z i a)) :=
    log_prod (fun i _ => (hpos a i).ne')
  simp only [hl,mul_sum]
  rw [sum_comm (f := fun a i => 8*M^2 * (q.prob a * log (1 + bet M (avg q (z i)) (z i a))))]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact mean_payoff q hp (hz i)

end Finite

lemma all_factors (P : Law (Mask n)) (a r w t : Fin n → ℝ)
    (hc : ∀ i d, 0 < coins P a r i d ∧ coins P a r i d < 1) (d : Mask n) :
    weight (coins P a r) d *
      (∏ i, (1 + t i * score (initial P i d) (a i) (r i) (w i) (d i))) =
      weight (coins P a (fun i => r i + t i * w i)) d := by
  rw [weight,weight,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (shift_factor (hc i d) (w i) (t i) (d i)).symm

variable [Fintype H] {J : Type*} {g : Base n} {C : ℝ} {s : Drift.State H (Mask n)}
  (F : Frame g J C s) (K : Kernel (Mask n) H)

def refAt (x : Mask n × H) := reference g.P K g.a F.r x.1 x.2

lemma valid (i : Fin n) (d : Mask n) : 0 < coins g.P g.a F.r i d ∧ coins g.P g.a F.r i d < 1 :=
  (g.local_valid F.close i d).valid

lemma positive (hk : ∀ d h, 0 < (K d).prob h) (x : Mask n × H) : 0 < refAt F K x :=
  mul_pos (weight_pos (valid F) x.1) (hk x.1 x.2)

theorem score_normalizes (t : Fin n → ℝ) :
    (∑ x, refAt F K x * ∏ i, (1 + t i * (F.step i).z x)) = 1 := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (reference_normalized g.P K g.a (fun i => F.r i + t i * F.w i))
  refine sum_congr rfl fun d _ => sum_congr rfl fun h _ => ?_
  rw [refAt,reference,reference,mul_right_comm,← all_factors _ _ _ _ _ (valid F)]
  rfl

theorem score_bound (hk : ∀ d h, 0 < (K d).prob h) (q : Law (Mask n × H)) (hp : 0 < M)
    (hz : ∀ i x, |(F.step i).z x| ≤ M) :
    ∑ i, (avg q (F.step i).z)^2 ≤ 8*M^2 * kl q.prob (refAt F K) :=
  squared_mean q (positive F K hk) hp hz (score_normalizes F K)

open LeafMove

structure Guarded [DecidableEq J] (F : Frame g J C s) (K : Kernel (Mask n) H) (b : ℝ) : Prop where
  positive : ∀ d h, 0 < (K d).prob h
  lower : ∀ j, F.active j = true → 0 < push (atoms s) F.f j →
    exp (-b) ≤ push (atoms s) F.f j
  upper : ∀ x, F.active (F.f x) = true → atoms s x ≤ 2 * refAt F K x

theorem leaf_mean [DecidableEq J] {b : ℝ} (hb : 0 ≤ b) (guards : Guarded F K b) (hp : 0 < M)
    (hz : ∀ i x, |(F.step i).z x| ≤ M) {j : J} (hj : F.active j = true) :
    ∑ i, (mean (atoms s) F.f (F.step i).z j)^2 ≤ 8*M^2 * (b + log 2) := by
  have hc := cut_nonneg (atoms_nonneg s) F.f j
  rcases (mass_nonneg hc).eq_or_lt with he | hm
  · simp only [mean,normLaw,← he,div_zero,zero_mul,sum_const_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow]
    exact mul_nonneg (by positivity) (add_nonneg hb (log_nonneg (by norm_num)))
  let q := normalized _ hc hm
  have hq (x : Mask n × H) : q.prob x ≤ exp (b + log 2) * refAt F K x := by
    rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    change cut (atoms s) F.f j x / _ ≤ _
    rw [div_le_iff₀ hm]
    have hr := positive F K guards.positive x
    have he : cut (atoms s) F.f j x ≤ 2 * refAt F K x := by
      unfold cut
      split
      · next hx => exact guards.upper x (hx.symm ▸ hj)
      · positivity
    refine he.trans ?_
    have hl := mul_le_mul_of_nonneg_left (guards.lower j hj hm)
      (mul_nonneg (mul_pos (exp_pos b) (by norm_num : (0:ℝ)<2)).le hr.le)
    change _ ≤ _ * push (atoms s) F.f j
    refine le_trans (le_of_eq ?_) hl
    rw [exp_neg]
    have h := exp_pos b
    field_simp
  have ht := entropy_of_ratio q (positive F K guards.positive) hq
  exact (score_bound F K guards.positive q hp hz).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))

end SampleCompression.CoinEntropy
