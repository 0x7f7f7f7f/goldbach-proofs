import Conjectures.TriangleLogSaving.Rl05.RealWindowEdge
import Conjectures.TriangleLogSaving.Rl05.Lift
import Conjectures.TriangleLogSaving.Rl05.Outside

/- Use the unconditional frequency bound only on the exceptional bands.
On their complement compare directly to the strictly screened observation. -/
noncomputable section
namespace Twist.RL

open Osc Many Finset MeasureTheory
open PrimeRows (X)
open scoped Classical

variable {K : ℕ} (A : Arena K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G)
variable {v : ℝ} {i : ℕ} {g : Many.Grid K} {d : Tune}

lemma at_bound (hc : Chamber g A.b) (hq : g.Q = 2 ∨ g.Q = 3) (hi : i < K)
    (hd : d = drive A.D A.b ∨ d = 0) (hv : v ∈ Set.Icc (1:ℝ) 2) :
    |total (Arena.atIndex hg g d i) (radius K) A.R.L v| ≤ A.b.w 3850000 := by
  have hs := A.receive hg hc hi d
  apply (Arena.multiply v).trans
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := A.b.w 3850000)
    (Filter.Eventually.of_forall ?_)).trans
  · simp
  intro x
  rw [Real.norm_eq_abs]
  exact freq_bound (hs.rehold x) (re_pointwise hq A.big hd hs x) A.R hv

lemma income_bound (hi : i < K) (hd : d = drive A.D A.b ∨ d = 0) (hv : v ∈ Set.Icc (1:ℝ) 2) :
    |income A hg d i v| ≤ A.b.w 3850001 :=
  (abs_sub ..).trans (A.b.add_le (at_bound A hg A.right (Or.inr A.sync.three) hi hd hv)
    (at_bound A hg A.left (Or.inl A.sync.two) hi hd hv) le_rfl le_rfl)

lemma result_bound (hv : v ∈ Set.Icc (1:ℝ) 2) :
    |result A hg v| ≤ (K:ℝ)*A.b.w 3850002 := by
  have he (i : ℕ) (hi : i ∈ range K) : |profit A hg i v| ≤ A.b.w 3850002 :=
    (abs_sub ..).trans (A.b.add_le (income_bound A hg (mem_range.mp hi) (Or.inl rfl) hv)
      (income_bound A hg (mem_range.mp hi) (Or.inr rfl) hv) le_rfl le_rfl)
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum he).trans
  rw [sum_const,card_range,nsmul_eq_mul]

def realFare (v : ℝ) := (K:ℝ) *
  ((Set.Icc (1:ℝ) 2).indicator (fun _ => A.b.w 1600001) v + A.b.w 3850002 * A.block v)

lemma realFare_nn (v : ℝ) : 0 ≤ realFare A v :=
  mul_nonneg A.kp.le (add_nonneg (Set.indicator_nonneg (fun _ _ => A.b.nn _) _)
    (mul_nonneg (A.b.nn _) (A.block_nn v)))

lemma realFare_upper (h : ∀ v ∈ Set.Icc (1:ℝ) 2, allowed (logAt (epoch K)) (A.probe v) →
    gain G K (A.probe v) (drive A.D A.b) ≤ (K:ℝ)*A.b.w 1600000) (v : ℝ) :
    result A hg v ≤ realFare A v := by
  by_cases hv : v ∈ Set.Icc (1:ℝ) 2
  · rw [realFare,Set.indicator_of_mem hv,mul_add,← mul_assoc]
    by_cases hx : allowed (logAt (epoch K)) (A.probe v)
    · apply le_trans _ (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg A.kp.le (A.b.nn _)) (A.block_nn _)))
      have he := (abs_le.mp (result_balance A hg hv)).2
      apply (sub_le_iff_le_add.mp he).trans
      have ht := (mul_le_mul_of_nonneg_left (h v hv hx) (show 0 ≤ bump v from bump.nonneg)).trans
        (mul_le_of_le_one_left (mul_nonneg A.kp.le (A.b.nn _)) bump.le_one)
      apply (add_le_add ((A.b.le (by decide)).trans A.big.vast) ht).trans
      exact (show (K:ℝ) + K*A.b.w 1600000 = K*(1+A.b.w 1600000) by ring).trans_le
        (mul_le_mul_of_nonneg_left (A.b.add_le A.b.w0.ge le_rfl (by decide) le_rfl) A.kp.le)
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg A.kp.le (A.b.nn _)))
    exact (le_abs_self _).trans ((result_bound A hg hv).trans
      (le_mul_of_one_le_right (mul_nonneg A.kp.le (A.b.nn _)) (A.blocked hv hx)))
  rw [result_off A hg hv]
  exact realFare_nn A _

lemma realFare_cost : Integrable (realFare A) ∧ (∫ v, realFare A v) ≤ K*A.b.w 1620000 := by
  let e := (Set.Icc (1:ℝ) 2).indicator (fun _ => A.b.w 1600001)
  have hi : Integrable e :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  have he : (∫ v, e v) = A.b.w 1600001 := by
    unfold e
    rw [integral_indicator measurableSet_Icc,setIntegral_const]
    norm_num [Real.volume_real_Icc]
  have hj := A.block_int.const_mul (A.b.w 3850002)
  refine ⟨(hi.add hj).const_mul _,?_⟩
  change (∫ v, (K:ℝ)*(e v+A.b.w 3850002*A.block v)) ≤ _
  rw [integral_const_mul,integral_add hi hj,he,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (A.b.add_le le_rfl
    (A.b.mul_le le_rfl A.block_size (integral_nonneg A.block_nn) (k := 1610005)
      (by decide)) (by decide) (by decide)) A.kp.le

lemma real_advantage (h : ∀ i : ℕ, i < K → A.b.w 1678300 ≤ ∫ v, profit A hg i v) :
    ∃ v ∈ Set.Icc (1:ℝ) 2, allowed (logAt (epoch K)) (A.probe v) ∧
      (K:ℝ)*A.b.w 1600000 < gain G K (A.probe v) (drive A.D A.b) := by
  by_contra! hn
  have he := (result_lower A hg h).trans
    ((integral_mono (result_int A hg) (realFare_cost A).1 (realFare_upper A hg hn)).trans
      (realFare_cost A).2)
  have ht : A.b.w 1678300 ≤ A.b.w 1620000 := (mul_le_mul_iff_right₀ A.kp).mp he
  exact Arena.shortfall ht (A.b.add (by decide) (by decide))

end Twist.RL
end
