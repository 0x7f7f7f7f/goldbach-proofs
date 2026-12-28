import Conjectures.TriangleLogSaving.Rl05.PanelClose

noncomputable section
namespace Twist.RL.Panel
open Osc Many Finset MeasureTheory
open PrimeRows (X)
variable {K : ℕ} (V : Panel K)

def Sufficient : Prop :=
  ∀ j : ℤ, V.b.w (-600015) ≤ ∫ x, V.diff x j ∂law K

lemma mean_lower (hv : V.Sufficient) (j : ℤ) :
    bell (j/V.T)^2 * V.b.w (-720018) ≤ ∫ x, V.lead x j ∂law K := by
  unfold lead
  rw [integral_const_mul,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he := mul_le_mul (V.good.rate_lower V.goods) (hv j) (V.b.nn _) V.rate_nonneg
  rw [V.b.prod] at he
  exact he

lemma many :
    ∃ s ⊆ indices V.T, V.b.w 2399998 ≤ (s.card:ℝ) ∧
      ∀ j ∈ s, V.b.w (-1) ≤ bell (j/V.T)^2 := by
  let s := cluster 0 (V.b.w 2399999)
  have hv : V.b.w 2399999 ≤ Real.log K/5 := by
    rw [V.log,le_div_iff₀ (by norm_num : (0:ℝ) < 5)]
    exact V.b.mul_le le_rfl (V.rich.num (by norm_num)) (by norm_num) (by decide)
  have hz : |(0:ℝ)| ≤ 23/5*Real.log K := by
    rw [abs_zero,V.log]
    exact mul_nonneg (by norm_num) (V.b.nn _)
  have hh j (hj : j ∈ s) := unit_box V.S.g.logpos V.low hz hv (cluster_mem hj)
  refine ⟨s,fun j hj => (hh _ hj).1,?_,fun j hj => ?_⟩
  · refine le_trans ?_ (cluster_size _ _)
    rw [le_sub_iff_add_le]
    exact V.b.add_le le_rfl V.b.w0.ge le_rfl (by decide)
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (hh j hj).2 2)
  rw [← V.b.inv 1]
  exact ((inv_le_inv₀ (V.b.p _) (by norm_num : (0:ℝ) < 390625)).mpr
    (V.rich.num (by norm_num))).trans (by norm_num)

lemma lead_sum (hv : V.Sufficient) :
    V.b.w 1679979 ≤ ∫ x, ∑ j ∈ indices V.T, V.lead x j ∂law K := by
  obtain ⟨s,hs,hc,hb⟩ := V.many
  rw [integral_finsetSum _ (fun j _ => cube_int (V.lead_ct j))]
  refine le_trans ?_ (sum_le_sum (fun j _ => V.mean_lower hv j))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ =>
    mul_nonneg (sq_nonneg _) (V.b.nn _)))
  have he (j : ℤ) (hj : j ∈ s) :=
    mul_le_mul_of_nonneg_right (hb j hj) (V.b.nn (-720018))
  refine le_trans ?_ (sum_le_sum he)
  rw [sum_const,nsmul_eq_mul,V.b.prod]
  have hp := mul_le_mul_of_nonneg_right hc (V.b.nn (-1 + -720018))
  rw [V.b.prod] at hp
  exact hp

lemma score (hv : V.Sufficient) :
    V.b.w 1679979 - V.b.w 1671005 ≤
      (∫ v, total V.U V.T V.R.L v) - ∫ v, total V.S V.T V.R.L v :=
  (sub_le_sub (V.lead_sum hv) le_rfl).trans V.net

lemma plain_bound {D : Device} {S U : Many.Spec K} {b : Base} {T : ℝ}
    (hd : Sized D b K) (h : Many.Hall S b T 2) (u : Many.Hall U b T 2)
    (hs : S.g.Q = 2) (hu : U.g.Q = 3) (he : S.d = 0) (hf : U.d = 0)
    (R : Ruler b) :
    (∫ v, total U T R.L v) - (∫ v, total S T R.L v) ≤ b.w 1660022 := by
  have hi := (real_process u R.pulse).1
  have hj := (real_process h R.pulse).1
  rw [(total_integral u R).2,(total_integral h R).2,← integral_sub hi hj]
  have hh := integral_mono (hi.sub hj) (integrable_const (b.w 1660022))
    (fun x => le_of_abs_le (plain_sum hd h u hs hu he hf R x))
  rw [integral_const,probReal_univ,one_smul] at hh
  exact hh

end Twist.RL.Panel
end
