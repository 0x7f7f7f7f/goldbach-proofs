import Conjectures.TriangleLogSaving.Rl05.PanelFar
import Conjectures.TriangleLogSaving.Rl05.LocalPrice

noncomputable section
namespace Twist.RL.Panel
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} (V : Panel K) (x : X K) {a j : ℤ}

lemma cost_one (hj : j ∈ indices V.T) : |V.cost x j| ≤ V.b.w (-173999) := by
  have hu := local_price (V.right.rehold x) hj (V.pointU x j) V.R V.good V.goods
  have hs := local_price (V.left.rehold x) hj (V.pointS x j) V.R V.good V.goods
  refine le_trans ?_ ((abs_sub ..).trans (V.b.add_le hu hs (by decide) (by decide)))
  apply le_of_eq
  congr 1
  unfold cost change lead diff
  ring

lemma cost_bin (ha : a ∈ levels) :
    ‖∑ j ∈ V.bin x a, V.cost x j‖ ≤ V.b.w 1671004 := by
  rcases le_or_gt a 555000 with he|he
  · exact V.cost_far x ha he
  refine V.b.sum_norm (V.bin_card x ha) (j := -173999) ?_ (by omega)
  intro j hj
  rw [Real.norm_eq_abs]
  exact V.cost_one x (mem_filter.mp hj).1

lemma total_cost :
    |((∑ j ∈ indices V.T, avgRow (V.U.rehold x) V.T V.R.L j) -
      (∑ j ∈ indices V.T, avgRow (V.S.rehold x) V.T V.R.L j)) -
      (∑ j ∈ indices V.T, V.lead x j)| ≤ V.b.w 1671005 := by
  have he := V.b.sum_norm V.count (fun a ha => V.cost_bin x ha) (k := 1671005) le_rfl
  rw [V.aggregate,Real.norm_eq_abs] at he
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact he

lemma lead_ct (j : ℤ) : Continuous (fun x => V.lead x j) := by
  have ht := angular_ct V.big V.coupled V.left.armed.toReady V.right.armed.toReady
    V.center V.driveS V.driveU j
  exact (ht.const_mul (RL.rate V.R)).const_mul (bell (j/V.T)^2)

lemma change_int : Integrable (fun x => ∑ j ∈ indices V.T, V.change x j) (law K) := by
  simp_rw [change,sum_sub_distrib]
  exact (real_process V.right V.R.pulse).1.sub (real_process V.left V.R.pulse).1

lemma lead_int : Integrable (fun x => ∑ j ∈ indices V.T, V.lead x j) (law K) :=
  integrable_finsetSum _ (fun j _ => cube_int (V.lead_ct j))

lemma net :
    (∫ x, ∑ j ∈ indices V.T, V.lead x j ∂law K) - V.b.w 1671005 ≤
      (∫ v, total V.U V.T V.R.L v) - ∫ v, total V.S V.T V.R.L v := by
  rw [(total_integral V.right V.R).2,(total_integral V.left V.R).2,
    ← integral_sub (real_process V.right V.R.pulse).1 (real_process V.left V.R.pulse).1]
  have hle (x : X K) : (∑ j ∈ indices V.T, V.lead x j) - V.b.w 1671005 ≤
      ∑ j ∈ indices V.T, V.change x j := by
    simp only [change,sum_sub_distrib]
    linarith only [(abs_le.mp (V.total_cost x)).1]
  have he := integral_mono (V.lead_int.sub (integrable_const _)) V.change_int hle
  simp only [Pi.sub_apply,integral_sub V.lead_int (integrable_const _),integral_const,
    probReal_univ,one_smul] at he
  simp only [change,sum_sub_distrib] at he
  exact he

end Twist.RL.Panel
end
