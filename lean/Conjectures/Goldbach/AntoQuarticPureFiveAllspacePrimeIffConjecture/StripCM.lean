import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.CellsCM
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/-! Use one exponential chart in each real sign component. The argument
of the complex coordinate stays in a single open fundamental strip. -/
noncomputable section
namespace Quartic5.LogGrid
open Semi Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

abbrev Signs := Rank.RayAxis → Bool

def branch (σ : Signs) : Space := evaluate.symm ((fun i => if σ i then 1 else -1),1)

lemma branch_solid (σ : Signs) : solid (branch σ) := by
  simp only [solid,branch,evaluate.apply_symm_apply]
  exact ⟨fun i => by split <;> norm_num,one_ne_zero⟩

lemma branch_sign (σ : Signs) (x : Space) (i : Rank.RayAxis) :
    0 < (evaluate (chart (branch σ) x)).1 i ↔ σ i = true := by
  simp only [ev_chart,branch,evaluate.apply_symm_apply,Prod.fst_mul,Pi.mul_apply,expA]
  by_cases h : σ i = true
  · simp [h,Real.exp_pos]
  · simp [h,not_lt.mpr (neg_nonpos.mpr (Real.exp_pos _).le)]

lemma branch_inj {σ τ : Signs} {x y : Space}
    (h : chart (branch σ) x = chart (branch τ) y) : σ = τ := by
  funext i
  have he : σ i = true ↔ τ i = true := by rw [← branch_sign σ x,← branch_sign τ y,h]
  exact Bool.eq_iff_iff.mpr he

def regForm (i : Places) : Space →ₗ[ℝ] ℝ where
  toFun y := ![(evaluate y).1 0,(evaluate y).1 1,(evaluate y).2.im] i
  map_add' := by intro x y; fin_cases i <;> simp
  map_smul' := by intro c x; fin_cases i <;> simp

def regularSet : Set Space := {y | ∀ i, regForm i y ≠ 0}

lemma null_exception : volume regularSetᶜ = 0 := by
  have ht (i : Places) : LinearMap.ker (regForm i) ≠ ⊤ := by
    intro h
    have hx : evaluate.symm (1,Complex.I) ∈ LinearMap.ker (regForm i) := by rw [h];trivial
    rw [LinearMap.mem_ker] at hx
    fin_cases i <;> simp [regForm] at hx
  refine measure_mono_null (t:=⋃ i, (LinearMap.ker (regForm i) : Set Space)) ?_
    (measure_iUnion_null (fun i => Measure.addHaar_submodule _ _ (ht i)))
  intro y hy
  by_contra hn
  exact hy fun i hi => hn (Set.mem_iUnion.mpr ⟨i,LinearMap.mem_ker.mpr hi⟩)

lemma in_strip_image {y : Space} (h : y ∈ regularSet) :
    ∃ σ : Signs, ∃ x ∈ strip, chart (branch σ) x = y := by
  let w : Target := (fun i => Real.log |(evaluate y).1 i|,Complex.log (evaluate y).2)
  let σ : Signs := fun i => decide (0 < (evaluate y).1 i)
  have hR (i : Rank.RayAxis) : (evaluate y).1 i ≠ 0 := by
    fin_cases i
    · exact h 0
    · exact h 1
  have hC : (evaluate y).2.im ≠ 0 := h 2
  refine ⟨σ,evaluate.symm w,?_,?_⟩
  · change |(evaluate (evaluate.symm w)).2.im| < Real.pi
    rw [evaluate.apply_symm_apply,abs_lt]
    simp only [w,Complex.log_im]
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_lt_pi_iff.mpr (Or.inr hC)⟩
  apply evaluate.injective
  rw [ev_chart,branch,evaluate.apply_symm_apply,evaluate.apply_symm_apply]
  apply Prod.ext
  · funext i
    change (if σ i then (1:ℝ) else -1) * Real.exp (Real.log |(evaluate y).1 i|) = _
    rw [Real.exp_log (abs_pos.mpr (hR i))]
    simp only [σ,decide_eq_true_eq]
    split
    next hh => rw [one_mul,abs_of_pos hh]
    next hh => rw [neg_one_mul,abs_of_nonpos (le_of_not_gt hh),neg_neg]
  · change 1 * Complex.exp (Complex.log (evaluate y).2) = _
    rw [one_mul,Complex.exp_log (fun he => hC (by rw [he,Complex.zero_im]))]

def inside (σ : Signs) := strip ∩ chart (branch σ) ⁻¹' Metric.ball (0:Space) 1

lemma inside_open (σ : Signs) : IsOpen (inside σ) :=
  strip_open.inter (Metric.isOpen_ball.preimage (chart_cont _))

lemma inside_body (t : ℝ) {σ : Signs} {x : Space} (hx : x ∈ inside σ) :
    chart (branch σ) x ∈ body t := by
  have hh := hx.2
  change chart (branch σ) x ∈ Metric.ball (0:Space) 1 at hh
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one] at hh
  have hu (i) := abs_lt.mp (show |chart (branch σ) x i| < 1 from hh i)
  exact ⟨fun i => (hu i).1.le,fun i => (hu i).2.le⟩

def cover (S : Signs → Set Space) : Set Space := ⋃ σ, chart (branch σ) '' S σ

lemma inside_large : ENNReal.ofReal 15.999 < volume (cover inside) := by
  let a : Space := fun _ => 0.99999
  let B := Set.Icc (-a) a
  have hc : IsCompact B := isCompact_Icc
  have hmass : vol B = (2*0.99999:ℝ)^4 := by
    norm_num [vol,B,a,volume_real_Icc]
  have hu : B ∩ regularSet ⊆ cover inside := by
    rintro y ⟨hy,hs⟩
    obtain ⟨σ,x,hx,rfl⟩ := in_strip_image hs
    refine Set.mem_iUnion.mpr ⟨σ,x,⟨hx,?_⟩,rfl⟩
    change chart (branch σ) x ∈ Metric.ball (0:Space) 1
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one]
    intro i
    have hl : -(0.99999:ℝ) ≤ chart (branch σ) x i := hy.1 i
    have hr : chart (branch σ) x i ≤ 0.99999 := hy.2 i
    rw [Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  apply lt_of_lt_of_le _ (measure_mono hu)
  rw [← Set.sdiff_compl,measure_sdiff_null null_exception]
  have h : 15.999 < (volume B).toReal := by
    change 15.999 < vol B
    rw [hmass]
    norm_num
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h).trans_eq
    (ENNReal.ofReal_toReal hc.measure_lt_top.ne)

def coreSet (n : ℕ) (σ : Signs) : Set Space :=
  {x | Metric.ball x ((n:ℝ)+1)⁻¹ ⊆ inside σ}

lemma coreSet_mono : Monotone coreSet := by
  intro i j hij σ x hx
  exact Set.Subset.trans (Metric.ball_subset_ball
    (inv_anti₀ (by positivity : (0:ℝ) < i+1)
      (by gcongr : (i:ℝ)+1 ≤ j+1))) hx

lemma coreSet_large : ∃ δ : ℝ, 0 < δ ∧ ∃ S : Signs → Set Space,
    ENNReal.ofReal 15.999 < volume (cover S) ∧ ∀ σ, ∀ x ∈ S σ, Metric.ball x δ ⊆ inside σ := by
  have hm : Monotone fun n => cover (coreSet n) := fun _ _ h =>
    Set.iUnion_mono fun σ => Set.image_mono (coreSet_mono h σ)
  have hs : cover inside ⊆ ⋃ n, cover (coreSet n) := by
    intro y hy
    obtain ⟨σ,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
    obtain ⟨ε,hε,hu⟩ := Metric.isOpen_iff.mp (inside_open σ) x hx
    obtain ⟨n,hn⟩ := exists_nat_gt ε⁻¹
    refine Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨σ,x,?_,rfl⟩⟩
    exact Set.Subset.trans (Metric.ball_subset_ball
      ((inv_lt_comm₀ (by positivity : (0:ℝ)<n+1) hε).mpr (by linarith only [hn])).le) hu
  have h : ENNReal.ofReal 15.999 < ⨆ n, volume (cover (coreSet n)) := by
    rw [← hm.measure_iUnion]
    exact inside_large.trans_le (measure_mono hs)
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp h
  exact ⟨((n:ℝ)+1)⁻¹,by positivity,coreSet n,hn,fun _ _ h => h⟩

end Quartic5.LogGrid
end
