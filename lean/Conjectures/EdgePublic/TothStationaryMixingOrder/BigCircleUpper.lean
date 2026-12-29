import Mathlib
import Conjectures.EdgePublic.TothRefreshedDiagramPath
import Conjectures.EdgePublic.TothStationaryMixingOrder.KernelL1
import Conjectures.EdgePublic.TothStationaryMixingOrder.PermCycles
import Conjectures.EdgePublic.TothStationaryMixingOrder.StickCoupling
import Conjectures.EdgePublic.TothStationaryMixingOrder.SemigroupAndLower
import Conjectures.EdgePublic.TothStationaryMixingOrder.RewiringMartingale
import Conjectures.EdgePublic.TothStationaryMixingOrder.BigCircleGeom
import Conjectures.EdgePublic.TothStationaryMixingOrder.BigCircleMoments
import Conjectures.EdgePublic.TothStationaryMixingOrder.BigCircleSimplex

open scoped BigOperators Topology ENNReal
open MeasureTheory Filter RefreshPath

noncomputable section

namespace TothMixing

/-! ### Chernoff + grid-cell union bound on i.i.d. `exp1` and asymptotic `k ≥ k₀` bound -/

lemma lintegral_pi_exp1_prod : ∀ (m : ℕ) (f : ℝ → ℝ≥0∞), Measurable f →
    ∫⁻ x : Fin m → ℝ, (∏ i : Fin m, f (x i)) ∂(Measure.pi (fun _ : Fin m => exp1)) =
    (∫⁻ u : ℝ, f u ∂exp1) ^ m := by
  intro m f hf
  have : IsProbabilityMeasure exp1 := exp1_isProb
  induction m with
  | zero =>
    have h1 : (fun x : Fin 0 → ℝ => ∏ i : Fin 0, f (x i)) = fun _ => 1 := funext fun _ => by simp
    rw [h1, lintegral_const, measure_univ, mul_one, pow_zero]
  | succ m ih =>
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e0 (Measure.pi (fun _ : Fin (m + 1) => exp1))
        (exp1.prod (Measure.pi (fun _ : Fin m => exp1))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => exp1) 0
    have h1 := hmp.lintegral_comp_emb e0.measurableEmbedding (fun p => ∏ i, f (e0.symm p i))
    simp only [MeasurableEquiv.symm_apply_apply] at h1
    rw [h1, lintegral_prod (fun p => ∏ i : Fin (m + 1), f (e0.symm p i))
      ((Finset.measurable_prod Finset.univ fun i _ => hf.comp ((measurable_pi_apply i).comp e0.symm.measurable))).aemeasurable]
    have hrew : ∀ x : ℝ, ∀ y : Fin m → ℝ, (∏ i : Fin (m + 1), f (e0.symm (x, y) i)) =
        f x * ∏ j : Fin m, f (y j) := fun x y => by
      have hs : ∀ j : Fin m, e0.symm (x, y) j.succ = y j := fun j =>
        congrFun (congrArg Prod.snd (e0.apply_symm_apply (x, y))) j
      rw [Fin.prod_univ_succ, show e0.symm (x, y) 0 = x from congrArg Prod.fst (e0.apply_symm_apply (x, y))]
      simp_rw [hs]
    have hprod_m : Measurable (fun y : Fin m → ℝ => ∏ j : Fin m, f (y j)) :=
      Finset.measurable_prod Finset.univ fun j _ => hf.comp (measurable_pi_apply j)
    have hcongr : ∀ x : ℝ,
        ∫⁻ y : Fin m → ℝ, (∏ i : Fin (m + 1), f (e0.symm (x, y) i)) ∂(Measure.pi (fun _ : Fin m => exp1)) =
        f x * (∫⁻ u : ℝ, f u ∂exp1) ^ m := fun x => by
      rw [lintegral_congr (hrew x), lintegral_const_mul _ hprod_m, ih]
    rw [lintegral_congr hcongr, lintegral_mul_const _ hf, pow_succ']

lemma exp1_badLo_le (k : ℕ) :
    ((Measure.pi (fun _ : Fin k => exp1))
      {x : Fin k → ℝ | (∀ i, 0 < x i) ∧ ∑ i : Fin k, x i < (k : ℝ) / 2}).toReal ≤ (9 / 10 : ℝ) ^ k := by
  have : IsProbabilityMeasure exp1 := exp1_isProb
  let μ := Measure.pi (fun _ : Fin k => exp1)
  let BadLo : Set (Fin k → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i : Fin k, x i < (k : ℝ) / 2}
  have hmeas : MeasurableSet BadLo := by
    have heq : BadLo = (⋂ i : Fin k, {x : Fin k → ℝ | 0 < x i}) ∩
        {x : Fin k → ℝ | ∑ i : Fin k, x i < (k : ℝ) / 2} := by ext x; simp [BadLo]
    rw [heq]
    exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i) measurable_const)
  have hmark : ENNReal.ofReal (Real.exp (-((k : ℝ) / 2))) * μ BadLo ≤
      ∫⁻ x : Fin k → ℝ, ENNReal.ofReal (Real.exp (-∑ i : Fin k, x i)) ∂μ := by
    have h1 : ∀ x ∈ BadLo, ENNReal.ofReal (Real.exp (-((k : ℝ) / 2))) ≤ ENNReal.ofReal (Real.exp (-∑ i : Fin k, x i)) :=
      fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hx.2]))
    calc ENNReal.ofReal (Real.exp (-((k : ℝ) / 2))) * μ BadLo
        = ∫⁻ _ in BadLo, ENNReal.ofReal (Real.exp (-((k : ℝ) / 2))) ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in BadLo, ENNReal.ofReal (Real.exp (-∑ i : Fin k, x i)) ∂μ :=
          setLIntegral_mono_ae' hmeas (ae_of_all _ h1)
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-∑ i : Fin k, x i)) ∂μ := setLIntegral_le_lintegral BadLo _
  have hmgf : ∫⁻ x : Fin k → ℝ, ENNReal.ofReal (Real.exp (-∑ i : Fin k, x i)) ∂μ = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    have hprod : (fun x : Fin k → ℝ => ENNReal.ofReal (Real.exp (-∑ i : Fin k, x i))) =
        fun x => ∏ i : Fin k, ENNReal.ofReal (Real.exp (-x i)) := funext fun x => by
      rw [← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    have hm : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-u))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp measurable_neg)
    rw [hprod]
    change ∫⁻ x : Fin k → ℝ, (∏ i : Fin k, ENNReal.ofReal (Real.exp (-x i))) ∂(Measure.pi (fun _ : Fin k => exp1)) = _
    rw [lintegral_pi_exp1_prod k (fun u => ENNReal.ofReal (Real.exp (-u))) hm]
    have h1d : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-u)) ∂exp1 = ENNReal.ofReal (1 / 2) := by
      rw [exp1, lintegral_withDensity_eq_lintegral_mul _ hm hm]
      have hrew : ∀ u : ℝ, ((fun u => ENNReal.ofReal (Real.exp (-u))) * fun u => ENNReal.ofReal (Real.exp (-u))) u =
          ENNReal.ofReal (Real.exp (-2 * u)) := fun u => by
        dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      rw [lintegral_congr hrew, lintegral_exp_neg_mul (c := 2) zero_lt_two]; norm_num
    rw [h1d, ← ENNReal.ofReal_pow (by norm_num)]
  rw [hmgf] at hmark
  have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmark
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (by positivity)] at htoR
  have hle : (μ BadLo).toReal ≤ (Real.exp (1 / 2) / 2) ^ k := by
    have h1 := (le_div_iff₀' (Real.exp_pos _)).mpr htoR
    refine h1.trans_eq ?_
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, show (k : ℝ) / 2 = (k : ℝ) * (1 / 2) by ring,
      Real.exp_nat_mul, ← mul_pow]
    congr 1; ring
  have hexp12 : Real.exp (1 / 2 : ℝ) / 2 ≤ 9 / 10 := by
    have := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    rw [abs_le] at this; norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
  exact hle.trans (pow_le_pow_left₀ (by positivity) hexp12 k)

lemma exp1_badHi_le (k : ℕ) :
    ((Measure.pi (fun _ : Fin k => exp1))
      {x : Fin k → ℝ | (∀ i, 0 < x i) ∧ 2 * (k : ℝ) < ∑ i : Fin k, x i}).toReal ≤ (4 / 5 : ℝ) ^ k := by
  have : IsProbabilityMeasure exp1 := exp1_isProb
  let μ := Measure.pi (fun _ : Fin k => exp1)
  let BadHi : Set (Fin k → ℝ) := {x | (∀ i, 0 < x i) ∧ 2 * (k : ℝ) < ∑ i : Fin k, x i}
  have hmeas : MeasurableSet BadHi := by
    have heq : BadHi = (⋂ i : Fin k, {x : Fin k → ℝ | 0 < x i}) ∩
        {x : Fin k → ℝ | 2 * (k : ℝ) < ∑ i : Fin k, x i} := by ext x; simp [BadHi]
    rw [heq]
    exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i))
  have hmark : ENNReal.ofReal (Real.exp (k : ℝ)) * μ BadHi ≤
      ∫⁻ x : Fin k → ℝ, ENNReal.ofReal (Real.exp ((∑ i : Fin k, x i) / 2)) ∂μ := by
    have h1 : ∀ x ∈ BadHi, ENNReal.ofReal (Real.exp (k : ℝ)) ≤ ENNReal.ofReal (Real.exp ((∑ i : Fin k, x i) / 2)) :=
      fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hx.2]))
    calc ENNReal.ofReal (Real.exp (k : ℝ)) * μ BadHi
        = ∫⁻ _ in BadHi, ENNReal.ofReal (Real.exp (k : ℝ)) ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in BadHi, ENNReal.ofReal (Real.exp ((∑ i : Fin k, x i) / 2)) ∂μ :=
          setLIntegral_mono_ae' hmeas (ae_of_all _ h1)
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((∑ i : Fin k, x i) / 2)) ∂μ := setLIntegral_le_lintegral BadHi _
  have hmgf : ∫⁻ x : Fin k → ℝ, ENNReal.ofReal (Real.exp ((∑ i : Fin k, x i) / 2)) ∂μ = ENNReal.ofReal ((2 : ℝ) ^ k) := by
    have hprod : (fun x : Fin k → ℝ => ENNReal.ofReal (Real.exp ((∑ i : Fin k, x i) / 2))) =
        fun x => ∏ i : Fin k, ENNReal.ofReal (Real.exp (x i / 2)) := funext fun x => by
      rw [Finset.sum_div, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    have hm2 : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (u / 2))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_id.div_const 2))
    rw [hprod]
    change ∫⁻ x : Fin k → ℝ, (∏ i : Fin k, ENNReal.ofReal (Real.exp (x i / 2))) ∂(Measure.pi (fun _ : Fin k => exp1)) = _
    rw [lintegral_pi_exp1_prod k (fun u => ENNReal.ofReal (Real.exp (u / 2))) hm2]
    have h1d : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (u / 2)) ∂exp1 = ENNReal.ofReal 2 := by
      have hm1 : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-u))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp measurable_neg)
      rw [exp1, lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
      have hrew : ∀ u : ℝ, ((fun u => ENNReal.ofReal (Real.exp (-u))) * fun u => ENNReal.ofReal (Real.exp (u / 2))) u =
          ENNReal.ofReal (Real.exp (-(1 / 2) * u)) := fun u => by
        dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      rw [lintegral_congr hrew, lintegral_exp_neg_mul (c := 1 / 2) (by norm_num)]; norm_num
    rw [h1d, ← ENNReal.ofReal_pow (by norm_num)]
  rw [hmgf] at hmark
  have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmark
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (by positivity)] at htoR
  have hle : (μ BadHi).toReal ≤ (2 / Real.exp 1) ^ k := by
    have h1 := (le_div_iff₀' (Real.exp_pos _)).mpr htoR
    refine h1.trans_eq ?_
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
  have hexp1 : 2 / Real.exp 1 ≤ 4 / 5 := by
    have hge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      rw [abs_le] at this; norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
    rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith
  exact hle.trans (pow_le_pow_left₀ (by positivity) hexp1 k)

lemma exp1_cellMiss_le {k : ℕ} {R w : ℝ} (hw_pos : 0 < w) (hw_le : w ≤ 1 / 2)
    {j : ℕ} (hjw : (j : ℝ) * w ≤ 2 * R + 1) :
    ((Measure.pi (fun _ : Fin k => exp1))
      {x : Fin k → ℝ | ∀ i : Fin k, x i ∉ Set.Icc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w)}).toReal ≤
      Real.exp (-(k : ℝ) * (w / 2) * Real.exp (-(2 * R + 1))) := by
  have : IsProbabilityMeasure exp1 := exp1_isProb
  let μ := Measure.pi (fun _ : Fin k => exp1)
  have hpi_eq : μ {x : Fin k → ℝ | ∀ i : Fin k, x i ∉ Set.Icc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w)} =
      (1 - exp1 (Set.Icc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w))) ^ k := by
    have hset : {x : Fin k → ℝ | ∀ i : Fin k, x i ∉ Set.Icc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w)} =
        Set.univ.pi fun _ : Fin k => (Set.Icc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w))ᶜ := by
      ext x; simp
    rw [hset, Measure.pi_pi]
    have h1 : exp1 (Set.Icc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w))ᶜ =
        1 - exp1 (Set.Icc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w)) := by
      rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
  change (μ _).toReal ≤ _
  rw [hpi_eq, exp1_Icc (by positivity) (by rw [Nat.cast_succ]; nlinarith)]
  have hcell_ge : (w / 2) * Real.exp (-(2 * R + 1)) ≤
      Real.exp (-((j : ℝ) * w)) - Real.exp (-(((j + 1 : ℕ) : ℝ) * w)) := by
    have hfac : Real.exp (-((j : ℝ) * w)) - Real.exp (-(((j + 1 : ℕ) : ℝ) * w)) =
        Real.exp (-((j : ℝ) * w)) * (1 - Real.exp (-w)) := by
      rw [Nat.cast_succ, add_mul, one_mul, neg_add, Real.exp_add]; ring
    rw [hfac]
    have h1 : Real.exp (-(2 * R + 1)) ≤ Real.exp (-((j : ℝ) * w)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : w / 2 ≤ 1 - Real.exp (-w) := by
      have hex := Real.exp_bound (x := -w) (n := 2) (by rw [abs_neg, abs_of_pos hw_pos]; linarith) (by norm_num)
      rw [abs_le] at hex
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hex
      have hupper : Real.exp (-w) ≤ 1 - w + 3 / 4 * w ^ 2 := by
        have hrem2 : |(-w)| ^ 2 * ((2 : ℕ) + 1) / ((2 : ℕ).factorial * (2 : ℕ)) = 3 / 4 * w ^ 2 := by
          rw [abs_neg, abs_of_pos hw_pos]; norm_num [Nat.factorial]; ring
        linarith [hex.2]
      nlinarith [hw_le, hw_pos]
    calc (w / 2) * Real.exp (-(2 * R + 1)) = Real.exp (-(2 * R + 1)) * (w / 2) := mul_comm _ _
      _ ≤ Real.exp (-((j : ℝ) * w)) * (1 - Real.exp (-w)) :=
          mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  have hdiff_le1 : Real.exp (-((j : ℝ) * w)) - Real.exp (-(((j + 1 : ℕ) : ℝ) * w)) ≤ 1 := by
    have : Real.exp (-((j : ℝ) * w)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [Real.exp_pos (-(((j + 1 : ℕ) : ℝ) * w))]
  have hdiff_nn : 0 ≤ Real.exp (-((j : ℝ) * w)) - Real.exp (-(((j + 1 : ℕ) : ℝ) * w)) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by rw [Nat.cast_succ]; nlinarith))
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hdiff_nn, ← ENNReal.ofReal_pow (by linarith),
    ENNReal.toReal_ofReal (pow_nonneg (by linarith) k)]
  have hbase : 1 - (Real.exp (-((j : ℝ) * w)) - Real.exp (-(((j + 1 : ℕ) : ℝ) * w))) ≤
      Real.exp (-((w / 2) * Real.exp (-(2 * R + 1)))) := by
    have := Real.add_one_le_exp (-((w / 2) * Real.exp (-(2 * R + 1))))
    linarith
  calc (1 - (Real.exp (-((j : ℝ) * w)) - Real.exp (-(((j + 1 : ℕ) : ℝ) * w)))) ^ k
      ≤ (Real.exp (-((w / 2) * Real.exp (-(2 * R + 1))))) ^ k := pow_le_pow_left₀ (by linarith) hbase k
    _ = Real.exp (-(k : ℝ) * (w / 2) * Real.exp (-(2 * R + 1))) := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma exp_gap_bad_bound {k : ℕ} (hk2 : 2 ≤ k) :
    let hk : 1 ≤ k := by omega
    let R : ℝ := 4 * Real.log (1 + Real.log (k : ℝ))
    let δ : ℝ := 1 / (Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 2)
    let w : ℝ := δ / 8
    let M : ℕ := Nat.ceil ((2 * R + 1) / w)
    ((Measure.pi (fun _ : Fin k => exp1))
      {x : Fin k → ℝ | (∀ i, 0 < x i) ∧
        ¬GapGood k hk R (δ / 2) (fun i => min ((k : ℝ) * (x i / ∑ j : Fin k, x j)) R)}).toReal ≤
      (9 / 10 : ℝ) ^ k + (4 / 5 : ℝ) ^ k + (M : ℝ) * Real.exp (-(k : ℝ) * (w / 2) * Real.exp (-(2 * R + 1))) := by
  intro hk R δ w M
  have : IsProbabilityMeasure exp1 := exp1_isProb
  let μ := Measure.pi (fun _ : Fin k => exp1)
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have h1logk : 1 < 1 + Real.log (k : ℝ) := by linarith
  have hR_pos : 0 < R := mul_pos (by norm_num) (Real.log_pos h1logk)
  have hδ_pos : 0 < δ := by positivity
  have hw_pos : 0 < w := by positivity
  have hw_le : w ≤ 1 / 2 := by
    have hsqrt : 1 ≤ Real.sqrt (k : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hkpos.le]; norm_num; exact_mod_cast hk
    have h1 : 1 ≤ Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 2 := by nlinarith
    have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).mpr h1
    dsimp [w]; linarith
  have hw_le1 : w ≤ 1 := by linarith
  let BadLo : Set (Fin k → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i : Fin k, x i < (k : ℝ) / 2}
  let BadHi : Set (Fin k → ℝ) := {x | (∀ i, 0 < x i) ∧ 2 * (k : ℝ) < ∑ i : Fin k, x i}
  let CellMiss : ℕ → Set (Fin k → ℝ) := fun j =>
    {x | ∀ i : Fin k, x i ∉ Set.Icc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w)}
  let BadTarget : Set (Fin k → ℝ) := {x | (∀ i, 0 < x i) ∧
    ¬GapGood k hk R (δ / 2) (fun i => min ((k : ℝ) * (x i / ∑ j : Fin k, x j)) R)}
  have hsub : BadTarget ⊆ BadLo ∪ BadHi ∪ ⋃ j ∈ Finset.range M, CellMiss j := by
    intro x ⟨hxpos, hnotGood⟩
    by_cases hlo : ∑ i : Fin k, x i < (k : ℝ) / 2
    · exact Or.inl (Or.inl ⟨hxpos, hlo⟩)
    · by_cases hhi : 2 * (k : ℝ) < ∑ i : Fin k, x i
      · exact Or.inl (Or.inr ⟨hxpos, hhi⟩)
      · right; simp only [Set.mem_iUnion, exists_prop]
        by_contra hAllHit; push Not at hAllHit
        apply hnotGood
        let S := ∑ i : Fin k, x i
        have hS_lo : (k : ℝ) / 2 ≤ S := not_lt.mp hlo
        have hS_hi : S ≤ 2 * (k : ℝ) := not_lt.mp hhi
        have hS_pos : 0 < S := by linarith
        let u : Fin k → ℝ := fun i => min ((k : ℝ) * (x i / S)) R
        have hM_ge : (2 * R + 1) / w ≤ (M : ℝ) := Nat.le_ceil _
        have hM_pos : 0 < M := by
          have : 0 < (2 * R + 1) / w := by positivity
          exact Nat.ceil_pos.mpr this
        have hex_in : ∀ a b : ℝ, 0 ≤ a → b ≤ R → δ / 2 < b - a → ∃ i : Fin k, a < u i ∧ u i < b := by
          intro a b ha hb hba
          let j : ℕ := Nat.floor (a * S / ((k : ℝ) * w)) + 1
          have hj_lt : j < M := by
            have hj_le : (j : ℝ) ≤ a * S / ((k : ℝ) * w) + 1 := by
              rw [Nat.cast_add, Nat.cast_one]
              linarith [Nat.floor_le (by positivity : 0 ≤ a * S / ((k : ℝ) * w))]
            have h2 : (j : ℝ) < (2 * R + 1) / w := by
              have ha_lt_R : a < R := by linarith
              have h1' : a * S / ((k : ℝ) * w) < 2 * R / w := by
                rw [div_lt_div_iff₀ (by positivity) hw_pos]
                have : a * S < R * (2 * (k : ℝ)) := by nlinarith [ha_lt_R, hS_hi, hS_pos]
                nlinarith
              have : 2 * R / w + 1 ≤ (2 * R + 1) / w := by
                rw [add_div]; linarith [show 1 ≤ 1 / w by rw [le_div_iff₀ hw_pos]; linarith]
              linarith
            exact Nat.cast_lt.mp (h2.trans_le hM_ge)
          have hj_hit := hAllHit j (Finset.mem_range.mpr hj_lt)
          simp only [CellMiss, Set.mem_ofPred_eq, not_forall, not_not] at hj_hit
          obtain ⟨i, hi_lo, hi_hi⟩ := hj_hit
          refine ⟨i, ?_, ?_⟩
          · have hgt : a * S / (k : ℝ) < (j : ℝ) * w := by
              have hfl : a * S / ((k : ℝ) * w) < (j : ℝ) := by
                dsimp [j]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
              have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) * w)).mp hfl
              rw [div_lt_iff₀ hkpos]; nlinarith
            have hxi : a < (k : ℝ) * (x i / S) := by
              rw [mul_div_assoc', lt_div_iff₀ hS_pos]
              have := (div_lt_iff₀ hkpos).mp (hgt.trans_le hi_lo); linarith
            exact lt_min hxi (by linarith)
          · have hlt : ((j + 1 : ℕ) : ℝ) * w < b * S / (k : ℝ) := by
              have hfl : (j : ℝ) ≤ a * S / ((k : ℝ) * w) + 1 := by
                dsimp [j]; rw [Nat.cast_add, Nat.cast_one]
                linarith [Nat.floor_le (by positivity : 0 ≤ a * S / ((k : ℝ) * w))]
              have h1 : ((j + 1 : ℕ) : ℝ) * w ≤ a * S / (k : ℝ) + 2 * w := by
                rw [Nat.cast_succ]
                have := mul_le_mul_of_nonneg_right hfl hw_pos.le
                have hcancel : a * S / ((k : ℝ) * w) * w = a * S / (k : ℝ) := by field_simp [hkpos.ne', hw_pos.ne']
                linarith
              have h2 : 2 * w < (b - a) * S / (k : ℝ) := by
                rw [lt_div_iff₀ hkpos]
                have : 2 * w = δ / 4 := by dsimp [w]; ring
                nlinarith
              linarith [show (b - a) * S / (k : ℝ) = b * S / (k : ℝ) - a * S / (k : ℝ) by ring]
            have hxi : (k : ℝ) * (x i / S) < b := by
              rw [mul_div_assoc', div_lt_iff₀ hS_pos]
              have := (lt_div_iff₀ hkpos).mp (hi_hi.trans_lt hlt); linarith
            exact lt_of_le_of_lt (min_le_left _ _) hxi
        refine ⟨?_, fun r hr => ?_, ?_⟩
        · have h0_hit := hAllHit 0 (Finset.mem_range.mpr hM_pos)
          simp only [CellMiss, Set.mem_ofPred_eq, not_forall, not_not] at h0_hit
          obtain ⟨i, _, hi_hi⟩ := h0_hit
          have hle_u : u i ≤ δ / 2 := by
            refine (min_le_left _ _).trans ?_
            rw [mul_div_assoc', div_le_iff₀ hS_pos]
            simp only [zero_add, Nat.cast_one, one_mul] at hi_hi
            have : w = δ / 8 := rfl
            nlinarith
          have hmin : u (Tuple.sort u ⟨0, hk⟩) ≤ u i := by
            have hle : (⟨0, hk⟩ : Fin k) ≤ (Tuple.sort u)⁻¹ i := Fin.le_def.mpr (Nat.zero_le _)
            have h := Tuple.monotone_sort u hle
            dsimp only [Function.comp_apply] at h
            simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
            exact h
          exact hmin.trans hle_u
        · by_contra hgt; push Not at hgt
          have ha_nn : 0 ≤ u (Tuple.sort u r) := le_min (mul_nonneg hkpos.le (div_nonneg (hxpos _).le hS_pos.le)) hR_pos.le
          have hb_le : u (Tuple.sort u ⟨r.val + 1, hr⟩) ≤ R := min_le_right _ _
          obtain ⟨i, hi_lo, hi_hi⟩ := hex_in _ _ ha_nn hb_le hgt
          let m := (Tuple.sort u)⁻¹ i
          have hm : u (Tuple.sort u m) = u i := by simp [m]
          have h1 : r < m := by
            by_contra hle; push Not at hle
            have h := Tuple.monotone_sort u hle
            dsimp only [Function.comp_apply] at h; linarith
          have h2 : m < ⟨r.val + 1, hr⟩ := by
            by_contra hle; push Not at hle
            have h := Tuple.monotone_sort u hle
            dsimp only [Function.comp_apply] at h; linarith
          have : r.val < m.val := h1; have : m.val < r.val + 1 := h2; omega
        · by_contra hgt; push Not at hgt
          have ha_nn : 0 ≤ u (Tuple.sort u ⟨k - 1, by omega⟩) :=
            le_min (mul_nonneg hkpos.le (div_nonneg (hxpos _).le hS_pos.le)) hR_pos.le
          obtain ⟨i, hi_lo, _⟩ := hex_in _ R ha_nn le_rfl hgt
          have hmax : u i ≤ u (Tuple.sort u ⟨k - 1, by omega⟩) := by
            have hle : (Tuple.sort u)⁻¹ i ≤ ⟨k - 1, by omega⟩ :=
              Fin.le_def.mpr (by dsimp only; have := ((Tuple.sort u)⁻¹ i).isLt; omega)
            have h := Tuple.monotone_sort u hle
            dsimp only [Function.comp_apply] at h
            simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
            exact h
          linarith
  have hBadLo : (μ BadLo).toReal ≤ (9 / 10 : ℝ) ^ k := exp1_badLo_le k
  have hBadHi : (μ BadHi).toReal ≤ (4 / 5 : ℝ) ^ k := exp1_badHi_le k
  have hCell : ∀ j ∈ Finset.range M,
      (μ (CellMiss j)).toReal ≤ Real.exp (-(k : ℝ) * (w / 2) * Real.exp (-(2 * R + 1))) := by
    intro j hj
    have hjw : (j : ℝ) * w ≤ 2 * R + 1 := by
      have h1 : (j : ℝ) < (2 * R + 1) / w := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
      exact ((lt_div_iff₀ hw_pos).mp h1).le
    exact exp1_cellMiss_le hw_pos hw_le hjw
  have hUnion : μ BadTarget ≤ μ BadLo + μ BadHi + ∑ j ∈ Finset.range M, μ (CellMiss j) := by
    calc μ BadTarget ≤ μ (BadLo ∪ BadHi ∪ ⋃ j ∈ Finset.range M, CellMiss j) := measure_mono hsub
      _ ≤ μ (BadLo ∪ BadHi) + μ (⋃ j ∈ Finset.range M, CellMiss j) := measure_union_le _ _
      _ ≤ (μ BadLo + μ BadHi) + ∑ j ∈ Finset.range M, μ (CellMiss j) := by
          gcongr
          · exact measure_union_le _ _
          · exact measure_biUnion_finset_le _ _
  have htoR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩, ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _⟩) hUnion
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_sum fun _ _ => measure_ne_top _ _] at htoR
  have hsum_cells : ∑ j ∈ Finset.range M, (μ (CellMiss j)).toReal ≤
      (M : ℝ) * Real.exp (-(k : ℝ) * (w / 2) * Real.exp (-(2 * R + 1))) :=
    (Finset.sum_le_sum hCell).trans_eq (by simp)
  linarith

lemma gap_bad_prob_asymptotic :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ (hk : 1 ≤ k),
      let R : ℝ := 4 * Real.log (1 + Real.log (k : ℝ))
      let δ : ℝ := 1 / (Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 2)
      ∀ᶠ N : ℕ in atTop, ∀ (hN : 0 < N),
        ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
          ∑ y : Fin k ↪ Fin N,
            (if ¬GapGood k hk R δ (fun i => min ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ))) R)
             then (1 : ℝ) else 0) ≤
        1 / ((k : ℝ) * R ^ 2) := by
  -- Show `2 * (k * R^2) * ((9/10)^k + (4/5)^k + M * exp(-k*(w/2)*exp(-(2R+1)))) → 0` as `k → ∞`
  let Rfn : ℕ → ℝ := fun k => 4 * Real.log (1 + Real.log (k : ℝ))
  let δfn : ℕ → ℝ := fun k => 1 / (Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 2)
  let Mfn : ℕ → ℕ := fun k => Nat.ceil ((2 * Rfn k + 1) / (δfn k / 8))
  have hTend : Tendsto (fun k : ℕ => 2 * ((k : ℝ) * (Rfn k) ^ 2) *
      ((9 / 10 : ℝ) ^ k + (4 / 5 : ℝ) ^ k +
        (Mfn k : ℝ) * Real.exp (-(k : ℝ) * ((δfn k / 8) / 2) * Real.exp (-(2 * Rfn k + 1))))) atTop (𝓝 0) := by
    -- Elementary polynomial domination via `isLittleO_log_rpow_atTop`
    have hlog_small : ∀ᶠ k : ℕ in atTop, Real.log (k : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) := by
      have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).bound (c := 1) zero_lt_one
      filter_upwards [(tendsto_natCast_atTop_atTop.eventually h), Filter.eventually_ge_atTop 2] with k hk h2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)] at hk
      exact hk
    have hlog_quarter : ∀ᶠ k : ℕ in atTop,
        (16 * Real.exp 1 * 2 ^ 10 * 10) * Real.log (k : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
      have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound
        (c := (16 * Real.exp 1 * 2 ^ 10 * 10)⁻¹) (by positivity)
      filter_upwards [(tendsto_natCast_atTop_atTop.eventually h), Filter.eventually_ge_atTop 2] with k hk h2
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)] at hk
      have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 16 * Real.exp 1 * 2 ^ 10 * 10)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
    -- Term 1 + 2: `k^3 * (9/10)^k → 0`
    have hgeom : Tendsto (fun k : ℕ => 64 * (k : ℝ) ^ 3 * ((9 / 10 : ℝ) ^ k + (4 / 5 : ℝ) ^ k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) ^ 3 * (9 / 10 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa [Real.rpow_natCast] using tendsto_pow_const_mul_const_pow_of_lt_one 3 (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num)
      have h2 : Tendsto (fun k : ℕ => (k : ℝ) ^ 3 * (4 / 5 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa [Real.rpow_natCast] using tendsto_pow_const_mul_const_pow_of_lt_one 3 (r := (4 / 5 : ℝ)) (by norm_num) (by norm_num)
      simpa [mul_add, mul_assoc] using (h1.add h2).const_mul 64
    -- Term 3: eventually bounded by `10000 / k^3 → 0`
    have hdom' : ∀ᶠ k : ℕ in atTop,
        2 * ((k : ℝ) * (Rfn k) ^ 2) *
          ((9 / 10 : ℝ) ^ k + (4 / 5 : ℝ) ^ k +
            (Mfn k : ℝ) * Real.exp (-(k : ℝ) * ((δfn k / 8) / 2) * Real.exp (-(2 * Rfn k + 1)))) ≤
        64 * (k : ℝ) ^ 3 * ((9 / 10 : ℝ) ^ k + (4 / 5 : ℝ) ^ k) + 10000 / (k : ℝ) ^ 3 := by
      filter_upwards [hlog_small, hlog_quarter, Filter.eventually_ge_atTop 4] with k hls hlq hk4
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
      have hlogk_le : Real.log (k : ℝ) ≤ (k : ℝ) := by linarith [Real.log_le_sub_one_of_pos hkpos]
      have hR_le : Rfn k ≤ 4 * (k : ℝ) := by
        dsimp [Rfn]; linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + Real.log (k : ℝ))]
      have hR_nn : 0 ≤ Rfn k := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
      have hpart12 : 2 * ((k : ℝ) * (Rfn k) ^ 2) * ((9 / 10 : ℝ) ^ k + (4 / 5 : ℝ) ^ k) ≤
          64 * (k : ℝ) ^ 3 * ((9 / 10 : ℝ) ^ k + (4 / 5 : ℝ) ^ k) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (Rfn k) ^ 2 ≤ (4 * (k : ℝ)) ^ 2 := sq_le_sq' (by linarith) hR_le
        nlinarith
      have h1log_le : 1 + Real.log (k : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 40 : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
        linarith
      have hpow10 : (1 + Real.log (k : ℝ)) ^ 10 ≤ 2 ^ 10 * (k : ℝ) ^ (1 / 4 : ℝ) := by
        calc (1 + Real.log (k : ℝ)) ^ 10 ≤ (2 * (k : ℝ) ^ (1 / 40 : ℝ)) ^ 10 :=
              pow_le_pow_left₀ (by linarith) h1log_le 10
          _ = 2 ^ 10 * ((k : ℝ) ^ (1 / 40 : ℝ)) ^ 10 := mul_pow _ _ 10
          _ = 2 ^ 10 * (k : ℝ) ^ (1 / 4 : ℝ) := by
              congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
      have hexp2R : Real.exp (-(2 * Rfn k + 1)) = (Real.exp 1 * (1 + Real.log (k : ℝ)) ^ 8)⁻¹ := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
          show 2 * Rfn k = ((8 : ℕ) : ℝ) * Real.log (1 + Real.log (k : ℝ)) by dsimp [Rfn]; ring,
          Real.exp_nat_mul, Real.exp_log (by linarith), mul_inv, mul_comm]
      have hexp_ge : 10 * Real.log (k : ℝ) ≤ (k : ℝ) * ((δfn k / 8) / 2) * Real.exp (-(2 * Rfn k + 1)) := by
        rw [hexp2R]; dsimp only [δfn]
        have hsqrt_eq : (k : ℝ) / Real.sqrt (k : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          conv_lhs => arg 1; rw [← Real.rpow_one (k : ℝ)]
          rw [← Real.rpow_sub hkpos]; norm_num
        have halg : (k : ℝ) * ((1 / (Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 2) / 8) / 2) *
              (Real.exp 1 * (1 + Real.log (k : ℝ)) ^ 8)⁻¹ =
            (k : ℝ) ^ (1 / 2 : ℝ) / (16 * Real.exp 1 * (1 + Real.log (k : ℝ)) ^ 10) := by
          rw [← hsqrt_eq]; field_simp [(Real.sqrt_pos.mpr hkpos).ne', (by linarith : (0 : ℝ) < 1 + Real.log (k : ℝ)).ne', (Real.exp_pos 1).ne']; ring
        rw [halg, le_div_iff₀ (by positivity)]
        have hsplit : (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hkpos]; norm_num
        rw [hsplit]
        calc 10 * Real.log (k : ℝ) * (16 * Real.exp 1 * (1 + Real.log (k : ℝ)) ^ 10)
            ≤ 10 * Real.log (k : ℝ) * (16 * Real.exp 1 * (2 ^ 10 * (k : ℝ) ^ (1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow10 (by positivity)) (by positivity)
          _ = ((16 * Real.exp 1 * 2 ^ 10 * 10) * Real.log (k : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ) := by ring
          _ ≤ (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hlq (Real.rpow_nonneg hkpos.le _)
      have hexp_le : Real.exp (-(k : ℝ) * ((δfn k / 8) / 2) * Real.exp (-(2 * Rfn k + 1))) ≤ ((k : ℝ) ^ 10)⁻¹ := by
        have h1 : Real.exp (-(k : ℝ) * ((δfn k / 8) / 2) * Real.exp (-(2 * Rfn k + 1))) ≤ Real.exp (-(10 * Real.log (k : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-(10 * Real.log (k : ℝ))) = ((k : ℝ) ^ 10)⁻¹ := by
          rw [Real.exp_neg, show (10 : ℝ) * Real.log (k : ℝ) = ((10 : ℕ) : ℝ) * Real.log (k : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hkpos]
        exact h1.trans_eq h2
      have hM_le : (Mfn k : ℝ) ≤ 300 * (k : ℝ) ^ 4 := by
        have h1 : (Mfn k : ℝ) ≤ (2 * Rfn k + 1) / (δfn k / 8) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have h2 : (2 * Rfn k + 1) / (δfn k / 8) = 8 * (2 * Rfn k + 1) * Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 2 := by
          dsimp [δfn]; field_simp [(Real.sqrt_pos.mpr hkpos).ne', (by linarith : (0 : ℝ) < 1 + Real.log (k : ℝ)).ne']
        rw [h2] at h1
        have hsqk : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by rw [Real.sqrt_le_left hkpos.le]; nlinarith
        have h1lk : 1 + Real.log (k : ℝ) ≤ 2 * (k : ℝ) := by linarith
        have h2R1 : 2 * Rfn k + 1 ≤ 9 * (k : ℝ) := by linarith
        have hprod1 : 8 * (2 * Rfn k + 1) * Real.sqrt (k : ℝ) ≤ 72 * (k : ℝ) ^ 2 := by nlinarith
        have hprod2 : (1 + Real.log (k : ℝ)) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
        have hk4_ge1 : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
        nlinarith [mul_le_mul hprod1 hprod2 (by positivity) (by positivity)]
      have hpart3 : 2 * ((k : ℝ) * (Rfn k) ^ 2) *
            ((Mfn k : ℝ) * Real.exp (-(k : ℝ) * ((δfn k / 8) / 2) * Real.exp (-(2 * Rfn k + 1)))) ≤
          10000 / (k : ℝ) ^ 3 := by
        have hkR2 : 2 * ((k : ℝ) * (Rfn k) ^ 2) ≤ 32 * (k : ℝ) ^ 3 := by
          have : (Rfn k) ^ 2 ≤ (4 * (k : ℝ)) ^ 2 := sq_le_sq' (by linarith) hR_le
          nlinarith
        have hprod3 : (Mfn k : ℝ) * Real.exp (-(k : ℝ) * ((δfn k / 8) / 2) * Real.exp (-(2 * Rfn k + 1))) ≤
            300 * (k : ℝ) ^ 4 * ((k : ℝ) ^ 10)⁻¹ :=
          mul_le_mul hM_le hexp_le (Real.exp_pos _).le (by positivity)
        calc 2 * ((k : ℝ) * (Rfn k) ^ 2) *
              ((Mfn k : ℝ) * Real.exp (-(k : ℝ) * ((δfn k / 8) / 2) * Real.exp (-(2 * Rfn k + 1))))
            ≤ (32 * (k : ℝ) ^ 3) * (300 * (k : ℝ) ^ 4 * ((k : ℝ) ^ 10)⁻¹) :=
              mul_le_mul hkR2 hprod3 (by positivity) (by positivity)
          _ = 9600 / (k : ℝ) ^ 3 := by field_simp [hkpos.ne']; ring
          _ ≤ 10000 / (k : ℝ) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have hdom_tend : Tendsto (fun k : ℕ => 64 * (k : ℝ) ^ 3 * ((9 / 10 : ℝ) ^ k + (4 / 5 : ℝ) ^ k) +
        10000 / (k : ℝ) ^ 3) atTop (𝓝 0) := by
      have h3 : Tendsto (fun k : ℕ => 10000 / (k : ℝ) ^ 3) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa using hgeom.add h3
    refine squeeze_zero' ?_ hdom' hdom_tend
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have : 0 ≤ Rfn k := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ) ≤ (k : ℝ))]))
    positivity
  obtain ⟨k₀, hk₀⟩ := (Filter.eventually_atTop.mp (hTend.eventually (ge_mem_nhds zero_lt_one)))
  refine ⟨max k₀ 2, le_max_right _ _, fun k hk _ => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hkk0 : k₀ ≤ k := le_trans (le_max_left _ _) hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hn1 : 1 ≤ n := by omega
  have hkpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hlogk_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  have hR_pos : 0 < Rfn (n + 1) := mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hδ_pos : 0 < δfn (n + 1) := by dsimp [δfn]; positivity
  filter_upwards [discrete_to_continuous_gap hk2 hR_pos hδ_pos] with N hN_disc hN
  refine (hN_disc hN).trans ?_
  -- Apply `exp_simplex_identity` with `n`
  let Pev : (Fin (n + 1) → ℝ) → Prop := fun g =>
    ¬GapGood (n + 1) (Nat.succ_pos n) (Rfn (n + 1)) (δfn (n + 1) / 2)
      (fun i => min (((n + 1 : ℕ) : ℝ) * g i) (Rfn (n + 1)))
  have hsimp : (unifN (n + 1)) {v : Fin (n + 1) → ℝ | (∀ i, 0 < v i ∧ v i < 1) ∧ Pev (circGaps (Nat.succ_pos n) v)} =
      (Measure.pi (fun _ : Fin (n + 1) => exp1))
        {x : Fin (n + 1) → ℝ | (∀ i, 0 < x i) ∧ Pev (fun i => x i / ∑ j : Fin (n + 1), x j)} := by
    refine exp_simplex_identity (P := Pev) hn1 ?_ ?_
    · exact ((measurable_pi_iff.mpr fun i => (measurable_const.mul (measurable_pi_apply i)).min measurable_const)
        (measurableSet_GapGood (Nat.succ_pos n) (Rfn (n + 1)) (δfn (n + 1) / 2))).compl
    · intro g σ
      have hrew : (fun i => min (((n + 1 : ℕ) : ℝ) * (g ∘ σ) i) (Rfn (n + 1))) =
          (fun i => min (((n + 1 : ℕ) : ℝ) * g i) (Rfn (n + 1))) ∘ σ := rfl
      dsimp only [Pev]; rw [hrew, GapGood_perm]
  change 2 * ((unifN (n + 1)) {v : Fin (n + 1) → ℝ | (∀ i, 0 < v i ∧ v i < 1) ∧ Pev (circGaps (Nat.succ_pos n) v)}).toReal ≤ _
  rw [hsimp]
  have hbound : ((Measure.pi (fun _ : Fin (n + 1) => exp1))
      {x : Fin (n + 1) → ℝ | (∀ i, 0 < x i) ∧ Pev (fun i => x i / ∑ j : Fin (n + 1), x j)}).toReal ≤
      (9 / 10 : ℝ) ^ (n + 1) + (4 / 5 : ℝ) ^ (n + 1) +
        (Mfn (n + 1) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * ((δfn (n + 1) / 8) / 2) * Real.exp (-(2 * Rfn (n + 1) + 1))) :=
    exp_gap_bad_bound hk2
  have hsmall := hk₀ (n + 1) hkk0
  have h2 := mul_le_mul_of_nonneg_left hbound zero_le_two
  refine h2.trans ?_
  change _ ≤ 1 / (((n + 1 : ℕ) : ℝ) * (Rfn (n + 1)) ^ 2)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * (Rfn (n + 1)) ^ 2)]
  linarith

/-! ### Final assembly: `‖H_Nk F₀‖₂ ≤ B / k` → Nash inequality → `norm t f ≤ C / (1 + t)` -/

lemma big_circle_pointwise_bound {k N : ℕ} (hk2 : 2 ≤ k) (hN : 0 < N)
    (π : G N) (y : Fin k ↪ Fin N) :
    let hk : 1 ≤ k := by omega
    let R : ℝ := 4 * Real.log (1 + Real.log (k : ℝ))
    let δ : ℝ := 1 / (Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 2)
    let m₀ : ℕ := Nat.floor (8 * Real.log (k : ℝ))
    ∑ i : Fin k,
      ((k : ℝ) * ((retTime (layoutPerm π) y (Tuple.sort (retTime (layoutPerm π) y) i) : ℝ) / (N : ℝ)) -
       (k : ℝ) * ((retTime (gammaN N hN) y (Tuple.sort (retTime (gammaN N hN) y) i) : ℝ) / (N : ℝ))) ^ 2 ≤
    2 * (256 + ((k : ℝ) * R ^ 2) *
        ((if m₀ < (Finset.univ.filter (isTail π y)).card then (1 : ℝ) else 0) +
         (if ¬GapGood k hk R δ (fun i => min ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ))) R)
          then (1 : ℝ) else 0))) +
    4 * ∑ i : Fin k, (if isTail π y i then
        (max 0 ((k : ℝ) * ((retTime (layoutPerm π) y i : ℝ) / (N : ℝ)) - R)) ^ 2 +
        (max 0 ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ)) - R)) ^ 2
      else 0) := by
  intro hk R δ m₀
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hR_pos : 0 < R := mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hδ_pos : 0 < δ := by positivity
  let a : Fin k → ℝ := fun i => (k : ℝ) * ((retTime (layoutPerm π) y i : ℝ) / (N : ℝ))
  let b : Fin k → ℝ := fun i => (k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ))
  let a' : Fin k → ℝ := fun i => min (a i) R
  let b' : Fin k → ℝ := fun i => min (b i) R
  let atail : Fin k → ℝ := fun i => max 0 (a i - R)
  let btail : Fin k → ℝ := fun i => max 0 (b i - R)
  have ha_sort : ∀ i : Fin k, (k : ℝ) * ((retTime (layoutPerm π) y (Tuple.sort (retTime (layoutPerm π) y) i) : ℝ) / (N : ℝ)) =
      a (Tuple.sort a i) := fun i => by
    have hmono : Monotone (fun n : ℕ => (k : ℝ) * ((n : ℝ) / (N : ℝ))) := fun m₁ m₂ h =>
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hNR.le) hkpos.le
    let l1 := List.ofFn (fun j => a (Tuple.sort (retTime (layoutPerm π) y) j))
    let l2 := List.ofFn (fun j => a (Tuple.sort a j))
    have hp : l1.Perm l2 := (Equiv.Perm.ofFn_comp_perm _ a).trans (Equiv.Perm.ofFn_comp_perm _ a).symm
    have heq := hp.eq_of_pairwise (fun _ _ _ _ x z => le_antisymm x z)
      (List.pairwise_iff_getElem.mpr fun p q _ _ hpq => by
        simp only [l1, List.getElem_ofFn, a]
        exact hmono (Tuple.monotone_sort (retTime (layoutPerm π) y) (Fin.mk_le_mk.mpr hpq.le)))
      (List.pairwise_iff_getElem.mpr fun p q _ _ hpq => by
        simp only [l2, List.getElem_ofFn]; exact Tuple.monotone_sort a (Fin.mk_le_mk.mpr hpq.le))
    have hi := congrArg (fun l : List ℝ => l[i.val]?) heq
    simpa [l1, l2, a, i.isLt] using hi
  have hb_sort : ∀ i : Fin k, (k : ℝ) * ((retTime (gammaN N hN) y (Tuple.sort (retTime (gammaN N hN) y) i) : ℝ) / (N : ℝ)) =
      b (Tuple.sort b i) := fun i => by
    have hmono : Monotone (fun n : ℕ => (k : ℝ) * ((n : ℝ) / (N : ℝ))) := fun m₁ m₂ h =>
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hNR.le) hkpos.le
    let l1 := List.ofFn (fun j => b (Tuple.sort (retTime (gammaN N hN) y) j))
    let l2 := List.ofFn (fun j => b (Tuple.sort b j))
    have hp : l1.Perm l2 := (Equiv.Perm.ofFn_comp_perm _ b).trans (Equiv.Perm.ofFn_comp_perm _ b).symm
    have heq := hp.eq_of_pairwise (fun _ _ _ _ x z => le_antisymm x z)
      (List.pairwise_iff_getElem.mpr fun p q _ _ hpq => by
        simp only [l1, List.getElem_ofFn, b]
        exact hmono (Tuple.monotone_sort (retTime (gammaN N hN) y) (Fin.mk_le_mk.mpr hpq.le)))
      (List.pairwise_iff_getElem.mpr fun p q _ _ hpq => by
        simp only [l2, List.getElem_ofFn]; exact Tuple.monotone_sort b (Fin.mk_le_mk.mpr hpq.le))
    have hi := congrArg (fun l : List ℝ => l[i.val]?) heq
    simpa [l1, l2, b, i.isLt] using hi
  simp_rw [ha_sort, hb_sort]
  have hdecomp : ∀ i : Fin k, (a (Tuple.sort a i) - b (Tuple.sort b i)) ^ 2 ≤
      2 * (a' (Tuple.sort a' i) - b' (Tuple.sort b' i)) ^ 2 +
      2 * (atail (Tuple.sort atail i) - btail (Tuple.sort btail i)) ^ 2 := fun i => by
    have ha_id : a (Tuple.sort a i) = a' (Tuple.sort a' i) + atail (Tuple.sort atail i) := by
      have h1 := sort_comp_monotone (f := fun t => min t R) (fun p q h => min_le_min h le_rfl) a i
      have h2 := sort_comp_monotone (f := fun t => max 0 (t - R)) (fun p q h => max_le_max le_rfl (sub_le_sub_right h R)) a i
      change a (Tuple.sort a i) = ((fun t => min t R) ∘ a) (Tuple.sort ((fun t => min t R) ∘ a) i) +
        ((fun t => max 0 (t - R)) ∘ a) (Tuple.sort ((fun t => max 0 (t - R)) ∘ a) i)
      rw [← h1, ← h2]
      by_cases hle : a (Tuple.sort a i) ≤ R
      · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
      · push Not at hle; rw [min_eq_right hle.le, max_eq_right (by linarith)]; ring
    have hb_id : b (Tuple.sort b i) = b' (Tuple.sort b' i) + btail (Tuple.sort btail i) := by
      have h1 := sort_comp_monotone (f := fun t => min t R) (fun p q h => min_le_min h le_rfl) b i
      have h2 := sort_comp_monotone (f := fun t => max 0 (t - R)) (fun p q h => max_le_max le_rfl (sub_le_sub_right h R)) b i
      change b (Tuple.sort b i) = ((fun t => min t R) ∘ b) (Tuple.sort ((fun t => min t R) ∘ b) i) +
        ((fun t => max 0 (t - R)) ∘ b) (Tuple.sort ((fun t => max 0 (t - R)) ∘ b) i)
      rw [← h1, ← h2]
      by_cases hle : b (Tuple.sort b i) ≤ R
      · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
      · push Not at hle; rw [min_eq_right hle.le, max_eq_right (by linarith)]; ring
    rw [ha_id, hb_id]; nlinarith [sq_nonneg ((a' (Tuple.sort a' i) - b' (Tuple.sort b' i)) -
      (atail (Tuple.sort atail i) - btail (Tuple.sort btail i)))]
  have hsplit_sum : ∑ i : Fin k, (a (Tuple.sort a i) - b (Tuple.sort b i)) ^ 2 ≤
      2 * ∑ i : Fin k, (a' (Tuple.sort a' i) - b' (Tuple.sort b' i)) ^ 2 +
      2 * ∑ i : Fin k, (atail (Tuple.sort atail i) - btail (Tuple.sort btail i)) ^ 2 :=
    (Finset.sum_le_sum fun i _ => hdecomp i).trans_eq (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have htail_bd : ∑ i : Fin k, (atail (Tuple.sort atail i) - btail (Tuple.sort btail i)) ^ 2 ≤
      2 * ∑ i : Fin k, (if isTail π y i then (atail i) ^ 2 + (btail i) ^ 2 else 0) := by
    refine (rearrangement_sq_le atail btail).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases ht : isTail π y i
    · rw [ite_eq_left ht]; nlinarith [sq_nonneg (atail i + btail i)]
    · rw [ite_eq_right ht, mul_zero]
      have heq : a i = b i := by dsimp [a, b]; rw [retTime_eq_of_not_isTail hN π y i ht]
      simp [atail, btail, heq]
  have htrunc_bd : ∑ i : Fin k, (a' (Tuple.sort a' i) - b' (Tuple.sort b' i)) ^ 2 ≤
      256 + ((k : ℝ) * R ^ 2) *
        ((if m₀ < (Finset.univ.filter (isTail π y)).card then (1 : ℝ) else 0) +
         (if ¬GapGood k hk R δ b' then (1 : ℝ) else 0)) := by
    have ha'_bd : ∀ i : Fin k, 0 ≤ a' i ∧ a' i ≤ R := fun i => ⟨le_min (by dsimp [a]; positivity) hR_pos.le, min_le_right _ _⟩
    have hb'_bd : ∀ i : Fin k, 0 ≤ b' i ∧ b' i ≤ R := fun i => ⟨le_min (by dsimp [b]; positivity) hR_pos.le, min_le_right _ _⟩
    by_cases hgood : (Finset.univ.filter (isTail π y)).card ≤ m₀ ∧ GapGood k hk R δ b'
    · have hdiff_sub : (Finset.univ.filter fun i : Fin k => a' i ≠ b' i) ⊆ Finset.univ.filter (isTail π y) := fun i hi => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hnt
        exact (Finset.mem_filter.mp hi).2 (by dsimp [a', b', a, b]; rw [retTime_eq_of_not_isTail hN π y i hnt])
      have hcard_le : (Finset.univ.filter fun i : Fin k => a' i ≠ b' i).card ≤ m₀ :=
        (Finset.card_le_card hdiff_sub).trans hgood.1
      have hrs := rank_shift_trunc_bound hk hR_pos.le hδ_pos.le a' b' ha'_bd hb'_bd hcard_le
        hgood.2.1 hgood.2.2.1 hgood.2.2.2
      have h256 : (k : ℝ) * (((m₀ : ℝ) + 1) * δ) ^ 2 ≤ 256 := by
        have hm0_le : (m₀ : ℝ) + 1 ≤ 8 * (1 + Real.log (k : ℝ)) := by
          have : (m₀ : ℝ) ≤ 8 * Real.log (k : ℝ) := Nat.floor_le (by positivity)
          linarith
        have h1 : ((m₀ : ℝ) + 1) * δ ≤ 8 / Real.sqrt (k : ℝ) := by
          dsimp [δ]
          have hle1 : 1 ≤ 1 + Real.log (k : ℝ) := by linarith
          calc ((m₀ : ℝ) + 1) * (1 / (Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 2))
              ≤ (8 * (1 + Real.log (k : ℝ))) * (1 / (Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 2)) :=
                mul_le_mul_of_nonneg_right hm0_le (by positivity)
            _ = 8 / (Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ))) := by
                field_simp [(Real.sqrt_pos.mpr hkpos).ne', (by linarith : (0 : ℝ) < 1 + Real.log (k : ℝ)).ne']
            _ ≤ 8 / Real.sqrt (k : ℝ) := div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hkpos) (by nlinarith [Real.sqrt_pos.mpr hkpos])
        have hsq : (((m₀ : ℝ) + 1) * δ) ^ 2 ≤ (8 / Real.sqrt (k : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith [mul_nonneg (by positivity : 0 ≤ (m₀ : ℝ) + 1) hδ_pos.le]) h1
        calc (k : ℝ) * (((m₀ : ℝ) + 1) * δ) ^ 2 ≤ (k : ℝ) * (8 / Real.sqrt (k : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq hkpos.le
          _ = 64 := by rw [div_pow, Real.sq_sqrt hkpos.le]; field_simp [hkpos.ne']; ring
          _ ≤ 256 := by norm_num
      have hnn : 0 ≤ ((k : ℝ) * R ^ 2) * ((if m₀ < (Finset.univ.filter (isTail π y)).card then (1 : ℝ) else 0) +
          (if ¬GapGood k hk R δ b' then (1 : ℝ) else 0)) := by
        refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;> split_ifs <;> norm_num
      linarith
    · have htriv : ∑ i : Fin k, (a' (Tuple.sort a' i) - b' (Tuple.sort b' i)) ^ 2 ≤ (k : ℝ) * R ^ 2 := by
        have hpt : ∀ i : Fin k, (a' (Tuple.sort a' i) - b' (Tuple.sort b' i)) ^ 2 ≤ R ^ 2 := fun i => by
          have h1 := ha'_bd (Tuple.sort a' i); have h2 := hb'_bd (Tuple.sort b' i)
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (a' (Tuple.sort a' i) - b' (Tuple.sort b' i))]) (abs_le.mpr ⟨by linarith, by linarith⟩)
        exact (Finset.sum_le_sum fun i _ => hpt i).trans_eq (by simp)
      have hone : (1 : ℝ) ≤ (if m₀ < (Finset.univ.filter (isTail π y)).card then (1 : ℝ) else 0) +
          (if ¬GapGood k hk R δ b' then (1 : ℝ) else 0) := by
        rw [not_and_or, not_le] at hgood
        rcases hgood with h1 | h2
        · rw [ite_eq_left h1]; split_ifs <;> linarith
        · rw [ite_eq_left h2]; split_ifs <;> linarith
      have hmul : (k : ℝ) * R ^ 2 ≤ ((k : ℝ) * R ^ 2) * ((if m₀ < (Finset.univ.filter (isTail π y)).card then (1 : ℝ) else 0) +
          (if ¬GapGood k hk R δ b' then (1 : ℝ) else 0)) := le_mul_of_one_le_right (by positivity) hone
      linarith
  linarith

lemma H_Nk_L2_decay_all :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k : ℕ, 1 ≤ k →
      ∀ᶠ N : ℕ in atTop, ∀ (f : Y → ℝ), bl f →
        let F₀ : G N → ℝ := fun π => f (PN N π) - EN (f ∘ PN N)
        innerN (H_Nk k F₀) (H_Nk k F₀) ≤ (B / (k : ℝ)) ^ 2 := by
  obtain ⟨k₀, hk₀2, hk₀_gap⟩ := gap_bad_prob_asymptotic
  let B : ℝ := max 100 (2 * (k₀ : ℝ))
  have hB1 : 1 ≤ B := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨B, hB1, fun k hk => ?_⟩
  by_cases hkk0 : k < k₀
  · -- Small `k < k₀`: trivial bound `|H_Nk k F₀| ≤ 2 ≤ B / k`
    filter_upwards [Filter.eventually_ge_atTop k] with N hNk f hf
    intro F₀
    have hF₀_bd : ∀ π : G N, |F₀ π| ≤ 2 := fun π => by
      dsimp only [F₀]
      have h1 : |f (PN N π)| ≤ 1 := hf.1 _
      have h2 : |EN (f ∘ PN N)| ≤ 1 := by
        rw [EN, abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N)))]
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun σ _ => hf.1 (PN N σ))) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero N))]
      rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
    have hHNk_bd : ∀ π : G N, |H_Nk k F₀ π| ≤ 2 := fun π => by
      have hc : (0 : ℝ) < (Fintype.card (Fin k ↪ Fin N) : ℝ) := Nat.cast_pos.mpr (card_emb_pos hNk)
      have hfpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hterm : ∀ x : Fin k ↪ Fin N, |H_Nk_fixed x F₀ π| ≤ 2 := fun x => by
        unfold H_Nk_fixed
        rw [abs_mul, abs_of_pos (inv_pos.mpr hfpos)]
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun σ _ => hF₀_bd _)) (inv_nonneg.mpr hfpos.le)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hfpos.ne']
      unfold H_Nk
      rw [abs_mul, abs_of_pos (inv_pos.mpr hc)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun x _ => hterm x)) (inv_nonneg.mpr hc.le)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc.ne']
    have h4 : innerN (H_Nk k F₀) (H_Nk k F₀) ≤ 4 := by
      refine (EN_mono fun π => ?_).trans_eq (EN_const 4)
      rw [← sq, ← sq_abs]
      have h1 := hHNk_bd π
      nlinarith [abs_nonneg (H_Nk k F₀ π)]
    have h2le : (2 : ℝ) ≤ B / (k : ℝ) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      rw [le_div_iff₀ hkpos]
      have hkle : (k : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr hkk0.le
      have hB2 : 2 * (k₀ : ℝ) ≤ B := le_max_right _ _
      linarith
    exact h4.trans (by nlinarith)
  · -- Large `k ≥ k₀`: combine `H_Nk_var_le_coupling` + `E_untouched_sq_le` + truncation + tails + gap bound!
    push Not at hkk0
    have hk2 : 2 ≤ k := le_trans hk₀2 hkk0
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    let R : ℝ := 4 * Real.log (1 + Real.log (k : ℝ))
    let δ : ℝ := 1 / (Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 2)
    let m₀ : ℕ := Nat.floor (8 * Real.log (k : ℝ))
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hR_pos : 0 < R := mul_pos (by norm_num) (Real.log_pos (by linarith))
    filter_upwards [hk₀_gap k hkk0 hk, Filter.eventually_ge_atTop (2 * k)] with N hgap hN2k f hf
    intro F₀
    have hN : 0 < N := by omega
    have hkN : k ≤ N := by omega
    have hc_pos : (0 : ℝ) < (Fintype.card (Fin k ↪ Fin N) : ℝ) := Nat.cast_pos.mpr (card_emb_pos hkN)
    have hcoup := H_Nk_var_le_coupling hk hkN hf
    have hU2 := E_untouched_sq_le hk hkN
    have hper_πy : ∀ (π : G N) (y : Fin k ↪ Fin N),
        ∑ i : Fin k,
          ((k : ℝ) * ((retTime (layoutPerm π) y (Tuple.sort (retTime (layoutPerm π) y) i) : ℝ) / (N : ℝ)) -
           (k : ℝ) * ((retTime (gammaN N hN) y (Tuple.sort (retTime (gammaN N hN) y) i) : ℝ) / (N : ℝ))) ^ 2 ≤
        2 * (256 + ((k : ℝ) * R ^ 2) *
            ((if m₀ < (Finset.univ.filter (isTail π y)).card then (1 : ℝ) else 0) +
             (if ¬GapGood k hk R δ (fun i => min ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ))) R)
              then (1 : ℝ) else 0))) +
        4 * ∑ i : Fin k, (if isTail π y i then
            (max 0 ((k : ℝ) * ((retTime (layoutPerm π) y i : ℝ) / (N : ℝ)) - R)) ^ 2 +
            (max 0 ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ)) - R)) ^ 2
          else 0) := fun π y => big_circle_pointwise_bound hk2 hN π y
    -- Average `hper_πy` over `y` and `π`
    have hE_diff : EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
          ((k : ℝ) * ((retTime (layoutPerm π) y (Tuple.sort (retTime (layoutPerm π) y) i) : ℝ) / (N : ℝ)) -
           (k : ℝ) * ((retTime (gammaN N hN) y (Tuple.sort (retTime (gammaN N hN) y) i) : ℝ) / (N : ℝ))) ^ 2) ≤
        15000 := by
      have havg_π : ∀ π : G N,
          ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            ((k : ℝ) * ((retTime (layoutPerm π) y (Tuple.sort (retTime (layoutPerm π) y) i) : ℝ) / (N : ℝ)) -
             (k : ℝ) * ((retTime (gammaN N hN) y (Tuple.sort (retTime (gammaN N hN) y) i) : ℝ) / (N : ℝ))) ^ 2 ≤
          512 + 2 * ((k : ℝ) * R ^ 2) * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
            ∑ y : Fin k ↪ Fin N, if m₀ < (Finset.univ.filter (isTail π y)).card then (1 : ℝ) else 0) +
          2 * ((k : ℝ) * R ^ 2) * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
            ∑ y : Fin k ↪ Fin N, if ¬GapGood k hk R δ (fun i => min ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ))) R)
              then (1 : ℝ) else 0) +
          4 * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            if isTail π y i then (max 0 ((k : ℝ) * ((retTime (layoutPerm π) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) +
          4 * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            if isTail π y i then (max 0 ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) := fun π => by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hper_πy π y) (by positivity)).trans_eq ?_
        have hite_add : ∀ y : Fin k ↪ Fin N,
            ∑ i : Fin k, (if isTail π y i then
                (max 0 ((k : ℝ) * ((retTime (layoutPerm π) y i : ℝ) / (N : ℝ)) - R)) ^ 2 +
                (max 0 ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) =
            (∑ i : Fin k, if isTail π y i then (max 0 ((k : ℝ) * ((retTime (layoutPerm π) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) +
            (∑ i : Fin k, if isTail π y i then (max 0 ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) := fun y => by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        simp_rw [hite_add, mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        have hne : (Fintype.card (Fin k ↪ Fin N) : ℝ) ≠ 0 := hc_pos.ne'
        generalize ∑ y : Fin k ↪ Fin N, (if m₀ < (Finset.univ.filter (isTail π y)).card then (1 : ℝ) else 0) = S1
        generalize ∑ y : Fin k ↪ Fin N, (if ¬GapGood k hk R δ (fun i => min ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ))) R) then (1 : ℝ) else 0) = S2
        generalize ∑ y : Fin k ↪ Fin N, ∑ i : Fin k, (if isTail π y i then (max 0 ((k : ℝ) * ((retTime (layoutPerm π) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) = S3
        generalize ∑ y : Fin k ↪ Fin N, ∑ i : Fin k, (if isTail π y i then (max 0 ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) = S4
        field_simp [hne]; ring
      refine (EN_mono havg_π).trans ?_
      rw [EN_add, EN_add, EN_add, EN_add, EN_const, EN_const]
      have hP1 := P_hit_gt_le hk2 hkN
      have hP2 := hgap hN
      have hTa := E_tail_a_le hk2 hN2k
      have hTb := E_tail_b_le hk2 hN2k
      dsimp only at hP1 hTa hTb
      have hR_le : R ≤ 4 * (k : ℝ) := by
        have h1 : Real.log (k : ℝ) ≤ (k : ℝ) - 1 := Real.log_le_sub_one_of_pos hkpos
        have h2 : Real.log (1 + Real.log (k : ℝ)) ≤ (1 + Real.log (k : ℝ)) - 1 :=
          Real.log_le_sub_one_of_pos (by linarith)
        dsimp [R]; linarith
      have hT1 : 2 * ((k : ℝ) * R ^ 2) * (4 / (k : ℝ) ^ 4) ≤ 128 := by
        have : R ^ 2 ≤ 16 * (k : ℝ) ^ 2 := by nlinarith [hR_pos, hR_le]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        calc 2 * ((k : ℝ) * R ^ 2) * (4 / (k : ℝ) ^ 4)
            ≤ 2 * ((k : ℝ) * (16 * (k : ℝ) ^ 2)) * (4 / (k : ℝ) ^ 4) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hkpos.le) (by norm_num)) (by positivity)
          _ = 128 / (k : ℝ) := by field_simp [hkpos.ne']; ring
          _ ≤ 128 := by rw [div_le_iff₀ hkpos]; linarith
      have hT2 : 2 * ((k : ℝ) * R ^ 2) * (1 / ((k : ℝ) * R ^ 2)) = 2 := by
        field_simp [hkpos.ne', hR_pos.ne']
      have hexp1_le : Real.exp 1 ≤ 3 := by
        have := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
        rw [abs_le] at this; norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have h1 : EN (fun π : G N => 2 * ((k : ℝ) * R ^ 2) * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
          ∑ y : Fin k ↪ Fin N, if m₀ < (Finset.univ.filter (isTail π y)).card then (1 : ℝ) else 0)) ≤ 128 := by
        rw [EN_smul]
        exact (mul_le_mul_of_nonneg_left hP1 (by positivity)).trans hT1
      have h2 : 2 * ((k : ℝ) * R ^ 2) * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
          ∑ y : Fin k ↪ Fin N, if ¬GapGood k hk R δ (fun i => min ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ))) R)
            then (1 : ℝ) else 0) ≤ 2 :=
        (mul_le_mul_of_nonneg_left hP2 (by positivity)).trans_eq hT2
      have h3 : EN (fun π : G N => 4 * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
          if isTail π y i then (max 0 ((k : ℝ) * ((retTime (layoutPerm π) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0)) ≤ 384 := by
        rw [EN_smul]; nlinarith
      have h4 : EN (fun π : G N => 4 * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
          if isTail π y i then (max 0 ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0)) ≤ 7680 := by
        rw [EN_smul]; nlinarith
      linarith
    have h100 : (100 : ℝ) ≤ B := le_max_left _ _
    have htot : innerN (H_Nk k F₀) (H_Nk k F₀) ≤ 7506 / (k : ℝ) ^ 2 := by
      dsimp only at hcoup
      have h1 : (3 / 2 : ℝ) * EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
          ∑ y : Fin k ↪ Fin N, (((untouchedMultiset (layoutPerm π) y).sum : ℝ) / (N : ℝ)) ^ 2) ≤ 6 / (k : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hU2 (by norm_num : (0 : ℝ) ≤ 3 / 2); linarith [show (3 / 2 : ℝ) * (4 / (k : ℝ) ^ 2) = 6 / (k : ℝ) ^ 2 by ring]
      have h2 : (1 / (2 * (k : ℝ) ^ 2)) * EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
          ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            ((k : ℝ) * ((retTime (layoutPerm π) y (Tuple.sort (retTime (layoutPerm π) y) i) : ℝ) / (N : ℝ)) -
             (k : ℝ) * ((retTime (gammaN N hN) y (Tuple.sort (retTime (gammaN N hN) y) i) : ℝ) / (N : ℝ))) ^ 2) ≤
          7500 / (k : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hE_diff (by positivity : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) ^ 2))
        linarith [show (1 / (2 * (k : ℝ) ^ 2)) * 15000 = 7500 / (k : ℝ) ^ 2 by ring]
      linarith [hcoup, h1, h2, show 6 / (k : ℝ) ^ 2 + 7500 / (k : ℝ) ^ 2 = 7506 / (k : ℝ) ^ 2 by ring]
    refine htot.trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

lemma mixing_upper_bound {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → Y} (hUm : Measurable U) (hPm : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ n (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hP : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ f : Y → ℝ, bl f → Measurable f →
      Real.sqrt (∫ θ, (H t f (P θ) - ∫ θ', f (P θ') ∂ν) ^ 2 ∂ν) ≤ C / (1 + t) := by
  obtain ⟨B, hB1, hBdecay⟩ := H_Nk_L2_decay_all
  refine ⟨40 * B, by positivity, fun t ht f hf hfm => ?_⟩
  have htend := normN_tendsto_norm hUm hPm hu hlaw hP hf hfm ht
  refine le_of_tendsto htend ?_
  let Kmax : ℕ := Nat.ceil (1 + t) + 1
  have hall : ∀ᶠ N : ℕ in atTop, ∀ k ∈ Finset.Icc 1 Kmax,
      ∀ (g : Y → ℝ), bl g →
        let F₀ : G N → ℝ := fun π => g (PN N π) - EN (g ∘ PN N)
        innerN (H_Nk k F₀) (H_Nk k F₀) ≤ (B / (k : ℝ)) ^ 2 :=
    Filter.eventually_all_finset (Finset.Icc 1 Kmax) |>.mpr fun k hk => hBdecay k (Finset.mem_Icc.mp hk).1
  filter_upwards [hall, Filter.eventually_ge_atTop (max Kmax 2)] with N hdec hNge
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hNge
  have hNpos : 0 < N := by omega
  have hNK : Kmax ≤ N := le_trans (le_max_left _ _) hNge
  let F₀ : G N → ℝ := fun π => f (PN N π) - EN (f ∘ PN N)
  have hF₀_HN : ∀ π : G N, HN t F₀ π = HN t (f ∘ PN N) π - EN (f ∘ PN N) := fun π => by
    dsimp only [F₀]; rw [HN_sub hNpos, HN_const hNpos]; rfl
  have hF₀2 : innerN F₀ F₀ ≤ 4 := by
    refine (EN_mono fun π => ?_).trans_eq (EN_const 4)
    have h1 : |f (PN N π)| ≤ 1 := hf.1 _
    have h2 : |EN (f ∘ PN N)| ≤ 1 := by
      rw [EN, abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N)))]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun σ _ => hf.1 (PN N σ))) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero N))]
    have habs : |F₀ π| ≤ 2 := by dsimp [F₀]; rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
    rw [← sq, ← sq_abs]; nlinarith [abs_nonneg (F₀ π)]
  have hnash := nash_upper_finite hNpos hB1 ht hF₀2 H_Nk
    (fun k _ _ s => H_Nk_comm_HN hNpos k s F₀)
    (fun k hk1 hkmax u => H_Nk_dirichlet_le hk1 hN2 (le_trans hkmax hNK) u)
    (fun k hk1 hkmax => hdec k (Finset.mem_Icc.mpr ⟨hk1, hkmax⟩) f hf)
  rw [normN]
  have hrew : EN (fun π : G N => (HN t (f ∘ PN N) π - EN (f ∘ PN N)) ^ 2) = innerN (HN t F₀) (HN t F₀) := by
    simp only [innerN, hF₀_HN, sq]
  rw [hrew]; exact hnash

end TothMixing
end
