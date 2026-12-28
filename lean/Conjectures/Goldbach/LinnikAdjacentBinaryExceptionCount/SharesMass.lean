import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.Shares

/-! Integrability and stability of the off-prime cost under a change of roughness. -/
namespace AdjacentPair.Shares
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section

variable {d k : ℕ}

theorem continuous_complete : Continuous (complete (d := d)) := by
  rw [continuous_pi_iff]
  intro i
  induction i using Fin.lastCases with
  | last => simp [complete]; fun_prop
  | cast j => simp [complete]; fun_prop

theorem measurableSet_domain (s : ℝ) (d : ℕ) : MeasurableSet (domain s d) := by
  have h : ∀ i : Fin (d+1), Measurable (fun z : Fin d → ℝ => complete z i) :=
    fun i => ((continuous_apply i).comp continuous_complete).measurable
  change MeasurableSet {z : Fin d → ℝ |
    (∀ i j : Fin (d+1), i < j → complete z i < complete z j) ∧ (∀ i, s < complete z i)}
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (h i) (h j)
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (h i)

theorem mono_domain {s t : ℝ} (h : s ≤ t) (d : ℕ) : domain t d ⊆ domain s d :=
  fun _ hz => ⟨hz.1, fun i => h.trans_lt (hz.2 i)⟩

theorem mem_domain_box {s : ℝ} (hs : 0 ≤ s) {z : Fin d → ℝ} (hz : z ∈ domain s d) :
    z ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
  have hx : ∀ i, 0 ≤ complete z i := fun i => hs.trans (hz.2 i).le
  constructor
  · intro i
    simpa [complete] using hx i.castSucc
  · intro i
    have h := Finset.single_le_sum (f := complete z) (fun j _ => hx j)
      (mem_univ i.castSucc)
    rw [sum_complete] at h
    simpa [complete] using h

theorem volume_domain_ne_top {s : ℝ} (hs : 0 ≤ s) (d : ℕ) :
    volume (domain s d) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono fun _ hz => mem_domain_box hs hz)
    isCompact_Icc.measure_lt_top).ne

theorem measurable_marks (c : Column) : Measurable (marks (k := k) c) := by
  unfold marks
  refine Finset.measurable_fun_sum _ (fun t _ => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases h : c.n < k
  swap
  · simp [h]
  simp only [h, true_and, Column.contains, Function.comp_apply, Set.ofPred_forall]
  simp only [Set.ofPred_and]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (measurable_pi_apply (t i))).inter
    (measurableSet_le (measurable_pi_apply (t i)) measurable_const)

theorem measurable_score (cs : List Column) : Measurable (score (k := k) cs) := by
  induction cs with
  | nil =>
    rw [show score (k := k) [] = fun _ => 1 from funext score_nil]
    exact measurable_const
  | cons c cs ih =>
    simp only [show score (k := k) (c :: cs) =
      fun x => c.price * marks c x + score cs x from funext (score_cons cs c)]
    exact (measurable_const.mul (measurable_marks c)).add ih

theorem marks_bound (c : Column) (x : Fin k → ℝ) :
    |marks c x| ≤ (Fintype.card (Fin c.n ↪o Fin k) : ℝ) := by
  unfold marks
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_).trans ?_
  · intro t ht
    split <;> norm_num
  · simp

theorem score_bound (cs : List Column) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin k → ℝ, |score cs x| ≤ C := by
  induction cs with
  | nil => exact ⟨1, zero_le_one, fun x => by simp [score_nil]⟩
  | cons c cs ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨|c.price| * (Fintype.card (Fin c.n ↪o Fin k) : ℝ) + C, by positivity, ?_⟩
    intro x
    rw [score_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ (h x))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (marks_bound c x) (abs_nonneg _)

def density (cs : List Column) (z : Fin d → ℝ) : ℝ :=
  |score cs (complete z)| / ∏ i, complete z i

theorem measurable_density (cs : List Column) : Measurable (density (d := d) cs) := by
  refine ((measurable_score cs).comp continuous_complete.measurable).abs.div ?_
  exact Finset.measurable_fun_prod _ fun i _ =>
    ((continuous_apply i).comp continuous_complete).measurable

theorem prod_lower {s : ℝ} (hs : 0 < s) {z : Fin d → ℝ} (hz : z ∈ domain s d) :
    s^(d+1) ≤ ∏ i, complete z i := by
  have h := Finset.prod_le_prod₀ (s := (univ : Finset (Fin (d+1))))
    (f := fun _ => s) (g := complete z) (fun _ _ => hs.le) (fun i _ => (hz.2 i).le)
  simpa using h

theorem integrable_density {s : ℝ} (hs : 0 < s) (cs : List Column) (d : ℕ) :
    IntegrableOn (density cs) (domain s d) := by
  obtain ⟨C,hC,h⟩ := score_bound cs (d+1)
  have hconst : IntegrableOn (fun _ => C / s^(d+1)) (domain s d) :=
    integrableOn_const (volume_domain_ne_top hs.le d)
  refine hconst.mono' (measurable_density cs).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_domain s d)] with z hz
  have hp : 0 < s^(d+1) := by positivity
  rw [Real.norm_eq_abs, density, abs_div, abs_abs,
    abs_of_pos (hp.trans_le (prod_lower hs hz))]
  exact div_le_div₀ hC (h _) hp (prod_lower hs hz)

theorem mem_domain_iff {s : ℝ} {z : Fin (d+1) → ℝ} :
    z ∈ domain s (d+1) ↔ StrictMono (complete z) ∧ s < z 0 := by
  have he : complete z 0 = z 0 := by
    simpa using (show complete z (Fin.castSucc 0) = z 0 by simp [complete])
  constructor
  · intro hz
    exact ⟨hz.1, he ▸ hz.2 0⟩
  · rintro ⟨hm,hz⟩
    exact ⟨hm, fun i => (hz.trans_eq he.symm).trans_le (hm.monotone (Fin.zero_le i))⟩

theorem continuousAt_mass {s : ℝ} (hs : 0 < s) (cs : List Column) (hd : 0 < d) :
    ContinuousAt (fun t => mass t cs d) s := by
  obtain _ | d := d
  · omega
  have hm (t : ℝ) :
      mass t cs (d+1) = ∫ z, (domain t (d+1)).indicator (density cs) z :=
    (integral_indicator (measurableSet_domain t (d+1))).symm
  simp_rw [hm]
  apply tendsto_integral_filter_of_dominated_convergence
    ((domain (s/2) (d+1)).indicator (fun z => ‖density cs z‖))
  · exact Eventually.of_forall fun t => ((measurable_density cs).indicator
      (measurableSet_domain t _)).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds (show s/2 < s by linarith)] with t ht
    exact Eventually.of_forall fun z => by
      by_cases hz : z ∈ domain t (d+1)
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (mono_domain ht.le _ hz)]
      · rw [Set.indicator_of_notMem hz, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  · exact (integrable_indicator_iff (measurableSet_domain _ _)).mpr
      (integrable_density (half_pos hs) cs (d+1)).norm
  · have hne : ∀ᵐ z : Fin (d+1) → ℝ, z 0 ≠ s := by
      rw [volume_pi]
      exact Measure.ae_eval_ne _ _ _
    filter_upwards [hne] with z hz
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hz with h | h
    · filter_upwards [lt_mem_nhds h] with t ht
      simp [Set.indicator, mem_domain_iff, h.not_gt, ht.not_gt]
    · filter_upwards [gt_mem_nhds h] with t ht
      simp [Set.indicator, mem_domain_iff, h, ht]

theorem continuousAt_total {s : ℝ} (hs : 0 < s) (cs : List Column) :
    ContinuousAt (fun t => total t cs) s := by
  exact tendsto_finsetSum _ fun d hd => continuousAt_mass hs cs (mem_Icc.mp hd).1

theorem mass_nine (cs : List Column) : mass (1/9) cs 8 = 0 := by
  have hd : domain (1/9) 8 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have h := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (8+1))))
      univ_nonempty (f := fun _ => (1/9 : ℝ)) (g := complete z) (fun i _ => hz.2 i)
    rw [sum_complete] at h
    norm_num at h
  rw [mass, hd, setIntegral_empty]

theorem admitted_mono {δ ε : ℝ} {c : Column} (h : ε ≤ δ) (hc : admitted δ c) :
    admitted ε c := by
  obtain ⟨h1, h5, hx, hshort | ⟨t, ht, ht', hlong⟩⟩ := hc
  · exact ⟨h1, h5, hx, .inl fun x hcx => (add_le_add le_rfl h).trans (hshort x hcx)⟩
  refine ⟨h1, h5, hx, .inr ⟨t, ht, ht', ?_⟩⟩
  intro x hcx
  obtain ⟨hw, hw', hh, hh', hv, hl, hj, hmin⟩ := hlong x hcx
  exact ⟨(add_le_add le_rfl h).trans hw, (add_le_add le_rfl h).trans hw',
    h.trans hh, (add_le_add le_rfl h).trans hh', (add_le_add le_rfl h).trans hv,
    (add_le_add le_rfl h).trans hl, (add_le_add le_rfl h).trans hj,
    fun i hi => (add_le_add le_rfl h).trans (hmin i hi)⟩

/-- It suffices to control only the limiting roughness and dimensions 1 through 7. -/
theorem witness_of_endpoint (cs : List Column) {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ c ∈ cs, admitted δ c)
    (h : ∑ d ∈ Icc 1 7, mass (1/9) cs d < 1) : Witness := by
  have he : total (1/9) cs < 1 := by
    unfold total
    rw [show Icc 1 8 = insert 8 (Icc 1 7 : Finset ℕ) by decide, sum_insert (by decide),
      mass_nine, zero_add]
    exact h
  have he' := (continuousAt_total (by norm_num : (0:ℝ) < 1/9) cs).eventually (gt_mem_nhds he)
  obtain ⟨ε, hε, hm⟩ := Metric.eventually_nhds_iff.mp he'
  refine ⟨cs, min δ ε, lt_min hδ hε,
    fun c hmem => admitted_mono (min_le_left _ _) (hc c hmem), ?_⟩
  intro s hs
  apply hm
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1, min_le_right δ ε], by linarith [hs.2]⟩

end
end AdjacentPair.Shares
