import Mathlib
import Conjectures.TriangleLogSaving.Uv02.UVPoint

noncomputable section
namespace UVMeasure

open Filter UVPoint MeasureTheory
open scoped Topology ENNReal

lemma cast_abs_lt_one {a : ℤ} (h : |(a : ℝ)| < 1) : a = 0 := by
  by_contra ha
  have ha' : 1 ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  exact (not_le_of_gt h) ha'

lemma reduced {i j : J} (hi : Good i) (hj : Good j)
    (h : i.2.1 * j.1 = j.2.1 * i.1) : i.1 = j.1 ∧ i.2.1 = j.2.1 := by
  have ei := Int.isCoprime_iff_gcd_eq_one.mpr hi.2.2.1
  have ej := Int.isCoprime_iff_gcd_eq_one.mpr hj.2.2.1
  have hq : i.1 = j.1 := Int.dvd_antisymm hi.1.le hj.1.le
    (ei.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_left _ _))
    (ej.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_left _ _))
  refine ⟨hq, mul_right_cancel₀ hi.1.ne' ?_⟩
  rwa [← hq] at h

lemma coord_bound {M Q w R : ℝ} (hM : 0 < M) (hQ : 0 < Q)
    {i : J} (hi : Good i) (ht : (P M Q i w).1 ≤ R)
    (hh : |(P M Q i w).2.2.2| ≤ R) :
    (i.1 : ℝ) ≤ 2 * R * Q ∧ |1 / Real.sqrt 2 * i.2.1 - i.2.2| ≤ 2 * R * (Q/M) := by
  change (i.1 / Q) / G i ≤ R at ht
  change |(((1 / Real.sqrt 2) * i.2.1 - i.2.2) / (Q/M)) / G i| ≤ R at hh
  have hg := G_pos i
  have hρ : 0 < Q/M := by positivity
  have hi' : 0 < (i.1 : ℝ) := by exact_mod_cast hi.1
  have hR := le_trans (by positivity : 0 ≤ ((i.1 : ℝ) / Q) / G i) ht
  have he : R * G i ≤ 2 * R := (mul_le_mul_of_nonneg_left (G_bound i).2 hR).trans_eq (by ring)
  rw [abs_div, abs_div, abs_of_pos hg, abs_of_pos hρ] at hh
  exact ⟨(div_le_iff₀ hQ).mp (((div_le_iff₀ hg).mp ht).trans he),
    (div_le_iff₀ hρ).mp (((div_le_iff₀ hg).mp hh).trans he)⟩
def window (R : ℝ) (p : D) : Prop :=
  p.1 ≤ R ∧ |p.2.2.1| ≤ R ∧ |p.2.2.2| ≤ R

theorem unique_of_small {M Q R w : ℝ} (hM : 0 < M) (hQ : 0 < Q) (hR : 0 ≤ R)
    (hr : 8 * R^3 * (Q/M)^2 < 1) (hs : 4 * R * (Q/M) < 1)
    {i j : J} (hi : Good i) (hj : Good j)
    (hwi : window R (P M Q i w)) (hwj : window R (P M Q j w)) : i = j := by
  obtain ⟨hqi,hsi⟩ := coord_bound hM hQ hi hwi.1 hwi.2.2
  obtain ⟨hqj,hsj⟩ := coord_bound hM hQ hj hwj.1 hwj.2.2
  have qi : 0 < (i.1 : ℝ) := by exact_mod_cast hi.1
  have qj : 0 < (j.1 : ℝ) := by exact_mod_cast hj.1
  have hdet : i.2.1 * j.1 = j.2.1 * i.1 := by
    apply sub_eq_zero.mp
    apply cast_abs_lt_one
    have hx := (abs_sub _ _).trans (add_le_add hwj.2.1 hwi.2.1)
    push_cast
    calc
      _ = |(P M Q j w).2.2.1 - (P M Q i w).2.2.1| * i.1 * j.1 / M^2 := by
        conv_rhs =>
          rw [← abs_of_pos qi, ← abs_of_pos qj, ← abs_of_pos (sq_pos_of_pos hM),
            ← abs_mul, ← abs_mul, ← abs_div]
        congr 1
        simp only [P]
        field_simp
        ring
      _ ≤ (R+R) * (2*R*Q) * (2*R*Q) / M^2 := by gcongr
      _ = 8 * R^3 * (Q/M)^2 := by ring
      _ < 1 := hr
  obtain ⟨h1,h2⟩ := reduced hi hj hdet
  have h3 : i.2.2 = j.2.2 := by
    rw [← h2] at hsj
    apply sub_eq_zero.mp
    apply cast_abs_lt_one
    rw [Int.cast_sub]
    have he := (abs_sub _ _).trans (add_le_add hsj hsi)
    rw [sub_sub_sub_cancel_left] at he
    linarith
  exact Prod.ext h1 (Prod.ext h2 h3)
theorem ratio_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun M : ℕ => Q θ M / M) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (show 0 < 2 * θ by positivity)).comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  change (M : ℝ) ^ (-(2*θ)) = Q θ M / M
  rw [show -(2*θ) = (1-2*θ)-1 by ring, Real.rpow_sub_one (by positivity)]
  rfl

theorem bounded_window {K : Set D} (hc : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ K, window R p := by
  let f : D → ℝ := fun p => |p.1| + |p.2.2.1| + |p.2.2.2|
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨R,hR⟩ := hc.bddAbove_image hf.continuousOn
  refine ⟨max R 0, le_max_right _ _, fun p hp => ?_⟩
  have h := (hR (Set.mem_image_of_mem f hp)).trans (le_max_left R 0)
  unfold f at h
  unfold window
  have h1 := le_abs_self p.1
  have h2 := abs_nonneg p.1
  have h3 := abs_nonneg p.2.2.1
  have h4 := abs_nonneg p.2.2.2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem unique_eventually {θ : ℝ} (ht : 0 < θ) {B : Set D}
    (hc : IsCompact (closure B)) :
    ∀ᶠ M : ℕ in atTop, ∀ {w : ℝ} {i j : J}, Good i → Good j →
      P M (Q θ M) i w ∈ B → P M (Q θ M) j w ∈ B → i = j := by
  obtain ⟨R,hR,h⟩ := bounded_window hc
  have h1 : Tendsto (fun n : ℕ => 8 * R^3 * (Q θ n / n)^2) atTop (𝓝 0) := by
    simpa using ((ratio_zero ht).pow 2).const_mul (8 * R^3)
  have h2 : Tendsto (fun n : ℕ => 4 * R * (Q θ n / n)) atTop (𝓝 0) := by
    simpa using (ratio_zero ht).const_mul (4 * R)
  filter_upwards [eventually_gt_atTop 0, h1.eventually (gt_mem_nhds zero_lt_one),
    h2.eventually (gt_mem_nhds zero_lt_one)] with n hn h1n h2n w i j hi hj hwi hwj
  exact unique_of_small (by positivity) (by unfold Q; positivity) hR h1n h2n hi hj
    (h _ (subset_closure hwi)) (h _ (subset_closure hwj))

def fibre (M Q : ℝ) (B : Set D) (j : J) : Set ℝ :=
  {w | Good j ∧ P M Q j w ∈ B}

lemma measurableSet_fibre {M Q : ℝ} {B : Set D} (hB : MeasurableSet B) (j : J) :
    MeasurableSet (fibre M Q B j) := by
  by_cases h : Good j
  · simpa [fibre, h, Set.preimage] using hB.preimage (continuous_P M Q j).measurable
  · simp [fibre, h]

open scoped Classical in
/-- A measure on four parameters, counting all primitive copies of an observation. -/
def raw (M Q : ℝ) : Measure D :=
  Measure.sum fun j => if Good j then Measure.map (P M Q j) volume else 0

def μ (M Q : ℝ) : Measure D := ENNReal.ofReal (A M Q) • raw M Q

lemma raw_apply {B : Set D} (M Q : ℝ) (hB : MeasurableSet B) :
    raw M Q B = ∑' j : J, volume (fibre M Q B j) := by
  rw [raw, Measure.sum_apply _ hB]
  apply tsum_congr
  intro j
  by_cases h : Good j
  · rw [ite_eq_left h, Measure.map_apply (continuous_P M Q j).measurable hB]
    simp [fibre, Set.preimage, h]
  · simp [h, fibre]

theorem projection {B : Set D} {θ : ℝ} (ht : 0 < θ)
    (hB : MeasurableSet B) (hc : IsCompact (closure B)) :
    ∀ᶠ M : ℕ in atTop, volume (sample M (Q θ M) B) = raw M (Q θ M) B := by
  filter_upwards [unique_eventually ht hc] with M hM
  rw [raw_apply _ _ hB]
  have e : sample M (Q θ M) B = ⋃ j, fibre M (Q θ M) B j := by
    ext w
    simp [sample, fibre]
  rw [e]
  refine measure_iUnion ?_ (measurableSet_fibre hB)
  exact fun i j hij => Set.disjoint_left.mpr fun w hi hj =>
    hij (hM hi.1 hj.1 hi.2 hj.2)

theorem μ_real {B : Set D} {M Q : ℝ} (hM : 0 < M) (hQ : 0 < Q) :
    (μ M Q).real B = A M Q * (raw M Q).real B := by
  rw [μ, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal]
  unfold A
  positivity

theorem length_x {M Q c d : ℝ} (hM : 0 < M) (j : J) :
    volume {w : ℝ | (P M Q j w).2.2.1 ∈ Set.Ico c d} =
    ENNReal.ofReal ((d-c) / (Real.sqrt 2 * M^2)) := by
  let v : ℝ := -((j.2.1 : ℝ) / j.1)
  have he : {w : ℝ | (P M Q j w).2.2.1 ∈ Set.Ico c d} =
      (fun w => Real.sqrt 2 * w) ⁻¹' ((fun u => u + v) ⁻¹'
        ((fun x => M^2 * x) ⁻¹' Set.Ico c d)) := by
    ext
    simp [P, v, sub_eq_add_neg]
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hp := sq_pos_of_pos hM
  rw [he, Real.volume_preimage_mul_left h2.ne', measure_preimage_add_right,
      Real.volume_preimage_mul_left hp.ne', Real.volume_Ico, abs_of_pos (inv_pos.mpr h2),
      abs_of_pos (inv_pos.mpr hp), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def inside (M Q l u a b e f : ℝ) (j : J) : Prop :=
  Good j ∧ (P M Q j 0).1 ∈ Set.Ico l u ∧ (P M Q j 0).2.1 ∈ Set.Ico a b ∧
    (P M Q j 0).2.2.2 ∈ Set.Ico e f

theorem fibre_iff {M Q l u a b c d e f w : ℝ} {j : J} :
    w ∈ fibre M Q (rect l u a b c d e f) j ↔
    inside M Q l u a b e f j ∧ (P M Q j w).2.2.1 ∈ Set.Ico c d := by
  simp only [inside, fibre, rect, Set.mem_ofPred_eq, Set.mem_prod, P]
  tauto

theorem raw_rect {M Q l u a b c d e f : ℝ} (hM : 0 < M)
    {S : Finset J} (hs : ∀ j, j ∈ S ↔ inside M Q l u a b e f j) :
    raw M Q (rect l u a b c d e f) =
      S.card * ENNReal.ofReal ((d-c) / (Real.sqrt 2 * M^2)) := by
  have hm : MeasurableSet (rect l u a b c d e f) :=
    measurableSet_Ico.prod (measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico))
  rw [raw_apply _ _ hm, tsum_eq_sum (s := S)]
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : fibre M Q (rect l u a b c d e f) j =
        {w | (P M Q j w).2.2.1 ∈ Set.Ico c d} := by
      ext w
      simp only [fibre_iff, (hs j).mp hj, true_and, Set.mem_ofPred_eq]
    rw [h, length_x hM]
  · intro j hj
    have h : fibre M Q (rect l u a b c d e f) j = ∅ := by
      ext w
      simp [fibre_iff, ← hs j, hj]
    rw [h, measure_empty]

theorem μ_rect {M Q l u a b c d e f : ℝ} (hM : 0 < M) (hQ : 0 < Q) (hcd : c < d)
    {S : Finset J} (hs : ∀ j, j ∈ S ↔ inside M Q l u a b e f j) :
    (μ M Q).real (rect l u a b c d e f) =
    ((S.card : ℝ) / (Q * (Q * (Q/M)))) *
      ((Real.pi^2 / (12 * Real.sqrt 2)) * (d-c)) := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hd := sub_pos.mpr hcd
  rw [μ_real hM hQ, measureReal_def, raw_rect hM hs, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
  unfold A
  field_simp

theorem volume_rect {l u a b c d e f : ℝ} (hlu : l < u)
    (hab : a < b) (hcd : c < d) (hef : e < f) :
    volume.real (rect l u a b c d e f) = (u-l) * ((b-a) * ((d-c) * (f-e))) := by
  simp only [rect, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, measureReal_def,
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hlu.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hef.le)]

end UVMeasure
end
