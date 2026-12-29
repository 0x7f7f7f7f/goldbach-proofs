import Mathlib
import Conjectures.TriangleLogSaving.Bv01
import Conjectures.TriangleLogSaving.Uv02.UVCentral
import Conjectures.TriangleLogSaving.Uv02.UVGauss
import Conjectures.TriangleLogSaving.Uv02.UVKernel
import Conjectures.TriangleLogSaving.Uv02.UVLayer
import Conjectures.TriangleLogSaving.Uv02.UVPoint

/-!
Uniform comparison of the sampling event with the folded score.
The two endpoint margins are divided by t and the kernel margin by
the square root of t. These positive rescalings preserve both signs.
-/

noncomputable section
namespace UVSign

open Filter MeasureTheory UVPoint
open UVLayer (score dom)
open scoped Topology

def k (y : ℝ × ℝ) := ‖UVKernel.I y.1 y.2‖

def event (M : ℕ) (Q a b : ℝ) : Set ℝ :=
  {w | w ∈ Set.Icc a b ∧ (M : ℝ) / Real.sqrt Q ≤ ‖UVGauss.F M (Real.sqrt 2 * w) w‖}

theorem continuous_k : Continuous k := UVKernel.continuous_I.norm

theorem k_nonneg (y : ℝ × ℝ) : 0 ≤ k y := norm_nonneg _

theorem measurableSet_event (M : ℕ) (Q a b : ℝ) : MeasurableSet (event M Q a b) := by
  have hc : Continuous (fun w : ℝ => ‖UVGauss.F M (Real.sqrt 2 * w) w‖) := by
    unfold UVGauss.F UVGauss.e
    fun_prop
  exact measurableSet_Icc.inter (measurableSet_le measurable_const hc.measurable)

theorem volume_event_lt_top (M : ℕ) (Q a b : ℝ) : volume (event M Q a b) < ⊤ :=
  (measure_mono (show event M Q a b ⊆ Set.Icc a b from fun _ h => h.1)).trans_lt
    isCompact_Icc.measure_lt_top

/-- Passage from a signed primitive triple to the natural Gauss indices. -/
structure NatData (j : J) : Prop where
  hq : 0 < j.1.toNat
  hr : 0 < j.2.1.toNat
  hcop : j.2.1.toNat.Coprime j.1.toNat
  qcast : (j.1.toNat : ℝ) = j.1
  rcast : (j.2.1.toNat : ℝ) = j.2.1
  factor : UVGauss.g j.1.toNat j.2.2 = Real.sqrt (G j)

theorem good_nat {j : J} (hj : Good j) : NatData j := by
  obtain ⟨hq, hr, hcop, hpar⟩ := hj
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [show j.1.toNat = j.1.natAbs by omega, show j.2.1.toNat = j.2.1.natAbs by omega]
    exact (show j.1.natAbs.Coprime j.2.1.natAbs from hcop).symm
  · simpa only [Int.cast_natCast] using
      congrArg (fun a : ℤ => (a : ℝ)) (Int.toNat_of_nonneg hq.le)
  · simpa only [Int.cast_natCast] using
      congrArg (fun a : ℤ => (a : ℝ)) (Int.toNat_of_nonneg hr.le)
  · unfold UVGauss.g G
    by_cases he : j.1 % 2 = 0
    · have he' : j.1.toNat % 2 = 0 := by omega
      have hs : j.2.2 % 2 = ((j.1.toNat / 2 : ℕ) : ℤ) % 2 := by
        have := hpar he
        omega
      rw [ite_eq_left he', ite_eq_left hs, ite_eq_left he]
    · have he' : j.1.toNat % 2 ≠ 0 := by omega
      rw [ite_eq_right he', ite_eq_right he, Real.sqrt_one]

theorem point_dom {M S w : ℝ} {j : J} (hS : 0 < S) (hj : Good j) :
    P M S j w ∈ dom := by
  have hq := hj.1
  have hr := hj.2.1
  have hg := G_pos j
  constructor <;> simp only [P] <;> positivity

theorem point_center {M S w : ℝ} {j : J} (hS : 0 < S) (hj : Good j) :
    (P M S j w).2.1 / (P M S j w).1 = (j.2.1 : ℝ) / j.1 / Real.sqrt 2 := by
  have hq := hj.1
  have hg := G_pos j
  simp only [P]
  field_simp

theorem point_linear {M S w : ℝ} {j : J} (hM : 0 < M) (hS : 0 < S) (hj : Good j) :
    (P M S j w).2.2.2 / (P M S j w).1 =
      M / (j.1 : ℝ) * ((j.2.1 : ℝ) / Real.sqrt 2 - j.2.2) := by
  have hq := hj.1
  have hg := G_pos j
  simp only [P]
  field_simp

theorem point_displacement {M S w : ℝ} {j : J} (hM : 0 < M) (hS : 0 < S) (hj : Good j) :
    w - (P M S j w).2.1 / (P M S j w).1 = (P M S j w).2.2.1 / M^2 / Real.sqrt 2 := by
  rw [point_center hS hj]
  simp only [P, mul_div_cancel_left₀ _ (pow_ne_zero 2 hM.ne')]
  rw [sub_div, mul_div_cancel_left₀ _ (by positivity : Real.sqrt 2 ≠ 0)]

theorem point_factor {M S w : ℝ} {j : J} (hS : 0 < S) (hj : Good j) :
    UVGauss.g j.1.toNat j.2.2 / Real.sqrt ((j.1.toNat : ℝ) / S) =
      1 / Real.sqrt (P M S j w).1 := by
  have d := good_nat hj
  have hq := hj.1
  have hg := G_pos j
  rw [d.factor, d.qcast]
  change Real.sqrt (G j) / Real.sqrt ((j.1 : ℝ) / S) =
    1 / Real.sqrt (((j.1 : ℝ) / S) / G j)
  rw [Real.sqrt_div (by positivity : 0 ≤ (j.1 : ℝ) / S)]
  field_simp

/-- Rescaled limiting score, expressed in the variables of the arc estimate. -/
def profile (a b : ℝ) (p : D) : ℝ :=
  min (min (p.2.1 / p.1 - a) (b - p.2.1 / p.1))
    (k (p.2.2.1, p.2.2.2 / p.1) / Real.sqrt p.1 - 1)

def observed (M : ℕ) (S a b w : ℝ) : ℝ :=
  min (min (w - a) (b - w))
    (‖UVGauss.F M (Real.sqrt 2 * w) w‖ / ((M : ℝ) / Real.sqrt S) - 1)

theorem continuousOn_profile (a b : ℝ) : ContinuousOn (profile a b) dom := by
  intro p hp
  have ht : p.1 ≠ 0 := hp.1.ne'
  have hs : Real.sqrt p.1 ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  have hk := continuous_k
  apply ContinuousAt.continuousWithinAt
  unfold profile
  fun_prop

theorem profile_pos_iff (a b : ℝ) {p : D} (hp : p ∈ dom) :
    0 < profile a b p ↔ 0 < score a b k p := by
  have ht : 0 < p.1 := hp.1
  have hs := Real.sqrt_pos.mpr ht
  simp only [profile, score, lt_min_iff, sub_pos, lt_div_iff₀ ht, div_lt_iff₀ ht,
    lt_div_iff₀ hs, one_mul]

theorem profile_neg_iff (a b : ℝ) {p : D} (hp : p ∈ dom) :
    profile a b p < 0 ↔ score a b k p < 0 := by
  have ht : 0 < p.1 := hp.1
  have hs := Real.sqrt_pos.mpr ht
  simp only [profile, score, min_lt_iff, sub_neg, lt_div_iff₀ ht, div_lt_iff₀ ht,
    div_lt_iff₀ hs, one_mul]

theorem mem_event_iff {M : ℕ} {S a b w : ℝ} (hM : 0 < M) (hS : 0 < S) :
    w ∈ event M S a b ↔ 0 ≤ observed M S a b w := by
  have ht : 0 < (M : ℝ) / Real.sqrt S := by positivity
  simp only [event, Set.mem_ofPred_eq, Set.mem_Icc, observed, le_min_iff,
    sub_nonneg, le_div_iff₀ ht, one_mul]

/-- The three scalar bounds required on a compact subset of the domain. -/
def Fits (R : ℝ) (p : D) : Prop :=
  2 * p.1 ≤ R ∧ |p.2.2.1| ≤ R ∧ |p.2.2.2 / p.1| ≤ R

theorem compact_fits {K : Set D} (hK : IsCompact K) (hd : K ⊆ dom) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ p ∈ K, Fits R p := by
  let f (p : D) := max (2 * p.1) (max |p.2.2.1| |p.2.2.2 / p.1|)
  have hc : ContinuousOn f K := by
    intro p hp
    have ht : p.1 ≠ 0 := (hd hp).1.ne'
    apply ContinuousAt.continuousWithinAt
    unfold f
    fun_prop
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max 1 B, le_max_left _ _, fun p hp => ?_⟩
  have h : f p ≤ max 1 B := (le_abs_self (f p)).trans ((hB p hp).trans (le_max_right _ _))
  simpa only [f, max_le_iff, Fits] using h

/-- The amplitude in the folded coordinates. -/
theorem amplitude_bound {M : ℕ} {S R w : ℝ} {j : J} (hM : 0 < M)
    (hS : 1 ≤ S) (hR : 1 ≤ R) (hsize : 8 * R^2 * S ≤ M)
    (hj : Good j) (hbox : Fits R (P M S j w)) :
    let p := P M S j w
    |‖UVGauss.F M (Real.sqrt 2 * w) w‖ / ((M : ℝ) / Real.sqrt S) -
      k (p.2.2.1, p.2.2.2 / p.1) / Real.sqrt p.1| ≤
      128 * R * (S / M) * (1 + Real.log M) := by
  intro p
  have hm : 0 < (M : ℝ) := by positivity
  have hs := zero_lt_one.trans_le hS
  have hg := G_pos j
  have ht : 0 < p.1 := (point_dom hs hj).1
  have d := good_nat hj
  have hqR : (j.1.toNat : ℝ) ≤ R * S := calc
    _ = p.1 * G j * S := by
      rw [d.qcast]
      simp only [p, P]
      field_simp
    _ ≤ 2 * p.1 * S := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (G_bound j).2 ht.le) hs.le
    _ ≤ R * S := mul_le_mul_of_nonneg_right hbox.1 hs.le
  have hx : Real.sqrt 2 * w =
      (j.2.1.toNat : ℝ) / j.1.toNat + p.2.2.1 / (M : ℝ)^2 := by
    rw [d.rcast, d.qcast]
    simp only [p, P, mul_div_cancel_left₀ _ (pow_ne_zero 2 hm.ne')]
    ring
  have hy : p.2.2.2 / p.1 =
      (M : ℝ) / j.1.toNat * ((j.2.1.toNat : ℝ) / Real.sqrt 2 - j.2.2) := by
    rw [d.rcast, d.qcast]
    exact point_linear hm hs hj
  have h := UVCentral.sampling_profile j.2.2 w p.2.2.1 (p.2.2.2 / p.1) S R
    hM d.hq d.hcop hS hR hsize hqR hbox.2.1 hbox.2.2 hx hy
  have hf : (∑ n ∈ Finset.Icc 1 M, UVGauss.e (w * ((n : ℝ) + Real.sqrt 2 * (n : ℝ)^2))) =
      UVGauss.F M (Real.sqrt 2 * w) w := by
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    ring
  have hfac : UVGauss.g j.1.toNat j.2.2 / Real.sqrt ((j.1.toNat : ℝ) / S) *
      ‖UVKernel.I p.2.2.1 (p.2.2.2 / p.1)‖ =
      k (p.2.2.1, p.2.2.2 / p.1) / Real.sqrt p.1 := by
    rw [point_factor (M := (M : ℝ)) (w := w) hs hj]
    change 1 / Real.sqrt p.1 * k (p.2.2.1, p.2.2.2 / p.1) = _
    ring
  rwa [hf, hfac] at h

/-- One discrepancy bound for the three inequalities defining the event. -/
theorem observed_bound {M : ℕ} {S R w : ℝ} {j : J} (a b : ℝ) (hM : 0 < M)
    (hS : 1 ≤ S) (hR : 1 ≤ R) (hsize : 8 * R^2 * S ≤ M)
    (hj : Good j) (hbox : Fits R (P M S j w)) :
    |observed M S a b w - profile a b (P M S j w)| ≤
      max (R / (M : ℝ)) (128 * R * (S / M) * (1 + Real.log M)) := by
  have hm : 0 < (M : ℝ) := by positivity
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hs := zero_lt_one.trans_le hS
  have hd : |w - (P M S j w).2.1 / (P M S j w).1| ≤ R / M := by
    rw [point_displacement hm hs hj, abs_div, abs_div,
      abs_of_pos (pow_pos hm 2), abs_of_pos (by positivity : 0 < Real.sqrt 2)]
    refine (div_le_self (by positivity) (by simp)).trans ?_
    exact div_le_div₀ (zero_le_one.trans hR) hbox.2.1 hm (by nlinarith)
  unfold observed profile
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le_max ?_ ?_)
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rwa [sub_sub_sub_cancel_right]
    · rwa [sub_sub_sub_cancel_left, abs_sub_comm]
  · rw [sub_sub_sub_cancel_right]
    exact amplitude_bound hM hS hR hsize hj hbox

theorem ratio_eq (θ : ℝ) {M : ℕ} (hM : 0 < M) :
    Q θ M / (M : ℝ) = 1 / (M : ℝ)^(2 * θ) := by
  have hm : 0 < (M : ℝ) := by positivity
  rw [Q, Real.rpow_sub hm, Real.rpow_one, div_right_comm, div_self hm.ne']

theorem tendsto_ratio {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun M : ℕ => Q θ M / (M : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun M : ℕ => (M : ℝ)^(2 * θ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 2 * θ)).comp tendsto_natCast_atTop_atTop
  refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
  exact (ratio_eq θ hM).symm

theorem tendsto_profile_error {θ : ℝ} (hθ : 0 < θ) (R : ℝ) :
    Tendsto (fun M : ℕ => 128 * R * (Q θ M / M) * (1 + Real.log M)) atTop (𝓝 0) := by
  have hl : Tendsto (fun M : ℕ => Real.log M / (M : ℝ)^(2 * θ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by positivity : 0 < 2 * θ)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have h := ((tendsto_ratio hθ).add hl).const_mul (128 * R)
  rw [zero_add, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
  rw [ratio_eq θ hM]
  ring

theorem eventual_scales {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 4) (R : ℝ) :
    ∀ᶠ M : ℕ in atTop, 0 < M ∧ 1 ≤ Q θ M ∧ 8 * R^2 * Q θ M ≤ M := by
  have h := (tendsto_ratio hθ).const_mul (8 * R^2)
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop (0 : ℕ), h.eventually (gt_mem_nhds zero_lt_one)]
    with M hM hb
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  refine ⟨hM, Real.one_le_rpow hm (by linarith), ?_⟩
  change 8 * R^2 * (Q θ M / M) < 1 at hb
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (M : ℝ)), one_mul] at hb
  exact hb.le

/-- Uniformity over the integer triples as well as the observation point. -/
theorem uniform_on_compact (a b : ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 4)
    {K : Set D} (hK : IsCompact K) (hd : K ⊆ dom) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (j : J) (w : ℝ), Good j → P M (Q θ M) j w ∈ K →
      |observed M (Q θ M) a b w - profile a b (P M (Q θ M) j w)| < ε := by
  obtain ⟨R, hR, hbox⟩ := compact_fits hK hd
  filter_upwards [eventual_scales hθ hθ' R,
    (tendsto_const_div_atTop_nhds_zero_nat R).eventually (gt_mem_nhds hε),
    (tendsto_profile_error hθ R).eventually (gt_mem_nhds hε)] with M hM hd₁ hd₂
  intro j w hj hp
  exact (observed_bound a b hM.1 hM.2.1 hR hM.2.2 hj (hbox _ hp)).trans_lt
    (max_lt hd₁ hd₂)

theorem positive {a b θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 4)
    {K : Set D} (hK : IsCompact K) (hd : K ⊆ dom)
    (hs : ∀ p ∈ K, 0 < score a b k p) :
    ∀ᶠ M : ℕ in atTop, sample M (Q θ M) K ⊆ event M (Q θ M) a b := by
  obtain ⟨ε, hε, hgap⟩ := hK.exists_forall_le' ((continuousOn_profile a b).mono hd)
    (fun p hp => (profile_pos_iff a b (hd hp)).mpr (hs p hp))
  filter_upwards [eventually_gt_atTop (0 : ℕ), uniform_on_compact a b hθ hθ' hK hd hε]
    with M hM h
  rintro w ⟨j, hj, hp⟩
  have hQ : 0 < Q θ M := by unfold Q; positivity
  apply (mem_event_iff hM hQ).mpr
  have he := (abs_lt.mp (h j w hj hp)).1
  linarith [hgap _ hp]

theorem negative {a b θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 4)
    {K : Set D} (hK : IsCompact K) (hd : K ⊆ dom)
    (hs : ∀ p ∈ K, score a b k p < 0) :
    ∀ᶠ M : ℕ in atTop, Disjoint (sample M (Q θ M) K) (event M (Q θ M) a b) := by
  have hn : ∀ p ∈ K, 0 < -profile a b p :=
    fun p hp => neg_pos.mpr ((profile_neg_iff a b (hd hp)).mpr (hs p hp))
  obtain ⟨ε, hε, hgap⟩ := hK.exists_forall_le' ((continuousOn_profile a b).mono hd).neg hn
  filter_upwards [eventually_gt_atTop (0 : ℕ), uniform_on_compact a b hθ hθ' hK hd hε]
    with M hM h
  rw [Set.disjoint_left]
  rintro w ⟨j, hj, hp⟩ hw
  have hQ : 0 < Q θ M := by unfold Q; positivity
  have he := (abs_lt.mp (h j w hj hp)).2
  have hg : ε ≤ -profile a b (P M (Q θ M) j w) := hgap _ hp
  linarith [(mem_event_iff hM hQ).mp hw]

end UVSign
end
