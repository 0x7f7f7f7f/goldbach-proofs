import Conjectures.EdgePublic.GeoPotentialRangeGeometry.RangeAPI
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.EnergyBounds
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.SpatialLimits

noncomputable section
open Finset Filter Topology MeasureTheory

namespace PotentialRange
variable {d : ℕ} {s l u : ℝ}

def Scene.err (S : Scene d s l u) (M : ℝ) (j : ℕ) (R : ℝ) : ℝ :=
  ∫ z in frBall d (2*R), S.clip M z * S.avg (frEnv j) z

namespace LocalEstimate

theorem clip_bounds (S : Scene d s l u) {M : ℝ} (hM : 0 < M) :
    Measurable (S.clip M) ∧ (∀ z, 0 ≤ S.clip M z) ∧ (∀ z, S.clip M z ≤ M) := by
  have hm := S.measurableW
  refine ⟨?_, fun _ => le_max_left _ _, fun _ => max_le hM.le (min_le_left _ _)⟩
  unfold Scene.clip
  fun_prop

theorem avg_env_nonneg (S : Scene d s l u) (j : ℕ) (z : Flat d) :
    0 ≤ S.avg (frEnv j) z := by
  refine sum_nonneg fun i _ => mul_nonneg (S.m_nonneg i) ?_
  unfold frEnv
  positivity

theorem avg_env_cont (S : Scene d s l u) (j : ℕ) : Continuous (S.avg (frEnv j)) := by
  unfold Scene.avg frEnv
  fun_prop (disch := intro; positivity)

theorem bound_signed {χ : Window d} {j : ℕ} {C : ℝ}
    (h : ∀ z, |χ.J j z| ≤ C * frEnv j z) (S : Scene d s l u) (z : Flat d) :
    S.avg (χ.J j) z ≤ C * S.avg (frEnv j) z := by
  unfold Scene.avg
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h _)) (S.m_nonneg _)

theorem local_transfer (χ : Window d) {R t C a : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) (hC : 0 ≤ C)
    {f g H : Flat d → ℝ} (hf : ∀ z, 0 ≤ f z) (hH : ∀ z, 0 ≤ H z)
    (hg : ∀ z ∈ frBall d (2*R), g z + a ≤ C*H z + t)
    (hI : Integrable (fun z => χ.cut R z ^ 2 * f z * g z))
    (hJ : Integrable (fun z => χ.cut R z ^ 2 * f z))
    (hK : Integrable (fun z => χ.cut (4*R) z ^ 2 * f z))
    (hL : IntegrableOn (fun z => f z * H z) (frBall d (2*R))) :
    (∫ z, χ.cut R z ^ 2 * f z * g z) + a * (∫ z, χ.cut R z ^ 2 * f z) ≤
      C*(∫ z in frBall d (2*R), f z * H z) + t * (∫ z, χ.cut (4*R) z ^ 2 * f z) := by
  have hs : MeasurableSet (frBall d (2*R)) := measurableSet_closedBall
  rw [← integral_indicator hs, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_add hI (hJ.const_mul a),
    ← integral_add (((integrable_indicator_iff hs).mpr hL).const_mul C) (hK.const_mul t)]
  apply integral_mono (hI.add (hJ.const_mul a))
    ((((integrable_indicator_iff hs).mpr hL).const_mul C).add (hK.const_mul t))
  intro z
  simp only [Pi.add_apply]
  by_cases hz : z ∈ frBall d (2*R)
  · have he : χ.cut (4*R) z = 1 := by
      simpa only [sub_zero] using UniformKernel.inner_cut χ hR hz
        (w := 0) (by rw [norm_zero]; linarith)
    rw [Set.indicator_of_mem hz, he, one_pow, one_mul]
    have hn : 0 ≤ χ.cut R z := χ.nonneg _
    have hh : χ.cut R z ^ 2 ≤ 1 := pow_le_one₀ hn (χ.bound _)
    have hm := mul_le_mul_of_nonneg_left (hg z hz)
      (mul_nonneg (sq_nonneg (χ.cut R z)) (hf z))
    have hl := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (hf z) (add_nonneg (mul_nonneg hC (hH z)) ht))
    linarith only [hm, hl]
  · have hR' : 0 < R := by linarith
    have he : χ.cut R z = 0 := by
      apply χ.outer
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR'), inv_mul_eq_div,
        le_div_iff₀ hR']
      simp only [frBall, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      exact hz.le
    rw [Set.indicator_of_notMem hz, he]
    simp
    exact mul_nonneg ht (mul_nonneg (sq_nonneg _) (hf z))

theorem pointwise_upper {χ : Window d} {P : ℕ → Scene d s l u} {lo c b M C T : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hl : 0 < lo) (hM : 0 < M)
    (hlow : ∀ᶠ n in atTop, lo ≤ (P n).lam)
    (happrox : FrApprox P χ c b M)
    (hJ : ∀ j z, |χ.J j z| ≤ C * frEnv j z)
    (hT : ∀ (j : ℕ) (R M : ℝ), 1 ≤ R → 0 < M →
      ∀ f : Flat d → ℝ, Measurable f → (∀ z, |f z| ≤ M) → ∀ z ∈ frBall d (2*R),
        |frConv (χ.A s j) (fun w => χ.cut (4*R) w * f w) z - frConv (χ.A s j) f z| ≤
          T * M * R^(s-(d:ℝ)))
    (j : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∀ᶠ n in atTop, ∀ z ∈ frBall d (2*R),
      frConv (χ.A s j) (fun w => χ.cut (4*R) w * (P n).clip M w) z + b * lo / 2 ≤
        c*C * (P n).avg (frEnv j) z + T*M*R^(s-(d:ℝ)) := by
  filter_upwards [hlow, happrox j (2*R) (by linarith) (b*lo/2) (by positivity)] with n hn hn'
  intro z hz
  obtain ⟨hmeas, hnn, hbound⟩ := clip_bounds (P n) hM
  have hcut := (abs_le.mp (hT j R M hR hM _ hmeas (fun w => by
    rw [abs_of_nonneg (hnn w)]; exact hbound _) z hz)).2
  have hraw := (abs_le.mp (hn' z hz)).2
  have hpos := mul_le_mul_of_nonneg_left hn hb.le
  have herr := mul_le_mul_of_nonneg_left (bound_signed (hJ j) (P n) z) hc.le
  linarith only [hcut, hraw, hpos, herr]

theorem err_int (S : Scene d s l u) {M : ℝ} (hM : 0 < M) (j : ℕ) (R : ℝ) :
    IntegrableOn (fun z => S.clip M z * S.avg (frEnv j) z) (frBall d (2*R)) := by
  have hi : IntegrableOn (S.avg (frEnv j)) (frBall d (2*R)) :=
    (avg_env_cont S j).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  obtain ⟨hm,hn,hb⟩ := clip_bounds S hM
  simp only [mul_comm (S.clip M _)]
  exact hi.mul_bdd hm.aestronglyMeasurable
    (ae_of_all _ (fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hn z)]; exact hb z))

private theorem local_step {χ : Window d} {S : Scene d s l u}
    {a M R C t B θ : ℝ} {j : ℕ} (hM : 0 < M) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (ht : 0 ≤ t) (hB : 0 ≤ B) (hsmall : t + B*M ≤ θ*a)
    (hdec : Decay s χ)
    (hbound : ∀ z ∈ frBall d (2*R),
      frConv (χ.A s j) (fun w => χ.cut (4*R) w * S.clip M w) z + a ≤
        C * S.avg (frEnv j) z + t)
    (hloc : ∀ v, FrTest v →
      (1/2) * frForm (χ.A s j) (fun z => χ.cut R z * v z) ≤
      (∫ z, χ.cut R z ^ 2 * v z * frConv (χ.A s j) v z) +
        (θ/2) * frForm (χ.A s j) v + B * (∫ z, (v z)^2)) :
    frEnergy χ s a (S.clip M) j R ≤
      C * S.err M j R + θ * frEnergy χ s a (S.clip M) j (4*R) := by
  let f := S.clip M
  let v := fun z => χ.cut (4*R) z * f z
  let g := frConv (χ.A s j) v
  have h4 : 1 ≤ 4*R := by linarith only [hR]
  obtain ⟨hf, hfn, hfb⟩ := clip_bounds S hM
  have hv : FrTest v := fr_cut_test χ h4 hf hfn hfb
  have hI : Integrable (fun z => χ.cut R z ^ 2 * f z * g z) :=
    fr_cut_sq_conv_int χ hR hf hfn hfb hv.1 (fr_cut_abs χ _ hfn hfb)
      (hdec.contA j) (hdec.intA j)
  have hk := fr_cut_sq_int χ h4 hf hfn hfb
  have hu := local_transfer χ hR ht hC hfn (avg_env_nonneg S j) hbound hI
    (fr_cut_sq_int χ hR hf hfn hfb) hk (err_int S hM _ _)
  have hsq : (∫ z, (v z)^2) ≤ M * ∫ z, χ.cut (4*R) z ^ 2 * f z := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) (hk.const_mul M) ?_
    filter_upwards with z
    unfold v
    rw [mul_pow, mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hfb _) (hfn _)) (sq_nonneg _)
  have hin : 0 ≤ ∫ z, χ.cut (4*R) z ^ 2 * f z :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hfn z)
  have hs (z : Flat d) : χ.cut R z = 0 ∨ v z = f z := by
    rcases le_total (2*R) ‖z‖ with hz | hz
    · left
      have hp := zero_lt_one.trans_le hR
      apply χ.outer
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div,
        le_div_iff₀ hp]
      exact hz
    · have hm : z ∈ frBall d (4*R) := by
        rw [frBall, Metric.mem_closedBall, dist_zero_right]
        linarith
      right
      unfold v
      rw [fr_cut_inner χ h4 hm, one_mul]
  have he1 : (fun z => χ.cut R z * v z) = (fun z => χ.cut R z * f z) := by
    funext z
    rcases hs z with h | h <;> simp [h]
  have he2 : (fun z => χ.cut R z^2 * v z * frConv (χ.A s j) v z) =
      (fun z => χ.cut R z^2 * f z * g z) := by
    funext z
    rcases hs z with h | h <;> simp [h, g]
  have hr := hloc v hv
  rw [he1, he2] at hr
  unfold frEnergy Scene.err
  unfold g v f at *
  linarith only [hu,hr,mul_le_mul_of_nonneg_left hsq hB,mul_le_mul_of_nonneg_right hsmall hin]

theorem step {χ : Window d} {P : ℕ → Scene d s l u} {lo c b M θ : ℝ}
    (hd : 2 ≤ d) (hsd : s < (d:ℝ)) (hc : 0 < c) (hb : 0 < b) (hl : 0 < lo)
    (hM : 0 < M) (hθ : 0 < θ)
    (hlow : ∀ᶠ n in atTop, lo ≤ (P n).lam) (happrox : FrApprox P χ c b M)
    (hdec : Decay s χ) (hloc : Localization s χ) :
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧ ∀ j : ℕ, ∀ R : ℝ, R₀ ≤ R →
      ∀ᶠ n in atTop, frEnergy χ s (b*lo/2) ((P n).clip M) j R ≤
        C*(P n).err M j R + θ * frEnergy χ s (b*lo/2) ((P n).clip M) j (4*R) := by
  obtain ⟨C,hC,hJ⟩ := hdec.boundJ
  obtain ⟨T,hT,htail⟩ := replace_cutoff hd hsd χ hdec
  obtain ⟨B,hB,hloc'⟩ := hloc.2 (θ/2) (by positivity)
  have ht : Tendsto (fun R : ℝ => (T*M+B*M) * R^(s-(d:ℝ))) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hsd)).const_mul (T*M+B*M)
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.1
    (ht.eventually_lt_const (show 0 < θ*(b*lo/2) by positivity))
  refine ⟨c*C, max 1 R₀, mul_pos hc hC, le_max_left _ _, ?_⟩
  intro j R hh
  obtain ⟨hR,hR'⟩ := max_le_iff.mp hh
  have hr := zero_lt_one.trans_le hR
  filter_upwards [pointwise_upper hc hb hl hM hlow happrox hJ htail j hR] with n hn
  exact local_step hM hR (mul_pos hc hC).le (by positivity) (by positivity)
    (by linarith only [hR₀ R hR']) hdec hn (hloc' j R hR)

end LocalEstimate
end PotentialRange
end
