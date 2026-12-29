import Conjectures.TriangleLogSaving.Za01

/- Local disk argument adapted from xiao-qiu-qiu's Za01.Division.ZeroFree and
Za01.Division.Result. The multiplier remains entire, while the quotient only
needs to be holomorphic on the comparison disk. -/
noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology
namespace PhiCone
open Metric InnerProductSpace Real

private lemma bounds_inside {g f : ℂ → ℂ} {R M : ℝ}
    (hg : Differentiable ℂ g) (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) R))
    (hb : ∀ w : ℂ, ‖w‖ = R → ‖g w‖ ≤ M ∧ ‖f w‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) : ‖g z‖ ≤ M ∧ ‖f z‖ ≤ M := by
  have hfc : DifferentiableOn ℂ f (closure (closedBall (0 : ℂ) R)) := by
    rwa [isClosed_closedBall.closure_eq]
  have hfront (w : ℂ) (hw : w ∈ frontier (closedBall (0 : ℂ) R)) :=
    hb w (by simpa [mem_sphere] using frontier_closedBall_subset_sphere hw)
  exact ⟨Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hg.diffContOnCl
      (fun w hw => (hfront w hw).1) (subset_closure hz),
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hfc.diffContOnCl
      (fun w hw => (hfront w hw).2) (subset_closure hz)⟩

/-- Removing an inner zero at least doubles the norm at the center
and preserves the upper bound on the outer circle. -/
private lemma remove_zero {g : ℂ → ℂ} {R : ℝ} {a : ℂ} (hR : 0 < R)
    (hg : Differentiable ℂ g) (ha : ‖a‖ ≤ R) (hga : g a = 0) :
    ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ 2 * ‖g 0‖ ≤ ‖k 0‖ ∧
      ∀ w : ℂ, ‖w‖ = 3 * R → ‖k w‖ ≤ ‖g w‖ := by
  have hd : Differentiable ℂ (dslope g a) :=
    fun w => ((hg.analyticAt w).dslope a).differentiableAt
  let k := fun w => ((2 * R : ℝ) : ℂ) * dslope g a w
  have hk (w : ℂ) : ‖k w‖ = 2 * R * ‖dslope g a w‖ := by
    unfold k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * R)]
  have he (w : ℂ) : ‖g w‖ = ‖w - a‖ * ‖dslope g a w‖ := by
    simpa [norm_smul, hga] using (congrArg norm (sub_smul_dslope g a w)).symm
  refine ⟨k, hd.const_mul _, ?_, ?_⟩
  · rw [hk, he, zero_sub, norm_neg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · intro w hw
    rw [hk, he]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_norm_le w a]) (norm_nonneg _)

/-- Maximize the value in norm at the center up to a factor of two under
bounds on the multiplier and its product with the quotient. An inner zero
would permit a further doubling. -/
private theorem disk_multiplier {G Q : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hG : Differentiable ℂ G) (hQ : DifferentiableOn ℂ Q (closedBall (0 : ℂ) (3 * R)))
    (h0 : G 0 ≠ 0)
    (hb : ∀ w : ℂ, ‖w‖ = 3 * R → ‖G w‖ ≤ M ∧ ‖Q w * G w‖ ≤ M) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ‖G 0‖ ≤ ‖g 0‖ ∧
      ∀ w ∈ closedBall (0 : ℂ) R, g w ≠ 0 ∧ ‖g w‖ ≤ M ∧ ‖Q w * g w‖ ≤ M := by
  let S : Set ℝ := {x | ∃ g : ℂ → ℂ, x = ‖g 0‖ ∧ Differentiable ℂ g ∧ ‖G 0‖ ≤ ‖g 0‖ ∧
    ∀ w ∈ closedBall (0 : ℂ) (3 * R), ‖g w‖ ≤ M ∧ ‖Q w * g w‖ ≤ M}
  have hmem : ‖G 0‖ ∈ S := by
    refine ⟨G, rfl, hG, le_rfl, ?_⟩
    intro w hw
    exact bounds_inside hG (hQ.mul hG.differentiableOn) hb hw
  have hbd : BddAbove S := by
    refine ⟨M, ?_⟩
    rintro _ ⟨g, rfl, _, _, hbg⟩
    exact (hbg 0 (mem_closedBall_self (by positivity))).1
  have hpos := lt_of_lt_of_le (norm_pos_iff.mpr h0) (le_csSup hbd hmem)
  obtain ⟨_, ⟨g, rfl, hg, hg0, hbg⟩, hmax⟩ :=
    exists_lt_of_lt_csSup ⟨_, hmem⟩ (half_lt_self hpos)
  refine ⟨g, hg, hg0, ?_⟩
  intro w hw
  refine ⟨?_, hbg w (closedBall_subset_closedBall (by linarith : R ≤ 3 * R) hw)⟩
  intro hgw
  have hw' : ‖w‖ ≤ R := by simpa [mem_closedBall] using hw
  obtain ⟨k, hk, hk0, hkb⟩ := remove_zero hR hg hw' hgw
  have hkb' : ∀ z : ℂ, ‖z‖ = 3 * R → ‖k z‖ ≤ M ∧ ‖Q z * k z‖ ≤ M := by
    intro z hz
    have hz' : z ∈ closedBall (0 : ℂ) (3 * R) := by simpa [mem_closedBall] using hz.le
    obtain ⟨hgz, hQgz⟩ := hbg z hz'
    refine ⟨(hkb z hz).trans hgz, le_trans ?_ hQgz⟩
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hkb z hz) (norm_nonneg _)
  have hkmem : ‖k 0‖ ∈ S := by
    refine ⟨k, rfl, hk, by linarith [norm_nonneg (g 0)], ?_⟩
    exact fun _ hz => bounds_inside hk (hQ.mul hk.differentiableOn) hkb' hz
  linarith [le_csSup hbd hkmem]

private lemma harnack_half {R : ℝ} {u : ℂ → ℝ} {z : ℂ}
    (hR : 0 < R) (hz : 2 * ‖z‖ ≤ R)
    (hu : HarmonicOnNhd u (closedBall (0 : ℂ) R))
    (hn : ∀ w ∈ sphere (0 : ℂ) R, 0 ≤ u w) :
    u z ≤ 3 * u 0 := by
  have hzR : ‖z‖ < R := by linarith
  have hz' : z ∈ ball (0 : ℂ) R := by simpa [mem_ball] using hzR
  have hu' := hu.continuousOn.mono sphere_subset_closedBall
  have hc : ContinuousOn (Complex.re ∘ herglotzRieszKernel 0 z) (sphere (0 : ℂ) R) := by
    have hne : ∀ w ∈ sphere (0 : ℂ) R, w - 0 - (z - 0) ≠ 0 := by
      intro w hw
      have hw' : ‖w‖ = R := by simpa [mem_sphere] using hw
      simp only [sub_zero, sub_ne_zero]
      exact fun he => (ne_of_lt hzR) (he ▸ hw')
    rw [herglotzRieszKernel_fun_def]
    fun_prop
  have he : circleAverage u 0 R = u 0 := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    rwa [abs_of_pos hR]
  calc
    u z = circleAverage ((Complex.re ∘ herglotzRieszKernel 0 z) • u) 0 R :=
      (hu.circleAverage_re_herglotzRieszKernel_smul hz').symm
    _ ≤ circleAverage ((3 : ℝ) • u) 0 R := by
      apply circleAverage_mono ((hc.smul hu').circleIntegrable hR.le)
        ((hu'.const_smul (3 : ℝ)).circleIntegrable hR.le)
      rw [abs_of_pos hR]
      intro w hw
      simp only [Pi.smul_apply, smul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hn w hw)
      refine (re_herglotzRieszKernel_le hw hz').trans ?_
      rw [sub_zero, div_le_iff₀ (by linarith : 0 < R - ‖z‖)]
      linarith
    _ = 3 * u 0 := by rw [circleAverage_smul, he, smul_eq_mul]

/-- A uniform bound for both the numerator and denominator on the outer
circle gives an estimate for the quotient on the inner disk. -/
private lemma quotient_disk {G Q : ℂ → ℂ} {R M : ℝ} {z : ℂ}
    (hG : Differentiable ℂ G) (hQ : DifferentiableOn ℂ Q (closedBall (0 : ℂ) (3 * R)))
    (h0 : G 0 ≠ 0)
    (hR : 0 < R) (hz : 2 * ‖z‖ ≤ R)
    (hb : ∀ w : ℂ, ‖w‖ = 3 * R → ‖G w‖ ≤ exp M ∧ ‖Q w * G w‖ ≤ exp M) :
    ‖Q z‖ ≤ exp (3 * (M - log ‖G 0‖)) := by
  obtain ⟨g, hg, hg0, hgB⟩ := disk_multiplier hR hG hQ h0 hb
  have hz' : z ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall, dist_zero_right]
    linarith
  have hl : HarmonicOnNhd (fun w => log ‖g w‖) (closedBall (0 : ℂ) R) :=
    fun w hw => (hg.analyticAt w).harmonicAt_log_norm (hgB w hw).1
  have hu := (harmonicOnNhd_const M).sub hl
  have hn : ∀ w ∈ sphere (0 : ℂ) R, 0 ≤ M - log ‖g w‖ := by
    intro w hw
    obtain ⟨hne, hbound, _⟩ := hgB w (sphere_subset_closedBall hw)
    exact sub_nonneg.mpr ((log_le_iff_le_exp (norm_pos_iff.mpr hne)).mpr hbound)
  have hlow : M - log ‖g z‖ ≤ 3 * (M - log ‖g 0‖) := harnack_half hR hz hu hn
  obtain ⟨hgz, _, hQgz⟩ := hgB z hz'
  by_cases hqz : Q z = 0
  · simp [hqz, (exp_pos _).le]
  have hp := norm_pos_iff.mpr hgz
  have hq := norm_pos_iff.mpr hqz
  rw [norm_mul] at hQgz
  have hsum := (log_le_iff_le_exp (mul_pos hq hp)).mpr hQgz
  rw [log_mul hq.ne' hp.ne'] at hsum
  apply (log_le_iff_le_exp hq).mp
  linarith [log_le_log (norm_pos_iff.mpr h0) hg0]

private lemma sin_bound (z : ℂ) : ‖Complex.sin z‖ ≤ exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have h := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.mul_I_re, Complex.mul_I_re,
    Complex.neg_im, neg_neg] at h
  linarith [exp_le_exp.mpr (le_abs_self z.im), exp_le_exp.mpr (neg_le_abs z.im)]

open scoped ComplexConjugate in
private lemma gamma_half (z : ℂ) (hz : z.re = 1/2) :
    exp (-π * |z.im| / 2) ≤ ‖Complex.Gamma z‖ := by
  have hconj : 1 - z = conj z := by
    apply Complex.ext <;> simp; linarith
  have h := congrArg norm (Complex.Gamma_mul_Gamma_one_sub z)
  rw [hconj, Complex.Gamma_conj, norm_mul, Complex.norm_conj, norm_div,
    Complex.norm_of_nonneg pi_pos.le] at h
  have hs : 0 < ‖Complex.sin (π * z)‖ := by
    by_contra! hh
    rw [le_antisymm hh (norm_nonneg _), div_zero] at h
    have hp := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos
      (show 0 < z.re by linarith))
    exact (mul_pos hp hp).ne' h
  have hb := sin_bound (π * z)
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    abs_mul, abs_of_pos pi_pos] at hb
  apply (sq_le_sq₀ (exp_pos _).le (norm_nonneg _)).mp
  rw [sq, sq, ← exp_add, h, show -π * |z.im| / 2 + -π * |z.im| / 2 =
      -(π * |z.im|) by ring, exp_neg, ← one_div]
  exact div_le_div₀ pi_pos.le (by linarith [pi_gt_three]) hs hb

/- The Euler series lower estimate follows xiao-qiu-qiu's Za01.Gamma.Result. -/
private def majorant : ℝ := ∑' n : ℕ, ‖LSeries.term 1 2 n‖

private theorem majorant_nonneg : 0 ≤ majorant :=
  tsum_nonneg fun _ => norm_nonneg _

private theorem dirichlet_bound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (s : ℂ) (hs : 4 ≤ s.re) : ‖LSeries f s‖ ≤ majorant := by
  have hsum : Summable (LSeries.term 1 2) := LSeriesSummable_one_iff.mpr (by norm_num)
  have hterm (n : ℕ) : ‖LSeries.term f s n‖ ≤ ‖LSeries.term 1 2 n‖ := by
    refine (LSeries.norm_term_le_of_re_le_re f (s := 2) (s' := s) ?_ n).trans ?_
    · norm_num
      linarith
    · exact LSeries.norm_term_le 2 (by simpa using hf n)
  have hnorm := (Summable.of_norm_bounded hsum.norm hterm).norm
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hterm hsum.norm)

private theorem zeta_lower (s : ℂ) (hs : 4 ≤ s.re) :
    1 ≤ ‖riemannZeta s‖ * majorant := by
  have h := LSeries_one_mul_Lseries_moebius (s := s) (by linarith)
  rw [LSeries_one_eq_riemannZeta (by linarith : 1 < s.re)] at h
  have hm := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_mul, norm_one] at hm
  refine hm.symm.trans_le (mul_le_mul_of_nonneg_left (dirichlet_bound _ ?_ s hs) (norm_nonneg _))
  intro n
  norm_cast
  exact ArithmeticFunction.abs_moebius_le_one

private theorem majorant_pos : 0 < majorant := by
  have h := zeta_lower 4 (by norm_num)
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h) (norm_nonneg _)

private theorem xi_anchor :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, s.re = 5 →
      exp (-π * |s.im| / 4) ≤ B * ‖xi s‖ := by
  let a := π ^ ((-5 : ℝ) / 2)
  have ha : 0 < a := Real.rpow_pos_of_pos pi_pos _
  refine ⟨majorant / a, div_pos majorant_pos ha, ?_⟩
  intro s hs
  let t := s / 2 - 2
  have ht : t.re = 1/2 := by norm_num [t, hs]
  have hi : t.im = s.im/2 := by norm_num [t]
  have h1 := gamma_half t ht
  rw [hi, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
    show -π * (|s.im|/2) / 2 = -π * |s.im| / 4 by ring] at h1
  have h2 := Complex.norm_Gamma_le_norm_Gamma_add_one (s := t + 1)
    ((by simp [ht] : 1 ≤ (t + 1).re).trans (Complex.re_le_norm _))
  rw [show t + 1 + 1 = s / 2 by unfold t; ring,
    Complex.Gamma_add_one t (Complex.ne_zero_of_re_pos (by linarith)), norm_mul] at h2
  have hg : exp (-π * |s.im| / 4) ≤ 2 * ‖Complex.Gamma (s/2)‖ := by
    have hk := mul_le_mul_of_nonneg_right (Complex.re_le_norm t) (norm_nonneg (Complex.Gamma t))
    rw [ht] at hk
    linarith
  have h3 : 4 ≤ s.re := by linarith
  have h4 : 4 ≤ ‖s‖ * ‖s-1‖ := by
    have hp : 4 ≤ ‖s-1‖ := (by simp [hs]; norm_num : 4 ≤ (s-1).re).trans (Complex.re_le_norm _)
    exact (by norm_num : (4:ℝ) ≤ 4 * 4).trans (mul_le_mul (h3.trans (Complex.re_le_norm s)) hp (by norm_num) (norm_nonneg _))
  rw [ZetaWindow.Gamma.xi_norm s h3, Complex.Gammaℝ_def, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos pi_pos, Complex.div_ofNat_re, Complex.neg_re, hs]
  calc
    _ ≤ 2 * ‖Complex.Gamma (s/2)‖ * (‖riemannZeta s‖ * majorant) :=
      hg.trans (le_mul_of_one_le_right (by positivity) (zeta_lower s h3))
    _ ≤ ‖s‖ * ‖s-1‖ / 2 * ‖Complex.Gamma (s/2)‖ * (‖riemannZeta s‖ * majorant) := by
      have := majorant_pos
      gcongr
      linarith
    _ = majorant / a * (‖s‖ * ‖s-1‖ * (a * ‖Complex.Gamma (s/2)‖ * ‖riemannZeta s‖) / 2) := by
      field_simp

open Complex.HadamardThreeLines in
private theorem propagate {c : ℂ} {r M : ℝ} (hr : |r| ≤ 6) (hm : 0 < M)
    (hb : ∀ w : ℂ, ‖w‖ ≤ 3072 → ‖xi (c + w)‖ ≤ exp M)
    (ha : exp (-M) ≤ ‖xi (c + r)‖) :
    ∃ w : ℂ, ‖w‖ ≤ 1/60 ∧ exp (-4 * M) ≤ ‖xi (c + w)‖ := by
  by_contra! hh
  let L := log 512
  have hl : 0 < L := log_pos (by norm_num)
  let f := fun z : ℂ => xi (c + r * Complex.exp z)
  have hf : Differentiable ℂ f := xi_diff.comp (by fun_prop :
    Differentiable ℂ (fun z : ℂ => c + r * Complex.exp z))
  have hb' (z : ℂ) (hz : z.re ≤ L) : ‖f z‖ ≤ exp M := by
    apply hb
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have h := exp_le_exp.mpr hz
    unfold L at h
    rw [exp_log (by norm_num)] at h
    exact (mul_le_mul hr h (exp_pos _).le (by norm_num)).trans (by norm_num)
  have h0 : (0 : ℂ) ∈ verticalClosedStrip (-L) L := by
    exact ⟨by simp; linarith, by simpa using hl.le⟩
  have hbd : BddAbove ((norm ∘ f) '' verticalClosedStrip (-L) L) := by
    refine ⟨exp M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hb' z hz.2
  have hleft (z : ℂ) (hz : z.re = -L) : ‖f z‖ ≤ exp (-4 * M) := by
    refine (hh _ ?_).le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hz,
      exp_neg, show exp L = 512 from exp_log (by norm_num)]
    linarith
  have h := norm_le_interp_of_mem_verticalClosedStrip' (a := exp (-4 * M)) (b := exp M)
    (by linarith : -L < L) h0 hf.diffContOnCl hbd hleft (fun z hz => hb' z (le_of_eq hz))
  have hhalf : ((0:ℂ).re - -L) / (L - -L) = 1/2 := by
    rw [Complex.zero_re, div_eq_iff (by linarith : L - -L ≠ 0)]
    ring
  rw [hhalf, ← exp_mul, ← exp_mul, ← exp_add] at h
  change ‖xi (c + r * Complex.exp 0)‖ ≤ _ at h
  rw [Complex.exp_zero, mul_one] at h
  linarith [exp_le_exp.mp (ha.trans h)]

private lemma log_budget (A D δ : ℝ) (hA : 0 < A) (hd : 0 < δ) :
    ∃ K : ℝ, ∀ t : ℝ, 15 * (A * ((3100 + |t|) * log (3100 + |t|)) +
      π * |t| + D) ≤ K + δ * t^2 := by
  let η := δ / 60
  let b := η / A
  let c := π - A * log b
  have he : 0 < η := by unfold η; positivity
  have hb : 0 < b := div_pos he hA
  refine ⟨15 * (4 * η * 3100^2 + c^2 / (4 * η) + D), ?_⟩
  intro t
  let x := 3100 + |t|
  have hx : 0 < x := by unfold x; positivity
  have hl := log_le_sub_one_of_pos (mul_pos hb hx)
  rw [log_mul hb.ne' hx.ne'] at hl
  have h1 : A * (x * log x) + π * |t| ≤ η * x^2 + c*x := by
    have h2 := mul_le_mul_of_nonneg_left hl (mul_pos hA hx).le
    have h3 : A * b = η := mul_div_cancel₀ _ hA.ne'
    have h4 : π * |t| ≤ π * x :=
      mul_le_mul_of_nonneg_left (by unfold x; linarith) pi_pos.le
    unfold c
    linarith only [h2, h4, congrArg (fun v : ℝ => v*x^2) h3, mul_pos hA hx]
  have hc : c*x ≤ η * x^2 + c^2 / (4 * η) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4 * η)]
    nlinarith only [sq_nonneg (c - 2 * η * x)]
  have hx2 : x^2 ≤ 2 * 3100^2 + 2 * t^2 := by
    unfold x
    nlinarith only [sq_nonneg (3100 - |t|), sq_abs t]
  have h2 := mul_le_mul_of_nonneg_left hx2 he.le
  change 15 * (A * (x * log x) + π * |t| + D) ≤ _
  have hδ : δ * t^2 = 60 * η * t^2 := by unfold η; ring
  linarith only [h1, hc, h2, hδ]

private lemma local_bound {Q : ℂ → ℂ} {z : ℂ} {M : ℝ}
    (hz : |z.re| ≤ 3/4) (hm : 0 < M)
    (hq : AnalyticOnNhd ℂ Q {z : ℂ | |z.re| < 1})
    (hf : ∀ y : ℂ, |y.re| ≤ 9/10 → ‖Q y * xi (y+1/2)‖ ≤ exp M)
    (hb : ∀ w : ℂ, ‖w‖ ≤ 3072 → ‖xi (z + 1/2 + w)‖ ≤ exp M)
    (ha : exp (-M) ≤ ‖xi (z + 1/2 + ((5 - (z + 1/2).re : ℝ) : ℂ))‖) :
    ‖Q z‖ ≤ exp (15 * M) := by
  have hr : |5 - (z + 1/2).re| ≤ 6 := by
    norm_num
    rw [abs_le] at hz ⊢
    constructor <;> linarith
  obtain ⟨w, hw, hw'⟩ := propagate hr hm hb ha
  let G := fun v : ℂ => xi (z + w + v + 1/2)
  let P := fun v : ℂ => Q (z + w + v)
  have hG : Differentiable ℂ G := xi_diff.comp
    (by fun_prop : Differentiable ℂ (fun v : ℂ => z + w + v + 1/2))
  have hs (v : ℂ) (hv : ‖v‖ ≤ 3 * (1/30 : ℝ)) : |(z + w + v).re| ≤ 9/10 := by
    rw [Complex.add_re, Complex.add_re]
    linarith [abs_add_le (z.re + w.re) v.re, abs_add_le z.re w.re,
      Complex.abs_re_le_norm w, Complex.abs_re_le_norm v]
  have hP : DifferentiableOn ℂ P (closedBall (0 : ℂ) (3 * (1/30))) := by
    intro v hv
    rw [mem_closedBall, dist_zero_right] at hv
    have hd := hq (z + w + v) (show |(z + w + v).re| < 1 by linarith [hs v hv])
    exact (hd.differentiableAt.comp v
      (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => z + w + v) v)).differentiableWithinAt
  have h0 : exp (-4 * M) ≤ ‖G 0‖ := by
    unfold G
    rw [show z + w + 0 + 1/2 = z + 1/2 + w by ring]
    exact hw'
  have hp := (exp_pos _).trans_le h0
  have hB (v : ℂ) (hv : ‖v‖ = 3 * (1/30 : ℝ)) :
      ‖G v‖ ≤ exp M ∧ ‖P v * G v‖ ≤ exp M := by
    refine ⟨?_, hf _ (hs v hv.le)⟩
    unfold G
    rw [show z + w + v + 1/2 = z + 1/2 + (w+v) by ring]
    exact hb _ (by linarith [norm_add_le w v])
  have hh := quotient_disk hG hP (norm_pos_iff.mp hp) (by norm_num)
    (z := -w) (by rw [norm_neg]; linarith) hB
  have he : P (-w) = Q z := by simp [P]
  rw [he] at hh
  exact hh.trans (exp_le_exp.mpr (by linarith [(le_log_iff_exp_le hp).mpr h0]))

theorem ratio (F Q : ℂ → ℂ)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ 9/10 → ‖F z‖ ≤ C)
    (hq : AnalyticOnNhd ℂ Q {z : ℂ | |z.re| < 1})
    (he : ∀ z : ℂ, |z.re| < 1 → F z = xi (z + 1/2) * Q z) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.re| ≤ 3/4 →
      ‖Q z‖ ≤ M * Real.exp (δ * z.im^2) := by
  intro δ hd
  obtain ⟨C, hC, hF⟩ := hb
  obtain ⟨B, hB, hlow⟩ := xi_anchor
  have hg : growth xi := by
    rw [← phi_transform]
    exact trans_growth phi_cont phi_env
  obtain ⟨A, hA, hhigh⟩ := hg
  let D := 1 + |log B| + |log C|
  obtain ⟨K, hK⟩ := log_budget A D δ hA hd
  refine ⟨exp K, exp_pos _, ?_⟩
  intro z hz
  let x := 3100 + |z.im|
  let M := A * (x * log x) + π * |z.im| + D
  have hx : 1 ≤ x := by unfold x; linarith [abs_nonneg z.im]
  have hpos : 0 ≤ A * (x * log x) :=
    mul_nonneg hA.le (mul_nonneg (by linarith) (log_nonneg hx))
  have hpi := mul_nonneg pi_pos.le (abs_nonneg z.im)
  have hm : 0 < M := by
    unfold M D
    linarith [abs_nonneg (log C), abs_nonneg (log B)]
  rw [← exp_add]
  refine le_trans (b := exp (15 * M)) ?_ (exp_le_exp.mpr (hK z.im))
  apply local_bound hz hm hq
  · intro y hy
    rw [mul_comm, ← he y (by linarith)]
    refine (hF y hy).trans ((log_le_iff_le_exp hC).mp ?_)
    unfold M D
    linarith [abs_nonneg (log B), le_abs_self (log C)]
  · intro w hw
    let s := z + 1/2 + w
    have hs : 2 + ‖s‖ ≤ x := by
      have hhalf : ‖(1 : ℂ)/2‖ = 1/2 := by norm_num
      unfold s x
      linarith [norm_add_le (z+1/2) w, norm_add_le z (1/2),
        Complex.norm_le_abs_re_add_abs_im z]
    have hlog := log_le_log (by positivity : 0 < 2 + ‖s‖) hs
    have hl := log_nonneg (by linarith [norm_nonneg s] : 1 ≤ 2 + ‖s‖)
    have hprod := mul_le_mul (show 1 + ‖s‖ ≤ x by linarith) hlog hl (by linarith)
    refine (hhigh s).trans (exp_le_exp.mpr ?_)
    unfold M D
    linarith [mul_le_mul_of_nonneg_left hprod hA.le,
      abs_nonneg (log B), abs_nonneg (log C)]
  · let s := z + 1/2 + ((5 - (z + 1/2).re : ℝ) : ℂ)
    have hs : s.re = 5 := by simp only [s, Complex.add_re, Complex.ofReal_re]; ring
    have hi : s.im = z.im := by norm_num [s]
    have h := hlow s hs
    rw [hi] at h
    apply le_of_mul_le_mul_left _ hB
    refine le_trans ?_ h
    rw [← exp_log hB, ← exp_add]
    apply exp_le_exp.mpr
    unfold M D
    linarith [le_abs_self (log B), abs_nonneg (log C)]

end PhiCone
