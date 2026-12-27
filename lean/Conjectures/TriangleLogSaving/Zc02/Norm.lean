import Conjectures.TriangleLogSaving.Zc02.Defs

/- Adapted from allezgavin's earlier ZC01 work (Codex, GPT-6.3 Astra). -/

open MeasureTheory
noncomputable section
namespace ZDensityWindow

private lemma compact_of_box {f : ℝ → ℝ} {R : ℝ} (hb : box f R) :
    HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun x hx => hb x ?_
  simpa [Metric.mem_closedBall, Real.dist_eq] using hx

private lemma sum_J {r q : ℝ → ℝ} {R : ℝ} (hr : smooth r) (hq : smooth q)
    (hb : box r R) (he : box q (5*R)) (M y : ℝ) (j : ℕ) :
    J (fun x => r x + M*q x) y j = J r y j + (M:ℂ)*J q y j := by
  let P := fun x : ℝ => (x:ℂ)^j * Complex.exp (Complex.I*(y*x:ℝ))
  have pc : Continuous P := by unfold P; fun_prop
  have rc := (hr 0).continuous
  have qc := (hq 0).continuous
  have ri : Integrable (fun x => P x * (r x:ℂ)) := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun x hx => ?_
    have h : R < |x| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
    simp only [hb x h, Complex.ofReal_zero, mul_zero]
  have qi : Integrable (fun x => (M:ℂ) * (P x * (q x:ℂ))) := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (5*R)) fun x hx => ?_
    have h : 5*R < |x| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
    simp only [he x h, Complex.ofReal_zero, mul_zero]
  unfold J
  rw [← integral_const_mul, ← integral_add ri qi]
  apply integral_congr_ae
  filter_upwards with x
  dsimp [P]
  push_cast
  ring

private lemma scale_J (u : ℝ → ℝ) (c y : ℝ) (j : ℕ) :
    J (fun x => c*u x) y j = (c:ℂ)*J u y j := by
  unfold J
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Complex.ofReal_mul]
  ring

private lemma mass_bound {R M : ℝ} {u : ℝ → ℝ} (hR : 1 ≤ R)
    (hi : Integrable u) (hb : box u (5*R)) (hm : ∀ x, u x ≤ 2*M) :
    (∫ x, u x) ≤ 20*R*M := by
  let S := Set.Icc (-(5*R)) (5*R)
  have hz (x : ℝ) (hx : x ∉ S) : u x = 0 := hb x (lt_of_not_ge fun h => hx (abs_le.mp h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _x in S, 2*M := by
      apply integral_mono hi.integrableOn _ hm
      exact integrableOn_const (by simp [S])
    _ = 20*R*M := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -(5*R) ≤ 5*R),
        smul_eq_mul]
      ring

theorem normalize {R M g : ℝ} {Z : Finset ℝ} {r q : ℝ → ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hr : smooth r) (hs : sym r) (hb : box r R) (hm : ∀ x, |r x| ≤ M)
    (hg : J r g 0 = 1)
    (hk : ∀ y ∈ Z.erase g, ∀ j : ℕ, j < mu y → J r y j = 0)
    (hq : smooth q) (ht : sym q) (he : box q (5*R)) (h0 : ∀ x, 0 ≤ q x)
    (h1 : ∀ x, q x ≤ 1) (h2 : ∀ x, |x| ≤ R → q x = 1)
    (h3 : ∀ y ∈ Z, ∀ j : ℕ, j < mu y → J q y j = 0) (hgZ : g ∈ Z) (hmu : 0 < mu g) :
    ∃ f : ℝ → ℝ, smooth f ∧ sym f ∧ box f (5*R) ∧ (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x) = 1 ∧
      (∀ y ∈ Z.erase g, ∀ j : ℕ, j < mu y → J f y j = 0) ∧
      1 / (20*R*M) ≤ ‖J f g 0‖ := by
  let u := fun x => r x + M*q x
  have us : smooth u := fun l => (hr l).add (contDiff_const.mul (hq l))
  have uc : Continuous u := (us 0).continuous
  have ub : box u (5*R) := by
    intro x hx
    simp only [u, he x hx, hb x (by linarith), mul_zero, add_zero]
  have un : ∀ x, 0 ≤ u x := by
    intro x
    dsimp [u]
    rcases le_or_gt |x| R with hx | hx
    · rw [h2 x hx, mul_one]
      linarith [(abs_le.mp (hm x)).1]
    · rw [hb x hx, zero_add]
      exact mul_nonneg (by linarith) (h0 x)
  have um : ∀ x, u x ≤ 2*M := by
    intro x
    dsimp [u]
    linarith [(abs_le.mp (hm x)).2, mul_le_mul_of_nonneg_left (h1 x) (by linarith : 0 ≤ M)]
  have uj : J u g 0 = 1 := by
    unfold u
    rw [sum_J hr hq hb he, hg, h3 g hgZ 0 hmu, mul_zero, add_zero]
  have ux : ∃ x, u x ≠ 0 := by
    by_contra! hz
    simp [J, hz] at uj
  obtain ⟨x, hx⟩ := ux
  have hp := compact_of_box ub
  have ui : Integrable u := uc.integrable_of_hasCompactSupport hp
  let D := ∫ x, u x
  have hd : 0 < D := uc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hp un hx
  have hu : D ≤ 20*R*M := mass_bound hR ui ub um
  refine ⟨fun x => D⁻¹ * u x, fun l => contDiff_const.mul (us l), ?_, ?_,
    fun x => mul_nonneg (inv_nonneg.mpr hd.le) (un x), ui.const_mul _, ?_, ?_, ?_⟩
  · intro z
    simp only [u, hs z, ht z]
  · intro z hz
    simp only [ub z hz, mul_zero]
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hd.ne'
  · intro y hy j hj
    rw [scale_J]
    unfold u
    rw [sum_J hr hq hb he, hk y hy j hj, h3 y (Finset.mem_of_mem_erase hy) j hj]
    ring
  · rw [scale_J, uj, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd)]
    exact one_div_le_one_div_of_le hd hu |>.trans_eq (one_div D)

end ZDensityWindow
