import Conjectures.EdgePublic.GeoPotentialRangeGeometry.RangeAPI

noncomputable section
open Filter MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace ContDiff
namespace PotentialRange.Loc
variable {d : ℕ} {s R : ℝ} {v w : Flat d → ℝ}

def hat (v : Flat d → ℝ) : Flat d → ℂ := 𝓕 (fun x => (v x : ℂ))

theorem testLp (h : FrTest v) (p : ENNReal) : MemLp v p := by
  obtain ⟨hm, hc, B, hb⟩ := h
  exact hc.memLp_of_bound hm.aestronglyMeasurable B (ae_of_all _ fun x => by
    simpa using hb x)

theorem testLpC (h : FrTest v) (p : ENNReal) : MemLp (fun x => (v x : ℂ)) p := by
  obtain ⟨hm, hc, B, hb⟩ := h
  have hc' : HasCompactSupport (fun x => (v x : ℂ)) := hc.comp_left Complex.ofReal_zero
  exact hc'.memLp_of_bound (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    B (ae_of_all _ fun x => by simpa using hb x)

theorem testInt (h : FrTest v) : Integrable v :=
  memLp_one_iff_integrable.mp (testLp h 1)

theorem testCut (χ : Window d) (R : ℝ) (h : FrTest v) :
    FrTest (fun x => χ.cut R x * v x) := by
  obtain ⟨hm, hc, B, hb⟩ := h
  have hcut : Continuous (χ.cut R) := by
    unfold Window.cut
    exact χ.smooth.continuous.comp (show Continuous (fun x : Flat d => R⁻¹ • x) by fun_prop)
  refine ⟨hcut.measurable.mul hm, hc.mul_left, B, fun x => ?_⟩
  rw [abs_mul, Window.cut, abs_of_nonneg (χ.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (χ.bound _)).trans (hb x)

theorem fourier_cont {f : Flat d → ℂ} (hf : Integrable f) : Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
  exact BoundedContinuousFunction.continuous _

theorem hat_cont (h : FrTest v) : Continuous (hat v) := fourier_cont (testInt h).ofReal

theorem hat_bound (v : Flat d → ℝ) (ξ : Flat d) :
    ‖hat v ξ‖ ≤ ∫ x, |v x| := by
  simpa [hat] using Real.norm_fourier_le_integral_norm (fun x => (v x : ℂ)) ξ

theorem neg_hat (v : Flat d → ℝ) (ξ : Flat d) :
    hat v (-ξ) = conj (hat v ξ) := by
  simp only [hat, Real.fourier_eq, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [Circle.smul_def, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

theorem swap_fourier {f g : Flat d → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ ξ, 𝓕 f ξ * g ξ = ∫ x, f x * 𝓕 g x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ (Flat d))
    Real.continuous_fourierChar continuous_inner hf hg

/-- Compare the classical and Hilbert-space transforms using compact smooth real tests. -/
theorem hat_eq_L2 (h : FrTest v) :
    hat v =ᵐ[volume] ⇑(𝓕 ((testLpC h 2).toLp _) : Lp ℂ 2 (volume : Measure (Flat d))) := by
  let F := (testLpC h 2).toLp _
  apply ae_eq_of_integral_contDiff_smul_eq (hat_cont h).locallyIntegrable
    ((Lp.memLp (𝓕 F)).locallyIntegrable (by norm_num))
  intro g hg hc
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  let G := hc'.toSchwartzMap hg'
  calc
    _ = ∫ ξ, 𝓕 (fun x => (v x : ℂ)) ξ * G ξ := by
      apply integral_congr_ae
      filter_upwards with ξ
      change g ξ • hat v ξ = hat v ξ * (g ξ : ℂ)
      rw [mul_comm, Complex.real_smul]
    _ = ∫ x, (v x : ℂ) * 𝓕 (G : Flat d → ℂ) x :=
      swap_fourier (testInt h).ofReal G.integrable
    _ = Lp.toTemperedDistribution F (𝓕 G) := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [(testLpC h 2).coeFn_toLp] with x hx
      change (v x : ℂ) * 𝓕 (G : Flat d → ℂ) x = 𝓕 (G : Flat d → ℂ) x • F x
      rw [show F x = (v x : ℂ) from hx, smul_eq_mul, mul_comm]
    _ = Lp.toTemperedDistribution (𝓕 F) G := by
      rw [← TemperedDistribution.fourier_apply, Lp.fourier_toTemperedDistribution_eq]
    _ = _ := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards with x
      change (g x : ℂ) • 𝓕 F x = g x • 𝓕 F x
      rw [smul_eq_mul, Complex.real_smul]

theorem hat_sq_int (h : FrTest v) : Integrable (fun ξ => ‖hat v ξ‖ ^ 2) := by
  have hm : MemLp (hat v) 2 := (Lp.memLp (𝓕 ((testLpC h 2).toLp _) : Lp ℂ 2 (volume : Measure (Flat d)))).ae_eq (hat_eq_L2 h).symm
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

theorem hat_plancherel (h : FrTest v) :
    (∫ ξ, ‖hat v ξ‖ ^ 2) = ∫ x, (v x) ^ 2 := by
  let F := (testLpC h 2).toLp _
  have H : (∫ ξ, ‖𝓕 F ξ‖ ^ 2) = ∫ x, ‖F x‖ ^ 2 := by
    apply Complex.ofRealLI.injective
    have hF := Lp.inner_fourier_eq F F
    rw [L2.inner_def, L2.inner_def] at hF
    simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using hF
  calc
    _ = ∫ ξ, ‖𝓕 F ξ‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hat_eq_L2 h] with ξ hξ
      rw [hξ]
    _ = _ := H
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(testLpC h 2).coeFn_toLp] with x hx
      rw [show F x = (v x : ℂ) from hx]
      simp

end PotentialRange.Loc
end

noncomputable section
open MeasureTheory
namespace PotentialRange

private theorem fr_lip_mul {d : ℕ} (χ : Window d) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Flat d,
      |‖x‖*(χ.f x)^p - ‖y‖*(χ.f y)^p| ≤ C * ‖x-y‖ := by
  let g := fun x => (χ.f x)^p
  have hp' : 0 < p := by linarith
  have hg : ContDiff ℝ 1 g := by
    have hh := Real.contDiff_rpow_const_of_le (n := 1) (p := p) (by simpa)
    exact hh.comp (χ.smooth.of_le (by norm_num))
  have hzero (z : Flat d) (h : 2 ≤ ‖z‖) : g z = 0 := by
    simp [g, χ.outer z h, Real.zero_rpow hp'.ne']
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:Flat d) 2) ?_
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    exact hzero z hz.le
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by norm_num)
  refine ⟨2*(C:ℝ)+1, by positivity, ?_⟩
  have first (x y : Flat d) (hx : ‖x‖ ≤ 2) :
      |‖x‖ * g x - ‖y‖ * g y| ≤ (2*(C:ℝ)+1) * ‖x-y‖ := by
    have hy : |g y| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (χ.nonneg y) _)]
      exact Real.rpow_le_one (χ.nonneg y) (χ.bound y) hp'.le
    have hxy := hC.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at hxy
    calc
      _ = |‖x‖ * (g x-g y) + (‖x‖-‖y‖)*g y| := by congr 1; ring
      _ ≤ |‖x‖ * (g x-g y)| + |(‖x‖-‖y‖)*g y| := abs_add_le _ _
      _ ≤ 2 * ((C:ℝ)*‖x-y‖) + ‖x-y‖ * 1 := by
        simp only [abs_mul, abs_norm]
        exact add_le_add (mul_le_mul hx hxy (abs_nonneg _) (by norm_num))
          (mul_le_mul (abs_norm_sub_norm_le x y) hy (abs_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  intro x y
  change |‖x‖ * g x - ‖y‖ * g y| ≤ _
  rcases le_or_gt ‖x‖ 2 with hx | hx
  · exact first x y hx
  rcases le_or_gt ‖y‖ 2 with hy | hy
  · rw [abs_sub_comm, norm_sub_rev]
    exact first y x hy
  simp only [hzero x hx.le, hzero y hy.le, mul_zero, sub_zero, abs_zero]
  positivity

theorem Window.symbol_gap {d : ℕ} {s : ℝ} (χ : Window d) (_hd : 2 ≤ d)
    (hs : -2 < s) (hsd : s < (d:ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (ξ η : Flat d),
      |χ.symbol s j ξ - χ.symbol s j η| ≤
        ε * Real.sqrt (χ.symbol s j ξ * χ.symbol s j η) + C * ‖ξ-η‖ ^ ((d:ℝ)-s) := by
  let α := (d:ℝ)-s
  have ha : 0 < α := sub_pos.mpr hsd
  let p := ((↑(d+4:ℕ)):ℝ)/α
  have hp : 1 ≤ p := by
    unfold p
    rw [le_div_iff₀ ha, one_mul]
    unfold α
    push_cast
    linarith
  obtain ⟨L,hL,hg⟩ := fr_lip_mul χ hp
  intro ε hε
  obtain ⟨K,hK,hbound⟩ := PotentialRange.symbol_gap ha hε
  refine ⟨K*L^α, by positivity, ?_⟩
  intro j ξ η
  let R := (2:ℝ)^j
  have hR : 0 < R := by unfold R; positivity
  let a := fun x => ‖x‖*(χ.f (R⁻¹ • x))^p
  have hnn (x : Flat d) : 0 ≤ a x :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (χ.nonneg _) _)
  have he (x : Flat d) : χ.symbol s j x = (a x)^α := by
    unfold a
    rw [Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg (χ.nonneg _) _),
      ← Real.rpow_mul (χ.nonneg _), show p*α=↑(d+4:ℕ) by
        unfold p; exact div_mul_cancel₀ _ ha.ne', Real.rpow_natCast]
    rfl
  have hl : |a ξ - a η| ≤ L * ‖ξ-η‖ := by
    have h := hg (R⁻¹ • ξ) (R⁻¹ • η)
    rw [← smul_sub, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), mul_assoc, mul_assoc, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hR), mul_left_comm L] at h
    exact le_of_mul_le_mul_left h (inv_pos.mpr hR)
  rw [he, he]
  refine (hbound _ _ (hnn ξ) (hnn η)).trans (add_le_add le_rfl ?_)
  rw [mul_assoc, ← Real.mul_rpow hL.le (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hl ha.le) hK.le

end PotentialRange
end

/-!
# The fixed-shift estimate for the localization commutator

Apply Young's inequality before integrating. Translating one of the
quadratic terms then gives the exact Fourier energies. The unweighted
terms use Plancherel and the pointwise contraction of the cutoff.
-/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace PotentialRange.Loc
variable {d : ℕ}

def E (m v : Flat d → ℝ) := ∫ ξ, m ξ * ‖hat v ξ‖ ^ 2

namespace Shift

theorem symbol_nonneg (χ : Window d) (s : ℝ) (j : ℕ) (ξ : Flat d) :
    0 ≤ χ.symbol s j ξ :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (pow_nonneg (χ.nonneg _) _)

theorem symbol_cont (χ : Window d) {s : ℝ} (hsd : s < (d:ℝ)) (j : ℕ) :
    Continuous (χ.symbol s j) := by
  have hc : Continuous (χ.cut ((2:ℝ)^j)) :=
    χ.smooth.continuous.comp
      (show Continuous (fun z : Flat d => ((2:ℝ)^j)⁻¹ • z) by fun_prop)
  exact (continuous_norm.rpow_const (p := (d:ℝ)-s)
    (fun _ => Or.inr (sub_nonneg.mpr hsd.le))).mul (hc.pow _)

theorem symbol_compact (χ : Window d) (s : ℝ) (j : ℕ) :
    HasCompactSupport (χ.symbol s j) := by
  let R := (2:ℝ)^j
  have hR : 0 < R := by unfold R; positivity
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Flat d) (2*R)) ?_
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  have hc : χ.cut R ξ = 0 := by
    apply χ.outer
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div,
      le_div_iff₀ hR]
    exact hξ.le
  change ‖ξ‖ ^ ((d:ℝ)-s) * (χ.cut R ξ)^(d+4) = 0
  simp [hc]

theorem int_E (χ : Window d) {s : ℝ} (hsd : s < (d:ℝ)) (j : ℕ)
    {v : Flat d → ℝ} (h : FrTest v) :
    Integrable (fun ξ => χ.symbol s j ξ * ‖hat v ξ‖ ^ 2) :=
  ((symbol_cont χ hsd j).mul ((hat_cont h).norm.pow 2)).integrable_of_hasCompactSupport
    (symbol_compact χ s j).mul_right

theorem cut_sq (χ : Window d) (R : ℝ) {v : Flat d → ℝ} (hv : FrTest v) :
    (∫ x, (χ.cut R x * v x)^2) ≤ ∫ x, (v x)^2 := by
  have int {u : Flat d → ℝ} (hu : FrTest u) : Integrable (fun x => (u x)^2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hu.1.aestronglyMeasurable).mp (testLp hu 2)
  refine integral_mono (int (testCut χ R hv)) (int hv) fun x => ?_
  simp only [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (χ.nonneg _) (χ.bound _))

private theorem weighted_product {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    Real.sqrt (a*b)*x*y ≤ a*y^2 + b*x^2 := by
  have aux := sq_nonneg (Real.sqrt a*y - Real.sqrt b*x)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at aux
  rw [Real.sqrt_mul ha]
  linarith only [aux, mul_nonneg ha (sq_nonneg y), mul_nonneg hb (sq_nonneg x)]

theorem scalar {a b x y ε D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hgap : |a - b| ≤ ε * Real.sqrt (a*b) + D) :
    |a - b| * x * y ≤ ε * (a*y^2 + b*x^2) + D/2 * (y^2 + x^2) := by
  calc
    _ ≤ (ε * Real.sqrt (a*b) + D) * x * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgap hx) hy
    _ = ε * (Real.sqrt (a*b)*x*y) + D * (x*y) := by ring
    _ ≤ ε * (a*y^2 + b*x^2) + D * ((y^2+x^2)/2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (weighted_product ha hb x y) hε)
        (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (x-y)]) hD)
    _ = _ := by ring

end Shift

/-- The shift is arbitrary. Neither the constant nor the relative error
depends on the frequency truncation, spatial scale, or test function. -/
theorem shift_bound {s : ℝ} (χ : Window d) (hd : 2 ≤ d) (hs : -2 < s)
    (hsd : s < (d:ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (R : ℝ) (v : Flat d → ℝ),
      FrTest v → ∀ t : Flat d,
      let w := fun x => χ.cut R x * v x
      let m := χ.symbol s j
      ‖∫ ξ, ((m (ξ+t) - m ξ : ℝ) : ℂ) * hat v ξ * hat w (-(ξ+t))‖ ≤
        ε * (E m w + E m v) + C * ‖t‖ ^ ((d:ℝ)-s) * (∫ x, (v x)^2) := by
  intro ε hε
  obtain ⟨C, hC, hg⟩ := χ.symbol_gap hd hs hsd ε hε
  refine ⟨C, hC, ?_⟩
  intro j R v hv t w m
  have hw : FrTest w := testCut χ R hv
  let D := C * ‖t‖ ^ ((d:ℝ)-s)
  have hD : 0 ≤ D := mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _)
  let p (ξ : Flat d) := m (ξ+t) * ‖hat w (ξ+t)‖ ^ 2 + m ξ * ‖hat v ξ‖ ^ 2
  let q (ξ : Flat d) := ‖hat w (ξ+t)‖ ^ 2 + ‖hat v ξ‖ ^ 2
  have hp : Integrable p :=
    ((Shift.int_E χ hsd j hw).comp_add_right t).add (Shift.int_E χ hsd j hv)
  have hq : Integrable q := ((hat_sq_int hw).comp_add_right t).add (hat_sq_int hv)
  have ep : (∫ ξ, p ξ) = E m w + E m v := by
    unfold p
    rw [integral_add ((Shift.int_E χ hsd j hw).comp_add_right t) (Shift.int_E χ hsd j hv),
      integral_add_right_eq_self (fun ξ => m ξ * ‖hat w ξ‖ ^ 2) t]
    rfl
  have eq : (∫ ξ, q ξ) ≤ 2 * ∫ x, (v x)^2 := by
    unfold q
    rw [integral_add ((hat_sq_int hw).comp_add_right t) (hat_sq_int hv),
      integral_add_right_eq_self (fun ξ => ‖hat w ξ‖ ^ 2) t,
      hat_plancherel hw, hat_plancherel hv, two_mul]
    exact add_le_add_left (Shift.cut_sq χ R hv) _
  refine (norm_integral_le_of_norm_le ((hp.const_mul ε).add (hq.const_mul (D/2))) ?_).trans ?_
  · filter_upwards with ξ
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, neg_hat, Complex.norm_conj, Pi.add_apply]
    apply Shift.scalar (Shift.symbol_nonneg χ s j (ξ+t)) (Shift.symbol_nonneg χ s j ξ)
      (norm_nonneg _) (norm_nonneg _) hε.le hD
    simpa only [add_sub_cancel_left] using hg j (ξ+t) ξ
  · simp only [Pi.add_apply]
    rw [integral_add (hp.const_mul ε) (hq.const_mul (D/2)), integral_const_mul, integral_const_mul, ep]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ D/2 * (2 * ∫ x, (v x)^2) :=
        mul_le_mul_of_nonneg_left eq (div_nonneg hD (by norm_num))
      _ = D * (∫ x, (v x)^2) := by ring

end PotentialRange.Loc
end

noncomputable section
open Filter MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace ContDiff
namespace PotentialRange.Loc
variable {d : ℕ} {s R : ℝ} {v w : Flat d → ℝ}

open scoped Real

/-- A separable majorant for swapping the physical and frequency integrals. -/
theorem prod_int {f g : Flat d → ℂ} {B : ℝ}
    {H : Flat d → Flat d → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hH : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume))
    (h : ∀ x y, ‖H x y‖ ≤ ‖f x‖ * ‖g y‖ * B) :
    Integrable (Function.uncurry H) (volume.prod volume) :=
  ((hf.norm.mul_prod hg.norm).mul_const B).mono' hH
    (ae_of_all _ fun p => h p.1 p.2)

theorem inv_pair {f : Flat d → ℂ} (hv : FrTest v) (hf : Integrable f) (c : ℝ)
    (y ξ : Flat d) :
    (∫ x, (v x : ℂ) * (𝐞 (-⟪x,ξ⟫) : ℂ) * 𝓕⁻ f (y - c • x)) =
    ∫ τ, f τ * (𝐞 ⟪τ,y⟫ : ℂ) * hat v (ξ + c • τ) := by
  simp_rw [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap]
  · apply integral_congr_ae
    filter_upwards with τ
    simp_rw [hat, Real.fourier_eq, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have H : -⟪x,ξ⟫ + ⟪τ,y-c • x⟫ = ⟪τ,y⟫ + -⟪x,ξ+c • τ⟫ := by
      rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm τ x]
      ring
    calc
      _ = (v x : ℂ) * f τ * (𝐞 (-⟪x,ξ⟫ + ⟪τ,y-c • x⟫) : ℂ) := by
        rw [AddChar.map_add_eq_mul, Circle.coe_mul]
        ring
      _ = _ := by
        rw [H, AddChar.map_add_eq_mul, Circle.coe_mul]
        ring
  · apply prod_int (B := 1) (testInt hv).ofReal hf
    · have h₁ : Continuous (fun p : Flat d × Flat d => (𝐞 (-⟪p.1,ξ⟫) : ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
      have h₂ : Continuous (fun p : Flat d × Flat d => (𝐞 ⟪p.2,y-c • p.1⟫ : ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
      exact ((testInt hv).ofReal.1.comp_fst.mul h₁.aestronglyMeasurable).mul
        (h₂.aestronglyMeasurable.mul hf.1.comp_snd)
    · intro x y
      simp

theorem inv_real_pair {f : Flat d → ℂ} (hv : FrTest v) (hf : Integrable f) (c : ℝ)
    (y : Flat d) :
    (∫ x, v x * (𝓕⁻ f (y - c • x)).re) =
    (∫ τ, f τ * (𝐞 ⟪τ,y⟫ : ℂ) * hat v (c • τ)).re := by
  have ht := inv_pair hv hf c y 0
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one,
    zero_add] at ht
  rw [← ht]
  have h₁ : Integrable (fun x => (v x : ℂ) * 𝓕⁻ f (y-c • x)) := by
    apply (testInt hv).ofReal.mul_bdd (c := ∫ τ, ‖f τ‖)
    · simp_rw [Real.fourierInv_eq_fourier_neg]
      exact ((fourier_cont hf).comp (show Continuous (fun x : Flat d => -(y-c • x)) by
        fun_prop)).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.fourierInv_eq_fourier_neg]
      exact Real.norm_fourier_le_integral_norm _ _
  change _ = RCLike.re (∫ x, (v x : ℂ) * 𝓕⁻ f (y-c • x))
  rw [← integral_re h₁]
  apply integral_congr_ae
  filter_upwards with x
  exact (Complex.re_ofReal_mul _ _).symm

theorem compact_window (χ : Window d) : HasCompactSupport χ.f := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Flat d) 2)
  intro x hx
  exact χ.outer x (le_of_not_ge (by simpa [Metric.mem_closedBall] using hx))

theorem schwartz_window (χ : Window d) :
    ∃ G : SchwartzMap (Flat d) ℂ, ∀ x, G x = (χ.f x : ℂ) := by
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ χ.f) := (compact_window χ).comp_left rfl
  have hd := χ.smooth
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ χ.f) := by fun_prop
  exact ⟨hc.toSchwartzMap hs, fun _ => rfl⟩

theorem window_int (χ : Window d) : Integrable (hat χ.f) := by
  obtain ⟨G,hG⟩ := schwartz_window χ
  have h : (G : Flat d → ℂ) = fun x => (χ.f x : ℂ) := funext hG
  unfold hat
  rw [← h]
  exact (𝓕 G).integrable

theorem window_moment (χ : Window d) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun τ => ‖hat χ.f τ‖ * ‖τ‖ ^ a) := by
  obtain ⟨G,hG⟩ := schwartz_window χ
  obtain ⟨n,hn⟩ := exists_nat_gt a
  have h : (G : Flat d → ℂ) = fun x => (χ.f x : ℂ) := funext hG
  unfold hat
  rw [← h]
  let F := 𝓕 G
  change Integrable (fun τ => ‖F τ‖ * ‖τ‖ ^ a)
  refine (F.integrable.norm.add (F.integrable_pow_mul volume n)).mono' ?_ ?_
  · exact (F.continuous.norm.mul ((Real.continuous_rpow_const ha).comp
      continuous_norm)).aestronglyMeasurable
  · filter_upwards with τ
    have h₁ : ‖τ‖ ^ a ≤ 1 + ‖τ‖ ^ n := by
      rcases le_total 1 ‖τ‖ with hτ | hτ
      · have hm := Real.rpow_le_rpow_of_exponent_le hτ hn.le
        rw [Real.rpow_natCast] at hm
        linarith
      · exact (Real.rpow_le_one (norm_nonneg _) hτ ha).trans
          (le_add_of_nonneg_right (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change _ ≤ ‖F τ‖ + ‖τ‖ ^ n * ‖F τ‖
    nlinarith [mul_le_mul_of_nonneg_left h₁ (norm_nonneg (F τ))]

theorem hat_cut (χ : Window d) (hv : FrTest v) (R : ℝ) (ξ : Flat d) :
    hat (fun x => χ.cut R x * v x) ξ =
      ∫ τ, hat χ.f τ * hat v (ξ - R⁻¹ • τ) := by
  have H := inv_pair hv (window_int χ) (-R⁻¹) 0 ξ
  have h : ∀ x : Flat d, 𝓕⁻ (hat χ.f) x = (χ.f x : ℂ) := by
    obtain ⟨G,hG⟩ := schwartz_window χ
    have h : (G : Flat d → ℂ) = fun x => (χ.f x : ℂ) := funext hG
    intro x
    unfold hat
    rw [← h]
    rw [G.continuous.fourierInv_fourier_eq G.integrable (𝓕 G).integrable]
    exact hG x
  simp only [inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, mul_one,
    neg_smul, sub_neg_eq_add, zero_add, ← sub_eq_add_neg, h] at H
  rw [← H]
  simp only [hat, Real.fourier_eq, Window.cut, Circle.smul_def, smul_eq_mul, Complex.ofReal_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

def kernelOf (m : Flat d → ℝ) (x : Flat d) : ℝ :=
  (𝓕⁻ (fun ξ => (m ξ : ℂ)) x).re

variable {m : Flat d → ℝ}

theorem conv_hat (hm : Integrable m) (hv : FrTest v) (x : Flat d) :
    frConv (kernelOf m) v x =
      (𝓕⁻ (fun ξ => (m ξ : ℂ) * hat v ξ) x).re := by
  have h := inv_real_pair hv hm.ofReal 1 x
  simp only [one_smul] at h
  unfold frConv kernelOf
  simp_rw [mul_comm _ (v _)]
  refine h.trans ?_
  rw [Real.fourierInv_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  rw [Circle.smul_def, smul_eq_mul]
  exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

theorem pair_hat (hm : Integrable m) (hv : FrTest v) (hw : FrTest w) :
    (∫ x, w x * frConv (kernelOf m) v x) =
    (∫ ξ, (m ξ : ℂ) * hat v ξ * hat w (-ξ)).re := by
  have hi : Integrable (fun ξ => (m ξ : ℂ) * hat v ξ) :=
    hm.ofReal.mul_bdd (hat_cont hv).aestronglyMeasurable (ae_of_all _ (hat_bound v))
  have h := inv_real_pair hw hi (-1) 0
  simp only [neg_smul, one_smul, sub_neg_eq_add, zero_add, inner_zero_right,
    AddChar.map_zero_eq_one, Circle.coe_one, mul_one] at h
  simp_rw [conv_hat hm hv]
  exact h

theorem energy_hat (hm : Integrable m) (hv : FrTest v) :
    frForm (kernelOf m) v = ∫ ξ, m ξ * ‖hat v ξ‖ ^ 2 := by
  unfold frForm
  rw [pair_hat hm hv hv]
  have H : ∀ ξ, (m ξ : ℂ) * hat v ξ * hat v (-ξ) =
      ((m ξ * ‖hat v ξ‖ ^ 2 : ℝ) : ℂ) := by
    intro ξ
    rw [neg_hat, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  simp_rw [H, integral_complex_ofReal, Complex.ofReal_re]

end PotentialRange.Loc
end

/-!
# Absorption after integration over the shift

Use a small relative error depending only on the Fourier mass of the
cutoff. Its moment of order d-s supplies the spatial scale factor.
-/

noncomputable section
open MeasureTheory

namespace PotentialRange.Loc
variable {d : ℕ}

theorem E_symbol_nonneg (χ : Window d) (s : ℝ) (j : ℕ) (v : Flat d → ℝ) :
    0 ≤ E (χ.symbol s j) v :=
  integral_nonneg fun ξ => mul_nonneg (Shift.symbol_nonneg χ s j ξ) (sq_nonneg _)

theorem outer {s : ℝ} (χ : Window d) (hd : 2 ≤ d) (hs : -2 < s) (hsd : s < (d:ℝ))
    (hint : Integrable (hat χ.f))
    (hmom : Integrable (fun τ => ‖hat χ.f τ‖ * ‖τ‖ ^ ((d:ℝ)-s))) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (R : ℝ), 1 ≤ R →
      ∀ (v : Flat d → ℝ), FrTest v →
      let w := fun x => χ.cut R x * v x
      let m := χ.symbol s j
      ‖∫ τ, hat χ.f τ * (∫ ξ, ((m (ξ + R⁻¹ • τ) - m ξ : ℝ) : ℂ) *
        hat v ξ * hat w (-(ξ + R⁻¹ • τ)))‖ ≤
        (1/2)*E m w + δ * E m v + C * R^(s-(d:ℝ)) * (∫ z, (v z)^2) := by
  intro δ hδ
  let A := ∫ τ, ‖hat χ.f τ‖
  let B := ∫ τ, ‖hat χ.f τ‖ * ‖τ‖ ^ ((d:ℝ)-s)
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => by positivity
  let ε : ℝ := min (1/2) δ / (A+1)
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : A * ε ≤ min (1/2) δ := by
    calc
      _ ≤ (A+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ = _ := by unfold ε; field_simp
  obtain ⟨K,hK,hgap⟩ := shift_bound χ hd hs hsd ε hε
  refine ⟨(B+1)*K, by positivity, ?_⟩
  intro j R hR v hv w m
  have hR' := zero_lt_one.trans_le hR
  let V := ∫ z, (v z)^2
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  let L := ε * (E m w + E m v)
  let P := K * R^(s-(d:ℝ)) * V
  have hP : 0 ≤ P := by unfold P; positivity
  have hI := hint.norm.mul_const L
  have hM := hmom.mul_const P
  refine (norm_integral_le_of_norm_le (hI.add hM) ?_).trans ?_
  · filter_upwards with τ
    have scale : ‖R⁻¹ • τ‖ ^ ((d:ℝ)-s) = R^(s-(d:ℝ)) * ‖τ‖ ^ ((d:ℝ)-s) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR'),
        Real.mul_rpow (inv_nonneg.mpr hR'.le) (norm_nonneg _),
        Real.inv_rpow hR'.le, ← Real.rpow_neg hR'.le, neg_sub]
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hgap j R v hv (R⁻¹ • τ)) (norm_nonneg _)).trans_eq ?_
    change ‖hat χ.f τ‖ * (L + K * ‖R⁻¹ • τ‖ ^ ((d:ℝ)-s) * V) =
      ‖hat χ.f τ‖ * L + ‖hat χ.f τ‖ * ‖τ‖ ^ ((d:ℝ)-s) * P
    rw [scale]
    unfold P
    ring
  · simp only [Pi.add_apply]
    rw [integral_add hI hM, integral_mul_const, integral_mul_const]
    change A * L + B * P ≤ (1/2)*E m w + δ * E m v + (B+1)*K * R^(s-(d:ℝ)) * V
    apply add_le_add
    · unfold L
      rw [← mul_assoc, mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hsmall.trans (min_le_left _ _)) (E_symbol_nonneg χ s j w))
        (mul_le_mul_of_nonneg_right (hsmall.trans (min_le_right _ _)) (E_symbol_nonneg χ s j v))
    · calc
        _ ≤ (B+1) * P := mul_le_mul_of_nonneg_right (by linarith) hP
        _ = _ := by unfold P; ring

end PotentialRange.Loc
end

noncomputable section
open Filter MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace ContDiff
namespace PotentialRange.Loc
variable {d : ℕ} {s R : ℝ} {v w : Flat d → ℝ}

variable {m : Flat d → ℝ}

/-- A common Fubini majorant for the two orders of multiplication by the cutoff. -/
def mix (m : Flat d → ℝ) (g : Flat d → ℂ) (v w : Flat d → ℝ)
    (a b : Flat d → Flat d → Flat d) (ξ τ : Flat d) : ℂ :=
  g τ * ((m ξ : ℂ) * hat v (a ξ τ) * hat w (b ξ τ))

theorem mix_int {g : Flat d → ℂ} (hm : Integrable m) (hg : Integrable g)
    (hv : FrTest v) (hw : FrTest w) {a b : Flat d → Flat d → Flat d}
    (ha : Continuous (Function.uncurry a)) (hb : Continuous (Function.uncurry b)) :
    Integrable (Function.uncurry (mix m g v w a b)) (volume.prod volume) := by
  apply prod_int (B := (∫ x, |v x|) * (∫ x, |w x|)) hm.ofReal hg
  · exact hg.1.comp_snd.mul ((hm.ofReal.1.comp_fst.mul
      ((hat_cont hv).comp ha).aestronglyMeasurable).mul
      ((hat_cont hw).comp hb).aestronglyMeasurable)
  · intro ξ τ
    unfold mix
    simp only [norm_mul]
    calc
      _ = ‖(m ξ : ℂ)‖ * ‖g τ‖ * (‖hat v (a ξ τ)‖ * ‖hat w (b ξ τ)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (hat_bound v _) (hat_bound w _) (norm_nonneg _)
          (integral_nonneg fun _ => abs_nonneg _)) (by positivity)

theorem shifted_int (hm : Integrable m) (hv : FrTest v) (hw : FrTest w) (t : Flat d) :
    Integrable (fun ξ => (m ξ : ℂ) * hat v ξ * hat w (-(ξ+t))) := by
  have hi := hm.ofReal.mul_bdd (hat_cont hv).aestronglyMeasurable (ae_of_all _ (hat_bound v))
  exact hi.mul_bdd ((hat_cont hw).comp
    (show Continuous (fun ξ : Flat d => -(ξ+t)) by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun ξ => hat_bound w _)

def jump (m v w : Flat d → ℝ) (t : Flat d) : ℂ :=
  ∫ ξ, ((m (ξ+t) - m ξ : ℝ) : ℂ) * hat v ξ * hat w (-(ξ+t))

theorem fiber (hm : Integrable m) (hv : FrTest v) (hw : FrTest w)
    (z : ℂ) (t : Flat d) :
    (∫ ξ, z * ((m ξ : ℂ) * hat v (ξ-t) * hat w (-ξ))) -
    (∫ ξ, z * ((m ξ : ℂ) * hat v ξ * hat w (-ξ-t))) = z * jump m v w t := by
  have hl : (∫ ξ, z * ((m ξ : ℂ) * hat v (ξ-t) * hat w (-ξ))) =
      ∫ ξ, z * ((m (ξ+t) : ℂ) * hat v ξ * hat w (-(ξ+t))) := by
    rw [← integral_add_right_eq_self
      (fun ξ => z * ((m ξ : ℂ) * hat v (ξ-t) * hat w (-ξ))) t]
    simp only [add_sub_cancel_right]
  rw [hl]
  simp_rw [show ∀ ξ : Flat d, -ξ-t = -(ξ+t) by intro ξ; abel]
  rw [integral_const_mul, integral_const_mul, ← mul_sub,
    ← integral_sub (shifted_int (hm.comp_add_right t) hv hw t) (shifted_int hm hv hw t)]
  unfold jump
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  rw [Complex.ofReal_sub, sub_mul, sub_mul]


theorem commute (χ : Window d) (R : ℝ) (hm : Integrable m) (hv : FrTest v) (hw : FrTest w) :
    (∫ x, w x * frConv (kernelOf m) (fun y => χ.cut R y * v y) x) -
    (∫ x, χ.cut R x * w x * frConv (kernelOf m) v x) =
    (∫ τ, hat χ.f τ * jump m v w (R⁻¹ • τ)).re := by
  let A := mix m (hat χ.f) v w (fun ξ τ => ξ - R⁻¹ • τ) (fun ξ _ => -ξ)
  let B := mix m (hat χ.f) v w (fun ξ _ => ξ) (fun ξ τ => -ξ - R⁻¹ • τ)
  have hA : Integrable (Function.uncurry A) (volume.prod volume) :=
    mix_int hm (window_int χ) hv hw (by unfold Function.uncurry; fun_prop)
      (by unfold Function.uncurry; fun_prop)
  have hB : Integrable (Function.uncurry B) (volume.prod volume) :=
    mix_int hm (window_int χ) hv hw (by unfold Function.uncurry; fun_prop)
      (by unfold Function.uncurry; fun_prop)
  have eA : (∫ ξ, (m ξ : ℂ) * hat (fun y => χ.cut R y * v y) ξ * hat w (-ξ)) =
      ∫ τ, ∫ ξ, A ξ τ := by
    rw [← integral_integral_swap hA]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [hat_cut χ hv, ← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with τ
    unfold A mix
    ring
  have eB : (∫ ξ, (m ξ : ℂ) * hat v ξ * hat (fun y => χ.cut R y * w y) (-ξ)) =
      ∫ τ, ∫ ξ, B ξ τ := by
    rw [← integral_integral_swap hB]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [hat_cut χ hw, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with τ
    unfold B mix
    ring
  have hAi : Integrable (fun τ => ∫ ξ, A ξ τ) := hA.integral_prod_right
  have hBi : Integrable (fun τ => ∫ ξ, B ξ τ) := hB.integral_prod_right
  rw [pair_hat hm (testCut χ R hv) hw, pair_hat hm hv (testCut χ R hw),
    eA, eB, ← Complex.sub_re, ← integral_sub hAi hBi]
  congr 1
  apply integral_congr_ae
  filter_upwards with τ
  exact fiber hm hv hw (hat χ.f τ) (R⁻¹ • τ)

theorem form_E (χ : Window d) (hsd : s < (d:ℝ)) (j : ℕ) (hv : FrTest v) :
    frForm (χ.A s j) v = E (χ.symbol s j) v :=
  energy_hat ((Shift.symbol_cont χ hsd j).integrable_of_hasCompactSupport
    (Shift.symbol_compact χ s j)) hv

theorem cutoff_identity (χ : Window d) (R : ℝ) (hsd : s < (d:ℝ)) (j : ℕ)
    (hv : FrTest v) :
    let w := fun x => χ.cut R x * v x
    frForm (χ.A s j) w -
        (∫ x, χ.cut R x ^ 2 * v x * frConv (χ.A s j) v x) =
    (∫ τ, hat χ.f τ * jump (χ.symbol s j) v w (R⁻¹ • τ)).re := by
  intro w
  have hm : Integrable (χ.symbol s j) := (Shift.symbol_cont χ hsd j).integrable_of_hasCompactSupport
    (Shift.symbol_compact χ s j)
  have H := commute χ R hm hv (testCut χ R hv)
  simp_rw [← mul_assoc (χ.cut R _) (χ.cut R _), ← sq] at H
  exact H

end PotentialRange.Loc

namespace PotentialRange

open Loc

/-- The localization estimate is uniform in the frequency truncation. -/
theorem Window.localization {d : ℕ} {s : ℝ} (χ : Window d) (hd : 2 ≤ d)
    (hs : -2 < s) (hsd : s < (d:ℝ)) : Localization s χ := by
  constructor
  · intro j v hv
    rw [form_E χ hsd j hv]
    exact E_symbol_nonneg χ s j v
  intro δ hδ
  obtain ⟨C,hC,houter⟩ := Loc.outer χ hd hs hsd (window_int χ)
    (window_moment χ (sub_nonneg.mpr hsd.le)) δ hδ
  refine ⟨C,hC,?_⟩
  intro j R hR v hv
  let w := fun x => χ.cut R x * v x
  let z := ∫ τ, hat χ.f τ * jump (χ.symbol s j) v w (R⁻¹ • τ)
  have hz : z.re ≤ (1/2)*E (χ.symbol s j) w + δ * E (χ.symbol s j) v +
      C * R^(s-(d:ℝ)) * (∫ x, (v x)^2) :=
    (Complex.re_le_norm z).trans (houter j R hR v hv)
  rw [← form_E χ hsd j (testCut χ R hv), ← form_E χ hsd j hv] at hz
  have hi := cutoff_identity χ R hsd j hv
  change frForm (χ.A s j) w -
    (∫ x, χ.cut R x ^ 2 * v x * frConv (χ.A s j) v x) = z.re at hi
  rw [← hi] at hz
  change (1/2) * frForm (χ.A s j) w ≤ _
  linarith only [hz]

end PotentialRange
end
