import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Compact

namespace Long173.Angle
open MeasureTheory Real Filter Topology Set
noncomputable section

def band (H : ℂ → ℂ) (m h : ℝ) : Set ℝ :=
  {x | x ∈ Icc (0:ℝ) 1 ∧ m - (H (x:ℂ)).re ≤ h}
def wt (H : ℂ → ℂ) (p x : ℝ) := Real.exp (p * (H (x:ℂ)).re)

theorem onDisk {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ‖(x:ℂ) - 0‖ < 12/8 := by
  rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
  linarith [hx.2]

theorem inc {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (x:ℂ) ∈ Metric.closedBall (0:ℂ) 12 := by
  rw [mem_closedBall_iff_norm]
  linarith [onDisk hx]

theorem cont {H : ℂ → ℂ} (ha : DifferentiableOn ℂ H (Metric.closedBall 0 12)) :
    ContinuousOn (fun x : ℝ => (H (x:ℂ)).re) (Icc 0 1) :=
  Complex.continuous_re.comp_continuousOn
    (ha.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun _ hx => inc hx))

theorem integ {H : ℂ → ℂ} (ha : DifferentiableOn ℂ H (Metric.closedBall 0 12)) (p : ℝ) :
    IntegrableOn (wt H p) (Icc (0:ℝ) 1) := by
  have h : ContinuousOn (wt H p) (Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (cont ha))
  exact h.integrableOn_compact isCompact_Icc

theorem j (H : ℂ → ℂ) (p : ℝ) :
    J H p = ∫ x in Icc (0:ℝ) 1, wt H p x := by
  rw [J, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rfl

theorem cs (E : Set ℝ) (hE : volume E ≠ ⊤) (f : ℝ → ℝ) (hf : IntegrableOn f E)
    (h2 : IntegrableOn (fun z => f z ^ 2) E) :
    (∫ z in E, f z)^2 ≤ volume.real E * ∫ z in E, f z ^ 2 := by
  by_cases h0 : volume E = 0
  · rw [setIntegral_measure_zero _ h0, setIntegral_measure_zero _ h0]
    simp
  let x := volume.real E
  let y := ∫ z in E, f z
  have hx : 0 < x := ENNReal.toReal_pos h0 hE
  have hi := Integrable.const_mul h2 (x^2)
  have hj := Integrable.const_mul hf (2*x*y)
  have hk : IntegrableOn (fun _ : ℝ => y^2) E := integrableOn_const hE
  have hn : 0 ≤ ∫ z in E, x^2 * f z ^ 2 - (2*x*y)*f z + y^2 := by
    apply integral_nonneg
    intro z
    change 0 ≤ x^2 * f z ^ 2 - (2*x*y)*f z + y^2
    nlinarith [sq_nonneg (x * f z - y)]
  have hij : IntegrableOn (fun z => x^2 * f z ^ 2 - (2*x*y)*f z) E := hi.sub hj
  rw [integral_add hij hk, integral_sub hi hj, integral_const_mul,
    integral_const_mul, setIntegral_const, smul_eq_mul] at hn
  apply (mul_le_mul_iff_right₀ hx).mp
  dsimp only [x, y] at *
  linarith

theorem csB {H : ℂ → ℂ} (ha : DifferentiableOn ℂ H (Metric.closedBall 0 12)) (p : ℝ)
    {A : Set ℝ} (hA : A ⊆ Icc 0 1) :
    (∫ x in A, wt H p x)^2 ≤ volume.real A * J H (2*p) := by
  have he : (fun x => wt H p x ^ 2) = wt H (2*p) := by
    ext x
    simp only [wt, sq, ← Real.exp_add]
    congr 1
    ring
  have ht : volume A ≠ ⊤ := (lt_of_le_of_lt (measure_mono hA) isCompact_Icc.measure_lt_top).ne
  have hh := cs A ht (wt H p) ((integ ha p).mono_set hA)
    (by rw [he]; exact (integ ha _).mono_set hA)
  rw [he] at hh
  rw [j]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (integ ha _) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hx => hA hx)) measureReal_nonneg)

theorem easy {H : ℂ → ℂ} (ha : DifferentiableOn ℂ H (Metric.closedBall 0 12)) (p : ℝ) :
    J H p ^ 2 / J H (2*p) ≤ 1 := by
  have h := csB ha p (Subset.refl (Icc (0:ℝ) 1))
  rw [← j,Real.volume_real_Icc_of_le zero_le_one,sub_zero,one_mul] at h
  rcases eq_or_ne (J H (2*p)) 0 with he|he
  · simp [he]
  · exact (div_le_iff₀ (lt_of_le_of_ne ((sq_nonneg _).trans h) he.symm)).mpr (by simpa)

theorem lip {H : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : DifferentiableOn ℂ H (Metric.closedBall 0 12)) (hB : ∀ z, ‖z‖ ≤ 12 → ‖H z‖ ≤ R)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    (H (x:ℂ)).re - (H (y:ℂ)).re ≤ R * |x-y| := by
  have hu := Short173.Pack.upper (by norm_num : (0:ℝ) < 12) hR (onDisk hy) ha
    (fun z hz => hB z (by simpa [Metric.mem_closedBall] using hz)) _ (inc hx)
  have hf := Short173.Pack.factor (by norm_num : (0:ℝ) < 12) H (y:ℂ) (x:ℂ)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hf
  have h := Complex.re_le_norm (H (x:ℂ)-H (y:ℂ))
  rw [Complex.sub_re] at h
  nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg (x-y)),mul_nonneg hR.le (abs_nonneg (x-y))]

theorem lower {H : ℂ → ℂ} {D A p : ℝ} (hD : 0 < D) (hA : 0 < A)
    (hp : 0 < p) (ht : 1 ≤ p*A) (ha : DifferentiableOn ℂ H (Metric.closedBall 0 12))
    (hB : ∀ z, ‖z‖ ≤ 12 → ‖H z‖ ≤ D*A)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (p*A)⁻¹ * Real.exp (p*(H (x:ℂ)).re-D) ≤ J H p := by
  let r := (p*A)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ ht
  let a := (1-r)*x
  have ha' : 0 ≤ a := mul_nonneg (by linarith) hx.1
  have ha1 : a+r ≤ 1 := by unfold a; nlinarith [hx.2]
  have hs : Icc a (a+r) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha' ha1
  let c := Real.exp (p*(H (x:ℂ)).re-D)
  have hcc : IntegrableOn (fun _ : ℝ => c) (Icc a (a+r)) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have h0 : (p*A)⁻¹ * c = ∫ _y in Icc a (a+r), c := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
    ring
  rw [j]
  apply h0.le.trans
  refine (setIntegral_mono_on hcc ((integ ha p).mono_set hs) measurableSet_Icc ?_).trans
    (setIntegral_mono_set (integ ha p) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hy => hs hy))
  intro y hy
  have hdist : |x-y| ≤ r := by
    apply abs_le.mpr
    have hi := hy.1
    have hj := hy.2
    unfold a at hi hj
    constructor <;> nlinarith [hx.1,hx.2]
  have hm := (lip (mul_pos hD hA) ha hB hx (hs hy)).trans
    (mul_le_mul_of_nonneg_left hdist (mul_pos hD hA).le)
  apply Real.exp_le_exp.mpr
  have he : p * (D*A*r) = D := by unfold r; field_simp
  nlinarith [mul_le_mul_of_nonneg_left hm hp.le]

theorem cover {s : Finset ℂ} {E : Set ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ x ∈ E, ∃ v ∈ s, ‖(x:ℂ) - v‖ ≤ r) :
    volume.real E ≤ s.card * (2*r) := by
  let B := fun v : ℂ => Icc (v.re-r) (v.re+r)
  have hE : E ⊆ ⋃ v ∈ s, B v := by
    intro x hx
    obtain ⟨v,hv,hw⟩ := hc x hx
    have hh := (Complex.abs_re_le_norm ((x:ℂ)-v)).trans hw
    rw [Complex.sub_re,Complex.ofReal_re] at hh
    exact mem_iUnion₂.mpr ⟨v,hv,by unfold B; constructor <;> linarith [abs_le.mp hh]⟩
  have hb : IsCompact (⋃ v ∈ s, B v) :=
    s.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)
  refine (measureReal_mono hE hb.measure_lt_top.ne).trans ((measureReal_biUnion_finset_le s B).trans ?_)
  have he (v : ℂ) : volume.real (B v) = 2*r := by
    unfold B
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  simp [he]

theorem smallTail (D : ℝ) :
    ∀ᶠ t : ℝ in atTop, 2*t*Real.exp (-Real.sqrt t) ≤ Real.exp (-D) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp Real.tendsto_sqrt_atTop
  filter_upwards [h.eventually (gt_mem_nhds
    (show 0 < Real.exp (-D)/2 by positivity)), eventually_ge_atTop (0:ℝ)] with t ht hp
  change (Real.sqrt t)^2 * Real.exp (-Real.sqrt t) < Real.exp (-D)/2 at ht
  rw [Real.sq_sqrt hp] at ht
  linarith

theorem half {H : ℂ → ℂ} {D A p : ℝ} (hD : 0 < D) (hA : 0 < A)
    (hp : 0 < p) (ht : 1 ≤ p*A) (ha : DifferentiableOn ℂ H (Metric.closedBall 0 12))
    (hB : ∀ z, ‖z‖ ≤ 12 → ‖H z‖ ≤ D*A)
    (hs : 2*(p*A)*Real.exp (-Real.sqrt (p*A)) ≤ Real.exp (-D))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    J H p^2 / J H (2*p) ≤ 4 * volume.real (band H (H (x:ℂ)).re (Real.sqrt (p*A)/p)) := by
  let m := (H (x:ℂ)).re
  let t := p*A
  have ht' : 0 < t := mul_pos hp hA
  let F := wt H p
  let E := band H m (Real.sqrt t/p)
  let c := Real.exp (p*m-Real.sqrt t)
  have hE : MeasurableSet E :=
    (isClosed_Icc.isClosed_le (continuousOn_const.sub (cont ha)) continuousOn_const).measurableSet
  have he : E ⊆ Icc 0 1 := fun _ h => h.1
  have hc : 2*c ≤ J H p := by
    apply le_trans _ (lower hD hA hp ht ha hB hx)
    change 2*Real.exp (p*m-Real.sqrt t) ≤ t⁻¹*Real.exp (p*m-D)
    rw [sub_eq_add_neg, Real.exp_add,sub_eq_add_neg (p*m) D,Real.exp_add,← div_eq_inv_mul,
      le_div_iff₀ ht']
    calc
      _ = Real.exp (p*m)*(2*t*Real.exp (-Real.sqrt t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
  have hi : IntegrableOn (E.indicator F) (Icc 0 1) := (integ ha p).indicator hE
  have hi' : IntegrableOn (fun _ : ℝ => c) (Icc 0 1) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hu : J H p ≤ (∫ v in E, F v) + c := by
    have hz : (∫ v in Icc (0:ℝ) 1, F v) ≤ ∫ v in Icc (0:ℝ) 1, E.indicator F v + c := by
      apply setIntegral_mono_on (integ ha p) (hi.add hi') measurableSet_Icc
      intro v hv
      change F v ≤ E.indicator F v + c
      by_cases h : v ∈ E
      · rw [indicator_of_mem h]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [indicator_of_notMem h,zero_add]
        apply Real.exp_le_exp.mpr
        have hh : Real.sqrt t / p < m - (H (v:ℂ)).re :=
          lt_of_not_ge fun ht => h ⟨hv,ht⟩
        linarith [(div_lt_iff₀ hp).mp hh]
    rw [integral_add hi hi',setIntegral_indicator hE,inter_eq_self_of_subset_right he,
      setIntegral_const,Real.volume_real_Icc_of_le zero_le_one,sub_zero,one_smul] at hz
    rw [j]
    exact hz
  have hj : 0 ≤ J H p := by linarith [show 0 < c from Real.exp_pos _]
  have hj' : 0 ≤ J H (2*p) := by rw [j]; exact integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hsum : J H p ^ 2 ≤ (2 * ∫ v in E, F v)^2 := by
    exact pow_le_pow_left₀ hj (by linarith) _
  rw [mul_pow] at hsum
  change J H p^2 / J H (2*p) ≤ 4 * volume.real E
  rcases hj'.eq_or_lt with heq|hpos
  · rw [← heq,div_zero]; positivity
  · apply (div_le_iff₀ hpos).mpr
    exact hsum.trans (by
      rw [mul_assoc,show (2:ℝ)^2 = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left (csB ha p he) (by norm_num : (0:ℝ) ≤ 4))

theorem cutoff {t p A : ℝ} {n : ℕ} (ht : 0 < t) (_hp : 0 < p) (_hA : 0 < A)
    (he : t = p*A) (hn : 0 < n) :
    (Real.sqrt t / p) / A = (t ^ (-(1/(2*(n:ℝ))))) ^ n := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [← Real.rpow_mul_natCast ht.le, show -(1/(2*(n:ℝ))) * (n:ℝ) = -(1/2) by field_simp,
    Real.rpow_neg ht.le,← Real.sqrt_eq_rpow,div_div]
  rw [← he]
  have hs := Real.sqrt_pos_of_pos ht
  field_simp
  exact Real.sq_sqrt ht.le

theorem concentration (D : ℝ) (hD : 0 < D) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ t : ℝ in atTop, ∀ p A : ℝ, 0 < p → 0 < A → t = p*A →
      ∀ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.closedBall 0 12) →
      (∀ z, ‖z‖ ≤ 12 → ‖H z‖ ≤ D*A) → (∀ x ∈ Icc (0:ℝ) 1, (H (x:ℂ)).im = 0) →
      (∀ x ∈ Icc (0:ℝ) 1, (∀ y ∈ Icc (0:ℝ) 1, (H (y:ℂ)).re ≤ (H (x:ℂ)).re) →
        A/64 ≤ (H (x:ℂ)).re - (H 0).re ∨ A/64 ≤ (H (x:ℂ)).re - (H (1/2)).re) →
      J H p ^ 2 / J H (2*p) ≤ C * t^(-δ) := by
  have ht : Tendsto (fun n : ℕ => (4/5:ℝ)^n * (2*D)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5)
        (by norm_num)).mul_const (2*D)
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64)))).exists
  let d := 1/(2*(n:ℝ))
  have hd : 0 < d := by unfold d; positivity
  have hl : Tendsto (fun t : ℝ => t ^ (-d)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_neg_atTop hd,
      (eventually_gt_atTop (0:ℝ)).mono fun _ h => Real.rpow_pos_of_pos h _⟩
  have hrec (z : ℂ) (hz : ‖z-0‖ < 12/8) :=
    hl.eventually (Short173.Pack.recursion (by norm_num : (0:ℝ) < 12) hz
      (by norm_num : (0:ℝ) < 1/64) n 1 (2*D) (by positivity) hs)
  refine ⟨8*n,d,by positivity,hd,?_⟩
  filter_upwards [hrec 0 (by norm_num), hrec (1/2) (by norm_num),smallTail D,
      eventually_ge_atTop (1:ℝ)] with t h0 h1 hsm ht1
  intro p A hp hA he H ha hB hr hw
  subst t
  obtain ⟨x,hx,hx'⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) (cont ha)
  have hm (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      (H (y:ℂ)).re ≤ (H (x:ℂ)).re := hx' hy
  let m := (H (x:ℂ)).re
  let f := fun z : ℂ => (H (x:ℂ) - H z) / (A:ℂ)
  let r := (p*A)^(-d)
  let E := band H m (Real.sqrt (p*A)/p)
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall 0 12) :=
    (ha.const_sub _).div_const _
  have hxB := hB x (by simpa [Metric.mem_closedBall] using inc hx)
  have hfB (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) 12) : ‖f z‖ ≤ 2*D := by
    unfold f
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA,
        div_le_iff₀ hA]
    linarith [norm_sub_le (H x) (H z),hB z (by simpa [Metric.mem_closedBall] using hz)]
  have lwr (z : ℂ) (hz : A/64 ≤ m - (H z).re) : 1/64 ≤ ‖f z‖ := by
    unfold f
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA,le_div_iff₀ hA]
    have hb := Complex.re_le_norm (H (x:ℂ)-H z)
    rw [Complex.sub_re] at hb
    unfold m at hz
    linarith
  have hc : ∃ s : Finset ℂ, s.card ≤ n ∧ ∀ w : ℂ, ‖w-0‖ < 12/8 → ‖f w‖ ≤ 1*r^n →
      ∃ v ∈ s, ‖w-v‖ ≤ r := by
    rcases hw x hx hm with ha'|ha'
    · exact h0 f hdiff hfB (lwr _ ha')
    · exact h1 f hdiff hfB (lwr _ ha')
  obtain ⟨s,hcard,hcov⟩ := hc
  have hr' : 0 < r := Real.rpow_pos_of_pos (mul_pos hp hA) _
  have hcover : ∀ y ∈ E, ∃ v ∈ s, ‖(y:ℂ)-v‖ ≤ r := by
    intro y hy
    apply hcov y (onDisk hy.1)
    change ‖(H (x:ℂ) - H (y:ℂ))/(A:ℂ)‖ ≤ 1*((p*A)^(-(1/(2*(n:ℝ)))))^n
    have he' : H (x:ℂ) - H (y:ℂ) = ((m - (H (y:ℂ)).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [m,hr x hx,hr y hy.1]
    rw [he',norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hm _ hy.1)),Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA,
      one_mul, ← cutoff (mul_pos hp hA) hp hA rfl hn]
    exact div_le_div_of_nonneg_right hy.2 hA.le
  refine (half hD hA hp ht1 ha hB hsm hx).trans ?_
  calc
    _ ≤ 4*(s.card*(2*r)) := mul_le_mul_of_nonneg_left (cover hr' hcover) (by norm_num)
    _ ≤ 4*((n:ℝ)*(2*r)) := by gcongr
    _ = _ := by unfold r; ring

end
end Long173.Angle
