import Mathlib

namespace Bk01Proof

open scoped Classical
open MeasureTheory Filter Topology Complex

noncomputable def uVal (n : ℕ) (x : ℝ) : ℝ :=
  Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * x)

noncomputable def phiTerm (n : ℕ) (x : ℝ) : ℝ :=
  let u := uVal n x
  (4 * u ^ 2 - 6 * u) * Real.exp (x / 2 - u)

noncomputable def phi (x : ℝ) : ℝ := ∑' n : ℕ, phiTerm n x

noncomputable def Jfn (f : ℝ → ℝ) (s : ℂ) (k : ℕ) : ℂ :=
  ∫ x : ℝ, (x : ℂ) ^ k * Complex.exp (s * x) * (f x : ℂ)

noncomputable def Ffn (f : ℝ → ℝ) (s : ℂ) : ℂ := Jfn f s 0

def isEven (f : ℝ → ℝ) : Prop := ∀ x : ℝ, f (-x) = f x

def Nice (u : ℝ → ℝ) : Prop :=
  isEven u ∧ (∀ k : ℕ, ContDiff ℝ k u) ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |u x| ≤ C * phi x

/-! ### Part 0: Elementary measure / integral helpers -/

lemma integral_neg_arg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ x : ℝ, f (-x)) = ∫ x : ℝ, f x := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.univ) (f := fun x : ℝ => -x)
    (f' := fun _ => (-1 : ℝ)) MeasurableSet.univ
    (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn f
  have him : (fun x : ℝ => -x) '' Set.univ = Set.univ := by
    ext y; exact ⟨fun _ => trivial, fun _ => ⟨-y, trivial, neg_neg y⟩⟩
  rw [him, Measure.restrict_univ] at h
  simpa using h.symm

lemma integral_Ioi_neg_arg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : ℝ → E) :
    (∫ t in Set.Ioi (-a), f t) = ∫ t in Set.Iio a, f (-t) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.Iio a) (f := fun x : ℝ => -x)
    (f' := fun _ => (-1 : ℝ)) measurableSet_Iio
    (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn f
  have him : (fun x : ℝ => -x) '' Set.Iio a = Set.Ioi (-a) := by
    ext y
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ => by linarith, fun hy => ⟨-y, by linarith, neg_neg y⟩⟩
  rw [him] at h
  simpa using h

lemma integral_Iic_add_Ioi' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f) (a : ℝ) :
    (∫ t in Set.Iic a, f t) + (∫ t in Set.Ioi a, f t) = ∫ t : ℝ, f t := by
  have hdisj : Disjoint (Set.Iic a) (Set.Ioi a) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr (Set.mem_Iic.mp ht1) (Set.mem_Ioi.mp ht2)
  have hunion : Set.Iic a ∪ Set.Ioi a = Set.univ := Set.Iic_union_Ioi
  rw [← setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn, hunion,
    Measure.restrict_univ]

lemma integrable_exp_neg_abs' : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]; ring_nf
  have hneg : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Iic 0) volume := by
    have h0 : IntegrableOn (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) (Set.Ici 0) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num) 0).congr_set_ae Ioi_ae_eq_Ici.symm
    have him : (fun x : ℝ => -x) '' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by
      ext y; simp only [Set.mem_image, Set.mem_Ici, Set.mem_Iic]
      exact ⟨fun ⟨x, hx, hxy⟩ => by linarith, fun hy => ⟨-y, by linarith, neg_neg y⟩⟩
    rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Set.Ici (0 : ℝ))
      (f := fun x : ℝ => -x) (f' := fun _ => (-1 : ℝ)) measurableSet_Ici
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
    refine h0.congr_fun (fun x hx => ?_) measurableSet_Ici
    simp only [abs_neg, abs_one, one_smul]
    rw [abs_of_nonneg hx]; ring_nf
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

/-! ### Part 1: Complex strip holomorphy, evenness, positivity, and tail bounds for `phi` -/

noncomputable def uC (n : ℕ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * Complex.exp (2 * z)

noncomputable def gC (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (z / 2 - uC n z)

noncomputable def GbigC (z : ℂ) : ℂ :=
  Complex.exp (z / 2) + 2 * ∑' n : ℕ, gC n z

def stripU : Set ℂ := {z : ℂ | |z.im| < Real.pi / 8}

lemma isOpen_stripU : IsOpen stripU :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma mem_stripU_ofReal (x : ℝ) : (x : ℂ) ∈ stripU := by
  simp [stripU, Real.pi_pos]

lemma re_uC_ge {z : ℂ} (hz : z ∈ stripU) (n : ℕ) :
    (Real.pi / 2) * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * z.re) ≤ (uC n z).re := by
  have hcos : (1 / 2 : ℝ) ≤ Real.cos (2 * z.im) := by
    have habs : |2 * z.im| ≤ Real.pi / 3 := by
      have h1 : |z.im| < Real.pi / 8 := hz
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.pi_pos]
    have hcos_eq : Real.cos (2 * z.im) = Real.cos |2 * z.im| := by
      rcases le_total 0 (2 * z.im) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.cos_neg]
    rw [hcos_eq]
    calc
      (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
      _ ≤ Real.cos |2 * z.im| := Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
  have hre : (uC n z).re = Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.exp (2 * z.re) * Real.cos (2 * z.im)) := by
    unfold uC
    have h1 : ((Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2) = (((Real.pi * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re]
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  have hnn : 0 ≤ Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * z.re) := by positivity
  calc
    (Real.pi / 2) * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * z.re)
      = Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * z.re) * (1 / 2) := by ring
    _ ≤ Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * z.re) * Real.cos (2 * z.im) :=
        mul_le_mul_of_nonneg_left hcos hnn
    _ = Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.exp (2 * z.re) * Real.cos (2 * z.im)) := by ring

lemma summable_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * ((n : ℝ) + 1) ^ 2)) := by
  have hle : ∀ n : ℕ, Real.exp (-c * ((n : ℝ) + 1) ^ 2) ≤ (Real.exp (-c)) ^ n := by
    intro n
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle
    (summable_geometric_of_lt_one (Real.exp_pos _).le hlt)

lemma pow_le_factorial_mul_exp {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    t ^ p ≤ (Nat.factorial p : ℝ) * Real.exp t := by
  have h1 := Real.sum_le_exp_of_nonneg ht (p + 1)
  have hmem : p ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.lt_succ_self p)
  have hterm : t ^ p / (Nat.factorial p : ℝ) ≤ Real.exp t :=
    (Finset.single_le_sum (f := fun i => t ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) hmem).trans h1
  have hfac : (0 : ℝ) < (Nat.factorial p : ℝ) := by exact_mod_cast Nat.factorial_pos p
  exact ((div_le_iff₀ hfac).mp hterm).trans_eq (mul_comm _ _)

lemma summable_poly_exp_neg_sq {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p * Real.exp (-c * ((n : ℝ) + 1) ^ 2)) := by
  have hhalf : 0 < c / 2 := by linarith
  let M : ℝ := (Nat.factorial p : ℝ) / (c / 2) ^ p
  have hbound : ∀ n : ℕ, ((n : ℝ) + 1) ^ p * Real.exp (-c * ((n : ℝ) + 1) ^ 2) ≤
      M * Real.exp (-(c / 2) * ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hp1 := pow_le_factorial_mul_exp (t := (c / 2) * ((n : ℝ) + 1) ^ 2) (by positivity) p
    have hp2 : ((c / 2) * ((n : ℝ) + 1)) ^ p ≤ ((c / 2) * ((n : ℝ) + 1) ^ 2) ^ p :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsq hhalf.le) p
    have hp3 : ((n : ℝ) + 1) ^ p ≤ M * Real.exp ((c / 2) * ((n : ℝ) + 1) ^ 2) := by
      have hcp : 0 < (c / 2) ^ p := pow_pos hhalf p
      rw [mul_pow] at hp2
      have h12 := hp2.trans hp1
      calc
        ((n : ℝ) + 1) ^ p = ((c / 2) ^ p * ((n : ℝ) + 1) ^ p) / (c / 2) ^ p := by
          field_simp [hcp.ne']
        _ ≤ ((Nat.factorial p : ℝ) * Real.exp ((c / 2) * ((n : ℝ) + 1) ^ 2)) / (c / 2) ^ p :=
          div_le_div_of_nonneg_right h12 hcp.le
        _ = M * Real.exp ((c / 2) * ((n : ℝ) + 1) ^ 2) := by simp [M]; ring
    calc
      ((n : ℝ) + 1) ^ p * Real.exp (-c * ((n : ℝ) + 1) ^ 2)
        ≤ (M * Real.exp ((c / 2) * ((n : ℝ) + 1) ^ 2)) * Real.exp (-c * ((n : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hp3 (Real.exp_pos _).le
      _ = M * Real.exp (-(c / 2) * ((n : ℝ) + 1) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
  exact Summable.of_nonneg_of_le (fun _ => by positivity) hbound
    ((summable_exp_neg_sq hhalf).mul_left M)

lemma norm_gC_le {z : ℂ} (hz : z ∈ stripU) (n : ℕ) :
    ‖gC n z‖ ≤ Real.exp (z.re / 2 - (Real.pi / 2) * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * z.re)) := by
  unfold gC
  rw [Complex.norm_exp, Complex.sub_re]
  apply Real.exp_le_exp.mpr
  have h1 : (z / 2).re = z.re / 2 := by simp
  rw [h1]
  linarith [re_uC_ge hz n]

lemma norm_uC_le (z : ℂ) (n : ℕ) :
    ‖uC n z‖ ≤ Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * z.re) := by
  unfold uC
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp]
  have h1 : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
  have h2 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h3 : (2 * z).re = 2 * z.re := by simp
  rw [h1, h2, h3]

lemma hasDerivAt_uC (n : ℕ) (z : ℂ) :
    HasDerivAt (uC n) (2 * uC n z) z := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.exp (2 * w)) (Complex.exp (2 * z) * (2 * 1)) z :=
    ((hasDerivAt_id z).const_mul (2 : ℂ)).cexp
  have h2 := h1.const_mul ((Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2)
  have hEq : (fun y : ℂ => (Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * Complex.exp (2 * y)) = uC n := rfl
  rw [hEq] at h2
  convert h2 using 1
  unfold uC; ring

lemma hasDerivAt_gC (n : ℕ) (z : ℂ) :
    HasDerivAt (gC n) ((1 / 2 - 2 * uC n z) * gC n z) z := by
  have h1 : HasDerivAt (fun w : ℂ => w / 2 - uC n w) (1 / 2 - 2 * uC n z) z := by
    have hd := ((hasDerivAt_id z).div_const (2 : ℂ)).fun_sub (hasDerivAt_uC n z)
    exact hd
  have h2 := h1.cexp
  have hEq : (fun w : ℂ => Complex.exp (w / 2 - uC n w)) = gC n := rfl
  rw [hEq] at h2
  convert h2 using 1
  unfold gC; ring

lemma hasDerivAt_gC' (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w => (1 / 2 - 2 * uC n w) * gC n w)
      ((1 / 4 - 6 * uC n z + 4 * (uC n z) ^ 2) * gC n z) z := by
  have h1 : HasDerivAt (fun w : ℂ => (1 / 2 : ℂ) - 2 * uC n w) (0 - 2 * (2 * uC n z)) z :=
    (hasDerivAt_const z (1 / 2 : ℂ)).fun_sub ((hasDerivAt_uC n z).const_mul (2 : ℂ))
  have h2 := h1.fun_mul (hasDerivAt_gC n z)
  convert h2 using 1
  ring

lemma differentiableOn_tsum_on_stripU {f : ℕ → ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) stripU)
    (hbound : ∀ R : ℝ, 0 < R → ∃ M : ℕ → ℝ, Summable M ∧
      ∀ n z, z ∈ stripU → |z.re| ≤ R → ‖f n z‖ ≤ M n)
    (hderiv_summ : ∀ z ∈ stripU, Summable (fun n => deriv (f n) z)) :
    DifferentiableOn ℂ (fun z => ∑' n, f n z) stripU ∧
    ∀ z ∈ stripU, HasDerivAt (fun w => ∑' n, f n w) (∑' n, deriv (f n) z) z := by
  have hloc : TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ Finset.range N, f n z)
      (fun z => ∑' n, f n z) atTop stripU := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_stripU]
    intro K hKsub hKcomp
    obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ K, |z.re| ≤ R := by
      rcases hKcomp.isBounded.subset_ball (0 : ℂ) with ⟨r, hr⟩
      refine ⟨max r 1, by positivity, fun z hz => ?_⟩
      have hzn : ‖z‖ < r := by simpa using hr hz
      exact (Complex.abs_re_le_norm z).trans (hzn.le.trans (le_max_left _ _))
    obtain ⟨M, hMsumm, hM⟩ := hbound R hR.1
    exact tendstoUniformlyOn_tsum_nat hMsumm fun n z hz => hM n z (hKsub hz) (hR.2 z hz)
  have hD : DifferentiableOn ℂ (fun z => ∑' n, f n z) stripU := by
    refine hloc.differentiableOn (Eventually.of_forall fun N => ?_) isOpen_stripU
    intro z hz
    exact DifferentiableWithinAt.fun_sum fun n _ => hdiff n z hz
  refine ⟨hD, fun z hz => ?_⟩
  have hD_deriv : TendstoLocallyUniformlyOn (fun N w => deriv (fun w => ∑ n ∈ Finset.range N, f n w) w)
      (deriv (fun w => ∑' n, f n w)) atTop stripU :=
    hloc.deriv (Eventually.of_forall fun N => fun w hw =>
      DifferentiableWithinAt.fun_sum fun n _ => hdiff n w hw) isOpen_stripU
  have hpt := hD_deriv.tendsto_at hz
  have hEq : ∀ N, deriv (fun w => ∑ n ∈ Finset.range N, f n w) z = ∑ n ∈ Finset.range N, deriv (f n) z := by
    intro N
    exact deriv_fun_sum fun n _ => (hdiff n z hz).differentiableAt (isOpen_stripU.mem_nhds hz)
  simp_rw [hEq] at hpt
  have hpt2 : Tendsto (fun N => ∑ n ∈ Finset.range N, deriv (f n) z) atTop (𝓝 (∑' n, deriv (f n) z)) :=
    (hderiv_summ z hz).hasSum.tendsto_sum_nat
  have hdeq : deriv (fun w => ∑' n, f n w) z = ∑' n, deriv (f n) z :=
    tendsto_nhds_unique hpt hpt2
  rw [← hdeq]
  exact ((hD z hz).differentiableAt (isOpen_stripU.mem_nhds hz)).hasDerivAt

lemma bound_gC_stripU (R : ℝ) (_ : 0 < R) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ n z, z ∈ stripU → |z.re| ≤ R → ‖gC n z‖ ≤ M n := by
  let c : ℝ := (Real.pi / 2) * Real.exp (-2 * R)
  have hc : 0 < c := by positivity
  refine ⟨fun n => Real.exp (R / 2) * Real.exp (-c * ((n : ℝ) + 1) ^ 2),
    (summable_exp_neg_sq hc).mul_left _, fun n z hz hR => ?_⟩
  have hz1 : z.re ≤ R := (abs_le.mp hR).2
  have hz2 : -R ≤ z.re := (abs_le.mp hR).1
  have hexp : Real.exp (-2 * R) ≤ Real.exp (2 * z.re) := Real.exp_le_exp.mpr (by linarith)
  refine (norm_gC_le hz n).trans ?_
  dsimp only
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hnn : 0 ≤ (Real.pi / 2) * ((n : ℝ) + 1) ^ 2 := by positivity
  have hmul : c * ((n : ℝ) + 1) ^ 2 ≤ (Real.pi / 2) * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * z.re) := by
    simp only [c]
    calc
      Real.pi / 2 * Real.exp (-2 * R) * ((n : ℝ) + 1) ^ 2
        = ((Real.pi / 2) * ((n : ℝ) + 1) ^ 2) * Real.exp (-2 * R) := by ring
      _ ≤ ((Real.pi / 2) * ((n : ℝ) + 1) ^ 2) * Real.exp (2 * z.re) :=
          mul_le_mul_of_nonneg_left hexp hnn
  linarith

lemma bound_gC'_stripU (R : ℝ) (_ : 0 < R) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ n z, z ∈ stripU → |z.re| ≤ R →
      ‖(1 / 2 - 2 * uC n z) * gC n z‖ ≤ M n := by
  let c : ℝ := (Real.pi / 2) * Real.exp (-2 * R)
  have hc : 0 < c := by positivity
  let A : ℝ := (1 / 2 + 2 * Real.pi * Real.exp (2 * R)) * Real.exp (R / 2)
  refine ⟨fun n => A * (((n : ℝ) + 1) ^ 2 * Real.exp (-c * ((n : ℝ) + 1) ^ 2)),
    (summable_poly_exp_neg_sq hc 2).mul_left A, fun n z hz hR => ?_⟩
  have hz1 : z.re ≤ R := (abs_le.mp hR).2
  have hz2 : -R ≤ z.re := (abs_le.mp hR).1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ‖(1 / 2 : ℂ) - 2 * uC n z‖ ≤ (1 / 2 + 2 * Real.pi * Real.exp (2 * R)) * ((n : ℝ) + 1) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hu : ‖uC n z‖ ≤ Real.pi * Real.exp (2 * R) * ((n : ℝ) + 1) ^ 2 := by
      refine (norm_uC_le z n).trans ?_
      have hre : Real.exp (2 * z.re) ≤ Real.exp (2 * R) := Real.exp_le_exp.mpr (by linarith)
      have : Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * z.re) ≤
          Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * R) :=
        mul_le_mul_of_nonneg_left hre (by positivity)
      linarith
    calc
      ‖(1 / 2 : ℂ) - 2 * uC n z‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(2 : ℂ) * uC n z‖ := norm_sub_le _ _
      _ = 1 / 2 + 2 * ‖uC n z‖ := by simp
      _ ≤ 1 / 2 * ((n : ℝ) + 1) ^ 2 + 2 * (Real.pi * Real.exp (2 * R) * ((n : ℝ) + 1) ^ 2) := by
          nlinarith
      _ = (1 / 2 + 2 * Real.pi * Real.exp (2 * R)) * ((n : ℝ) + 1) ^ 2 := by ring
  have h2 : ‖gC n z‖ ≤ Real.exp (R / 2) * Real.exp (-c * ((n : ℝ) + 1) ^ 2) := by
    refine (norm_gC_le hz n).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hexp : Real.exp (-2 * R) ≤ Real.exp (2 * z.re) := Real.exp_le_exp.mpr (by linarith)
    have hmul : c * ((n : ℝ) + 1) ^ 2 ≤ (Real.pi / 2) * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * z.re) := by
      simp only [c]
      calc
        Real.pi / 2 * Real.exp (-2 * R) * ((n : ℝ) + 1) ^ 2
          = ((Real.pi / 2) * ((n : ℝ) + 1) ^ 2) * Real.exp (-2 * R) := by ring
        _ ≤ ((Real.pi / 2) * ((n : ℝ) + 1) ^ 2) * Real.exp (2 * z.re) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    linarith
  rw [norm_mul]
  calc
    ‖(1 / 2 : ℂ) - 2 * uC n z‖ * ‖gC n z‖
      ≤ ((1 / 2 + 2 * Real.pi * Real.exp (2 * R)) * ((n : ℝ) + 1) ^ 2) *
          (Real.exp (R / 2) * Real.exp (-c * ((n : ℝ) + 1) ^ 2)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = A * (((n : ℝ) + 1) ^ 2 * Real.exp (-c * ((n : ℝ) + 1) ^ 2)) := by simp [A]; ring

lemma summable_gC'' {z : ℂ} (hz : z ∈ stripU) :
    Summable (fun n : ℕ => (1 / 4 - 6 * uC n z + 4 * (uC n z) ^ 2) * gC n z) := by
  let c : ℝ := (Real.pi / 2) * Real.exp (2 * z.re)
  have hc : 0 < c := by positivity
  let B : ℝ := (1 / 4 + 6 * Real.pi * Real.exp (2 * z.re) +
    4 * (Real.pi * Real.exp (2 * z.re)) ^ 2) * Real.exp (z.re / 2)
  refine Summable.of_norm_bounded (g := fun n => B * (((n : ℝ) + 1) ^ 4 * Real.exp (-c * ((n : ℝ) + 1) ^ 2)))
    ((summable_poly_exp_neg_sq hc 4).mul_left B) fun n => ?_
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hn2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := by nlinarith
  have hu := norm_uC_le z n
  have hpoly : ‖(1 / 4 : ℂ) - 6 * uC n z + 4 * (uC n z) ^ 2‖ ≤
      (1 / 4 + 6 * Real.pi * Real.exp (2 * z.re) + 4 * (Real.pi * Real.exp (2 * z.re)) ^ 2) *
        ((n : ℝ) + 1) ^ 4 := by
    have hsq : ‖uC n z‖ ^ 2 ≤ (Real.pi * Real.exp (2 * z.re)) ^ 2 * ((n : ℝ) + 1) ^ 4 := by
      have : (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * z.re)) ^ 2 =
          (Real.pi * Real.exp (2 * z.re)) ^ 2 * ((n : ℝ) + 1) ^ 4 := by ring
      rw [← this]
      exact pow_le_pow_left₀ (norm_nonneg _) hu 2
    calc
      ‖(1 / 4 : ℂ) - 6 * uC n z + 4 * (uC n z) ^ 2‖
        ≤ ‖(1 / 4 : ℂ) - 6 * uC n z‖ + ‖4 * (uC n z) ^ 2‖ := norm_add_le _ _
      _ ≤ ‖(1 / 4 : ℂ)‖ + ‖6 * uC n z‖ + ‖4 * (uC n z) ^ 2‖ := by
          linarith [norm_sub_le (1 / 4 : ℂ) (6 * uC n z)]
      _ = 1 / 4 + 6 * ‖uC n z‖ + 4 * ‖uC n z‖ ^ 2 := by simp
      _ ≤ 1 / 4 * ((n : ℝ) + 1) ^ 4 +
          6 * (Real.pi * Real.exp (2 * z.re) * ((n : ℝ) + 1) ^ 4) +
          4 * ((Real.pi * Real.exp (2 * z.re)) ^ 2 * ((n : ℝ) + 1) ^ 4) := by
          have hpi : 0 ≤ Real.pi * Real.exp (2 * z.re) := by positivity
          have hu' : ‖uC n z‖ ≤ Real.pi * Real.exp (2 * z.re) * ((n : ℝ) + 1) ^ 4 := by
            calc
              ‖uC n z‖ ≤ Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * z.re) := hu
              _ = Real.pi * Real.exp (2 * z.re) * ((n : ℝ) + 1) ^ 2 := by ring
              _ ≤ Real.pi * Real.exp (2 * z.re) * ((n : ℝ) + 1) ^ 4 :=
                  mul_le_mul_of_nonneg_left hn2 hpi
          nlinarith
      _ = _ := by ring
  have hg : ‖gC n z‖ ≤ Real.exp (z.re / 2) * Real.exp (-c * ((n : ℝ) + 1) ^ 2) := by
    refine (norm_gC_le hz n).trans_eq ?_
    rw [← Real.exp_add]; simp only [c]; ring_nf
  rw [norm_mul]
  calc
    ‖(1 / 4 : ℂ) - 6 * uC n z + 4 * (uC n z) ^ 2‖ * ‖gC n z‖
      ≤ _ := mul_le_mul hpoly hg (norm_nonneg _) (by positivity)
    _ = B * (((n : ℝ) + 1) ^ 4 * Real.exp (-c * ((n : ℝ) + 1) ^ 2)) := by simp [B]; ring

lemma GbigC_holomorphic :
    DifferentiableOn ℂ GbigC stripU ∧
    ∀ z ∈ stripU,
      deriv (deriv GbigC) z - GbigC z / 4 =
        2 * ∑' n : ℕ, (4 * (uC n z) ^ 2 - 6 * uC n z) * gC n z := by
  have h1 := differentiableOn_tsum_on_stripU (f := gC)
    (fun n z _ => (hasDerivAt_gC n z).differentiableAt.differentiableWithinAt)
    bound_gC_stripU
    (fun z hz => by
      obtain ⟨M, hMs, hM⟩ := bound_gC'_stripU (|z.re| + 1) (by positivity)
      refine Summable.of_norm_bounded hMs fun n => ?_
      rw [(hasDerivAt_gC n z).deriv]
      exact hM n z hz (by linarith))
  have h2 := differentiableOn_tsum_on_stripU (f := fun n z => (1 / 2 - 2 * uC n z) * gC n z)
    (fun n z _ => (hasDerivAt_gC' n z).differentiableAt.differentiableWithinAt)
    bound_gC'_stripU
    (fun z hz => by
      have hEq : (fun n => deriv (fun w => (1 / 2 - 2 * uC n w) * gC n w) z) =
          (fun n => (1 / 4 - 6 * uC n z + 4 * (uC n z) ^ 2) * gC n z) := by
        funext n; exact (hasDerivAt_gC' n z).deriv
      rw [hEq]
      exact summable_gC'' hz)
  have hGdiff : DifferentiableOn ℂ GbigC stripU := by
    unfold GbigC
    refine DifferentiableOn.add ?_ (h1.1.const_mul 2)
    intro z _
    exact (((hasDerivAt_id z).div_const (2 : ℂ)).cexp).differentiableAt.differentiableWithinAt
  refine ⟨hGdiff, fun z hz => ?_⟩
  have hG1 : ∀ w ∈ stripU, HasDerivAt GbigC
      ((1 / 2 : ℂ) * Complex.exp (w / 2) + 2 * ∑' n, (1 / 2 - 2 * uC n w) * gC n w) w := by
    intro w hw
    unfold GbigC
    have he : HasDerivAt (fun w : ℂ => Complex.exp (w / 2)) ((1 / 2 : ℂ) * Complex.exp (w / 2)) w := by
      have h1 : HasDerivAt (fun x : ℂ => x / 2) (1 / 2 : ℂ) w := (hasDerivAt_id' w).div_const (2 : ℂ)
      convert h1.cexp using 1; ring
    have hs := h1.2 w hw
    have hEq : (fun n => deriv (gC n) w) = (fun n => (1 / 2 - 2 * uC n w) * gC n w) := by
      funext n; exact (hasDerivAt_gC n w).deriv
    rw [hEq] at hs
    exact he.fun_add (hs.const_mul 2)
  have hdEq : Set.EqOn (deriv GbigC)
      (fun w => (1 / 2 : ℂ) * Complex.exp (w / 2) + 2 * ∑' n, (1 / 2 - 2 * uC n w) * gC n w) stripU :=
    fun w hw => (hG1 w hw).deriv
  have hG2 : HasDerivAt (deriv GbigC)
      ((1 / 4 : ℂ) * Complex.exp (z / 2) + 2 * ∑' n, (1 / 4 - 6 * uC n z + 4 * (uC n z) ^ 2) * gC n z) z := by
    have hA : HasDerivAt (fun w => (1 / 2 : ℂ) * Complex.exp (w / 2) +
        2 * ∑' n, (1 / 2 - 2 * uC n w) * gC n w)
        ((1 / 4 : ℂ) * Complex.exp (z / 2) +
        2 * ∑' n, (1 / 4 - 6 * uC n z + 4 * (uC n z) ^ 2) * gC n z) z := by
      have he : HasDerivAt (fun w : ℂ => (1 / 2 : ℂ) * Complex.exp (w / 2))
          ((1 / 4 : ℂ) * Complex.exp (z / 2)) z := by
        have h1 : HasDerivAt (fun x : ℂ => x / 2) (1 / 2 : ℂ) z := (hasDerivAt_id' z).div_const (2 : ℂ)
        convert (h1.cexp.const_mul (1 / 2 : ℂ)) using 1; ring
      have hs := h2.2 z hz
      have hEq : (fun n => deriv (fun w => (1 / 2 - 2 * uC n w) * gC n w) z) =
          (fun n => (1 / 4 - 6 * uC n z + 4 * (uC n z) ^ 2) * gC n z) := by
        funext n; exact (hasDerivAt_gC' n z).deriv
      rw [hEq] at hs
      exact he.fun_add (hs.const_mul 2)
    exact hA.congr_of_eventuallyEq (hdEq.eventuallyEq_of_mem (isOpen_stripU.mem_nhds hz))
  rw [hG2.deriv]
  unfold GbigC
  have hs1 : Summable (fun n : ℕ => (1 / 4 : ℂ) * gC n z) := by
    obtain ⟨M, hMs, hM⟩ := bound_gC_stripU (|z.re| + 1) (by positivity)
    exact (Summable.of_norm_bounded hMs fun n => hM n z hz (by linarith)).mul_left _
  have hs2 : Summable (fun n : ℕ => (1 / 4 - 6 * uC n z + 4 * (uC n z) ^ 2) * gC n z) :=
    summable_gC'' hz
  have hsub : (∑' n, (1 / 4 - 6 * uC n z + 4 * (uC n z) ^ 2) * gC n z) -
      (1 / 4 : ℂ) * (∑' n, gC n z) =
      ∑' n, (4 * (uC n z) ^ 2 - 6 * uC n z) * gC n z := by
    rw [← tsum_mul_left, ← hs2.tsum_sub hs1]
    congr 1; funext n; ring
  linear_combination 2 * hsub

noncomputable def Gbig (x : ℝ) : ℝ :=
  Real.exp (x / 2) + 2 * ∑' n : ℕ, Real.exp (x / 2 - uVal n x)

lemma GbigC_ofReal (x : ℝ) : GbigC (x : ℂ) = (Gbig x : ℂ) := by
  unfold GbigC Gbig gC uC uVal
  push_cast
  rfl

lemma summable_exp_neg_pi_int_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ => Real.exp (-Real.pi * a * (k : ℝ) ^ 2)) := by
  have hpos : Summable (fun n : ℕ => Real.exp (-Real.pi * a * ((n : ℝ) + 1) ^ 2)) := by
    have := summable_exp_neg_sq (c := Real.pi * a) (by positivity)
    convert this using 1; funext n; ring_nf
  have hnat : Summable (fun n : ℕ => Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hpos)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by convert hnat using 1; funext n; simp⟩

lemma Gbig_eq_tsum_int (x : ℝ) :
    Gbig x = Real.exp (x / 2) * ∑' k : ℤ, Real.exp (-Real.pi * Real.exp (2 * x) * (k : ℝ) ^ 2) := by
  have hsum := summable_exp_neg_pi_int_sq (a := Real.exp (2 * x)) (Real.exp_pos _)
  have hsplit : ∑' k : ℤ, Real.exp (-Real.pi * Real.exp (2 * x) * (k : ℝ) ^ 2) =
      1 + 2 * ∑' n : ℕ, Real.exp (-uVal n x) := by
    rw [tsum_of_add_one_of_neg_add_one]
    · simp only [Int.cast_zero, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        Nat.cast_add, Nat.cast_one]
      have h0 : Real.exp (-Real.pi * Real.exp (2 * x) * (0 : ℝ) ^ 2) = 1 := by norm_num
      have hpos : ∀ n : ℕ, Real.exp (-Real.pi * Real.exp (2 * x) * ((n : ℝ) + 1) ^ 2) =
          Real.exp (-uVal n x) := by
        intro n; unfold uVal; congr 1; ring
      have hneg : ∀ n : ℕ, Real.exp (-Real.pi * Real.exp (2 * x) * (-((n : ℝ) + 1)) ^ 2) =
          Real.exp (-uVal n x) := by
        intro n; unfold uVal; congr 1; ring
      rw [h0]
      simp_rw [hpos, hneg]
      ring
    · exact hsum.comp_injective (fun a b h => by omega)
    · exact hsum.comp_injective (fun a b h => by omega)
  rw [hsplit, mul_add, mul_one, ← mul_assoc, mul_comm (Real.exp (x / 2)) 2, mul_assoc, ← tsum_mul_left]
  unfold Gbig
  congr 2
  congr 1; funext n
  rw [← Real.exp_add, sub_eq_add_neg]

lemma Gbig_even (x : ℝ) : Gbig (-x) = Gbig x := by
  rw [Gbig_eq_tsum_int, Gbig_eq_tsum_int]
  have htheta := Real.tsum_exp_neg_mul_int_sq (a := Real.exp (2 * x)) (Real.exp_pos _)
  have hpow : (Real.exp (2 * x)) ^ (1 / 2 : ℝ) = Real.exp x := by
    rw [← Real.exp_mul]; congr 1; ring
  have hinv : -Real.pi / Real.exp (2 * x) = -Real.pi * Real.exp (2 * -x) := by
    rw [show (2 : ℝ) * -x = -(2 * x) by ring, Real.exp_neg, div_eq_mul_inv]
  rw [hpow] at htheta
  simp_rw [hinv] at htheta
  rw [htheta]
  have hexp : Real.exp (x / 2) * (1 / Real.exp x) = Real.exp (-x / 2) := by
    rw [one_div, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  calc
    Real.exp (-x / 2) * ∑' k : ℤ, Real.exp (-Real.pi * Real.exp (2 * -x) * (k : ℝ) ^ 2)
      = (Real.exp (x / 2) * (1 / Real.exp x)) *
          ∑' k : ℤ, Real.exp (-Real.pi * Real.exp (2 * -x) * (k : ℝ) ^ 2) := by rw [hexp]
    _ = _ := by ring

lemma hasDerivAt_Gbig (y : ℝ) : HasDerivAt Gbig (deriv GbigC (y : ℂ)).re y := by
  have hd := ((GbigC_holomorphic.1 (y : ℂ) (mem_stripU_ofReal y)).differentiableAt
    (isOpen_stripU.mem_nhds (mem_stripU_ofReal y))).hasDerivAt
  have hdR : HasDerivAt (fun t : ℝ => GbigC (t : ℂ)) (deriv GbigC (y : ℂ)) y := by
    simpa using hd.comp_ofReal
  have hdRe : HasDerivAt (fun t : ℝ => (GbigC (t : ℂ)).re) (deriv GbigC (y : ℂ)).re y := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hdR
  have hEq : (fun t : ℝ => (GbigC (t : ℂ)).re) = Gbig := by
    funext t; rw [GbigC_ofReal, Complex.ofReal_re]
  rwa [hEq] at hdRe

lemma hasDerivAt_deriv_Gbig (y : ℝ) :
    HasDerivAt (deriv Gbig) (deriv (deriv GbigC) (y : ℂ)).re y := by
  have hd1 : DifferentiableOn ℂ (deriv GbigC) stripU :=
    GbigC_holomorphic.1.deriv isOpen_stripU
  have hd := ((hd1 (y : ℂ) (mem_stripU_ofReal y)).differentiableAt
    (isOpen_stripU.mem_nhds (mem_stripU_ofReal y))).hasDerivAt
  have hdR : HasDerivAt (fun t : ℝ => deriv GbigC (t : ℂ)) (deriv (deriv GbigC) (y : ℂ)) y := by
    simpa using hd.comp_ofReal
  have hdRe : HasDerivAt (fun t : ℝ => (deriv GbigC (t : ℂ)).re) (deriv (deriv GbigC) (y : ℂ)).re y := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hdR
  have hEq : (fun t : ℝ => (deriv GbigC (t : ℂ)).re) = deriv Gbig := by
    funext t; exact (hasDerivAt_Gbig t).deriv.symm
  rwa [hEq] at hdRe

lemma phi_eq_Gbig_ode (x : ℝ) :
    2 * phi x = deriv (deriv Gbig) x - Gbig x / 4 := by
  have hC := GbigC_holomorphic.2 (x : ℂ) (mem_stripU_ofReal x)
  have hphiC : ∑' n : ℕ, (4 * (uC n (x : ℂ)) ^ 2 - 6 * uC n (x : ℂ)) * gC n (x : ℂ) = (phi x : ℂ) := by
    unfold phi phiTerm gC uC uVal
    rw [Complex.ofReal_tsum]
    congr 1; funext n
    push_cast
    rfl
  rw [hphiC, GbigC_ofReal] at hC
  have hre := congrArg Complex.re hC
  have hsub : (deriv (deriv GbigC) (x : ℂ) - (Gbig x : ℂ) / 4).re =
      (deriv (deriv GbigC) (x : ℂ)).re - Gbig x / 4 := by simp
  rw [hsub] at hre
  rw [(hasDerivAt_deriv_Gbig x).deriv]
  simpa using hre.symm

lemma phi_even : isEven phi := by
  intro x
  have h1 := phi_eq_Gbig_ode (-x)
  have h2 := phi_eq_Gbig_ode x
  have hd1_odd : ∀ y : ℝ, deriv Gbig (-y) = -deriv Gbig y := by
    intro y
    have hcomp : HasDerivAt (fun t => Gbig (-t)) (deriv Gbig (-y) * (-1)) y := by
      have := (hasDerivAt_Gbig (-y)).comp y (hasDerivAt_neg y)
      rw [← (hasDerivAt_Gbig (-y)).deriv] at this
      exact this
    have hEq : (fun t => Gbig (-t)) = Gbig := funext Gbig_even
    rw [hEq] at hcomp
    have h0 := (hasDerivAt_Gbig y).deriv
    have hu := hcomp.unique (hasDerivAt_Gbig y)
    linarith
  have hd2_even : deriv (deriv Gbig) (-x) = deriv (deriv Gbig) x := by
    have hcomp : HasDerivAt (fun t => deriv Gbig (-t)) (deriv (deriv Gbig) (-x) * (-1)) x := by
      have := (hasDerivAt_deriv_Gbig (-x)).comp x (hasDerivAt_neg x)
      rw [← (hasDerivAt_deriv_Gbig (-x)).deriv] at this
      exact this
    have hEq : (fun t => deriv Gbig (-t)) = fun t => -deriv Gbig t := funext hd1_odd
    rw [hEq] at hcomp
    have hneg := (hasDerivAt_deriv_Gbig x).neg
    have h0 := (hasDerivAt_deriv_Gbig x).deriv
    have hu := hcomp.unique hneg
    linarith
  rw [hd2_even, Gbig_even] at h1
  linarith

lemma phi_contDiff (k : ℕ) : ContDiff ℝ k phi := by
  have hG_an : AnalyticOnNhd ℂ GbigC stripU :=
    GbigC_holomorphic.1.analyticOnNhd isOpen_stripU
  have hG_cd : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞) Gbig := by
    have h1 : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞) (fun x : ℝ => (GbigC (x : ℂ)).re) := by
      have hC : ContDiffOn ℂ ((k + 2 : ℕ) : ℕ∞) GbigC stripU :=
        hG_an.contDiffOn isOpen_stripU.uniqueDiffOn
      have hR : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞) (fun x : ℝ => GbigC (x : ℂ)) := by
        rw [contDiff_iff_contDiffAt]
        intro x
        have hAt : ContDiffAt ℂ ((k + 2 : ℕ) : ℕ∞) GbigC (x : ℂ) :=
          hC.contDiffAt (isOpen_stripU.mem_nhds (mem_stripU_ofReal x))
        exact (hAt.restrict_scalars ℝ).comp x Complex.ofRealCLM.contDiff.contDiffAt
      exact Complex.reCLM.contDiff.comp hR
    have hEq : (fun x : ℝ => (GbigC (x : ℂ)).re) = Gbig := by
      funext x; rw [GbigC_ofReal, Complex.ofReal_re]
    rwa [hEq] at h1
  have hphi_eq : phi = fun x => (deriv (deriv Gbig) x - Gbig x / 4) / 2 := by
    funext x; linarith [phi_eq_Gbig_ode x]
  rw [hphi_eq]
  have hd1 : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (deriv Gbig) := by
    have hcast : ((k + 2 : ℕ) : WithTop ℕ∞) = ((k + 1 : ℕ) : WithTop ℕ∞) + 1 := by
      norm_cast
    have hG' : ContDiff ℝ (((k + 1 : ℕ) : WithTop ℕ∞) + 1) Gbig := hcast ▸ hG_cd
    exact (contDiff_succ_iff_deriv.mp hG').2.2
  have hd2 : ContDiff ℝ (k : ℕ∞) (deriv (deriv Gbig)) := by
    have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by
      norm_cast
    have hd1' : ContDiff ℝ ((k : WithTop ℕ∞) + 1) (deriv Gbig) := hcast ▸ hd1
    exact (contDiff_succ_iff_deriv.mp hd1').2.2
  have hGle : ContDiff ℝ (k : ℕ∞) Gbig :=
    hG_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 2))
  exact (hd2.sub (hGle.div_const 4)).div_const 2

lemma summable_phiTerm (x : ℝ) : Summable (fun n : ℕ => phiTerm n x) := by
  have hC := summable_gC'' (mem_stripU_ofReal x)
  have h1 : Summable (fun n : ℕ => (1 / 4 : ℂ) * gC n (x : ℂ)) := by
    obtain ⟨M, hMs, hM⟩ := bound_gC_stripU (|x| + 1) (by positivity)
    exact (Summable.of_norm_bounded hMs fun n => hM n (x : ℂ) (mem_stripU_ofReal x) (by simp)).mul_left _
  have hsub := hC.sub h1
  have hre := Complex.reCLM.summable hsub
  convert hre using 1
  funext n
  unfold phiTerm gC uC uVal
  have hEq : ((1 / 4 : ℂ) - 6 * ((Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * Complex.exp (2 * (x : ℂ))) +
      4 * ((Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * Complex.exp (2 * (x : ℂ))) ^ 2) *
      Complex.exp ((x : ℂ) / 2 - (Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * Complex.exp (2 * (x : ℂ))) -
      (1 / 4 : ℂ) * Complex.exp ((x : ℂ) / 2 - (Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * Complex.exp (2 * (x : ℂ))) =
      (((4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * x)) ^ 2 -
        6 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * x))) *
        Real.exp (x / 2 - Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * x)) : ℝ) : ℂ) := by
    push_cast; ring
  have hre_eq := congrArg Complex.re hEq
  rw [Complex.ofReal_re] at hre_eq
  exact hre_eq.symm

lemma phiTerm_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 < phiTerm n x := by
  unfold phiTerm uVal
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp : (1 : ℝ) ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h1 : 3 < Real.pi * ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hu : 3 < Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * x) := by nlinarith
  have hq : 0 < 4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * x)) ^ 2 -
      6 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * x)) := by nlinarith
  exact mul_pos hq (Real.exp_pos _)

lemma phi_pos (x : ℝ) : 0 < phi x := by
  suffices hnn : ∀ y : ℝ, 0 ≤ y → 0 < phi y by
    rcases le_total 0 x with hx | hx
    · exact hnn x hx
    · rw [← phi_even x]; exact hnn (-x) (by linarith)
  intro y hy
  unfold phi
  calc
    0 < phiTerm 0 y := phiTerm_pos_of_nonneg hy 0
    _ ≤ ∑' n : ℕ, phiTerm n y :=
      (summable_phiTerm y).le_tsum 0 (fun n _ => (phiTerm_pos_of_nonneg hy n).le)

lemma phi_bounds_nonneg :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ x : ℝ, 0 ≤ x →
      2 * (uVal 0 x) ^ 2 * Real.exp (x / 2 - uVal 0 x) ≤ phi x ∧
      phi x ≤ C1 * (uVal 0 x) ^ 2 * Real.exp (x / 2 - uVal 0 x) := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 4 * Real.exp (-(Real.pi / 2) * ((n : ℝ) + 1) ^ 2)) :=
    summable_poly_exp_neg_sq (c := Real.pi / 2) (by positivity) 4
  let S : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * Real.exp (-(Real.pi / 2) * ((n : ℝ) + 1) ^ 2)
  have hSpos : 0 < S := by
    have h0 : 0 < ((0 : ℝ) + 1) ^ 4 * Real.exp (-(Real.pi / 2) * ((0 : ℝ) + 1) ^ 2) := by positivity
    exact h0.trans_le (hs.le_tsum 0 (fun _ _ => by positivity))
  refine ⟨4 * Real.exp (Real.pi / 2) * S, by positivity, fun x hx => ?_⟩
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hu0 : 3 < uVal 0 x := by
    unfold uVal
    have : (1 : ℝ) ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
    nlinarith
  constructor
  · have h0 : 2 * (uVal 0 x) ^ 2 * Real.exp (x / 2 - uVal 0 x) ≤ phiTerm 0 x := by
      unfold phiTerm
      exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
    exact h0.trans ((summable_phiTerm x).le_tsum 0 (fun n _ => (phiTerm_pos_of_nonneg hx n).le))
  · have hterm : ∀ n : ℕ, phiTerm n x ≤
        (4 * Real.exp (Real.pi / 2) * (uVal 0 x) ^ 2 * Real.exp (x / 2 - uVal 0 x)) *
          (((n : ℝ) + 1) ^ 4 * Real.exp (-(Real.pi / 2) * ((n : ℝ) + 1) ^ 2)) := by
      intro n
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hun : uVal n x = ((n : ℝ) + 1) ^ 2 * uVal 0 x := by unfold uVal; ring
      have hun_pos : 0 < uVal n x := by unfold uVal; positivity
      have hsub : uVal 0 x - uVal n x ≤ Real.pi / 2 - (Real.pi / 2) * ((n : ℝ) + 1) ^ 2 := by
        rw [hun]
        have h1 : 0 ≤ ((n : ℝ) + 1) ^ 2 - 1 := by nlinarith
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have h2 : Real.pi / 2 ≤ uVal 0 x := by linarith
        nlinarith
      calc
        phiTerm n x ≤ 4 * (uVal n x) ^ 2 * Real.exp (x / 2 - uVal n x) := by
          unfold phiTerm
          exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
        _ = 4 * ((n : ℝ) + 1) ^ 4 * (uVal 0 x) ^ 2 *
            (Real.exp (x / 2 - uVal 0 x) * Real.exp (uVal 0 x - uVal n x)) := by
          rw [← Real.exp_add, show (x / 2 - uVal 0 x) + (uVal 0 x - uVal n x) = x / 2 - uVal n x by ring, hun]
          ring
        _ ≤ 4 * ((n : ℝ) + 1) ^ 4 * (uVal 0 x) ^ 2 *
            (Real.exp (x / 2 - uVal 0 x) * Real.exp (Real.pi / 2 - (Real.pi / 2) * ((n : ℝ) + 1) ^ 2)) := by
          gcongr
        _ = (4 * Real.exp (Real.pi / 2) * (uVal 0 x) ^ 2 * Real.exp (x / 2 - uVal 0 x)) *
            (((n : ℝ) + 1) ^ 4 * Real.exp (-(Real.pi / 2) * ((n : ℝ) + 1) ^ 2)) := by
          rw [sub_eq_add_neg (Real.pi / 2), Real.exp_add]; ring
    have hsum_le := (summable_phiTerm x).tsum_le_tsum hterm (hs.mul_left _)
    rw [tsum_mul_left] at hsum_le
    refine hsum_le.trans_eq ?_
    simp only [S]; ring

lemma phi_rapid_decay (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, phi x ≤ C * Real.exp (-A * |x|) := by
  obtain ⟨C1, hC1, hbd⟩ := phi_bounds_nonneg
  let K : ℝ := C1 * 8 * Real.exp ((|A| + 5) ^ 2 / 4)
  refine ⟨K, by positivity, fun x => ?_⟩
  suffices hnn : ∀ y : ℝ, 0 ≤ y → phi y ≤ K * Real.exp (-A * y) by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact hnn x hx
    · rw [abs_of_nonpos hx, ← phi_even x]; exact hnn (-x) (by linarith)
  intro y hy
  have h1 := (hbd y hy).2
  have hu_pos : 0 < uVal 0 y := by unfold uVal; positivity
  have hsq_exp : (uVal 0 y) ^ 2 ≤ 8 * Real.exp (uVal 0 y / 2) := by
    have hp := pow_le_factorial_mul_exp (t := uVal 0 y / 2) (by linarith) 2
    have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [hfac] at hp
    nlinarith
  have hquad : 1 + 2 * y + 2 * y ^ 2 ≤ Real.exp (2 * y) := by
    have h := Real.sum_le_exp_of_nonneg (x := 2 * y) (by linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hu_ge : (3 / 2 : ℝ) * (1 + 2 * y + 2 * y ^ 2) ≤ uVal 0 y / 2 := by
    unfold uVal
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hexp_bound : y / 2 - uVal 0 y / 2 ≤ (|A| + 5) ^ 2 / 4 - A * y := by
    have hA : A * y ≤ |A| * y := mul_le_mul_of_nonneg_right (le_abs_self A) hy
    nlinarith [sq_nonneg (y - (|A| + 5) / 2)]
  calc
    phi y ≤ C1 * (uVal 0 y) ^ 2 * Real.exp (y / 2 - uVal 0 y) := h1
    _ ≤ C1 * (8 * Real.exp (uVal 0 y / 2)) * Real.exp (y / 2 - uVal 0 y) := by gcongr
    _ = C1 * 8 * (Real.exp (uVal 0 y / 2) * Real.exp (y / 2 - uVal 0 y)) := by ring
    _ = C1 * 8 * Real.exp (y / 2 - uVal 0 y / 2) := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ C1 * 8 * Real.exp ((|A| + 5) ^ 2 / 4 - A * y) := by gcongr
    _ = K * Real.exp (-A * y) := by
        rw [sub_eq_add_neg, Real.exp_add]; simp only [K]; ring

lemma phi_tail_bound :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ x : ℝ, 0 ≤ x → (∫ t in Set.Ioi x, phi t) ≤ C2 * phi x := by
  obtain ⟨C1, hC1, hbd⟩ := phi_bounds_nonneg
  refine ⟨C1 / 3, by positivity, fun x hx => ?_⟩
  have hint_rhs : IntegrableOn (fun t => C1 * (uVal 0 x) ^ 2 * Real.exp (x / 2 - uVal 0 x) *
      Real.exp (-(3 / 2 : ℝ) * (t - x))) (Set.Ioi x) volume := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(3 / 2 : ℝ) * t)) (Set.Ioi x) volume :=
      integrableOn_exp_mul_Ioi (by norm_num : -(3 / 2 : ℝ) < 0) x
    have hEq : (fun t : ℝ => C1 * (uVal 0 x) ^ 2 * Real.exp (x / 2 - uVal 0 x) *
        Real.exp (-(3 / 2 : ℝ) * (t - x))) =
        (fun t : ℝ => (C1 * (uVal 0 x) ^ 2 * Real.exp (x / 2 - uVal 0 x) * Real.exp ((3 / 2 : ℝ) * x)) *
          Real.exp (-(3 / 2 : ℝ) * t)) := by
      funext t
      have hex : Real.exp (-(3 / 2 : ℝ) * (t - x)) = Real.exp ((3 / 2 : ℝ) * x) * Real.exp (-(3 / 2 : ℝ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hex]; ring
    rw [hEq]
    exact h1.const_mul _
  have hle : ∀ t ∈ Set.Ioi x, phi t ≤ C1 * (uVal 0 x) ^ 2 * Real.exp (x / 2 - uVal 0 x) *
      Real.exp (-(3 / 2 : ℝ) * (t - x)) := by
    intro t ht
    have htx : x < t := ht
    have ht0 : 0 ≤ t := by linarith
    have hu0 : 3 < uVal 0 x := by
      unfold uVal
      simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
      have : (1 : ℝ) ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have hut : uVal 0 t = uVal 0 x * Real.exp (2 * (t - x)) := by
      unfold uVal
      rw [mul_assoc (Real.pi * _), ← Real.exp_add]
      congr 2; ring
    have hexp_ge : 1 + 2 * (t - x) ≤ Real.exp (2 * (t - x)) := by
      linarith [Real.add_one_le_exp (2 * (t - x))]
    have h1 := (hbd t ht0).2
    rw [hut] at h1
    calc
      phi t ≤ C1 * (uVal 0 x * Real.exp (2 * (t - x))) ^ 2 *
          Real.exp (t / 2 - uVal 0 x * Real.exp (2 * (t - x))) := h1
      _ = C1 * (uVal 0 x) ^ 2 * Real.exp (x / 2 - uVal 0 x) *
          Real.exp ((9 / 2 : ℝ) * (t - x) - uVal 0 x * (Real.exp (2 * (t - x)) - 1)) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have hE : Real.exp ((2 : ℕ) * (2 * (t - x))) * Real.exp (t / 2 - uVal 0 x * Real.exp (2 * (t - x))) =
            Real.exp (x / 2 - uVal 0 x) *
              Real.exp ((9 / 2 : ℝ) * (t - x) - uVal 0 x * (Real.exp (2 * (t - x)) - 1)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
        calc
          C1 * ((uVal 0 x) ^ 2 * Real.exp ((2 : ℕ) * (2 * (t - x)))) *
              Real.exp (t / 2 - uVal 0 x * Real.exp (2 * (t - x)))
            = C1 * (uVal 0 x) ^ 2 * (Real.exp ((2 : ℕ) * (2 * (t - x))) *
                Real.exp (t / 2 - uVal 0 x * Real.exp (2 * (t - x)))) := by ring
          _ = _ := by rw [hE]; ring
      _ ≤ C1 * (uVal 0 x) ^ 2 * Real.exp (x / 2 - uVal 0 x) * Real.exp (-(3 / 2 : ℝ) * (t - x)) := by
        gcongr
        nlinarith
  have hint_phi : IntegrableOn phi (Set.Ioi x) volume :=
    hint_rhs.mono' (phi_contDiff 0).continuous.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs, abs_of_pos (phi_pos t)]
        exact hle t ht))
  have hint_le : (∫ t in Set.Ioi x, phi t) ≤
      ∫ t in Set.Ioi x, C1 * (uVal 0 x) ^ 2 * Real.exp (x / 2 - uVal 0 x) *
        Real.exp (-(3 / 2 : ℝ) * (t - x)) :=
    setIntegral_mono_on hint_phi hint_rhs measurableSet_Ioi hle
  have hval : (∫ t in Set.Ioi x, Real.exp (-(3 / 2 : ℝ) * (t - x))) = 2 / 3 := by
    have h1 := integral_exp_mul_Ioi (a := -(3 / 2 : ℝ)) (by norm_num) x
    have hEq : (fun t : ℝ => Real.exp (-(3 / 2 : ℝ) * (t - x))) =
        (fun t : ℝ => Real.exp ((3 / 2 : ℝ) * x) * Real.exp (-(3 / 2 : ℝ) * t)) := by
      funext t; rw [← Real.exp_add]; congr 1; ring
    rw [hEq, integral_const_mul, h1]
    have : Real.exp ((3 / 2 : ℝ) * x) * (-Real.exp (-(3 / 2 : ℝ) * x) / -(3 / 2 : ℝ)) =
        (Real.exp ((3 / 2 : ℝ) * x) * Real.exp (-(3 / 2 : ℝ) * x)) * (2 / 3) := by ring
    rw [this, ← Real.exp_add]
    norm_num
  rw [integral_const_mul, hval] at hint_le
  have hlo := (hbd x hx).1
  nlinarith

lemma phi_nice : Nice phi :=
  ⟨phi_even, phi_contDiff, 1, one_pos, fun x => by rw [one_mul, abs_of_pos (phi_pos x)]⟩

/-! ### Part 2: Laplace transform `Ffn`, holomorphy, and identification with `completedRiemannZeta` -/

lemma Nice.integrable_J {u : ℝ → ℝ} (hu : Nice u) (s : ℂ) (k : ℕ) :
    Integrable (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (s * x) * (u x : ℂ)) := by
  have ⟨_, hcd, C, hC, hbd⟩ := hu
  obtain ⟨C0, hC0, hdec⟩ := phi_rapid_decay (|s.re| + k + 2)
  have hu_cont : Continuous u := (hcd 0).continuous
  have hcont : Continuous (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (s * x) * (u x : ℂ)) :=
    ((Complex.continuous_ofReal.pow k).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
      (Complex.continuous_ofReal.comp hu_cont)
  have hdom : Integrable (fun x : ℝ => (C * C0 * (Nat.factorial k : ℝ)) * Real.exp (-|x|)) :=
    integrable_exp_neg_abs'.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (s * (x : ℂ)).re = s.re * x := by simp
  rw [hre]
  have hxpow : |x| ^ k ≤ (Nat.factorial k : ℝ) * Real.exp |x| :=
    pow_le_factorial_mul_exp (abs_nonneg x) k
  have h1 : |u x| ≤ C * C0 * Real.exp (-(|s.re| + k + 2) * |x|) := by
    calc
      |u x| ≤ C * phi x := hbd x
      _ ≤ C * (C0 * Real.exp (-(|s.re| + k + 2) * |x|)) := mul_le_mul_of_nonneg_left (hdec x) hC.le
      _ = C * C0 * Real.exp (-(|s.re| + k + 2) * |x|) := by ring
  have h2 : s.re * x ≤ |s.re| * |x| := (le_abs_self _).trans_eq (abs_mul _ _)
  calc
    |x| ^ k * Real.exp (s.re * x) * |u x|
      ≤ ((Nat.factorial k : ℝ) * Real.exp |x|) * Real.exp (|s.re| * |x|) *
          (C * C0 * Real.exp (-(|s.re| + k + 2) * |x|)) := by gcongr
    _ = (C * C0 * (Nat.factorial k : ℝ)) *
          ((Real.exp |x| * Real.exp (|s.re| * |x|)) * Real.exp (-(|s.re| + k + 2) * |x|)) := by ring
    _ = (C * C0 * (Nat.factorial k : ℝ)) * Real.exp ((1 + |s.re| - (|s.re| + k + 2)) * |x|) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ (C * C0 * (Nat.factorial k : ℝ)) * Real.exp (-|x|) := by
        gcongr
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [abs_nonneg x]

lemma Nice.hasDerivAt_J {u : ℝ → ℝ} (hu : Nice u) (k : ℕ) (s₀ : ℂ) :
    HasDerivAt (fun s => Jfn u s k) (Jfn u s₀ (k + 1)) s₀ := by
  have ⟨_, hcd, C, hC, hbd⟩ := hu
  let R : ℝ := |s₀.re| + 1
  obtain ⟨C0, hC0, hdec⟩ := phi_rapid_decay (R + (k + 1) + 2)
  let bound : ℝ → ℝ := fun x => (C * C0 * (Nat.factorial (k + 1) : ℝ)) * Real.exp (-|x|)
  have hbound_int : Integrable bound := integrable_exp_neg_abs'.const_mul _
  have hF : ∀ s : ℂ, ∀ x : ℝ, HasDerivAt (fun w : ℂ => (x : ℂ) ^ k * Complex.exp (w * x) * (u x : ℂ))
      ((x : ℂ) ^ (k + 1) * Complex.exp (s * x) * (u x : ℂ)) s := by
    intro s x
    have h1 : HasDerivAt (fun w : ℂ => Complex.exp (w * (x : ℂ)))
        (Complex.exp (s * (x : ℂ)) * (1 * (x : ℂ))) s :=
      ((hasDerivAt_id s).mul_const (x : ℂ)).cexp
    have h2 := (h1.const_mul ((x : ℂ) ^ k)).mul_const (u x : ℂ)
    convert h2 using 1
    rw [pow_succ]; ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (s : ℂ) (x : ℝ) => (x : ℂ) ^ k * Complex.exp (s * x) * (u x : ℂ))
    (F' := fun (s : ℂ) (x : ℝ) => (x : ℂ) ^ (k + 1) * Complex.exp (s * x) * (u x : ℂ))
    (x₀ := s₀) (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => (hu.integrable_J s k).aestronglyMeasurable)
    (hu.integrable_J s₀ k)
    (hu.integrable_J s₀ (k + 1)).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => by
      have hsre : |s.re| ≤ R := by
        have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hre : |s.re - s₀.re| ≤ 1 := by
          have := Complex.abs_re_le_norm (s - s₀)
          simpa using this.trans hdist.le
        have := abs_sub_abs_le_abs_sub s.re s₀.re
        linarith
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (s * (x : ℂ)).re = s.re * x := by simp
      rw [hre]
      have hxpow : |x| ^ (k + 1) ≤ (Nat.factorial (k + 1) : ℝ) * Real.exp |x| :=
        pow_le_factorial_mul_exp (abs_nonneg x) (k + 1)
      have h1 : |u x| ≤ C * C0 * Real.exp (-(R + (k + 1) + 2) * |x|) := by
        calc
          |u x| ≤ C * phi x := hbd x
          _ ≤ C * (C0 * Real.exp (-(R + (k + 1) + 2) * |x|)) := mul_le_mul_of_nonneg_left (hdec x) hC.le
          _ = C * C0 * Real.exp (-(R + (k + 1) + 2) * |x|) := by ring
      have h2 : s.re * x ≤ R * |x| := by
        calc s.re * x ≤ |s.re * x| := le_abs_self _
          _ = |s.re| * |x| := abs_mul _ _
          _ ≤ R * |x| := mul_le_mul_of_nonneg_right hsre (abs_nonneg x)
      calc
        |x| ^ (k + 1) * Real.exp (s.re * x) * |u x|
          ≤ ((Nat.factorial (k + 1) : ℝ) * Real.exp |x|) * Real.exp (R * |x|) *
              (C * C0 * Real.exp (-(R + (k + 1) + 2) * |x|)) := by gcongr
        _ = (C * C0 * (Nat.factorial (k + 1) : ℝ)) *
              ((Real.exp |x| * Real.exp (R * |x|)) * Real.exp (-(R + (k + 1) + 2) * |x|)) := by ring
        _ = (C * C0 * (Nat.factorial (k + 1) : ℝ)) *
              Real.exp ((1 + R - (R + (k + 1) + 2)) * |x|) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ bound x := by
            unfold bound
            gcongr
            have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
            nlinarith [abs_nonneg x])
    hbound_int
    (Eventually.of_forall fun x s _ => hF s x)
  exact hres.2

lemma Nice.iteratedDeriv_F {u : ℝ → ℝ} (hu : Nice u) (k : ℕ) :
    iteratedDeriv k (Ffn u) = fun s => Jfn u s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    exact (hu.hasDerivAt_J k s).deriv

lemma Nice.differentiable_F {u : ℝ → ℝ} (hu : Nice u) :
    Differentiable ℂ (Ffn u) :=
  fun s => (hu.hasDerivAt_J 0 s).differentiableAt

lemma Nice.analyticOnNhd_F {u : ℝ → ℝ} (hu : Nice u) :
    AnalyticOnNhd ℂ (Ffn u) Set.univ :=
  hu.differentiable_F.differentiableOn.analyticOnNhd isOpen_univ

lemma Nice.jet_im_eq_zero {u : ℝ → ℝ} (hu : Nice u) (g : ℝ) (k : ℕ) :
    (Complex.I ^ k * Jfn u (Complex.I * g) k).im = 0 := by
  have hev : isEven u := hu.1
  have hconj : starRingEnd ℂ (Complex.I ^ k * Jfn u (Complex.I * g) k) =
      Complex.I ^ k * Jfn u (Complex.I * g) k := by
    unfold Jfn
    rw [map_mul, ← integral_conj]
    have hchange : (∫ x : ℝ, starRingEnd ℂ ((x : ℂ) ^ k * Complex.exp (Complex.I * g * x) * (u x : ℂ))) =
        ∫ x : ℝ, starRingEnd ℂ (((-x : ℝ) : ℂ) ^ k * Complex.exp (Complex.I * g * (-x : ℝ)) * (u (-x) : ℂ)) :=
      (integral_neg_arg _).symm
    rw [hchange, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hev x, map_mul, map_mul, map_pow, map_pow, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal]
    have h1 : ((-Complex.I) ^ k) * ((-(x : ℂ)) ^ k) = (Complex.I ^ k) * (x : ℂ) ^ k := by
      rw [← mul_pow, ← mul_pow]; congr 1; ring
    have h2 : -Complex.I * (g : ℂ) * (-(x : ℂ)) = Complex.I * (g : ℂ) * (x : ℂ) := by ring
    simp only [Complex.ofReal_neg]
    rw [h2]
    calc
      (-Complex.I) ^ k * ((-(x : ℂ)) ^ k * Complex.exp (Complex.I * (g : ℂ) * (x : ℂ)) * (u x : ℂ))
        = ((-Complex.I) ^ k * (-(x : ℂ)) ^ k) * Complex.exp (Complex.I * (g : ℂ) * (x : ℂ)) * (u x : ℂ) := by ring
      _ = (Complex.I ^ k * (x : ℂ) ^ k) * Complex.exp (Complex.I * (g : ℂ) * (x : ℂ)) * (u x : ℂ) := by rw [h1]
      _ = Complex.I ^ k * ((x : ℂ) ^ k * Complex.exp (Complex.I * (g : ℂ) * (x : ℂ)) * (u x : ℂ)) := by ring
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  linarith

lemma Nice.Ffn_real_im_eq_zero {u : ℝ → ℝ} (hu : Nice u) (r : ℝ) :
    (Ffn u (r : ℂ)).im = 0 := by
  have hint := hu.integrable_J (r : ℂ) 0
  have him := Complex.imCLM.integral_comp_comm hint
  change (∫ x : ℝ, ((x : ℂ) ^ 0 * Complex.exp ((r : ℂ) * (x : ℂ)) * (u x : ℂ)).im) =
    (Ffn u (r : ℂ)).im at him
  rw [← him]
  have hzero : ∀ x : ℝ, ((x : ℂ) ^ 0 * Complex.exp ((r : ℂ) * (x : ℂ)) * (u x : ℂ)).im = 0 := by
    intro x
    have h1 : (x : ℂ) ^ 0 * Complex.exp ((r : ℂ) * (x : ℂ)) * (u x : ℂ) =
        ((Real.exp (r * x) * u x : ℝ) : ℂ) := by
      rw [pow_zero, one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [h1, Complex.ofReal_im]
  simp_rw [hzero]
  simp

lemma Ffn_phi_half_pos : 0 < (Ffn phi (1 / 2 : ℂ)).re := by
  have hint := phi_nice.integrable_J (1 / 2 : ℂ) 0
  have hre := Complex.reCLM.integral_comp_comm hint
  change (∫ x : ℝ, ((x : ℂ) ^ 0 * Complex.exp ((1 / 2 : ℂ) * (x : ℂ)) * (phi x : ℂ)).re) =
    (Ffn phi (1 / 2 : ℂ)).re at hre
  have hpt : ∀ x : ℝ, ((x : ℂ) ^ 0 * Complex.exp ((1 / 2 : ℂ) * (x : ℂ)) * (phi x : ℂ)).re =
      Real.exp (x / 2) * phi x := by
    intro x
    have h1 : (x : ℂ) ^ 0 * Complex.exp ((1 / 2 : ℂ) * (x : ℂ)) * (phi x : ℂ) =
        ((Real.exp (x / 2) * phi x : ℝ) : ℂ) := by
      rw [pow_zero, one_mul]
      have h2 : (1 / 2 : ℂ) * (x : ℂ) = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h2, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [h1, Complex.ofReal_re]
  have hintR : Integrable (fun x : ℝ => Real.exp (x / 2) * phi x) :=
    (Complex.reCLM.integrable_comp hint).congr (Eventually.of_forall hpt)
  rw [← hre]
  simp_rw [hpt]
  have hpos_on : 0 < ∫ x in Set.Ioo (0 : ℝ) 1, Real.exp (x / 2) * phi x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (phi_pos x).le)
      hintR.integrableOn).mpr ?_
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support (fun x => Real.exp (x / 2) * phi x) ∩ Set.Ioo 0 1 :=
      fun x hx => ⟨(mul_pos (Real.exp_pos _) (phi_pos x)).ne', hx⟩
    have hvol : (0 : ENNReal) < volume (Set.Ioo (0 : ℝ) 1) := by simp
    exact hvol.trans_le (measure_mono hsub)
  have hle : (∫ x in Set.Ioo (0 : ℝ) 1, Real.exp (x / 2) * phi x) ≤
      ∫ x : ℝ, Real.exp (x / 2) * phi x :=
    setIntegral_le_integral hintR (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (phi_pos x).le)
  linarith

lemma integral_phiTerm_eq {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ) :
    (∫ x : ℝ, Complex.exp (s * x) * (phiTerm n x : ℂ)) =
      (1 / 2 : ℂ) * (s + 1 / 2) * (s - 1 / 2) * (Real.pi : ℂ) ^ (-(s + 1 / 2) / 2) *
        Complex.Gamma ((s + 1 / 2) / 2) * (1 / ((n : ℂ) + 1) ^ (s + 1 / 2)) := by
  let a : ℝ := Real.pi * ((n : ℝ) + 1) ^ 2
  have ha : 0 < a := by positivity
  let w : ℂ := (s + 1 / 2) / 2
  have hw : 1 / 2 < w.re := by simp [w]; linarith
  have hw0 : 0 < w.re := by linarith
  have hchg : (∫ x : ℝ, Complex.exp (s * x) * (phiTerm n x : ℂ)) =
      ∫ y in Set.Ioi (0 : ℝ),
        (1 / 2 : ℂ) * (a : ℂ) ^ (-w) * (4 * (y : ℂ) ^ (w + 1) - 6 * (y : ℂ) ^ w) *
          (Real.exp (-y) : ℂ) := by
    let g : ℝ → ℝ := fun x => a * Real.exp (2 * x)
    have hbij : Set.BijOn g Set.univ (Set.Ioi 0) := by
      refine ⟨fun x _ => by simp [g]; positivity,
        fun x₁ _ x₂ _ h => by
          have : Real.exp (2 * x₁) = Real.exp (2 * x₂) := mul_left_cancel₀ ha.ne' h
          linarith [Real.exp_injective this],
        fun y hy => ⟨(Real.log y - Real.log a) / 2, Set.mem_univ _, by
          simp only [g]
          rw [show 2 * ((Real.log y - Real.log a) / 2) = Real.log y - Real.log a by ring,
            Real.exp_sub, Real.exp_log hy, Real.exp_log ha]
          field_simp [ha.ne']⟩⟩
    have hgderiv : ∀ x ∈ Set.univ, HasDerivWithinAt g (2 * g x) Set.univ x := fun x _ => by
      have h1 : HasDerivAt g (2 * g x) x := by
        have hlin : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 2 x := by
          simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
        convert (hlin.exp.const_mul a) using 1; dsimp [g]; ring
      exact h1.hasDerivWithinAt
    have hpos : ∀ x ∈ Set.univ, 0 < 2 * g x := fun x _ => by simp [g]; positivity
    have hsub := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hgderiv hbij.injOn
      (fun y : ℝ => (1 / 2 : ℂ) * (a : ℂ) ^ (-w) * (4 * (y : ℂ) ^ (w + 1) - 6 * (y : ℂ) ^ w) *
        (Real.exp (-y) : ℂ))
    rw [hbij.image_eq, Measure.restrict_univ] at hsub
    rw [hsub]
    congr 1; funext x
    rw [abs_of_pos (hpos x (Set.mem_univ x)), Complex.real_smul]
    have hgx : g x = uVal n x := rfl
    have hgx_pos : 0 < g x := by simp [g]; positivity
    have hpow_g : (g x : ℂ) ^ w = (a : ℂ) ^ w * Complex.exp ((s + 1 / 2) * (x : ℂ)) := by
      unfold g
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le (Real.exp_pos _).le]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      congr 1; simp only [w]; push_cast; ring
    have hpow_g1 : (g x : ℂ) ^ (w + 1) = (g x : ℂ) ^ w * (g x : ℂ) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hgx_pos.ne'), Complex.cpow_one]
    have ha_cancel : (a : ℂ) ^ (-w) * (a : ℂ) ^ w = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'), neg_add_cancel, Complex.cpow_zero]
    rw [hpow_g1, hpow_g]
    unfold phiTerm
    rw [← hgx]
    have hexp1 : ((Real.exp (x / 2 - g x) : ℝ) : ℂ) = Complex.exp ((x : ℂ) / 2) * Complex.exp (-(g x : ℂ)) := by
      rw [Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat,
        sub_eq_add_neg, Complex.exp_add]
    have hexp2 : ((Real.exp (-g x) : ℝ) : ℂ) = Complex.exp (-(g x : ℂ)) := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg]
    have hexp_s : Complex.exp (s * (x : ℂ)) * Complex.exp ((x : ℂ) / 2) =
        Complex.exp ((s + 1 / 2) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2g : ((2 * g x : ℝ) : ℂ) = 2 * (g x : ℂ) := by push_cast; rfl
    have hphi_cast : (((4 * (g x) ^ 2 - 6 * g x) * Real.exp (x / 2 - g x) : ℝ) : ℂ) =
        (4 * (g x : ℂ) ^ 2 - 6 * (g x : ℂ)) * (Complex.exp ((x : ℂ) / 2) * Complex.exp (-(g x : ℂ))) := by
      rw [Complex.ofReal_mul, hexp1]; push_cast; rfl
    rw [hphi_cast, hexp2, h2g]
    calc
      Complex.exp (s * (x : ℂ)) *
          ((4 * (g x : ℂ) ^ 2 - 6 * (g x : ℂ)) * (Complex.exp ((x : ℂ) / 2) * Complex.exp (-(g x : ℂ))))
        = (4 * (g x : ℂ) ^ 2 - 6 * (g x : ℂ)) *
            (Complex.exp (s * (x : ℂ)) * Complex.exp ((x : ℂ) / 2)) * Complex.exp (-(g x : ℂ)) := by ring
      _ = (4 * (g x : ℂ) ^ 2 - 6 * (g x : ℂ)) * Complex.exp ((s + 1 / 2) * (x : ℂ)) *
            Complex.exp (-(g x : ℂ)) := by rw [hexp_s]
      _ = (2 * (g x : ℂ)) *
          ((1 / 2 : ℂ) * ((a : ℂ) ^ (-w) * (a : ℂ) ^ w) *
            (4 * (Complex.exp ((s + 1 / 2) * (x : ℂ)) * (g x : ℂ)) -
              6 * Complex.exp ((s + 1 / 2) * (x : ℂ))) * Complex.exp (-(g x : ℂ))) := by
        rw [ha_cancel]; ring
      _ = (2 * (g x : ℂ)) *
          ((1 / 2 : ℂ) * (a : ℂ) ^ (-w) *
            (4 * ((a : ℂ) ^ w * Complex.exp ((s + 1 / 2) * (x : ℂ)) * (g x : ℂ)) -
              6 * ((a : ℂ) ^ w * Complex.exp ((s + 1 / 2) * (x : ℂ)))) *
            Complex.exp (-(g x : ℂ))) := by ring
  rw [hchg]
  have hint1 : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (w + 1) * (Real.exp (-y) : ℂ)) (Set.Ioi 0) volume := by
    have hG := Complex.GammaIntegral_convergent (s := w + 2) (by simp; linarith)
    convert hG using 1; funext y; rw [show w + 2 - 1 = w + 1 by ring, mul_comm]
  have hint2 : IntegrableOn (fun y : ℝ => (y : ℂ) ^ w * (Real.exp (-y) : ℂ)) (Set.Ioi 0) volume := by
    have hG := Complex.GammaIntegral_convergent (s := w + 1) (by simp; linarith)
    convert hG using 1; funext y; rw [add_sub_cancel_right, mul_comm]
  have h1 : (∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (w + 1) * (Real.exp (-y) : ℂ)) = Complex.Gamma (w + 2) := by
    rw [Complex.Gamma_eq_integral (by simp; linarith)]
    congr 1; funext y; rw [show w + 2 - 1 = w + 1 by ring, mul_comm]
  have h2 : (∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ w * (Real.exp (-y) : ℂ)) = Complex.Gamma (w + 1) := by
    rw [Complex.Gamma_eq_integral (by simp; linarith)]
    congr 1; funext y; rw [add_sub_cancel_right, mul_comm]
  have hlin : (∫ y in Set.Ioi (0 : ℝ),
        (1 / 2 : ℂ) * (a : ℂ) ^ (-w) * (4 * (y : ℂ) ^ (w + 1) - 6 * (y : ℂ) ^ w) *
          (Real.exp (-y) : ℂ)) =
      (1 / 2 : ℂ) * (a : ℂ) ^ (-w) * (4 * Complex.Gamma (w + 2) - 6 * Complex.Gamma (w + 1)) := by
    have hEq : (fun y : ℝ => (1 / 2 : ℂ) * (a : ℂ) ^ (-w) * (4 * (y : ℂ) ^ (w + 1) - 6 * (y : ℂ) ^ w) *
          (Real.exp (-y) : ℂ)) =
        (fun y : ℝ => (1 / 2 : ℂ) * (a : ℂ) ^ (-w) *
          (4 * ((y : ℂ) ^ (w + 1) * (Real.exp (-y) : ℂ)) -
            6 * ((y : ℂ) ^ w * (Real.exp (-y) : ℂ)))) := by
      funext y; ring
    rw [hEq, integral_const_mul, integral_sub (hint1.const_mul 4) (hint2.const_mul 6),
      integral_const_mul, integral_const_mul, h1, h2]
  rw [hlin]
  have hGw1 : Complex.Gamma (w + 1) = w * Complex.Gamma w :=
    Complex.Gamma_add_one w (by intro h0; have := congrArg Complex.re h0; simp at this; linarith)
  have hGw2 : Complex.Gamma (w + 2) = (w + 1) * w * Complex.Gamma w := by
    rw [show w + 2 = (w + 1) + 1 by ring,
      Complex.Gamma_add_one (w + 1) (by intro h0; have := congrArg Complex.re h0; simp at this; linarith),
      hGw1, mul_assoc]
  have ha_split : (a : ℂ) ^ (-w) = (Real.pi : ℂ) ^ (-(s + 1 / 2) / 2) * (1 / ((n : ℂ) + 1) ^ (s + 1 / 2)) := by
    unfold a
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (by positivity)]
    have h1 : -w = -(s + 1 / 2) / 2 := by simp only [w]; ring
    rw [h1]
    have h2 : (((((n : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ^ (-(s + 1 / 2) / 2) =
        1 / ((n : ℂ) + 1) ^ (s + 1 / 2) := by
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hne1 : (((((n : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_pos hnpos 2).ne'
      have hne2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hnpos.ne'
      have hrhs : (1 : ℂ) / ((n : ℂ) + 1) ^ (s + 1 / 2) = ((n : ℂ) + 1) ^ (-(s + 1 / 2)) := by
        rw [one_div, Complex.cpow_neg]
      rw [hrhs, Complex.cpow_def_of_ne_zero hne1, Complex.cpow_def_of_ne_zero hne2]
      have hlog : Complex.log (((((n : ℝ) + 1) ^ 2 : ℝ) : ℂ)) =
          2 * Complex.log ((n : ℂ) + 1) := by
        rw [← Complex.ofReal_log (pow_pos hnpos 2).le, Real.log_pow,
          show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_log hnpos.le]
        push_cast; ring
      rw [hlog]
      congr 1; ring
    rw [h2]
  rw [hGw2, hGw1, ha_split]
  have halg : 4 * ((w + 1) * w * Complex.Gamma w) - 6 * (w * Complex.Gamma w) =
      (s + 1 / 2) * (s - 1 / 2) * Complex.Gamma w := by
    simp only [w]; ring
  rw [halg]
  simp only [w]
  ring

lemma Ffn_phi_eq_completedZeta_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re) :
    Ffn phi s = (1 / 2 : ℂ) * (s + 1 / 2) * (s - 1 / 2) * completedRiemannZeta (s + 1 / 2) := by
  have hs1 : 1 < (s + 1 / 2).re := by simp; linarith
  have hs_ne0 : s + 1 / 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have htsum_eq : Ffn phi s = ∑' n : ℕ, ∫ x : ℝ, Complex.exp (s * x) * (phiTerm n x : ℂ) := by
    unfold Ffn Jfn
    have hfun : (fun x : ℝ => (x : ℂ) ^ 0 * Complex.exp (s * x) * (phi x : ℂ)) =
        (fun x : ℝ => ∑' n : ℕ, Complex.exp (s * x) * (phiTerm n x : ℂ)) := by
      funext x
      rw [pow_zero, one_mul]
      unfold phi
      rw [Complex.ofReal_tsum, tsum_mul_left]
    rw [hfun]
    refine integral_tsum (fun n => by
      have hc : Continuous (fun x : ℝ => Complex.exp (s * x) * (phiTerm n x : ℂ)) := by
        unfold phiTerm uVal; fun_prop
      exact hc.aestronglyMeasurable) ?_
    let σ : ℝ := s.re
    have hσ : 1 / 2 < σ := hs
    have hbd_n : ∀ n : ℕ, (∫⁻ x : ℝ, ‖Complex.exp (s * x) * (phiTerm n x : ℂ)‖ₑ) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (Real.pi * ((n : ℝ) + 1) ^ 2) ^ (-(σ + 1 / 2) / 2) *
          (4 * Real.Gamma ((σ + 1 / 2) / 2 + 2) + 6 * Real.Gamma ((σ + 1 / 2) / 2 + 1))) := by
      intro n
      let a : ℝ := Real.pi * ((n : ℝ) + 1) ^ 2
      have ha : 0 < a := by positivity
      let w : ℝ := (σ + 1 / 2) / 2
      have hw : 1 / 2 < w := by simp [w]; linarith
      have hle_pt : ∀ x : ℝ, ‖Complex.exp (s * x) * (phiTerm n x : ℂ)‖ ≤
          Real.exp (σ * x) * ((4 * (uVal n x) ^ 2 + 6 * uVal n x) * Real.exp (x / 2 - uVal n x)) := by
        intro x
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre : (s * (x : ℂ)).re = σ * x := by simp [σ]
        rw [hre]
        unfold phiTerm
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        gcongr
        have hu0 : 0 ≤ uVal n x := by unfold uVal; positivity
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
      let g : ℝ → ℝ := fun x => a * Real.exp (2 * x)
      have hbij : Set.BijOn g Set.univ (Set.Ioi 0) := by
        refine ⟨fun x _ => by simp [g]; positivity,
          fun x₁ _ x₂ _ h => by linarith [Real.exp_injective (mul_left_cancel₀ ha.ne' h)],
          fun y hy => ⟨(Real.log y - Real.log a) / 2, Set.mem_univ _, by
            simp only [g]
            rw [show 2 * ((Real.log y - Real.log a) / 2) = Real.log y - Real.log a by ring,
              Real.exp_sub, Real.exp_log hy, Real.exp_log ha]
            field_simp [ha.ne']⟩⟩
      have hgderiv : ∀ x ∈ Set.univ, HasDerivWithinAt g (2 * g x) Set.univ x := fun x _ => by
        have h1 : HasDerivAt g (2 * g x) x := by
          have hlin : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 2 x := by
            simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
          convert (hlin.exp.const_mul a) using 1; dsimp [g]; ring
        exact h1.hasDerivWithinAt
      have hG1 := Real.GammaIntegral_convergent (s := w + 2) (by linarith)
      have hG2 := Real.GammaIntegral_convergent (s := w + 1) (by linarith)
      have h1 : IntegrableOn (fun y : ℝ => y ^ (w + 1) * Real.exp (-y)) (Set.Ioi 0) volume := by
        convert hG1 using 1; funext y; rw [show w + 2 - 1 = w + 1 by ring, mul_comm]
      have h2 : IntegrableOn (fun y : ℝ => y ^ w * Real.exp (-y)) (Set.Ioi 0) volume := by
        convert hG2 using 1; funext y; rw [add_sub_cancel_right, mul_comm]
      have hI : IntegrableOn (fun y : ℝ => (1 / 2 : ℝ) * a ^ (-w) * (4 * y ^ (w + 1) + 6 * y ^ w) * Real.exp (-y))
          (Set.Ioi 0) volume := by
        have hEq : (fun y : ℝ => (1 / 2 : ℝ) * a ^ (-w) * (4 * y ^ (w + 1) + 6 * y ^ w) * Real.exp (-y)) =
            (fun y : ℝ => (1 / 2 : ℝ) * a ^ (-w) * (4 * (y ^ (w + 1) * Real.exp (-y)) +
              6 * (y ^ w * Real.exp (-y)))) := by funext y; ring
        rw [hEq]
        exact ((h1.const_mul 4).add (h2.const_mul 6)).const_mul _
      have hpt_eq : ∀ x : ℝ, Real.exp (σ * x) * ((4 * (uVal n x) ^ 2 + 6 * uVal n x) * Real.exp (x / 2 - uVal n x)) =
          |2 * g x| • ((1 / 2 : ℝ) * a ^ (-w) * (4 * (g x) ^ (w + 1) + 6 * (g x) ^ w) * Real.exp (-g x)) := by
        intro x
        rw [abs_of_pos (by simp [g]; positivity), smul_eq_mul]
        have hgx : g x = uVal n x := rfl
        have hgx_pos : 0 < g x := by simp [g]; positivity
        have hpow_g : (g x) ^ w = a ^ w * Real.exp ((σ + 1 / 2) * x) := by
          unfold g; rw [Real.mul_rpow ha.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; simp only [w]; ring
        have hpow_g1 : (g x) ^ (w + 1) = (g x) ^ w * g x := by rw [Real.rpow_add hgx_pos, Real.rpow_one]
        have hac : a ^ (-w) * a ^ w = 1 := by rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
        rw [hpow_g1, hpow_g, ← hgx]
        have hexp : Real.exp (x / 2 - g x) = Real.exp (x / 2) * Real.exp (-g x) := by rw [sub_eq_add_neg, Real.exp_add]
        have hexps : Real.exp (σ * x) * Real.exp (x / 2) = Real.exp ((σ + 1 / 2) * x) := by rw [← Real.exp_add]; ring_nf
        rw [hexp]
        calc
          Real.exp (σ * x) * ((4 * (g x) ^ 2 + 6 * g x) * (Real.exp (x / 2) * Real.exp (-g x)))
            = (4 * (g x) ^ 2 + 6 * g x) * (Real.exp (σ * x) * Real.exp (x / 2)) * Real.exp (-g x) := by ring
          _ = (4 * (g x) ^ 2 + 6 * g x) * Real.exp ((σ + 1 / 2) * x) * Real.exp (-g x) := by rw [hexps]
          _ = 2 * g x * ((1 / 2 : ℝ) * (a ^ (-w) * a ^ w) *
                (4 * (Real.exp ((σ + 1 / 2) * x) * g x) + 6 * Real.exp ((σ + 1 / 2) * x)) * Real.exp (-g x)) := by
            rw [hac]; ring
          _ = _ := by ring
      have hint_dom : Integrable (fun x : ℝ =>
          Real.exp (σ * x) * ((4 * (uVal n x) ^ 2 + 6 * uVal n x) * Real.exp (x / 2 - uVal n x))) := by
        have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
          hgderiv hbij.injOn
          (fun y : ℝ => (1 / 2 : ℝ) * a ^ (-w) * (4 * y ^ (w + 1) + 6 * y ^ w) * Real.exp (-y))).mp
          (by rwa [hbij.image_eq])
        rw [integrableOn_univ] at hpull
        exact hpull.congr (Eventually.of_forall fun x => (hpt_eq x).symm)
      have hint_val : (∫ x : ℝ, Real.exp (σ * x) * ((4 * (uVal n x) ^ 2 + 6 * uVal n x) * Real.exp (x / 2 - uVal n x))) =
          (1 / 2 : ℝ) * a ^ (-w) * (4 * Real.Gamma (w + 2) + 6 * Real.Gamma (w + 1)) := by
        have hsub := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hgderiv hbij.injOn
          (fun y : ℝ => (1 / 2 : ℝ) * a ^ (-w) * (4 * y ^ (w + 1) + 6 * y ^ w) * Real.exp (-y))
        rw [hbij.image_eq, Measure.restrict_univ] at hsub
        have hEq_int : (∫ x : ℝ, Real.exp (σ * x) * ((4 * (uVal n x) ^ 2 + 6 * uVal n x) * Real.exp (x / 2 - uVal n x))) =
            ∫ y in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) * a ^ (-w) * (4 * y ^ (w + 1) + 6 * y ^ w) * Real.exp (-y) := by
          rw [hsub]; congr 1; funext x; exact hpt_eq x
        rw [hEq_int]
        have hI1 : (∫ y in Set.Ioi (0 : ℝ), y ^ (w + 1) * Real.exp (-y)) = Real.Gamma (w + 2) := by
          rw [Real.Gamma_eq_integral (by linarith)]; congr 1; funext y; rw [show w + 2 - 1 = w + 1 by ring, mul_comm]
        have hI2 : (∫ y in Set.Ioi (0 : ℝ), y ^ w * Real.exp (-y)) = Real.Gamma (w + 1) := by
          rw [Real.Gamma_eq_integral (by linarith)]; congr 1; funext y; rw [add_sub_cancel_right, mul_comm]
        have hEq2 : (fun y : ℝ => (1 / 2 : ℝ) * a ^ (-w) * (4 * y ^ (w + 1) + 6 * y ^ w) * Real.exp (-y)) =
            (fun y : ℝ => (1 / 2 : ℝ) * a ^ (-w) * (4 * (y ^ (w + 1) * Real.exp (-y)) +
              6 * (y ^ w * Real.exp (-y)))) := by funext y; ring
        rw [hEq2, integral_const_mul, integral_add (h1.const_mul 4) (h2.const_mul 6),
          integral_const_mul, integral_const_mul, hI1, hI2]
      calc
        (∫⁻ x : ℝ, ‖Complex.exp (s * x) * (phiTerm n x : ℂ)‖ₑ)
          ≤ ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (σ * x) * ((4 * (uVal n x) ^ 2 + 6 * uVal n x) * Real.exp (x / 2 - uVal n x))) :=
          lintegral_mono fun x => by
            rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hle_pt x)
        _ = ENNReal.ofReal (∫ x : ℝ, Real.exp (σ * x) * ((4 * (uVal n x) ^ 2 + 6 * uVal n x) * Real.exp (x / 2 - uVal n x))) :=
          (ofReal_integral_eq_lintegral_ofReal hint_dom (Eventually.of_forall fun x => by
            unfold uVal; positivity)).symm
        _ = ENNReal.ofReal ((1 / 2 : ℝ) * a ^ (-w) * (4 * Real.Gamma (w + 2) + 6 * Real.Gamma (w + 1))) := by
          rw [hint_val]
        _ = _ := by simp only [a, w]; ring_nf
    refine ne_of_lt ((ENNReal.tsum_le_tsum hbd_n).trans_lt ?_)
    have hsumm : Summable (fun n : ℕ =>
        (1 / 2 : ℝ) * (Real.pi * ((n : ℝ) + 1) ^ 2) ^ (-(σ + 1 / 2) / 2) *
          (4 * Real.Gamma ((σ + 1 / 2) / 2 + 2) + 6 * Real.Gamma ((σ + 1 / 2) / 2 + 1))) := by
      have hp : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ (σ + 1 / 2)) := by
        have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (σ + 1 / 2)) :=
          Real.summable_one_div_nat_rpow.mpr (by linarith)
        exact ((summable_nat_add_iff 1).mpr h1).congr fun n => by simp [Nat.cast_add, Nat.cast_one]
      have hEq : (fun n : ℕ => (1 / 2 : ℝ) * (Real.pi * ((n : ℝ) + 1) ^ 2) ^ (-(σ + 1 / 2) / 2) *
          (4 * Real.Gamma ((σ + 1 / 2) / 2 + 2) + 6 * Real.Gamma ((σ + 1 / 2) / 2 + 1))) =
          (fun n : ℕ => ((1 / 2 : ℝ) * Real.pi ^ (-(σ + 1 / 2) / 2) *
            (4 * Real.Gamma ((σ + 1 / 2) / 2 + 2) + 6 * Real.Gamma ((σ + 1 / 2) / 2 + 1))) *
            ((1 : ℝ) / ((n : ℝ) + 1) ^ (σ + 1 / 2))) := by
        funext n
        rw [Real.mul_rpow Real.pi_pos.le (by positivity)]
        have h2 : (((n : ℝ) + 1) ^ 2) ^ (-(σ + 1 / 2) / 2) = (1 : ℝ) / ((n : ℝ) + 1) ^ (σ + 1 / 2) := by
          rw [show (1 : ℝ) / ((n : ℝ) + 1) ^ (σ + 1 / 2) = (((n : ℝ) + 1) ^ (σ + 1 / 2))⁻¹ from one_div _,
            ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
        rw [h2]; ring
      rw [hEq]
      exact hp.mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
      have hG1 : 0 < Real.Gamma ((σ + 1 / 2) / 2 + 2) := Real.Gamma_pos_of_pos (by linarith)
      have hG2 : 0 < Real.Gamma ((σ + 1 / 2) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
      positivity) hsumm]
    exact ENNReal.ofReal_lt_top
  rw [htsum_eq]
  simp_rw [integral_phiTerm_eq hs]
  rw [tsum_mul_left, completedZeta_eq_tsum_of_one_lt_re hs1]
  have hshift : (∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (s + 1 / 2)) =
      ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (s + 1 / 2) := by
    have h0 : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ (s + 1 / 2) = 0 := by
      rw [Nat.cast_zero, Complex.zero_cpow hs_ne0, div_zero]
    have hsumm : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (s + 1 / 2)) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (s + 1 / 2).re)
        (Real.summable_one_div_nat_rpow.mpr hs1) fun n => ?_
      by_cases hn : n = 0
      · subst hn
        rw [Nat.cast_zero, Complex.zero_cpow hs_ne0, div_zero, norm_zero]
        positivity
      · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    rw [hsumm.tsum_eq_zero_add, h0, zero_add]
    congr 1; funext n; push_cast; rfl
  rw [hshift]
  ring

lemma Ffn_phi_eq_completedZeta {s : ℂ} (hs1 : s ≠ -1 / 2) (hs2 : s ≠ 1 / 2) :
    Ffn phi s = (1 / 2 : ℂ) * (s + 1 / 2) * (s - 1 / 2) * completedRiemannZeta (s + 1 / 2) := by
  let U : Set ℂ := {(-1 / 2 : ℂ), (1 / 2 : ℂ)}ᶜ
  have hU_open : IsOpen U := (Set.finite_singleton _ |>.insert _).isClosed.isOpen_compl
  have hU_conn : IsPreconnected U := by
    have hcount : ({(-1 / 2 : ℂ), (1 / 2 : ℂ)} : Set ℂ).Countable :=
      (Set.countable_singleton _).insert _
    exact (hcount.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  let rhs : ℂ → ℂ := fun w => (1 / 2 : ℂ) * (w + 1 / 2) * (w - 1 / 2) * completedRiemannZeta (w + 1 / 2)
  have hF_an : AnalyticOnNhd ℂ (Ffn phi) U :=
    phi_nice.analyticOnNhd_F.mono (Set.subset_univ U)
  have hrhs_an : AnalyticOnNhd ℂ rhs U := by
    have hdiff : DifferentiableOn ℂ rhs U := by
      intro w hw
      have hw1 : w + 1 / 2 ≠ 0 := by
        intro h; apply hw; exact Set.mem_insert_iff.mpr (Or.inl (by linear_combination h))
      have hw2 : w + 1 / 2 ≠ 1 := by
        intro h; apply hw; exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (by linear_combination h)))
      have hd : DifferentiableAt ℂ (fun z => completedRiemannZeta (z + 1 / 2)) w :=
        (differentiableAt_completedZeta hw1 hw2).comp w ((differentiableAt_id).add (differentiableAt_const _))
      have hpoly : DifferentiableAt ℂ (fun z : ℂ => (1 / 2 : ℂ) * (z + 1 / 2) * (z - 1 / 2)) w :=
        ((differentiableAt_const _).mul ((differentiableAt_id).add (differentiableAt_const _))).mul
          ((differentiableAt_id).sub (differentiableAt_const _))
      exact (hpoly.mul hd).differentiableWithinAt
    exact hdiff.analyticOnNhd hU_open
  have hmem2 : (2 : ℂ) ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor <;> (intro h; have := congrArg Complex.re h; norm_num at this)
  have hev : Ffn phi =ᶠ[𝓝 (2 : ℂ)] rhs := by
    have hopen : IsOpen {w : ℂ | 1 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {w : ℂ | 1 / 2 < w.re} := by norm_num
    filter_upwards [hopen.mem_nhds hmem] with w hw
    exact Ffn_phi_eq_completedZeta_of_half_lt_re hw
  have hmem_s : s ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hs1, hs2⟩
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an hU_conn hmem2 hev hmem_s

lemma analyticAt_Gammaℝ_of_re_pos {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    AnalyticAt ℂ Complex.Gammaℝ w₀ := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG_diff : DifferentiableOn ℂ Complex.Gammaℝ {w : ℂ | 0 < w.re} := by
    intro w hw
    have hwpos : 0 < w.re := hw
    have hG : DifferentiableAt ℂ Complex.Gamma (w / 2) :=
      Complex.differentiableAt_Gamma _ (fun m => by
        intro h; have hre := congrArg Complex.re h
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        simp at hre; linarith)
    have hp : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) w :=
      DifferentiableAt.const_cpow ((differentiableAt_id.neg).div_const 2)
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    have hEq : Complex.Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) := by
      funext z; exact Complex.Gammaℝ_def z
    rw [hEq]
    exact (hp.mul (hG.comp w ((differentiableAt_id).div_const 2))).differentiableWithinAt
  exact (hG_diff.analyticOnNhd hopen) w₀ hw₀

lemma analyticOrderAt_Ffn_phi {g : ℝ} (hg : 0 < g) :
    analyticOrderAt (Ffn phi) (Complex.I * g) = analyticOrderAt riemannZeta (1 / 2 + Complex.I * g) ∧
    analyticOrderAt riemannZeta (1 / 2 + Complex.I * g) ≠ ⊤ := by
  let s₀ : ℂ := Complex.I * g
  have hs0_re : s₀.re = 0 := by simp [s₀]
  have hs1 : s₀ ≠ -1 / 2 := by intro h; have := congrArg Complex.re h; rw [hs0_re] at this; norm_num at this
  have hs2 : s₀ ≠ 1 / 2 := by intro h; have := congrArg Complex.re h; rw [hs0_re] at this; norm_num at this
  let q : ℂ → ℂ := fun s => (1 / 2 : ℂ) * (s + 1 / 2) * (s - 1 / 2) * Complex.Gammaℝ (s + 1 / 2)
  have hadd_an : AnalyticAt ℂ (fun s : ℂ => s + 1 / 2) s₀ :=
    analyticAt_id.add analyticAt_const
  have hq_an : AnalyticAt ℂ q s₀ := by
    have hopen : IsOpen {s : ℂ | 0 < (s + 1 / 2).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.add continuous_const))
    have hdiff : DifferentiableOn ℂ q {s : ℂ | 0 < (s + 1 / 2).re} := by
      intro s hs
      have hadd : DifferentiableAt ℂ (fun z : ℂ => z + 1 / 2) s :=
        differentiableAt_id.add (differentiableAt_const _)
      have hsub : DifferentiableAt ℂ (fun z : ℂ => z - 1 / 2) s :=
        differentiableAt_id.sub (differentiableAt_const _)
      have hGa : DifferentiableAt ℂ Complex.Gammaℝ (s + 1 / 2) :=
        (analyticAt_Gammaℝ_of_re_pos hs).differentiableAt
      exact ((((differentiableAt_const _).mul hadd).mul hsub).mul (hGa.comp s hadd)).differentiableWithinAt
    exact (hdiff.analyticOnNhd hopen) s₀ (by simp [hs0_re])
  have hq_ne : q s₀ ≠ 0 := by
    unfold q
    have h1 : (1 / 2 : ℂ) ≠ 0 := by norm_num
    have h2 : s₀ + 1 / 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hs0_re] at this
    have h3 : s₀ - 1 / 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hs0_re] at this
    have h4 : Complex.Gammaℝ (s₀ + 1 / 2) ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp [hs0_re]))
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  have hzeta_an : AnalyticAt ℂ (fun s => riemannZeta (s + 1 / 2)) s₀ := by
    have hopen : IsOpen {s : ℂ | s + 1 / 2 ≠ 1} :=
      isOpen_ne.preimage (continuous_id.add continuous_const)
    have hdiff : DifferentiableOn ℂ (fun s => riemannZeta (s + 1 / 2)) {s : ℂ | s + 1 / 2 ≠ 1} := fun s hs =>
      ((analyticOn_riemannZeta _ hs).differentiableAt.comp s
        (differentiableAt_id.add (differentiableAt_const _))).differentiableWithinAt
    exact (hdiff.analyticOnNhd hopen) s₀ (by intro h; have := congrArg Complex.re h; simp [hs0_re] at this)
  have hev : Ffn phi =ᶠ[𝓝 s₀] (fun s => q s * riemannZeta (s + 1 / 2)) := by
    have hcont_re : Continuous (fun s : ℂ => (s + 1 / 2).re) :=
      Complex.continuous_re.comp (continuous_id.add continuous_const)
    have hU : IsOpen {s : ℂ | s ≠ -1 / 2 ∧ s ≠ 1 / 2 ∧ 0 < (s + 1 / 2).re} :=
      (isOpen_ne (x := (-1 / 2 : ℂ))).inter
        ((isOpen_ne (x := (1 / 2 : ℂ))).inter (isOpen_lt (continuous_const (y := (0 : ℝ))) hcont_re))
    have hm : s₀ ∈ {s : ℂ | s ≠ -1 / 2 ∧ s ≠ 1 / 2 ∧ 0 < (s + 1 / 2).re} := ⟨hs1, hs2, by simp [hs0_re]⟩
    filter_upwards [hU.mem_nhds hm] with s ⟨h1, h2, h3⟩
    rw [Ffn_phi_eq_completedZeta h1 h2]
    have hs0 : s + 1 / 2 ≠ 0 := by intro h; rw [h] at h3; simp at h3
    have hGne : Complex.Gammaℝ (s + 1 / 2) ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp at h3 ⊢; linarith))
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    rw [riemannZeta_def_of_ne_zero hs0]
    unfold q
    rw [mul_assoc ((1 / 2 : ℂ) * (s + 1 / 2) * (s - 1 / 2)), mul_div_cancel₀ _ hGne]
  have hord_eq : analyticOrderAt (Ffn phi) s₀ = analyticOrderAt (fun s => riemannZeta (s + 1 / 2)) s₀ := by
    rw [analyticOrderAt_congr hev, analyticOrderAt_fun_mul hq_an hzeta_an,
      hq_an.analyticOrderAt_eq_zero.mpr hq_ne, zero_add]
  have hshift : analyticOrderAt (fun s => riemannZeta (s + 1 / 2)) s₀ =
      analyticOrderAt riemannZeta (1 / 2 + s₀) := by
    have hd1 : deriv (fun s : ℂ => s + 1 / 2) s₀ ≠ 0 := by
      have : HasDerivAt (fun s : ℂ => s + 1 / 2) (1 + 0) s₀ :=
        (hasDerivAt_id s₀).add (hasDerivAt_const s₀ (1 / 2 : ℂ))
      rw [this.deriv, add_zero]
      exact one_ne_zero
    have hcomp : analyticOrderAt (riemannZeta ∘ fun s : ℂ => s + 1 / 2) s₀ =
        analyticOrderAt riemannZeta (s₀ + 1 / 2) :=
      analyticOrderAt_comp_of_deriv_ne_zero hadd_an hd1
    rw [add_comm (1 / 2 : ℂ) s₀]
    exact hcomp
  have hne_top : analyticOrderAt riemannZeta (1 / 2 + s₀) ≠ ⊤ := by
    have hU_conn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
      ((Set.countable_singleton (1 : ℂ)).isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
    have hne1 : (1 / 2 + s₀ : ℂ) ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hs0_re] at this
    have h2ne1 : (2 : ℂ) ≠ 1 := by norm_num
    have h2ne0 : riemannZeta 2 ≠ 0 := by
      rw [riemannZeta_two]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      exact div_ne_zero (pow_ne_zero 2 hpi) (by norm_num)
    have hord2 : analyticOrderAt riemannZeta 2 ≠ ⊤ := by
      rw [(analyticOn_riemannZeta 2 h2ne1).analyticOrderAt_eq_zero.mpr h2ne0]
      exact ENat.zero_ne_top
    exact analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected hU_conn h2ne1 hne1 hord2
  exact ⟨hord_eq.trans hshift, hne_top⟩


end Bk01Proof
