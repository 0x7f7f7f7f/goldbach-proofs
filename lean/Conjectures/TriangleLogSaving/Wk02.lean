import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit

-- 零点计数来自 Xiangmou Qu 的 Conjectures.Goldbach.ZetaZeroCountExplicit。
-- 以下有限截断估计节选并改编自 saundersashley201 的 Conjectures.TriangleLogSaving.Pc01。
-- 原始提交 b4bfe66d74，沿用本仓 Apache 2.0 许可。更换命名空间，保留步进与端点界的依赖。
noncomputable section

namespace WK02Moments

open MeasureTheory Set Finset Complex Real
open scoped ComplexConjugate

private def rho (y : ℝ) : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I

private def mult (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta (rho y)

private def full (I : Set ℝ) (Γ : Finset ℝ) : Prop :=
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y

private lemma rho_re (y : ℝ) : (rho y).re = 1 / 2 := by simp [rho]
private lemma rho_im (y : ℝ) : (rho y).im = y := by simp [rho]

private lemma zeta_analytic_rho (y : ℝ) : AnalyticAt ℂ riemannZeta (rho y) := by
  apply analyticOn_riemannZeta
  intro he
  have h := congrArg Complex.re he
  rw [rho_re, Complex.one_re] at h
  norm_num at h

private lemma zeta_eq_zero_of_mult_pos {y : ℝ} (h : 0 < mult y) : riemannZeta (rho y) = 0 := by
  by_contra hne
  have h0 : analyticOrderAt riemannZeta (rho y) = 0 :=
    (zeta_analytic_rho y).analyticOrderAt_eq_zero.mpr hne
  have hm : mult y = 0 := by simp [mult, analyticOrderNatAt, h0]
  omega

-- Step 1: Positivity of the pair-correlation quadratic form via integral on [0, 1]
private lemma cpow_conj_pos {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    conj ((u : ℂ) ^ s) = (u : ℂ) ^ (conj s) := by
  have harg : (u : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hu]
    exact ne_of_lt Real.pi_pos
  rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

private lemma int_cpow_one_add_I (d : ℝ) :
    (∫ u in (0 : ℝ)..(1 : ℝ), (u : ℂ) ^ ((1 : ℂ) + Complex.I * (d : ℂ))) =
      1 / ((2 : ℂ) + Complex.I * (d : ℂ)) := by
  have hre : (-1 : ℝ) < ((1 : ℂ) + Complex.I * (d : ℂ)).re := by simp
  rw [integral_cpow (Or.inl hre)]
  have hne : (1 : ℂ) + Complex.I * (d : ℂ) + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  have h1 : (1 : ℂ) + Complex.I * (d : ℂ) + 1 = (2 : ℂ) + Complex.I * (d : ℂ) := by ring
  rw [Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero, Complex.zero_cpow hne, sub_zero, h1]

private lemma re_inv_two_add_I_mul_two_cos (d L : ℝ) :
    ((1 / ((2 : ℂ) + Complex.I * (d : ℂ))) *
      (Complex.exp (Complex.I * (d : ℂ) * (L : ℂ)) +
       Complex.exp (Complex.I * (d : ℂ) * ((-L : ℝ) : ℂ)))).re =
      (4 / (4 + d ^ 2)) * Real.cos (d * L) := by
  have hexp :
      Complex.exp (Complex.I * (d : ℂ) * (L : ℂ)) +
      Complex.exp (Complex.I * (d : ℂ) * ((-L : ℝ) : ℂ)) = ((2 * Real.cos (d * L) : ℝ) : ℂ) := by
    have h1 : Complex.I * (d : ℂ) * (L : ℂ) = ((d * L : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : Complex.I * (d : ℂ) * ((-L : ℝ) : ℂ) = ((-(d * L) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hden : (2 : ℂ) + Complex.I * (d : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  have hinv : (1 / ((2 : ℂ) + Complex.I * (d : ℂ))).re = 2 / (4 + d ^ 2) := by
    rw [one_div, Complex.inv_re]
    simp [Complex.normSq_apply]
    ring
  rw [hinv]
  ring

private lemma intervalIntegrable_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun u => ∑ i ∈ insert x s, f i u) = fun u => f x u + ∑ i ∈ s, f i u := by
      funext u; exact Finset.sum_insert hx
    rw [hfun]
    exact h1.add h2

private lemma intervalIntegral_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b :=
      intervalIntegrable_finset_sum_aux s f h2
    have hfun : (fun u => ∑ i ∈ insert x s, f i u) = fun u => f x u + ∑ i ∈ s, f i u := by
      funext u; exact Finset.sum_insert hx
    rw [hfun, intervalIntegral.integral_add h1 hsum, ih h2, Finset.sum_insert hx]

private def modeAtom (a : ℝ → ℝ) (s y u : ℝ) : ℂ :=
  (a y : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (s : ℂ)) *
    (u : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (y : ℂ))

private lemma modeAtom_cont (a : ℝ → ℝ) (s y : ℝ) : Continuous (modeAtom a s y) :=
  continuous_const.mul (Complex.continuous_ofReal_cpow_const (by simp))

private lemma pair_atom_int (a : ℝ → ℝ) (s y z : ℝ) :
    (∫ u in (0 : ℝ)..(1 : ℝ), modeAtom a s y u * conj (modeAtom a s z u)) =
      (a y : ℂ) * (a z : ℂ) * Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * (s : ℂ)) *
        (1 / ((2 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ))) := by
  let c : ℂ := (a y : ℂ) * (a z : ℂ) * Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * (s : ℂ))
  have hcongr : EqOn
      (fun u : ℝ => modeAtom a s y u * conj (modeAtom a s z u))
      (fun u : ℝ => c * (u : ℂ) ^ ((1 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ)))
      (Set.Ioc 0 1) := by
    intro u hu
    dsimp only [modeAtom]
    have hupos : 0 < u := hu.1
    have hune : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hupos.ne'
    rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, cpow_conj_pos hupos.le]
    have hcexp : conj (Complex.I * (z : ℂ) * (s : ℂ)) = -(Complex.I * (z : ℂ) * (s : ℂ)) := by
      simp [map_mul]
    have hcp : conj ((1 / 2 : ℂ) + Complex.I * (z : ℂ)) = (1 / 2 : ℂ) - Complex.I * (z : ℂ) := by
      simp [map_add, map_mul, map_ofNat, sub_eq_add_neg]
    rw [hcexp, hcp]
    calc
      ((a y : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (s : ℂ)) *
          (u : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (y : ℂ))) *
        ((a z : ℂ) * Complex.exp (-(Complex.I * (z : ℂ) * (s : ℂ))) *
          (u : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (z : ℂ)))
        = (a y : ℂ) * (a z : ℂ) *
            (Complex.exp (Complex.I * (y : ℂ) * (s : ℂ)) *
              Complex.exp (-(Complex.I * (z : ℂ) * (s : ℂ)))) *
            ((u : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) *
              (u : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (z : ℂ))) := by ring
      _ = c * (u : ℂ) ^ ((1 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.cpow_add _ _ hune]
            dsimp only [c]
            congr 2
            · push_cast; ring
            · push_cast; ring
  rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, int_cpow_one_add_I]

private lemma pair_form_nonneg (S : Finset ℝ) (a : ℝ → ℝ) (L : ℝ) :
    0 ≤ ∑ y ∈ S, ∑ z ∈ S, a y * a z * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L) := by
  let g : ℝ → ℝ → ℂ := fun s u => ∑ y ∈ S, modeAtom a s y u
  have hg_cont : ∀ s : ℝ, Continuous (g s) := fun s =>
    continuous_finsetSum S fun y _ => modeAtom_cont a s y
  have hnorm_int : ∀ s : ℝ, IntervalIntegrable (fun u : ℝ => ‖g s u‖ ^ 2) volume 0 1 := fun s =>
    ((hg_cont s).norm.pow 2).intervalIntegrable 0 1
  have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..(1 : ℝ), (‖g L u‖ ^ 2 + ‖g (-L) u‖ ^ 2) :=
    intervalIntegral.integral_nonneg zero_le_one (fun u _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsingle : ∀ s : ℝ,
      ((∫ u in (0 : ℝ)..(1 : ℝ), ‖g s u‖ ^ 2 : ℝ) : ℂ) =
        ∑ y ∈ S, ∑ z ∈ S,
          (a y : ℂ) * (a z : ℂ) * Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * (s : ℂ)) *
            (1 / ((2 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ))) := by
    intro s
    have hpt : ∀ u : ℝ, ((‖g s u‖ ^ 2 : ℝ) : ℂ) =
        ∑ y ∈ S, ∑ z ∈ S, modeAtom a s y u * conj (modeAtom a s z u) := by
      intro u
      push_cast
      rw [← Complex.mul_conj']
      dsimp only [g]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
    have hcast : ((∫ u in (0 : ℝ)..(1 : ℝ), ‖g s u‖ ^ 2 : ℝ) : ℂ) =
        ∫ u in (0 : ℝ)..(1 : ℝ), ((‖g s u‖ ^ 2 : ℝ) : ℂ) :=
      (intervalIntegral.integral_ofReal).symm
    rw [hcast]
    simp_rw [hpt]
    have hint_term : ∀ y ∈ S, ∀ z ∈ S,
        IntervalIntegrable (fun u : ℝ => modeAtom a s y u * conj (modeAtom a s z u)) volume 0 1 :=
      fun y _ z _ =>
        ((modeAtom_cont a s y).mul (Complex.continuous_conj.comp (modeAtom_cont a s z))).intervalIntegrable 0 1
    rw [intervalIntegral_finset_sum_aux S
      (fun y u => ∑ z ∈ S, modeAtom a s y u * conj (modeAtom a s z u))
      (fun y hy => intervalIntegrable_finset_sum_aux S (fun z u => modeAtom a s y u * conj (modeAtom a s z u))
        (fun z hz => hint_term y hy z hz))]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [intervalIntegral_finset_sum_aux S (fun z u => modeAtom a s y u * conj (modeAtom a s z u))
      (fun z hz => hint_term y hy z hz)]
    refine Finset.sum_congr rfl fun z _ => pair_atom_int a s y z
  have hsum_eq : (∫ u in (0 : ℝ)..(1 : ℝ), (‖g L u‖ ^ 2 + ‖g (-L) u‖ ^ 2)) =
      ∑ y ∈ S, ∑ z ∈ S, a y * a z * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L) := by
    rw [intervalIntegral.integral_add (hnorm_int L) (hnorm_int (-L))]
    have hre_eq : (∫ u in (0 : ℝ)..(1 : ℝ), ‖g L u‖ ^ 2) +
        (∫ u in (0 : ℝ)..(1 : ℝ), ‖g (-L) u‖ ^ 2) =
        (((∫ u in (0 : ℝ)..(1 : ℝ), ‖g L u‖ ^ 2 : ℝ) : ℂ) +
         ((∫ u in (0 : ℝ)..(1 : ℝ), ‖g (-L) u‖ ^ 2 : ℝ) : ℂ)).re := by
      simp
    rw [hre_eq, hsingle L, hsingle (-L), ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hfac :
        (a y : ℂ) * (a z : ℂ) * Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * (L : ℂ)) *
          (1 / ((2 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ))) +
        (a y : ℂ) * (a z : ℂ) * Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * ((-L : ℝ) : ℂ)) *
          (1 / ((2 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ))) =
        ((a y * a z : ℝ) : ℂ) *
          ((1 / ((2 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * (L : ℂ)) +
             Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * ((-L : ℝ) : ℂ)))) := by
      push_cast; ring
    rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        re_inv_two_add_I_mul_two_cos]
    ring
  linarith

-- Step 2: Zero counts from ZetaZeroCountExplicit under RH
private lemma full_and_count_of_RH (hRH : RiemannHypothesis) {T : ℝ} (hT : 3 ≤ T) :
    ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ ∧
      |((∑ y ∈ Γ, mult y : ℕ) : ℝ) -
        ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤
        0.2 * Real.log T + 5 := by
  obtain ⟨Z, hZmem, hZcnt⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  have hre_half : ∀ s ∈ Z, s.re = 1 / 2 := by
    intro s hs
    have ⟨hre0, hre1, _, _, hzeta⟩ := (hZmem s).mp hs
    apply hRH s hzeta
    · rintro ⟨n, rfl⟩
      have : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      linarith
    · intro h1
      rw [h1, Complex.one_re] at hre1
      linarith
  let Zpos := Z.filter (fun s => 0 < analyticOrderNatAt riemannZeta s)
  let Γ := Zpos.image Complex.im
  have hfull : full (Set.Ioc 0 T) Γ := by
    intro y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      have ⟨hsZ, hspos⟩ := Finset.mem_filter.mp hs
      have ⟨_, _, him0, himT, _⟩ := (hZmem s).mp hsZ
      have hseq : rho s.im = s := by
        apply Complex.ext
        · rw [rho_re, hre_half s hsZ]
        · rw [rho_im]
      refine ⟨⟨him0, himT⟩, ?_⟩
      simpa [mult, hseq] using hspos
    · rintro ⟨⟨hy0, hyT⟩, hpos⟩
      have hz0 : riemannZeta (rho y) = 0 := zeta_eq_zero_of_mult_pos hpos
      have hmemZ : rho y ∈ Z := (hZmem (rho y)).mpr ⟨by rw [rho_re]; norm_num,
        by rw [rho_re]; norm_num, by rw [rho_im]; exact hy0, by rw [rho_im]; exact hyT, hz0⟩
      have hmemZpos : rho y ∈ Zpos := Finset.mem_filter.mpr ⟨hmemZ, hpos⟩
      exact Finset.mem_image.mpr ⟨rho y, hmemZpos, rho_im y⟩
  have hsum_eq : ∑ y ∈ Γ, mult y = ∑ s ∈ Z, analyticOrderNatAt riemannZeta s := by
    have hinj : Set.InjOn Complex.im (Zpos : Set ℂ) := by
      intro s1 hs1 s2 hs2 him
      have h1 := hre_half s1 (Finset.mem_filter.mp hs1).1
      have h2 := hre_half s2 (Finset.mem_filter.mp hs2).1
      exact Complex.ext (h1.trans h2.symm) him
    rw [Finset.sum_image hinj]
    have hcongr : ∑ s ∈ Zpos, mult s.im = ∑ s ∈ Zpos, analyticOrderNatAt riemannZeta s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hseq : rho s.im = s := Complex.ext (by rw [rho_re]; exact (hre_half s (Finset.mem_filter.mp hs).1).symm) (rho_im s.im)
      simp [mult, hseq]
    rw [hcongr]
    exact Finset.sum_filter_of_ne (fun s _ hne => Nat.pos_of_ne_zero hne)
  refine ⟨Γ, hfull, ?_⟩
  rw [hsum_eq]
  exact hZcnt

private lemma full_eq_of_full {I : Set ℝ} {Γ1 Γ2 : Finset ℝ}
    (h1 : full I Γ1) (h2 : full I Γ2) : Γ1 = Γ2 := by
  ext y
  rw [h1 y, h2 y]

private lemma log_ge_one_of_ge_three {u : ℝ} (hu : 3 ≤ u) : 1 ≤ Real.log u := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

private lemma total_mult_bound (hRH : RiemannHypothesis) {T : ℝ} (hT : 3 ≤ T)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 T) Γ) :
    ((∑ y ∈ Γ, mult y : ℕ) : ℝ) ≤ 6 * T * Real.log (T + 3) := by
  obtain ⟨Γ', hΓ', hcnt⟩ := full_and_count_of_RH hRH hT
  rw [full_eq_of_full hΓ hΓ']
  have h1 : ((∑ y ∈ Γ', mult y : ℕ) : ℝ) ≤
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8 +
      (0.2 * Real.log T + 5) := by
    linarith [(abs_le.mp hcnt).2]
  have h2pie : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
    have hpi := Real.pi_gt_three
    have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
    nlinarith
  have hlog1 : Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ Real.log (T + 3) := by
    apply Real.log_le_log (by positivity)
    calc
      T / (2 * Real.pi * Real.exp 1) ≤ T / 1 :=
        div_le_div_of_nonneg_left (by linarith) zero_lt_one h2pie
      _ = T := div_one T
      _ ≤ T + 3 := by linarith
  have hlogT : Real.log T ≤ Real.log (T + 3) := Real.log_le_log (by linarith) (by linarith)
  have hlog_ge1 : 1 ≤ Real.log (T + 3) := log_ge_one_of_ge_three (by linarith)
  have hTdiv : T / (2 * Real.pi) ≤ T := by
    have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc
      T / (2 * Real.pi) ≤ T / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one this
      _ = T := div_one T
  have hterm1 : (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
      T * Real.log (T + 3) := by
    calc
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))
        ≤ (T / (2 * Real.pi)) * Real.log (T + 3) :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ ≤ T * Real.log (T + 3) :=
          mul_le_mul_of_nonneg_right hTdiv (by linarith)
  nlinarith

private lemma bin_mult_bound (hRH : RiemannHypothesis) {U : ℝ} (hU : 3 ≤ U)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 U) Γ) (k : ℕ) (hk : (k : ℝ) ≤ U) :
    ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤ 24 * Real.log (U + 4) := by
  have hlogU_ge1 : 1 ≤ Real.log (U + 4) := log_ge_one_of_ge_three (by linarith)
  by_cases hk4 : k ≤ 3
  · obtain ⟨Γ4, hΓ4, hcnt4⟩ := full_and_count_of_RH hRH (T := 4) (by norm_num)
    have hsub : Γ.filter (fun y => ⌊y⌋₊ = k) ⊆ Γ4 := by
      intro y hy
      have ⟨hyΓ, hfl⟩ := Finset.mem_filter.mp hy
      have ⟨⟨hy0, _⟩, hmpos⟩ := (hΓ y).mp hyΓ
      have hlt : y < (k : ℝ) + 1 := by
        rw [← hfl]
        exact Nat.lt_floor_add_one y
      have hle4 : y ≤ 4 := by
        have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk4
        linarith
      exact (hΓ4 y).mpr ⟨⟨hy0, hle4⟩, hmpos⟩
    have hle_sum : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
        ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum_of_subset hsub
    have h4upper : ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) ≤ 24 := by
      have h1 : ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) ≤
          (4 / (2 * Real.pi)) * Real.log (4 / (2 * Real.pi * Real.exp 1)) + 7 / 8 +
          (0.2 * Real.log 4 + 5) := by linarith [(abs_le.mp hcnt4).2]
      have hneg : Real.log (4 / (2 * Real.pi * Real.exp 1)) ≤ 0 := by
        apply Real.log_nonpos (by positivity)
        rw [div_le_one (by positivity)]
        have hpi := Real.pi_gt_three
        have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
        nlinarith
      have hlog4 : Real.log 4 ≤ 4 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
      have hterm0 : (4 / (2 * Real.pi)) * Real.log (4 / (2 * Real.pi * Real.exp 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      linarith
    nlinarith
  · have hk4' : 4 ≤ k := by omega
    have ha3 : (3 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4'
      linarith
    have hb3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    obtain ⟨Γa, hΓa, hcnta⟩ := full_and_count_of_RH hRH ha3
    obtain ⟨Γb, hΓb, hcntb⟩ := full_and_count_of_RH hRH hb3
    have hsub_ab : Γa ⊆ Γb := by
      intro y hy
      have ⟨⟨hy0, hya⟩, hmp⟩ := (hΓa y).mp hy
      exact (hΓb y).mpr ⟨⟨hy0, by linarith⟩, hmp⟩
    have hsub_sdiff : Γ.filter (fun y => ⌊y⌋₊ = k) ⊆ Γb \ Γa := by
      intro y hy
      have ⟨hyΓ, hfl⟩ := Finset.mem_filter.mp hy
      have ⟨⟨hy0, _⟩, hmp⟩ := (hΓ y).mp hyΓ
      have hge : (k : ℝ) ≤ y := by
        rw [← hfl]
        exact Nat.floor_le hy0.le
      have hlt : y < (k : ℝ) + 1 := by
        rw [← hfl]
        exact Nat.lt_floor_add_one y
      refine Finset.mem_sdiff.mpr ⟨(hΓb y).mpr ⟨⟨hy0, hlt.le⟩, hmp⟩, ?_⟩
      intro hmem
      have hya := ((hΓa y).mp hmem).1.2
      linarith
    have hsum_sdiff : (∑ y ∈ Γb \ Γa, mult y) + (∑ y ∈ Γa, mult y) = ∑ y ∈ Γb, mult y :=
      Finset.sum_sdiff hsub_ab
    have hle_diff : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
        ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) := by
      have hle1 : ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y ≤ ∑ y ∈ Γb \ Γa, mult y :=
        Finset.sum_le_sum_of_subset hsub_sdiff
      have h1r : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
          ((∑ y ∈ Γb \ Γa, mult y : ℕ) : ℝ) := by exact_mod_cast hle1
      have h2r : ((∑ y ∈ Γb \ Γa, mult y : ℕ) : ℝ) + ((∑ y ∈ Γa, mult y : ℕ) : ℝ) =
          ((∑ y ∈ Γb, mult y : ℕ) : ℝ) := by exact_mod_cast hsum_sdiff
      linarith
    let a : ℝ := (k : ℝ) - 1
    let b : ℝ := (k : ℝ) + 1
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hb_eq : b = a + 2 := by dsimp only [a, b]; ring
    have hcntb_u := (abs_le.mp hcntb).2
    have hcnta_l := (abs_le.mp hcnta).1
    have hmain_diff :
        (b / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) -
        (a / (2 * Real.pi)) * Real.log (a / (2 * Real.pi * Real.exp 1)) ≤
        Real.log b + 1 := by
      have hratio : Real.log (b / (2 * Real.pi * Real.exp 1)) -
          Real.log (a / (2 * Real.pi * Real.exp 1)) = Real.log (b / a) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1
        have hden : 2 * Real.pi * Real.exp 1 ≠ 0 := by positivity
        field_simp [hden]
      have hlog_ba : Real.log (b / a) ≤ 2 / a := by
        have hle := Real.log_le_sub_one_of_pos (show 0 < b / a by positivity)
        have hsub : b / a - 1 = 2 / a := by rw [hb_eq]; field_simp; ring
        linarith
      have hlog_b_le : Real.log (b / (2 * Real.pi * Real.exp 1)) ≤ Real.log b := by
        apply Real.log_le_log (by positivity)
        have h2pie : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
          have hpi := Real.pi_gt_three
          have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
          nlinarith
        calc
          b / (2 * Real.pi * Real.exp 1) ≤ b / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one h2pie
          _ = b := div_one b
      have hrew :
          (b / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) -
          (a / (2 * Real.pi)) * Real.log (a / (2 * Real.pi * Real.exp 1)) =
          (2 / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) +
          (a / (2 * Real.pi)) *
            (Real.log (b / (2 * Real.pi * Real.exp 1)) -
             Real.log (a / (2 * Real.pi * Real.exp 1))) := by
        rw [hb_eq]; ring
      rw [hrew, hratio]
      have hpi3 := Real.pi_gt_three
      have hterm1 : (2 / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) ≤
          Real.log b := by
        have hlb_pos : 0 ≤ Real.log b := Real.log_nonneg (by dsimp only [b]; linarith)
        have hc : 2 / (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        calc
          (2 / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1))
            ≤ (2 / (2 * Real.pi)) * Real.log b :=
              mul_le_mul_of_nonneg_left hlog_b_le (by positivity)
          _ ≤ 1 * Real.log b := mul_le_mul_of_nonneg_right hc hlb_pos
          _ = Real.log b := one_mul _
      have hterm2 : (a / (2 * Real.pi)) * Real.log (b / a) ≤ 1 := by
        calc
          (a / (2 * Real.pi)) * Real.log (b / a)
            ≤ (a / (2 * Real.pi)) * (2 / a) :=
              mul_le_mul_of_nonneg_left hlog_ba (by positivity)
          _ = 1 / Real.pi := by field_simp [ha_pos.ne']
          _ ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
      linarith
    have hlog_ab : Real.log a ≤ Real.log b := Real.log_le_log ha_pos (by dsimp only [a, b]; linarith)
    have hlog_bU : Real.log b ≤ Real.log (U + 4) :=
      Real.log_le_log (by dsimp only [b]; linarith) (by dsimp only [b]; linarith)
    have hlog_aU : Real.log a ≤ Real.log (U + 4) := hlog_ab.trans hlog_bU
    have hdiff_final : ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) ≤
        24 * Real.log (U + 4) := by
      have hraw : ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) ≤
          (Real.log b + 1) + 0.2 * Real.log b + 0.2 * Real.log a + 10 := by
        dsimp only [a, b] at hmain_diff ⊢
        linarith
      nlinarith
    exact hle_diff.trans hdiff_final

-- Harmonic sums and sums of inverse squares
private lemma kernel_bin_le {y z : ℝ} {m : ℕ} (hdist : (m : ℝ) - 1 ≤ |y - z|) :
    4 / (4 + (y - z) ^ 2) ≤ 16 / (1 + (m : ℝ) ^ 2) := by
  have hden1 : (0 : ℝ) < 4 + (y - z) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < 1 + (m : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  by_cases hm : m ≤ 1
  · have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [sq_nonneg (y - z)]
  · have hm2 : 2 ≤ m := by omega
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hsq : ((m : ℝ) - 1) ^ 2 ≤ (y - z) ^ 2 := by
      rw [← sq_abs (y - z)]
      exact pow_le_pow_left₀ hm1 hdist 2
    nlinarith [sq_nonneg ((m : ℝ) - 4 / 3)]

private lemma harmonic_le_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      rw [Real.log_div hk_pos.ne' (by positivity)] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma inv_one_add_sq_sum_le (K : ℕ) :
    (∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (1 + (m : ℝ) ^ 2)) ≤ 3 / 2 := by
  cases K with
  | zero => simp; norm_num
  | succ n =>
    induction n with
    | zero =>
      simp
      norm_num
    | succ k ih =>
      have hstep : ∑ m ∈ Finset.Icc 1 (k + 2), (1 : ℝ) / (1 + (m : ℝ) ^ 2) ≤
          3 / 2 - 1 / ((k + 2 : ℕ) : ℝ) := by
        clear ih
        induction k with
        | zero =>
          have hset : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
          rw [hset]
          norm_num
        | succ r ihr =>
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hterm : (1 : ℝ) / (1 + ((r + 3 : ℕ) : ℝ) ^ 2) ≤
              1 / ((r + 2 : ℕ) : ℝ) - 1 / ((r + 3 : ℕ) : ℝ) := by
            have h1 : (1 : ℝ) / ((r + 2 : ℕ) : ℝ) - 1 / ((r + 3 : ℕ) : ℝ) =
                1 / (((r + 2 : ℕ) : ℝ) * ((r + 3 : ℕ) : ℝ)) := by
              push_cast; field_simp; ring
            rw [h1]
            apply div_le_div_of_nonneg_left zero_le_one (by positivity)
            push_cast
            nlinarith
          linarith
      have hpos : (0 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) := by positivity
      linarith

-- Step 4: Cross-term bound and single-endpoint upper bound
private lemma cross_sum_bound (hRH : RiemannHypothesis) {U t1 : ℝ}
    (hU : 3 ≤ U) (_ht1_pos : 0 < t1) (ht1_le : t1 ≤ U)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 U) Γ)
    {S1 S2 : Finset ℝ}
    (hS1 : ∀ y ∈ S1, y ∈ Γ ∧ y ≤ t1) (hS2 : ∀ z ∈ S2, z ∈ Γ ∧ t1 < z) :
    (∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
      65000 * (Real.log (U + 4)) ^ 3 := by
  let K : ℕ := ⌊U⌋₊ + 1
  let b0 : ℕ := ⌊t1⌋₊
  have hb0_lt : b0 < K := Nat.lt_succ_of_le (Nat.floor_mono ht1_le)
  let W : ℕ → ℝ := fun b => ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b), mult y : ℕ) : ℝ)
  have hW_bound : ∀ b < K, W b ≤ 24 * Real.log (U + 4) := by
    intro b hb
    have hble : b ≤ ⌊U⌋₊ := Nat.lt_succ_iff.mp hb
    have hbr : (b : ℝ) ≤ U := (Nat.cast_le.mpr hble).trans (Nat.floor_le (by linarith))
    exact bin_mult_bound hRH hU hΓ b hbr
  have hS1_sub : S1 ⊆ (Finset.range (b0 + 1)).biUnion (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)) := by
    intro y hy
    have ⟨hyΓ, hyle⟩ := hS1 y hy
    refine Finset.mem_biUnion.mpr ⟨⌊y⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hyle)),
      Finset.mem_filter.mpr ⟨hyΓ, rfl⟩⟩
  have hS2_sub : S2 ⊆ (Finset.Ico b0 K).biUnion (fun b => Γ.filter (fun z => ⌊z⌋₊ = b)) := by
    intro z hz
    have ⟨hzΓ, hzgt⟩ := hS2 z hz
    have hzle : z ≤ U := ((hΓ z).mp hzΓ).1.2
    refine Finset.mem_biUnion.mpr ⟨⌊z⌋₊,
      Finset.mem_Ico.mpr ⟨Nat.floor_mono hzgt.le, Nat.lt_succ_of_le (Nat.floor_mono hzle)⟩,
      Finset.mem_filter.mpr ⟨hzΓ, rfl⟩⟩
  have hdisj : ∀ (A : Finset ℕ),
      (A : Set ℕ).PairwiseDisjoint (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)) := by
    intro A b1 _ b2 _ hne
    refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
    exact (Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2
  have hstep1 :
      (∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
      ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
        W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
    calc
      ∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
        ≤ ∑ y ∈ (Finset.range (b0 + 1)).biUnion (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)),
            ∑ z ∈ (Finset.Ico b0 K).biUnion (fun b => Γ.filter (fun z => ⌊z⌋₊ = b)),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hS1_sub (fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by positivity)).trans ?_
          refine Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hS2_sub (fun _ _ _ => by positivity)
      _ = ∑ b1 ∈ Finset.range (b0 + 1), ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
            ∑ b2 ∈ Finset.Ico b0 K, ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          rw [Finset.sum_biUnion (hdisj _)]
          refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_biUnion (hdisj _)]
      _ = ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          refine Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
      _ ≤ ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun b1 hb1 => Finset.sum_le_sum fun b2 hb2 => ?_
          have hb1_le : b1 ≤ b0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb1)
          have hb2_ge : b0 ≤ b2 := (Finset.mem_Ico.mp hb2).1
          have hpair_le : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
              ∀ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) ≤
                ((mult y * mult z : ℕ) : ℝ) *
                  (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
            intro y hy z hz
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply kernel_bin_le
            have hy_lt : y < (b1 : ℝ) + 1 := by
              rw [← (Finset.mem_filter.mp hy).2]; exact Nat.lt_floor_add_one y
            have hz_pos : 0 < z := ((hΓ z).mp (Finset.mem_filter.mp hz).1).1.1
            have hz_ge : (b2 : ℝ) ≤ z := by
              rw [← (Finset.mem_filter.mp hz).2]; exact Nat.floor_le hz_pos.le
            have hdiff_nat : (b0 - b1) + (b2 - b0) = b2 - b1 := by omega
            have hdiff_cast : (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) = (b2 : ℝ) - (b1 : ℝ) := by
              rw [hdiff_nat, Nat.cast_sub (hb1_le.trans hb2_ge)]
            rw [hdiff_cast, abs_sub_comm]
            have h1 : (b2 : ℝ) - (b1 : ℝ) - 1 ≤ z - y := by linarith
            exact h1.trans (le_abs_self _)
          calc
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
              ≤ ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                  ((mult y * mult z : ℕ) : ℝ) *
                    (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) :=
                Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => hpair_le y hy z hz
            _ = W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
                let c : ℝ := 16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)
                change ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                    ((mult y * mult z : ℕ) : ℝ) * c = W b1 * W b2 * c
                have h1 : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
                    (∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2), ((mult y * mult z : ℕ) : ℝ) * c) =
                    (mult y : ℝ) * W b2 * c := by
                  intro y _
                  dsimp only [W]
                  push_cast
                  rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_mul]
                dsimp only [W]
                push_cast
                rfl
  have hlogU_ge1 : 1 ≤ Real.log (U + 4) := log_ge_one_of_ge_three (by linarith)
  have hW2 : ∀ b1 ∈ Finset.range (b0 + 1), ∀ b2 ∈ Finset.Ico b0 K,
      W b1 * W b2 ≤ (24 * Real.log (U + 4)) ^ 2 := by
    intro b1 hb1 b2 hb2
    have h1 := hW_bound b1 ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hb1)).trans_lt hb0_lt)
    have h2 := hW_bound b2 (Finset.mem_Ico.mp hb2).2
    have hW1_nn : 0 ≤ W b1 := by dsimp only [W]; positivity
    have hW2_nn : 0 ≤ W b2 := by dsimp only [W]; positivity
    rw [sq]
    exact mul_le_mul h1 h2 hW2_nn (by positivity)
  have hgrid :
      (∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
        (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) ≤
      112 * Real.log (U + 4) := by
    have hsub_pq :
        (∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) ≤
        ∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K,
          (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2) := by
      have h1 : ∀ b1 ∈ Finset.range (b0 + 1),
          (∑ b2 ∈ Finset.Ico b0 K,
            (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) ≤
          ∑ q ∈ Finset.range K, (16 : ℝ) / (1 + (((b0 - b1) + q : ℕ) : ℝ) ^ 2) := by
        intro b1 _
        let f : ℕ → ℝ := fun q => (16 : ℝ) / (1 + (((b0 - b1) + q : ℕ) : ℝ) ^ 2)
        have hbij : ∑ b2 ∈ Finset.Ico b0 K, f (b2 - b0) = ∑ q ∈ Finset.range (K - b0), f q := by
          refine Finset.sum_nbij (fun b2 => b2 - b0) ?_ ?_ ?_ ?_
          · intro b2 hb2
            have ⟨h1, h2⟩ := Finset.mem_Ico.mp hb2
            exact Finset.mem_range.mpr (by omega)
          · intro x hx y hy hxy
            dsimp only at hxy
            have hx1 := (Finset.mem_Ico.mp hx).1
            have hy1 := (Finset.mem_Ico.mp hy).1
            omega
          · intro q hq
            refine ⟨b0 + q, Finset.mem_Ico.mpr ⟨by omega, by
              have := Finset.mem_range.mp hq; omega⟩, by dsimp only; omega⟩
          · intro _ _; rfl
        change ∑ b2 ∈ Finset.Ico b0 K, f (b2 - b0) ≤ ∑ q ∈ Finset.range K, f q
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.sub_le K b0)) (fun _ _ _ => by dsimp only [f]; positivity)
      refine (Finset.sum_le_sum h1).trans ?_
      let g : ℕ → ℝ := fun p => ∑ q ∈ Finset.range K, (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2)
      have hbij2 : ∑ b1 ∈ Finset.range (b0 + 1), g (b0 - b1) =
          ∑ p ∈ Finset.range (b0 + 1), g p := by
        refine Finset.sum_nbij (fun b1 => b0 - b1) ?_ ?_ ?_ ?_
        · intro b1 hb1; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hb1; omega)
        · intro x hx y hy hxy
          dsimp only at hxy
          have hx1 := Finset.mem_range.mp hx
          have hy1 := Finset.mem_range.mp hy
          omega
        · intro p hp
          refine ⟨b0 - p, Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega),
            by dsimp only; have := Finset.mem_range.mp hp; omega⟩
        · intro _ _; rfl
      change ∑ b1 ∈ Finset.range (b0 + 1), g (b0 - b1) ≤ ∑ p ∈ Finset.range K, g p
      rw [hbij2]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hb0_lt) (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    have hdiag : (∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K,
        (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2)) ≤
        ∑ m ∈ Finset.range (2 * K), ((m + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + (m : ℝ) ^ 2)) := by
      have hfib : (∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K,
          (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2)) =
          ∑ m ∈ Finset.range (2 * K),
            ∑ pq ∈ (Finset.range K ×ˢ Finset.range K).filter (fun pq => pq.1 + pq.2 = m),
              (16 : ℝ) / (1 + (m : ℝ) ^ 2) := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun pq : ℕ × ℕ => pq.1 + pq.2)
          (t := Finset.range (2 * K))]
        · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun pq hpq => ?_
          rw [(Finset.mem_filter.mp hpq).2]
        · intro pq hpq
          have ⟨h1, h2⟩ := Finset.mem_product.mp hpq
          exact Finset.mem_range.mpr (by
            have := Finset.mem_range.mp h1
            have := Finset.mem_range.mp h2
            omega)
      rw [hfib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard : ((Finset.range K ×ˢ Finset.range K).filter
          (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).card ≤ m + 1 := by
        have hinj : Set.InjOn Prod.fst
            (((Finset.range K ×ˢ Finset.range K).filter (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)) : Set (ℕ × ℕ)) := by
          intro a ha b hb hfst
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Prod.ext hfst (by omega)
        have hsub : ((Finset.range K ×ˢ Finset.range K).filter
            (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).image Prod.fst ⊆ Finset.range (m + 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨pq, hpq, rfl⟩
          have heq := (Finset.mem_filter.mp hpq).2
          exact Finset.mem_range.mpr (by omega)
        calc
          ((Finset.range K ×ˢ Finset.range K).filter (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).card
            = (((Finset.range K ×ˢ Finset.range K).filter
                (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (m + 1)).card := Finset.card_le_card hsub
          _ = m + 1 := Finset.card_range (m + 1)
      exact_mod_cast hcard
    have h2K_pos : 1 ≤ 2 * K := by dsimp only [K]; omega
    have hsplit : (∑ m ∈ Finset.range (2 * K),
        ((m + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + (m : ℝ) ^ 2))) ≤
        16 + 32 * ∑ m ∈ Finset.Icc 1 (2 * K), (1 : ℝ) / (m : ℝ) := by
      have hrange : Finset.range (2 * K) = insert 0 (Finset.Ico 1 (2 * K)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      have h0 : ((0 + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + ((0 : ℕ) : ℝ) ^ 2)) = 16 := by norm_num
      rw [h0]
      have hrest : (∑ m ∈ Finset.Ico 1 (2 * K),
          ((m + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + (m : ℝ) ^ 2))) ≤
          32 * ∑ m ∈ Finset.Icc 1 (2 * K), (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]
        have hsubI : Finset.Ico 1 (2 * K) ⊆ Finset.Icc 1 (2 * K) := by
          intro m hm; simp only [Finset.mem_Ico, Finset.mem_Icc] at hm ⊢; omega
        refine (Finset.sum_le_sum fun m hm => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsubI fun _ _ _ => by positivity)
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        rw [← mul_div_assoc, mul_one_div, div_le_div_iff₀ (by positivity) hm_pos]
        push_cast
        nlinarith
      linarith
    have hlog2K : Real.log ((2 * K : ℕ) : ℝ) ≤ 2 * Real.log (U + 4) := by
      have hle : ((2 * K : ℕ) : ℝ) ≤ (U + 4) ^ 2 := by
        have hfl : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le (by linarith)
        dsimp only [K]
        push_cast
        nlinarith
      calc
        Real.log ((2 * K : ℕ) : ℝ) ≤ Real.log ((U + 4) ^ 2) :=
          Real.log_le_log (by exact_mod_cast h2K_pos) hle
        _ = 2 * Real.log (U + 4) := by rw [Real.log_pow]; norm_num
    have hharm := harmonic_le_log (2 * K) h2K_pos
    calc
      ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)
        ≤ 16 + 32 * (1 + Real.log ((2 * K : ℕ) : ℝ)) := by linarith [hsub_pq, hdiag, hsplit, hharm]
      _ ≤ 112 * Real.log (U + 4) := by linarith
  calc
    ∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
      ≤ ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := hstep1
    _ ≤ ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          (24 * Real.log (U + 4)) ^ 2 *
            (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun b1 hb1 => Finset.sum_le_sum fun b2 hb2 =>
          mul_le_mul_of_nonneg_right (hW2 b1 hb1 b2 hb2) (by positivity)
    _ = (24 * Real.log (U + 4)) ^ 2 *
          (∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ (24 * Real.log (U + 4)) ^ 2 * (112 * Real.log (U + 4)) :=
        mul_le_mul_of_nonneg_left hgrid (by positivity)
    _ ≤ 65000 * (Real.log (U + 4)) ^ 3 := by nlinarith

private lemma F_step_bound (hRH : RiemannHypothesis) {x U t1 t2 : ℝ}
    (hU : 3 ≤ U) (ht1_pos : 0 < t1) (ht12 : t1 ≤ t2) (ht2_le : t2 ≤ U)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 U) Γ) :
    let F : ℝ → ℝ := fun t =>
      let S := Γ.filter (fun y => y ≤ t)
      ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) *
        (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
    F t1 ≤ F t2 + 130000 * (Real.log (U + 4)) ^ 3 := by
  intro F
  let S1 := Γ.filter (fun y => y ≤ t1)
  let S2 := Γ.filter (fun y => t1 < y ∧ y ≤ t2)
  let St := Γ.filter (fun y => y ≤ t2)
  have hdisj : Disjoint S1 S2 := by
    refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2.1
    linarith
  have hunion : St = S1 ∪ S2 := by
    ext y
    simp only [St, S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hy, hle⟩
      by_cases h1 : y ≤ t1
      · exact Or.inl ⟨hy, h1⟩
      · exact Or.inr ⟨hy, lt_of_not_ge h1, hle⟩
    · rintro (⟨hy, h1⟩ | ⟨hy, _, h2⟩)
      · exact ⟨hy, h1.trans ht12⟩
      · exact ⟨hy, h2⟩
  let K : ℝ → ℝ → ℝ := fun y z =>
    ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
  have hK_symm : ∀ y z, K z y = K y z := by
    intro y z
    dsimp only [K]
    have h1 : (z - y) ^ 2 = (y - z) ^ 2 := by ring
    have h2 : Real.cos ((z - y) * Real.log x) = Real.cos ((y - z) * Real.log x) := by
      rw [show (z - y) * Real.log x = -((y - z) * Real.log x) by ring, Real.cos_neg]
    rw [h1, h2]
    push_cast
    ring
  have hdecomp : F t2 = F t1 + (∑ y ∈ S2, ∑ z ∈ S2, K y z) +
      2 * (∑ y ∈ S1, ∑ z ∈ S2, K y z) := by
    change ∑ y ∈ St, ∑ z ∈ St, K y z =
      (∑ y ∈ S1, ∑ z ∈ S1, K y z) + (∑ y ∈ S2, ∑ z ∈ S2, K y z) +
      2 * (∑ y ∈ S1, ∑ z ∈ S2, K y z)
    rw [hunion, Finset.sum_union hdisj]
    simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    have hcross_eq : (∑ y ∈ S2, ∑ z ∈ S1, K y z) = ∑ y ∈ S1, ∑ z ∈ S2, K y z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => hK_symm y z
    rw [hcross_eq]
    ring
  have hS2_nn : 0 ≤ ∑ y ∈ S2, ∑ z ∈ S2, K y z := by
    have h := pair_form_nonneg S2 (fun y => (mult y : ℝ)) (Real.log x)
    convert h using 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    dsimp only [K]
    push_cast
    ring
  have hcross_abs : |∑ y ∈ S1, ∑ z ∈ S2, K y z| ≤ 65000 * (Real.log (U + 4)) ^ 3 := by
    calc
      |∑ y ∈ S1, ∑ z ∈ S2, K y z|
        ≤ ∑ y ∈ S1, |∑ z ∈ S2, K y z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S1, ∑ z ∈ S2, |K y z| :=
          Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
          dsimp only [K]
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * |Real.cos ((y - z) * Real.log x)|
              ≤ ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
            _ = ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := mul_one _
      _ ≤ 65000 * (Real.log (U + 4)) ^ 3 :=
          cross_sum_bound hRH hU ht1_pos (ht12.trans ht2_le) hΓ
            (fun y hy => Finset.mem_filter.mp hy)
            (fun z hz => ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.1⟩)
  have hlow := (abs_le.mp hcross_abs).1
  linarith

private lemma F_top_bound (hRH : RiemannHypothesis) {x T : ℝ} (hT : 3 ≤ T)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 T) Γ) :
    (∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) *
      (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) / T ≤
      10000 * (Real.log (T + 4)) ^ 2 := by
  let K : ℕ := ⌊T⌋₊ + 1
  let W : ℕ → ℝ := fun b => ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b), mult y : ℕ) : ℝ)
  have hW_bound : ∀ b < K, W b ≤ 24 * Real.log (T + 4) := by
    intro b hb
    have hble : b ≤ ⌊T⌋₊ := Nat.lt_succ_iff.mp hb
    exact bin_mult_bound hRH hT hΓ b ((Nat.cast_le.mpr hble).trans (Nat.floor_le (by linarith)))
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
      (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)) := by
    intro b1 _ b2 _ hne
    refine Finset.disjoint_left.mpr fun y h1 h2 => hne ?_
    exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
  have hpart : Γ = (Finset.range K).biUnion (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)) := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hy
      have hyle := ((hΓ y).mp hy).1.2
      exact ⟨⌊y⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hyle), hy, rfl⟩
    · rintro ⟨_, _, hy, _⟩; exact hy
  have hrow_sum : ∀ b1 ∈ Finset.range K,
      (∑ b2 ∈ Finset.range K, (16 : ℝ) / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) ≤
      64 := by
    intro b1 _
    let f : ℕ → ℝ := fun m => (16 : ℝ) / (1 + (m : ℝ) ^ 2)
    have hsplit : Finset.range K =
        (Finset.range K).filter (fun b2 => b2 = b1) ∪
        ((Finset.range K).filter (fun b2 => b1 < b2) ∪
         (Finset.range K).filter (fun b2 => b2 < b1)) := by
      ext b2; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    have hd1 : Disjoint ((Finset.range K).filter (fun b2 => b2 = b1))
        ((Finset.range K).filter (fun b2 => b1 < b2) ∪
         (Finset.range K).filter (fun b2 => b2 < b1)) := by
      refine Finset.disjoint_left.mpr fun b2 h1 h2 => ?_
      simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint ((Finset.range K).filter (fun b2 => b1 < b2))
        ((Finset.range K).filter (fun b2 => b2 < b1)) := by
      refine Finset.disjoint_left.mpr fun b2 h1 h2 => ?_
      simp only [Finset.mem_filter] at h1 h2; omega
    have heq0 : (∑ b2 ∈ (Finset.range K).filter (fun b2 => b2 = b1),
        f (if b1 ≤ b2 then b2 - b1 else b1 - b2)) ≤ 16 := by
      have hsub : (Finset.range K).filter (fun b2 => b2 = b1) ⊆ {b1} := by
        intro b2 hb2; simp [(Finset.mem_filter.mp hb2).2]
      calc
        ∑ b2 ∈ (Finset.range K).filter (fun b2 => b2 = b1), f (if b1 ≤ b2 then b2 - b1 else b1 - b2)
          ≤ ∑ b2 ∈ ({b1} : Finset ℕ), f (if b1 ≤ b2 then b2 - b1 else b1 - b2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp only [f]; positivity
        _ = 16 := by simp [f]
    have hgt : (∑ b2 ∈ (Finset.range K).filter (fun b2 => b1 < b2),
        f (if b1 ≤ b2 then b2 - b1 else b1 - b2)) ≤ 24 := by
      have h1 : (∑ b2 ∈ (Finset.range K).filter (fun b2 => b1 < b2),
          f (if b1 ≤ b2 then b2 - b1 else b1 - b2)) =
          ∑ b2 ∈ (Finset.range K).filter (fun b2 => b1 < b2), f (b2 - b1) :=
        Finset.sum_congr rfl fun b2 hb2 => by
          have := (Finset.mem_filter.mp hb2).2
          rw [ite_eq_left (le_of_lt this)]
      rw [h1]
      have hinj : Set.InjOn (fun b2 => b2 - b1)
          (((Finset.range K).filter (fun b2 => b1 < b2)) : Set ℕ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        omega
      rw [← Finset.sum_image hinj]
      have hsub : ((Finset.range K).filter (fun b2 => b1 < b2)).image (fun b2 => b2 - b1) ⊆
          Finset.Icc 1 K := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨b2, hb2, rfl⟩
        have ⟨h2, h3⟩ := Finset.mem_filter.mp hb2
        have := Finset.mem_range.mp h2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc
        ∑ m ∈ ((Finset.range K).filter (fun b2 => b1 < b2)).image (fun b2 => b2 - b1), f m
          ≤ ∑ m ∈ Finset.Icc 1 K, f m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp only [f]; positivity
        _ = 16 * ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (1 + (m : ℝ) ^ 2) := by
            dsimp only [f]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ 16 * (3 / 2) := mul_le_mul_of_nonneg_left (inv_one_add_sq_sum_le K) (by norm_num)
        _ = 24 := by norm_num
    have hlt : (∑ b2 ∈ (Finset.range K).filter (fun b2 => b2 < b1),
        f (if b1 ≤ b2 then b2 - b1 else b1 - b2)) ≤ 24 := by
      have h1 : (∑ b2 ∈ (Finset.range K).filter (fun b2 => b2 < b1),
          f (if b1 ≤ b2 then b2 - b1 else b1 - b2)) =
          ∑ b2 ∈ (Finset.range K).filter (fun b2 => b2 < b1), f (b1 - b2) :=
        Finset.sum_congr rfl fun b2 hb2 => by
          have := (Finset.mem_filter.mp hb2).2
          rw [ite_eq_right (not_le_of_gt this)]
      rw [h1]
      have hinj : Set.InjOn (fun b2 => b1 - b2)
          (((Finset.range K).filter (fun b2 => b2 < b1)) : Set ℕ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        omega
      rw [← Finset.sum_image hinj]
      have hsub : ((Finset.range K).filter (fun b2 => b2 < b1)).image (fun b2 => b1 - b2) ⊆
          Finset.Icc 1 b1 := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨b2, hb2, rfl⟩
        have h3 := (Finset.mem_filter.mp hb2).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc
        ∑ m ∈ ((Finset.range K).filter (fun b2 => b2 < b1)).image (fun b2 => b1 - b2), f m
          ≤ ∑ m ∈ Finset.Icc 1 b1, f m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp only [f]; positivity
        _ = 16 * ∑ m ∈ Finset.Icc 1 b1, (1 : ℝ) / (1 + (m : ℝ) ^ 2) := by
            dsimp only [f]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ 16 * (3 / 2) := mul_le_mul_of_nonneg_left (inv_one_add_sq_sum_le b1) (by norm_num)
        _ = 24 := by norm_num
    change ∑ b2 ∈ Finset.range K, f (if b1 ≤ b2 then b2 - b1 else b1 - b2) ≤ 64
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
    linarith
  have hsum_W : ∑ b1 ∈ Finset.range K, W b1 = ((∑ y ∈ Γ, mult y : ℕ) : ℝ) := by
    dsimp only [W]
    rw [← Nat.cast_sum, ← Finset.sum_biUnion hdisj, ← hpart]
  have hF_le : (∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) *
      (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) ≤
      ((∑ y ∈ Γ, mult y : ℕ) : ℝ) * (64 * (24 * Real.log (T + 4))) := by
    calc
      ∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) *
          (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
        ≤ ∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
          calc
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
              ≤ ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * 1 :=
                mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
            _ = ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := mul_one _
      _ = ∑ b1 ∈ Finset.range K, ∑ b2 ∈ Finset.range K,
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          conv_lhs => rw [hpart]
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          simp_rw [Finset.sum_biUnion hdisj]
          exact Finset.sum_comm
      _ ≤ ∑ b1 ∈ Finset.range K, ∑ b2 ∈ Finset.range K,
            W b1 * W b2 * (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ => ?_
          have hp : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
              ∀ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) ≤
                ((mult y * mult z : ℕ) : ℝ) *
                  (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) := by
            intro y hy z hz
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply kernel_bin_le
            have hy_pos : 0 < y := ((hΓ y).mp (Finset.mem_filter.mp hy).1).1.1
            have hz_pos : 0 < z := ((hΓ z).mp (Finset.mem_filter.mp hz).1).1.1
            have hy_ge : (b1 : ℝ) ≤ y := by rw [← (Finset.mem_filter.mp hy).2]; exact Nat.floor_le hy_pos.le
            have hy_lt : y < (b1 : ℝ) + 1 := by rw [← (Finset.mem_filter.mp hy).2]; exact Nat.lt_floor_add_one y
            have hz_ge : (b2 : ℝ) ≤ z := by rw [← (Finset.mem_filter.mp hz).2]; exact Nat.floor_le hz_pos.le
            have hz_lt : z < (b2 : ℝ) + 1 := by rw [← (Finset.mem_filter.mp hz).2]; exact Nat.lt_floor_add_one z
            by_cases h12 : b1 ≤ b2
            · rw [ite_eq_left h12, Nat.cast_sub h12, abs_sub_comm]
              exact (show (b2 : ℝ) - (b1 : ℝ) - 1 ≤ z - y by linarith).trans (le_abs_self _)
            · rw [ite_eq_right h12, Nat.cast_sub (le_of_not_ge h12)]
              exact (show (b1 : ℝ) - (b2 : ℝ) - 1 ≤ y - z by linarith).trans (le_abs_self _)
          calc
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
              ≤ ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                  ((mult y * mult z : ℕ) : ℝ) *
                    (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) :=
                Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => hp y hy z hz
            _ = W b1 * W b2 * (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) := by
                let c : ℝ := 16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)
                change ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                    ((mult y * mult z : ℕ) : ℝ) * c = W b1 * W b2 * c
                have h1 : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
                    (∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2), ((mult y * mult z : ℕ) : ℝ) * c) =
                    (mult y : ℝ) * W b2 * c := by
                  intro y _
                  dsimp only [W]
                  push_cast
                  rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_mul]
                dsimp only [W]
                push_cast
                rfl
      _ ≤ ∑ b1 ∈ Finset.range K, W b1 * (64 * (24 * Real.log (T + 4))) := by
          refine Finset.sum_le_sum fun b1 hb1 => ?_
          have h1 : (∑ b2 ∈ Finset.range K,
              W b1 * W b2 * (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2))) ≤
              ∑ b2 ∈ Finset.range K,
              W b1 * (24 * Real.log (T + 4)) *
                (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun b2 hb2 => ?_
            have hW1_nn : 0 ≤ W b1 := by dsimp only [W]; positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hW_bound b2 (Finset.mem_range.mp hb2)) hW1_nn)
              (by positivity)
          refine h1.trans ?_
          rw [← Finset.mul_sum]
          have hW1_nn : 0 ≤ W b1 := by dsimp only [W]; positivity
          have hlog_nn : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
          calc
            W b1 * (24 * Real.log (T + 4)) *
                (∑ b2 ∈ Finset.range K,
                  (16 : ℝ) / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2))
              ≤ W b1 * (24 * Real.log (T + 4)) * 64 :=
                mul_le_mul_of_nonneg_left (hrow_sum b1 hb1) (by positivity)
            _ = W b1 * (64 * (24 * Real.log (T + 4))) := by ring
      _ = ((∑ y ∈ Γ, mult y : ℕ) : ℝ) * (64 * (24 * Real.log (T + 4))) := by
          rw [← Finset.sum_mul, hsum_W]
  have htot := total_mult_bound hRH hT hΓ
  have hlog34 : Real.log (T + 3) ≤ Real.log (T + 4) := Real.log_le_log (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have htot2 : ((∑ y ∈ Γ, mult y : ℕ) : ℝ) ≤ 6 * T * Real.log (T + 4) := by nlinarith
  have hF_le2 : (∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) *
      (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) ≤
      (6 * T * Real.log (T + 4)) * (64 * (24 * Real.log (T + 4))) :=
    hF_le.trans (mul_le_mul_of_nonneg_right htot2 (by positivity))
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (Real.log (T + 4))]

end WK02Moments
end

open Finset MeasureTheory

namespace WK02Proof
noncomputable section
open scoped Classical

-- 下端点和两种计数使用同一个截断区间。每个二倍区间上的矩形积分恰为一。
def low (X : ℝ) := Real.exp ((Real.log X)^(2/3:ℝ))
def dom (X : ℝ) := Set.Ico (low X) X
abbrev cut (X : ℝ) (j : ℕ) :=
  (Real.log X)^(2/3:ℝ) ≤ (j:ℝ)*Real.log 2 ∧ (j:ℝ)*Real.log 2 < Real.log X
def levels (X : ℝ) := (range (⌊Real.logb 2 X⌋₊+1)).filter (cut X)
def budget (X u : ℝ) := Real.log X / u^2 + Real.sqrt (Real.log X / u)
def hits (X : ℝ) (p : ℝ → ℝ) (u : ℝ) :=
  (levels X).filter fun j => u*Real.log X < p ((2:ℝ)^j)
def gate (X : ℝ) (p : ℝ → ℝ) (u t : ℝ) :=
  if u*Real.log X < p t then 1/t else 0
def vol (X : ℝ) (p : ℝ → ℝ) (u : ℝ) :=
  ∫ t in dom X, gate X p u t
def box (a : ℝ) : ℝ → ℝ :=
  (Set.Ico (a/2) a).indicator (fun _ => 2/a)
-- 大阈值下，峰值能延续到右边的二倍区间，阈值缩小四倍即可。
def persists (X : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, 12000000 ≤ u → ∀ s t : ℝ, 1 ≤ s → s ≤ t → t ≤ X → t ≤ 2*s →
    u*Real.log X < p s → (u/4)*Real.log X < p t
def capped (X : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → t ≤ X → p t ≤ 10000000 * (Real.log X)^2

def ordZ (y : ℝ) := analyticOrderNatAt riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I)
def complete (Γ : Finset ℝ) (X : ℝ) : Prop :=
  ∀ y : ℝ, y ∈ Γ ↔ 0 < y ∧ y ≤ X ∧ 0 < ordZ y
def powerZ (X : ℝ) (Γ : Finset ℝ) (t : ℝ) :=
  (∑ y ∈ Γ.filter (fun y => y ≤ t), ∑ z ∈ Γ.filter (fun z => z ≤ t),
   (ordZ y : ℝ) * ordZ z * (4/(4+(y-z)^2)) * Real.cos (Real.log X * (y-z))) / t

lemma half_le_log_two : (1:ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h ⊢
  exact h

theorem logLarge {X : ℝ} (hx : 16 ≤ X) : 1 ≤ Real.log X := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ X by linarith)
  rw [Real.log_pow] at h
  push_cast at h
  linarith only [h, half_le_log_two]

theorem low_one {X : ℝ} (hx : 16 ≤ X) : 1 ≤ low X := by
  have h : 0 ≤ Real.log X := zero_le_one.trans (logLarge hx)
  exact Real.one_le_exp (Real.rpow_nonneg h _)

theorem level_iff {X : ℝ} (hx : 16 ≤ X) (j : ℕ) :
    j ∈ levels X ↔ low X ≤ (2:ℝ)^j ∧ (2:ℝ)^j < X := by
  have hp : 0 < (2:ℝ)^j := by positivity
  have hX : 0 < X := by linarith
  rw [levels, mem_filter, mem_range, Nat.lt_succ_iff, low,
    ← Real.le_log_iff_exp_le hp, ← Real.log_lt_log_iff hp hX, Real.log_pow]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  apply Nat.le_floor
  rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  exact h.2.le

theorem levels_card {X : ℝ} (hx : 16 ≤ X) : ((levels X).card : ℝ) ≤ 3 * Real.log X := by
  have h : 1 ≤ Real.log X := logLarge hx
  have hb : Real.logb 2 X ≤ 2 * Real.log X := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    nlinarith [half_le_log_two]
  have hf := Nat.floor_le (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (show 1 ≤ X by linarith))
  have hc : (levels X).card ≤ ⌊Real.logb 2 X⌋₊ + 1 :=
    (card_filter_le _ _).trans_eq (card_range _)
  refine (Nat.cast_le (α := ℝ)).mpr hc |>.trans ?_
  push_cast
  linarith

theorem round_up {X t : ℝ} (hx : 16 ≤ X) (ht : t ∈ dom X) (hs : t < X / 2) :
    ∃ j ∈ levels X, (2:ℝ)^j / 2 ≤ t ∧ t < (2:ℝ)^j := by
  have ht1 : 1 ≤ t := (low_one hx).trans ht.1
  have htp := zero_lt_one.trans_le ht1
  have hb : (1:ℝ) < 2 := by norm_num
  let i := ⌊Real.logb 2 t⌋₊
  have hle : (2:ℝ)^i ≤ t := by
    rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le hb htp]
    exact Nat.floor_le (Real.logb_nonneg hb ht1)
  have hlt : t < (2:ℝ)^(i+1) := by
    rw [← Real.rpow_natCast, ← Real.logb_lt_iff_lt_rpow hb htp, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine ⟨i+1, (level_iff hx _).mpr ⟨ht.1.trans hlt.le, ?_⟩, ?_, hlt⟩
  · rw [pow_succ]
    linarith
  · rw [pow_succ]
    linarith

theorem sep_pow {i j : ℕ} (h : i < j) : 2 * (2:ℝ)^i ≤ (2:ℝ)^j := by
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

theorem cost_shift {X u : ℝ} (hx : 16 ≤ X) (hu : 1 ≤ u) :
    budget X (u/4) ≤ 16 * budget X u := by
  have hu' : 0 < u := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith only [hx])
  have h₁ : Real.log X / (u/4)^2 = 16 * (Real.log X / u^2) := by
    field_simp
    ring
  have h₂ : Real.log X / (u/4) = 2^2 * (Real.log X / u) := by
    field_simp
    ring
  unfold budget
  rw [h₁, h₂, mul_comm ((2:ℝ)^2), Real.sqrt_mul (div_nonneg hlog hu'.le),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  linarith [Real.sqrt_nonneg (Real.log X / u)]

theorem cost_edge {X u : ℝ} (hx : 16 ≤ X) (hu : 1 ≤ u)
    (ht : u ≤ 10000000 * Real.log X) : 1 ≤ 10000000 * budget X u := by
  have hu' : 0 < u := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith only [hx])
  have hs : (1 / 10000000 : ℝ) ≤ Real.sqrt (Real.log X / u) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hu']
    linarith only [ht, hlog]
  unfold budget
  linarith only [hs, div_nonneg hlog (sq_nonneg u)]

theorem cost_small {X u : ℝ} (hx : 16 ≤ X) (hu : 1 ≤ u)
    (ht : u ≤ 12000000) : 3 * Real.log X ≤ 500000000000000 * budget X u := by
  have hu' : 0 < u := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith only [hx])
  have h : 3 * Real.log X / 500000000000000 ≤ Real.log X / u^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hu')]
    linarith only [hlog, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu'.le ht 2) hlog]
  unfold budget
  linarith [Real.sqrt_nonneg (Real.log X / u)]

theorem measurable_power (X : ℝ) (Γ : Finset ℝ) : Measurable (powerZ X Γ) := by
  unfold powerZ
  simp only [Finset.sum_filter]
  refine Measurable.div ?_ measurable_id
  refine Finset.measurable_fun_sum _ fun y _ => ?_
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  refine Finset.measurable_fun_sum _ fun z _ => ?_
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem gate_nn {X : ℝ} {p : ℝ → ℝ} {u t : ℝ} (ht : 1 ≤ t) : 0 ≤ gate X p u t := by
  unfold gate
  split
  · exact div_nonneg zero_le_one (zero_le_one.trans ht)
  · exact le_rfl

lemma domain_subset {X : ℝ} (hx : 16 ≤ X) : dom X ⊆ Set.Icc 1 X :=
  fun _ ht => ⟨(low_one hx).trans ht.1, ht.2.le⟩

lemma integrable_reciprocal (X : ℝ) :
    IntegrableOn (fun t : ℝ => 1/t) (Set.Icc 1 X) := by
  refine ContinuousOn.integrableOn_Icc (continuousOn_const.div continuousOn_id ?_)
  intro t ht
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)

lemma gate_as_indicator (X : ℝ) (p : ℝ → ℝ) (u : ℝ) :
    gate X p u = {t | u * Real.log X < p t}.indicator (fun t => 1/t) := by
  ext t
  simp only [gate, Set.indicator, Set.mem_ofPred_eq]

theorem gate_int {X : ℝ} {p : ℝ → ℝ} (hx : 16 ≤ X) (hp : Measurable p) (u : ℝ) :
    IntegrableOn (gate X p u) (dom X) := by
  rw [gate_as_indicator]
  exact ((integrable_reciprocal X).mono_set (domain_subset hx)).indicator
    (measurableSet_lt measurable_const hp)

theorem vol_small {X : ℝ} {p : ℝ → ℝ} (hx : 16 ≤ X) (hp : Measurable p) (u : ℝ) :
    vol X p u ≤ Real.log X := by
  have hX : 1 ≤ X := by linarith
  have hmeas : MeasurableSet {t | u * Real.log X < p t} :=
    measurableSet_lt measurable_const hp
  unfold vol
  rw [gate_as_indicator, setIntegral_indicator hmeas]
  calc
    _ ≤ ∫ t in Set.Icc 1 X, 1/t := by
      refine setIntegral_mono_set (integrable_reciprocal X) ?_ ?_
      · refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall ?_)
        intro t ht
        exact div_nonneg zero_le_one (zero_le_one.trans ht.1)
      · exact Filter.Eventually.of_forall fun t ht => domain_subset hx ht.1
    _ = Real.log X := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hX,
        integral_one_div_of_pos zero_lt_one (by linarith), div_one]

theorem box_nn {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 ≤ box a t := by
  exact Set.indicator_nonneg (fun _ _ => by positivity) t

theorem box_int {a : ℝ} (ha : 0 < a) (s : Set ℝ) : IntegrableOn (box a) s := by
  apply Integrable.integrableOn
  apply (integrable_indicator_iff measurableSet_Ico).mpr
  have hsub : Set.Ico (a/2) a ⊆ Set.Icc 0 a :=
    fun _ ht => ⟨(half_pos ha).le.trans ht.1, ht.2.le⟩
  exact integrableOn_const ((measure_mono hsub).trans_lt measure_Icc_lt_top).ne

lemma box_integral_one {a : ℝ} (ha : 0 < a) : (∫ _t in Set.Ico (a/2) a, (2:ℝ)/a) = 1 := by
  rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul]
  field_simp
  ring

theorem box_le {a : ℝ} (ha : 0 < a) (s : Set ℝ) : (∫ t in s, box a t) ≤ 1 := by
  have h : Integrable (box a) := integrableOn_univ.mp (box_int ha Set.univ)
  refine (setIntegral_le_integral h (Filter.Eventually.of_forall (box_nn ha))).trans_eq ?_
  rw [box, integral_indicator measurableSet_Ico]
  exact box_integral_one ha

theorem box_eq {a : ℝ} {s : Set ℝ} (ha : 0 < a) (hs : Set.Ico (a/2) a ⊆ s) :
    (∫ t in s, box a t) = 1 := by
  rw [box, setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right hs]
  exact box_integral_one ha

lemma gate_le_box_on_cell {a t : ℝ} (ha : 0 < a) (h₁ : a/2 ≤ t) (h₂ : t < a) :
    1/t ≤ box a t := by
  rw [box, Set.indicator_of_mem (show t ∈ Set.Ico (a/2) a from ⟨h₁, h₂⟩)]
  exact (div_le_div_iff₀ (by linarith : 0 < t) ha).mpr (by linarith)

lemma cover_by_right_endpoints {X u : ℝ} {p : ℝ → ℝ}
    (hx : 16 ≤ X) (hper : persists X p) (hu : 12000000 ≤ u) (t : ℝ) (ht : t ∈ dom X) :
    gate X p u t ≤ (∑ j ∈ hits X p (u/4), box ((2:ℝ)^j) t) + box X t := by
  have hX : 0 < X := by linarith
  have hnn : ∀ j ∈ hits X p (u/4), 0 ≤ box ((2:ℝ)^j) t :=
    fun j _ => box_nn (by positivity) t
  have htop := box_nn hX t
  unfold gate
  split
  · rename_i h
    by_cases hs : t < X / 2
    · obtain ⟨j, hj, hlo, hhi⟩ := round_up hx ht hs
      have hhit : j ∈ hits X p (u/4) := by
        refine mem_filter.mpr ⟨hj, ?_⟩
        exact hper u hu t _ ((low_one hx).trans ht.1) hhi.le
          ((level_iff hx j).mp hj).2.le (by linarith) h
      exact le_trans (gate_le_box_on_cell (by positivity) hlo hhi)
        ((single_le_sum hnn hhit).trans (le_add_of_nonneg_right htop))
    · exact (gate_le_box_on_cell hX (le_of_not_gt hs) ht.2).trans
        (le_add_of_nonneg_left (sum_nonneg hnn))
  · exact add_nonneg (sum_nonneg hnn) htop

-- 连续到离散取右端点。区间末端用一个额外矩形覆盖。
theorem continuous_from_discrete {X u : ℝ} {p : ℝ → ℝ}
    (hx : 16 ≤ X) (hp : Measurable p) (hper : persists X p) (hu : 12000000 ≤ u) :
    vol X p u ≤ ((hits X p (u/4)).card : ℝ) + 1 := by
  let S := hits X p (u/4)
  have hX : 0 < X := by linarith
  have hint : ∀ j ∈ S, Integrable (box ((2:ℝ)^j)) (volume.restrict (dom X)) :=
    fun j _ => box_int (by positivity) _
  have hsum := integrable_finsetSum S hint
  have htop : Integrable (box X) (volume.restrict (dom X)) := box_int hX _
  calc
    _ ≤ ∫ t in dom X, (∑ j ∈ S, box ((2:ℝ)^j) t) + box X t :=
      setIntegral_mono_on (gate_int hx hp u) (hsum.add htop) measurableSet_Ico
        (cover_by_right_endpoints hx hper hu)
    _ = (∑ j ∈ S, ∫ t in dom X, box ((2:ℝ)^j) t) + ∫ t in dom X, box X t := by
      rw [integral_add hsum htop, integral_finsetSum S hint]
    _ ≤ (∑ _j ∈ S, (1:ℝ)) + 1 := by
      exact add_le_add (sum_le_sum fun j _ => box_le (by positivity) _) (box_le hX _)
    _ = _ := by simp [S]

def full_cells (X : ℝ) (p : ℝ → ℝ) (u : ℝ) :=
  (hits X p u).filter fun j => 2 * (2:ℝ)^j ≤ X

lemma full_cell_mem {X u : ℝ} {p : ℝ → ℝ} {j : ℕ} (hx : 16 ≤ X)
    (hj : j ∈ full_cells X p u) :
    low X ≤ (2:ℝ)^j ∧ 2 * (2:ℝ)^j ≤ X ∧ u * Real.log X < p ((2:ℝ)^j) := by
  obtain ⟨hh, hX⟩ := mem_filter.mp hj
  obtain ⟨hJ, hg⟩ := mem_filter.mp hh
  exact ⟨((level_iff hx j).mp hJ).1, hX, hg⟩

lemma at_most_one_short_cell {X u : ℝ} {p : ℝ → ℝ} (hx : 16 ≤ X) :
    ((hits X p u).card : ℝ) ≤ ((full_cells X p u).card : ℝ) + 1 := by
  let H := hits X p u
  let T := H.filter fun j => ¬ 2 * (2:ℝ)^j ≤ X
  have hband (i : ℕ) (hi : i ∈ T) : (2:ℝ)^i < X ∧ X < 2 * (2:ℝ)^i := by
    obtain ⟨h, hi'⟩ := mem_filter.mp hi
    exact ⟨((level_iff hx i).mp (mem_filter.mp h).1).2, lt_of_not_ge hi'⟩
  have ht : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with hij | hij | hji
    · exact False.elim ((hband j hj).1.not_ge ((hband i hi).2.le.trans (sep_pow hij)))
    · exact hij
    · exact False.elim ((hband i hi).1.not_ge ((hband j hj).2.le.trans (sep_pow hji)))
  have he : (full_cells X p u).card + T.card = H.card :=
    card_filter_add_card_filter_not (s := H) (fun j => 2 * (2:ℝ)^j ≤ X)
  exact_mod_cast (show H.card ≤ (full_cells X p u).card + 1 by omega)

lemma wL_pointwise {X u : ℝ} {p : ℝ → ℝ} (hx : 16 ≤ X)
    (hper : persists X p) (hu : 12000000 ≤ u) (t : ℝ) (ht : t ∈ dom X) :
    (∑ j ∈ full_cells X p u, box (2 * (2:ℝ)^j) t) ≤ 2 * gate X p (u/4) t := by
  have ht1 : 1 ≤ t := (low_one hx).trans ht.1
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  by_cases h : ∃ j ∈ full_cells X p u, (2:ℝ)^j ≤ t ∧ t < 2 * (2:ℝ)^j
  · obtain ⟨j, hj, hlo, hhi⟩ := h
    have hother (i : ℕ) (_ : i ∈ full_cells X p u) (hne : i ≠ j) :
        box (2 * (2:ℝ)^i) t = 0 := by
      apply Set.indicator_of_notMem
      intro hi
      obtain ⟨hi₁, hi₂⟩ := Set.mem_Ico.mp hi
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hi₂.not_ge ((sep_pow hij).trans hlo)
      · linarith only [hi₁, hhi, sep_pow hji]
    rw [sum_eq_single_of_mem j hj hother]
    obtain ⟨hjl, _, hjp⟩ := full_cell_mem hx hj
    have hgt := hper u hu ((2:ℝ)^j) t ((low_one hx).trans hjl) hlo ht.2.le hhi.le hjp
    have hmem : t ∈ Set.Ico (2 * (2:ℝ)^j / 2) (2 * (2:ℝ)^j) :=
      ⟨by linarith only [hlo], hhi⟩
    rw [box, Set.indicator_of_mem hmem, gate, ite_eq_left hgt, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) ht0 hhi.le
  · have hs : (∑ j ∈ full_cells X p u, box (2 * (2:ℝ)^j) t) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      apply Set.indicator_of_notMem
      intro htj
      obtain ⟨hl, hr⟩ := Set.mem_Ico.mp htj
      exact h ⟨j, hj, by linarith only [hl], hr⟩
    rw [hs]
    exact mul_nonneg (by norm_num) (gate_nn ht1)

-- 离散到连续取互不相交的右半开区间，至多损失最后一层。
theorem discrete_from_continuous {X u : ℝ} {p : ℝ → ℝ}
    (hx : 16 ≤ X) (hp : Measurable p) (hper : persists X p) (hu : 12000000 ≤ u) :
    ((hits X p u).card : ℝ) ≤ 2 * vol X p (u/4) + 1 := by
  let T := full_cells X p u
  let f : ℕ → ℝ → ℝ := fun j => box (2 * (2:ℝ)^j)
  have hbox : ∀ j ∈ T, Integrable (f j) (volume.restrict (dom X)) :=
    fun j _ => box_int (by positivity : 0 < 2 * (2:ℝ)^j) (dom X)
  have hone (j : ℕ) (hj : j ∈ T) : (∫ t in dom X, f j t) = 1 := by
    obtain ⟨hjl, hjr, _⟩ := full_cell_mem hx hj
    apply box_eq (by positivity)
    rintro t ⟨hl,hr⟩
    exact ⟨by linarith only [hjl, hl], hr.trans_le hjr⟩
  have hg : Integrable (gate X p (u/4)) (volume.restrict (dom X)) := gate_int hx hp _
  refine (at_most_one_short_cell hx).trans (add_le_add_left ?_ _)
  calc
    (T.card : ℝ) = ∑ _j ∈ T, (1:ℝ) := by simp
    _ = ∑ j ∈ T, ∫ t in dom X, f j t := sum_congr rfl fun j hj => (hone j hj).symm
    _ = ∫ t in dom X, ∑ j ∈ T, f j t := (integral_finsetSum T hbox).symm
    _ ≤ ∫ t in dom X, 2 * gate X p (u/4) t :=
      setIntegral_mono_on (integrable_finsetSum T hbox) (hg.const_mul 2)
        measurableSet_Ico (wL_pointwise hx hper hu)
    _ = 2 * vol X p (u/4) := integral_const_mul _ _

-- 在计算步进误差前，先把完整零点表缩到本次比较所需的高度。
def rawScore (X : ℝ) (S : Finset ℝ) : ℝ :=
  ∑ y ∈ S, ∑ z ∈ S, ((WK02Moments.mult y * WK02Moments.mult z : ℕ) : ℝ) *
    (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log X)

lemma raw_eq {X t : ℝ} (Γ : Finset ℝ) (ht : 0 < t) :
    rawScore X (Γ.filter fun y => y ≤ t) = t * powerZ X Γ t := by
  unfold powerZ
  rw [mul_div_cancel₀ _ ht.ne']
  unfold rawScore
  simp only [Nat.cast_mul, mul_comm (Real.log X)]
  rfl

lemma slice_full {X U : ℝ} {Γ : Finset ℝ} (hΓ : complete Γ X) (hu : U ≤ X) :
    WK02Moments.full (Set.Ioc 0 U) (Γ.filter fun y => y ≤ U) := by
  intro y
  change y ∈ Γ.filter (fun y => y ≤ U) ↔ y ∈ Set.Ioc 0 U ∧ 0 < ordZ y
  rw [mem_filter, Set.mem_Ioc, hΓ y]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2.2⟩, fun h => ⟨⟨h.1.1,h.1.2.trans hu,h.2⟩,h.1.2⟩⟩

lemma shrink_slice (Γ : Finset ℝ) {t U : ℝ} (ht : t ≤ U) :
    (Γ.filter fun y => y ≤ U).filter (fun y => y ≤ t) = Γ.filter (fun y => y ≤ t) := by
  ext y
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1,h.2.trans ht⟩,h.2⟩⟩

-- 截断到 max t 3 后，PC01 的三次对数误差可由起点的常数倍控制。
lemma score_step {X s t : ℝ} {Γ : Finset ℝ} (hx : 16 ≤ X)
    (hRH : RiemannHypothesis) (hΓ : complete Γ X)
    (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ X) (hnear : t ≤ 3*s) :
    s * powerZ X Γ s ≤ t * powerZ X Γ t + 6000000*s := by
  let U := max t 3
  have hu : 3 ≤ U := le_max_right _ _
  have htu : t ≤ U := le_max_left _ _
  have hux : U ≤ X := max_le ht (by linarith)
  have hus : U ≤ 3*s := max_le hnear (by linarith)
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := hs'.trans_le hst
  have hstep := WK02Moments.F_step_bound (x := X) hRH hu hs' hst htu (slice_full hΓ hux)
  let S := Γ.filter (fun y => y ≤ U)
  change rawScore X (S.filter fun y => y ≤ s) ≤ rawScore X (S.filter fun y => y ≤ t) +
    130000 * Real.log (U + 4) ^ 3 at hstep
  unfold S at hstep
  rw [shrink_slice Γ (hst.trans htu), shrink_slice Γ htu, raw_eq Γ hs', raw_eq Γ ht'] at hstep
  have he := Real.pow_div_factorial_le_exp (Real.log (U+4)) (Real.log_nonneg (show 1 ≤ U+4 by linarith)) 3
  rw [Real.exp_log (show 0 < U+4 by linarith)] at he
  norm_num [Nat.factorial] at he
  linarith only [hstep, he, hs, hus]

lemma score_cap {X : ℝ} {Γ : Finset ℝ} (hx : 16 ≤ X)
    (hRH : RiemannHypothesis) (hΓ : complete Γ X) : capped X (powerZ X Γ) := by
  intro s hs hsx
  let U := max s 3
  have hu : 3 ≤ U := le_max_right _ _
  have hsu : s ≤ U := le_max_left _ _
  have hux : U ≤ X := max_le hsx (by linarith)
  have hus : U ≤ 3*s := max_le (by linarith) (by linarith)
  have hstep := score_step hx hRH hΓ hs hsu hux hus
  have htop := WK02Moments.F_top_bound (x := X) hRH hu (slice_full hΓ hux)
  change rawScore X (Γ.filter fun y => y ≤ U) / U ≤ _ at htop
  have hu' : 0 < U := by linarith
  rw [raw_eq Γ hu', mul_div_cancel_left₀ _ hu'.ne'] at htop
  have hlog : Real.log (U+4) ≤ 2 * Real.log X := by
    have hl := Real.log_le_log (by linarith : 0 < U+4) (show U+4 ≤ X^2 by nlinarith)
    rw [Real.log_pow] at hl
    norm_num at hl
    exact hl
  have hlog2 := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ U+4 by linarith)) hlog 2
  have hc : powerZ X Γ U ≤ 40000 * (Real.log X)^2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hc hu'.le
  have hmul' := mul_le_mul_of_nonneg_right hus (show 0 ≤ 40000 * (Real.log X)^2 by positivity)
  have hbase : 1 ≤ (Real.log X)^2 := one_le_pow₀ (logLarge hx)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < s)
  linarith only [hs, hstep, hmul, hmul', mul_le_mul_of_nonneg_left hbase (by linarith : 0 ≤ s)]

theorem power_estimates {X : ℝ} {Γ : Finset ℝ} (hx : 16 ≤ X)
    (hRH : RiemannHypothesis) (hΓ : complete Γ X) :
    persists X (powerZ X Γ) ∧ capped X (powerZ X Γ) := by
  refine ⟨?_, score_cap hx hRH hΓ⟩
  intro u hu s t hs hst ht hnear hhit
  have hstep := score_step hx hRH hΓ hs hst ht (by linarith)
  have hl := logLarge hx
  have hmul : 12000000 ≤ u * Real.log X := by nlinarith only [hu,hl]
  have hp : 0 < s := by linarith
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ t)
  linarith only [hstep, mul_lt_mul_of_pos_left hhit hp, mul_le_mul_of_nonneg_left hmul hp.le,
    mul_le_mul_of_nonneg_right hnear (show 0 ≤ u * Real.log X by linarith)]

lemma cost_nn {X : ℝ} (hx : 16 ≤ X) (u : ℝ) : 0 ≤ budget X u := by
  exact add_nonneg (div_nonneg (zero_le_one.trans (logLarge hx)) (sq_nonneg u)) (Real.sqrt_nonneg _)

-- 截掉最后一个二倍区间最多花一个单位。阈值过大时，两种超阈量同时为零。
lemma above_cap {X u : ℝ} {p : ℝ → ℝ} (hx : 16 ≤ X) (hp : capped X p)
    (hu : 10000000 * Real.log X < u) :
    hits X p u = ∅ ∧ vol X p u = 0 := by
  have hlt : 10000000 * (Real.log X)^2 < u * Real.log X := by
    rw [sq, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hu (lt_of_lt_of_le zero_lt_one (logLarge hx))
  constructor
  · apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    obtain ⟨hs, ht⟩ := (level_iff hx j).mp h₁
    exact (not_lt_of_ge ((hp _ ((low_one hx).trans hs) ht.le).trans hlt.le)) h₂
  · unfold vol
    have he : Set.EqOn (gate X p u) (fun _ => 0) (dom X) := by
      intro t ht
      have hc := hp t ((low_one hx).trans ht.1) ht.2.le
      exact ite_eq_right (not_lt_of_ge (hc.trans hlt.le))
    unfold dom at he ⊢
    rw [setIntegral_congr_fun measurableSet_Ico he]
    simp

lemma count_small {X : ℝ} (hx : 16 ≤ X) (p : ℝ → ℝ) (u : ℝ) :
    ((hits X p u).card:ℝ) ≤ 3 * Real.log X :=
  le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (levels_card hx)

-- 小阈值用整个区间的平凡界，中间阈值支付边界损失，超出上限则没有峰。
lemma budget_pay {X u C : ℝ} (hx : 16 ≤ X) (hu : 1 ≤ u) (hC : 0 < C) (z : ℝ)
    (hz : z ≤ 3 * Real.log X)
    (hbig : 12000000 ≤ u → z ≤ 2 * (C * budget X (u/4)) + 1)
    (hnone : 10000000 * Real.log X < u → z = 0) :
    z ≤ (32*C + 500000010000000) * budget X u := by
  have hb := cost_nn hx u
  have hc := mul_nonneg hC.le hb
  rcases le_or_gt u 12000000 with h | h
  · linarith only [hz, cost_small hx hu h, hb, hc]
  rcases le_or_gt u (10000000 * Real.log X) with ht | ht
  · have hshift := mul_le_mul_of_nonneg_left (cost_shift hx hu) hC.le
    linarith only [hbig h.le, cost_edge hx hu ht, hshift, hb]
  · rw [hnone ht]
    positivity

theorem to_continuous {X C : ℝ} {Γ : Finset ℝ} (hRH : RiemannHypothesis)
    (hC : 0 < C) (hx : 16 ≤ X) (hΓ : complete Γ X)
    (h : ∀ u : ℝ, 1 ≤ u → ((hits X (powerZ X Γ) u).card:ℝ) ≤ C * budget X u) :
    ∀ u : ℝ, 1 ≤ u → IntegrableOn (gate X (powerZ X Γ) u) (dom X) ∧
      vol X (powerZ X Γ) u ≤ (32*C + 500000010000000) * budget X u := by
  intro u hu
  have hp := measurable_power X Γ
  obtain ⟨hper,hcap⟩ := power_estimates hx hRH hΓ
  refine ⟨gate_int hx hp u, budget_pay hx hu hC _ ?_ ?_ ?_⟩
  · linarith [vol_small hx hp u, logLarge hx]
  · intro hbig
    have hv := continuous_from_discrete hx hp hper hbig
    have hc := h (u/4) (by linarith)
    linarith only [hv,hc,mul_nonneg hC.le (cost_nn hx (u/4))]
  · exact fun ht => (above_cap hx hcap ht).2

theorem to_discrete {X D : ℝ} {Γ : Finset ℝ} (hRH : RiemannHypothesis)
    (hD : 0 < D) (hx : 16 ≤ X) (hΓ : complete Γ X)
    (h : ∀ u : ℝ, 1 ≤ u → IntegrableOn (gate X (powerZ X Γ) u) (dom X) ∧
      vol X (powerZ X Γ) u ≤ D * budget X u) :
    ∀ u : ℝ, 1 ≤ u → ((hits X (powerZ X Γ) u).card:ℝ) ≤
      (32*D + 500000010000000) * budget X u := by
  intro u hu
  have hp := measurable_power X Γ
  obtain ⟨hper,hcap⟩ := power_estimates hx hRH hΓ
  refine budget_pay hx hu hD _ (count_small hx _ _) ?_ ?_
  · intro hbig
    have hv := discrete_from_continuous hx hp hper hbig
    have hc := (h (u/4) (by linarith)).2
    linarith only [hv,hc]
  · intro ht
    rw [(above_cap hx hcap ht).1]
    simp

end
end WK02Proof

open WK02Proof

theorem Conjectures.TriangleLogSaving.Wk02 : (open scoped Classical in
RiemannHypothesis →
let mult := fun y : ℝ => analyticOrderNatAt riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I)
let complete := fun (Γ : Finset ℝ) (T : ℝ) =>
  ∀ y : ℝ, y ∈ Γ ↔ 0 < y ∧ y ≤ T ∧ 0 < mult y
let F := fun (Γ : Finset ℝ) (a : ℝ) =>
 ∑ y ∈ Γ, ∑ z ∈ Γ, (mult y : ℝ) * mult z * (4/(4+(y-z)^2)) * Real.cos (a*(y-z))
let P := fun (X : ℝ) (Γ : Finset ℝ) (t : ℝ) =>
 F (Γ.filter fun y => y ≤ t) (Real.log X) / t
let cut := fun (X : ℝ) (j : ℕ) =>
 (Real.log X)^(2/3:ℝ) ≤ (j:ℝ)*Real.log 2 ∧ (j:ℝ)*Real.log 2 < Real.log X
let J := fun X : ℝ => (Finset.range (⌊Real.logb 2 X⌋₊+1)).filter (cut X)
let B := fun X u : ℝ => Real.log X / u^2 + Real.sqrt (Real.log X / u)
((∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 16 ≤ X →
  ∃ Γ : Finset ℝ, complete Γ X ∧ ∀ u : ℝ, 1 ≤ u →
  (((J X).filter fun j => u*Real.log X < P X Γ ((2:ℝ)^j)).card:ℝ) ≤ C*B X u) ↔
 (∃ D : ℝ, 0 < D ∧ ∀ X : ℝ, 16 ≤ X →
  ∃ Γ : Finset ℝ, complete Γ X ∧ ∀ u : ℝ, 1 ≤ u →
  let I := Set.Ico (Real.exp ((Real.log X)^(2/3:ℝ))) X
  let g := fun t : ℝ => if u*Real.log X < P X Γ t then 1/t else 0
  MeasureTheory.IntegrableOn g I ∧ (∫ t in I, g t) ≤ D*B X u))) := by
  intro hRH
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨32*C + 500000010000000, by positivity, ?_⟩
    intro X hx
    obtain ⟨Γ,hΓ,hbound⟩ := h X hx
    exact ⟨Γ,hΓ,to_continuous hRH hC hx hΓ hbound⟩
  · rintro ⟨D,hD,h⟩
    refine ⟨32*D + 500000010000000, by positivity, ?_⟩
    intro X hx
    obtain ⟨Γ,hΓ,hbound⟩ := h X hx
    exact ⟨Γ,hΓ,to_discrete hRH hD hx hΓ hbound⟩
