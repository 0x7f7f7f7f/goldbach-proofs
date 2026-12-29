import Conjectures.TriangleLogSaving.Wp01.Defs

noncomputable section
open MeasureTheory Filter AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Real Topology ArithmeticFunction.vonMangoldt
namespace StepZ
open Set Finset AM110Seed

/- The finite cutoff, cosine integrals, and shift comparison below adapt
CGandGameEngineLearner's verified Pc04.MontgomeryUpper, Parts 1, 3, and 4. -/

private lemma continuous_finset_sum' {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    have h1 : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1, integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_real s f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

private lemma norm_sum_sq_re {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i * starRingEnd ℂ (f j)).re := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 = ((∑ i ∈ s, f i) * starRingEnd ℂ (∑ j ∈ s, f j)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]

private def D_fn (Z : ZetaZeroEnumeration) (T u : ℝ) : ℝ :=
  ∑ m ∈ posNum Z T, ∑ n ∈ posNum Z T, Real.cos (((Z.zero m).im - (Z.zero n).im) * u)

private lemma D_fn_nonneg (Z : ZetaZeroEnumeration) (T u : ℝ) : 0 ≤ D_fn Z T u := by
  have heq : D_fn Z T u =
      ‖∑ m ∈ posNum Z T, Complex.exp (((u * (Z.zero m).im : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_sum_sq_re]
    unfold D_fn
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    have hconj : starRingEnd ℂ (Complex.exp (((u * (Z.zero n).im : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((-(u * (Z.zero n).im) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj, ← Complex.exp_add]
    have he : (((u * (Z.zero m).im : ℝ) : ℂ) * Complex.I +
        ((-(u * (Z.zero n).im) : ℝ) : ℂ) * Complex.I) =
        (((((Z.zero m).im - (Z.zero n).im) * u : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [he, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [heq]
  exact sq_nonneg _

private lemma D_fn_le (Z : ZetaZeroEnumeration) (T u : ℝ) :
    D_fn Z T u ≤ ((posNum Z T).card : ℝ) ^ 2 := by
  unfold D_fn
  calc
    ∑ m ∈ posNum Z T, ∑ n ∈ posNum Z T, Real.cos (((Z.zero m).im - (Z.zero n).im) * u)
      ≤ ∑ _m ∈ posNum Z T, ∑ _n ∈ posNum Z T, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Real.cos_le_one _
    _ = ((posNum Z T).card : ℝ) ^ 2 := by simp [sq]

private lemma D_fn_continuous (Z : ZetaZeroEnumeration) (T : ℝ) : Continuous (D_fn Z T) := by
  unfold D_fn
  refine continuous_finset_sum' _ _ fun m _ => continuous_finset_sum' _ _ fun n _ => ?_
  exact Real.continuous_cos.comp (continuous_const.mul continuous_id)

private lemma integral_exp_abs_sin {a : ℝ} (_ha : 0 < a) (d : ℝ) :
    (∫ t : ℝ, Real.exp (-a * |t|) * Real.sin (d * t)) = 0 := by
  have hodd : ∀ t : ℝ, Real.exp (-a * |-t|) * Real.sin (d * (-t)) =
      -(Real.exp (-a * |t|) * Real.sin (d * t)) := fun t => by simp [abs_neg, mul_neg]
  have h := MeasureTheory.integral_neg_eq_self (fun t : ℝ => Real.exp (-a * |t|) * Real.sin (d * t)) volume
  simp_rw [hodd, integral_neg] at h
  linarith

private lemma integrable_exp_abs_mul_const {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-a * |t|) * c) := by
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp [abs_of_pos (show (0 : ℝ) < t from ht)]
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Iio (0 : ℝ)) := by
    have h : IntegrableOn (fun t : ℝ => Real.exp (-a * |-t|)) (Iio (0 : ℝ)) := by
      simpa only [Set.neg_Ioi, neg_zero] using hpos.comp_neg
    exact h.congr_fun (fun t _ => by simp [abs_neg]) measurableSet_Iio
  have hall : Integrable (fun t : ℝ => Real.exp (-a * |t|)) := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ))]
    refine integrableOn_union.mpr ⟨hpos, ?_⟩
    rw [Set.compl_Ioi, integrableOn_Iic_iff_integrableOn_Iio]
    exact hneg
  exact hall.mul_const c

private lemma integral_exp_abs_cos_shift {a : ℝ} (ha : 0 < a) (d u : ℝ) :
    (∫ t : ℝ, Real.exp (-a * |t|) * Real.cos (d * (u + t))) =
      (2 * a / (a ^ 2 + d ^ 2)) * Real.cos (d * u) := by
  have hsplit : ∀ t : ℝ, Real.exp (-a * |t|) * Real.cos (d * (u + t)) =
      Real.cos (d * u) * (Real.exp (-a * |t|) * Real.cos (d * t)) -
      Real.sin (d * u) * (Real.exp (-a * |t|) * Real.sin (d * t)) := by
    intro t
    rw [mul_add, Real.cos_add]
    ring
  have hint_c : Integrable (fun t : ℝ => Real.exp (-a * |t|) * Real.cos (d * t)) := by
    refine (integrable_exp_abs_mul_const ha 1).mono'
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (-a * |t|) * Real.cos (d * t))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hint_s : Integrable (fun t : ℝ => Real.exp (-a * |t|) * Real.sin (d * t)) := by
    refine (integrable_exp_abs_mul_const ha 1).mono'
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (-a * |t|) * Real.sin (d * t))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  simp_rw [hsplit]
  rw [integral_sub (hint_c.const_mul _) (hint_s.const_mul _),
      integral_const_mul, integral_const_mul, integral_exp_abs_cos ha d,
      integral_exp_abs_sin ha d, mul_zero, sub_zero, mul_comm]

private lemma integrable_exp_abs_D {a : ℝ} (ha : 0 < a) (Z : ZetaZeroEnumeration) (T u : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-a * |t|) * D_fn Z T (u + t)) := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-a * |t|) * D_fn Z T (u + t)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      ((D_fn_continuous Z T).comp (continuous_const.add continuous_id))
  refine (integrable_exp_abs_mul_const ha (((posNum Z T).card : ℝ) ^ 2)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (D_fn_nonneg Z T _))]
  exact mul_le_mul_of_nonneg_left (D_fn_le Z T _) (Real.exp_pos _).le

private lemma F1_eq_integral_D (Z : ZetaZeroEnumeration) (T L : ℝ) :
    F1 Z T L = ∫ t : ℝ, Real.exp (-2 * |t|) * D_fn Z T (L + t) := by
  have hterm_int : ∀ m n : ℕ,
      Integrable (fun t : ℝ => Real.exp (-2 * |t|) *
        Real.cos (((Z.zero m).im - (Z.zero n).im) * (L + t))) := by
    intro m n
    have hc : Continuous (fun t : ℝ => Real.exp (-2 * |t|) *
        Real.cos (((Z.zero m).im - (Z.zero n).im) * (L + t))) := by fun_prop
    refine (integrable_exp_abs_mul_const (a := 2) (by norm_num) 1).mono'
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  unfold D_fn
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum_real _ _ fun m _ => integrable_finset_sum_real _ _ fun n _ => hterm_int m n]
  unfold F1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finset_sum_real _ _ fun n _ => hterm_int m n]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_exp_abs_cos_shift (a := 2) (by norm_num)]
  norm_num

private lemma F2_eq_two_mul_integral_D (Z : ZetaZeroEnumeration) (T u : ℝ) :
    F2 Z T u = 2 * ∫ t : ℝ, Real.exp (-4 * |t|) * D_fn Z T (u + t) := by
  have hterm_int : ∀ m n : ℕ,
      Integrable (fun t : ℝ => Real.exp (-4 * |t|) *
        Real.cos (((Z.zero m).im - (Z.zero n).im) * (u + t))) := by
    intro m n
    have hc : Continuous (fun t : ℝ => Real.exp (-4 * |t|) *
        Real.cos (((Z.zero m).im - (Z.zero n).im) * (u + t))) := by fun_prop
    refine (integrable_exp_abs_mul_const (a := 4) (by norm_num) 1).mono'
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  unfold D_fn
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum_real _ _ fun m _ => integrable_finset_sum_real _ _ fun n _ => hterm_int m n]
  unfold F2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finset_sum_real _ _ fun n _ => hterm_int m n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_exp_abs_cos_shift (a := 4) (by norm_num)]
  ring

private lemma F2_abs_eq (Z : ZetaZeroEnumeration) (T u : ℝ) : F2 Z T |u| = F2 Z T u := by
  unfold F2
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu, mul_neg, Real.cos_neg]

private lemma integral_exp_tail_compl (N : ℕ) :
    (∫ t in (Icc (-(N : ℝ)) (N : ℝ))ᶜ, Real.exp (-2 * |t|)) = Real.exp (-2 * (N : ℝ)) := by
  have hcompl : (Icc (-(N : ℝ)) (N : ℝ))ᶜ = Iio (-(N : ℝ)) ∪ Ioi (N : ℝ) := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases h1 : t < -(N : ℝ)
      · exact Or.inl h1
      · push Not at h1
        exact Or.inr (lt_of_not_ge fun h2 => h ⟨h1, h2⟩)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Iio (-(N : ℝ))) (Ioi (N : ℝ)) := Set.disjoint_left.mpr fun t h1 h2 => by
    have : t < -(N : ℝ) := h1
    have : (N : ℝ) < t := h2
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hint := integrable_exp_abs_mul_const (a := 2) (by norm_num) 1
  simp only [mul_one] at hint
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hpos : (∫ t in Ioi (N : ℝ), Real.exp (-2 * |t|)) = Real.exp (-2 * (N : ℝ)) / 2 := by
    have heq : ∀ t ∈ Ioi (N : ℝ), Real.exp (-2 * |t|) = Real.exp ((-2 : ℝ) * t) := by
      intro t ht
      have h0 : 0 ≤ t := (Nat.cast_nonneg N).trans (le_of_lt ht)
      rw [abs_of_nonneg h0]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_exp_mul_Ioi (by norm_num) (N : ℝ)]
    ring
  have hneg : (∫ t in Iio (-(N : ℝ)), Real.exp (-2 * |t|)) = Real.exp (-2 * (N : ℝ)) / 2 := by
    rw [← integral_Iic_eq_integral_Iio]
    have h := integral_comp_neg_Ioi (f := fun t : ℝ => Real.exp (-2 * |t|)) (c := (N : ℝ))
    simp only [abs_neg] at h
    rw [← h, hpos]
  linarith

private lemma F1_le_F2_shifts (Z : ZetaZeroEnumeration) (L T : ℝ) (N : ℕ)
    (hN : ((posNum Z T).card : ℝ) ^ 2 * Real.exp (-2 * (N : ℝ)) ≤ 1) :
    F1 Z T L ≤ 1 + (Real.exp 6 / 2) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)| := by
  rw [F1_eq_integral_D]
  have hint1 := integrable_exp_abs_D (a := 2) (by norm_num) Z T L
  rw [← integral_add_compl (s := Icc (-(N : ℝ)) (N : ℝ)) measurableSet_Icc hint1]
  -- Tail outside [-N, N]
  have htail : (∫ t in (Icc (-(N : ℝ)) (N : ℝ))ᶜ, Real.exp (-2 * |t|) * D_fn Z T (L + t)) ≤ 1 := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-2 * |t|) * ((posNum Z T).card : ℝ) ^ 2)
        (Icc (-(N : ℝ)) (N : ℝ))ᶜ :=
      (integrable_exp_abs_mul_const (a := 2) (by norm_num) (((posNum Z T).card : ℝ) ^ 2)).integrableOn
    calc
      (∫ t in (Icc (-(N : ℝ)) (N : ℝ))ᶜ, Real.exp (-2 * |t|) * D_fn Z T (L + t))
        ≤ ∫ t in (Icc (-(N : ℝ)) (N : ℝ))ᶜ, Real.exp (-2 * |t|) * ((posNum Z T).card : ℝ) ^ 2 :=
          setIntegral_mono_on hint1.integrableOn hdom measurableSet_Icc.compl
            fun t _ => mul_le_mul_of_nonneg_left (D_fn_le Z T _) (Real.exp_pos _).le
      _ = (∫ t in (Icc (-(N : ℝ)) (N : ℝ))ᶜ, Real.exp (-2 * |t|)) * ((posNum Z T).card : ℝ) ^ 2 :=
          integral_mul_const _ _
      _ = ((posNum Z T).card : ℝ) ^ 2 * Real.exp (-2 * (N : ℝ)) := by
          rw [integral_exp_tail_compl]; ring
      _ ≤ 1 := hN
  -- Body on [-N, N]
  have hkern_pt : ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ),
      Real.exp (-2 * |t|) ≤ Real.exp 6 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Real.exp (-2 * |(k : ℝ)|) * Real.exp (-4 * |t - (k : ℝ)|) := by
    intro t ht
    let k0 : ℤ := ⌊t⌋
    have hk0_mem : k0 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by exact_mod_cast ht.1), ?_⟩
      have hlt : t < ((N : ℤ) : ℝ) + 1 := by push_cast; linarith [ht.2]
      exact Int.floor_le_iff.mpr hlt
    have hdiff : |t - (k0 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
      linarith [Int.lt_floor_add_one t]
    have hk0_abs : |(k0 : ℝ)| ≤ |t| + 1 := by
      have h1 := abs_sub_le (k0 : ℝ) t 0
      rw [sub_zero, sub_zero, abs_sub_comm] at h1
      linarith
    have hsingle : Real.exp (-2 * |t|) ≤
        Real.exp 6 * (Real.exp (-2 * |(k0 : ℝ)|) * Real.exp (-4 * |t - (k0 : ℝ)|)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    refine hsingle.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact Finset.single_le_sum
      (f := fun k : ℤ => Real.exp (-2 * |(k : ℝ)|) * Real.exp (-4 * |t - (k : ℝ)|))
      (fun _ _ => by positivity) hk0_mem
  have hterm_int : ∀ k : ℤ,
      Integrable (fun t : ℝ =>
        Real.exp (-2 * |(k : ℝ)|) * (Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t))) := by
    intro k
    have h := ((integrable_exp_abs_D (a := 4) (by norm_num) Z T (L + (k : ℝ))).comp_sub_right
      (k : ℝ)).const_mul (Real.exp (-2 * |(k : ℝ)|))
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    congr 3
    ring
  have hsum_int : Integrable (fun t : ℝ => Real.exp 6 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Real.exp (-2 * |(k : ℝ)|) * (Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t))) :=
    (integrable_finset_sum_real _ _ fun k _ => hterm_int k).const_mul _
  have hbody : (∫ t in Icc (-(N : ℝ)) (N : ℝ), Real.exp (-2 * |t|) * D_fn Z T (L + t)) ≤
      (Real.exp 6 / 2) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)| := by
    calc
      (∫ t in Icc (-(N : ℝ)) (N : ℝ), Real.exp (-2 * |t|) * D_fn Z T (L + t))
        ≤ ∫ t in Icc (-(N : ℝ)) (N : ℝ), Real.exp 6 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Real.exp (-2 * |(k : ℝ)|) * (Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t)) := by
          refine setIntegral_mono_on hint1.integrableOn hsum_int.integrableOn measurableSet_Icc
            fun t ht => ?_
          have h := mul_le_mul_of_nonneg_right (hkern_pt t ht) (D_fn_nonneg Z T (L + t))
          rw [mul_assoc, Finset.sum_mul] at h
          refine h.trans_eq ?_
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∫ t : ℝ, Real.exp 6 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Real.exp (-2 * |(k : ℝ)|) * (Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t)) :=
          setIntegral_le_integral hsum_int (Filter.Eventually.of_forall fun t =>
            mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ =>
              mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (D_fn_nonneg Z T _))))
      _ = Real.exp 6 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Real.exp (-2 * |(k : ℝ)|) *
              (∫ t : ℝ, Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t)) := by
          rw [integral_const_mul, integral_finset_sum_real _ _ fun k _ => hterm_int k]
          congr 1
          refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      _ = (Real.exp 6 / 2) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)| := by
          have hshift : ∀ k : ℤ,
              (∫ t : ℝ, Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t)) =
                F2 Z T |L + (k : ℝ)| / 2 := by
            intro k
            have h := integral_sub_right_eq_self (μ := volume)
              (fun u : ℝ => Real.exp (-4 * |u|) * D_fn Z T ((L + (k : ℝ)) + u)) (k : ℝ)
            have hrew : (fun t : ℝ => Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t)) =
                fun t : ℝ => Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T ((L + (k : ℝ)) + (t - (k : ℝ))) := by
              ext t; congr 2; ring
            rw [hrew, h, F2_abs_eq, F2_eq_two_mul_integral_D]
            ring
          simp_rw [hshift]
          rw [show (Real.exp 6 / 2) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)| =
            Real.exp 6 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              Real.exp (-2 * |(k : ℝ)|) * (F2 Z T |L + (k : ℝ)| / 2) by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring]
  linarith

private def wt (k : ℤ) : ℝ := Real.exp (-2 * |(k : ℝ)|)

private lemma wt_pos (k : ℤ) : 0 < wt k := Real.exp_pos _

private lemma translated :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℤ) (x : ℝ),
      ∑ k ∈ s, Real.exp (-2 * |x - (k : ℝ)|) ≤ C := by
  let u := fun k : ℤ => Real.exp (-|(k : ℝ)|)
  have hu : Summable u := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [u, abs_of_nonneg] using Real.summable_exp_neg_nat
  have hu0 : 0 ≤ ∑' k, u k := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨Real.exp 1 * (∑' k, u k) + 1, by positivity, fun s x => ?_⟩
  let m : ℤ := ⌊x⌋
  have hm : |x - (m : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]
  calc
    _ ≤ ∑ k ∈ s, Real.exp 1 * u (k-m) := by
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp [u]
      rw [← Real.exp_add, Int.cast_sub]
      apply Real.exp_le_exp.mpr
      have h := abs_sub_le (k : ℝ) x (m : ℝ)
      rw [abs_sub_comm (k : ℝ) x] at h
      linarith [abs_nonneg (x - (k : ℝ))]
    _ = Real.exp 1 * ∑ j ∈ s.image (fun k => k-m), u j := by
      rw [Finset.sum_image (fun _ _ _ _ he => sub_left_inj.mp he), Finset.mul_sum]
    _ ≤ Real.exp 1 * (∑' k, u k) :=
      mul_le_mul_of_nonneg_left (hu.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ ≤ _ := by linarith

private lemma kernel_sum (C : ℝ) (s : Finset ℤ)
    (hc : ∀ x : ℝ, ∑ k ∈ s, Real.exp (-2 * |x - (k : ℝ)|) ≤ C)
    {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    ∑ k ∈ s, wt k * Real.exp (-4 * |t - (|L + (k : ℝ)|)|) ≤
      2 * C * Real.exp (-2 * |t-L|) := by
  calc
    _ ≤ ∑ k ∈ s, (Real.exp (-2 * |t-L-(k:ℝ)|) + Real.exp (-2 * |-t-L-(k:ℝ)|)) *
          Real.exp (-2 * |t-L|) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have htri : |t-L| ≤ |t - (|L + (k : ℝ)|)| + |(k : ℝ)| := by
        refine (abs_sub_le t |L + (k : ℝ)| L).trans (add_le_add le_rfl ?_)
        simpa only [abs_of_nonneg hL, add_sub_cancel_left] using
          abs_abs_sub_abs_le_abs_sub (L + (k : ℝ)) L
      calc
        _ ≤ Real.exp (-2 * |t - (|L + (k : ℝ)|)|) * Real.exp (-2 * |t-L|) := by
          unfold wt
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rcases le_total 0 (L + (k:ℝ)) with h | h
          · rw [abs_of_nonneg h, ← sub_sub]
            exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [abs_of_nonpos h, show t - -(L + (k:ℝ)) = -(-t-L-(k:ℝ)) by ring, abs_neg]
            exact le_add_of_nonneg_left (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, two_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add (hc _) (hc _)) (Real.exp_pos _).le

private lemma shifted_integral (C : ℝ) (s : Finset ℤ)
    (hc : ∀ x : ℝ, ∑ k ∈ s, Real.exp (-2 * |x - (k : ℝ)|) ≤ C)
    {L h : ℝ} (hL : 0 ≤ L) (h2 : Integrable (G 2 L h))
    (h4 : ∀ a : ℝ, 0 ≤ a → Integrable (G 4 a h)) :
    ∑ k ∈ s, wt k * (∫ t : ℝ, G 4 |L + (k : ℝ)| h t) ≤
      2 * C * (∫ t : ℝ, G 2 L h t) := by
  let H := fun (k : ℤ) (t : ℝ) => wt k * G 4 |L + (k : ℝ)| h t
  have hH : ∀ k ∈ s, Integrable (H k) :=
    fun k _ => (h4 _ (abs_nonneg _)).const_mul _
  calc
    _ = ∫ t : ℝ, ∑ k ∈ s, H k t := by
      rw [integral_finset_sum_real _ _ hH]
      exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
    _ ≤ ∫ t : ℝ, 2 * C * G 2 L h t := by
      refine integral_mono (integrable_finset_sum_real _ _ hH) (h2.const_mul _) fun t => ?_
      have hb := mul_le_mul_of_nonneg_right (kernel_sum C s hc hL t)
        (show 0 ≤ Real.exp (-t) * (delta h t)^2 by positivity)
      rw [Finset.sum_mul] at hb
      simpa only [H, G, sub_eq_add_neg, Real.exp_add, mul_assoc] using hb
    _ = _ := integral_const_mul _ _

private lemma shifted_V {C : ℝ} (hC : 0 < C) (s : Finset ℤ)
    (hc : ∀ x : ℝ, ∑ k ∈ s, Real.exp (-2 * |x - (k : ℝ)|) ≤ C)
    {T L : ℝ} (hT : 2 ≤ T) (hL : 0 ≤ L) :
    ∑ k ∈ s, wt k * V T |L + (k : ℝ)| ≤
      2 * C * ((Real.log (T+3))^2 * (1 + T * Real.exp (-2*L))) := by
  have h0 : ∑ k ∈ s, wt k ≤ C := by simpa [wt] using hc 0
  have h1 : ∑ k ∈ s, wt k * Real.exp (-4 * |L + (k:ℝ)|) ≤
      2 * C * Real.exp (-2 * L) := by
    simpa only [zero_sub, abs_neg, abs_abs, abs_of_nonneg hL] using kernel_sum C s hc hL 0
  calc
    _ = (Real.log (T+3))^2 * ((∑ k ∈ s, wt k) +
          T * ∑ k ∈ s, wt k * Real.exp (-4 * |L + (k:ℝ)|)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by unfold V; ring
    _ ≤ (Real.log (T+3))^2 * (2 * C + T * (2 * C * Real.exp (-2 * L))) :=
      mul_le_mul_of_nonneg_left (add_le_add (by linarith)
        (mul_le_mul_of_nonneg_left h1 (by linarith))) (sq_nonneg _)
    _ = _ := by ring

theorem shift (Z : ZetaZeroEnumeration) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ T L : ℝ, 2 ≤ T → 0 ≤ L →
      Integrable (G 2 L (1/T)) →
      (∀ a : ℝ, 0 ≤ a → Integrable (G 4 a (1/T))) →
      (∀ a : ℝ, 0 ≤ a →
        F2 Z T a ≤ B * (T^2 * (∫ t : ℝ, G 4 a (1/T) t) + V T a)) →
      F1 Z T L ≤ C * (T^2 * (∫ t : ℝ, G 2 L (1/T) t) +
        (Real.log (T+3))^2 * (1 + T * Real.exp (-2*L))) := by
  obtain ⟨C, hC, hc⟩ := translated
  refine ⟨1 + Real.exp 6 / 2 * (B * (2*C)), by positivity, ?_⟩
  intro T L hT hL h2 h4 hf
  -- Pick cutoff N so M^2 * exp(-2N) ≤ 1
  let M : ℝ := ((posNum Z T).card : ℝ)
  let N : ℕ := ⌈Real.log (M ^ 2 + 1)⌉₊ + 1
  have hN : M ^ 2 * Real.exp (-2 * (N : ℝ)) ≤ 1 := by
    have hM1 : 1 ≤ M ^ 2 + 1 := by linarith [sq_nonneg M]
    have hlog_le : Real.log (M ^ 2 + 1) ≤ (N : ℝ) := by
      dsimp only [N]
      have h1 : Real.log (M ^ 2 + 1) ≤ (⌈Real.log (M ^ 2 + 1)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast; linarith
    have h2N : Real.log (M ^ 2 + 1) ≤ 2 * (N : ℝ) := by
      linarith [Real.log_nonneg hM1]
    have hexp_ge : M ^ 2 + 1 ≤ Real.exp (2 * (N : ℝ)) := by
      rw [← Real.exp_log (by linarith : 0 < M ^ 2 + 1)]
      exact Real.exp_le_exp.mpr h2N
    rw [show -2 * (N : ℝ) = -(2 * (N : ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_one (Real.exp_pos _)]
    linarith
  have hshift := F1_le_F2_shifts Z L T N hN
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let W := (Real.log (T+3))^2 * (1 + T * Real.exp (-2*L))
  let Y := T^2 * (∫ t : ℝ, G 2 L (1/T) t) + W
  have hT0 : 0 ≤ T := by linarith
  have hY : 1 ≤ Y := by
    have hlog : 1 ≤ Real.log (T+3) := by
      rw [Real.le_log_iff_exp_le (by linarith : 0 < T+3)]
      linarith [Real.exp_one_lt_d9]
    have hW : 1 ≤ W :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hlog)
        (le_add_of_nonneg_right (by positivity))
    have hG : 0 ≤ ∫ t : ℝ, G 2 L (1/T) t :=
      integral_nonneg fun t => by unfold G; positivity
    exact hW.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hG))
  have hsum : ∑ k ∈ s, wt k * F2 Z T |L + (k : ℝ)| ≤ B * (2*C) * Y := by
    calc
      _ ≤ ∑ k ∈ s, wt k * (B * (T^2 * (∫ t : ℝ, G 4 |L + (k : ℝ)| (1/T) t)
            + V T |L + (k : ℝ)|)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (hf _ (abs_nonneg _)) (wt_pos k).le
      _ = B * (T^2 * (∑ k ∈ s, wt k * (∫ t : ℝ, G 4 |L + (k : ℝ)| (1/T) t)) +
            ∑ k ∈ s, wt k * V T |L + (k : ℝ)|) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ B * (T^2 * (2 * C * (∫ t : ℝ, G 2 L (1/T) t)) + 2 * C * W) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
          (shifted_integral C s (hc s) hL h2 h4) (sq_nonneg _))
          (shifted_V hC s (hc s) hT hL)) hB.le
      _ = _ := by dsimp only [Y]; ring
  refine hshift.trans ((add_le_add hY (mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ Real.exp 6 / 2))).trans_eq ?_)
  change Y + Real.exp 6 / 2 * (B * (2*C) * Y) = _ * Y
  ring

end StepZ
