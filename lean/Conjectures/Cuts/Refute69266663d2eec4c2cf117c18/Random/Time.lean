import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Quartets

/- On the time segment, each unequal product contributes at most twice
the reciprocal of its logarithmic separation. -/

open Finset MeasureTheory
noncomputable section
namespace Annulus.Random

variable {T : ℝ} {q : Quad}

lemma log_gap_lt {a b K : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ K) :
    1 ≤ (K:ℝ) * (Real.log b - Real.log a) := by
  have h₁ : (0:ℝ) < a := by exact_mod_cast ha
  have h₂ : (0:ℝ) < b := by exact_mod_cast ha.trans hab
  have h₃ : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  have h₄ : (b:ℝ) ≤ K := by exact_mod_cast hb
  have h₅ := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [Real.log_div h₁.ne' h₂.ne'] at h₅
  have hh := mul_le_mul_of_nonneg_right h₅ h₂.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h₂.ne'] at hh
  have he := Real.log_le_log h₁ (by linarith : (a:ℝ) ≤ b)
  nlinarith

lemma log_gap {a b K : ℕ} (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ K)
    (hb' : b ≤ K) (hne : a ≠ b) :
    1 ≤ (K:ℝ) * |Real.log a - Real.log b| := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [abs_sub_comm]
    exact (log_gap_lt ha h hb').trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  · exact (log_gap_lt hb h ha').trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

lemma phase_integral {d K : ℝ} (ht : 0 < T) (hg : 1 ≤ K * |d|) :
    ‖∫ t in Jmid T, e (t*d)‖ ≤ 2*K := by
  have hd : d ≠ 0 := by intro h; norm_num [h] at hg
  have he (t : ℝ) : e (t*d) = Complex.exp ((Complex.I * (d:ℂ)) * (t:ℂ)) := by
    unfold e; push_cast; congr 1; ring
  simp_rw [he]
  rw [Jmid,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : 4*T/3 ≤ 5*T/3),
    integral_exp_mul_complex (by exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hd)),
    norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [div_le_iff₀ (abs_pos.mpr hd)]
  refine (norm_sub_le _ _).trans ?_
  rw [← he,← he,e_norm,e_norm]
  linarith

def diag (q : Quad) : ℂ := if positiveTerm q = negativeTerm q then 1 else 0

lemma time_error (ht : 0 < T) (hq : q ∈ quads T) :
    ‖(∫ t in Jmid T, qPhase q t) - ((T/3:ℝ):ℂ) * diag q‖ ≤ 2 * (N T:ℝ)^4 := by
  by_cases hh : positiveTerm q = negativeTerm q
  · have hz (t : ℝ) : qPhase q t = 1 := by simp [qPhase,hh,e]
    simp_rw [hz]
    have hvol : volume.real (Jmid T) = T/3 := by
      rw [Jmid,Real.volume_real_Icc,max_eq_left (by linarith)]
      ring
    rw [setIntegral_const,hvol,diag,ite_eq_left hh,Complex.real_smul,sub_self,norm_zero]
    positivity
  · rw [diag,ite_eq_right hh,mul_zero,sub_zero]
    have hg := log_gap (qbox hq).1.pos (qbox hq).2.pos (qsize hq).1 (qsize hq).2 hh
    push_cast at hg
    exact phase_integral ht hg

lemma cont_short (f W : ℝ → ℝ) (T h a : ℝ) :
    Continuous (fun t => shortWave f W h T t a) := by
  unfold shortWave
  have := e_cont
  fun_prop

lemma cont_phase (q : Quad) : Continuous (qPhase q) := by
  unfold qPhase
  exact e_cont.comp (by fun_prop)

lemma integrated (f W : ℝ → ℝ) (h T a : ℝ) :
    ((∫ t in Jmid T, ‖shortWave f W h T t a‖^4 : ℝ) : ℂ) =
    ∑ q ∈ quads T, term q (coeff f W h T a) * ∫ t in Jmid T, qPhase q t := by
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow,expand_time]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun q _ => ((cont_phase q).const_mul _).integrableOn_Icc

lemma weight_bdd (f W : ℝ → ℝ) (hf : Test f) (hw : Local W) :
    ∃ D : ℝ, 0 < D ∧ ∀ T h a : ℝ, ∀ i ∈ rows T, ‖coeff f W h T a i‖ ≤ D := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1:ℝ) 1)).exists_bound_of_continuousOn
    hf.1.continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1:ℝ) 1)).exists_bound_of_continuousOn
    hw.smooth.diff.continuous.continuousOn
  have hf' (x : ℝ) : |f x| ≤ |C|+1 := by
    by_cases h : f x = 0
    · simp [h]; positivity
    · have hh := hC x ((smooth_test hf).supp h)
      rw [Real.norm_eq_abs] at hh
      linarith [le_abs_self C]
  have hw' (x : ℝ) : |W x| ≤ |B|+1 := by
    by_cases h : W x = 0
    · simp [h]; positivity
    · have hh := hB x (hw.smooth.supp h)
      rw [Real.norm_eq_abs] at hh
      linarith [le_abs_self B]
  refine ⟨(|C|+1)*(|B|+1),by positivity,?_⟩
  intro T h a i hi
  have hm : |(ArithmeticFunction.moebius i.1 : ℝ)| ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or i.1 with H|H|H <;> simp [H]
  have hl : 1 ≤ Real.sqrt i.1 * Real.sqrt i.2 := by
    have hm : (1:ℝ) ≤ i.1 := by exact_mod_cast (mem_Icc.mp (mem_product.mp hi).1).1
    have hn : (1:ℝ) ≤ i.2 := by exact_mod_cast (mem_Icc.mp (mem_product.mp hi).2).1
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hm) (Real.one_le_sqrt.mpr hn)
  simp only [coeff,weight,Complex.norm_real,Real.norm_eq_abs,abs_div]
  rw [abs_of_pos (by linarith : 0 < Real.sqrt i.1 * Real.sqrt i.2)]
  refine (div_le_self (abs_nonneg _) hl).trans ?_
  rw [abs_mul,abs_mul]
  exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hm).trans (hf' _)) (hw' _)
    (abs_nonneg _) (by positivity)

lemma short_comparison {f W : ℝ → ℝ} {D : ℝ}
    (hD : ∀ T h a : ℝ, ∀ i ∈ rows T, ‖coeff f W h T a i‖ ≤ D)
    (ht : 0 < T) (h a : ℝ) :
    (∫ t in Jmid T, ‖shortWave f W h T t a‖^4) ≤
      T/3 * ‖avg T (fun draw => (‖sample f W h T a draw‖ : ℂ)^4)‖ + 2*D^4*(N T:ℝ)^12 := by
  let c := coeff f W h T a
  have hstep (q : Quad) (hq : q ∈ quads T) : ‖term q c‖ ≤ D^4 := by
    simp only [quads,mem_product] at hq
    rw [term,norm_mul,norm_mul,norm_mul,norm_star,norm_star]
    have hd := (norm_nonneg _).trans (hD T h a _ hq.1.1)
    rw [show D^4 = D*D*D*D by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hD T h a _ hq.1.1)
      (hD T h a _ hq.1.2) (norm_nonneg _) hd) (hD T h a _ hq.2.1)
      (norm_nonneg _) (by positivity)) (hD T h a _ hq.2.2) (norm_nonneg _) (by positivity)
  let err (q : Quad) := (∫ t in Jmid T, qPhase q t) - ((T/3:ℝ):ℂ) * diag q
  have herr : ‖∑ q ∈ quads T, term q c * err q‖ ≤ 2*D^4*(N T:ℝ)^12 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => D^4 * (2 * (N T:ℝ)^4)) fun q hq => ?_).trans ?_)
    · rw [norm_mul]
      exact mul_le_mul (hstep q hq) (time_error ht hq) (norm_nonneg _) (by positivity)
    · rw [sum_const,quads_card,nsmul_eq_mul,Nat.cast_pow]
      exact le_of_eq (by ring)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,integrated,expand_model]
  have iden :
      (∑ q ∈ quads T, term q c * ∫ t in Jmid T, qPhase q t) =
      ((T/3:ℝ):ℂ) * (∑ q ∈ quads T, term q c * diag q) + ∑ q ∈ quads T, term q c * err q := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun q _ => by unfold err; ring
  rw [iden]
  refine (norm_add_le _ _).trans (add_le_add ?_ herr)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < T/3)]
  exact le_rfl

end Annulus.Random
