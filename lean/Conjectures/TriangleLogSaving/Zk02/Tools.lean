import Conjectures.TriangleLogSaving.Zk02.Defs

/- Adapted from allezgavin’s ZE01.Normalize. Exponential majorants and moment integrability adapted from Ze01.Convolve
   and xiao-qiu-qiu's TriangleLogSaving.Zd04.Positive.Regular and .Result. -/
noncomputable section
open MeasureTheory
open ZE
namespace StableZ

def nExp (t : ℝ) : ℝ := Real.exp (-|t|)

lemma nExpMass : (∫ t : ℝ, nExp t) = 2 := by
  unfold nExp
  rw [integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero, mul_one]

lemma nExpInt : Integrable nExp := by
  apply Integrable.of_integral_ne_zero
  rw [nExpMass]
  norm_num

variable {f g : ℝ → ℝ}

lemma nStrip {s : ℂ} (hs : zero s) (j : ℕ) (x : ℝ) :
    ‖(x : ℂ)^j * Complex.exp ((s-1/2)*x)‖ ≤
      4^j * (j.factorial : ℝ) * Real.exp (3*|x|/4) := by
  have hr : ((s-1/2) * (x : ℂ)).re ≤ |x|/2 := by
    have ha : |s.re-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show (s-1/2).re = s.re-1/2 by norm_num]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg x)]
  have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hp := Real.pow_div_factorial_le_exp (x := |x|/4) (by positivity) j
  rw [div_pow, div_le_iff₀ hfac, div_le_iff₀ (by positivity)] at hp
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  refine (mul_le_mul hp (Real.exp_le_exp.mpr hr) (Real.exp_pos _).le (by positivity)).trans ?_
  rw [show 3*|x|/4 = |x|/4 + |x|/2 by ring, Real.exp_add]
  exact le_of_eq (by ring)

def nMom (f : ℝ → ℝ) (s : ℂ) (j : ℕ) (x : ℝ) :=
  (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x

lemma nMomInt (hf : fast 1 f) {s : ℂ} (hs : zero s) (j : ℕ) :
    Integrable (nMom f s j) := by
  obtain ⟨C,hC,h⟩ := hf.2
  have hc : Continuous (nMom f s j) := by
    have := hf.1
    unfold nMom
    fun_prop
  let A := 4^j * (j.factorial : ℝ)
  refine ((nExpInt.comp_div (R := 4) (by norm_num)).const_mul (A*C)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [nMom, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul (nStrip hs j x) (h x) (abs_nonneg _) (by positivity)).trans ?_
  dsimp only [nExp, A]
  rw [mul_mul_mul_comm, ← Real.exp_add, abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact le_of_eq (by congr 2; ring)

lemma nSlow {a b : ℝ} (h : b ≤ a) (hf : fast a f) : fast b f := by
  obtain ⟨C,hC,hf'⟩ := hf.2
  refine ⟨hf.1,C,hC,fun x => (hf' x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right h (abs_nonneg _)))) hC.le

lemma nSum (hf : fast 2 f) (hg : fast 2 g) : fast 2 (fun x => f x + g x) := by
  obtain ⟨C,hC,h⟩ := hf.2
  obtain ⟨D,hD,i⟩ := hg.2
  refine ⟨hf.1.add hg.1,C+D,by positivity,fun x => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h x) (i x))

lemma nMul {a : ℝ} (ha : 0 < a) (hf : fast 2 f) : fast 2 (fun x => a * f x) := by
  obtain ⟨C,hC,h⟩ := hf.2
  refine ⟨continuous_const.mul hf.1,a*C,by positivity,fun x => ?_⟩
  rw [abs_mul, abs_of_pos ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) ha.le

lemma nJsum (hf : fast 2 f) (hg : fast 2 g) {s : ℂ} (hs : zero s)
    (j : ℕ) : J (fun x => f x + g x) s j = J f s j + J g s j := by
  refine Eq.trans ?_ (integral_add
    (nMomInt (nSlow (by norm_num) hf) hs j) (nMomInt (nSlow (by norm_num) hg) hs j))
  unfold J
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [Complex.ofReal_add, mul_add]

lemma nJmul (a : ℝ) (s : ℂ) (j : ℕ) :
    J (fun x => a * f x) s j = a * J f s j := by
  rw [J, J, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [Complex.ofReal_mul, mul_left_comm]

lemma nInt (hf : fast 2 f) : Integrable f := by
  obtain ⟨C,_,h⟩ := (nSlow (by norm_num : (1:ℝ) ≤ 2) hf).2
  exact (nExpInt.const_mul C).mono' hf.1.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [nExp] using h x)

lemma nCostInt (hf : fast 2 f) :
    Integrable (fun x : ℝ => Real.cosh (x/2) * f x) := by
  obtain ⟨C,hC,h⟩ := hf.2
  have := hf.1
  refine (nExpInt.const_mul C).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos _)]
  have hm : Real.cosh (x/2) ≤ Real.exp |x| := by
    rw [Real.cosh_eq]
    have h1 := Real.exp_le_exp.mpr (show x/2 ≤ |x| by linarith [le_abs_self x, abs_nonneg x])
    have h2 := Real.exp_le_exp.mpr (show -(x/2) ≤ |x| by linarith [neg_le_abs x, abs_nonneg x])
    linarith
  refine (mul_le_mul hm (h x) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
  dsimp only [nExp]
  rw [mul_left_comm, ← Real.exp_add, show |x| + -(2 * |x|) = -|x| by ring]

lemma nCostBound {k : ℝ → ℝ} (hk : fast 2 k)
    (hf : fast 2 f) (hg : fast 2 g) (a : ℝ)
    (h : ∀ x, k x ≤ f x + a * g x) : cost k ≤ cost f + a * cost g := by
  unfold cost
  rw [← integral_const_mul, ← integral_add (nCostInt hf) ((nCostInt hg).const_mul a)]
  refine integral_mono (nCostInt hk) ((nCostInt hf).add ((nCostInt hg).const_mul a)) ?_
  intro x
  change Real.cosh (x/2) * k x ≤ Real.cosh (x/2) * f x + a * (Real.cosh (x/2) * g x)
  rw [mul_left_comm a, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h x) (Real.cosh_pos _).le

end StableZ
