import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Resonance.Spectral
import Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

open MeasureTheory Filter
noncomputable section

/- Two integrations by parts give a common bound for the nontrivial zeros, the
trivial zeros and the pole at one. Cosine minus i times sine selects one phase. -/
namespace Annulus.Resonance

open scoped ContDiff FourierTransform SchwartzMap ArithmeticFunction.vonMangoldt
open AM110Seed AnalyticNumberTheory.RiemannZeta

lemma compact_cast {B : ℝ → ℝ} (hc : HasCompactSupport B) :
    HasCompactSupport (fun x => (B x : ℂ)) := by
  exact hc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)

lemma int_lap {B : ℝ → ℝ} (hb : Continuous B) (hc : HasCompactSupport B) (z : ℂ) :
    Integrable (fun a : ℝ => (B a:ℂ) * Complex.exp (z*(a:ℂ))) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) ((compact_cast hc).mul_right (f' := fun a : ℝ => Complex.exp (z*(a:ℂ))))

lemma lap_ibp {B : ℝ → ℝ} (hb : ContDiff ℝ ∞ B) (hc : HasCompactSupport B) (z : ℂ) :
    lap B z * z = -lap (deriv B) z := by
  have hb' := contDiff_infty_iff_deriv.mp hb
  let g : ℝ → ℂ := fun a => Complex.exp (z * (a:ℂ))
  have hD (a : ℝ) : HasDerivAt g (g a * z) a := by
    have he : HasDerivAt (fun x : ℝ => z * (x:ℂ)) z a := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := a)).const_mul z
    simpa [g, mul_comm] using he.cexp
  have hd (a : ℝ) : HasDerivAt (fun x => (B x:ℂ)) ((deriv B a : ℝ) : ℂ) a :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a (hb'.1 a).hasDerivAt
  have hi := int_lap hb.continuous hc z
  have hi' : Integrable (fun a => (B a:ℂ) * (g a * z)) := by
    simpa only [g,mul_assoc] using hi.mul_const z
  unfold lap
  rw [← integral_mul_const]
  simp_rw [mul_assoc]
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => (B x:ℂ)) (u' := fun x => ((deriv B x : ℝ) : ℂ))
    (v := g) (v' := fun a => g a*z) (fun a _ => hd a) (fun a _ => hD a) hi'
    (int_lap hb'.2.continuous hc.deriv z) hi

lemma lap_decay {B : ℝ → ℝ} (hb : ContDiff ℝ ∞ B)
    (hs : Function.support B ⊆ Set.Icc (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      ‖lap B z‖ * ‖z‖^2 ≤ C * Real.exp (max 0 z.re) := by
  have hc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have hd := (contDiff_infty_iff_deriv.mp hb).2
  have hd' := (contDiff_infty_iff_deriv.mp hd).2
  let R := deriv (deriv B)
  have hr : Function.support R ⊆ Set.Icc (0:ℝ) 1 :=
    support_deriv_subset.trans (tsupport_deriv_subset.trans (closure_minimal hs isClosed_Icc))
  have hi : Integrable (fun a => ‖R a‖) :=
    (hd'.continuous.integrable_of_hasCompactSupport hc.deriv.deriv).norm
  have hnn : 0 ≤ ∫ a : ℝ, ‖R a‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨(∫ a, ‖R a‖) + 1,by positivity,fun z => ?_⟩
  have he : lap B z * z^2 = lap R z := by
    rw [sq,← mul_assoc,lap_ibp hb hc,neg_mul,lap_ibp hd hc.deriv,neg_neg]
  rw [← norm_pow, ← norm_mul, he]
  calc
    _ ≤ ∫ a, ‖R a‖ * Real.exp (max 0 z.re) := by
      refine norm_integral_le_of_norm_le (hi.mul_const _) (Eventually.of_forall fun a => ?_)
      rw [norm_mul,Complex.norm_real,Complex.norm_exp,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      by_cases ha : R a = 0
      · simp [ha]
      have h := hr ha
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      calc
        z.re * a ≤ max 0 z.re * a := mul_le_mul_of_nonneg_right (le_max_right _ _) h.1
        _ ≤ max 0 z.re := mul_le_of_le_one_right (le_max_left _ _) h.2
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

lemma compare {F : ℝ → ℝ} (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hz : F 0 = 0) (Z : ZetaZeroEnumeration) :
    Summable (fun n => physicalPole F (Z.zero n)) ∧
    Summable (fun n => physicalPole F (trivialZetaZero n)) ∧
    (∑' n, primeTerm F n) = physicalPole F 1 -
      (∑' n, physicalPole F (Z.zero n)) - ∑' n, physicalPole F (trivialZetaZero n) := by
  have hsm : ContDiff ℝ ∞ (lineWeight F) :=
    (Complex.ofRealCLM.contDiff.comp hf).mul
      ((contDiff_const (c := (3/2:ℂ))).mul Complex.ofRealCLM.contDiff).cexp
  have hco : HasCompactSupport (lineWeight F) :=
    (compact_cast hc).mul_right (f' := fun u : ℝ => Complex.exp ((3/2:ℂ)*(u:ℂ)))
  let S := hco.toSchwartzMap hsm
  let U : 𝓢(ℝ, ℂ) := 𝓕⁻ S
  have he : linefun F = (U : ℝ → ℂ) := by
    funext t
    rw [linefun_eq]
    exact congrFun (SchwartzMap.fourierInv_coe S).symm t
  have hi : Integrable (linefun F) := by rw [he]; exact U.integrable
  obtain ⟨C₀,h₀,b₀⟩ := U.decay 0 0
  obtain ⟨C₂,h₂,b₂⟩ := U.decay 2 0
  refine AM110Tent.compare_L1 Z hsm.continuous S.integrable hi hz
    (2*(C₀+C₂)) (by positivity) ?_
  intro t
  rw [he, le_div_iff₀ (by positivity)]
  have h1 : ‖U t‖ ≤ C₀ := by simpa using b₀ t
  have h2 : |t|^2 * ‖U t‖ ≤ C₂ := by simpa [Real.norm_eq_abs] using b₂ t
  nlinarith only [h1,h2,mul_nonneg (sq_nonneg (1-|t|)) (norm_nonneg (U t))]

def modCos (B : ℝ → ℝ) (L t u : ℝ) := B (u/L) * Real.cos (t*u)
def modSin (B : ℝ → ℝ) (L t u : ℝ) := B (u/L) * Real.sin (t*u)
def pole (B : ℝ → ℝ) (L t : ℝ) (w : ℂ) : ℂ :=
  lap B ((w-1/2-(t:ℂ)*Complex.I)*(L:ℂ))

lemma scaled_support {B : ℝ → ℝ} (hs : Function.support B ⊆ Set.Ioc (0:ℝ) 1)
    {L : ℝ} (hl : 0 < L) (g : ℝ → ℝ) :
    Function.support (fun u => B (u/L) * g u) ⊆ Set.Ioc (0:ℝ) L := by
  intro u hu
  have hh := hs (show B (u/L) ≠ 0 from fun he => hu (by simp [he]))
  exact ⟨(div_pos_iff_of_pos_right hl).mp hh.1, (div_le_one hl).mp hh.2⟩

lemma scaled_compact {B : ℝ → ℝ} (hs : Function.support B ⊆ Set.Ioc (0:ℝ) 1)
    {L : ℝ} (hl : 0 < L) (g : ℝ → ℝ) :
    HasCompactSupport (fun u => B (u/L) * g u) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((scaled_support hs hl g).trans Set.Ioc_subset_Icc_self)

lemma cos_sin_phase (r : ℝ) :
    (Real.cos r : ℂ) - Complex.I * (Real.sin r : ℂ) = e (-r) := by
  rw [e,mul_comm Complex.I ((-r:ℝ):ℂ),Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
  push_cast
  ring

lemma pole_comb {B : ℝ → ℝ} (hb : ContDiff ℝ ∞ B)
    (hs : Function.support B ⊆ Set.Ioc (0:ℝ) 1)
    {L : ℝ} (hl : 0 < L) (t : ℝ) (w : ℂ) :
    physicalPole (modCos B L t) w - Complex.I * physicalPole (modSin B L t) w =
      (L : ℂ) * pole B L t w := by
  have hcos : Continuous (modCos B L t) := by have := hb.continuous; unfold modCos; fun_prop
  have hsin : Continuous (modSin B L t) := by have := hb.continuous; unfold modSin; fun_prop
  have ic := int_lap hcos (scaled_compact hs hl (fun u => Real.cos (t*u))) (w-1/2)
  have is' := int_lap hsin (scaled_compact hs hl (fun u => Real.sin (t*u))) (w-1/2)
  let F : ℝ → ℂ := fun a => (B a:ℂ) * Complex.exp ((w-1/2-(t:ℂ)*Complex.I)*(L:ℂ)*(a:ℂ))
  have hf : (∫ u : ℝ, F (u/L)) = (L:ℂ) * pole B L t w := by
    rw [Measure.integral_comp_div,abs_of_pos hl,Complex.real_smul]
    rfl
  unfold physicalPole
  rw [← integral_const_mul, ← integral_sub ic.integrableOn (is'.integrableOn.const_mul _), ← hf]
  have hs0 (u : ℝ) (hu : u ∉ Set.Ioi (0:ℝ)) : F (u/L) = 0 := by
    have hB : B (u/L) = 0 := by
      by_contra hh
      exact hu ((div_pos_iff_of_pos_right hl).mp (hs hh).1)
    simp [F,hB]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs0]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only [modCos,modSin,F]
  rw [show (w-1/2-(t:ℂ)*Complex.I)*(L:ℂ)*((u/L:ℝ):ℂ) =
    (w-1/2)*(u:ℂ) + Complex.I*((-(t*u):ℝ):ℂ) by
      have hL : (L:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      push_cast
      field_simp
      ring,
    Complex.exp_add,← e,← cos_sin_phase]
  push_cast
  ring

lemma prime_comb {B : ℝ → ℝ} {L : ℝ} (t : ℝ) (n : ℕ) :
    primeTerm (modCos B L t) n - Complex.I * primeTerm (modSin B L t) n =
      ((Λ n * B (Real.log n/L) / Real.sqrt n : ℝ):ℂ) * e (-t*Real.log n) := by
  by_cases hn : n = 0
  · simp [hn,primeTerm]
  rw [primeTerm,primeTerm,ite_eq_right hn,ite_eq_right hn,neg_mul,← cos_sin_phase]
  unfold modCos modSin
  push_cast
  ring

end Annulus.Resonance

/- Apply the explicit formula to the two real modulations. The log-scale factor
from the change of variables divides the prime coefficients. -/
namespace Annulus.Resonance

open scoped ContDiff ArithmeticFunction.vonMangoldt
open AM110Seed AnalyticNumberTheory.RiemannZeta

def poly (T : ℝ) (a : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, (a n:ℂ) * e (-t*Real.log n)

def primeCoeff (B : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  Λ n * B (x T n) / Real.sqrt n / Real.log T

lemma beyond_floor {T : ℝ} (ht : 1 < T) {n : ℕ} (hn : n ≠ 0)
    (h : n ∉ Finset.Icc 1 ⌊T⌋₊) : 1 < x T n := by
  have hlt : ⌊T⌋₊ < n := by rw [Finset.mem_Icc] at h; omega
  have hT : 0 < T := by linarith
  exact (one_lt_div (Real.log_pos ht)).mpr
    (Real.log_lt_log hT ((Nat.floor_lt hT.le).mp hlt))

lemma prime_trunc {F : ℝ → ℝ} {T : ℝ} (ht : 1 < T)
    (hs : Function.support F ⊆ Set.Ioc (0:ℝ) (Real.log T)) :
    (∑' n, primeTerm F n) = ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, primeTerm F n := by
  refine tsum_eq_sum fun n hn => ?_
  by_cases h : n = 0
  · simp [h,primeTerm]
  have hx := beyond_floor ht h hn
  have hf : F (Real.log n) = 0 := by
    by_contra he
    exact hx.not_ge ((div_le_one (Real.log_pos ht)).mpr (hs he).2)
  simp [primeTerm,hf]

lemma pole_tsum {B : ℝ → ℝ} (hb : ContDiff ℝ ∞ B)
    (hs : Function.support B ⊆ Set.Ioc (0:ℝ) 1)
    {L : ℝ} (hl : 0 < L) (t : ℝ) (R : ℕ → ℂ)
    (h₁ : Summable fun n => physicalPole (modCos B L t) (R n))
    (h₂ : Summable fun n => physicalPole (modSin B L t) (R n)) :
    Summable (fun n => pole B L t (R n)) ∧
    (∑' n, physicalPole (modCos B L t) (R n)) -
      Complex.I * (∑' n, physicalPole (modSin B L t) (R n)) =
      (L:ℂ) * ∑' n, pole B L t (R n) := by
  have hs' : Summable fun n => (L:ℂ) * pole B L t (R n) := by
    simpa only [pole_comb hb hs hl] using h₁.sub (h₂.mul_left Complex.I)
  constructor
  · have hl' : (L:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    simpa only [← mul_assoc,inv_mul_cancel₀ hl',one_mul] using hs'.mul_left (L:ℂ)⁻¹
  · rw [← tsum_mul_left,← h₁.tsum_sub (h₂.mul_left Complex.I),← tsum_mul_left]
    exact tsum_congr fun n => pole_comb hb hs hl t (R n)

lemma scaled_prime_poly {B : ℝ → ℝ} {T : ℝ} (ht : 1 < T) (t : ℝ) :
    (Real.log T:ℂ) * poly T (primeCoeff B T) t =
      (∑ n ∈ Finset.Icc 1 ⌊T⌋₊, primeTerm (modCos B (Real.log T) t) n) -
      Complex.I * ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, primeTerm (modSin B (Real.log T) t) n := by
  have hl := Real.log_pos ht
  rw [poly,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [prime_comb, primeCoeff, x, Complex.ofReal_div, ← mul_assoc,
    mul_div_cancel₀ _ (by exact_mod_cast hl.ne' : (Real.log T:ℂ) ≠ 0)]

set_option maxHeartbeats 1800000 in
lemma explicit_formula (Z : ZetaZeroEnumeration) {B : ℝ → ℝ} (hb : ContDiff ℝ ∞ B)
    (hs : Function.support B ⊆ Set.Ioc (0:ℝ) 1) {T : ℝ} (ht : 1 < T) (t : ℝ) :
    Summable (fun n => pole B (Real.log T) t (Z.zero n)) ∧
    Summable (fun n => pole B (Real.log T) t (trivialZetaZero n)) ∧
    poly T (primeCoeff B T) t = pole B (Real.log T) t 1 -
      (∑' n, pole B (Real.log T) t (Z.zero n)) -
      ∑' n, pole B (Real.log T) t (trivialZetaZero n) := by
  let L := Real.log T
  have hl : 0 < L := Real.log_pos ht
  have hc : ContDiff ℝ ∞ (modCos B L t) := by unfold modCos; fun_prop
  have hi : ContDiff ℝ ∞ (modSin B L t) := by unfold modSin; fun_prop
  have hcs : Function.support (modCos B L t) ⊆ Set.Ioc (0:ℝ) L :=
    scaled_support hs hl (fun u => Real.cos (t*u))
  have his : Function.support (modSin B L t) ⊆ Set.Ioc (0:ℝ) L :=
    scaled_support hs hl (fun u => Real.sin (t*u))
  have hcz : modCos B L t 0 = 0 := not_not.mp fun h => (lt_irrefl _) (hcs h).1
  have hiz : modSin B L t 0 = 0 := not_not.mp fun h => (lt_irrefl _) (his h).1
  obtain ⟨hcZ,hcR,hcE⟩ := compare hc
    (scaled_compact hs hl (fun u => Real.cos (t*u))) hcz Z
  obtain ⟨hiZ,hiR,hiE⟩ := compare hi
    (scaled_compact hs hl (fun u => Real.sin (t*u))) hiz Z
  obtain ⟨hsZ,heZ⟩ := pole_tsum hb hs hl t Z.zero hcZ hiZ
  obtain ⟨hsR,heR⟩ := pole_tsum hb hs hl t trivialZetaZero hcR hiR
  refine ⟨hsZ,hsR,?_⟩
  apply mul_left_cancel₀ (show (L:ℂ) ≠ 0 by exact_mod_cast hl.ne')
  rw [scaled_prime_poly ht,← prime_trunc ht hcs,← prime_trunc ht his,hcE,hiE,
    mul_sub (L:ℂ),mul_sub (L:ℂ),← heZ,← heR,← pole_comb hb hs hl t 1]
  ring

end Annulus.Resonance

/- Outside the retained slab, the distance to Jmid is at least T/3. A Cauchy sum
over all zeros is sufficient once the two log-scale factors have been extracted. -/
namespace Annulus.Resonance

open AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks

def slab (Z : ZetaZeroEnumeration) (T : ℝ) : Finset ℕ :=
  (posNum Z (2*T)).filter (fun n => T < (Z.zero n).im)

lemma outside {Z : ZetaZeroEnumeration} {T t : ℝ} (ht : 3 ≤ T) (hm : t ∈ Jmid T)
    {n : ℕ} (hn : n ∉ slab Z T) : 1 ≤ |(Z.zero n).im - t| := by
  rw [slab,Finset.mem_filter,mem_posNum_iff] at hn
  have hl := hm.1
  have hu := hm.2
  rcases le_or_gt (Z.zero n).im T with h|h
  · exact (show 1 ≤ -((Z.zero n).im-t) by linarith).trans (neg_le_abs _)
  · have h' : 2*T < (Z.zero n).im := lt_of_not_ge fun he => hn ⟨⟨by linarith,he⟩,h⟩
    exact (show 1 ≤ (Z.zero n).im-t by linarith).trans (le_abs_self _)

lemma pole_zero_bound {B : ℝ → ℝ} {C L t : ℝ} (hl : 0 < L)
    (hb : ∀ z : ℂ, ‖AM110Seed.lap B z‖ * ‖z‖^2 ≤ C * Real.exp (max 0 z.re))
    {w : ℂ} (hw : w.re = 1/2) (hd : 1 ≤ |w.im-t|) :
    ‖pole B L t w‖ ≤ (5*C/L^2) * (1 / (4+(w.im-t)^2)) := by
  let z := (w-1/2-(t:ℂ)*Complex.I)*(L:ℂ)
  have hre : z.re = 0 := by simp [z,hw]
  have him : z.im = (w.im-t)*L := by simp [z]
  have he := hb z
  rw [hre,max_self,Real.exp_zero,mul_one] at he
  have hsq : (4+(w.im-t)^2)*L^2 ≤ 5 * ‖z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,hre,him]
    have h : 1 ≤ (w.im-t)^2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hd 2
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg L)]
  change ‖AM110Seed.lap B z‖ ≤ _
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  nlinarith only [he,mul_le_mul_of_nonneg_left hsq (norm_nonneg (AM110Seed.lap B z))]

def invSeries : ℝ := ∑' n : ℕ, (1:ℝ)/((n:ℝ)+1)^2

lemma invSeries_nonneg : 0 ≤ invSeries := tsum_nonneg fun _ => by positivity

lemma pole_triv_bound {B : ℝ → ℝ} {C L : ℝ} (hl : 0 < L)
    (hb : ∀ z : ℂ, ‖AM110Seed.lap B z‖ * ‖z‖^2 ≤ C * Real.exp (max 0 z.re)) (t : ℝ) :
    ‖∑' n, pole B L t (trivialZetaZero n)‖ ≤ (C/L^2) * invSeries := by
  have hsum : Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)^2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      Nat.succ_injective
    exact h.congr fun n => by simp [Function.comp,Nat.cast_succ]
  refine tsum_of_norm_bounded (hsum.hasSum.mul_left (C/L^2)) fun n => ?_
  let z := (trivialZetaZero n-1/2-(t:ℂ)*Complex.I)*(L:ℂ)
  have hre : z.re = -(2*(n:ℝ)+5/2)*L := by
    have h0 : (trivialZetaZero n-1/2-(t:ℂ)*Complex.I).re = -(2*(n:ℝ)+5/2) := by
      simp [trivialZetaZero]
      ring
    unfold z
    rw [Complex.mul_re,h0,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hneg : z.re ≤ 0 := by rw [hre,neg_mul]; exact neg_nonpos.mpr (by positivity)
  have he := hb z
  rw [max_eq_left hneg,Real.exp_zero,mul_one] at he
  have hz : ((n:ℝ)+1)*L ≤ ‖z‖ := by
    refine le_trans ?_ ((neg_le_abs z.re).trans (Complex.abs_re_le_norm z))
    rw [hre,neg_mul,neg_neg]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) hl.le
  change ‖AM110Seed.lap B z‖ ≤ _
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  have hs := pow_le_pow_left₀ (by positivity) hz 2
  nlinarith only [he,mul_le_mul_of_nonneg_left hs (norm_nonneg (AM110Seed.lap B z))]

lemma pole_one_bound {B : ℝ → ℝ} {C T t : ℝ} (ht : 1 < T)
    (hm : t ∈ Jmid T) (hc : 0 < C)
    (hb : ∀ z : ℂ, ‖AM110Seed.lap B z‖ * ‖z‖^2 ≤ C * Real.exp (max 0 z.re)) :
    ‖pole B (Real.log T) t 1‖ ≤ C/(Real.log T)^2 := by
  let L := Real.log T
  let z := ((1:ℂ)-1/2-(t:ℂ)*Complex.I)*(L:ℂ)
  have hT : 0 < T := by linarith
  have hl : 0 < L := Real.log_pos ht
  have hre : z.re = L/2 := by simp [z]; ring
  have him : z.im = -t*L := by simp [z]
  have he : ‖AM110Seed.lap B z‖ * ‖z‖^2 ≤ C * T^2 := by
    refine (hb z).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    rw [hre,max_eq_right (by positivity),show T^2 = Real.exp L ^2 by rw [Real.exp_log hT],
      ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by norm_num; linarith)
  have hz : T*L ≤ ‖z‖ := by
    refine le_trans ?_ ((neg_le_abs z.im).trans (Complex.abs_im_le_norm z))
    rw [him,neg_mul,neg_neg]
    exact mul_le_mul_of_nonneg_right (by linarith [hm.1]) hl.le
  change ‖AM110Seed.lap B z‖ ≤ C/L^2
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hT)
  nlinarith only [he,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz 2)
    (norm_nonneg (AM110Seed.lap B z))]

lemma tsum_band_error {F : ℕ → ℂ} (hf : Summable F) (s : Finset ℕ)
    {g : ℕ → ℝ} (hg : Summable g) (hn : ∀ i, 0 ≤ g i)
    (he : ∀ i, i ∉ s → ‖F i‖ ≤ g i) :
    ‖(∑' i, F i) - ∑ i ∈ s, F i‖ ≤ ∑' i, g i := by
  let I : ℕ → ℂ := fun n => if n ∈ s then F n else 0
  have hi : Summable I := summable_of_ne_finset_zero (s := s) fun n h => ite_eq_right h
  have hsum : (∑' i, I i) = ∑ i ∈ s, F i := by
    rw [tsum_eq_sum (s := s) (fun n h => ite_eq_right h)]
    exact Finset.sum_congr rfl fun n h => ite_eq_left h
  rw [← hsum,← hf.tsum_sub hi]
  refine tsum_of_norm_bounded hg.hasSum fun i => ?_
  by_cases h : i ∈ s
  · simpa [I,h] using hn i
  · simpa [I,h] using he i h

lemma zero_tail (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ P : ℝ, 0 < P ∧ ∀ T : ℝ, 3 ≤ T → ∀ t ∈ Jmid T, ∀ B : ℝ → ℝ, ∀ C : ℝ, 0 < C →
    (∀ z : ℂ, ‖AM110Seed.lap B z‖ * ‖z‖^2 ≤ C * Real.exp (max 0 z.re)) →
    Summable (fun n => pole B (Real.log T) t (Z.zero n)) →
    ‖(∑' n, pole B (Real.log T) t (Z.zero n)) -
      ∑ n ∈ slab Z T, pole B (Real.log T) t (Z.zero n)‖ ≤ P*C/Real.log T := by
  obtain ⟨P,hp,hZ⟩ := zero_cauchy_sum_le Z rh
  refine ⟨10*P,by positivity,?_⟩
  intro T ht t hm B C hc hb hsum
  obtain ⟨hi,hu⟩ := hZ t
  have hT : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hlog : Real.log (|t|+3) ≤ 2*Real.log T := by
    rw [abs_of_nonneg (by linarith [hm.1] : 0 ≤ t),two_mul,← Real.log_mul hT.ne' hT.ne']
    exact Real.log_le_log (by linarith [hm.1]) (by nlinarith [hm.2])
  refine (tsum_band_error hsum (slab Z T) (hi.mul_left (5*C/(Real.log T)^2))
    (fun _ => by positivity) (fun i h => pole_zero_bound hl hb
      (AM110Seed.root_re rh (Z.mem_strip i)) (outside ht hm h))).trans ?_
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left hlog hp.le)) (by positivity)).trans_eq
    (by field_simp; ring)

end Annulus.Resonance

/- The enumeration and the finite set agree after weighting by multiplicity.
For fixed smooth spectrum the resulting approximation is uniform on Jmid. -/
namespace Annulus.Resonance

open scoped ContDiff
open AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks

lemma slab_sum (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) {T : ℝ}
    {G : Finset ℝ} (ht : 0 ≤ T) (hg : Complete T G) (F : ℝ → ℂ) :
    (∑ n ∈ slab Z T, F (Z.zero n).im) = ∑ y ∈ G, (mult y:ℂ) * F y := by
  have he : G = ZeroWindows.band rh T := ZeroWindows.complete_unique hg
    (ZeroWindows.band_complete rh ht)
  rw [he,slab,ZeroWindows.band,Finset.sum_filter,Finset.sum_filter]
  simpa only [nsmul_eq_mul,mul_ite,mul_zero,mult,AM110Seed.ord,rho,AM110Seed.critPt] using
    posNum_sum_eq_full Z rh (AM110Seed.positiveOrdinates_spec rh (2*T))
      (fun y => if T < y then F y else 0)

lemma slab_wave (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) {T h : ℝ}
    {G : Finset ℝ} (ht : 0 ≤ T) (hg : Complete T G) (hh : 0 < h)
    {V : ℝ → ℝ} (hs : Function.support V ⊆ subband) (t : ℝ) :
    (∑ n ∈ slab Z T, pole (profile h V) (Real.log T) t (Z.zero n)) = ZWave G h T t V := by
  let F : ℝ → ℂ := fun y => ∫ a : ℝ, (profile h V a:ℂ) * e (u T t y * a)
  rw [z_integral hh hs]
  refine Eq.trans ?_ (slab_sum Z rh ht hg F)
  refine Finset.sum_congr rfl fun n _ => ?_
  have he : Z.zero n = 1/2 + ((Z.zero n).im:ℂ)*Complex.I :=
    (AM110Seed.critPt_eta (AM110Seed.root_re rh (Z.mem_strip n))).symm
  unfold pole AM110Seed.lap F
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only [e,u]
  congr 2
  rw [he]
  push_cast
  simp [Complex.mul_im]
  ring

lemma profile_pos_support {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.001)
    {V : ℝ → ℝ} (hs : Function.support V ⊆ subband) :
    Function.support (profile h V) ⊆ Set.Ioc (0:ℝ) 1 := by
  intro a ha
  have h := profile_supp hh hs ha
  exact ⟨by linarith [h.1],h.2⟩

lemma wave_error {A P Q R S : ℂ} (he : P = Q-R-S) :
    ‖A+P‖ ≤ ‖Q‖ + ‖R-A‖ + ‖S‖ := by
  rw [he,show A+(Q-R-S) = Q-(R-A)-S by ring]
  exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)

set_option maxHeartbeats 1200000 in
theorem smooth_asymptotic (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.001)
    {V : ℝ → ℝ} (hv : ContDiff ℝ ∞ V) (hs : Function.support V ⊆ subband)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ G : Finset ℝ, Complete T G → ∀ t ∈ Jmid T,
    ‖ZWave G h T t V + poly T (primeCoeff (profile h V) T) t‖ ≤ δ := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨P,hp,hout⟩ := zero_tail Z rh
  have hb := profile_smooth hv h
  have hpos := profile_pos_support hh hu hs
  obtain ⟨C,hc,hdec⟩ := lap_decay hb (hpos.trans Set.Ioc_subset_Icc_self)
  filter_upwards [eventually_ge_atTop 3,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop ((C+P*C+C*invSeries)/δ)] with T ht hl hlarge
  intro G hg t hm
  have ht' : 1 < T := by linarith
  have ht0 : 0 ≤ T := by linarith
  have hl' := Real.log_pos ht'
  obtain ⟨hz,_,he⟩ := explicit_formula Z hb hpos ht' t
  have hout' := hout T ht t hm _ C hc hdec hz
  rw [slab_wave Z rh ht0 hg hh hs t] at hout'
  refine (wave_error he).trans ((add_le_add
    (add_le_add (pole_one_bound ht' hm hc hdec) hout') (pole_triv_bound hl' hdec t)).trans ?_)
  have h1 := div_le_div_of_nonneg_left hc.le hl' (show Real.log T ≤ (Real.log T)^2 by nlinarith)
  calc
    _ ≤ C/Real.log T + P*C/Real.log T + C/Real.log T * invSeries := add_le_add
      (add_le_add_left h1 _) (mul_le_mul_of_nonneg_right h1 invSeries_nonneg)
    _ = (C+P*C+C*invSeries)/Real.log T := by ring
    _ ≤ δ := (div_le_iff₀ hl').mpr (by linarith [(div_le_iff₀ hd).mp hlarge])

end Annulus.Resonance
