import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Resonance.Polynomials

open MeasureTheory Filter
noncomputable section

/- At every contributing prime the Möbius divisor sum equals one. Higher prime
powers cost a bounded amount before division by log T, by Chebyshev’s estimate. -/
namespace Annulus.Resonance

open Finset
open scoped ArithmeticFunction.vonMangoldt

def mainTerm (V W : ℝ → ℝ) (h T : ℝ) (n : ℕ) : ℝ :=
  (-profile h V (x T n) * profile h W (x T n)) * (Λ n / n)

lemma mobius_prime_power {f : ℝ → ℝ} (hf : Test f) (T : ℝ)
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    mobiusSum f T (p^k) = 1 - f (x T p) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [mobiusSum,Nat.sum_divisors_prime_pow hp,sum_range_succ',sum_range_succ']
  have h0 : (∑ j ∈ range k, (ArithmeticFunction.moebius (p^(j+1+1)):ℝ) *
      f (x T (p^(j+1+1)))) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega),ite_eq_right (by omega)]
    simp
  rw [h0,pow_zero,pow_one,ArithmeticFunction.moebius_apply_prime hp]
  have hx : x T 1 = 0 := by simp [x]
  simp [hx,hf.2.2]
  ring

lemma dot_eq (f V W : ℝ → ℝ) {T : ℝ} (ht : 1 < T) (h : ℝ) :
    -(Real.log T) * dot T (primeCoeff (profile h V) T) (longCoeff f W h T) =
    ∑ n ∈ Icc 1 ⌊T⌋₊, mainTerm V W h T n * mobiusSum f T n := by
  have hl := Real.log_pos ht
  rw [dot,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  let a := profile h V (x T n)
  let b := profile h W (x T n)
  let c := mobiusSum f T n
  change -Real.log T * (Λ n * a / Real.sqrt n / Real.log T * (c*b / Real.sqrt n)) =
    -a*b*(Λ n/n)*c
  calc
    _ = -a*b*(Λ n/(Real.sqrt n)^2)*c := by
      rw [← mul_assoc,neg_mul,mul_div_cancel₀ _ hl.ne']
      ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]

lemma window_core {W : ℝ → ℝ} (hw : Window W) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 0.0001 ∧ ∀ z : ℝ, 0.5-r ≤ z → z ≤ 0.5+r → 0.5 ≤ W z := by
  obtain ⟨d,hd,he⟩ := Metric.continuousAt_iff.mp
    (hw.1.continuous.continuousAt (x := (0.5:ℝ))) (0.5:ℝ) (by norm_num)
  let r := min (d/2) 0.0001
  have hr : 0 < r := by unfold r; positivity
  have hrd : r ≤ d/2 := min_le_left _ _
  refine ⟨r,hr,min_le_right _ _,fun z hz hz' => ?_⟩
  have hx : dist z 0.5 < d := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hy := he hx
  rw [Real.dist_eq,hw.2.2.2,abs_lt] at hy
  linarith [hy.1]

lemma main_nonneg {V W : ℝ → ℝ} (hw : Window W)
    (hv : ∀ z ∈ innerBand, V z ≤ -0.005) (h T : ℝ) (n : ℕ) :
    0 ≤ mainTerm V W h T n := by
  have hw0 : 0 ≤ profile h W (x T n) := hw.2.2.1 _
  by_cases h0 : profile h W (x T n) = 0
  · simp [mainTerm,h0]
  have hv' : profile h V (x T n) ≤ -0.005 := hv _ (hw.2.1 h0)
  exact mul_nonneg (mul_nonneg (by linarith) hw0) (by positivity)

lemma main_lower {V W : ℝ → ℝ} (hw : Window W)
    (hv : ∀ z ∈ innerBand, V z ≤ -0.005) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 0.0001)
    (hw' : ∀ z : ℝ, 0.5-r ≤ z → z ≤ 0.5+r → 0.5 ≤ W z)
    {h T : ℝ} (hh : 0 < h) (hu : h ≤ 0.001) (ht : 1 < T) :
    0.004*r*h*Real.log T - 0.02 ≤ ∑ n ∈ Icc 1 ⌊T⌋₊, mainTerm V W h T n := by
  let a := 1-(0.5+r)*h
  let b := 1-(0.5-r)*h
  have ha : 0 ≤ a := by unfold a; nlinarith
  have hb : b ≤ 1 := by unfold b; nlinarith
  have hab : a ≤ b := by unfold a b; nlinarith
  calc
    _ = 0.002*((b-a)*Real.log T - 10) := by unfold a b; ring
    _ ≤ 0.002 * (∑ n ∈ block T a b, Λ n / (n:ℝ)) :=
      mul_le_mul_of_nonneg_left (block_mass ht ha hab) (by norm_num)
    _ ≤ ∑ n ∈ block T a b, mainTerm V W h T n := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hl,hu⟩ := block_x ht hn
      let z := (1-x T n)/h
      have h1 : 0.5-r ≤ z := (le_div_iff₀ hh).mpr (by dsimp [b] at hu; linarith)
      have h2 : z ≤ 0.5+r := (div_le_iff₀ hh).mpr (by dsimp [a] at hl; linarith)
      have h3 := hw' z h1 h2
      have h4 := hv z ⟨by linarith,by linarith⟩
      change _ ≤ (-V z * W z) * (Λ n / n)
      exact mul_le_mul_of_nonneg_right (by nlinarith only [h3,h4]) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (block_sub ht hb)
      (fun n _ _ => main_nonneg hw hv h T n)

lemma prime_correction {f V W : ℝ → ℝ} (hf : Test f) (hw : Window W)
    {D F R : ℝ} (hd : 0 < D) (hF : 0 < F) (hR : 0 < R)
    (hf' : ∀ z, |f z| ≤ F) (hw' : ∀ z, |W z| ≤ R) (hv' : ∀ z, |V z| ≤ D)
    (hv : ∀ z ∈ innerBand, V z ≤ -0.005)
    {h T : ℝ} (hh : 0 < h) (hu : h ≤ 0.001) (ht : 1 < T)
    {n : ℕ} (hn : n ∈ Icc 1 ⌊T⌋₊) :
    mainTerm V W h T n - mainTerm V W h T n * mobiusSum f T n ≤
      (F*D*R/Real.sqrt T) * (if ¬n.Prime then Λ n else 0) := by
  have hpos : 0 ≤ (F*D*R/Real.sqrt T) * (if ¬n.Prime then Λ n else 0) := by
    split_ifs <;> positivity
  by_cases h0 : profile h W (x T n) = 0
  · simpa [mainTerm,h0] using hpos
  by_cases hn' : Λ n = 0
  · simp [mainTerm,hn']
  let z := (1-x T n)/h
  have hz : z ∈ innerBand := hw.2.1 h0
  have hx : x T n ≥ 0.5 := by
    have hz1 : (1-x T n)/h ≤ 1 := by change z ≤ _; linarith [hz.2]
    linarith [(div_le_iff₀ hh).mp hz1]
  by_cases hp : n.Prime
  · have hfn : f (x T n) = 0 := by
      by_contra he
      linarith [(hf.2.1 he).2]
    have hc : mobiusSum f T n = 1 := by
      simpa [hfn] using mobius_prime_power hf T hp (k := 1) (by decide)
    simpa [hc] using hpos
  have hc : 1 - mobiusSum f T n ≤ F := by
    obtain ⟨p,k,hp',hk,hpk⟩ := (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn')
    rw [← hpk,mobius_prime_power hf T hp' hk,sub_sub_cancel]
    exact (le_abs_self _).trans (hf' _)
  have hn0 := pos_cast hn
  have hT : 0 < T := by linarith
  have hs := above_sqrt hh hu ht hn0 (by change z ≤ _; linarith [hz.2])
  have hmain : mainTerm V W h T n ≤ D*R*(Λ n / Real.sqrt T) := by
    have h1 : -V z ≤ D := (neg_le_abs _).trans (hv' z)
    have h2 : W z ≤ R := (le_abs_self _).trans (hw' z)
    have h3 := mul_le_mul h1 h2 (hw.2.2.1 z) hd.le
    exact mul_le_mul h3 (div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
      (by positivity) hs) (by positivity) (by positivity)
  rw [ite_eq_left hp]
  calc
    _ = mainTerm V W h T n * (1-mobiusSum f T n) := by ring
    _ ≤ mainTerm V W h T n * F := mul_le_mul_of_nonneg_left hc (main_nonneg hw hv h T n)
    _ ≤ D*R*(Λ n / Real.sqrt T)*F := mul_le_mul_of_nonneg_right hmain hF.le
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
theorem diagonal {f W : ℝ → ℝ} (hf : Test f) (hw : Window W) :
    ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h ≤ 0.001 →
    ∀ V : ℝ → ℝ, Continuous V → Function.support V ⊆ subband →
    (∀ z ∈ innerBand, V z ≤ -0.005) →
    ∀ᶠ T : ℝ in atTop,
    dot T (primeCoeff (profile h V) T) (longCoeff f W h T) ≤ -(d*h) := by
  obtain ⟨r,hr,hr',hcore⟩ := window_core hw
  obtain ⟨F,hF,hf'⟩ := test_bound hf
  obtain ⟨R,hR,hw'⟩ := window_bound hw
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨0.002*r,by positivity,?_⟩
  intro h hh hu V hc hs hv
  obtain ⟨D,hd,hv'⟩ := bounded_on_interval hc hs
  let K := F*D*R
  have hK : 0 < K := by unfold K; positivity
  have h₀ : 0 < 0.002*r*h := by positivity
  filter_upwards [eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop ((0.02+K*C)/(0.002*r*h))] with T ht hlarge
  have hl := Real.log_pos ht
  have ht0 : 0 < T := by linarith
  have hmain := main_lower hw hv hr hr' hcore hh hu ht
  have hsum := sum_le_sum (s := Icc 1 ⌊T⌋₊)
    (fun _ hn => prime_correction hf hw hd hF hR hf' hw' hv' hv hh hu ht hn)
  rw [sum_sub_distrib,← dot_eq f V W ht h,← mul_sum,← sum_filter] at hsum
  have hcorr : (K/Real.sqrt T) * (∑ n ∈ Icc 1 ⌊T⌋₊ with ¬n.Prime, Λ n) ≤ K*C := by
    rw [icc_eq,← Chebyshev.psi_sub_theta_eq_sum_not_prime]
    exact (mul_le_mul_of_nonneg_left (hC T) (by positivity)).trans_eq (by field_simp)
  have hdiff := hsum.trans hcorr
  apply le_of_mul_le_mul_right _ hl
  linarith only [hdiff,hmain,(div_le_iff₀ h₀).mp hlarge]

end Annulus.Resonance

/- Choose a smooth spectrum with the same support and error small compared with h.
Only the height threshold depends on this choice. The final constants are uniform. -/
namespace Annulus.Resonance

lemma cross_small {U F : ℝ → ℂ} (hu : Continuous U) (hf : Continuous F)
    {T B A ε : ℝ} (he : 0 < ε)
    (h₁ : (∫ t in Jmid T, ‖U t‖^2) ≤ B*ε^2*T)
    (h₂ : (∫ t in Jmid T, ‖F t‖^2) ≤ A*T) :
    ‖cross T U F‖ ≤ ε*(B+A)*T := by
  have hi : IntegrableOn (fun t => ‖U t‖^2) (Jmid T) := (hu.norm.pow 2).integrableOn_Icc
  have hj : IntegrableOn (fun t => ‖F t‖^2) (Jmid T) := (hf.norm.pow 2).integrableOn_Icc
  apply le_of_mul_le_mul_left _ he
  rw [cross,← Real.norm_of_nonneg he.le,← Complex.norm_real,← norm_mul,← integral_const_mul]
  calc
    _ ≤ ∫ t in Jmid T, ‖U t‖^2 + ε^2 * ‖F t‖^2 := by
      refine norm_integral_le_of_norm_le (hi.add (hj.const_mul _))
        (Eventually.of_forall fun t => ?_)
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg he.le,norm_star]
      nlinarith only [sq_nonneg (‖U t‖ - ε*‖F t‖),sq_nonneg ‖U t‖,
        sq_nonneg (ε*‖F t‖)]
    _ ≤ _ := by
      rw [integral_add hi (hj.const_mul _),integral_const_mul]
      rw [Complex.norm_real,Real.norm_of_nonneg he.le]
      linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg ε)]

lemma near_wave {C h T ε : ℝ} (hc : 0 < C) (hh : 0 < h) (hu : h ≤ 0.001)
    (ht : 1 < T) {G : Finset ℝ} {V Q : ℝ → ℝ}
    (hv : Continuous V) (hvs : Function.support V ⊆ subband)
    (hq : Continuous Q) (hqs : Function.support Q ⊆ subband)
    (h₁ : (∫ t in Jmid T, ‖ZWave G h T t (V-Q)‖^2) ≤ C*ε^2*h*T)
    (h₂ : ∀ t ∈ Jmid T, ‖ZWave G h T t Q + poly T (primeCoeff (profile h Q) T) t‖ ≤ ε) :
    (∫ t in Jmid T, ‖ZWave G h T t V + poly T (primeCoeff (profile h Q) T) t‖^2) ≤
    (2*C+1)*ε^2*T := by
  have ht0 : 0 ≤ T := by linarith
  refine (wave_sq_le (ε := ε) ((z_cont hh hv hvs G T).add (poly_cont T _))
    (z_cont hh (hv.sub hq) (sub_supp hvs hqs) G T) ht0 ?_).trans ?_
  · intro t hm
    dsimp only [Pi.add_apply]
    rw [z_sub G h T t hv hq,show ∀ a b c : ℂ, a+b-(a-c) = c+b by intros; ring]
    exact h₂ t hm
  · have hle := mul_le_of_le_one_right (show 0 ≤ C*ε^2*T by positivity) (show h ≤ 1 by linarith)
    linarith only [h₁,hle,show 0 ≤ ε^2*T by positivity]

lemma cross_add {U P F : ℝ → ℂ} (hu : Continuous U) (hp : Continuous P)
    (hf : Continuous F) (T : ℝ) :
    cross T (U+P) F = cross T U F + cross T P F := by
  unfold cross
  simp_rw [Pi.add_apply,add_mul]
  exact integral_add (cross_int hu hf T) (cross_int hp hf T)

lemma cross_lower {X Y : ℂ} {d h T : ℝ}
    (hX : ‖X+Y‖ ≤ d*h/12*T) (hY : Y.re ≤ T/3 * (-(d*h)) + d*h/12*T) :
    d/6*h*T ≤ ‖X‖ := by
  have h := (neg_le_abs (X+Y).re).trans ((Complex.abs_re_le_norm _).trans hX)
  rw [Complex.add_re] at h
  exact le_trans (by linarith only [h,hY]) (Complex.re_le_norm X)

end Annulus.Resonance

namespace Annulus
open Resonance

set_option maxHeartbeats 2300000 in
theorem resonance (rh : RiemannHypothesis) (f W : ℝ → ℝ) (hf : Test f) (hw : Window W)
    (D : ℝ) (hd : 1 ≤ D) :
  ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
  ∀ h : ℝ, 0 < h → h ≤ 0.001 → ∀ V : ℝ → ℝ, Continuous V →
   Function.support V ⊆ subband → (∀ z, |V z| ≤ D) →
   (∀ z ∈ innerBand, V z ≤ -0.01) →
   ∀ᶠ T : ℝ in Filter.atTop, ∀ G : Finset ℝ, Complete T G →
   (∫ t in Jmid T, ‖ZWave G h T t V‖^2) ≤ A * h * T ∧
   c * h * T ≤ ‖∫ t in Jmid T, ZWave G h T t V * star (longWave f W h T t)‖ := by
  obtain ⟨C,hc,hZ⟩ := z_energy rh
  obtain ⟨A,ha,hL⟩ := long_energy hf hw
  obtain ⟨d,hD,hdiag⟩ := diagonal hf hw
  have hd' : 0 < D := by linarith
  refine ⟨d/6, C*D^2,by positivity,by positivity,?_⟩
  intro h hh hu V hv hvs hvb hneg
  let B := 2*C+1
  have hb : 0 < B := by unfold B; positivity
  let ε := min 0.005 (d*h/12/(B+A))
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : ε ≤ 0.005 := min_le_left _ _
  have he₂ : ε*(B+A) ≤ d*h/12 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨Q,hq,hqs,hnear⟩ := smooth_approx hv hvs he
  have hqneg : ∀ z ∈ innerBand, Q z ≤ -0.005 := by
    intro z hz
    linarith [(abs_le.mp (hnear z)).1,hneg z hz]
  have hqb : ∀ z, |Q z| ≤ 2*D := near_bound hvb hnear (by linarith)
  have hd₀ : 0 < d*h/12 := by positivity
  filter_upwards [eventually_gt_atTop 1,hZ h hh hu,hdiag h hh hu Q hq.continuous hqs hqneg,
    mixed_asymptotic hf hw hh hqs hqb hd₀,smooth_asymptotic rh hh hu hq hqs he]
    with T ht hz hdiag' hmixed hexp
  intro G hg
  refine ⟨hz G hg V hv hvs D hd' hvb,?_⟩
  have ht0 : 0 ≤ T := by linarith
  let P := poly T (primeCoeff (profile h Q) T)
  have hP : Continuous P := poly_cont T _
  have hU := z_cont hh hv hvs G T
  have hF : Continuous (longWave f W h T) := by
    rw [show longWave f W h T = poly T (longCoeff f W h T) from funext (long_poly hf hw hh ht)]
    exact poly_cont T _
  have herr := near_wave hc hh hu ht hv hvs hq.continuous hqs
    (hz G hg (V-Q) (hv.sub hq.continuous) (sub_supp hvs hqs) ε he hnear) (hexp G hg)
  have hsmall := cross_small (hU.add hP) hF he herr (hL h T hh ht)
  rw [cross_add hU hP hF] at hsmall
  refine cross_lower (Y := cross T P (longWave f W h T))
    (hsmall.trans (mul_le_mul_of_nonneg_right he₂ ht0)) ?_
  exact hmixed.trans (add_le_add_left (mul_le_mul_of_nonneg_left hdiag' (by positivity)) _)

end Annulus
