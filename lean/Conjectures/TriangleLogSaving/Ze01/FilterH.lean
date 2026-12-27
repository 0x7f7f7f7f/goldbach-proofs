import Conjectures.TriangleLogSaving.Ze01.Defs
import Conjectures.TriangleLogSaving.Ze01.ZeroSum

noncomputable section

open Filter Topology
open scoped ComplexConjugate
namespace ZE

private def wave (a z : ℂ) := Complex.cos ((z - a) / (10 : ℂ))
private def notch (a z : ℂ) := 1 - (wave a z)⁻¹

private lemma waveLower {a z : ℂ} (ha : |a.re| ≤ 1) (hz : |z.re| < 3) :
    1/2 ≤ (wave a z).re ∧ Real.exp (|(z.im - a.im)| / 10) ≤ 4 * (wave a z).re := by
  have h : (wave a z).re =
      Real.cos ((z.re-a.re)/10) * Real.cosh ((z.im-a.im)/10) := by
    unfold wave
    rw [Complex.cos_eq]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
    simp [div_eq_mul_inv]
  rw [h]
  have hc : 1/2 ≤ Real.cos ((z.re-a.re)/10) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    obtain ⟨hl,hr⟩ := abs_le.mp ha
    obtain ⟨h1,h2⟩ := abs_lt.mp hz
    nlinarith [show 0 ≤ (10 - (z.re-a.re)) * (10 + (z.re-a.re)) from
      mul_nonneg (by linarith) (by linarith)]
  have hd := Real.one_le_cosh ((z.im-a.im)/10)
  constructor
  · nlinarith
  · have he : Real.exp (|z.im-a.im| / 10) ≤ 2 * Real.cosh ((z.im-a.im)/10) := by
      rw [Real.cosh_eq]
      rcases le_total 0 (z.im-a.im) with hi|hi
      · rw [abs_of_nonneg hi]
        linarith [Real.exp_pos (-((z.im-a.im)/10))]
      · rw [abs_of_nonpos hi, neg_div]
        linarith [Real.exp_pos ((z.im-a.im)/10)]
    nlinarith

private lemma waveNe {a z : ℂ} (ha : |a.re| ≤ 1) (hz : |z.re| < 3) :
    wave a z ≠ 0 := by
  have h := (waveLower ha hz).1
  intro he
  rw [he, Complex.zero_re] at h
  norm_num at h

private lemma notchAnalytic {a z : ℂ} (ha : |a.re| ≤ 1) (hz : |z.re| < 3) :
    AnalyticAt ℂ (notch a) z := by
  have hd : Differentiable ℂ (wave a) := by unfold wave; fun_prop
  exact analyticAt_const.sub ((hd.analyticAt z).inv (waveNe ha hz))

private lemma notchBound {a z : ℂ} (ha : |a.re| ≤ 1) (hz : |z.re| < 3) :
    ‖notch a z‖ ≤ 1 ∧ ‖notch a z - 1‖ ≤ 4 * Real.exp (-|z.im-a.im| / 10) := by
  have hn := waveNe ha hz
  have hp := norm_pos_iff.mpr hn
  obtain ⟨hr,he⟩ := waveLower ha hz
  unfold notch
  constructor
  · rw [show 1 - (wave a z)⁻¹ = (wave a z - 1) / wave a z by field_simp,
      norm_div, div_le_one hp]
    have h : ‖wave a z - 1‖ ^ 2 ≤ ‖wave a z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.sq_norm]
      simp only [map_one, mul_one]
      linarith
    nlinarith [norm_nonneg (wave a z - 1), norm_nonneg (wave a z)]
  · rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_inv, neg_div, Real.exp_neg,
      ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hp (Real.exp_pos _)]
    linarith [Complex.re_le_norm (wave a z)]

private lemma nearMul {x y : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖x*y-1‖ ≤ ‖x-1‖ + ‖y-1‖ := by
  rw [show x*y-1 = (x-1)+x*(y-1) by ring]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

private lemma nearPow {x : ℂ} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖x^n - 1‖ ≤ (n : ℝ) * ‖x-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm ((n:ℝ)*_)]
    exact (nearMul hx).trans (add_le_add le_rfl ih)


private lemma productRegular {ι : Type} {u : ι → ℝ} (hu : Summable u) (f : ι → ℂ → ℂ)
    (ha : ∀ i, Strip (f i))
    (hbound : ∀ i z, |z.re| < 3 →
      ‖f i z - 1‖ ≤ (4 * Real.exp (|z.im| / 10)) * u i)
    (w : ℂ) (hw : |w.re| < 3) :
    AnalyticAt ℂ (fun z => ∏' i, f i z) w ∧ Multipliable (fun i => f i w) := by
  let K := {z : ℂ | |z.re| < 3 ∧ |z.im| < |w.im| + 1}
  have hK : IsOpen K := (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hmem : w ∈ K := ⟨hw, by linarith⟩
  have hdiff : ∀ i, DifferentiableOn ℂ (f i) K :=
    fun i z hz => (ha i z hz.1).differentiableAt.differentiableWithinAt
  have hu0 (i : ι) : 0 ≤ u i := by
    have hn := (norm_nonneg _).trans (hbound i w hw)
    exact nonneg_of_mul_nonneg_right hn (by positivity)
  have hprod : HasProdLocallyUniformlyOn f (fun z => ∏' i, f i z) K := by
    have h := Summable.hasProdLocallyUniformlyOn_one_add
      (f := fun i z => f i z - 1) hK (hu.mul_left (4 * Real.exp ((|w.im|+1)/10)))
      (Eventually.of_forall fun i z hz => (hbound i z hz.1).trans
        (mul_le_mul_of_nonneg_right (by gcongr; exact hz.2.le) (hu0 i)))
      (fun i => (hdiff i).continuousOn.sub continuousOn_const)
    simpa only [show ∀ a : ℂ, 1 + (a - 1) = a from fun a => by ring] using h
  refine ⟨?_, (hprod.hasProd hmem).multipliable⟩
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hprod
  exact (hprod.differentiableOn (Eventually.of_forall fun _ =>
    DifferentiableOn.fun_finsetProd fun i _ => hdiff i) hK).analyticAt (hK.mem_nhds hmem)


private lemma productEstimate {ι : Type} {u : ι → ℝ} (hu : Summable u)
    {f : ι → ℂ} (hf : Multipliable f) (hn : ∀ i, ‖f i‖ ≤ 1)
    (he : ∀ i, ‖f i - 1‖ ≤ u i) :
    ‖∏' i, f i‖ ≤ 1 ∧ ‖(∏' i, f i) - 1‖ ≤ ∑' i, u i := by
  have hb (s : Finset ι) :
      ‖∏ i ∈ s, f i‖ ≤ 1 ∧ ‖(∏ i ∈ s, f i) - 1‖ ≤ ∑ i ∈ s, u i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact ⟨by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hn i)).trans ih.1,
        (nearMul (hn i)).trans (add_le_add (he i) ih.2)⟩
  have ht : Tendsto (fun s : Finset ι => ∏ i ∈ s, f i) atTop (𝓝 (∏' i, f i)) := hf.hasProd
  exact ⟨le_of_tendsto ht.norm (Eventually.of_forall fun s => (hb s).1),
    le_of_tendsto_of_tendsto (ht.sub_const 1).norm hu.hasSum
      (Eventually.of_forall fun s => (hb s).2)⟩

private abbrev Zeros := {s : ℂ // zero s}
private def centre (s : Zeros) := s.val - 1/2
private def mult (s : Zeros) := analyticOrderNatAt riemannZeta s.val
private def major (s : Zeros) : ℝ := mult s * Real.exp (-|s.val.im| / 40)

private lemma centreBound (s : Zeros) : |(centre s).re| ≤ 1 := by
  have h := s.property
  simp [zero] at h
  simp [centre]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma centreIm (s : Zeros) : (centre s).im = s.val.im := by simp [centre]

private def factorH (T : ℝ) (s : Zeros) (z : ℂ) :=
  if T < |s.val.im| then notch (centre s) z ^ mult s else 1

private lemma factorStrip (T : ℝ) (s : Zeros) : Strip (factorH T s) := by
  intro z hz
  unfold factorH
  by_cases h : T < |s.val.im|
  · simp only [ite_eq_left h]
    exact (notchAnalytic (centreBound s) hz).fun_pow _
  · simp only [ite_eq_right h]
    exact analyticAt_const

private lemma factorBound (T : ℝ) (s : Zeros) (z : ℂ) (hz : |z.re| < 3) :
    ‖factorH T s z‖ ≤ 1 ∧
    ‖factorH T s z - 1‖ ≤ (4 * Real.exp (|z.im| / 10)) * major s ∧
    (|z.im| ≤ T/2 → ‖factorH T s z - 1‖ ≤ (4 * Real.exp (-T / 40)) * major s) := by
  unfold factorH
  obtain ⟨hb,he⟩ := notchBound (centreBound s) hz
  rw [centreIm] at he
  unfold major
  split_ifs with ht
  · have aux (x : ℝ) (hx : -|z.im - s.val.im| / 10 ≤ x + -|s.val.im| / 40) :
        ‖notch (centre s) z ^ mult s - 1‖ ≤
          (4 * Real.exp x) * (mult s * Real.exp (-|s.val.im| / 40)) := by
      refine (nearPow hb _).trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_)
      have h := Real.exp_le_exp.mpr hx
      rw [Real.exp_add] at h
      calc
        _ ≤ (mult s : ℝ) * (4 * (Real.exp x * Real.exp (-|s.val.im| / 40))) := by gcongr
        _ = _ := by ring
    have hd : |s.val.im| ≤ |z.im - s.val.im| + |z.im| := by
      simpa only [sub_sub_cancel, add_comm] using abs_sub (z.im) (z.im - s.val.im)
    exact ⟨by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb,
      aux _ (by linarith [abs_nonneg s.val.im]), fun hi => aux _ (by linarith)⟩
  · simp only [norm_one, sub_self, norm_zero]
    exact ⟨le_rfl, by positivity, fun _ => by positivity⟩


private def rawH (T : ℝ) (z : ℂ) := ∏' s, factorH T s z

private lemma rawData (T : ℝ) (z : ℂ) (hz : |z.re| < 3) :
    AnalyticAt ℂ (rawH T) z ∧ ‖rawH T z‖ ≤ 1 ∧
      (|z.im| ≤ T / 2 →
        ‖rawH T z - 1‖ ≤ (4 * Real.exp (-T / 40)) * ∑' s, major s) := by
  have hu : Summable major := zeroSum
  have hb := fun i w hw => (factorBound T i w hw).2.1
  have hn := fun i => (factorBound T i z hz).1
  obtain ⟨ha,hp⟩ := productRegular hu (factorH T) (factorStrip T) hb z hz
  refine ⟨ha, (productEstimate (hu.mul_left _) hp hn (fun i => hb i z hz)).1, fun hi => ?_⟩
  rw [← tsum_mul_left]
  exact (productEstimate (hu.mul_left _) hp hn (fun i => (factorBound T i z hz).2.2 hi)).2

private lemma rawDiv (T : ℝ) (s : Zeros) (ht : T < |s.val.im|) :
    divAt (rawH T) (centre s) (mult s) := by
  classical
  let g := fun i : Zeros => fun z : ℂ => if i = s then 1 else factorH T i z
  have hg (i : Zeros) : Strip (g i) := by
    by_cases hi : i = s
    · simp only [g, ite_eq_left hi]
      exact fun _ _ => analyticAt_const
    · simp only [g, ite_eq_right hi]
      exact factorStrip T i
  have hb (i : Zeros) (z : ℂ) (hz : |z.re| < 3) :
      ‖g i z - 1‖ ≤ (4 * Real.exp (|z.im| / 10)) * major i := by
    dsimp [g]
    split
    · rw [sub_self, norm_zero]
      unfold major
      positivity
    · exact (factorBound T i z hz).2.1
  have reg := productRegular (u := major) zeroSum g hg hb
  have hm : |(centre s).re| < 3 := lt_of_le_of_lt (centreBound s) (by norm_num)
  have hzero : notch (centre s) (centre s) = 0 := by simp [notch, wave]
  refine ⟨fun z => dslope (notch (centre s)) (centre s) z ^ mult s * (∏' i, g i z),
    (((notchAnalytic (centreBound s) hm).dslope _).fun_pow _).mul (reg _ hm).1, ?_⟩
  filter_upwards [(isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds hm] with z hz
  have hupdate : Function.update (fun i => factorH T i z) s 1 = fun i => g i z := by
    funext i
    by_cases hi : i = s <;> simp [g, hi]
  have hp : Multipliable (Function.update (fun i => factorH T i z) s 1) := by
    rw [hupdate]
    exact (reg z hz).2
  have hsplit : rawH T z = factorH T s z * ∏' i, g i z :=
    Multipliable.tprod_eq_mul_tprod_ite' s hp
  rw [hsplit, show factorH T s z = notch (centre s) z ^ mult s from ite_eq_left ht,
    ← mul_assoc, ← mul_pow]
  have he := sub_smul_dslope (notch (centre s)) (centre s) z
  rw [hzero, sub_zero, smul_eq_mul] at he
  rw [he]


private def bothH (T : ℝ) (z : ℂ) := rawH T z * rawH T (-z)
private def finalH (T : ℝ) (z : ℂ) := bothH T z * conj (bothH T (conj z))

private lemma bothRegular (T : ℝ) : Strip (bothH T) := by
  intro z hz
  have hn := (rawData T (-z) (by simpa using hz)).1
  exact (rawData T z hz).1.mul (hn.comp (f := fun w => -w) analyticAt_id.neg)

private lemma conjRegular (T : ℝ) : Strip (fun z => conj (bothH T (conj z))) := by
  intro z hz
  have hd : DifferentiableOn ℂ (conj ∘ bothH T ∘ conj) {w : ℂ | |w.re| < 3} := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    rw [differentiableAt_conj_conj_iff]
    exact (bothRegular T (conj w) hw).differentiableAt
  exact hd.analyticAt ((isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds hz)

private lemma finalEven (T : ℝ) : RealEven (finalH T) := by
  have he (z : ℂ) : bothH T (-z) = bothH T z := by simp [bothH, mul_comm]
  constructor
  · intro z _
    simp only [finalH, map_neg, he]
  · intro z _
    change finalH T (conj z) = conj (finalH T z)
    simp [finalH, mul_comm]

private lemma bothNorm (T : ℝ) (z : ℂ) (hz : |z.re| < 3) :
    ‖bothH T z‖ ≤ 1 := by
  rw [bothH, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (rawData T z hz).2.1).trans
    (rawData T (-z) (by simpa using hz)).2.1

private lemma bothClose (T : ℝ) (z : ℂ) (hz : |z.re| < 3) (hi : |z.im| ≤ T/2) :
    ‖bothH T z - 1‖ ≤ 8 * Real.exp (-T / 40) * ∑' s, major s := by
  refine (nearMul (rawData T z hz).2.1 (y := rawH T (-z))).trans ?_
  have h := (rawData T z hz).2.2 hi
  have k := (rawData T (-z) (by simpa using hz)).2.2 (by simpa using hi)
  linarith

private lemma finalClose (T : ℝ) (z : ℂ) (hz : |z.re| < 3) (hi : |z.im| ≤ T/2) :
    ‖finalH T z - 1‖ ≤ 16 * Real.exp (-T / 40) * ∑' s, major s := by
  refine (nearMul (bothNorm T z hz) (y := conj (bothH T (conj z)))).trans ?_
  have h := bothClose T z hz hi
  have k := bothClose T (conj z) hz (by simpa using hi)
  rw [show conj (bothH T (conj z)) - 1 = conj (bothH T (conj z) - 1) by simp,
    Complex.norm_conj]
  linarith

private lemma finalDiv (T : ℝ) (s : Zeros) (ht : T < |s.val.im|) :
    divAt (finalH T) (centre s) (mult s) := by
  obtain ⟨g,hg,he⟩ := rawDiv T s ht
  have hm : |(centre s).re| < 3 := lt_of_le_of_lt (centreBound s) (by norm_num)
  have hn := (rawData T (-centre s) (by simpa using hm)).1
  refine ⟨fun z => g z * rawH T (-z) * conj (bothH T (conj z)),
    (hg.mul (hn.comp (f := fun w => -w) analyticAt_id.neg)).mul (conjRegular T _ hm), ?_⟩
  filter_upwards [he] with z hz
  unfold finalH
  simp only [bothH, hz, mul_assoc]


theorem filterH : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∃ B : ℂ → ℂ, Strip B ∧ RealEven B ∧ (∀ z : ℂ, |z.re| < 3 → ‖B z‖ ≤ 1) ∧
      (∀ z : ℂ, |z.re| < 3 → |z.im| ≤ T/2 → ‖B z - 1‖ ≤ C / T^4) ∧
      ∀ s : ℂ, zero s → T < |s.im| → divAt B (s-1/2) (analyticOrderNatAt riemannZeta s) := by
  let S := ∑' s, major s
  have hs : 0 ≤ S := tsum_nonneg fun s => by unfold major; positivity
  refine ⟨16 * (40^4 * 24) * S + 1, by positivity, ?_⟩
  intro T ht
  have hp : 0 < T := by linarith
  refine ⟨finalH T, fun z hz => (bothRegular T z hz).mul (conjRegular T z hz),
    finalEven T, ?_, ?_, fun s h hT => finalDiv T ⟨s,h⟩ hT⟩
  · intro z hz
    rw [finalH, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bothNorm T z hz)).trans
      (bothNorm T (conj z) hz)
  · intro z hz hi
    refine (finalClose T z hz hi).trans ?_
    have he := Real.pow_div_factorial_le_exp (T/40) (by positivity) 4
    norm_num [Nat.factorial] at he
    have hk : T^4 * Real.exp (-T/40) ≤ 40^4 * 24 := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    rw [le_div_iff₀ (by positivity : 0 < T^4)]
    change 16 * Real.exp (-T/40) * S * T^4 ≤ _
    linarith [mul_le_mul_of_nonneg_right hk hs]

end ZE
