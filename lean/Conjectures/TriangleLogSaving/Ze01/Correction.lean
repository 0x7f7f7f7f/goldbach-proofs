import Conjectures.TriangleLogSaving.Ze01.Lap
import Conjectures.TriangleLogSaving.Ze01.FilterH
import Conjectures.TriangleLogSaving.Ze01.Inverse
import Conjectures.TriangleLogSaving.Ze01.Pulse

/- Multiply the transform by the tail product. The change is controlled by
the near-identity estimate centrally, and by the Gaussian estimate elsewhere. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace ZE

private lemma size_bound {C K T y : ℝ} (hC : 0 < C) (hK : 0 < K) (ht : 2 ≤ T)
    {b f : ℂ} (hb : ‖b‖ ≤ 1) (hf : ‖f‖ ≤ C) (hl : |y| ≤ T/2 → ‖b-1‖ ≤ K/T^4)
    (hh : T/2 ≤ |y| → ‖f‖ ≤ C/T^2/(1+y^2)) :
    ‖(b-1)*f‖ ≤ ((K+2)*C / T^2)/(1+y^2) := by
  have ht' : 0 < T := by linarith
  rw [norm_mul]
  rcases le_total |y| (T/2) with h|h
  · refine (mul_le_mul (hl h) hf (norm_nonneg f) (by positivity)).trans ?_
    have hs : 1+y^2 ≤ T^2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hsq
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ K / T^4 * C * T^2 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = K*C/T^2 := by field_simp
      _ ≤ _ := by gcongr; linarith
  · have h2 : ‖b-1‖ ≤ 2 := by linarith [norm_sub_le b 1, norm_one (α := ℂ)]
    refine (mul_le_mul h2 (hh h) (norm_nonneg f) (by norm_num)).trans ?_
    rw [← mul_div_assoc, ← mul_div_assoc]
    gcongr
    linarith

private lemma corrected_kill {f r : ℝ → ℝ} (hf : fast 4 f) (hr : fast 2 r)
    {B : ℂ → ℂ} (hl : ∀ z : ℂ, |z.re| < 1 → lap r z = (B z-1)*lap f z)
    {s : ℂ} (hs : zero s) (ho : 0 < analyticOrderNatAt riemannZeta s)
    (hb : divAt B (s-1/2) (analyticOrderNatAt riemannZeta s)) :
    kills (fun x => f x + r x) s := by
  have hp : fast 2 (fun x => f x + r x) := by
    obtain ⟨C,hc,hcf⟩ := hf.2
    obtain ⟨D,hd,hdr⟩ := hr.2
    refine ⟨hf.1.add hr.1, C+D, by positivity, fun x => (abs_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add ((hcf x).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [abs_nonneg x])) hc.le)) (hdr x)
  refine yields hp hs ho ?_
  obtain ⟨g,hg,he⟩ := hb
  have hz : |(s-1/2).re| < 1 := by
    rw [show (s-1/2).re = s.re - 1/2 by norm_num]
    exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
  refine ⟨fun z => g z * lap f z, hg.mul (lap_analytic hf (by linarith)), ?_⟩
  filter_upwards [he, (isOpen_lt Complex.continuous_re.abs
    (continuous_const (y := (1:ℝ)))).mem_nhds hz] with z hze hz'
  change |z.re| < 1 at hz'
  have hsum : lap (fun x => f x + r x) z = lap f z + lap r z := by
    simp only [lap, Complex.ofReal_add, mul_add]
    exact integral_add (lap_int hf (by linarith : |z.re| < 4-1))
      (lap_int hr (by linarith : |z.re| < 2-1))
  rw [hsum,hl z hz',hze]
  ring

theorem correction (ho : ∀ s, zero s → 0 < analyticOrderNatAt riemannZeta s) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ T : ℝ, 2 ≤ T → ∃ f r : ℝ → ℝ,
      fast 4 f ∧ sym f ∧ prob f ∧ cost f ≤ 1+C/T^2 ∧
      Continuous r ∧ sym r ∧ (∀ x, |r x| ≤ (D/T^2)*Real.exp (-(2*|x|))) ∧
      ∀ s : ℂ, zero s → T < |s.im| → kills (fun x => f x + r x) s := by
  obtain ⟨C,hC,hs⟩ := pulse
  obtain ⟨K,hK,hb⟩ := filterH
  obtain ⟨A,hA,ha⟩ := invert
  refine ⟨C,A*((K+2)*C),hC,by positivity,?_⟩
  intro T ht
  have ht' : 0 < T := by linarith
  obtain ⟨f,hf,he,hp,hcost,hbound,htail⟩ := hs T ht
  obtain ⟨B,hst,hbe,hsize,hcen,hd⟩ := hb T ht
  let H (z : ℂ) := (B z-1)*lap f z
  have hH : Strip H := fun z hz => ((hst z hz).sub analyticAt_const).mul
    (lap_analytic hf (by linarith))
  have hsym : RealEven H := by
    have hf' := lap_even hf he
    constructor
    · intro z hz
      unfold H
      rw [hbe.1 z hz,hf'.1 z hz]
    · intro z hz
      unfold H
      rw [hbe.2 z hz,hf'.2 z hz,star_mul',star_sub,star_one]
  obtain ⟨r,hr,her,hrb,hl⟩ := ha H ((K+2)*C/T^2) (by positivity) hH hsym
    (fun z hz => size_bound hC hK ht (hsize z (by linarith)) (hbound z hz)
      (hcen z (by linarith)) (htail z hz))
  refine ⟨f,r,hf,he,hp,hcost,hr,her,?_,?_⟩
  · simpa only [mul_div_assoc] using hrb
  · have hrf : fast 2 r := ⟨hr,_,by exact mul_pos hA (by positivity),hrb⟩
    exact fun s hz hi => corrected_kill hf hrf hl hz (ho s hz) (hd s hz hi)

end ZE
