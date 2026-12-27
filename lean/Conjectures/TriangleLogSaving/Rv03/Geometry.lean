import Conjectures.TriangleLogSaving.Rv03.WindowDefs
noncomputable section
namespace TriangleRv03
open MeasureTheory

def price (z : ℂ) : ℝ := 1 + |z.im| ^ (-(7/8):ℝ)

structure Area (K : ℕ) (t E L : ℝ) (j : ℕ) : Prop where
  vol : (volume.restrict (sheet K t E L j)).real Set.univ ≤ 100
  exceptional : ∀ᵐ z ∂volume.restrict (sheet K t E L j), z.im ≠ 0
  int : IntegrableOn price (sheet K t E L j)
  bound : (∫ z in sheet K t E L j, price z) ≤ 10000
  loc : ∀ z ∈ sheet K t E L j, t-64 ≤ z.re ∧ z.re ≤ t+E+64 ∧
    |z.im| ≤ 1 ∧ |z.im| * Real.log K ≤ 8

namespace Geometry
open Set

private def singular (x : ℝ) := |x| ^ (-(7/8):ℝ)

private lemma singular_int : IntegrableOn singular (Icc (-1) 1) := by
  have hf : IntegrableOn singular (Metric.ball 0 2) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 7/8) (by simp) (by norm_num)
    · filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
      exact (abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)).le
    · exact ((continuous_id (X := ℝ)).abs.measurable.pow_const (-(7/8):ℝ)).aestronglyMeasurable
  apply hf.mono_set
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  exact (abs_le.mpr hx).trans_lt (by norm_num)

private lemma singular_value : (∫ x in Icc (-1:ℝ) 1, singular x) = 16 := by
  have h₁ : (∫ x in (0:ℝ)..1, singular x) = 8 := by
    have he : EqOn singular (fun x : ℝ => x ^ (-(7/8):ℝ)) (uIcc (0:ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      intro x hx
      simp only [singular, abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr he,
      integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(7/8))),
      Real.one_rpow, Real.zero_rpow (by norm_num)]
    norm_num
  have h₂ : (∫ x in (-1:ℝ)..0, singular x) = 8 := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1) singular
    have hsymm (x : ℝ) : singular (-x) = singular x := by simp [singular]
    simp only [hsymm, neg_zero, h₁] at h
    exact h.symm
  have hm : IntervalIntegrable singular volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 0)).2
      (singular_int.mono_set (Icc_subset_Icc le_rfl zero_le_one))
  have hp : IntervalIntegrable singular volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      (singular_int.mono_set (Icc_subset_Icc (by norm_num) le_rfl))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals hm hp, h₁, h₂]
  norm_num

private def rect (c d : ℝ) := Icc (c-48) (c+48) ×ˢ Icc (-d) d

private def plane (c d : ℝ) := Complex.measurableEquivRealProd ⁻¹' rect c d

lemma plane_vol (c : ℝ) : volume.real (plane c (1/2)) = 96 := by
  have hs : MeasurableSet (rect c (1/2)) := measurableSet_Icc.prod measurableSet_Icc
  rw [Measure.real, plane,
    Complex.volume_preserving_equiv_real_prod.measure_preimage hs.nullMeasurableSet,
    Measure.volume_eq_prod ℝ ℝ, rect, Measure.prod_prod, ENNReal.toReal_mul,
    Real.volume_Icc, Real.volume_Icc, show c+48-(c-48) = 96 by ring]
  norm_num

lemma not_real : ∀ᵐ z : ℂ, z.im ≠ 0 := by
  rw [ae_iff]
  let s : Set (ℝ × ℝ) := univ ×ˢ ({0} : Set ℝ)
  have hs : MeasurableSet s := (isClosed_univ.prod (isClosed_singleton (x := (0:ℝ)))).measurableSet
  have he : {z : ℂ | ¬ z.im ≠ 0} = Complex.measurableEquivRealProd ⁻¹' s := by
    ext z
    simp [s]
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage hs.nullMeasurableSet,
    Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
  simp

lemma plane_int (c : ℝ) : IntegrableOn price (plane c 1) ∧
    (∫ z in plane c 1, price z) = 1728 := by
  let f := fun x : ℝ => 1 + singular x
  have h₁ : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (-1) 1) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hs : IntegrableOn f (Icc (-1) 1) := h₁.add singular_int
  have hv : (∫ y in Icc (-1) 1, f y) = 18 := by
    unfold f
    rw [integral_add h₁ singular_int, singular_value, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc]
    norm_num
  let F := fun x : ℝ × ℝ => f x.2
  have hi : IntegrableOn F (rect c 1) (volume.prod volume) := by
    rw [IntegrableOn, rect, ← Measure.prod_restrict]
    let _ : IsFiniteMeasure (volume.restrict (Icc (c-48) (c+48))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Integrable.comp_snd hs _
  have hi' : IntegrableOn F (rect c 1) := by rw [Measure.volume_eq_prod ℝ ℝ]; exact hi
  have he := Complex.measurableEquivRealProd.measurableEmbedding
  have hm := Complex.volume_preserving_equiv_real_prod
  refine ⟨(hm.integrableOn_comp_preimage he).2 hi', ?_⟩
  apply ((hm.restrict_preimage_emb he (rect c 1)).integral_comp he F).trans
  rw [Measure.volume_eq_prod ℝ ℝ, rect, setIntegral_prod F hi]
  change (∫ _x in Icc (c-48) (c+48), (∫ y in Icc (-1) 1, f y)) = 1728
  rw [hv, setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
    show c+48-(c-48)=96 by ring]
  norm_num

lemma box {K : ℕ} {t E L : ℝ} {j : ℕ}
    (hy : E/K ≤ 16) (hl : 100 ≤ L) {d : ℝ} (hd : 1/2 ≤ d) :
    sheet K t E L j ⊆ plane (t + (j+1/2)*(E/K)) d := by
  intro z hz
  let c := t + ((j:ℝ)+1/2)*(E/K)
  change |z.re-c| ≤ 3*(E/K) ∧ |L*z.im| ≤ 5 at hz
  change (c-48 ≤ z.re ∧ z.re ≤ c+48) ∧ (-d ≤ z.im ∧ z.im ≤ d)
  obtain ⟨h₁,h₂⟩ := hz
  rw [abs_le] at h₁
  rw [abs_mul, abs_of_pos (by linarith : 0 < L)] at h₂
  refine ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, abs_le.mp ?_⟩
  nlinarith [abs_nonneg z.im]

end Geometry

theorem area {K : ℕ} {t E L : ℝ} {j : ℕ}
    (hk : 1000 ≤ K) (hx : 4 ≤ E/K) (hy : E/K ≤ 16)
    (hl : 100 ≤ L) (hL : 2*Real.log K ≤ L) (hj : j < K) :
    Area K t E L j := by
  let c := t + ((j:ℝ)+1/2)*(E/K)
  have hhalf := Geometry.box (j := j) (t := t) hy hl le_rfl
  have hfull := Geometry.box (j := j) (t := t) hy hl (by norm_num : (1:ℝ)/2 ≤ 1)
  have hi := Geometry.plane_int c
  refine ⟨?_, ae_restrict_of_ae Geometry.not_real, hi.1.mono_set hfull, ?_, ?_⟩
  · rw [measureReal_restrict_apply_univ]
    have hf : volume (Geometry.plane c (1/2)) ≠ ⊤ := by
      intro h
      have hh := Geometry.plane_vol c
      rw [Measure.real, h, ENNReal.toReal_top] at hh
      norm_num at hh
    exact (measureReal_mono hhalf hf).trans ((Geometry.plane_vol c).le.trans (by norm_num))
  · have hn (z : ℂ) : 0 ≤ price z := by unfold price; positivity
    exact (setIntegral_mono_set hi.1 (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall fun _ hz => hfull hz)).trans (hi.2.le.trans (by norm_num))
  intro z hz
  change |z.re-c| ≤ 3*(E/K) ∧ |L*z.im| ≤ 5 at hz
  obtain ⟨h₁,h₂⟩ := hz
  rw [abs_le] at h₁
  rw [abs_mul, abs_of_pos (by linarith : 0 < L)] at h₂
  have hK : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hj' : (j:ℝ)+1 ≤ K := by exact_mod_cast hj
  have h₃ : t ≤ c := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (by linarith))
  have h₄ : c ≤ t+E := by
    apply add_le_add_right
    exact (mul_le_mul_of_nonneg_right (by linarith : (j:ℝ)+1/2 ≤ K)
      (by linarith : 0 ≤ E/K)).trans_eq (mul_div_cancel₀ E hK.ne')
  exact ⟨by linarith [h₁.1], by linarith [h₁.2],
    by nlinarith [abs_nonneg z.im], by nlinarith [abs_nonneg z.im]⟩

end TriangleRv03
end
