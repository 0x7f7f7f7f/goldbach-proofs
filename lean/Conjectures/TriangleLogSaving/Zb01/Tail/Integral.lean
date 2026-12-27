import Conjectures.TriangleLogSaving.Zb01.Tail.Estimates

/- Extend the given one-sided tail density by zero and reflect it on the real line. -/
noncomputable section
open MeasureTheory Set
namespace ZeroWindow.Tail

lemma core_pos {u : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hc : Continuous u)
    (hu : ∀ x : ℝ, |x| ≤ b → 0 < u x) : 0 < core u b := by
  have hi : IntegrableOn (fun x => |u x|) (Icc (-b) b) := hc.abs.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc (-b) b)] (fun x => |u x|) :=
    Filter.Eventually.of_forall fun _ => abs_nonneg _
  have hμ : 0 < volume (Icc (-b) b) := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]
    linarith
  rw [core, setIntegral_pos_iff_support_of_nonneg_ae hn hi]
  refine hμ.trans_le (measure_mono ?_)
  intro x hx
  exact ⟨(abs_pos.mpr (hu x (abs_le.mpr hx)).ne').ne', hx⟩

private def ray (u : ℝ → ℝ) (α b : ℝ) : ℝ → ℝ :=
  (Ici (-b)).indicator (tail u α b)

private lemma ray_nonneg (u : ℝ → ℝ) (α b x : ℝ) : 0 ≤ ray u α b x := by
  by_cases h : x ∈ Ici (-b)
  · rw [ray, indicator_of_mem h, tail]
    positivity
  · rw [ray, indicator_of_notMem h]

private lemma ray_abs_le (u : ℝ → ℝ) (α : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    tail u α b |x| ≤ ray u α b x + ray u α b (-x) := by
  have h : |x| ∈ Ici (-b) := by
    show -b ≤ |x|
    linarith [abs_nonneg x]
  have he : ray u α b |x| = tail u α b |x| := indicator_of_mem h _
  rw [← he]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (ray_nonneg _ _ _ _)
  · rw [abs_of_nonpos hx]
    exact le_add_of_nonneg_left (ray_nonneg _ _ _ _)

private lemma outside {u : ℝ → ℝ} {α b R d : ℝ} (hs : sym u)
    (hfar : ∀ y : ℝ, R ≤ y → ZetaWindow.phi y ≤ d * Real.exp (-α * (y + b)))
    (x : ℝ) (hx : R ≤ |x|) :
    -(ZetaWindow.phi x * u x) ≤ d * tail u α b |x| := by
  have he : ZetaWindow.phi |x| * abs (u |x|) = ZetaWindow.phi x * |u x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, ZetaWindow.phi_sym, hs x]
  have h := mul_le_mul_of_nonneg_right (hfar |x| hx) (abs_nonneg (u |x|))
  rw [he, mul_assoc] at h
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (phi_nonneg x)).trans h

private lemma pointwise {u : ℝ → ℝ} {α b R a d : ℝ} (hb : 0 < b) (hbR : b ≤ R)
    (hd : 0 ≤ d) (hs : sym u) (hu : ∀ x : ℝ, |x| ≤ R → 0 < u x)
    (hnear : ∀ x : ℝ, |x| ≤ b → a ≤ ZetaWindow.phi x)
    (hfar : ∀ x : ℝ, R ≤ x → ZetaWindow.phi x ≤ d * Real.exp (-α * (x + b)))
    (x : ℝ) :
    a * (Icc (-b) b).indicator (fun y => |u y|) x ≤
      ZetaWindow.phi x * u x + d * (ray u α b x + ray u α b (-x)) := by
  have hn := mul_nonneg hd (add_nonneg (ray_nonneg u α b x) (ray_nonneg u α b (-x)))
  by_cases hi : x ∈ Icc (-b) b
  · have hx : |x| ≤ b := abs_le.mpr hi
    have hp := hu x (hx.trans hbR)
    rw [indicator_of_mem hi, abs_of_pos hp]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hnear x hx) hp.le) hn
  rw [indicator_of_notMem hi, mul_zero]
  rcases le_total |x| R with hx | hx
  · exact add_nonneg (mul_nonneg (phi_nonneg x) (hu x hx).le) hn
  · have h := (outside hs hfar x hx).trans (mul_le_mul_of_nonneg_left (ray_abs_le u α hb x) hd)
    linarith only [h]

lemma compare_integrals {u : ℝ → ℝ} {α b R a d : ℝ} (hb : 0 < b) (hbR : b ≤ R)
    (hd : 0 ≤ d) (hc : Continuous u) (hs : sym u) (hu : ∀ x : ℝ, |x| ≤ R → 0 < u x)
    (hnear : ∀ x : ℝ, |x| ≤ b → a ≤ ZetaWindow.phi x)
    (hfar : ∀ x : ℝ, R ≤ x → ZetaWindow.phi x ≤ d * Real.exp (-α * (x + b)))
    (hi : Integrable (fun x => ZetaWindow.phi x * u x))
    (ht : IntegrableOn (tail u α b) (Ici (-b))) :
    a * core u b ≤ (∫ x, ZetaWindow.phi x * u x) +
      d * ((∫ x in Ici (-b), tail u α b x) + (∫ x in Ici (-b), tail u α b x)) := by
  have hg : Integrable (ray u α b) := ht.integrable_indicator measurableSet_Ici
  have hcore : Integrable ((Icc (-b) b).indicator (fun x => |u x|)) :=
    hc.abs.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hsum : Integrable (fun x => d * (ray u α b x + ray u α b (-x))) :=
    (hg.add hg.comp_neg).const_mul d
  have htag : (∫ x, ray u α b x) = ∫ x in Ici (-b), tail u α b x :=
    integral_indicator measurableSet_Ici
  calc
    _ = ∫ x, a * (Icc (-b) b).indicator (fun y => |u y|) x := by
      rw [integral_const_mul, integral_indicator measurableSet_Icc, core]
    _ ≤ ∫ x, ZetaWindow.phi x * u x + d * (ray u α b x + ray u α b (-x)) :=
      integral_mono (hcore.const_mul a) (hi.add hsum)
        (pointwise hb hbR hd hs hu hnear hfar)
    _ = _ := by
      rw [integral_add hi hsum, integral_const_mul, integral_add hg hg.comp_neg,
        integral_neg_eq_self, htag]

end ZeroWindow.Tail
