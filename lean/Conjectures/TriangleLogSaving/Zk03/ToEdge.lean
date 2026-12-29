import Conjectures.TriangleLogSaving.Zk03.Edge
import Conjectures.TriangleLogSaving.Zk03.EdgeGrid

noncomputable section
open MeasureTheory ZE
open scoped Real
namespace QuartZ

theorem toedge : ∀ L : ℕ, 6 ≤ L → ∃ η : ℝ, 0 < η ∧
    ∀ T : ℝ, 0 < T → ∀ f : ℝ → ℝ, Tail T f →
    (∀ y : ℝ, T ≤ y → |cf f y| ≤ η) →
    1 - 4*Y T f/((L:ℝ)+1)^2 ≤ Real.cos (π/(L:ℝ)) + 1/(2*(L:ℝ)^3) +
       256 * (T^4 * m4 f) / (L:ℝ)^4 := by
  intro L hL
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let δ := 1 / (4 * (L:ℝ)^3)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨η₀, hη₀, hg⟩ := edgegrid L hL δ hδ
  let η := min η₀ (δ/240)
  have hη : 0 < η := lt_min hη₀ (by positivity)
  refine ⟨η, hη, fun T hT f hf ht => ?_⟩
  let t := T / ((L:ℝ)+1)
  have htp : 0 < t := by unfold t; positivity
  have he : ((L:ℝ)+1)*t = T := mul_div_cancel₀ _ (by positivity)
  have hm := fourNonneg hf.2.1.1
  let D := 15*η + 16 * (T^4*m4 f) / (L:ℝ)^4
  have hD : 0 ≤ D := by unfold D; positivity
  have hhigh : ∀ k : ℕ, L+1 ≤ k → |cf f (k*t)| ≤ η₀ := by
    intro k hk
    have hk' : (L:ℝ)+1 ≤ k := by exact_mod_cast hk
    exact (ht _ (he.ge.trans (mul_le_mul_of_nonneg_right hk' htp.le))).trans (min_le_left _ _)
  have hband : ∀ k : ℕ, L-1 ≤ k → k ≤ L → |cf f (k*t)| ≤ D := by
    intro k hlo hhi
    have hl : (L:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast (show L ≤ k+1 by omega)
    have hu : (k:ℝ) ≤ (L:ℝ) := by exact_mod_cast hhi
    have hk : (k:ℝ)*t ≤ T :=
      (mul_le_mul_of_nonneg_right (hu.trans (le_add_of_nonneg_right zero_le_one)) htp.le).trans_eq he
    have hgap : T - k*t ≤ 2*T/(L:ℝ) := by
      have h1 : T - k*t ≤ 2*t := by
        linarith only [he, mul_le_mul_of_nonneg_right hl htp.le]
      apply h1.trans
      rw [le_div_iff₀ hL']
      linarith only [he, htp]
    apply (edge T hT f hf η hη ht _ hk).trans
    unfold D
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hk) hgap 4) hm).trans_eq (by ring))
  calc
    _ = 1 - 4*t^2*(cost f - 1) := by unfold t Y; rw [div_pow]; ring
    _ ≤ cf f t := cfLow hf t
    _ ≤ _ := (hg f hf.2.1 t D hD hhigh hband).trans (by
      have hsmall : η ≤ δ/240 := min_le_right _ _
      unfold D
      have heq : 1/(2*(L:ℝ)^3) = 2*δ := by unfold δ; ring
      rw [heq, show 256 * (T^4 * m4 f) / (L:ℝ)^4 =
        16 * (16 * (T^4 * m4 f) / (L:ℝ)^4) by ring]
      linarith only [hsmall])

end QuartZ
