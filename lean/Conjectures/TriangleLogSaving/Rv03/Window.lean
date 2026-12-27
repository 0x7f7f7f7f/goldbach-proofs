import Conjectures.TriangleLogSaving.Rv03.WindowSupport
import Conjectures.TriangleLogSaving.Rv03.WindowWeight

open MeasureTheory Mesh12.Jensen
open scoped Classical
noncomputable section

namespace TriangleRv03
open Window

theorem window_law :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : ℕ) (t E L : ℝ) (j : ℕ),
    1000 ≤ K → 4 ≤ E/K → E/K ≤ 16 → 100 ≤ L → j < K →
    WindowLaw K t E L j (C * L^2) := by
  obtain ⟨A,hA,hall⟩ := window_diff
  obtain ⟨b,hb,hm⟩ := mass_lower
  let C := max 1 (max (price * (A/b)) (2*(A/b)))
  refine ⟨C,le_max_left _ _,?_⟩
  intro K t E L j hK hl hu hL hj
  have hl' : 0 < E/K := by linarith
  have hL' : 0 < L := by linarith
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have ha : 0 < A * L^2 := by positivity
  have hs : IsCompact (sheet K t E L j) := sheet_compact hL'
  obtain ⟨hw,hv,hd⟩ := hall K t E L j hK hl hu hL hj
  obtain ⟨bw,bv,bd⟩ := buffered_all (t := t) (j := j) hL hl
  have ew := estimates ha hb hm hw hs bw
  have ev := estimates ha hb hm hv hs bv
  have ed := estimates ha hb hm hd hs bd
  let B := A * L^2 / b
  have hp : price * B ≤ C * L^2 := by
    rw [show price * B = price * (A/b) * L^2 by dsimp [B]; ring]
    exact mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)
  have h₂ : B + B ≤ C * L^2 := by
    rw [show B+B = 2*(A/b) * L^2 by dsimp [B]; ring]
    exact mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)
  have h₁ : B ≤ C * L^2 :=
    (le_add_of_nonneg_right (show 0 ≤ B by dsimp [B]; positivity)).trans h₂
  have habs (x : ℝ) : |x| = ‖(x:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]
  have hwe (hj₁ : 1 ≤ j) (hj₂ : j+1 < K) (f : ℂ → ℂ) :
      W K t E L j f = trace (sheet K t E L j) (wt K t E L j) f := by
    rw [W_eq hl' bw,interior_trim hl' hj₁ hj₂ (fun _ h => h)]
  have hve (hj₁ : 1 ≤ j) (hj₂ : j+1 < K) (f : ℂ → ℂ) (hf : (strip t E L f).Finite) :
      (D K t E L j f : ℂ) = trace (sheet K t E L j) (wtSq K t E L j) f := by
    rw [D_eq hl' bw f hf,interior_trim hl' hj₁ hj₂ (fun _ h => wtSq_support h)]
  constructor
  · intro f hf hfin
    rw [habs,W_eq hl' bw,D_eq hl' bw f hfin]
    refine (endpoint_bound hl' hs hf).trans ?_
    refine (mul_le_mul_of_nonneg_left (ed.single hf) price_pos.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp (integral_nonneg fun _ => abs_nonneg _)
  · intro hj₁ hj₂ f g hf hg _ _
    rw [hwe hj₁ hj₂,hwe hj₁ hj₂]
    exact (ew.edge hf hg).trans
      (mul_le_mul_of_nonneg_right h₁ (integral_nonneg fun _ => abs_nonneg _))
  · intro hj₁ hj₂ f g k p hf hg hk hp' ff fg fk fp
    dsimp only
    rw [habs,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_add,
      hve hj₁ hj₂ f ff,hve hj₁ hj₂ g fg,hve hj₁ hj₂ k fk,hve hj₁ hj₂ p fp]
    simp only [hwe hj₁ hj₂]
    refine (add_le_add (ew.mixed hf hg hk hp') (ev.mixed hf hg hk hp')).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h₂ (integral_nonneg fun _ => abs_nonneg _)
  · intro F hF hg hfin
    constructor
    · simp only [W_eq hl' bw]
      exact trim_meas hs hw.1 bw hF hg t E
    · have he : (fun x => D K t E L j (F x)) =
          Complex.re ∘ (fun x => trace (sheet K t E L j) (trim t E (wtSq K t E L j)) (F x)) := by
        funext x
        rw [Function.comp_apply,← D_eq hl' bw (F x) (hfin x),Complex.ofReal_re]
      rw [he]
      exact Complex.continuous_re.measurable.comp (trim_meas hs hv.1 bv hF hg t E)

end TriangleRv03
