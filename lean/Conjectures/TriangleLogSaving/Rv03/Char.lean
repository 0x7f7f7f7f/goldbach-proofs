import Conjectures.TriangleLogSaving.Rv03.CharFactor
import Conjectures.TriangleLogSaving.SM12.Oscillation

noncomputable section
namespace TriangleRv03
open MeasureTheory Filter
open scoped Classical

namespace CharBound

private theorem product_estimate {K : ℕ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ A B φ : ℝ, ‖mean A B φ‖^6 * (1+c*(A^2+B^2)) ≤ 1)
    (hN : 1 ≤ K) (hm : 64 ≤ (high K).card) (hH : 1 ≤ Real.log K)
    (hK : (K:ℝ) ≤ 100*(high K).card*Real.log K)
    (hct : 3072000000 ≤ c*Real.log K)
    (y τ : ℝ) (φ : ℕ → ℝ) (hy : y ≠ 0) (u v : ℝ) :
    (∏ r ∈ high K, ‖mean (axisA u (τ-y*Real.log r) r)
      (axisB v (τ-y*Real.log r) r) (φ r)‖) ≤
    4 / ((1 + |u| / Real.log K)^2 * (1 + |y| * |v| / Real.log K^2)^2) := by
  let H := Real.log K
  have hl : 0 < H := zero_lt_one.trans_le hH
  have hk : (0:ℝ) < K := by positivity
  let a := c * H^2 * size H y u v / (K * 800^2)
  let f := fun r : ℕ => ‖mean (axisA u (τ-y*Real.log r) r) (axisB v (τ-y*Real.log r) r) (φ r)‖
  have hd := size_nn H y u v
  have ha : 0 ≤ a := by unfold a;positivity
  have ht : 48*size H y u v ≤ (high K).card * a :=
    total_width hk hl (Nat.cast_nonneg _) hct hK hd
  have hf : (∏ r ∈ high K, f r) * (1+size H y u v)^2 ≤ 1 := by
    apply grouped (Finset.filter_subset _ _) hm (half (τ:=τ) hy hl hm hK) f
      (fun _ _ => norm_nonneg _) (fun _ _ => mean_le ..) ha hd ht
    intro r hr
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hr
    have he := axis_bound hc hl h1 h2 u v
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (pow_nonneg (norm_nonneg _) _)).trans
      (hg _ _ _)
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_of_nonneg_left (coarse hl y u v) (Finset.prod_nonneg
    (show ∀ r ∈ high K, 0 ≤ f r from fun _ _ => norm_nonneg _))).trans
  linarith only [hf]

end CharBound

theorem upper_char :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
    ∀ (y τ : ℝ) (φ : ℕ → ℝ) (w : ℂ), y ≠ 0 → |y| ≤ 1 →
      let H := Real.log K
      let F := fun x => w + upperBlock K y τ φ x
      ∀ u v : ℝ, ‖∫ x in Set.Icc (0 : Fin (K+1) → ℝ) 1,
        Complex.exp (Complex.I * ((u * (F x).re + v * (F x).im : ℝ) : ℂ))‖ ≤
        C / ((1 + |u| / H)^2 * (1 + |y| * |v| / H^2)^2) := by
  have hdecay : CharBound.Decay := Mesh12.phase_decay
  obtain ⟨c,hc,hg⟩ := CharBound.gain_exists hdecay
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((CharBound.many.and (eventually_ge_atTop 1)).and
    (hlog.eventually (eventually_ge_atTop (3072000000/c))))
  refine ⟨4,by norm_num,N,?_⟩
  intro K hk y τ φ w hy _
  obtain ⟨⟨⟨hm,hH,hK⟩,hn⟩,hct⟩ := hN K hk
  have hct' : 3072000000 ≤ c*Real.log K := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hct
  dsimp only
  intro u v
  exact (CharBound.factor K y τ φ w u v).trans_le
    (CharBound.product_estimate hc hg hn hm hH hK hct' y τ φ hy u v)

end TriangleRv03
end
