import Conjectures.Collatz.InverseUniformGrowth.G097
section
 

noncomputable section
namespace MathFind.Bridge
open Finset Real
open scoped Classical

theorem visible_to_signed {d H₀ J₀ : ℕ} {ε σ F C : ℝ} (hJ : H₀ ≤ J₀)
    (hv : VisibleBound d H₀ ε σ F C) :
    ∀ (δ : ℝ), 0 < δ → ∀ (L : ℕ), 0 < L →
    ∀ H : ℕ → ℕ, H 0 = J₀ → StrictMono H →
      ∃ U : ℕ × ℕ → ℝ, Summable U ∧
        ∀ j h : ℕ, ∀ x : ℤ, x ≡ 1 [ZMOD 3] →
          Residual d j h x H L ε δ σ F C (U (j,h)) := by
  intro δ _ L _ H h0 hh
  obtain ⟨U,hu,_,hU⟩ := hv (H L) (hJ.trans (h0 ▸ hh.monotone (Nat.zero_le L)))
  let shift (p : ℕ × ℕ) := (p.1+1,p.2)
  have hi : Function.Injective shift := by
    rintro ⟨a,b⟩ ⟨c,e⟩ h
    simp [shift] at h
    exact Prod.ext h.1 h.2
  refine ⟨U ∘ shift, hu.comp_injective hi, ?_⟩
  intro j h x _
  let N := (h+1)*d
  let u := cutoff d j h σ C
  let z (w : Word) := mark (¬ closeEvent d N H L ε δ u w)
  have hz (w : Word) (_ : w.length = N) : |z w| ≤ 1 := by
    unfold z mark
    split <;> norm_num
  have hm (a b : Word) (_ : a.length = N) (_ : b.length = N)
      (ha : visible d N a b) : z a = z b := by
    unfold z
    rw [closeEvent_visible ha H L ε δ u]
  obtain ⟨bins,hb,he⟩ := hU (j+1) h x z hz hm
  refine ⟨bins, hb, he.trans (add_le_add_right (sum_le_sum ?_) _)⟩
  intro m _
  unfold fee
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply avg_mono
  intro w
  change |mark (¬ closeEvent d N H L ε δ u w)| *
    mark (σ * (m:ℝ) ≤ cover d (H L) N ε w) ≤
    mark (¬ closeEvent d N H L ε δ u w ∧ σ * (m:ℝ) ≤ cover d (H L) N ε w)
  rw [abs_of_nonneg (mark_nonneg _)]
  by_cases hw : closeEvent d N H L ε δ u w <;> simp [mark,hw]

end MathFind.Bridge
end
end
