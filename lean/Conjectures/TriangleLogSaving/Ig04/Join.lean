import Conjectures.TriangleLogSaving.Ig04.Spectrum
import Conjectures.TriangleLogSaving.Ig04.Triangle
import Conjectures.TriangleLogSaving.Ig04.History
import Conjectures.TriangleLogSaving.Ig04.Sample
import Conjectures.TriangleLogSaving.Ig04.Shift

noncomputable section
namespace Ig04Core
open Filter Finset

lemma large_scale : ∀ᶠ K : ℕ in atTop, Weave.sizeW K = scaled (Shape.blockL K) := by
  have hb : β < Weave.alpha := by norm_num [β, Weave.alpha, Shape.chip]
  filter_upwards [Shape.head_event.eventually
    (eventually_ge_atTop ((-Real.log normT)/(Weave.alpha - β)))] with K hK
  rw [Weave.sizeW, min_eq_right_iff, scaled, div_le_iff₀ normT_pos,
    ← Real.exp_log normT_pos, ← Real.exp_add, Real.exp_le_exp]
  rw [div_le_iff₀ (sub_pos.mpr hb)] at hK
  linarith

theorem combine {K : ℕ} {R : ℕ → Bool} {a c : ℝ} {z : ℂ}
    (h : Spectrum (Shape.blockL K) a c z)
    (hd : Approximate K R) (hm : ContinuousBound K a c z) :
    ∀ j : ℕ, ∃ r : ℕ, j + 2 ≤ r ∧
      Swing.change R (2 ^ r) < -((j : ℝ) * (((2 ^ r : ℕ) : ℝ) * Real.log ((2 ^ r : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨A,hA,hd⟩ := hd
  obtain ⟨B,hB,hm⟩ := hm
  have hsum : 1 ≤ A + B := by linarith
  apply triangle h.hs h.hs' h.ht h.ht' h.hc h.ha h.hg
  · refine ⟨A+B,hsum,?_⟩
    intro n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have he : (n : ℝ)^(0.45:ℝ) ≤ (n : ℝ)^a :=
      Real.rpow_le_rpow_of_exponent_le hn' (by linarith [h.hs,h.ha])
    rw [add_mul]
    exact (hd n hn).2.trans (by linarith only [(hm n hn).2,mul_le_mul_of_nonneg_left he (zero_le_one.trans hA)])
  · refine ⟨A+B,hsum,?_⟩
    intro n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have he : (n : ℝ)^(0.45:ℝ) ≤ (n : ℝ)^c :=
      Real.rpow_le_rpow_of_exponent_le hn' (by linarith [h.hc])
    have hd' := abs_le.mp ((hd n hn).1.trans (mul_le_mul_of_nonneg_left he (zero_le_one.trans hA)))
    have hm' := abs_le.mp (hm n hn).1
    rw [add_mul,abs_le]
    constructor <;> linarith only [hd',hm']

theorem witness (hrh : RiemannHypothesis) :
    ∃ (R : ℕ → Bool) (D : ℝ), Shape.Law R D ∧
      ∀ j : ℕ, ∃ r : ℕ, j + 2 ≤ r ∧
        Swing.change R (2 ^ r) < -((j : ℝ) * (((2 ^ r : ℕ) : ℝ) * Real.log ((2 ^ r : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨K,hK,hW,⟨R,D,hR,hh⟩,a,c,z,hp⟩ :=
    (Weave.strong_event.and (large_scale.and
      ((history_exists hrh).and (Shape.head_event.eventually spectrum)))).exists
  exact ⟨R,D,hR,combine hp (approximate hK hh) (shifted hK hW hp)⟩

end Ig04Core
