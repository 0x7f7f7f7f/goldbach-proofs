import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.ZeroBands.Spectrum

/- Window comparison in the log-frequency variable, with unit resolution. -/

namespace ZeroWindows
open MeasureTheory
open Finset
noncomputable section

variable {a b c d : ℝ}

def window (G : Finset ℝ) (a b : ℝ) := ∫ v in a..b, energy G v

lemma split_window (G : Finset ℝ) (a b c : ℝ) :
    window G a b + window G b c = window G a c :=
  intervalIntegral.integral_add_adjacent_intervals
    ((energy_continuous G).intervalIntegrable _ _) ((energy_continuous G).intervalIntegrable _ _)

lemma window_mono (G : Finset ℝ) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    window G a b ≤ window G c d :=
  intervalIntegral.integral_mono_interval hca hab hbd
    (Filter.Eventually.of_forall (energy_nonneg G)) ((energy_continuous G).intervalIntegrable _ _)

theorem window_cover (G : Finset ℝ) (L H : ℝ) (k : ℕ)
    (h : ∀ j : ℕ, j ≤ k → poisson G (L-j) ≤ H) :
    window G (L-k) (L+1) ≤ ((k:ℝ)+1) * (Real.exp 2 * (2*H)) := by
  induction k with
  | zero =>
    have hu := unit_window G L
    have hh := h 0 le_rfl
    simp only [Nat.cast_zero,sub_zero] at hh
    simp only [Nat.cast_zero,sub_zero,zero_add,one_mul]
    exact (window_mono G (by linarith : L-1 ≤ L) (by linarith : L ≤ L+1) le_rfl).trans
      (hu.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le))
  | succ k ih =>
    have hr := ih fun j hj => h j (Nat.le_succ_of_le hj)
    have hn := h (k+1) le_rfl
    have hu := unit_window G (L-((k+1:ℕ):ℝ))
    have ha : L-((k+1:ℕ):ℝ) + 1 = L-(k:ℝ) := by push_cast; ring
    rw [ha] at hu
    have hleft : window G (L-((k+1:ℕ):ℝ)) (L-(k:ℝ)) ≤ Real.exp 2 * (2*H) :=
      (window_mono G (by linarith : L-((k+1:ℕ):ℝ)-1 ≤ L-((k+1:ℕ):ℝ))
        (by linarith) le_rfl).trans (hu.trans
          (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le))
    rw [← split_window G _ (L-k)]
    refine (add_le_add hleft hr).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem window_interval (G : Finset ℝ) {L s H : ℝ} (hs : 1 ≤ s) (hh : 0 ≤ H)
    (h : ∀ u ∈ Set.Icc (L-2*s) L, poisson G u ≤ H) :
    window G (L-s) (L+1) ≤ 6 * Real.exp 2 * H * s := by
  have hsp : 0 ≤ s := by linarith
  have hu : (⌈s⌉₊:ℝ) < s+1 := Nat.ceil_lt_add_one hsp
  have he : ∀ j : ℕ, j ≤ ⌈s⌉₊ → poisson G (L-j) ≤ H := by
    intro j hj
    have hj' : (j:ℝ) ≤ ⌈s⌉₊ := by exact_mod_cast hj
    exact h _ ⟨by linarith,by simp⟩
  refine (window_mono G (sub_le_sub_left (Nat.le_ceil s) L)
    (by linarith : L-s ≤ L+1) le_rfl).trans ((window_cover G L H _ he).trans ?_)
  calc
    _ ≤ (3*s) * (Real.exp 2 * (2*H)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

def scale (T : ℝ) := T * Real.log T / (2*Real.pi)

def density (G : Finset ℝ) (T a : ℝ) := energy G (a * Real.log T) / scale T

lemma integrable (G : Finset ℝ) (T a b : ℝ) :
    IntegrableOn (density G T) (Set.Icc a b) := by
  exact (((energy_continuous G).comp (continuous_id.mul continuous_const)).div_const _).integrableOn_Icc

lemma rescale (G : Finset ℝ) {T : ℝ} (hT : 1 < T) (hab : a ≤ b) :
    (∫ x in Set.Icc a b, density G T x) =
      window G (a*Real.log T) (b*Real.log T) / (Real.log T * scale T) := by
  have hl := Real.log_pos hT
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  unfold density window
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_mul_right _ hl.ne',smul_eq_mul]
  ring

end
end ZeroWindows
