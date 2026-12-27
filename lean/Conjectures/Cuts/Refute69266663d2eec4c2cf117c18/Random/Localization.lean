import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Pairing

/- The ratio cutoff and the short denominator imply a short numerator.
Thus extending both lists to the full finite divisor box costs nothing. -/

noncomputable section
open Finset
namespace Annulus.Random

structure Local (W : ℝ → ℝ) : Prop where
  smooth : Smooth W
  support : Function.support W ⊆ innerBand

variable {W f : ℝ → ℝ} {h T a : ℝ}

lemma Local.of_window (hw : Window W) : Local W := by
  have hs : innerBand ⊆ Set.Icc (-1:ℝ) 1 := by
    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)
  exact ⟨⟨hw.1,hw.2.1.trans hs⟩,hw.2.1⟩

lemma Local.derivative (hw : Local W) : Local (deriv W) :=
  ⟨hw.smooth.derivative,support_deriv_subset.trans (closure_minimal hw.support isClosed_Icc)⟩

lemma smooth_test (hf : Test f) : Smooth f :=
  ⟨hf.1,hf.2.1.trans (Set.Icc_subset_Icc (by norm_num) (by norm_num))⟩

lemma mem_short (hT : 1 < T) {m : ℕ} (hm : m ∈ ds T) (hx : x T m ≤ 0.02) :
    m ∈ Icc 1 (N T) := by
  have hp : 0 < m := Nat.pos_of_mem_divisors hm
  have ht : 0 < T := by linarith
  refine mem_Icc.mpr ⟨hp,Nat.le_floor ?_⟩
  rw [Real.rpow_def_of_pos ht,← Real.log_le_iff_le_exp (by positivity)]
  exact ((div_le_iff₀ (Real.log_pos hT)).mp hx).trans_eq (mul_comm _ _)

lemma weight_local (hf : Test f) (hw : Local W) (hh : 0 < h) (hh' : h ≤ 0.001)
    (ha : 0 ≤ a) (hT : 1 < T) {m n : ℕ} (hm : m ∈ ds T) (hn : n ∈ ds T)
    (hwgt : weight f W h T a m n ≠ 0) :
    m ∈ Icc 1 (N T) ∧ n ∈ Icc 1 (N T) := by
  have hm' : f (x T m) ≠ 0 := fun he => hwgt (by simp [weight,he])
  have hn' : W ((x T n-x T m+a)/h) ≠ 0 := fun he => hwgt (by simp [weight,he])
  have hm2 := (hf.2.1 (show x T m ∈ Function.support f from hm')).2
  have hn2 := (hw.support (show (x T n-x T m+a)/h ∈ Function.support W from hn')).2
  have hi := (div_le_iff₀ hh).mp hn2
  exact ⟨mem_short hT hm (by linarith),mem_short hT hn (by linarith)⟩

def sample (f W : ℝ → ℝ) (h T a : ℝ) (draw : Toss T) : ℂ :=
  ∑ m ∈ Icc 1 (N T), ∑ n ∈ Icc 1 (N T),
    (weight f W h T a m n : ℂ) * (star (chip draw m) * chip draw n)

lemma sample_eq (hf : Test f) (hw : Local W) (hh : 0 < h) (hh' : h ≤ 0.001)
    (ha : 0 ≤ a) (hT : 1 < T) :
    sample f W h T a = blend T f W h a := by
  funext draw
  rw [sample,(blend_exp (smooth_test hf) hw.smooth hh a draw).2]
  let g (m n : ℕ) := (weight f W h T a m n : ℂ) * (star (chip draw m) * chip draw n)
  have hs := small_sub T
  trans ∑ m ∈ Icc 1 (N T), ∑ n ∈ ds T, g m n
  · refine sum_congr rfl fun m hm => sum_subset hs fun n hn hnot => ?_
    have he : weight f W h T a m n = 0 := by
      by_contra hne
      exact hnot (weight_local hf hw hh hh' ha hT (hs hm) hn hne).2
    simp [he]
  · refine sum_subset hs fun m hm hnot => sum_eq_zero fun n hn => ?_
    have he : weight f W h T a m n = 0 := by
      by_contra hne
      exact hnot (weight_local hf hw hh hh' ha hT hm hn hne).1
    simp [g,he]

theorem sample_fourth (hf : Test f) (hw : Local W) {A : ℝ} (k : ℕ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 0.001 →
      ∀ T : ℝ, 1 < T → 1 ≤ h * Real.sqrt (Real.log T) → RawBound T A k →
      ∀ a : ℝ, 0 ≤ a →
       ‖avg T (fun draw => (‖sample f W h T a draw‖ : ℂ)^4)‖ ≤ C*h^2 := by
  obtain ⟨B,hb,hB⟩ := smooth_stage (smooth_test hf) k ha
  obtain ⟨D,hd,hD⟩ := hw.smooth.decay k
  refine ⟨B * D^4 * Real.pi^2,by positivity,?_⟩
  intro h hh hh' T hT hl hraw a ha
  rw [sample_eq hf hw hh hh' ha hT,← form_norm]
  have hc := control_of_decay (hD h (by constructor <;> linarith)) hh hl ha
  let draw : Toss T := fun _ => ⟨0,order_pos T⟩
  exact paired hh hd hb (hB T hraw) hc (blend_exp (smooth_test hf) hw.smooth hh a draw).1

end Annulus.Random
