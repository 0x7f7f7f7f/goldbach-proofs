import Conjectures.SampleCompression.QuadraticBound.ModeBlock
import Conjectures.SampleCompression.QuadraticBound.Forced

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Resample

open Finset SampleCompression.Score SampleCompression.Contraction
open SampleCompression.Modes SampleCompression.ModeBlock
variable {A I : Type} [DecidableEq A] [DecidableEq I]

variable [Fintype I] [Fintype A] {g : A → I} {r : A → ℝ}

theorem positive_bit (n : ℕ) (a : A) (hr : r a ∈ Set.Icc (0 : ℝ) (1/2))
    (w : (I → Block.Slot n) × (I → Bool) × Finset A)
    (hw : 0 < (full n g r).prob w) (hon : active w.2.2 a = true) :
    w.2.1 (g a) = true := by
  have hp : 0 < (fresh g r w.1 w.2.1).prob w.2.2 := by
    by_contra! hh
    have hn := le_antisymm hh ((fresh g r w.1 w.2.1).nonneg w.2.2)
    change 0 < (base I n).prob w.1 * ((fair I).prob w.2.1 *
      (fresh g r w.1 w.2.1).prob w.2.2) at hw
    simp only [hn,mul_zero,lt_self_iff_false] at hw
  by_contra he
  have hb := fresh_activation g r w.1 w.2.1 a hr
  have hpos : 0 < avg (fresh g r w.1 w.2.1) (fun x => Hit.bit (active x a)) := by
    apply sum_pos' (fun i _ => mul_nonneg ((fresh g r w.1 w.2.1).nonneg i)
      (Hit.bit_bounds _).1)
    exact ⟨w.2.2,mem_univ _,by simpa [hon,Hit.bit]⟩
  rw [hb] at hpos
  simp only [Hit.bit,ite_eq_right he,zero_mul,lt_self_iff_false] at hpos

theorem negative (n : ℕ) (a : A) (hr : ∀ x, r x ∈ Set.Icc (0 : ℝ) (1/2))
    (f : Finset A → ℝ) :
    avg (full n g r) (fun w => s g r a w.1 *
      (Hit.bit (!w.2.1 (g a)) * f w.2.2)) =
    r a * avg (full n g r) (fun w => Hit.bit (!w.2.1 (g a)) * f w.2.2) := by
  apply Hit.erased_experiment (fun _ => Block.prior n) (kernel g r)
    (g a) (s g r a) (fun w => Hit.bit (!w.2.1 (g a)) * f w.2.2)
    (s_mean n g r a (hr a))
  · intro u v he
    simp only [s,he]
  intro u v h
  simp only [kernel,Hit.average_experiment]
  refine sum_congr rfl (fun b _ => ?_)
  by_cases hb : b (g a) = true
  · simp [hb,Hit.bit]
  have eq : shifted g r u b = shifted g r v b := by
    funext d
    by_cases hd : g d = g a
    · simp [shifted,hd,change,hb,show ¬1 ≤ r d by linarith only [(hr d).2]]
    · simp [shifted,h _ hd]
  have eq' : fresh g r u b = fresh g r v b := by
    unfold fresh
    simp only [eq]
  dsimp only
  rw [eq']

theorem collapse (n : ℕ) (g : A → I) (r : A → ℝ)
    (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) (1 / 2)) (f : Finset A → ℝ) :
    avg (full n g r) (fun w => f w.2.2) = avg (Forced.law g r) f :=
  full_avg _ _ _ hr _

end SampleCompression.Resample
end
