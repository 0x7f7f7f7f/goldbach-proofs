import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.TransferCube
import Mathlib.Algebra.Field.ZMod

/-!
For the target coordinate x put x = v + w + u and translate both other
coordinates by β v + γ w. The two forms then lose v and w respectively.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EG02.Transfer

variable {P : ℕ} [Fact P.Prime]

def forms (H K : ZMod P → ℝ) (a b c d x y : ZMod P) : ℝ :=
  H (a * x + b * y) * K (c * x + d * y)

def correlation (f : ZMod P → ℝ) (g A : ZMod P → ZMod P → ℝ) : ℝ :=
  𝔼 y, 𝔼 y', 𝔼 x, g y y' * (f x * (A x y * A x y'))

private theorem shifted_form (a b β γ : ZMod P) (h : a + b * β = 0)
    (v w u s : ZMod P) :
    a * (v + w + u) + b * (β * v + γ * w + s) =
      a * (w + u) + b * (γ * w + s) := by
  calc
    _ = (a + b * β) * v + (a * (w + u) + b * (γ * w + s)) := by ring
    _ = _ := by rw [h, zero_mul, zero_add]

private theorem shifted_form' (c d β γ : ZMod P) (h : c + d * γ = 0)
    (v w u s : ZMod P) :
    c * (v + w + u) + d * (β * v + γ * w + s) =
      c * (v + u) + d * (β * v + s) := by
  rw [add_comm v w, add_comm (β * v), shifted_form c d γ β h]

theorem control_correlation {f H K : ZMod P → ℝ} {B e : ℝ}
    (g : ZMod P → ZMod P → ℝ) (a b c d : ZMod P)
    (hb : b ≠ 0) (hd : d ≠ 0) (hB : 0 ≤ B) (he : 0 ≤ e) (hf : cube f ≤ e ^ 8)
    (hH : ∀ y, |H y| ≤ 1) (hK : ∀ y, |K y| ≤ 1)
    (hg : ∀ y y', |g y y'| ≤ B) :
    |correlation f g (forms H K a b c d)| ≤ B * e := by
  let β := -a / b
  let γ := -c / d
  let D (v w : ZMod P) := β * v + γ * w
  have hβ : a + b * β = 0 := by
    dsimp only [β]
    rw [mul_div_cancel₀ _ hb, add_neg_cancel]
  have hγ : c + d * γ = 0 := by
    dsimp only [γ]
    rw [mul_div_cancel₀ _ hd, add_neg_cancel]
  unfold correlation
  rw [spread (fun x y y' => g y y' * (f x *
    (forms H K a b c d x y * forms H K a b c d x y'))) D]
  refine abs_avg_le _ fun s => abs_avg_le _ fun t => ?_
  let L (w u r : ZMod P) := a * (w + u) + b * (γ * w + r)
  let M (v u r : ZMod P) := c * (v + u) + d * (β * v + r)
  let J (w u : ZMod P) := H (L w u s) * H (L w u t)
  let I (v u : ZMod P) := K (M v u s) * K (M v u t)
  let G (v w : ZMod P) := g (D v w + s) (D v w + t)
  have hJ (w u : ZMod P) : |J w u| ≤ 1 :=
    (pair_abs_le (hH _) (hH _)).trans_eq (one_mul _)
  have hI (v u : ZMod P) : |I v u| ≤ 1 :=
    (pair_abs_le (hK _) (hK _)).trans_eq (one_mul _)
  refine le_trans ?_ (control_sum f J I G hB he hf hJ hI (fun _ _ => hg _ _))
  refine le_of_eq (congrArg abs (avg_congr fun v => avg_congr fun w =>
    avg_congr fun u => ?_))
  dsimp only [D, J, I, G, L, M, forms]
  rw [shifted_form a b β γ hβ, shifted_form a b β γ hβ,
    shifted_form' c d β γ hγ, shifted_form' c d β γ hγ]
  ac_rfl

theorem forms_flip (H K : ZMod P → ℝ) (a b c d : ZMod P) :
    (fun y x => forms H K a b c d x y) = forms H K b a d c := by
  funext y x
  unfold forms
  rw [add_comm (a * x), add_comm (c * x)]

theorem forms_unit {H K : ZMod P → ℝ} (a b c d : ZMod P)
    (hH : ∀ y, |H y| ≤ 1) (hK : ∀ y, |K y| ≤ 1) (x y : ZMod P) :
    |forms H K a b c d x y| ≤ 1 :=
  (pair_abs_le (hH _) (hK _)).trans_eq (one_mul _)

end EG02.Transfer
