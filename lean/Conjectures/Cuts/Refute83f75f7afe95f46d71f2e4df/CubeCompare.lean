import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubePair

open Finset
open scoped BigOperators

noncomputable section
namespace EG02
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Removing the factors not coprime to the origin only costs their first moments. -/
theorem rest_delta {Y d : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hP : P ≤ Y^2010)
    (h : Family Y d D) (hm : mass D ≤ 1) (t : ℕ) (i j x : ZMod P) :
    |combo D (x+i) * combo D (x+j) * combo D (x+i+j) -
        combo (good D t) (x+i) * combo (good D t) (x+j) * combo (good D t) (x+i+j)| ≤
      1601^2 * shiftSum (fun y => |combo (bad D t) y|) i j x := by
  have he (y : ZMod P) : combo D y - combo (good D t) y = combo (bad D t) y := by
    rw [combo_split D t y, add_sub_cancel_left]
  have hA := combo_abs hY hP h hm (Subset.refl D)
  have hB := combo_abs hY hP h hm (good_sub D t)
  simpa only [he, shiftSum] using
    (delta3 (d := combo (good D t) (x+i)) (c := combo D (x+i+j))
      (hA (x+i)) (hA (x+j)) (hB (x+j)) (hB (x+i+j)))

theorem delta_face {Y d : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hP : P ≤ Y^2010)
    (h : Family Y d D) (hm : mass D ≤ 1) (t : ℕ)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hρ : ∀ x, |ρ x| ≤ Z) (i j x : ZMod P) :
    |face ρ i j x * four (atom t) (combo D) (combo D) (combo D) i j x -
      face ρ i j x * four (atom t) (combo (good D t)) (combo (good D t))
        (combo (good D t)) i j x| ≤
      Z^4 * 1601^2 * (|atom t x| * shiftSum (fun y => |combo (bad D t) y|) i j x) := by
  have h1 := rest_delta hY hP h hm t i j x
  have h2 := face_abs hρ i j x
  unfold four
  rw [← mul_sub, mul_assoc (atom t x), mul_assoc (atom t x), mul_assoc (atom t x),
    mul_assoc (atom t x), ← mul_sub, abs_mul, abs_mul (atom t x)]
  refine (mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 (abs_nonneg (atom t x)))
    (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem corr_delta {Y d : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hP : P ≤ Y^2010)
    (h : Family Y d D) (hm : mass D ≤ 1) (t : ℕ)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hρ : ∀ x, |ρ x| ≤ Z) (i j : ZMod P) :
    |corr ρ t D i j - corr ρ t (good D t) i j| ≤ Z^4 * 1601^2 * err D t i j := by
  unfold corr err
  rw [← expect_sub_distrib, mul_expect]
  refine (abs_expect_le _ _).trans (expect_le_expect ?_)
  exact fun x _ => delta_face hY hP h hm t hρ i j x

theorem corr_all {Y d t : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hP : P ≤ Y^2010)
    (h : Family Y d D) (ht : t ∈ D) (hm : mass D ≤ 1)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) (i j : ZMod P) :
    |corr ρ t D i j| ≤ 408 * Z^5 * (d:ℝ)^7 / P + Z^4 * 1601^2 * err D t i j := by
  have he := corr_delta hY hP h hm t hρ i j
  have hg := corr_good h ht hZ hρ hρ' i j
  rw [show corr ρ t D i j = corr ρ t (good D t) i j +
      (corr ρ t D i j - corr ρ t (good D t) i j) by ring]
  exact (abs_add_le _ _).trans (add_le_add hg he)

end Cube
end EG02
