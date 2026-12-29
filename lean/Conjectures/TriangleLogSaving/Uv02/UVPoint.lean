import Mathlib

/-!
Coordinates for quadratic sampling. Folding the two Gauss factors into
the scale makes the limiting density the same on every box.
-/

noncomputable section
namespace UVPoint

open MeasureTheory

abbrev D := ℝ × ℝ × ℝ × ℝ
abbrev J := ℤ × ℤ × ℤ

def Q (θ : ℝ) (M : ℕ) : ℝ := (M : ℝ) ^ (1 - 2 * θ)

def A (M Q : ℝ) : ℝ := Real.pi^2 / 12 / (Q/M)^3

def G (j : J) : ℝ := if j.1 % 2 = 0 then 2 else 1

def Good (j : J) : Prop :=
  0 < j.1 ∧ 0 < j.2.1 ∧ Int.gcd j.1 j.2.1 = 1 ∧
  (j.1 % 2 = 0 → j.2.2 % 2 = (j.1 / 2) % 2)

def P (M Q : ℝ) (j : J) (w : ℝ) : D :=
  ((j.1 / Q) / G j, (j.2.1 / Q) / (Real.sqrt 2 * G j),
   M^2 * (Real.sqrt 2 * w - (j.2.1 : ℝ) / j.1),
   (((1 / Real.sqrt 2) * j.2.1 - j.2.2) / (Q/M)) / G j)

def sample (M Q : ℝ) (B : Set D) : Set ℝ :=
  {w | ∃ j : J, Good j ∧ P M Q j w ∈ B}

def rect (l u a b c d e f : ℝ) : Set D :=
  Set.Ico l u ×ˢ (Set.Ico a b ×ˢ (Set.Ico c d ×ˢ Set.Ico e f))

def boxes : Set (Set D) :=
  {B | ∃ l u a b c d e f : ℝ, 0 < l ∧ l < u ∧ 0 < a ∧ a < b ∧ c < d ∧ e < f ∧
    B = rect l u a b c d e f}

lemma G_bound (j : J) : 1 ≤ G j ∧ G j ≤ 2 := by
  unfold G
  split <;> norm_num

lemma G_pos (j : J) : 0 < G j := lt_of_lt_of_le zero_lt_one (G_bound j).1

theorem continuous_P (M Q : ℝ) (j : J) : Continuous (P M Q j) := by
  unfold P
  fun_prop

theorem measurableSet_sample {M Q : ℝ} {B : Set D} (hB : MeasurableSet B) :
    MeasurableSet (sample M Q B) := by
  have eq : sample M Q B = ⋃ j : J, ⋃ (_ : Good j), P M Q j ⁻¹' B := by
    ext w
    simp [sample]
  rw [eq]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    hB.preimage (continuous_P M Q j).measurable

end UVPoint
end
