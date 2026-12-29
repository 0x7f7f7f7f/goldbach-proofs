import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicDefs

noncomputable section
open scoped Classical
namespace EMF
namespace Conic

variable {A : Type} [CommRing A]

private theorem solved (m : L → A) (u z : A) (h₀ : m theta = 0) (h₁ : c₁ m = 0) (i : T) :
    z * m (reg i) = LS (d m u z) i := by
  have h16 : m (reg 16) = 0 := h₀
  have h12 : m (reg 12) = -m (reg 11) := eq_neg_of_add_eq_zero_left h₁
  fin_cases i <;> simp [LS, d, n, h16, h12] <;> ring

theorem fits_d (m : L → A) (u z : A) (h₀ : m theta = 0) (h₁ : c₁ m = 0) :
    Fits (d m u z) (fun a => z * m a) := by
  have hs := solved m u z h₀ h₁
  constructor
  · funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hs 0
    · rfl
    · exact hs 1
    · rfl
    · rfl
    · exact hs 2
    · exact hs 3
    · exact hs 4
    · exact hs 5
    · exact hs 7
    · exact hs 9
    · rfl
  · funext i
    fin_cases i
    · rfl
    · exact hs 6
    · exact hs 8
    · exact hs 10
    · exact hs 12
    · exact hs 11
    · exact hs 13
    · exact hs 14
    · exact hs 15
    · exact hs 16

theorem d_zero (m : L → A) (u z : A) : d m u z 0 = -(z * u) := by
  simp [d, n]

theorem xx_last (d : T → A) (c : A) : xx d c 16 = 0 := by simp [xx, X]

private def off (v : T → A) (z : A) := v 4 - v 3 + z * F v

private theorem form_d (m : L → A) (u z : A) :
    F (d m u z) = 1 + z * off (n m u) z := by
  simp [off, F, d]
  ring

private def initial (v : T → A) : T → A :=
  ![-v 6, v 8, v 10, v 12, -v 11, 0, -v 13, 0, -v 14, v 15, 0, -v 16, v 16, 0, 0, 0, 0]

private theorem x_d (m : L → A) (u z : A) (i : T) :
    X (d m u z) i = z * (initial (n m u) i + z * X (n m u) i) := by
  fin_cases i <;> simp [X, initial, d] <;> ring

private theorem r_d (m : L → A) (u z : A) (i : T) :
    R (d m u z) i = lineN 0 i + z * R (n m u) i := by
  fin_cases i <;> simp [R, d, lineN] <;> ring

/-- The denominator is a unit. The coefficient of the parameter
in the second block is the prescribed vector lineN 0. -/
theorem params {K : Type} [Field K] (m : L → O K) (u : O K) :
    ∃ (c : O K) (a b : T → O K), F (d m u chi) * c = 1 ∧
      (∀ i, xx (d m u chi) c i = chi * a i) ∧
      (∀ i, chi * rr (d m u chi) c i = chi * lineN 0 i + chi ^ 2 * b i) := by
  have hu : IsUnit (F (d m u chi)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, form_d]
    simp [chi]
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  refine ⟨c, fun i => c * (initial (n m u) i + chi * X (n m u) i),
    fun i => c * (R (n m u) i - off (n m u) chi * lineN 0 i), hc, ?_, ?_⟩
  · intro i
    rw [xx, x_d]
    ring
  · intro i
    rw [form_d] at hc
    rw [rr, r_d]
    linear_combination chi * lineN 0 i * hc

end Conic
end EMF
