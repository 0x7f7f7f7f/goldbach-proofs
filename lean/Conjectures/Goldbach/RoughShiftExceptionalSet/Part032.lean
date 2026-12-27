import Conjectures.Goldbach.RoughShiftExceptionalSet.Part006
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential

/-! 有理相位与 1 的分离。余数与分母之差都至少是 1 时，距离至少 4/b。 -/

namespace ExceptionalSetResearch.RoughShift
open Real
noncomputable section

def rationalWave (m b : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((2 * π * ((m:ℝ)/b) : ℝ) : ℂ))

theorem rational_norm (m b : ℕ) : ‖rationalWave m b‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem wave_mod {m b : ℕ} (hb : 0 < b) : rationalWave m b = rationalWave (m % b) b := by
  unfold rationalWave
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨((m/b:ℕ):ℤ),?_⟩
  have he : (m:ℝ)/b = ((m % b:ℕ):ℝ)/b + ((m/b:ℕ):ℝ) := by
    have h : (0:ℝ) < b := by exact_mod_cast hb
    have hn : ((m % b:ℕ):ℝ) + b*((m/b:ℕ):ℝ) = m := by exact_mod_cast Nat.mod_add_div m b
    field_simp
    linarith only [hn]
  rw [he]
  simp only [Int.cast_natCast,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_ofNat]
  ring

theorem wave_trivial {m b : ℕ} (hb : 0 < b) (hm : b ∣ m) : rationalWave m b = 1 := by
  rw [wave_mod hb,Nat.mod_eq_zero_of_dvd hm]
  simp [rationalWave]

theorem lower_sin_half {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/2) :
    2*x ≤ |sin (π*x)| := by
  have ha : |π*x| ≤ π/2 := by
    rw [abs_of_nonneg (mul_nonneg pi_pos.le hx)]
    linarith only [mul_le_mul_of_nonneg_left hh pi_pos.le]
  have h := Real.mul_abs_le_abs_sin ha
  rw [abs_of_nonneg (mul_nonneg pi_pos.le hx),show 2/π*(π*x) = 2*x by field_simp] at h
  exact h

theorem lower_sin {x r : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) (hx' : r ≤ 1-x) :
    2*r ≤ |sin (π*x)| := by
  by_cases hm : x ≤ 1/2
  · exact (by linarith only [hx] : 2*r ≤ 2*x).trans (lower_sin_half (hr.trans hx) hm)
  · rw [← sin_pi_sub,show π-π*x = π*(1-x) by ring]
    exact (by linarith only [hx'] : 2*r ≤ 2*(1-x)).trans
      (lower_sin_half (hr.trans hx') (by linarith only [hm]))

theorem wave_separation {m b : ℕ} (hb : 0 < b) (hm : ¬ b ∣ m) :
    4 / (b:ℝ) ≤ ‖rationalWave m b - 1‖ := by
  have h : m % b ≠ 0 := fun hz => hm (Nat.dvd_of_mod_eq_zero hz)
  have h₀ : 0 < (b:ℝ) := by exact_mod_cast hb
  have le : 1/(b:ℝ) ≤ ((m % b:ℕ):ℝ)/b := by
    apply div_le_div_of_nonneg_right _ h₀.le
    exact_mod_cast (show 1 ≤ m % b by omega)
  have ge : 1/(b:ℝ) ≤ 1-((m % b:ℕ):ℝ)/b := by
    have hl : (1:ℝ) + ((m % b:ℕ):ℝ) ≤ b :=
      by exact_mod_cast (show 1+m % b ≤ b by have := Nat.mod_lt m hb; omega)
    rw [le_sub_iff_add_le,← add_div,div_le_iff₀ h₀,one_mul]
    exact hl
  rw [wave_mod hb,rationalWave,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*π*(((m % b:ℕ):ℝ)/b)/2 = π*(((m % b:ℕ):ℝ)/b) by ring,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [show 4/(b:ℝ) = 4*(1/b) by ring]
  linarith only [lower_sin (by positivity) le ge]

end
end ExceptionalSetResearch.RoughShift

/-! 小弧上的复分母和几何级数。频率表示为 β + a/b。 -/

namespace ExceptionalSetResearch.RoughShift
open Real
noncomputable section

structure Arc (X a b : ℕ) (β : ℝ) : Prop where
  pos : 0 < b
  cop : a.Coprime b
  small : (b:ℝ) ≤ sqrt X
  width : |β| ≤ (2/sqrt X)/b

def pole (X : ℕ) (β : ℝ) : ℂ :=
  (((X:ℝ)⁻¹:ℝ):ℂ)-2*(π:ℂ)*(β:ℂ)*Complex.I

def damp (X d : ℕ) (t : ℝ) := Complex.exp (-(d:ℂ)*pole X t)

def geometric (X d : ℕ) (t : ℝ) := (1-damp X d t)⁻¹

theorem pole_re (X : ℕ) (β : ℝ) : (pole X β).re = (X:ℝ)⁻¹ := by
  simp [pole,Complex.mul_re,Complex.mul_im]

theorem pole_lower (X : ℕ) (β : ℝ) : (X:ℝ)⁻¹ ≤ ‖pole X β‖ := by
  simpa [pole_re,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X)] using
    Complex.abs_re_le_norm (pole X β)

theorem pole_upper (X : ℕ) (β : ℝ) : ‖pole X β‖ ≤ (X:ℝ)⁻¹+2*π*|β| := by
  unfold pole
  apply (norm_sub_le _ _).trans_eq
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]

theorem damp_phase (X d a b : ℕ) (β : ℝ) :
    damp X d (β+(a:ℝ)/b) = rationalWave (a*d) b * damp X d β := by
  unfold rationalWave damp pole
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem pole_on_arc {X a b : ℕ} {β : ℝ} (hx : 0 < X) (h : Arc X a b β) :
    (b:ℝ) * ‖pole X β‖ * sqrt X ≤ 1+4*π := by
  have hx' := Nat.cast_pos (α := ℝ) |>.mpr hx
  have hs := sqrt_pos_of_pos hx'
  have hb := Nat.cast_pos (α := ℝ) |>.mpr h.pos
  have h₁ : (b:ℝ) * (X:ℝ)⁻¹ * sqrt X ≤ 1 := by
    rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ hx',one_mul]
    exact (mul_le_mul_of_nonneg_right h.small hs.le).trans_eq (mul_self_sqrt hx'.le)
  have h₂ : (b:ℝ)*|β| * sqrt X ≤ 2 := by
    rw [mul_comm (b:ℝ)]
    exact (le_div_iff₀ hs).mp ((le_div_iff₀ hb).mp h.width)
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pole_upper X β) hb.le) hs.le
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ pi_pos.le]

theorem arc_small {X a b d : ℕ} {β : ℝ} (hx : 0 < X) (h : Arc X a b β)
    (hr : 2*(1+4*π) ≤ root4 X) (hd : d ≤ depth X) :
    ‖(d:ℂ) * pole X β‖ ≤ (1/2)/(b:ℝ) := by
  have hb := Nat.cast_pos (α := ℝ) |>.mpr h.pos
  have h₁ := (Nat.cast_le (α := ℝ) |>.mpr hd).trans (depth_bounds (by linarith [pi_pos] : 2 ≤ root4 X)).2.1
  have hr₀ := root4_pos hx
  rw [norm_mul,Complex.norm_natCast,le_div_iff₀ hb]
  apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos (Nat.cast_pos.mpr hx : 0 < (X:ℝ)))
  have h₂ := mul_le_mul_of_nonneg_left (pole_on_arc hx h) (Nat.cast_nonneg d)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 1+4*π)
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hr hr₀.le,root4_sq X]

end
end ExceptionalSetResearch.RoughShift
