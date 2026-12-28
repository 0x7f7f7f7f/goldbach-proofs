import Conjectures.TriangleLogSaving.Zi01.Join
import Conjectures.TriangleLogSaving.Zi01.Inside
import Conjectures.TriangleLogSaving.Zi01.Boundary
import Conjectures.TriangleLogSaving.Zi01.Poly

theorem Conjectures.TriangleLogSaving.Zi01 : (let I₀ := Set.Icc (0:ℝ) 1
let e₀ := fun t : ℝ => Complex.exp (Complex.I * ((2*Real.pi*t:ℝ):ℂ))
let f := fun (a b c : ℂ) (t : ℝ) => Real.log ‖a+b*e₀ t+c*e₀ (-t)‖
let hat := fun (a b c : ℂ) (m : ℕ) =>
  ∫ t in I₀, (f a b c t:ℂ)*e₀ (-(m:ℝ)*t)
(∀ (a b c : ℂ) (m : ℕ), 1 ≤ m → 0 < ‖a‖+‖b‖+‖c‖ →
  MeasureTheory.IntegrableOn (f a b c) I₀ ∧
  (m:ℝ)*‖hat a b c m‖ ≤ 1 ∧
  (2*(‖b‖+‖c‖) ≤ ‖a‖ →
    (m:ℝ)*‖hat a b c m‖ ≤ (2*(‖b‖+‖c‖)/‖a‖)^m)) ∧
(∀ m : ℕ, 1 ≤ m → (m:ℝ)*‖hat (-2) 1 1 m‖ = 1)) := by
  have hf : ∀ (z : ℂ), ‖z‖ ≤ 1 → ∀ (m : ℕ), 1 ≤ m →
      ZI.cf (ZI.L z) m = -(z^m) / (2 * (m:ℂ)) :=
    fun z hz => ZI.extend ZI.inside z hz (ZI.intL z) (ZI.neL z)
  constructor
  · intro a b c m hm ha
    obtain ⟨d,r,s,hd,hr,hs,he,hu⟩ := ZI.decompose a b c ha
    obtain ⟨hi,eq⟩ := ZI.formula ZI.cf_const hf a b c r s d m hm hr hs hd he
    refine ⟨hi, ?_⟩
    change (m:ℝ) * ‖ZI.cf (ZI.form a b c) m‖ ≤ 1 ∧
      (2*(‖b‖+‖c‖) ≤ ‖a‖ → (m:ℝ)*‖ZI.cf (ZI.form a b c) m‖ ≤ (2*(‖b‖+‖c‖)/‖a‖)^m)
    rw [eq]
    have aux (x : ℝ) (hrx : ‖r‖ ≤ x) (hsx : ‖s‖ ≤ x) : ‖r^m+s^m‖ / 2 ≤ x^m := by
      have k := norm_add_le (r^m) (s^m)
      rw [norm_pow, norm_pow] at k
      linarith [pow_le_pow_left₀ (norm_nonneg r) hrx m, pow_le_pow_left₀ (norm_nonneg s) hsx m]
    exact ⟨by simpa using aux 1 hr hs, fun H => aux _ (hu H).1 (hu H).2⟩
  · intro m hm
    have hh := (ZI.formula ZI.cf_const hf (-2) 1 1 1 1 1 m hm
      (by simp) (by simp) zero_lt_one ZI.special).2
    change (m:ℝ) * ‖ZI.cf (ZI.form (-2) 1 1) m‖ = 1
    rw [hh, one_pow, one_add_one_eq_two, Complex.norm_ofNat]
    norm_num
