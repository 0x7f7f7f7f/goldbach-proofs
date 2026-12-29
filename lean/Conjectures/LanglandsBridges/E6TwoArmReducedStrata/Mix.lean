import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Trunc

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k]

theorem coeff_mix (y u : Pol k) (j : ℕ) :
    (mix y u).coeff j = if j % 2 = 0 then y.coeff (j / 2) else u.coeff (j / 2) := by
  have ht : 0 < (2 : ℕ) := by decide
  cases j with
  | zero => simp [mix, coeff_expand ht]
  | succ j =>
    rw [mix, coeff_add, coeff_X_mul, coeff_expand ht, coeff_expand ht]
    by_cases hj : (j + 1) % 2 = 0
    · rw [ite_eq_left (show 2 ∣ j + 1 by omega), ite_eq_right (show ¬ 2 ∣ j by omega),
        ite_eq_left hj, add_zero]
    · rw [ite_eq_right (show ¬ 2 ∣ j + 1 by omega), ite_eq_left (show 2 ∣ j by omega),
        zero_add, ite_eq_right hj, show (j + 1) / 2 = j / 2 by omega]

theorem coeff_mix_even (y u : Pol k) (j : ℕ) :
    (mix y u).coeff (2 * j) = y.coeff j := by
  rw [coeff_mix, ite_eq_left (show 2 * j % 2 = 0 by omega), show 2 * j / 2 = j by omega]

theorem coeff_mix_odd (y u : Pol k) (j : ℕ) :
    (mix y u).coeff (2 * j + 1) = u.coeff j := by
  rw [coeff_mix, ite_eq_right (show (2 * j + 1) % 2 ≠ 0 by omega),
    show (2 * j + 1) / 2 = j by omega]

theorem mix_add (y u z v : Pol k) : mix (y + z) (u + v) = mix y u + mix z v := by
  simp only [mix, map_add, mul_add]
  abel

theorem mix_sub (y u z v : Pol k) : mix (y - z) (u - v) = mix y u - mix z v := by
  simp only [mix, map_sub, mul_sub]
  abel

theorem mix_mul (y u z v : Pol k) :
    mix y u * mix z v = mix (y * z + X * u * v) (y * v + u * z) := by
  simp only [mix, map_add, map_mul, expand_X]
  ring

theorem mix_X_pow (n : ℕ) (y u : Pol k) :
    mix (X ^ n * y) (X ^ n * u) = X ^ (2 * n) * mix y u := by
  simp only [mix, map_mul, map_pow, expand_X, pow_mul]
  ring

theorem mix_eq_iff (y u z v : Pol k) : mix y u = mix z v ↔ y = z ∧ u = v := by
  constructor
  · intro h
    constructor
    · ext j
      rw [← coeff_mix_even y u, ← coeff_mix_even z v, h]
    · ext j
      rw [← coeff_mix_odd y u, ← coeff_mix_odd z v, h]
  · rintro ⟨rfl, rfl⟩
    rfl

theorem dvd_mix (n : ℕ) (y u : Pol k) :
    X ^ (2 * n) ∣ mix y u ↔ X ^ n ∣ y ∧ X ^ n ∣ u := by
  simp only [X_pow_dvd_iff]
  constructor
  · intro h
    constructor
    · intro j hj
      rw [← coeff_mix_even y u]
      exact h _ (by omega)
    · intro j hj
      rw [← coeff_mix_odd y u]
      exact h _ (by omega)
  · rintro ⟨hy, hu⟩ j hj
    rw [coeff_mix, hy (j / 2) (by omega), hu (j / 2) (by omega), ite_self]

theorem cong_mix (n : ℕ) (y u z v : Pol k) :
    Cong (2 * n) (mix y u) (mix z v) ↔ Cong n y z ∧ Cong n u v := by
  unfold Cong
  rw [← mix_sub, dvd_mix]

theorem small_mix (n : ℕ) (y u : Pol k) :
    Small (2 * n) (mix y u) ↔ Small n y ∧ Small n u := by
  constructor
  · intro h
    constructor
    · intro j hj
      rw [← coeff_mix_even y u]
      exact h _ (by omega)
    · intro j hj
      rw [← coeff_mix_odd y u]
      exact h _ (by omega)
  · rintro ⟨hy, hu⟩ j hj
    rw [coeff_mix, hy (j / 2) (by omega), hu (j / 2) (by omega), ite_self]

def splitEven (n : ℕ) (p : Pol k) := pack n (fun j => p.coeff (2 * j))

def splitOdd (n : ℕ) (p : Pol k) := pack n (fun j => p.coeff (2 * j + 1))

theorem mix_split (n : ℕ) (p : Pol k) :
    mix (splitEven n p) (splitOdd n p) = trunc (2 * n) p := by
  ext j
  rw [coeff_mix, splitEven, splitOdd, coeff_pack, coeff_pack, coeff_trunc]
  simp only [show j < 2 * n ↔ j / 2 < n by omega]
  by_cases he : j % 2 = 0
  · rw [ite_eq_left he, show 2 * (j / 2) = j by omega]
  · rw [ite_eq_right he, show 2 * (j / 2) + 1 = j by omega]

theorem splitEven_mix (n : ℕ) (y u : Pol k) : splitEven n (mix y u) = trunc n y := by
  simp only [splitEven, trunc, coeff_mix_even]

theorem splitOdd_mix (n : ℕ) (y u : Pol k) : splitOdd n (mix y u) = trunc n u := by
  simp only [splitOdd, trunc, coeff_mix_odd]

theorem trunc_mix (n : ℕ) (y u : Pol k) :
    trunc (2 * n) (mix y u) = mix (trunc n y) (trunc n u) := by
  rw [← mix_split, splitEven_mix, splitOdd_mix]

end ETS
