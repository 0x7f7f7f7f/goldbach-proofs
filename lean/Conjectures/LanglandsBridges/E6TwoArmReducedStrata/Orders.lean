import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Arms
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Mix

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] {a b t : ℕ} {u : Pol k}

theorem dvd_mix_general (t : ℕ) (y u : Pol k) :
    X ^ t ∣ mix y u ↔ X ^ (t / 2) ∣ u ∧ X ^ ((t + 1) / 2) ∣ y := by
  simp only [X_pow_dvd_iff]
  constructor
  · intro h
    constructor
    · intro i hi
      rw [← coeff_mix_odd y u]
      exact h _ (by omega)
    · intro i hi
      rw [← coeff_mix_even y u]
      exact h _ (by omega)
  · rintro ⟨hu, hy⟩ j hj
    rw [coeff_mix]
    split
    · exact hy _ (by omega)
    · exact hu _ (by omega)

theorem ordOk_iff (a : ℕ) (u y : Pol k) :
    ordOk a u y ↔ X ^ (max 2 ((2 * a + 2) / 3)) ∣ mix y u := by
  rw [ordOk, dvd_mix_general,
    show max 2 ((2 * a + 2) / 3) / 2 = max 1 ((a + 1) / 3) by omega,
    show (max 2 ((2 * a + 2) / 3) + 1) / 2 = max 1 ((a + 2) / 3) by omega]

theorem ordOk.y {y : Pol k} (h : ordOk a u y) : X ∣ y := by
  simpa only [pow_one] using ((pow_dvd_pow X (le_max_left 1 _)).trans h.2)

variable {y : Pol k}

theorem ordOk.mono (h : ordOk a u y) (hle : b ≤ a) : ordOk b u y := by
  rw [ordOk_iff] at h ⊢
  exact (pow_dvd_pow X (by omega)).trans h

theorem ordOk.x (h : ordOk a u y) : X ∣ u := by
  simpa only [pow_one] using ((pow_dvd_pow X (le_max_left 1 _)).trans h.1)

theorem ordOk.lower (h : ordOk a u y) : X ^ 2 ∣ mix y u :=
  (pow_dvd_pow X (le_max_left 2 _)).trans ((ordOk_iff a u y).mp h)

theorem ordOk.weak (h : ordOk a u y) :
    X ^ (max 1 ((a + 1) / 3)) ∣ u ∧ X ^ (max 1 ((a + 1) / 3)) ∣ y :=
  ⟨h.1, (pow_dvd_pow X (by omega)).trans h.2⟩

theorem dvd_expand_odd (h : X ^ t ∣ mix y u) : X ^ (t - 1) ∣ expand k 2 u := by
  obtain ⟨q, hq⟩ := ((dvd_mix_general t y u).mp h).1
  rw [hq, map_mul, map_pow, expand_X, ← pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _

-- Once the interleaved polynomial is divisible by X², both corrections vanish
-- strictly beyond the degree where the cube could have its first nonzero term.
private theorem numer_correction (ht : 2 ≤ t) (h : X ^ t ∣ mix y u) :
    X ^ (3 * t + 1) ∣ numer u y - mix y u ^ 3 := by
  rw [numer, add_assoc, add_sub_cancel_left]
  have hu := dvd_expand_odd h
  apply dvd_add
  · have hd := mul_dvd_mul (pow_dvd_pow_of_dvd hu 4) (pow_dvd_pow_of_dvd h 2)
    rw [← pow_mul, ← pow_mul, ← pow_add] at hd
    exact (pow_dvd_pow X (by omega)).trans hd
  · have hd := pow_dvd_pow_of_dvd hu 12
    rw [← pow_mul] at hd
    exact (pow_dvd_pow X (by omega)).trans hd

private theorem numer_step (ht : 2 ≤ t) (h : X ^ t ∣ mix y u)
    (hn : X ^ (3 * t + 1) ∣ numer u y) : X ^ (t + 1) ∣ mix y u := by
  have hc := dvd_sub hn (numer_correction ht h)
  rw [sub_sub_cancel] at hc
  obtain ⟨q, hq⟩ := h
  rw [hq, mul_pow, ← pow_mul, Nat.mul_comm 3 t, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at hc
  rw [hq, pow_succ]
  exact mul_dvd_mul (dvd_refl _) (prime_X.dvd_of_dvd_pow hc)

theorem numer_dvd (h : X ^ 2 ∣ mix y u) (n : ℕ) :
    X ^ n ∣ numer u y ↔ X ^ ((n + 2) / 3) ∣ mix y u := by
  constructor
  · intro hn
    have liftOrder (t : ℕ) (ht : 3 * t ≤ n + 2) : X ^ t ∣ mix y u := by
      induction t with
      | zero => simp
      | succ t ih =>
        by_cases ht' : 2 ≤ t
        · exact numer_step ht' (ih (by omega)) ((pow_dvd_pow X (by omega)).trans hn)
        · exact (pow_dvd_pow X (by omega)).trans h
    exact liftOrder _ (by omega)
  · intro hn
    let m := max 2 ((n + 2) / 3)
    have hm : X ^ m ∣ mix y u := by
      rw [show m = max 2 ((n + 2) / 3) from rfl, max_def]
      split <;> assumption
    have ha := numer_correction (le_max_left 2 _) hm
    have hb := pow_dvd_pow_of_dvd hm 3
    rw [← pow_mul] at hb
    have hc : X ^ n ∣ numer u y - mix y u ^ 3 := (pow_dvd_pow X (by omega)).trans ha
    have hd : X ^ n ∣ mix y u ^ 3 := (pow_dvd_pow X (by omega)).trans hb
    simpa only [sub_add_cancel] using dvd_add hc hd

end ETS
