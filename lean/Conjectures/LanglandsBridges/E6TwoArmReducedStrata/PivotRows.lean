import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Arms
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Mix

noncomputable section
open scoped Classical
open Polynomial
namespace ETS.PivotRows

variable {k : Type} [Field k]

def update (u y v z : Pol k) (c : Vec k) : Vec k :=
  ![c 0, (u + v) * c 0, (u + v) * c 1, c 3, (u + v) * c 2 + c 3,
    z * c 0 + u * c 3 + v ^ 3 * c 1 + v ^ 2 * c 2,
    (z * v + u * y) * c 0 + (z + u ^ 4 + v ^ 4 + y) * c 1 + u ^ 2 * c 3 + v ^ 2 * c 4,
    (z * v ^ 2 + X + u ^ 6 + u ^ 2 * y + v ^ 6) * c 0 +
      (z + u ^ 4 + v ^ 4 + y) * c 2 + u ^ 3 * c 3 + v ^ 3 * c 4]

def remEven (u y v z : Pol k) (c : Vec k) : Pol k :=
  (z * v ^ 2 + u ^ 6 + u ^ 2 * y + v ^ 6) * c 1 +
    (z * v + u * y) * c 2 + y * c 3 + z * c 4 + X * (u + v) * c 0

def remOdd (u y v z : Pol k) (c : Vec k) : Pol k :=
  (y + z) * c 0 + u * c 3 + v * c 4 + (u ^ 3 + v ^ 3) * c 1 + (u ^ 2 + v ^ 2) * c 2

def valEven (u y : Pol k) : Pol k :=
  y ^ 3 + X * u ^ 2 * y + u ^ 4 * y ^ 2 + X * u ^ 6 + u ^ 12

def valOdd (u y : Pol k) : Pol k := X * u ^ 3 + u * y ^ 2

private theorem unpack (n : ℕ) (d : Vec k) :
    divs n d ↔
      (X ^ n ∣ d 0 ∧ X ^ n ∣ d 1 ∧ X ^ n ∣ d 2 ∧ X ^ n ∣ d 3 ∧ X ^ n ∣ d 5 ∧ X ^ n ∣ d 6) ∧
        X ^ n ∣ d 7 + X * d 0 ∧ X ^ n ∣ d 3 + d 4 := by
  constructor
  · intro h
    exact ⟨⟨h 0, h 1, h 2, h 3, h 5, h 6⟩,
      dvd_add (h 7) (dvd_mul_of_dvd_right (h 0) X), dvd_add (h 3) (h 4)⟩
  · rintro ⟨⟨h₀, h₁, h₂, h₃, h₅, h₆⟩, he, ho⟩ i
    have h₇ := (dvd_add_left (dvd_mul_of_dvd_right h₀ X)).mp he
    have h₄ := (dvd_add_right h₃).mp ho
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact h₆
    · exact h₇

private theorem fixed_iff (b : ℕ) (u y v z : Pol k) (c : Vec k) :
    let t := update u y v z c
    vcong b c t ↔ Cong b (c 1) (t 1) ∧ Cong b (c 2) (t 2) ∧ Cong b (c 4) (t 4) ∧
      Cong b (c 5) (t 5) ∧ Cong b (c 6) (t 6) ∧ Cong b (c 7) (t 7) := by
  intro t
  constructor
  · intro h
    exact ⟨h 1, h 2, h 4, h 5, h 6, h 7⟩
  · rintro ⟨h₁, h₂, h₄, h₅, h₆, h₇⟩ i
    fin_cases i
    · change Cong b (c 0) (c 0)
      simp [Cong]
    · exact h₁
    · exact h₂
    · change Cong b (c 3) (c 3)
      simp [Cong]
    · exact h₄
    · exact h₅
    · exact h₆
    · exact h₇

private theorem scaled_iff (a b : ℕ) (p q : Pol k) :
    X ^ (a + b) ∣ X ^ a * (p - q) ↔ Cong b p q := by
  rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero a X_ne_zero)]
  rfl

variable [CharP k 2]

set_option maxHeartbeats 4000000 in
private theorem row_ident (a : ℕ) (u y v z : Pol k) (c : Vec k) :
    let J := joint (tx u y) (tw u y + vs a c) (tx v z)
    let t := update u y v z c
    J 0 = X ^ a * (c 1 - t 1) ∧ J 1 = X ^ a * (c 2 - t 2) ∧
    J 2 = X ^ a * (c 4 - t 4) ∧ J 3 = X ^ a * (c 5 - t 5) ∧
    J 5 = X ^ a * (c 6 - t 6) ∧ J 6 = X ^ a * (c 7 - t 7) ∧
    J 7 + X * J 0 = X ^ a * remEven u y v z c - valEven u y ∧
    J 3 + J 4 = X ^ a * remOdd u y v z c - valOdd u y := by
  have : CharP (Pol k) 2 := inferInstance
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [joint, tx, tw, br, middle, arm, vs, update, remEven, remOdd, valEven, valOdd,
      Pi.add_apply, Matrix.cons_val, CharTwo.sub_eq_add]
    ring_nf
    reduce_mod_char!

theorem joint_rows (a b : ℕ) (u y v z : Pol k) (c : Vec k) :
    divs (a + b) (joint (tx u y) (tw u y + vs a c) (tx v z)) ↔
      vcong b c (update u y v z c) ∧
        Cong (a + b) (X ^ a * remEven u y v z c) (valEven u y) ∧
        Cong (a + b) (X ^ a * remOdd u y v z c) (valOdd u y) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₅, h₆, he, ho⟩ := row_ident a u y v z c
  have hf := fixed_iff b u y v z c
  dsimp only at hf
  rw [unpack, he, ho, h₀, h₁, h₂, h₃, h₅, h₆, hf]
  simp only [scaled_iff]
  rfl

private theorem numer_mix (u y : Pol k) :
    numer u y = mix (valEven u y) (valOdd u y) := by
  have : CharP (Pol k) 2 := inferInstance
  simp only [numer, mix, valEven, valOdd, map_add, map_mul, map_pow, expand_X]
  ring_nf
  reduce_mod_char!

theorem eqn_mix (a b : ℕ) (u y v z p q : Pol k) :
    eqn a b u y v z (mix q p) ↔
      Cong (a + b) (X ^ a * ((y + z) * q + X * (u + v) * p)) (valEven u y) ∧
      Cong (a + b) (X ^ a * ((y + z) * p + (u + v) * q)) (valOdd u y) := by
  rw [eqn, ← mix_add, mix_mul, ← mix_X_pow, numer_mix, cong_mix]

end ETS.PivotRows
