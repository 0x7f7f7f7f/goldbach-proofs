import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.PivotRows
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Congruence
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Orders

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] {a b : ℕ} {u y v z p q : Pol k} {c d : Vec k}

namespace PivotRows

private theorem update_congr (u y v z : Pol k) (h : vcong b c d) :
    vcong b (update u y v z c) (update u y v z d) := by
  intro i
  fin_cases i
  · exact h 0
  · exact (h 0).mul_left (u + v)
  · exact (h 1).mul_left (u + v)
  · exact h 3
  · exact ((h 2).mul_left (u + v)).add (h 3)
  · exact ((((h 0).mul_left z).add ((h 3).mul_left u)).add
      ((h 1).mul_left (v ^ 3))).add ((h 2).mul_left (v ^ 2))
  · exact ((((h 0).mul_left (z * v + u * y)).add
      ((h 1).mul_left (z + u ^ 4 + v ^ 4 + y))).add
      ((h 3).mul_left (u ^ 2))).add ((h 4).mul_left (v ^ 2))
  · exact ((((h 0).mul_left (z * v ^ 2 + X + u ^ 6 + u ^ 2 * y + v ^ 6)).add
      ((h 2).mul_left (z + u ^ 4 + v ^ 4 + y))).add
      ((h 3).mul_left (u ^ 3))).add ((h 4).mul_left (v ^ 3))

-- The two free entries are unchanged. Each application determines one more
-- layer of the triangular system, so the fourth application is the pivot.
theorem fixed_pivot (b : ℕ) (u y v z : Pol k) (c : Vec k) :
    vcong b c (update u y v z c) ↔ vcong b c (pivot u y v z (c 0) (c 3)) := by
  constructor
  · intro h
    have h₂ := update_congr u y v z h
    have h₃ := update_congr u y v z h₂
    have h₄ := update_congr u y v z h₃
    exact ((h.trans h₂).trans h₃).trans h₄
  · intro h
    exact h.trans (update_congr u y v z h).symm

theorem rem_congr (u y v z : Pol k) (h : vcong b c d) :
    Cong b (remEven u y v z c) (remEven u y v z d) ∧
    Cong b (remOdd u y v z c) (remOdd u y v z d) := by
  constructor
  · exact (((((h 1).mul_left (z * v ^ 2 + u ^ 6 + u ^ 2 * y + v ^ 6)).add
      ((h 2).mul_left (z * v + u * y))).add ((h 3).mul_left y)).add
      ((h 4).mul_left z)).add ((h 0).mul_left (X * (u + v)))
  · exact (((((h 0).mul_left (y + z)).add ((h 3).mul_left u)).add
      ((h 4).mul_left v)).add ((h 1).mul_left (u ^ 3 + v ^ 3))).add
      ((h 2).mul_left (u ^ 2 + v ^ 2))

private theorem fourth_power (r u y v z p q : Pol k) :
    let P := pivot (r * u) (r * y) (r * v) (r * z) p q
    r ^ 4 ∣ remEven (r * u) (r * y) (r * v) (r * z) P -
        ((r * y + r * z) * q + X * (r * u + r * v) * p) ∧
    r ^ 4 ∣ remOdd (r * u) (r * y) (r * v) (r * z) P -
        ((r * y + r * z) * p + (r * u + r * v) * q) := by
  dsimp only
  constructor
  · refine ⟨p * ((z * v ^ 2 + r ^ 3 * u ^ 6 + u ^ 2 * y + r ^ 3 * v ^ 6) * (u + v) +
        (z * v + u * y) * (u + v) ^ 2 + z * (u + v) ^ 3), ?_⟩
    simp only [remEven, pivot, Matrix.cons_val]
    ring
  · refine ⟨p * ((u ^ 3 + v ^ 3) * (u + v) + (u ^ 2 + v ^ 2) * (u + v) ^ 2 +
        v * (u + v) ^ 3), ?_⟩
    simp only [remOdd, pivot, Matrix.cons_val]
    ring

theorem rem_pivot (hu : ordOk b u y) (hv : ordOk b v z) (p q : Pol k) :
    Cong b (remEven u y v z (pivot u y v z p q)) ((y + z) * q + X * (u + v) * p) ∧
    Cong b (remOdd u y v z (pivot u y v z p q)) ((y + z) * p + (u + v) * q) := by
  let m := max 1 ((b + 1) / 3)
  have hd : (X : Pol k) ^ b ∣ (X ^ m) ^ 4 := by
    rw [← pow_mul]
    exact pow_dvd_pow X (by unfold m; omega)
  obtain ⟨U, hU⟩ := hu.weak.1
  obtain ⟨Y, hY⟩ := hu.weak.2
  obtain ⟨V, hV⟩ := hv.weak.1
  obtain ⟨Z, hZ⟩ := hv.weak.2
  rw [hU, hY, hV, hZ]
  obtain ⟨he, ho⟩ := fourth_power (X ^ m) U Y V Z p q
  exact ⟨hd.trans he, hd.trans ho⟩

theorem scaled_congr (a : ℕ) (r : Pol k) (h : Cong b p q) :
    Cong (a + b) (X ^ a * p) r ↔ Cong (a + b) (X ^ a * q) r := by
  have hs : Cong (a + b) (X ^ a * p) (X ^ a * q) := by
    rw [Cong, pow_add, ← mul_sub]
    exact mul_dvd_mul (dvd_refl _) h
  exact ⟨hs.symm.trans, hs.trans⟩

end PivotRows

open PivotRows

theorem joint_pivot [CharP k 2] (ha : b ≤ a) (hu : ordOk a u y) (hv : ordOk b v z)
    (c : Vec k) :
    divs (a + b) (joint (tx u y) (tw u y + vs a c) (tx v z)) ↔
      vcong b c (pivot u y v z (c 0) (c 3)) ∧ eqn a b u y v z (mix (c 3) (c 0)) := by
  rw [joint_rows, fixed_pivot, eqn_mix]
  apply and_congr_right
  intro hc
  obtain ⟨he, ho⟩ := rem_congr u y v z hc
  obtain ⟨he', ho'⟩ := rem_pivot (hu.mono ha) hv (c 0) (c 3)
  exact and_congr (scaled_congr a _ (he.trans he')) (scaled_congr a _ (ho.trans ho'))

end ETS
