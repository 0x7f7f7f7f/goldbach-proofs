import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Arms
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Mix

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] {a b s : ℕ} {u y v z : Pol k}

private def evenPart (u y v z : Pol k) :=
  y ^ 2 + X * u ^ 2 + (y * z + X * u * v) - (z ^ 2 + X * v ^ 2)

private def oddPart (u y v z : Pol k) := y * v + u * z

-- The two quadratic coefficients reappear in several positions after the swap.
private def principal (u y v z : Pol k) : Vec k :=
  ![oddPart u y v z, 0, 0, evenPart u y v z, evenPart u y v z, 0, 0, X * oddPart u y v z]

private def discrepancy (u y v z : Pol k) : Vec k :=
  other (tx u y) (tw u y) (tx v z) - tw v z

-- The two positions used for necessity require the stronger bound.
private def depth (i : Fin 8) : ℕ := if i = 0 ∨ i = 3 then 4 else 3

set_option maxHeartbeats 2000000 in
private theorem scaled_error (t u y v z : Pol k) (i : Fin 8) :
    t ^ depth i ∣ discrepancy (t*u) (t*y) (t*v) (t*z) i - principal (t*u) (t*y) (t*v) (t*z) i := by
  fin_cases i
  all_goals
    simp [depth, discrepancy, principal, evenPart, oddPart, other, sw, br, tx, tw]
    -- Put t first so that each normalized monomial starts with its power of t.
    rw [← zero_add (_ - _), ← sub_self t]
    ring_nf
    simp (config := {maxDischargeDepth := 100}) [dvd_add, dvd_sub, dvd_mul_of_dvd_left, pow_dvd_pow]

private theorem component_iff (hu : X ^ s ∣ u) (hy : X ^ s ∣ y)
    (hv : X ^ s ∣ v) (hz : X ^ s ∣ z) (i : Fin 8) (hb : b ≤ s * depth i) :
    X ^ b ∣ discrepancy u y v z i ↔ X ^ b ∣ principal u y v z i := by
  obtain ⟨u', rfl⟩ := hu
  obtain ⟨y', rfl⟩ := hy
  obtain ⟨v', rfl⟩ := hv
  obtain ⟨z', rfl⟩ := hz
  have he := scaled_error (X ^ s) u' y' v' z' i
  rw [← pow_mul] at he
  have hd := (pow_dvd_pow X hb).trans he
  constructor
  · intro h
    simpa only [sub_sub_cancel] using dvd_sub h hd
  · intro h
    simpa only [sub_add_cancel] using dvd_add hd h

variable [CharP k 2]

private theorem mix_criterion (b : ℕ) (u y v z : Pol k) :
    X ^ (2*b) ∣ (mix y u)^2 + mix y u * mix z v + (mix z v)^2 ↔
      X ^ b ∣ evenPart u y v z ∧ X ^ b ∣ oddPart u y v z := by
  have he :
      y*y + X*u*u + (y*z + X*u*v) + (z*z + X*v*v) = evenPart u y v z := by
    rw [evenPart, CharTwo.sub_eq_add]
    ring
  have ho : y*u + u*y + (y*v + u*z) + (z*v + v*z) = oddPart u y v z := by
    rw [mul_comm u y, CharTwo.add_self_eq_zero, mul_comm v z, CharTwo.add_self_eq_zero,
      zero_add, add_zero]
    rfl
  rw [sq, sq, mix_mul, mix_mul, mix_mul, ← mix_add, ← mix_add, he, ho, dvd_mix]

theorem compat_necessary (ha : b ≤ a) (hu : ordOk a u y) (hv : ordOk b v z)
    (hc : compat b u y v z) :
    X ^ (2*b) ∣ (mix y u)^2 + mix y u * mix z v + (mix z v)^2 := by
  let s := max 1 ((b+1)/3)
  have hu' : X ^ s ∣ u := (pow_dvd_pow X (show s ≤ max 1 ((a+1)/3) by unfold s; omega)).trans hu.1
  have hy' : X ^ s ∣ y := (pow_dvd_pow X (show s ≤ max 1 ((a+2)/3) by unfold s; omega)).trans hu.2
  have hz' : X ^ s ∣ z := (pow_dvd_pow X (show s ≤ max 1 ((b+2)/3) by unfold s; omega)).trans hv.2
  have hs : b ≤ s * 4 := by unfold s; omega
  rw [mix_criterion]
  exact ⟨(component_iff hu' hy' hv.1 hz' 3 hs).mp (hc 3),
    (component_iff hu' hy' hv.1 hz' 0 hs).mp (hc 0)⟩

theorem compat_sufficient (hu : X ^ (max 2 b) ∣ mix y u) (hv : X ^ (max 2 b) ∣ mix z v) :
    compat b u y v z := by
  let s := max 1 (b/2)
  have hs : 2*s ≤ max 2 b := by unfold s; omega
  obtain ⟨hy', hu'⟩ := (dvd_mix s y u).mp ((pow_dvd_pow X hs).trans hu)
  obtain ⟨hz', hv'⟩ := (dvd_mix s z v).mp ((pow_dvd_pow X hs).trans hv)
  have h₁ : X ^ b ∣ mix y u := (pow_dvd_pow X (le_max_right 2 b)).trans hu
  have h₂ : X ^ b ∣ mix z v := (pow_dvd_pow X (le_max_right 2 b)).trans hv
  have hm : X ^ (2*b) ∣ (mix y u)^2 + mix y u * mix z v + (mix z v)^2 := by
    rw [two_mul, pow_add, sq, sq]
    exact dvd_add (dvd_add (mul_dvd_mul h₁ h₁) (mul_dvd_mul h₁ h₂)) (mul_dvd_mul h₂ h₂)
  obtain ⟨he, ho⟩ := (mix_criterion b u y v z).mp hm
  intro i
  have hi : b ≤ s * depth i := by unfold s depth; split <;> omega
  apply (component_iff hu' hy' hv' hz' i hi).mpr
  fin_cases i <;> first | exact he | exact ho | exact dvd_zero _ | exact dvd_mul_of_dvd_right ho X

end ETS
