import Conjectures.TriangleLogSaving.Ek01.Base
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace EK01.Fiber

private theorem bucket_eq {a b u v t r z : ℕ} (hz : 0 < z) (hc : t.Coprime r)
    (ha : t ∣ a) (hu : t ∣ u) (hb : r ∣ b) (hv : r ∣ v)
    (h : 3*a+z*b = 3*u+z*v) (hd : 3*a/(t*r) = 3*u/(t*r)) :
    a = u ∧ b = v := by
  have ht : 3*a ≡ 3*u [MOD t] :=
    (ha.modEq_zero_nat.trans hu.modEq_zero_nat.symm).mul_left 3
  have hr : z*b ≡ z*v [MOD r] :=
    (hb.modEq_zero_nat.trans hv.modEq_zero_nat.symm).mul_left z
  have h' : 3*a+z*b ≡ 3*u+z*v [MOD r] := by rw [h]
  have hm : 3*a % (t*r) = 3*u % (t*r) :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨ht, hr.add_right_cancel h'⟩
  have he : 3*a = 3*u := by
    calc
      3*a = 3*a % (t*r) + (t*r) * (3*a / (t*r)) := (Nat.mod_add_div _ _).symm
      _ = 3*u := by rw [hm, hd, Nat.mod_add_div]
  rw [he] at h
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide) he,
    Nat.eq_of_mul_eq_mul_left hz (Nat.add_left_cancel h)⟩

variable {P : ℕ} [Fact P.Prime]

/-- For fixed coprime divisors and fixed center, the quotient determines the pair. -/
theorem bucket_card {X t r z n : ℕ} (hz : 0 < z) (hc : t.Coprime r)
    (T : Finset (ZMod P × ZMod P))
    (hT : ∀ x ∈ T, x.1.val ≤ 2*X ∧ t ∣ x.1.val ∧ r ∣ x.2.val ∧
      35*(z+2)*(3*x.1.val+z*x.2.val) = n) :
    T.card ≤ 6*X/(t*r) + 1 := by
  let g := fun x : ZMod P × ZMod P => 3*x.1.val/(t*r)
  refine le_trans (b := (range (6*X/(t*r) + 1)).card)
    (card_le_card_of_injOn g ?_ ?_) (card_range _).le
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (show 3*x.1.val ≤ 6*X by have := (hT x hx).1; omega)))
  · intro x hx y hy he
    obtain ⟨_,ha,hb,hn⟩ := hT x hx
    obtain ⟨_,hu,hv,hn'⟩ := hT y hy
    have hf := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 35*(z+2))
      (hn.trans hn'.symm)
    obtain ⟨h1,h2⟩ := bucket_eq hz hc ha hu hb hv hf he
    exact Prod.ext (ZMod.val_injective P h1) (ZMod.val_injective P h2)

theorem bucket_bound {X t r M : ℕ} (ht : 0 < t) (hr : 0 < r)
    (hsm : t*r ≤ X) (hc : M ≤ 6*X/(t*r)+1) :
    (M : ℝ) ≤ 7*(X : ℝ)*(t : ℝ)⁻¹*(r : ℝ)⁻¹ := by
  have hn : M*(t*r) ≤ 7*X := by
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self (6*X) (t*r)
    omega
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, le_div_iff₀ hr', le_div_iff₀ ht',
    mul_assoc, mul_comm (r : ℝ)]
  exact_mod_cast hn

end EK01.Fiber
