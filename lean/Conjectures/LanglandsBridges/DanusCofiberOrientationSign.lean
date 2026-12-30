import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Int.Order.Units

open Equiv.Perm

theorem Conjectures.LanglandsBridges.DanusCofiberOrientationSign : (by
  classical
  exact
    ∀ (I : Type) [Fintype I] [DecidableEq I] (π : Equiv.Perm I) (s : Finset I)
      (h : ∀ i, π i ∈ s ↔ i ∈ s),
      let a := Equiv.Perm.subtypePerm (p := fun i => i ∈ s) π h
      let b := Equiv.Perm.subtypePerm (p := fun i => i ∉ s) π (show ∀ i, π i ∉ s ↔ i ∉ s from fun i => not_congr (h i))
      (-1 : ℤ) ^ s.card * (Equiv.Perm.sign a).val =
        (-1 : ℤ) ^ Fintype.card I * (Equiv.Perm.sign π).val *
        ((-1 : ℤ) ^ (Fintype.card I - s.card) * (Equiv.Perm.sign b).val)) := by
  intro I _ _ π s h a b
  have hs : sign π = sign a * sign b := by
    have he : a.subtypeCongr b = π := by
      ext i
      by_cases hi : i ∈ s
      · rw [Equiv.Perm.subtypeCongr.left_apply a b hi]
        rfl
      · rw [Equiv.Perm.subtypeCongr.right_apply a b hi]
        rfl
    have hh := sign_subtypeCongr a b
    rw [he] at hh
    have eqF : (Subtype.fintype (fun i : I => i ∈ s)) = Finset.Subtype.fintype s :=
      Subsingleton.elim _ _
    rw [eqF] at hh
    exact hh
  have hn : (-1 : ℤ) ^ Fintype.card I = (-1 : ℤ) ^ s.card * (-1 : ℤ) ^ (Fintype.card I - s.card) := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ s)]
  let z : ℤˣ := (-1 : ℤˣ) ^ (Fintype.card I - s.card) * sign b
  have hz : z.val * z.val = 1 := by rw [← Units.val_mul, Int.units_mul_self]; rfl
  rw [hs, hn, Units.val_mul]
  apply Eq.trans (show (-1 : ℤ) ^ s.card * (sign a).val =
      (-1 : ℤ) ^ s.card * (sign a).val * (z.val * z.val) by rw [hz, mul_one])
  simp only [z, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  ac_rfl
