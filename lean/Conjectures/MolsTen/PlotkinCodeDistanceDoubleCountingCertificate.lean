import Mathlib

theorem Conjectures.MolsTen.PlotkinCodeDistanceDoubleCountingCertificate : (∀ (n : ℕ) (C : Finset (Fin n → Bool)), ∑ x ∈ C, ∑ y ∈ C, ∑ i, (if x i = y i then 0 else 1) = ∑ i, 2 * (C.filter fun x => x i = true).card * (C.filter fun x => x i = false).card) := by
  intro n C
  simp_rw [show ∀ x y : Bool, (if x = y then 0 else 1 : ℕ) =
    (if x = true then 1 else 0) * (if y = false then 1 else 0) +
    (if x = false then 1 else 0) * (if y = true then 1 else 0) from by decide]
  simp_rw [Finset.sum_comm (s := C) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole, Nat.cast_id]
  ring
