import Mathlib

namespace ExKill

private theorem primeSupport (a b c p : ℕ) (hp : p.Prime) :
    p ∣ 2^(a+1) * 3^(b+1) * 5^c ↔
      p ∈ (if c = 0 then ({2, 3} : Finset ℕ) else {2, 3, 5}) := by
  have h2 := Nat.prime_dvd_prime_iff_eq hp Nat.prime_two
  have h3 := Nat.prime_dvd_prime_iff_eq hp Nat.prime_three
  have h5 := Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 5 by decide)
  by_cases hc : c = 0
  · simp [hc, hp.dvd_mul, hp.prime.dvd_pow_iff_dvd, h2, h3]
  · simp [hc, hp.dvd_mul, hp.prime.dvd_pow_iff_dvd, h2, h3, h5, or_assoc]

-- The first rows are cumulative weighted row sums. Only the final
-- row of the triangular multiplier depends on the branching pattern.
private def elimRows {n : ℕ} (r : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i.val + 1 = n then r j else if j ≤ i then (j.val : ℤ) + 1 else 0

private theorem certify {n : ℕ} {C T : Matrix (Fin n) (Fin n) ℤ} {h : Fin n → ℤ}
    {d : ℕ} {bad : Finset ℕ} (ht : ∀ i j, T i j = h i * C i j)
    (a b c : ℕ) (L : Matrix (Fin n) (Fin n) ℤ)
    (hl : ∀ i j, decide (i < j → L i j = 0) = true)
    (hu : ∀ i j, decide (j < i → (L * C) i j = 0) = true)
    (hn : ∏ i, L i i ≠ 0)
    (hd : ∏ i, (L * C) i i = (∏ i, L i i) * (d : ℤ))
    (hf : ((∏ i, h i) * (d : ℤ)).natAbs = 2^(a+1) * 3^(b+1) * 5^c)
    (hb : bad = if c = 0 then {2, 3} else {2, 3, 5}) :
    C.det.natAbs = d ∧
    (T.det * C.det * (∏ i, h i) ≠ 0) ∧
    (∀ p : Nat, p.Prime → (p ∣ (T.det * C.det * (∏ i, h i)).natAbs ↔ p ∈ bad)) := by
  have hL : L.IsLowerTriangular := fun {i j} hlt => of_decide_eq_true (hl i j) hlt
  have hU : (L * C).IsUpperTriangular := fun {i j} hlt => of_decide_eq_true (hu i j) hlt
  rw [← Matrix.det_of_isUpperTriangular hU, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular L hL] at hd
  have hC := mul_left_cancel₀ hn hd
  have hT : T = Matrix.diagonal h * C := by
    ext i j
    rw [Matrix.diagonal_mul, ht]
  have hv : (T.det * C.det * (∏ i, h i)).natAbs =
      (2^(a+1) * 3^(b+1) * 5^c)^2 := by
    rw [hT, Matrix.det_mul, Matrix.det_diagonal, hC, ← hf, ← Int.natAbs_pow]
    congr 1
    ring
  refine ⟨by simp [hC], ?_, ?_⟩
  · intro hz
    rw [hz, Int.natAbs_zero] at hv
    exact (show (2^(a+1) * 3^(b+1) * 5^c : ℕ)^2 ≠ 0 by positivity) hv.symm
  · intro p hp
    rw [hv, hp.prime.dvd_pow_iff_dvd two_ne_zero, primeSupport a b c p hp, hb]

theorem numeric : ∀ t : Fin 5,
    let n := if t.val = 0 then 2 else if t.val = 1 then 4 else if t.val = 2 then 6 else if t.val = 3 then 7 else 8
    let C : Matrix (Fin n) (Fin n) Int := fun i j =>
      if i = j then 2 else if t.val = 0 then
        (if i.val = 0 ∧ j.val = 1 then -3 else if i.val = 1 ∧ j.val = 0 then -1 else 0)
      else if t.val = 1 then
        (if i.val = 1 ∧ j.val = 2 then -2 else
          if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0)
      else if (i.val + 1 = j.val ∧ j.val < n - 1) ∨ (j.val + 1 = i.val ∧ i.val < n - 1) ∨
        (i.val = 2 ∧ j.val = n - 1) ∨ (j.val = 2 ∧ i.val = n - 1) then -1 else 0
    let h := fun i : Fin n => if t.val = 0 then (if i.val = 0 then 8 else 24 : ℤ)
      else if t.val = 1 then (if i.val < 2 then 18 else 36) else if t.val = 2 then 24 else if t.val = 3 then 36 else 60
    let bad : Finset Nat := if t.val = 4 then {2, 3, 5} else {2, 3}
    ∀ T : Matrix (Fin n) (Fin n) ℤ, (∀ i j, T i j = h i * C i j) →
    (C.det.natAbs = (if t.val = 2 then 3 else if t.val = 3 then 2 else 1)) ∧
    (T.det * C.det * (∏ i, h i) ≠ 0) ∧
    (∀ p : Nat, p.Prime → (p ∣ (T.det * C.det * (∏ i, h i)).natAbs ↔ p ∈ bad)) := by
  intro t
  fin_cases t <;> intro n C h bad T ht
  · apply certify (n := 2) ht 5 0 0 (elimRows ![1, 2]) <;> decide +kernel
  · apply certify (n := 4) ht 5 7 0 (elimRows ![1, 2, 3, 2]) <;> decide +kernel
  · apply certify (n := 6) ht 17 6 0 (elimRows ![1, 2, 3, 2, 1, 2]) <;> decide +kernel
  · apply certify (n := 7) ht 14 13 0 (elimRows ![4, 8, 12, 9, 6, 3, 7]) <;> decide +kernel
  · apply certify (n := 8) ht 15 7 8 (elimRows ![5, 10, 15, 12, 9, 6, 3, 8]) <;> decide +kernel

end ExKill
