import Mathlib

namespace ExFactor

-- Triangular multipliers, adapting allezgavin's exceptional Killing certificates.
private theorem checkDet {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {d : ℕ}
    (L : Matrix (Fin n) (Fin n) ℤ)
    (hl : ∀ i j, decide (i < j → L i j = 0) = true)
    (hu : ∀ i j, decide (j < i → (L * C) i j = 0) = true)
    (hn : ∏ i, L i i ≠ 0)
    (hd : ∏ i, (L * C) i i = (∏ i, L i i) * (d : ℤ)) :
    C.det = (d : ℤ) := by
  have hL : L.IsLowerTriangular := fun {i j} hlt => of_decide_eq_true (hl i j) hlt
  have hU : (L * C).IsUpperTriangular := fun {i j} hlt => of_decide_eq_true (hu i j) hlt
  rw [← Matrix.det_of_isUpperTriangular hU, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular L hL] at hd
  exact mul_left_cancel₀ hn hd

theorem fixed : (by
  classical
  exact (let valid := fun (k:Fin 9) (n:ℕ) =>
 if k=0 then 1≤n else if k=1 then 2≤n else if k=2 then 3≤n
 else if k=3 then 4≤n else n=(if k=4 then 6 else if k=5 then 7
 else if k=6 then 8 else if k=7 then 4 else 2)
 let edge := fun (k:Fin 9) (i j:ℕ) =>
 if k=3 then (i=0 ∧ (j=1 ∨ j=2 ∨ j=3)) ∨ ((3 ≤ i) ∧ j=i+1)
 else if k=4 ∨ k=5 ∨ k=6 then
 (i=0 ∧ (j=1 ∨ j=2 ∨ j=4)) ∨ (i=2 ∧ j=3) ∨ ((4 ≤ i) ∧ j=i+1)
 else j=i+1
 let C := fun (k:Fin 9) (n:ℕ) => fun i j:Fin n =>
 if i=j then (2:ℤ) else if edge k i j ∨ edge k j i then
 if (k=1 ∧ i.val+1=j.val ∧ j.val=n-1) ∨
 (k=2 ∧ j.val+1=i.val ∧ i.val=n-1) ∨ (k=7 ∧ i.val=1 ∧ j.val=2)
 then -2 else if k=8 ∧ i.val=0 ∧ j.val=1 then -3 else -1 else 0
 let det := fun (k:Fin 9) (n:ℕ) =>
 if k=0 then n+1 else if k=1 ∨ k=2 ∨ k=5 then 2
 else if k=3 then 4 else if k=4 then 3 else 1
 (∀ k n,4 ≤ k → valid k n → Matrix.det (C k n)=(det k n:ℤ)))) := by
  dsimp only
  intro k
  fin_cases k <;> intro n hk hv
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · have h : n = 6 := hv
    subst n
    apply checkDet (n := 6) (Matrix.of ![![1, 0, 0, 0, 0, 0],
      ![1, 2, 0, 0, 0, 0],
      ![2, 1, 3, 0, 0, 0],
      ![2, 1, 3, 4, 0, 0],
      ![6, 3, 4, 2, 5, 0],
      ![6, 3, 4, 2, 5, 4]]) <;> decide +kernel
  · have h : n = 7 := hv
    subst n
    apply checkDet (n := 7) (Matrix.of ![![1, 0, 0, 0, 0, 0, 0],
      ![1, 2, 0, 0, 0, 0, 0],
      ![2, 1, 3, 0, 0, 0, 0],
      ![2, 1, 3, 4, 0, 0, 0],
      ![6, 3, 4, 2, 5, 0, 0],
      ![6, 3, 4, 2, 5, 4, 0],
      ![6, 3, 4, 2, 5, 4, 3]]) <;> decide +kernel
  · have h : n = 8 := hv
    subst n
    apply checkDet (n := 8) (Matrix.of ![![1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 2, 0, 0, 0, 0, 0, 0],
      ![2, 1, 3, 0, 0, 0, 0, 0],
      ![2, 1, 3, 4, 0, 0, 0, 0],
      ![6, 3, 4, 2, 5, 0, 0, 0],
      ![6, 3, 4, 2, 5, 4, 0, 0],
      ![6, 3, 4, 2, 5, 4, 3, 0],
      ![6, 3, 4, 2, 5, 4, 3, 2]]) <;> decide +kernel
  · have h : n = 4 := hv
    subst n
    apply checkDet (n := 4) (Matrix.of ![![1, 0, 0, 0],
      ![1, 2, 0, 0],
      ![1, 2, 3, 0],
      ![1, 2, 3, 2]]) <;> decide +kernel
  · have h : n = 2 := hv
    subst n
    apply checkDet (n := 2) (Matrix.of ![![1, 0],
      ![1, 2]]) <;> decide +kernel
end ExFactor
