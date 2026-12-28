import Conjectures.EdgePublic.HcExceptionalComponentAndOrthogonalFactors.Fixed

namespace ExFactor

open Matrix

private theorem leaf {n : ℕ} (M : Matrix (Fin (n+2)) (Fin (n+2)) ℤ)
    (D : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (E : Matrix (Fin n) (Fin n) ℤ)
    (a b : ℤ)
    (hD : ∀ i j, M i.castSucc j.castSucc = D i j)
    (hE : ∀ i j, D i.castSucc j.castSucc = E i j)
    (hd : M (Fin.last _) (Fin.last _) = 2)
    (ha : M (Fin.last _) (Fin.last n).castSucc = a)
    (hb : M (Fin.last n).castSucc (Fin.last _) = b)
    (hr : ∀ i : Fin n, M (Fin.last _) i.castSucc.castSucc = 0)
    (hc : ∀ i : Fin n, M i.castSucc.castSucc (Fin.last _) = 0) :
    M.det = 2 * D.det - a * b * E.det := by
  have sign (k : ℕ) : (-1 : ℤ) ^ (k+k) = 1 := by
    rw [← two_mul, pow_mul]
    simp
  have sign' : (-1 : ℤ) ^ (n+1+n) = -1 := by
    rw [show n+1+n = n+n+1 by omega, pow_succ, sign, one_mul]
  have small : M.submatrix Fin.castSucc Fin.castSucc = D := by
    ext i j
    exact hD i j
  let B := M.submatrix Fin.castSucc (Fin.last n).castSucc.succAbove
  have middle : B.det = b * E.det := by
    have bc (i : Fin (n+1)) : B i (Fin.last n) = M i.castSucc (Fin.last _) := by
      simp only [B, submatrix_apply, Fin.succAbove_castSucc_self, Fin.succ_last]
    have be : B.submatrix Fin.castSucc Fin.castSucc = E := by
      ext i j
      simp only [B, submatrix_apply, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr j.castSucc_lt_last),
        hD, hE]
    rw [det_succ_column B (Fin.last n), Fin.sum_univ_castSucc]
    simp only [bc, hc, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, hb,
      Fin.val_last, sign, one_mul, Fin.succAbove_last, be]
  rw [det_succ_row M (Fin.last _), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [hr, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, ha, hd, Fin.val_last,
    Fin.val_castSucc, sign, sign', Fin.succAbove_last, small]
  change -1 * a * B.det + 1 * 2 * D.det = _
  rw [middle]
  ring

private def cm (r : Fin 9) (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := by
  classical
  exact (let edge := fun (k:Fin 9) (i j:ℕ) =>
 if k=3 then (i=0 ∧ (j=1 ∨ j=2 ∨ j=3)) ∨ ((3 ≤ i) ∧ j=i+1)
 else if k=4 ∨ k=5 ∨ k=6 then
 (i=0 ∧ (j=1 ∨ j=2 ∨ j=4)) ∨ (i=2 ∧ j=3) ∨ ((4 ≤ i) ∧ j=i+1)
 else j=i+1
 let C := fun (k:Fin 9) (n:ℕ) => fun i j:Fin n =>
 if i=j then (2:ℤ) else if edge k i j ∨ edge k j i then
 if (k=1 ∧ i.val+1=j.val ∧ j.val=n-1) ∨
 (k=2 ∧ j.val+1=i.val ∧ i.val=n-1) ∨ (k=7 ∧ i.val=1 ∧ j.val=2)
 then -2 else if k=8 ∧ i.val=0 ∧ j.val=1 then -3 else -1 else 0
 C r m)

private theorem neCast {n : ℕ} (i : Fin n) : Fin.last n ≠ i.castSucc :=
  ne_of_gt i.castSucc_lt_last

private theorem chain (n : ℕ) :
    (cm 0 n).det = (n : ℤ) + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [det_fin_one]; rfl
  | more n ih jh =>
    rw [leaf (cm 0 (n+2)) (cm 0 (n+1)) (cm 0 n) (-1) (-1), ih, jh]
    · push_cast
      ring
    all_goals intros; simp [cm, neCast]
    all_goals omega

private theorem chainB (n : ℕ) : (cm 1 (n+2)).det = 2 := by
  rw [leaf (cm 1 (n+2)) (cm 0 (n+1)) (cm 0 n) (-1) (-2), chain, chain]
  · push_cast
    ring
  all_goals intros; simp [cm, neCast]
  all_goals split_ifs <;> omega

private theorem chainC (n : ℕ) : (cm 2 (n+2)).det = 2 := by
  rw [leaf (cm 2 (n+2)) (cm 0 (n+1)) (cm 0 n) (-2) (-1), chain, chain]
  · push_cast
    ring
  all_goals intros; simp [cm, neCast]
  all_goals split_ifs <;> omega

-- Triangular elimination for the two initial stars, adapted from
-- allezgavin's HcExceptionalKillingCertificates.Numeric.
private theorem star {n : ℕ} (L : Matrix (Fin n) (Fin n) ℤ)
    (hl : ∀ i j, decide (i < j → L i j = 0) = true)
    (hu : ∀ i j, decide (j < i → (L * cm 3 n) i j = 0) = true)
    (hn : ∏ i, L i i ≠ 0)
    (hd : ∏ i, (L * cm 3 n) i i = (∏ i, L i i) * 4) :
    (cm 3 n).det = 4 := by
  have hL : L.IsLowerTriangular := fun {i j} hlt => of_decide_eq_true (hl i j) hlt
  have hU : (L * cm 3 n).IsUpperTriangular := fun {i j} hlt => of_decide_eq_true (hu i j) hlt
  rw [← Matrix.det_of_isUpperTriangular hU, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular L hL] at hd
  exact mul_left_cancel₀ hn hd

private theorem branch (n : ℕ) : (cm 3 (n+3)).det = 4 := by
  induction n using Nat.twoStepInduction with
  | zero => apply star (n := 3) !![1,0,0; 1,2,0; 2,1,3] <;> decide +kernel
  | one => apply star (n := 4) !![1,0,0,0; 1,2,0,0; 2,1,3,0; 2,1,1,2] <;> decide +kernel
  | more n ih jh =>
    rw [leaf (cm 3 (n+5)) (cm 3 (n+4)) (cm 3 (n+3)) (-1) (-1), ih, jh]
    · norm_num
    all_goals intros; simp [cm, neCast]
    all_goals omega
theorem cartan : (by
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
 (∀ k n,valid k n → Matrix.det (C k n)=(det k n:ℤ)))) := by
  intro valid edge C det k n hv
  by_cases hk : 4 ≤ k
  · exact ExFactor.fixed k n hk hv
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    revert hk
    clear hv
    revert k
    decide
  rcases hcases with rfl | rfl | rfl | rfl
  · change (cm 0 n).det = ((n+1 : ℕ) : ℤ)
    simpa using chain n
  · change 2 ≤ n at hv
    change (cm 1 n).det = 2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hv
    exact chainB m
  · change 3 ≤ n at hv
    change (cm 2 n).det = 2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hv
    exact chainC (m+1)
  · change 4 ≤ n at hv
    change (cm 3 n).det = 4
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hv
    exact branch (m+1)

end ExFactor
