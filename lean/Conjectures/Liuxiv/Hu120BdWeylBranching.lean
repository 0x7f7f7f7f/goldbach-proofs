import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.Liuxiv.Hu120BdWeylBranching : (∀ (n : ℕ) (μ : Fin (n + 1) → ℕ), Antitone μ →
  let R := AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ)
  let z := fun (j : Fin (n + 1)) (k : ℤ) =>
    (AddMonoidAlgebra.single (Pi.single j k) 1 : R)
  let d := fun i : Fin (n + 1) => (n : ℤ) - i.val
  let b := fun i => 2 * ((μ i : ℤ) + d i) + 1
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j => z j (b i) - z j (-b i)
  let D := fun (s : R) (l : Fin (n + 1) → ℤ) =>
    Matrix.of fun i j =>
      z j (2 * (l i + d i)) + s * z j (-(2 * (l i + d i)))
  let L := Fintype.piFinset fun i : Fin (n + 1) =>
    Finset.Icc (if h : i.val < n then (μ ⟨i.val + 1, Nat.succ_lt_succ h⟩ : ℤ) else -(μ i : ℤ))
      (μ i : ℤ)
  (∏ j, (z j 1 - z j (-1))) * (∑ l ∈ L, ((D 1 l).det + (D (-1) l).det)) =
    2 * B.det) := by
  intro n μ hμ R z d b B D L
  classical
  have hz (j : Fin (n + 1)) (a c : ℤ) : z j a * z j c = z j (a + c) := by
    simp [z, Pi.single_add]
  have tele (f : ℤ → R) (a c : ℤ) (h : a ≤ c) :
      ∑ x ∈ Finset.Icc a c, (f x - f (x - 1)) = f c - f (a-1) := by
    suffices hs : ∀ m : ℕ, ∑ x ∈ Finset.Icc a (a + m), (f x - f (x - 1)) = f (a + m) - f (a-1) by
      simpa only [show a + ((c-a).toNat : ℤ) = c by omega] using hs (c-a).toNat
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
          Finset.sum_insert (by simp), ih, add_sub_cancel_right]
      abel
  let a := fun i : Fin (n+1) =>
    if h : i.val < n then (μ ⟨i.val+1, Nat.succ_lt_succ h⟩ : ℤ) else -(μ i : ℤ)
  let A := fun i => Finset.Icc (a i) (μ i : ℤ)
  have ha (i : Fin (n+1)) : a i ≤ μ i := by
    unfold a
    split
    · norm_cast
      exact hμ (Fin.le_def.mpr (by simp))
    · omega
  let v := fun j => z j 1 - z j (-1)
  let U := fun (s : R) (j : Fin (n+1)) (e : ℤ) => z j e - s * z j (-e)
  let C := fun s : R => Matrix.of fun (i j : Fin (n+1)) =>
    U s j (b i) - U s j (2 * ((a i - 1) + d i) + 1)
  have main (s : R) : (∏ j, v j) * (∑ l ∈ L, (D s l).det) = (C s).det := by
    let w := fun (i : Fin (n+1)) (x : ℤ) (j : Fin (n+1)) =>
      z j (2 * (x + d i)) + s * z j (-(2 * (x + d i)))
    let M := Matrix.of fun i => ∑ x ∈ A i, w i x
    have he : M.det = ∑ l ∈ L, (D s l).det :=
      Matrix.detRowAlternating.toMultilinearMap.map_sum_finset (α := fun _ : Fin (n+1) => ℤ) w A
    rw [← he, ← Matrix.det_mul_row]
    congr 1
    ext i j : 1
    change v j * (∑ x ∈ A i, w i x) j = _
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Eq.trans ?_ (tele (fun x => U s j (2 * (x + d i) + 1)) (a i) (μ i) (ha i))
    apply Finset.sum_congr rfl
    intro x hx
    dsimp only [v, w, U]
    rw [sub_mul, mul_add (z j 1), mul_add (z j (-1)), mul_left_comm _ s _, mul_left_comm (z j (-1)) s _]
    simp only [hz]
    rw [show 1 + 2 * (x + d i) = 2 * (x + d i) + 1 by ring,
        show 1 + -(2 * (x + d i)) = -(2 * (x - 1 + d i) + 1) by ring,
        show -1 + 2 * (x + d i) = 2 * (x - 1 + d i) + 1 by ring,
        show -1 + -(2 * (x + d i)) = -(2 * (x + d i) + 1) by ring]
    ring
  have hlast (s : R) (j : Fin (n+1)) :
      C s (Fin.last n) j = (1+s) * B (Fin.last n) j := by
    simp only [C, B, Matrix.of_apply, U, a, Fin.val_last, lt_self_iff_false,
      dite_false, d, b, sub_self, add_zero]
    rw [show 2 * (-(μ (Fin.last n) : ℤ) - 1) + 1 = -(2 * (μ (Fin.last n) : ℤ) + 1) by ring, neg_neg]
    ring
  have hneg : (C (-1)).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last n)
    intro j
    rw [hlast]
    simp
  let T : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i j =>
    if hi : i.val < n then
      (if i = j then 1 else 0) - (if (⟨i.val+1,Nat.succ_lt_succ hi⟩ : Fin (n+1)) = j then 1 else 0)
    else if i = j then 2 else 0
  have hT : T.IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    simp only [T, Matrix.of_apply]
    rw [Fin.lt_def] at hj
    have hne : i ≠ j := fun he => (Nat.ne_of_lt hj) (congrArg Fin.val he.symm)
    split
    · rename_i hi
      have hne' : (⟨i.val+1,Nat.succ_lt_succ hi⟩ : Fin (n+1)) ≠ j := by
        rw [Ne, Fin.ext_iff]
        simp only
        omega
      simp [hne,hne']
    · simp [hne]
  have hdet : T.det = 2 := by
    rw [Matrix.det_of_isUpperTriangular hT, Finset.prod_eq_single (Fin.last n)]
    · simp [T]
    · intro i _ hi
      have hi' : i.val < n := by
        rw [Ne, Fin.ext_iff, Fin.val_last] at hi
        omega
      have hne : (⟨i.val+1,Nat.succ_lt_succ hi'⟩ : Fin (n+1)) ≠ i := by simp [Fin.ext_iff]
      simp [T,hi',hne]
    · simp
  have hmul : C 1 = T * B := by
    ext i j : 1
    rw [Matrix.mul_apply]
    by_cases h : i.val < n
    · let k : Fin (n+1) := ⟨i.val+1,Nat.succ_lt_succ h⟩
      have hk : 2 * (a i - 1 + d i) + 1 = b k := by
        simp only [a, h, dite_true, d, b, k, Nat.cast_add, Nat.cast_one]
        ring
      simp only [T, Matrix.of_apply, h, dite_true, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp only [C,Matrix.of_apply,hk,U,B,one_mul,k]
    · have hi : i = Fin.last n := by rw [Fin.ext_iff, Fin.val_last]; omega
      subst i
      rw [hlast]
      simp [T,one_add_one_eq_two]
  rw [Finset.sum_add_distrib, mul_add, main 1, main (-1), hneg, add_zero, hmul, Matrix.det_mul, hdet]
