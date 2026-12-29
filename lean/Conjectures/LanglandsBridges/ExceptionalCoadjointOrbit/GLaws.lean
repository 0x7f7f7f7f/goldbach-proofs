import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.GMask
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.GTable
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.GMatrix

noncomputable section
open scoped Classical
open Polynomial Matrix
namespace ECO

namespace GCheck

private def slots : List GIdx :=
  [.inl 0, .inl 1,
   .inr (false, 0), .inr (false, 1), .inr (false, 2),
   .inr (false, 3), .inr (false, 4), .inr (false, 5),
   .inr (true, 0), .inr (true, 1), .inr (true, 2),
   .inr (true, 3), .inr (true, 4), .inr (true, 5)]

private theorem slots_nodup : slots.Nodup := by decide +kernel
private theorem slots_all : slots.toFinset = Finset.univ := by decide +kernel

-- A bit of the right column selects the corresponding column of the left matrix.
private def productCol (m : GMask) (b : ℕ) : List GIdx → ℕ
  | [] => 0
  | x :: xs =>
    (if b.testBit (gIndex x).val then m (gIndex x) else 0) ^^^ productCol m b xs

private def prodMask (m n : GMask) : GMask := fun j => productCol m (n j) slots
private def sumMask (m n : GMask) : GMask := fun j => m j ^^^ n j

variable (S : Type) [CommRing S] [CharP S 2]

private theorem xor_bit (b c n : ℕ) :
    (if (b ^^^ c).testBit n then (1 : S) else 0) =
      (if b.testBit n then (1 : S) else 0) + (if c.testBit n then (1 : S) else 0) := by
  rw [Nat.testBit_xor]
  cases b.testBit n <;> cases c.testBit n <;> simp [CharTwo.add_self_eq_zero]

private theorem productCol_bit (m : GMask) (b n : ℕ) (xs : List GIdx) (h : xs.Nodup) :
    (if (productCol m b xs).testBit n then (1 : S) else 0) =
      ∑ x ∈ xs.toFinset, (if (m (gIndex x)).testBit n then (1 : S) else 0) *
        (if b.testBit (gIndex x).val then (1 : S) else 0) := by
  induction xs with
  | nil => simp [productCol]
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [productCol, xor_bit, ih h.2, List.toFinset_cons, Finset.sum_insert (by simpa using h.1)]
    cases b.testBit (gIndex x).val <;> simp

private theorem mat_prod (m n : GMask) :
    gMaskMat S (prodMask m n) = gMaskMat S m * gMaskMat S n := by
  ext l j
  rw [Matrix.mul_apply, ← slots_all]
  exact productCol_bit S m (n (gIndex j)) (gIndex l).val slots slots_nodup

private theorem mat_sum (m n : GMask) :
    gMaskMat S (sumMask m n) = gMaskMat S m + gMaskMat S n := by
  ext l j
  exact xor_bit S (m (gIndex j)) (n (gIndex j)) (gIndex l).val

omit [CharP S 2] in
private theorem mat_zero : gMaskMat S (fun _ => 0) = 0 := by
  ext l j
  simp [gMaskMat]

private def bracketMask (i j : Fin 6) : GMask :=
  if i = 0 ∧ j = 3 then gMasks 4 1
  else if (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 3) then gMasks 5 1
  else fun _ => 0

private theorem regular_test :
    ∀ (i : Fin 6) (j : Fin 14),
      prodMask (gMasks i 1) (gMasks i 1) j = 0 ∧
      prodMask (gMasks i 1) (gMasks i 2) j = gMasks i 3 j ∧
      prodMask (gMasks i 1) (gMasks i 3) j = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem raise_test :
    ∀ (i j : Fin 6), 3 ≤ j.val → ∀ c : Fin 14,
      prodMask (gMasks i 1) (gMasks j 1) c =
        sumMask (prodMask (gMasks j 1) (gMasks i 1)) (bracketMask i j) c ∧
      prodMask (gMasks i 2) (gMasks j 1) c =
        sumMask (prodMask (gMasks j 1) (gMasks i 2)) (prodMask (bracketMask i j) (gMasks i 1)) c ∧
      prodMask (gMasks i 3) (gMasks j 1) c =
        sumMask (prodMask (gMasks j 1) (gMasks i 3)) (prodMask (bracketMask i j) (gMasks i 2)) c ∧
      prodMask (bracketMask i j) (gMasks i 3) c = 0 := by
  decide +kernel

private theorem regular_coeff (i : Fin 6) :
    gCoeff S i 1 * gCoeff S i 1 = 0 ∧
    gCoeff S i 1 * gCoeff S i 2 = gCoeff S i 3 ∧
    gCoeff S i 1 * gCoeff S i 3 = 0 := by
  have h₁ := congrArg (gMaskMat S) (funext fun j => (regular_test i j).1)
  have h₂ := congrArg (gMaskMat S) (funext fun j => (regular_test i j).2.1)
  have h₃ := congrArg (gMaskMat S) (funext fun j => (regular_test i j).2.2)
  simp only [mat_prod, mat_zero] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

private theorem raise_coeff (i j : Fin 6) (hj : 3 ≤ j.val) :
    let H := gMaskMat S (bracketMask i j)
    gCoeff S i 1 * gCoeff S j 1 = gCoeff S j 1 * gCoeff S i 1 + H ∧
    gCoeff S i 2 * gCoeff S j 1 = gCoeff S j 1 * gCoeff S i 2 + H * gCoeff S i 1 ∧
    gCoeff S i 3 * gCoeff S j 1 = gCoeff S j 1 * gCoeff S i 3 + H * gCoeff S i 2 ∧
    H * gCoeff S i 3 = 0 := by
  have h₁ := congrArg (gMaskMat S) (funext fun c => (raise_test i j hj c).1)
  have h₂ := congrArg (gMaskMat S) (funext fun c => (raise_test i j hj c).2.1)
  have h₃ := congrArg (gMaskMat S) (funext fun c => (raise_test i j hj c).2.2.1)
  have h₄ := congrArg (gMaskMat S) (funext fun c => (raise_test i j hj c).2.2.2)
  simp only [mat_prod, mat_sum, mat_zero] at h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

private theorem three_eq_one : (3 : S) = 1 := by
  rw [show (3 : S) = 2 + 1 by norm_num, CharTwo.two_eq_zero, zero_add]

omit [CharP S 2] in
private theorem coeff_C (i : Fin 6) (d : Fin 4) :
    (gCoeff S i d).map C = gCoeff (Polynomial S) i d := by
  ext l j
  simp only [Matrix.map_apply, gCoeff, gMaskMat, Matrix.of_apply]
  split <;> simp

omit [CharP S 2] in
private theorem coeff_derivative (t : Polynomial S) (i : Fin 6) (d : Fin 4) :
    (t • gCoeff (Polynomial S) i d).map derivative =
      derivative t • gCoeff (Polynomial S) i d := by
  ext l j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, gCoeff, gMaskMat, Matrix.of_apply]
  split <;> simp

private theorem regular_poly (i : Fin 6) :
    let M := fun d => gCoeff (Polynomial S) i d
    let t := (X : Polynomial S)
    let P := 1 + t • M 1 + t ^ 2 • M 2 + t ^ 3 • M 3
    P.map derivative = M 1 * P := by
  have h₀ : (1 : Matrix GIdx GIdx (Polynomial S)).map derivative = 0 := by
    ext l j
    simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split <;> simp
  have d₂ : derivative ((X : Polynomial S) ^ 2) = 0 := by
    rw [derivative_X_pow, CharP.cast_eq_zero S 2, map_zero, zero_mul]
  have d₃ : derivative ((X : Polynomial S) ^ 3) = X ^ 2 := by
    rw [derivative_X_pow, Nat.cast_ofNat, three_eq_one S, map_one, one_mul]
  obtain ⟨h₁, h₂, h₃⟩ := regular_coeff (Polynomial S) i
  dsimp only
  simp only [Matrix.map_add derivative (fun _ _ => derivative_add), h₀, coeff_derivative,
    derivative_X, d₂, d₃, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h₁, h₂, h₃,
    smul_zero, one_smul, zero_smul, zero_add, add_zero]

private theorem raise_poly (i j : Fin 6) (hj : 3 ≤ j.val) (t : S) :
    let P := 1 + t • gCoeff S i 1 + t ^ 2 • gCoeff S i 2 + t ^ 3 • gCoeff S i 3
    P * gCoeff S j 1 = (gCoeff S j 1 + t • gMaskMat S (bracketMask i j)) * P := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := raise_coeff S i j hj
  dsimp only
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, h₁, h₂, h₃, h₄, smul_add, smul_smul, smul_zero]
  rw [← sq t, ← pow_succ t 2]
  abel

private theorem high_idx : ∀ j : Fin 6, 3 ≤ wt gList j → 3 ≤ j.val := by decide +kernel

private theorem bracket_values :
    ∀ (i j l : Fin 6), 3 ≤ j.val → br gList 2 i j l =
      if i = 0 ∧ j = 3 then (if l = 4 then -3 else 0)
      else if i = 1 ∧ j = 4 then (if l = 5 then -1 else 0)
      else if i = 2 ∧ j = 3 then (if l = 5 then 3 else 0)
      else 0 := by
  simp only [br, g_root_iff g_good, g_B]
  decide +kernel

private theorem combo_mask (i j : Fin 6) (hj : 3 ≤ j.val) :
    combo gList 2 (fun l => (br gList 2 i j l : S)) = gMaskMat S (bracketMask i j) := by
  rw [combo, bracketMask]
  simp_rw [fun l => bracket_values i j l hj]
  by_cases h₁ : i = 0 ∧ j = 3
  · simp [h₁, CharTwo.neg_eq, three_eq_one, ite_smul, g_gen_mask, gCoeff]
  by_cases h₂ : i = 1 ∧ j = 4
  · simp [h₂, CharTwo.neg_eq, ite_smul, g_gen_mask, gCoeff]
  by_cases h₃ : i = 2 ∧ j = 3
  · simp [h₃, three_eq_one, ite_smul, g_gen_mask, gCoeff]
  · simp [h₁, h₂, h₃, mat_zero]

private theorem regular_list : Regular gList 2 S := by
  intro i _
  rw [g_step_mask, g_gen_mask, coeff_C]
  exact regular_poly S i

private theorem raise_list : Raise gList 2 S := by
  intro i j hj t
  have h := high_idx j hj
  rw [g_step_mask, g_gen_mask, combo_mask S i j h]
  exact raise_poly S i j h t

end GCheck

variable {a : Fin 6 → Vec 2}

private theorem combo_slot (ha : Good 2 a) (S : Type) [CommRing S]
    (i j : Fin 6) (l m : GIdx) :
    combo a 2 (fun k => (br a 2 (gEquiv ha i) (gEquiv ha j) k : S)) (gSlot ha l) (gSlot ha m) =
      combo gList 2 (fun k => (br gList 2 i j k : S)) l m := by
  rw [combo, combo, Matrix.sum_apply, Matrix.sum_apply, ← Equiv.sum_comp (gEquiv ha)]
  simp only [Matrix.smul_apply, g_br ha, g_gen ha]

theorem regularG (ha : Good 2 a) (S : Type) [CommRing S] [CharP S 2] : Regular a 2 S := by
  intro i hi
  obtain ⟨i, rfl⟩ := (gEquiv ha).surjective i
  rw [g_wt ha] at hi
  apply Matrix.ext
  intro l m
  obtain ⟨l, rfl⟩ := (gSlot ha).surjective l
  obtain ⟨m, rfl⟩ := (gSlot ha).surjective m
  have he := congrFun (congrFun (GCheck.regular_list S i hi) l) m
  rw [Matrix.mul_apply, ← Equiv.sum_comp (gSlot ha)]
  rw [Matrix.mul_apply] at he
  simpa only [Matrix.map_apply, g_gen ha, g_step ha] using he

theorem raiseG (ha : Good 2 a) (S : Type) [CommRing S] [CharP S 2] : Raise a 2 S := by
  intro i j hj t
  obtain ⟨i, rfl⟩ := (gEquiv ha).surjective i
  obtain ⟨j, rfl⟩ := (gEquiv ha).surjective j
  rw [g_wt ha] at hj
  ext l m
  obtain ⟨l, rfl⟩ := (gSlot ha).surjective l
  obtain ⟨m, rfl⟩ := (gSlot ha).surjective m
  have he := congrFun (congrFun (GCheck.raise_list S i j hj t) l) m
  rw [Matrix.mul_apply, Matrix.mul_apply]
  conv_lhs => rw [← Equiv.sum_comp (gSlot ha)]
  conv_rhs => rw [← Equiv.sum_comp (gSlot ha)]
  rw [Matrix.mul_apply, Matrix.mul_apply] at he
  simpa only [Matrix.add_apply, Matrix.smul_apply, g_gen ha, g_step ha, combo_slot ha] using he

end ECO
