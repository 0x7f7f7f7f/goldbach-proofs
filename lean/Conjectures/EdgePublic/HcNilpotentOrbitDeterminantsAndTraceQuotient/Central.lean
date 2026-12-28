import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace NilOrb

private theorem shiftEntries {F : Type} [Field F] {a : ℕ}
    (J : Matrix (Fin a) (Fin a) F)
    (hJ : ∀ i j, J i j = if j.val = i.val + 1 then 1 else 0)
    (n : ℕ) (i j : Fin a) :
    (J ^ n) i j = if j.val = i.val + n then 1 else 0 := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero, Fin.ext_iff, eq_comm]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : i.val + n < a
    · let k : Fin a := ⟨i.val + n, h⟩
      rw [sum_eq_single_of_mem k (mem_univ _)]
      · simp [ih, hJ, k, Nat.add_assoc]
      · intro l _ hl
        have hne : l.val ≠ i.val + n := fun e => hl (Fin.ext e)
        rw [ih, ite_eq_right hne, zero_mul]
    · rw [ite_eq_right (by omega), sum_eq_zero]
      intro l _
      rw [ih, ite_eq_right (by omega), zero_mul]

theorem central : ∀ (F : Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
      (p a : ℕ) [Fact p.Prime] [CharP F p], 3 ≤ a → p ∣ a →
    let M := Matrix (Fin a) (Fin a) F
    let J : M := fun i j => if j.val = i.val + 1 then 1 else 0
    (∀ g : Mˣ, (g : M) * J = J * (g : M) ↔
       (∃ c : Fin a → F, (∀ i, i.val = 0 → c i ≠ 0) ∧
        (g : M) = ∑ i, c i • J ^ i.val ∧
        ∀ i, i.val = 0 → (Matrix.GeneralLinearGroup.det g : F) = (c i) ^ a)) := by
  intro F _ _ _ p a _ _ ha _ M J g
  let z : Fin a := ⟨0, by omega⟩
  have hpow := shiftEntries (F := F) (a := a) J (fun _ _ => rfl)
  constructor
  · intro h
    let c : Fin a → F := fun i => (g : M) z i
    have row (i j : Fin a) :
        (g : M) i j = ∑ k : Fin a, c k * (if j.val = k.val + i.val then 1 else 0) := by
      have hc : Commute J (g : M) := h.symm
      have e := congrArg (fun X : M => X z j) (hc.pow_left i.val).eq
      change (J ^ i.val * (g : M)) z j = ((g : M) * J ^ i.val) z j at e
      rw [Matrix.mul_apply, Matrix.mul_apply] at e
      simp only [hpow] at e
      rw [sum_eq_single_of_mem i (mem_univ _)] at e
      · simpa only [z, Nat.zero_add, ite_true, one_mul] using e
      · intro l _ hl
        have hne : l.val ≠ z.val + i.val := by simpa [z, Fin.ext_iff] using hl
        rw [ite_eq_right hne, zero_mul]
    have tri : Matrix.IsUpperTriangular (g : M) := by
      intro i j hji
      change j.val < i.val at hji
      rw [row, sum_eq_zero]
      intro k _
      rw [ite_eq_right (by omega), mul_zero]
    have diag (i : Fin a) : (g : M) i i = c z := by
      rw [row, sum_eq_single_of_mem z (mem_univ _)]
      · simp [z]
      · intro l _ hl
        have hn : l.val ≠ 0 := fun e => hl (Fin.ext e)
        rw [ite_eq_right (by omega), mul_zero]
    have hd : (Matrix.GeneralLinearGroup.det g : F) = c z ^ a := by
      change Matrix.det (g : M) = _
      rw [Matrix.det_of_isUpperTriangular tri]
      simp [diag]
    refine ⟨c, ?_, ?_, ?_⟩
    · intro i hi
      have hz : i = z := Fin.ext hi
      rw [hz]
      intro he
      apply (Matrix.GeneralLinearGroup.det g).ne_zero
      rw [hd, he, zero_pow (by omega : a ≠ 0)]
    · ext i j
      rw [row, Matrix.sum_apply]
      apply sum_congr rfl
      intro k _
      rw [Matrix.smul_apply, hpow, smul_eq_mul, Nat.add_comm i.val k.val]
    · intro i hi
      rw [show i = z from Fin.ext hi]
      exact hd
  · rintro ⟨c, _, he, _⟩
    rw [he, Finset.sum_mul, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Matrix.smul_mul, Matrix.mul_smul, (Commute.refl J |>.pow_left i.val).eq]

end NilOrb
