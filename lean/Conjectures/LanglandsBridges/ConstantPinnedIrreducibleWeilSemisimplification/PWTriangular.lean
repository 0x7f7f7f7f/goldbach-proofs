import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp

/-! Triangularization retaining the generalized eigenspace decomposition.
Start with an eigenvector and triangularize the induced lower-right block.
A sequence of transvections clears the first row across distinct eigenvalues. -/

noncomputable section
namespace PW
namespace Tri

variable {k : Type} [Field k] {n : ℕ}
open Matrix

theorem first [IsAlgClosed k] (T : Matrix (Fin (n+1)) (Fin (n+1)) k) :
    ∃ P : Matrix (Fin (n+1)) (Fin (n+1)) k, IsUnit P ∧ ∀ i : Fin n, (P⁻¹ * T * P) i.succ 0 = 0 := by
  classical
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue T.mulVecLin
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact hv.2 (funext hn)
  let B := (1 : Matrix (Fin (n+1)) (Fin (n+1)) k).updateCol i v
  let P := B.submatrix id (Equiv.swap 0 i)
  have hB : B.det = v i := by
    unfold B
    rw [← cramer_apply, cramer_one]
    rfl
  have hP : IsUnit P.det := by
    unfold P
    rw [det_permute', hB, Equiv.Perm.sign_swap']
    split <;> simp [hi]
  refine ⟨P, P.isUnit_iff_isUnit_det.mpr hP, ?_⟩
  have hp : P.col 0 = v := by
    ext j
    simp [P, B]
  have he : T *ᵥ v = a • v := hv.apply_eq_smul
  have hc : (P⁻¹ * T * P).col 0 = a • (1 : Matrix (Fin (n+1)) (Fin (n+1)) k).col 0 := by
    rw [col_mul_eq_mulVec_col, hp, ← mulVec_mulVec, he, mulVec_smul,
      ← hp, ← col_mul_eq_mulVec_col, P.nonsing_inv_mul hP]
  intro j
  simpa [Matrix.one_apply] using congrFun hc j.succ

def lift (B : Matrix (Fin n) (Fin n) k) : Matrix (Fin (n+1)) (Fin (n+1)) k :=
  Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0))
    (fun i => Fin.cases 0 (fun j => B i j)))

theorem lift_one (B C : Matrix (Fin n) (Fin n) k) (h : B * C = 1) :
    lift B * lift C = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, lift, Matrix.one_apply ]
  case zero.succ j => exact (Fin.succ_ne_zero j).symm
  case succ.succ i j =>
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun U => U i j) h

theorem lower (T : Matrix (Fin (n+1)) (Fin (n+1)) k)
    (ht : ∀ i : Fin n, T i.succ 0 = 0)
    (Q : Matrix (Fin n) (Fin n) k) (hq : IsUnit Q) :
    IsUnit (lift Q) ∧
    (∀ i : Fin n, ((lift Q)⁻¹ * T * lift Q) i.succ 0 = 0) ∧
    (∀ i j : Fin n, ((lift Q)⁻¹ * T * lift Q) i.succ j.succ =
      (Q⁻¹ * T.submatrix Fin.succ Fin.succ * Q) i j) := by
  have hu := lift_one Q⁻¹ Q (Q.nonsing_inv_mul (Q.isUnit_iff_isUnit_det.mp hq))
  refine ⟨(lift Q).isUnit_iff_isUnit_det.mpr (isUnit_det_of_left_inverse hu), ?_⟩
  rw [Matrix.inv_eq_left_inv hu]
  constructor
  · intro i
    simp [Matrix.mul_apply, Fin.sum_univ_succ, lift, ht]
  · intro i j
    simp [Matrix.mul_apply, Fin.sum_univ_succ, lift, ht]

abbrev M (k : Type) (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) k

def Good (T : M k n) (m : ℕ) : Prop :=
  ∀ i j, (j < i ∨ (i ≠ 0 ∨ j.val < m) ∧ T i i ≠ T j j) → T i j = 0

theorem step (T : M k n) (m : Fin (n+1)) (ht : Good T m.val) :
    ∃ Q : M k n, IsUnit Q ∧ Good (Q⁻¹ * T * Q) (m.val + 1) := by
  by_cases hm : T 0 0 = T m m
  · refine ⟨1, isUnit_one, ?_⟩
    rw [inv_one, one_mul, mul_one]
    rintro i j (h | ⟨hi | hj, he⟩)
    · exact ht i j (Or.inl h)
    · exact ht i j (Or.inr ⟨Or.inl hi, he⟩)
    · apply ht i j
      refine Or.inr ⟨?_, he⟩
      by_cases hi : i = 0
      · right
        have hjm : j ≠ m := by rintro rfl; exact he (hi ▸ hm)
        omega
      · exact Or.inl hi
  have h0m : (0 : Fin (n+1)) ≠ m := by rintro rfl; exact hm rfl
  have hm0 := ht m 0 (Or.inl (Fin.pos_of_ne_zero h0m.symm))
  let c := T 0 m / (T m m - T 0 0)
  let Q := transvection 0 m c
  let U := transvection 0 m (-c) * T * transvection 0 m c
  have hu : transvection 0 m (-c) * Q = 1 := by
    rw [show Q = _ from rfl, transvection_mul_transvection_same _ _ h0m,
      neg_add_cancel, transvection_zero]
  refine ⟨Q, Q.isUnit_iff_isUnit_det.mpr (isUnit_det_of_left_inverse hu), ?_⟩
  rw [Matrix.inv_eq_left_inv hu]
  change Good U _
  have stable (i j : Fin (n+1)) (h : i ≠ 0 ∨ j.val < m.val) : U i j = T i j := by
    unfold U
    rcases h with hi | hj
    · by_cases hj : j = m
      · subst j
        rw [mul_transvection_apply_same, transvection_mul_apply_of_ne _ _ _ _ hi,
          transvection_mul_apply_of_ne _ _ _ _ hi,
          ht i 0 (Or.inl (Fin.pos_of_ne_zero hi)), mul_zero, add_zero]
      · rw [mul_transvection_apply_of_ne _ _ _ _ hj, transvection_mul_apply_of_ne _ _ _ _ hi]
    · rw [mul_transvection_apply_of_ne _ _ _ _ (show j ≠ m by omega)]
      by_cases hi : i = 0
      · subst i
        rw [transvection_mul_apply_same, ht m j (Or.inl hj), mul_zero, add_zero]
      · rw [transvection_mul_apply_of_ne _ _ _ _ hi]
  have diag (i) : U i i = T i i := stable i i (or_iff_not_imp_left.mpr fun h => by
    rw [not_ne_iff.mp h]
    exact Fin.pos_of_ne_zero h0m.symm)
  have clear : U 0 m = 0 := by
    unfold U
    rw [mul_transvection_apply_same, transvection_mul_apply_same, transvection_mul_apply_same,
      hm0, mul_zero, add_zero]
    have hn : T m m - T 0 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
    unfold c
    field_simp
    ring
  rintro i j (h | ⟨h, he⟩)
  · rw [stable i j (Or.inl (Fin.ne_zero_of_lt h))]
    exact ht i j (Or.inl h)
  · rw [diag, diag] at he
    by_cases hs : i ≠ 0 ∨ j.val < m.val
    · rw [stable i j hs]
      exact ht i j (Or.inr ⟨hs, he⟩)
    · have hi : i = 0 := by omega
      have hj : j = m := by omega
      rw [hi, hj]
      exact clear

theorem finish (T : M k n) (ht : Good T 0) (m : ℕ) (hm : m ≤ n+1) :
    ∃ Q : M k n, IsUnit Q ∧ Good (Q⁻¹ * T * Q) m := by
  induction m with
  | zero =>
    refine ⟨1, isUnit_one, ?_⟩
    simpa using ht
  | succ m ih =>
    obtain ⟨P, hP, hp⟩ := ih (by omega)
    obtain ⟨Q, hQ, hq⟩ := step _ (⟨m, hm⟩ : Fin (n+1)) hp
    refine ⟨P * Q, hP.mul hQ, ?_⟩
    simpa only [Matrix.mul_inv_rev, mul_assoc] using hq

end Tri

open Tri in
theorem triangular {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) k) :
    ∃ P : Matrix (Fin n) (Fin n) k, IsUnit P ∧
      ∀ i j, (j < i ∨ (P⁻¹ * T * P) i i ≠ (P⁻¹ * T * P) j j) → (P⁻¹ * T * P) i j = 0 := by
  induction n with
  | zero => exact ⟨1, isUnit_one, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨P, hP, hp⟩ := first T
    let B := P⁻¹ * T * P
    obtain ⟨Q, hQ, hq⟩ := ih (B.submatrix Fin.succ Fin.succ)
    obtain ⟨hu, hz, hd⟩ := lower B hp Q hQ
    have hg : Good ((lift Q)⁻¹ * B * lift Q) 0 := by
      intro i j
      cases i using Fin.cases
      · simp
      · rename_i i
        cases j using Fin.cases
        · exact fun _ => hz i
        · rename_i j
          rw [hd, hd, hd]
          intro h
          exact hq i j (h.imp (Fin.succ_lt_succ_iff.mp) And.right)
    obtain ⟨R, hR, hr⟩ := finish _ hg (n+1) le_rfl
    refine ⟨P * lift Q * R, (hP.mul hu).mul hR, ?_⟩
    have hfin : Good ((P * lift Q * R)⁻¹ * T * (P * lift Q * R)) (n+1) := by
      simpa only [B, Matrix.mul_inv_rev, mul_assoc] using hr
    intro i j h
    exact hfin i j (h.imp_right fun he => ⟨Or.inr j.isLt, he⟩)

end PW
