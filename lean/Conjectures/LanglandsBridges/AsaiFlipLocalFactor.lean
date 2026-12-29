import Mathlib

open Matrix Finset
open scoped Kronecker

namespace AsaiLocal
variable {R : Type} [CommRing R] {n : ℕ}

def twist (A B : Matrix (Fin n) (Fin n) R) :=
  (A ⊗ₖ B).submatrix id (Equiv.prodComm (Fin n) (Fin n))

lemma kt (A B X Y : Matrix (Fin n) (Fin n) R) :
    (A ⊗ₖ B) * twist X Y = twist (A * X) (B * Y) := by
  unfold twist
  rw [mul_kronecker_mul]
  exact submatrix_mul_equiv (A ⊗ₖ B) (X ⊗ₖ Y) id (Equiv.refl _) (Equiv.prodComm _ _)

lemma tk (A B X Y : Matrix (Fin n) (Fin n) R) :
    twist A B * (X ⊗ₖ Y) = twist (A * Y) (B * X) := by
  unfold twist
  rw [mul_kronecker_mul]
  have h : X ⊗ₖ Y = (Y ⊗ₖ X).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext i j
    exact mul_comm _ _
  rw [h, submatrix_mul_equiv]

lemma tt (A B X Y : Matrix (Fin n) (Fin n) R) :
    twist A B * twist X Y = (A * Y) ⊗ₖ (B * X) := by
  have h : twist X Y = (Y ⊗ₖ X).submatrix (Equiv.prodComm _ _) id := by
    ext i j
    exact mul_comm _ _
  rw [h, twist, submatrix_mul_equiv, submatrix_id_id, mul_kronecker_mul]

lemma traces (C : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    trace (twist C 1 ^ (2*m)) = trace (C^m) ^ 2 ∧
    trace (twist C 1 ^ (2*m+1)) = trace (C^(2*m+1)) := by
  have h : twist C 1 ^ (2*m) = (C^m) ⊗ₖ (C^m) := by
    rw [pow_mul, sq, tt, mul_one, one_mul]
    induction m with
    | zero => simp only [pow_zero, one_kronecker_one]
    | succ m ih => rw [pow_succ, ih, pow_succ, mul_kronecker_mul]
  refine ⟨by rw [h, trace_kronecker, sq], ?_⟩
  rw [pow_succ, h, kt, mul_one, two_mul, add_right_comm, pow_add, pow_succ]
  simp only [trace, diag_apply, Fintype.sum_prod_type, twist, submatrix_apply,
    id_eq, Equiv.prodComm_apply, kroneckerMap_apply, Matrix.mul_apply]
  rfl

lemma cycle {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι R) (z : R) :
    det (1 - z • (X * Y)) = det (1 - z • (Y * X)) := by
  rw [← smul_mul_assoc, det_one_sub_mul_comm, Matrix.mul_smul]

def key (x : Fin n × Fin n) := toLex (min x.1 x.2, max x.1 x.2)

lemma fiber (x : Fin n × Fin n) (i j : Fin n) :
    key x = toLex (i,j) ↔ i ≤ j ∧ (x = (i,j) ∨ x = (j,i)) := by
  rcases x with ⟨a,b⟩
  simp only [key, toLex.injective.eq_iff, Prod.mk.injEq]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    omega
  · rw [min_eq_right h, max_eq_left h]
    omega

def mat (D : Matrix (Fin n) (Fin n) R) (z : R) := 1 - z • twist D 1

lemma entry (D : Matrix (Fin n) (Fin n) R) (z : R) (x y : Fin n × Fin n) :
    mat D z x y = (if x = y then 1 else 0) -
      z * (D x.1 y.2 * (if x.2 = y.1 then 1 else 0)) := by
  simp [mat, twist, Matrix.one_apply]

lemma upper (D : Matrix (Fin n) (Fin n) R) (z : R)
    (h : ∀ i j, j < i → D i j = 0) : (mat D z).BlockTriangular key := by
  intro x y hxy
  rw [entry, ite_eq_right (show x ≠ y from fun e => by subst y; exact lt_irrefl _ hxy)]
  by_cases he : x.2 = y.1
  · have hl : y.2 < x.1 := by
      by_contra! hn
      apply (not_le_of_gt hxy)
      unfold key
      rw [Prod.Lex.toLex_le_toLex']
      dsimp
      rw [he, min_comm y.1, max_comm y.1]
      exact ⟨min_le_min_right _ hn, fun _ => max_le_max_right _ hn⟩
    simp [h _ _ hl]
  · simp [he]

set_option maxHeartbeats 1000000 in
lemma block (D : Matrix (Fin n) (Fin n) R) (z : R) (i j : Fin n) :
    det ((mat D z).toSquareBlock key (toLex (i,j))) =
      (if i = j then 1 - z * D i i else 1) *
      (if i < j then 1 - z ^ 2 * D i i * D j j else 1) := by
  let S := {x : Fin n × Fin n // key x = toLex (i,j)}
  rcases lt_trichotomy i j with h | h | h
  · let a : S := ⟨(i,j), (fiber _ _ _).2 ⟨h.le, Or.inl rfl⟩⟩
    let b : S := ⟨(j,i), (fiber _ _ _).2 ⟨h.le, Or.inr rfl⟩⟩
    have hab : a ≠ b := fun e => h.ne (congrArg (fun x : S => x.val.1) e)
    let f : Fin 2 → S := fun k => if k = 0 then a else b
    have hf : Function.Bijective f := by
      constructor
      · intro u v
        fin_cases u <;> fin_cases v <;> simp [f, hab, Ne.symm hab]
      · intro x
        rcases ((fiber _ _ _).1 x.property).2 with hx | hx
        · exact ⟨0, Subtype.ext hx.symm⟩
        · exact ⟨1, Subtype.ext hx.symm⟩
    rw [← det_submatrix_equiv_self (Equiv.ofBijective f hf), det_fin_two]
    change mat D z (i,j) (i,j) * mat D z (j,i) (j,i) -
      mat D z (i,j) (j,i) * mat D z (j,i) (i,j) = _
    simp [entry, h, h.ne, Ne.symm h.ne]
    ring
  · subst j
    let _ : Unique {x : Fin n × Fin n // key x = toLex (i,i)} :=
      { default := ⟨(i,i), (fiber _ _ _).2 ⟨le_rfl, Or.inl rfl⟩⟩
        uniq := fun x => Subtype.ext (Or.elim ((fiber _ _ _).1 x.property).2 id id) }
    rw [det_unique]
    change mat D z (i,i) (i,i) = _
    simp [entry]
  · let _ : IsEmpty {x : Fin n × Fin n // key x = toLex (i,j)} :=
      ⟨fun x => h.not_ge ((fiber _ _ _).1 x.property).1⟩
    rw [det_isEmpty]
    simp [h.ne', h.not_gt]

lemma factor (D : Matrix (Fin n) (Fin n) R) (z : R)
    (h : ∀ i j, j < i → D i j = 0) :
    det (mat D z) = (∏ i, (1 - z * D i i)) *
      ∏ i, ∏ j ∈ Ioi i, (1 - z ^ 2 * D i i * D j j) := by
  rw [(upper D z h).det_fintype, ← Equiv.prod_comp toLex, Fintype.prod_prod_type,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp_rw [block]
  rw [prod_mul_distrib]
  congr 1
  · simp
  · rw [← prod_filter]
    congr 1
    ext j
    simp

end AsaiLocal

open AsaiLocal

theorem Conjectures.LanglandsBridges.AsaiFlipLocalFactor : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R),
      let C := A * B
      let L : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
        Matrix.of fun (i j : Fin n × Fin n) => A i.1 j.2 * B i.2 j.1
      (∀ m : ℕ,
        Matrix.trace (L ^ (2 * m)) = (Matrix.trace (C ^ m)) ^ 2 ∧
        Matrix.trace (L ^ (2 * m + 1)) = Matrix.trace (C ^ (2 * m + 1))) ∧
      ∀ P Q : Matrix (Fin n) (Fin n) R,
        P * Q = 1 → Q * P = 1 →
          let D := P * C * Q
          (∀ i j : Fin n, j < i → D i j = 0) →
            ∀ z : R,
              Matrix.det (1 - z • L) =
                (∏ i : Fin n, (1 - z * D i i)) *
                  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - z ^ 2 * D i i * D j j)) := by
  classical
  intro R _ n A B C L
  let Iₙ : Matrix (Fin n) (Fin n) R := 1
  have hl : L = (Iₙ ⊗ₖ B) * twist A 1 := by
    rw [kt, show Iₙ = 1 from rfl, one_mul, mul_one]
    rfl
  have hc : twist A 1 * (Iₙ ⊗ₖ B) = twist C 1 := by
    rw [tk, one_mul]
  constructor
  · intro m
    rw [hl, trace_mul_pow_comm, trace_mul_pow_comm _ _ (2*m+1), hc]
    exact traces C m
  · intro P Q hp hq D hd z
    rw [hl, AsaiLocal.cycle, hc]
    have e : twist C 1 = twist C 1 * (Q ⊗ₖ Q) * (P ⊗ₖ P) := by
      rw [Matrix.mul_assoc, ← mul_kronecker_mul, hq, one_kronecker_one, mul_one]
    rw [e, AsaiLocal.cycle, ← Matrix.mul_assoc, kt, tk, mul_one, hp]
    exact factor D z hd
