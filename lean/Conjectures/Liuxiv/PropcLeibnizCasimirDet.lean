import Mathlib

open Matrix Polynomial

private theorem lexUpperProd {k : Type} [Field k] {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) k)
    (hD : ∀ i j u v, (u < i ∨ v < j) → D (i,j) (u,v) = 0) :
    D.det = ∏ i, ∏ j, D (i,j) (i,j) := by
  have upper : (Matrix.reindex toLex toLex D).IsUpperTriangular := by
    intro i j h
    change j < i at h
    rcases Prod.Lex.lt_iff.mp h with l|⟨_,l⟩
    · exact hD _ _ _ _ (Or.inl l)
    · exact hD _ _ _ _ (Or.inr l)
  rw [← Matrix.det_reindex_self toLex D,Matrix.det_of_isUpperTriangular upper,
    ← Equiv.prod_comp (toLex : (Fin m × Fin n) ≃ _),Fintype.prod_prod_type]
  rfl

set_option maxHeartbeats 630000 in
theorem Conjectures.Liuxiv.PropcLeibnizCasimirDet : (∀ (k : Type) [Field k] [CharZero k] (m n r : ℕ),
    let I := Fin m
    let J := Fin n
    let A := Fin r
    ∀ (U : A → Matrix I I k) (V : A → Matrix J J k) (K : Matrix A A k)
      (P : Matrix I I k) (Q : Matrix J J k) (C D : Matrix (I × J) (I × J) k),
      K.det ≠ 0 →
      (∀ a i u, u < i → U a i u = 0) → (∀ a j v, v < j → V a j v = 0) →
      (∀ i j u v, C (i,j) (u,v) =
        (if j = v then P i u else 0) + (if i = u then Q j v else 0)) →
      (∀ i j u v, D (i,j) (u,v) = ∑ a, ∑ b, U a i u * K a b * V b j v) →
      let w := fun i j => ∑ a, ∑ b, U a i i * K a b * V b j j
      (∀ i j, w i j ≠ 0) →
      let f := (C.map Polynomial.C + (Polynomial.X : Polynomial k) • D.map Polynomial.C).det
      f.natDegree = m*n ∧ f.leadingCoeff = (∏ i, ∏ j, w i j) ∧
        ((∀ i u, u < i → P i u = 0) → (∀ j v, v < j → Q j v = 0) →
          ∀ t : k, (C + t • D).det = ∏ i, ∏ j, (P i i + Q j j + t * w i j)) ∧
        ∀ s : Finset k, (∀ t ∈ s, (C + t • D).det = 0) → s.card ≤ m*n) := by
  classical
  intro k _ _ m n r I J A U V K P Q C D _ hu hv hc hd w hw f
  have tri (i j u v) (h : u < i ∨ v < j) : D (i,j) (u,v) = 0 := by
    rw [hd]
    rcases h with h|h
    · simp [fun a => hu a i u h]
    · simp [fun b => hv b j v h]
  have det : D.det = ∏ i, ∏ j, w i j := by
    rw [lexUpperProd D tri]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => hd i j i j
  have nz : D.det ≠ 0 := det.symm ▸ Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => hw i j
  have pe (t : k) : f.eval t = (C + t • D).det := by
    let e := Polynomial.evalRingHom t
    change e _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [e]
    exact mul_comm _ _
  have pf : f = Polynomial.C D.det * (-(D⁻¹ * C)).charpoly := by
    apply Polynomial.funext
    intro t
    have sc : Matrix.scalar (I × J) t = t • (1 : Matrix (I × J) (I × J) k) := by
      ext i j
      by_cases h : i = j <;> simp [h,Matrix.scalar_apply]
    rw [pe,eval_mul,eval_C,Matrix.eval_charpoly,← Matrix.det_mul,sub_neg_eq_add,sc,
      Matrix.mul_add,Matrix.mul_smul,mul_one,Matrix.mul_nonsing_inv_cancel_left _ _ nz.isUnit,add_comm]
  have deg : f.natDegree = m*n := by rw [pf,natDegree_C_mul nz];simp [I,J]
  have lead : f.leadingCoeff = ∏ i, ∏ j, w i j := by
    rw [pf,leadingCoeff_mul,leadingCoeff_C,(Matrix.charpoly_monic _).leadingCoeff,mul_one,det]
  refine ⟨deg,lead,?_,?_⟩
  · intro hp hq t
    have tc (i j u v) (h : u < i ∨ v < j) : (C + t • D) (i,j) (u,v) = 0 := by
      rw [Matrix.add_apply,Matrix.smul_apply,tri _ _ _ _ h,smul_zero,add_zero,hc]
      rcases h with h|h
      · simp [hp i u h,h.ne']
      · simp [hq j v h,h.ne']
    rw [lexUpperProd _ tc]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
      simp [hc,hd,w]
  · intro s hs
    have nf : f ≠ 0 := by
      intro e
      exact nz (by rw [det,← lead,e,leadingCoeff_zero])
    rw [← deg]
    apply Polynomial.card_le_degree_of_subset_roots
    intro t ht
    apply (Polynomial.mem_roots nf).mpr
    exact (pe t).trans (hs t ht)
