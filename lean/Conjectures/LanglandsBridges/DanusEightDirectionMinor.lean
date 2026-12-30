import Mathlib

theorem Conjectures.LanglandsBridges.DanusEightDirectionMinor : (by
  classical
  exact
    ∀ (k : Type) [Field k] [Infinite k] (h : Fin 8 → ℕ)
      (A : k → Matrix (Fin 8) (Fin 8) k),
      (∀ i j, ∃ p : Polynomial k, ∀ t, A t i j = p.eval t) →
      (∀ t : k, t ≠ 0 → ∀ i j, t^(h j) * A t i j = t^(h i) * A 1 i j) →
      (A 0).det ≠ 0 →
      ∀ t, (A t).det = (A 0).det ∧ Function.Injective (A t).mulVec) := by
  classical
  intro k _ _ h A hp ha hn
  choose p he using hp
  let P : Matrix (Fin 8) (Fin 8) (Polynomial k) := Matrix.of p
  have hd (t : k) : P.det.eval t = (A t).det := by
    change Polynomial.evalRingHom t P.det = _
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    exact (he i j t).symm
  have hc : P.det = Polynomial.C (A 1).det := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ (α := k) |>.diff (Set.finite_singleton 0)).mono
    intro t ht
    have ht0 : t ≠ 0 := ht.2
    change P.det.eval t = _
    rw [hd, Polynomial.eval_C]
    let D := Matrix.diagonal fun i => t^(h i)
    have hD : D.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ht0
    have heq : A t * D = D * A 1 := by
      ext i j
      unfold D
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm, ha t ht0]
    apply mul_right_cancel₀ hD
    rw [← Matrix.det_mul, heq, Matrix.det_mul, mul_comm]
  intro t
  have hdet : (A t).det = (A 0).det := by rw [← hd, ← hd, hc, Polynomial.eval_C, Polynomial.eval_C]
  refine ⟨hdet, ?_⟩
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hdet]
  exact isUnit_iff_ne_zero.mpr hn
