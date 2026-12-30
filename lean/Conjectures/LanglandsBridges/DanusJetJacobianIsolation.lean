import Mathlib
open Finset MvPolynomial
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusJetJacobianIsolation : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] [LinearOrder I]
      (f : I → MvPolynomial I k),
      (∀ i, MvPolynomial.eval 0 (f i) = 0) →
      (∀ i, MvPolynomial.eval 0 (MvPolynomial.pderiv i (f i)) ≠ 0) →
      (∀ i j, i < j → MvPolynomial.eval 0 (MvPolynomial.pderiv j (f i)) = 0) →
      ∃ P : MvPolynomial I k, MvPolynomial.eval 0 P ≠ 0 ∧
        ∀ x : I → k, (∀ i, MvPolynomial.eval x (f i) = 0) →
          MvPolynomial.eval x P ≠ 0 → x = 0) := by
  classical
  intro k I _ _ _ f hz hd ht
  have aux (p : MvPolynomial I k) : ∃ d : I → MvPolynomial I k,
      (∀ x, eval x p = eval 0 p + ∑ i, eval x (d i) * x i) ∧
      (∀ j, eval 0 (d j) = eval 0 (pderiv j p)) := by
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨0,by simp, by simp⟩
    | add p q hp hq =>
      obtain ⟨d,e,g⟩ := hp
      obtain ⟨c,h,l⟩ := hq
      refine ⟨d+c, ?_, by intro j; simp only [Pi.add_apply,map_add,g,l]⟩
      intro x
      simp only [map_add, Pi.add_apply, add_mul, sum_add_distrib]
      rw [e x,h x]
      ring
    | mul_X p n _ =>
      refine ⟨fun i => if i = n then p else 0, ?_, ?_⟩
      · intro x; simp [ite_mul, apply_ite]
      · intro j; by_cases h : j = n
        · subst j; simp [pderiv_mul]
        · simp [h, pderiv_mul, pderiv_X, Pi.single_eq_of_ne (Ne.symm h)]
  choose d he hl using fun i => aux (f i)
  let M : Matrix I I (MvPolynomial I k) := Matrix.of d
  refine ⟨M.det, ?_, ?_⟩
  · rw [RingHom.map_det, Matrix.det_of_isLowerTriangular]
    · apply prod_ne_zero_iff.mpr
      intro i _
      change eval 0 (d i i) ≠ 0
      rw [hl]; exact hd i
    · intro i j h
      change eval 0 (d i j) = 0
      rw [hl]
      exact ht i j h
  · intro x hx hP
    rw [RingHom.map_det] at hP
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hP))
    rw [Matrix.mulVec_zero]
    funext i
    change (∑ j, eval x (d i j) * x j) = 0
    simpa only [hz,hx,zero_add] using (he i x).symm
