import Mathlib

theorem Conjectures.LanglandsBridges.DanusPoleFaceDivisibility : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] [DecidableEq I] (J : Ideal R)
      (S : Finset I) (f : MvPolynomial I R),
      (∀ i ∈ S, MvPolynomial.eval₂ MvPolynomial.C
        (fun j => if j = i then (0 : MvPolynomial I R) else MvPolynomial.X j) f = 0) →
      (∀ d, MvPolynomial.lcoeff R d f ∈ J^2) →
      ∃ g : MvPolynomial I R, f = (∏ i ∈ S, MvPolynomial.X i) * g ∧
        ∀ d, MvPolynomial.lcoeff R d g ∈ J^2) := by
  intro R I _ _ J S
  induction S using Finset.induction_on with
  | empty =>
    intro f _ hc
    exact ⟨f, by simp, hc⟩
  | @insert i S hni ih =>
    intro f hz hc
    let e := fun j => if j = i then (0 : MvPolynomial I R) else MvPolynomial.X j
    have dvd (p : MvPolynomial I R) :
        MvPolynomial.X i ∣ p - MvPolynomial.eval₂ MvPolynomial.C e p := by
      induction p using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq =>
        rw [MvPolynomial.eval₂_add, add_sub_add_comm]
        exact dvd_add hp hq
      | mul_X p j hp =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
        by_cases hj : j = i
        · subst j
          simp [e]
        · rw [show e j = MvPolynomial.X j from if_neg hj, ← sub_mul]
          exact dvd_mul_of_dvd_left hp _
    have h := dvd f
    have h0 : MvPolynomial.eval₂ MvPolynomial.C e f = 0 := hz i (Finset.mem_insert_self _ _)
    rw [h0, sub_zero] at h
    obtain ⟨g, rfl⟩ := h
    have hcg : ∀ d, MvPolynomial.lcoeff R d g ∈ J^2 := by
      intro d
      rw [MvPolynomial.lcoeff_apply, ← MvPolynomial.coeff_X_mul d i g]
      exact hc _
    have hzg : ∀ j ∈ S, MvPolynomial.eval₂ MvPolynomial.C
        (fun l => if l = j then (0 : MvPolynomial I R) else MvPolynomial.X l) g = 0 := by
      intro j hj
      have hij : i ≠ j := by rintro rfl; contradiction
      have h := hz j (Finset.mem_insert_of_mem hj)
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, if_neg hij] at h
      apply (MvPolynomial.X_mul_cancel_left_iff (i := i)).mp
      rw [mul_zero, h]
    obtain ⟨q, hq, hq'⟩ := ih g hzg hcg
    exact ⟨q, by rw [hq, Finset.prod_insert hni, mul_assoc], hq'⟩
