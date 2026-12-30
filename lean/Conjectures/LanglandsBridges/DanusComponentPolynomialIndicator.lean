import Mathlib

set_option maxHeartbeats 1000000 in

theorem Conjectures.LanglandsBridges.DanusComponentPolynomialIndicator : (by
  classical
  exact
    ∀ (k I G : Type) [Field k] [CharZero k] [Group G] [Fintype G]
      [MulAction G (I → k)] (s : Finset (I → k)) (U : Set (I → k)),
      (∀ g : G, ∀ x, x ∈ s → g • x ∈ s) →
      (∀ g : G, ∀ x, (g • x ∈ U ↔ x ∈ U)) →
      (∀ (g : G) (i : I), ∃ p : MvPolynomial I k, ∀ x, MvPolynomial.eval x p = (g • x) i) →
      ∃ p : MvPolynomial I k,
        (∀ x ∈ s, MvPolynomial.eval x p = if x ∈ U then 1 else 0) ∧
        ∀ (g : G) x, MvPolynomial.eval (g • x) p = MvPolynomial.eval x p) := by
  classical
  intro k I G _ _ _ _ _ s U stable inv polys
  choose P hP using polys
  have ex (g : G) (a b : I → k) : ∃ p : MvPolynomial I k, ∀ x,
      MvPolynomial.eval x p = if h : a = b then 1 else
        ((g • x) (Function.ne_iff.mp h).choose - b (Function.ne_iff.mp h).choose) /
        (a (Function.ne_iff.mp h).choose - b (Function.ne_iff.mp h).choose) := by
    by_cases h : a = b
    · exact ⟨1,by simp [h]⟩
    let i := (Function.ne_iff.mp h).choose
    refine ⟨(P g i - MvPolynomial.C (b i))*MvPolynomial.C ((a i-b i)⁻¹),?_⟩
    intro x
    simp [h,hP,div_eq_mul_inv,i]
  choose Q hQ using ex
  let f (g : G) := ∑ a ∈ s, if a ∈ U then ∏ b ∈ s, Q g a b else 0
  have val (g : G) (x : I → k) (hx : x ∈ s) :
      MvPolynomial.eval x (f g) = if x ∈ U then 1 else 0 := by
    have m := stable g x hx
    unfold f
    rw [map_sum,Finset.sum_eq_single_of_mem (g • x) m]
    · rw [←inv g x]
      split
      · rw [map_prod]
        apply Finset.prod_eq_one
        intro b _
        rw [hQ]
        split
        · rfl
        rename_i h
        exact div_self (sub_ne_zero.mpr (Function.ne_iff.mp h).choose_spec)
      exact map_zero _
    intro a _ ha
    split
    · rw [map_prod]
      apply Finset.prod_eq_zero m
      rw [hQ,dite_eq_right ha,sub_self,zero_div]
    exact map_zero _
  refine ⟨∏ g : G, f g,?_,?_⟩
  · intro x hx
    rw [map_prod]
    by_cases t : x ∈ U
    · simp [val _ x hx,t]
    exact (Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by simp [val _ x hx,t])).trans (ite_eq_right t).symm
  intro g x
  rw [map_prod,map_prod]
  apply Fintype.prod_equiv (Equiv.mulRight g)
  intro y
  change MvPolynomial.eval (g • x) (f y) = MvPolynomial.eval x (f (y*g))
  unfold f
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  split
  · simp only [map_prod,hQ,mul_smul]
  rfl
