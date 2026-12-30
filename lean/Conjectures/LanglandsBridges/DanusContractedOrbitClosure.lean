import Mathlib

theorem Conjectures.LanglandsBridges.DanusContractedOrbitClosure : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Infinite k] (w : I → ℕ) (O : Set (I → k))
      (P : Set (MvPolynomial I k)),
      (∀ i, 0 < w i) → (0 : I → k) ∈ O →
      (∀ (t : k), t ≠ 0 → ∀ x, (x ∈ O ↔ (fun i => t^(w i) * x i) ∈ O)) →
      let V := fun Q : Set (MvPolynomial I k) => {x : I → k | ∀ p ∈ Q, MvPolynomial.eval x p = 0}
      let J := {p : MvPolynomial I k | ∀ x ∈ O, MvPolynomial.eval x p = 0}
      V J \ O = V P → O = V J) := by
  intro k I _ _ w O P hw zero stable V J eq
  have stretch (x : I → k) (p : MvPolynomial I k) :
      ∃ q : Polynomial k, ∀ t : k, q.eval t = MvPolynomial.eval (fun i => t^(w i) * x i) p := by
    let f := MvPolynomial.eval₂Hom (Polynomial.C : k →+* Polynomial k)
      (fun i => Polynomial.X ^ w i * Polynomial.C (x i))
    refine ⟨f p, fun t => ?_⟩
    have h : (Polynomial.evalRingHom t).comp f =
        MvPolynomial.eval (fun i => t^(w i) * x i) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [f]
      · intro i; simp [f]; exact mul_comm _ _
    exact DFunLike.congr_fun h p
  apply Set.Subset.antisymm
  · exact fun x hx p hp => hp x hx
  intro x hx
  by_contra no
  have all (t : k) (ht : t ≠ 0) : (fun i => t^(w i) * x i) ∈ V P := by
    rw [← eq]
    refine ⟨?_, fun h => no ((stable t ht x).mpr h)⟩
    intro p hp
    let f := MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* MvPolynomial I k)
      (fun i => MvPolynomial.C (t^(w i)) * MvPolynomial.X i)
    have ev (y : I → k) : MvPolynomial.eval y (f p) =
        MvPolynomial.eval (fun i => t^(w i) * y i) p := by
      have h : (MvPolynomial.eval y).comp f = MvPolynomial.eval (fun i => t^(w i) * y i) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [f]
        · intro i; simp [f]
      exact DFunLike.congr_fun h p
    rw [← ev]
    apply hx
    intro y hy
    rw [ev]
    exact hp _ ((stable t ht y).mp hy)
  have bad : (0 : I → k) ∈ V P := by
    intro p hp
    obtain ⟨q,hq⟩ := stretch x p
    have h : q = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : k))).mono
      intro t ht
      simp only [Set.mem_ofPred_eq, hq, Polynomial.eval_zero]
      exact all t ht.2 p hp
    simpa [h,zero_pow (hw _).ne', Pi.zero_def] using (hq 0).symm
  rw [← eq] at bad
  exact bad.2 zero
