import Mathlib

theorem Conjectures.GeneralizedRamanujan.TranslatedPolynomialDerivative : (by
  classical
  exact ∀ (A : Type) [Ring A] [Algebra ℂ A] (D : A) (R : ℂ → A), R 0 = 1 → (∀ l : A →ₗ[ℂ] ℂ, HasDerivAt (fun t => l (R t)) (l D) 0) → let P := MvPolynomial (A →ₗ[ℂ] ℂ) ℂ; let ev := fun (p : P) (a : A) => MvPolynomial.eval (fun l => l a) p; ∀ p : P, ∃ q : P, ∀ a : A, HasDerivAt (fun t : ℂ => ev p (a * R t)) (ev q a) 0 ∧ HasDerivAt (fun t : ℂ => ev p (a * (1 + t • D))) (ev q a) 0) := by
  -- String calculations for volume II V5, line 106.
  -- https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L336
  intro A _ _ D R hR hd P ev p
  have var (l : A →ₗ[ℂ] ℂ) (a : A) :
      HasDerivAt (fun t => l (a * R t)) (l (a * D)) 0 ∧
      HasDerivAt (fun t : ℂ => l (a * (1 + t • D))) (l (a * D)) 0 := by
    refine ⟨hd (l.comp (LinearMap.mul ℂ A a)), ?_⟩
    simpa [mul_add, mul_smul_comm, smul_eq_mul] using
      (((hasDerivAt_id' (0 : ℂ)).mul_const (l (a * D))).const_add (l a))
  change MvPolynomial (A →ₗ[ℂ] ℂ) ℂ at p
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun a => ?_⟩
    simp [ev, hasDerivAt_const]
  | add p r hp hr =>
    obtain ⟨q,hq⟩ := hp
    obtain ⟨s,hs⟩ := hr
    refine ⟨q+s,fun a => ?_⟩
    simpa only [ev,map_add] using And.intro ((hq a).1.fun_add (hs a).1) ((hq a).2.fun_add (hs a).2)
  | mul_X p l hp =>
    obtain ⟨q,hq⟩ := hp
    let d := l.comp (LinearMap.mulRight ℂ D)
    refine ⟨q * MvPolynomial.X l + p * MvPolynomial.X d,fun a => ?_⟩
    simpa [ev, d, hR] using And.intro ((hq a).1.fun_mul (var l a).1) ((hq a).2.fun_mul (var l a).2)
