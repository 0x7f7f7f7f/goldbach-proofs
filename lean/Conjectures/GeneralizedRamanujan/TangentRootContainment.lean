import Mathlib

/- EDGE-Public (9eae387a), function-field Ramanujan, book 4 C3, line 336,
   book 2 V5 line 106. Left translation preserves the vanishing ideal.
   Its tangent operation differentiates the restriction to the root curve. -/
open MvPolynomial in
set_option maxHeartbeats 2500000 in

theorem Conjectures.GeneralizedRamanujan.TangentRootContainment : (by
  classical
  exact ∀ (A : Type) [Ring A] [Algebra ℂ A] (D : A) (R : ℂ → A), R 0 = 1 → (∀ l : A →ₗ[ℂ] ℂ, HasDerivAt (fun t => l (R t)) (l D) 0) → (∀ s t, R (s+t) = R s * R t) → (∀ l : A →ₗ[ℂ] ℂ, ∃ p : Polynomial ℂ, ∀ t, l (R t) = p.eval t) → let P := MvPolynomial (A →ₗ[ℂ] ℂ) ℂ; let ev := fun (p : P) (a : A) => MvPolynomial.eval (fun l => l a) p; ∀ G : Set A, 1 ∈ G → (∀ x ∈ G, ∀ y ∈ G, x*y ∈ G) → (∀ p : P, (∀ a ∈ G, ev p a = 0) → HasDerivAt (fun t : ℂ => ev p (1 + t • D)) 0 0) → ∀ p : P, (∀ a ∈ G, ev p a = 0) → ∀ t, ev p (R t) = 0) := by
  classical
  intro A _ _ D R h0 hd hadd hp P ev G h1 hm ht
  have op (p : P) : ∃ q : P, ∀ (f : ℂ → A) (a : A) (s : ℂ), f s = a →
      (∀ l : A →ₗ[ℂ] ℂ, HasDerivAt (fun u => l (f u)) (l (a*D)) s) →
      HasDerivAt (fun u => ev p (f u)) (ev q a) s := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨0, fun f a s _ _ => ?_⟩
      simpa [ev] using hasDerivAt_const (𝕜 := ℂ) s c
    | add p q i j =>
      obtain ⟨p',i⟩ := i
      obtain ⟨q',j⟩ := j
      refine ⟨p'+q', fun f a s e h => ?_⟩
      simpa [ev] using! (i f a s e h).add (j f a s e h)
    | mul_X p l i =>
      obtain ⟨p',i⟩ := i
      refine ⟨p' * X l + p * X (l.comp (LinearMap.mulRight ℂ D)), fun f a s e h => ?_⟩
      simpa [ev,e] using! (i f a s e h).mul (h l)
  have diff (p : P) (h : ∀ a ∈ G, ev p a = 0) :
      ∃ q : P, (∀ a ∈ G, ev q a = 0) ∧ ∀ s, HasDerivAt (fun u => ev p (R u)) (ev q (R s)) s := by
    obtain ⟨q,hq⟩ := op p
    refine ⟨q, ?_, fun s => hq R (R s) s rfl ?_⟩
    · intro a ha
      let k := fun l : A →ₗ[ℂ] ℂ => l.comp (LinearMap.mulLeft ℂ a)
      have he (x : A) : ev (rename k p) x = ev p (a*x) := by
        dsimp [ev]
        rw [eval_rename]
        rfl
      have hh := ht (rename k p) (fun x hx => (he x).trans (h _ (hm _ ha x hx)))
      simp_rw [he] at hh
      refine (hq (fun u => a*(1 + u • D)) a 0 (by simp) ?_).unique hh
      intro l
      simpa [mul_add, mul_smul_comm, smul_eq_mul] using
        (((hasDerivAt_id' (𝕜 := ℂ) 0).mul_const (l (a*D))).const_add (l a))
    · intro l
      have hh := hd (l.comp (LinearMap.mulLeft ℂ (R s)))
      have h : HasDerivAt (fun u => l (R (s+u))) (l (R s*D)) (s-s) := by
        simpa [hadd] using hh
      simpa [Function.comp_def] using h.comp (h := fun u => u-s) s ((hasDerivAt_id' s).sub_const s)
  have poly (p : P) : ∃ r : Polynomial ℂ, ∀ u, ev p (R u) = r.eval u := by
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨Polynomial.C c, by simp [ev]⟩
    | add p q i j =>
      obtain ⟨r,i⟩ := i
      obtain ⟨s,j⟩ := j
      exact ⟨r+s, fun u => by simp [ev, ← i, ← j]⟩
    | mul_X p l i =>
      obtain ⟨r,i⟩ := i
      obtain ⟨s,j⟩ := hp l
      exact ⟨r*s, fun u => by simp [ev, ← i, ← j]⟩
  have core (r : Polynomial ℂ) : ∀ p : P, (∀ a ∈ G, ev p a = 0) →
      (∀ u, ev p (R u) = r.eval u) → r = 0 := by
    induction r using WellFounded.induction (measure Polynomial.natDegree).wf with
    | h r ih =>
      intro p h e
      have he : r.eval 0 = 0 := by rw [← e, h0, h 1 h1]
      by_cases hdeg : r.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.coeff_zero_eq_eval_zero, he, map_zero]
      obtain ⟨q,hh,hq⟩ := diff p h
      have hz : Polynomial.derivative r = 0 := by
        refine ih _ (Polynomial.natDegree_derivative_lt hdeg) q hh ?_
        intro u
        specialize hq u
        simp_rw [e] at hq
        exact hq.unique (r.hasDerivAt u)
      rw [Polynomial.eq_C_of_derivative_eq_zero hz, Polynomial.coeff_zero_eq_eval_zero, he, map_zero]
  intro p h t
  obtain ⟨r,e⟩ := poly p
  rw [e,core r p h e, Polynomial.eval_zero]
