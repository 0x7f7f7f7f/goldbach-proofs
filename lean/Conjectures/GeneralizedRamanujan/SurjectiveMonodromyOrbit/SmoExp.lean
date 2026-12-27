import Mathlib

-- Differentiation argument adapted from TangentRootContainment (EDGE-Public IV C3).
open MvPolynomial in
set_option maxHeartbeats 400000 in
private theorem curveZero (A : Type) [Ring A] [Algebra ℂ A] (D : A) (R : ℂ → A)
    (h0 : R 0 = 1)
    (hd : ∀ (l : A →ₗ[ℂ] ℂ) (z : ℂ), HasDerivAt (fun t => l (R t)) (l (R z * D)) z) :
    let P := MvPolynomial (A →ₗ[ℂ] ℂ) ℂ; let ev := fun (p : P) (a : A) => MvPolynomial.eval (fun l => l a) p; ∀ G : Set A, 1 ∈ G → (∀ x ∈ G, ∀ y ∈ G, x*y ∈ G) → (∀ p : P, (∀ a ∈ G, ev p a = 0) → HasDerivAt (fun t : ℂ => ev p (1 + t • D)) 0 0) → ∀ p : P, (∀ a ∈ G, ev p a = 0) → ∀ t, ev p (R t) = 0 := by
  classical
  intro P ev G h1 hm ht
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
    · exact fun l => hd l s
  have hz (n : ℕ) (p : P) (h : ∀ a ∈ G, ev p a = 0) :
      iteratedDeriv n (fun u => ev p (R u)) 0 = 0 := by
    induction n generalizing p with
    | zero => rw [iteratedDeriv_zero]; change ev p (R 0) = 0; rw [h0]; exact h 1 h1
    | succ n ih =>
      obtain ⟨q,hq,he⟩ := diff p h
      have eq : deriv (fun u => ev p (R u)) = fun u => ev q (R u) :=
        funext fun u => (he u).deriv
      rw [iteratedDeriv_succ', eq]
      exact ih q hq
  intro p h t
  obtain ⟨q,_,he⟩ := diff p h
  have hf : Differentiable ℂ (fun u => ev p (R u)) := fun u => (he u).differentiableAt
  have H := Complex.taylorSeries_eq_of_entire hf 0 t
  simpa only [hz _ p h,smul_zero,tsum_zero] using H.symm

open NormedSpace

set_option maxHeartbeats 400000 in
theorem smoExp {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [Module.Finite ℂ A]
    (J : Subgroup Aˣ) (X : A) :
    let ev := fun (p : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ) (a : A) => MvPolynomial.eval (fun l => l a) p
    (∀ u : Aˣ, (∀ p, (∀ v ∈ J, ev p v.val = 0) → ev p u.val = 0) → u ∈ J) →
    (∀ p, (∀ v ∈ J, ev p v.val = 0) → HasDerivAt (fun t : ℂ => ev p (1 + t • X)) 0 0) →
    ∃ u ∈ J, u.val = exp X ∧ (u⁻¹).val = exp (-X) ∧ ∀ g : Aˣ, Commute g.val X → Commute u g := by
  classical
  intro ev hc hd
  letI : CompleteSpace A := FiniteDimensional.complete ℂ A
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let R := fun z : ℂ => exp (z • X)
  have h0 : R 0 = 1 := by simp [R]
  have hD (l : A →ₗ[ℂ] ℂ) (z : ℂ) :
      HasDerivAt (fun t => l (R t)) (l (R z * X)) z := by
    exact l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const X z)
  let u : Aˣ := ⟨exp X,exp (-X),by
    rw [← exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel, exp_zero],by
    rw [← exp_add_of_commute (Commute.refl X).neg_left, neg_add_cancel, exp_zero]⟩
  refine ⟨u,?_,rfl,rfl,?_⟩
  · let U := {x : A | ∃ v ∈ J, v.val = x}
    have ho : 1 ∈ U := ⟨1,J.one_mem,rfl⟩
    have hm : ∀ a ∈ U, ∀ b ∈ U, a*b ∈ U := by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact ⟨a*b,J.mul_mem ha hb,rfl⟩
    apply hc
    intro p hp
    rw [show u.val = R 1 by change exp X = exp ((1 : ℂ) • X); rw [one_smul]]
    refine curveZero A X R h0 hD U ho hm
      (fun q hq => hd q (fun v h => hq _ ⟨v,h,rfl⟩)) p ?_ 1
    rintro _ ⟨v,hv,rfl⟩
    exact hp v hv
  · intro g hg
    exact Units.ext hg.exp_right.symm
