import Mathlib
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD

-- The translated derivative argument is adapted from the verified
-- Conjectures.GeneralizedRamanujan.TangentRootContainment.
open MvPolynomial in
private theorem ctLands (A : Type) [Ring A] [Algebra ℂ A] (D : A) (R : ℂ → A)
    (h0 : R 0 = 1)
    (hd : ∀ (l : A →ₗ[ℂ] ℂ) (z : ℂ), HasDerivAt (fun t => l (R t)) (l (R z * D)) z) :
    let P := MvPolynomial (A →ₗ[ℂ] ℂ) ℂ
    let ev := fun (p : P) (a : A) => MvPolynomial.eval (fun l => l a) p
    ∀ G : Set A, 1 ∈ G → (∀ x ∈ G, ∀ y ∈ G, x*y ∈ G) →
    (∀ p : P, (∀ a ∈ G, ev p a = 0) → HasDerivAt (fun t : ℂ => ev p (1 + t • D)) 0 0) →
    ∀ p : P, (∀ a ∈ G, ev p a = 0) → ∀ t, ev p (R t) = 0 := by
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
  intro p h t
  let F := fun z => ev p (R z)
  have df : Differentiable ℂ F := by
    obtain ⟨q,_,hq⟩ := diff p h
    exact fun z => (hq z).differentiableAt
  have der (n : ℕ) : ∃ q : P, (∀ a ∈ G, ev q a = 0) ∧
      iteratedDeriv n F = fun z => ev q (R z) := by
    induction n with
    | zero => exact ⟨p,h,by rw [iteratedDeriv_zero]⟩
    | succ n ih =>
      obtain ⟨q,hq,eq⟩ := ih
      obtain ⟨u,hu,du⟩ := diff q hq
      refine ⟨u,hu,?_⟩
      rw [iteratedDeriv_succ,eq]
      exact funext fun z => (du z).deriv
  have hz (n : ℕ) : iteratedDeriv n F 0 = 0 := by
    obtain ⟨q,hq,eq⟩ := der n
    rw [eq]
    exact hq _ (by rwa [h0])
  change F t = 0
  rw [← Complex.taylorSeries_eq_of_entire df 0 t]
  simp [hz]



open scoped Matrix.Norms.Operator in
private theorem ctExp (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (X : Module.End ℂ V) :
    ∃ E : ℂ → (Module.End ℂ V)ˣ, E 0 = 1 ∧ (∀ z w, E (z+w) = E z * E w) ∧
      (∀ (l : Module.End ℂ V →ₗ[ℂ] ℂ) (z : ℂ),
        HasDerivAt (fun t => l (E t).val) (l ((E z).val * X)) z) ∧
      ∀ g : (Module.End ℂ V)ˣ, Commute g.val X → ∀ z, Commute g (E z) := by
  classical
  let φ := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)
  let Y := φ X
  let E : ℂ → (Module.End ℂ V)ˣ := fun z =>
    ((NormedSpace.isUnit_exp (z • Y)).map φ.symm).unit
  have e (z : ℂ) : (E z).val = φ.symm (NormedSpace.exp (z • Y)) := rfl
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · apply Units.ext
    rw [e, zero_smul, NormedSpace.exp_zero, map_one, Units.val_one]
  · intro z w
    apply Units.ext
    rw [Units.val_mul, e, e, e, add_smul, ← map_mul]
    exact congrArg φ.symm (NormedSpace.exp_add_of_commute (((Commute.refl Y).smul_left z).smul_right w))
  · intro l z
    let L := (l.comp φ.symm.toLinearMap).toContinuousLinearMap
    have h := L.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const Y z)
    change HasDerivAt (fun t => l (φ.symm (NormedSpace.exp (t • Y))))
      (l (φ.symm (NormedSpace.exp (z • Y) * Y))) z at h
    rw [map_mul, show φ.symm Y = X from φ.symm_apply_apply X] at h
    exact h
  · intro g hg z
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, e]
    apply φ.injective
    rw [map_mul, map_mul, φ.apply_symm_apply]
    exact ((hg.map φ).smul_right z).exp_right

theorem Conjectures.GeneralizedRamanujan.CentralizingTangentCurve : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (J : Subgroup (Module.End ℂ V)ˣ) (X : Module.End ℂ V), ResearchSupport.Defs.Ramanujan.Integration.RelativelyClosed J → ResearchSupport.Defs.Ramanujan.Integration.Tangent J X → ∃ E : ℂ → J, E 0 = 1 ∧ (∀ z w, E (z+w) = E z * E w) ∧ (∀ (l : Module.End ℂ V →ₗ[ℂ] ℂ) (z : ℂ), HasDerivAt (fun t => l (E t).val.val) (l ((E z).val.val * X)) z) ∧ ∀ g : (Module.End ℂ V)ˣ, Commute g.val X → ∀ z, Commute g (E z).val) := by
  classical
  intro V _ _ _ J X hc ht
  obtain ⟨E,h0,hm,hd,hg⟩ := ctExp V X
  have he (t : ℂ) : E t ∈ J := by
    let G := {a : Module.End ℂ V | ∃ u ∈ J, u.val = a}
    have ho : 1 ∈ G := ⟨1,J.one_mem,rfl⟩
    have mul : ∀ a ∈ G, ∀ b ∈ G, a*b ∈ G := by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
      exact ⟨u*v,J.mul_mem hu hv,rfl⟩
    apply hc
    intro p hp
    refine ctLands _ X (fun z => (E z).val) (by rw [h0];rfl) hd G ho mul ?_ p ?_ t
    · exact fun q hq => ht q (fun u hu => hq _ ⟨u,hu,rfl⟩)
    · rintro _ ⟨u,hu,rfl⟩
      exact hp u hu
  exact ⟨fun t => ⟨E t,he t⟩,Subtype.ext h0,fun z w => Subtype.ext (hm z w),hd,hg⟩
