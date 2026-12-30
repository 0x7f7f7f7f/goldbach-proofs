import Mathlib

theorem Conjectures.LanglandsBridges.WhittakerTwistedCyclicWitness : (by
  classical
  exact
    ∀ (G N V : Type) [Group G] [Group N] [AddCommGroup V] [Module ℂ V]
      (ι : N →* G) (K : Subgroup G) (θ : N →* ℂˣ) (χ : G →* ℂˣ)
      (ρ : Representation ℂ G V) (L : V →ₗ[ℂ] ℂ) (x : V),
      (∀ n, χ (ι n) = 1) → (∀ n v, L (ρ (ι n) v) = (θ n : ℂ) • L v) →
      L x ≠ 0 →
      let C := Submodule.span ℂ (Set.range (fun g => ρ g x))
      ∀ (m : ℕ) (W : Fin m → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
        (π : ∀ i, Representation ℂ G (W i)) (u : ∀ i, W i)
        (p : (∀ i, W i) →ₗ[ℂ] V),
        LinearMap.range p = C →
        (∀ g y, p (fun i => π i g (y i)) = (χ g : ℂ) • ρ g (p y)) →
        (∀ i, ∀ k ∈ K, π i k (u i) = u i) →
        (∀ i, ∀ f : W i →ₗ[ℂ] ℂ,
          (∀ n y, f (π i (ι n) y) = (θ n : ℂ) • f y) → f (u i) = 0 → f = 0) →
        ∃ i, let y := p (Pi.single i (u i))
             L y ≠ 0 ∧ y ∈ C ∧ ∀ k ∈ K, ρ k y = ((χ k)⁻¹ : ℂˣ).val • y) := by
  classical
  intro G N V _ _ _ _ ι K θ χ ρ L x hc hl hx C m W _ _ π u p hp he hk hf
  have h (i) (g) (y : W i) : p (Pi.single i (π i g y)) = (χ g : ℂ) • ρ g (p (Pi.single i y)) := by
    rw [← he]
    congr 1
    ext j
    by_cases h : j = i
    · subst j;simp
    simp [h]
  obtain ⟨i,hi⟩ : ∃ i, L (p (Pi.single i (u i))) ≠ 0 := by
    by_contra! hh
    obtain ⟨y,hy⟩ := (show x ∈ LinearMap.range p by rw [hp];exact Submodule.subset_span ⟨1,by simp⟩)
    apply hx
    rw [← hy,show y = ∑ i, Pi.single i (y i) by ext j; rw [Finset.sum_apply,Finset.sum_eq_single j];simp;intro i _ hi;simp [Ne.symm hi];simp,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    let f := L.comp (p.comp (LinearMap.single ℂ W i))
    have e := hf i f (by
      intro n z
      change L (p (Pi.single i _)) = _
      rw [h,hc,Units.val_one,one_smul,hl]
      rfl) (hh i)
    exact DFunLike.congr_fun e (y i)
  refine ⟨i,hi,by rw [← hp];exact ⟨_,rfl⟩,?_⟩
  intro k hkk
  have e := h i k (u i)
  rw [hk i k hkk] at e
  exact (show _ from by simpa [← mul_smul] using congrArg (fun v => (χ k : ℂ)⁻¹ • v) e.symm)
