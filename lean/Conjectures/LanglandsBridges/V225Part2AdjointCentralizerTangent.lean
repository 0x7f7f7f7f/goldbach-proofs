import Mathlib.Analysis.SpecialFunctions.Exponential

theorem Conjectures.LanglandsBridges.V225Part2AdjointCentralizerTangent : (by
  classical
  exact
    ∀ (B W : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [Group W]
      (D : Submonoid B) (L : Submodule ℂ B) (δ : W →* Bˣ),
      let fix := fun (ρ : W →* Bˣ) (x : B) => ∀ w, Commute (ρ w).val x
      (∀ x ∈ L, ∀ t : ℂ, NormedSpace.exp (t • x) ∈ D) →
      Set.Finite {g : B | g ∈ D ∧ fix δ g} →
      (∀ x ∈ L, fix δ x → x = 0) ∧
      ∀ (σ : W →* Bˣ) (E : L ≃ₗ[ℂ] L),
        (∀ w (x y : L), (σ w).val * x.val = y.val * (σ w).val →
          (δ w).val * (E x).val = (E y).val * (δ w).val) →
        ∀ (r : ℕ) (ι : (Fin r → ℂ) →ₗ[ℂ] L), Function.Injective ι →
          (∀ a, fix σ (ι a).val) → r = 0) := by
  classical
  intro B W _ _ _ _ D L δ fix hex hf
  have hz : ∀ x ∈ L, fix δ x → x = 0 := by
    intro x hx h
    let F : ℂ → B := fun t => NormedSpace.exp (t • x)
    have hd : HasDerivAt F x 0 := by
      simpa [F] using hasDerivAt_exp_smul_const x (0 : ℂ)
    let S := {g : B | g ∈ D ∧ fix δ g} \ {F 0}
    have hs : S.Finite := hf.subset (fun _ hg => hg.1)
    have hu : Sᶜ ∈ nhds (F 0) :=
      hs.isClosed.isOpen_compl.mem_nhds (fun hm => hm.2 rfl)
    have he : Filter.EventuallyEq (nhds (0 : ℂ)) F (fun _ => F 0) := by
      filter_upwards [hd.continuousAt.preimage_mem_nhds hu] with t ht
      change F t = F 0
      by_contra hn
      exact ht ⟨⟨hex x hx t, fun w => ((h w).smul_right t).exp_right⟩, hn⟩
    exact hd.unique ((hasDerivAt_const (0 : ℂ) (F 0)).congr_of_eventuallyEq he)
  refine ⟨hz, ?_⟩
  intro σ E hE r ι hi hfix
  have h0 (a : Fin r → ℂ) : a = 0 := by
    apply hi
    rw [map_zero]
    apply E.injective
    rw [map_zero]
    apply Subtype.ext
    exact hz _ (E (ι a)).property (fun w => hE w _ _ (hfix a w))
  cases r with
  | zero => rfl
  | succ n =>
    have h := congrFun (h0 (fun _ => 1)) (0 : Fin (n+1))
    exact (one_ne_zero h).elim
