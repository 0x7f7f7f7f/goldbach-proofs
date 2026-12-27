import Conjectures.GeneralizedRamanujan.MonodromyComparison.MonodromyOrbit

theorem Conjectures.GeneralizedRamanujan.MonodromyComparison :
  (by
  classical
  exact ∀ (W A : Type) [Group W] [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    (J : Subgroup Aˣ) (L : Submodule ℂ A) (ρ : W →* Aˣ) (ν : W →* ℂˣ)
    (F : W), ‖(ν F : ℂ)‖ < 1 →
    let V := {B : A | B ∈ L ∧ ∀ w, (ρ w : A) * B * (↑(ρ w)⁻¹ : A) = (ν w : ℂ) • B}
    let relates := fun N B : A =>
      ∃ g ∈ J, (∀ w, Commute g (ρ w)) ∧ (g : A) * N = B * (g : A)
    let regular := fun N : A =>
      ∃ p : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ,
        MvPolynomial.eval (fun l => l N) p ≠ 0 ∧
        ∀ B ∈ V, MvPolynomial.eval (fun l => l B) p ≠ 0 → relates N B
    (∀ B ∈ V, IsNilpotent B) ∧ ∀ N ∈ V, ∀ M ∈ V, regular N → regular M → relates N M) := by
  intro W A _ _ _ _ J L ρ ν F hF V relates regular
  constructor
  · intro B hB
    exact ResearchSupport.Defs.Ramanujan.monodromyNilpotent (L := L) (ρ := ρ) (ν := ν) F hF ⟨B,hB⟩
  · rintro N hN M hM ⟨p,hp,hx⟩ ⟨q,hq,hy⟩
    exact ResearchSupport.Defs.Ramanujan.simultaneousMonodromy
      (J := J) (L := L) (ρ := ρ) (ν := ν) (N := ⟨N,hN⟩) (M := ⟨M,hM⟩)
      ⟨p,hp,fun b => hx b b.property⟩ ⟨q,hq,fun b => hy b b.property⟩
