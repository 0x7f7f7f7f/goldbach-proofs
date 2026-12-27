import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity.StandardLevi
/-! EDGE II V1. Smooth normalized Frobenius reciprocity and the embedding
criterion for constituents, with the same right action as in IV C3. -/
theorem Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity :
  (by
  classical
  exact ∀ (A V W : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (P L : Subgroup A) (p : P →* L) (δ : P →* ℂˣ)
    (π : A →* Module.End ℂ V) (σ : L →* Module.End ℂ W)
    (X : Submodule ℂ (A → W)) (ρ : A →* Module.End ℂ X),
    (∀ x, IsOpen {a : A | π a x = x}) →
    (∀ f, f ∈ X ↔ ( (∀ b : P, ∀ g, f (b.val*g) = (δ b : ℂ) • σ (p b) (f g)) ∧
      ∃ K : Subgroup A, IsOpen (K : Set A) ∧ ∀ k ∈ K, ∀ g, f (g*k) = f g)) →
    (∀ a f g, (ρ a f).val g = f.val (g*a)) →
    ∀ T : V →ₗ[ℂ] W,
    ((∀ b : P, ∀ x, T (π b.val x) = (δ b : ℂ) • σ (p b) (T x)) ↔
      (∃! j : V →ₗ[ℂ] X, (∀ a x, j (π a x) = ρ a (j x)) ∧
        (∀ x, (j x).val 1 = T x) ∧
        (Function.Injective j ↔ (∀ x, (∀ a, T (π a x) = 0) → x = 0))))) := by
  intro A V W _ _ _ _ _ _ _ P L p δ π σ X ρ hopen hX hρ T
  have formula (j : V →ₗ[ℂ] X) (hj : ∀ a x, j (π a x) = ρ a (j x))
      (he : ∀ x, (j x).val 1 = T x) (x : V) (g : A) :
      T (π g x) = (j x).val g := by
    rw [← he,hj,hρ,one_mul]
  constructor
  · intro ht
    let j : V →ₗ[ℂ] X :=
      { toFun := fun x => ⟨fun g => T (π g x),by
          apply (hX _).mpr
          let K : Subgroup A :=
            { carrier := {a | π a x = x}
              one_mem' := by simp
              mul_mem' := by
                intro a b ha hb
                change π a x = x at ha
                change π b x = x at hb
                change π (a*b) x = x
                rw [map_mul,mul_apply_eq_comp,hb,ha]
              inv_mem' := by
                intro a ha
                change π a x = x at ha
                change π a⁻¹ x = x
                calc
                  _ = π a⁻¹ (π a x) := congrArg _ ha.symm
                  _ = x := by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl }
          refine ⟨fun b g => ?_,K,hopen x,?_⟩
          · simp only [map_mul,mul_apply_eq_comp,ht]
          · intro k hk g
            change π k x = x at hk
            simp only [map_mul,mul_apply_eq_comp,hk]⟩
        map_add' := by intro x y; apply Subtype.ext; funext g; simp
        map_smul' := by intro c x; apply Subtype.ext; funext g; simp }
    have hj (a : A) (x : V) : j (π a x) = ρ a (j x) := by
      apply Subtype.ext
      funext g
      rw [hρ]
      change T (π g (π a x)) = T (π (g*a) x)
      rw [map_mul,mul_apply_eq_comp]
    have he (x : V) : (j x).val 1 = T x := by simp [j]
    refine ⟨j,⟨hj,he,?_⟩,?_⟩
    · constructor
      · intro hi x hx
        apply hi
        rw [map_zero]
        apply Subtype.ext
        funext g
        exact hx g
      · intro hh
        apply LinearMap.ker_eq_bot.mp
        apply eq_bot_iff.mpr
        intro x hx
        apply hh x
        intro a
        rw [formula j hj he,LinearMap.mem_ker.mp hx]
        rfl
    · rintro l ⟨hl,el,_⟩
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext g
      exact (formula l hl el x g).symm
  · rintro ⟨j,⟨hj,he,_⟩,_⟩ b x
    rw [formula j hj he,← he x]
    simpa only [mul_one] using ((hX _).mp (j x).property).1 b 1

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
variable {A V W : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem normalizedReciprocity (D : LeviDecomposition A) (δ : D.P →* ℂˣ)
    (π : A →* Module.End ℂ V) (σ : D.L →* Module.End ℂ W)
    (hπ : SmoothAdmissibleUnitary π) (T : V →ₗ[ℂ] W) :
    (∀ b : D.P, ∀ x, T (π b.val x) = (δ b : ℂ) • σ (D.proj b) (T x)) ↔
      ∃! j : V →ₗ[ℂ] D.inductionSpace σ δ,
        (∀ a x, j (π a x) = D.normalizedInduction σ δ a (j x)) ∧
        (∀ x, (j x).val 1 = T x) ∧
        (Function.Injective j ↔ ∀ x, (∀ a, T (π a x) = 0) → x = 0) :=
  Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity A V W D.P D.L D.proj δ
    π σ (D.inductionSpace σ δ) (D.normalizedInduction σ δ) hπ.2.1
    (fun _ => Iff.rfl) (fun _ _ _ => rfl) T

end ResearchSupport.Defs.Ramanujan.C3
