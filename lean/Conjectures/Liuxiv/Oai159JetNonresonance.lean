import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas

theorem Conjectures.Liuxiv.Oai159JetNonresonance : (∀ (K U V : Type) [Field K] [IsAlgClosed K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : U ≃ₗ[K] U) (B : V ≃ₗ[K] V),
  let F := fun X : U →ₗ[K] V => B.toLinearMap.comp (X.comp A.symm.toLinearMap)
  Disjoint (spectrum K A.toLinearMap) (spectrum K B.toLinearMap) ↔
    ∀ W : Submodule K (U →ₗ[K] V),
      (∀ X ∈ W, F X ∈ W) →
      ∀ C ∈ W, ∃! X : U →ₗ[K] V, X ∈ W ∧ F X - X = C) := by
  classical
  intro K U V _ _ _ _ _ _ _ _ A B F
  have hF (X : U →ₗ[K] V) (x : U) : F X x = B (X (A.symm x)) := rfl
  constructor
  · intro hdis W hW C hC
    have hzero (X : U →ₗ[K] V) (hX : F X = X) : X = 0 := by
      have hc : B.toLinearMap.comp X = X.comp A.toLinearMap := by
        ext x
        have hx := LinearMap.congr_fun hX (A x)
        rw [hF, A.symm_apply_apply] at hx
        exact hx
      rw [← LinearMap.ker_eq_top, ← top_le_iff,
        ← Module.End.iSup_maxGenEigenspace_eq_top A.toLinearMap]
      apply iSup_le
      intro μ
      by_cases ha : Module.End.maxGenEigenspace A.toLinearMap μ = ⊥
      · rw [ha]
        exact bot_le
      have hb : Module.End.maxGenEigenspace B.toLinearMap μ = ⊥ := by
        by_contra hn
        have h₁ : Module.End.HasUnifEigenvalue A.toLinearMap μ ⊤ := ha
        have h₂ : Module.End.HasUnifEigenvalue B.toLinearMap μ ⊤ := hn
        have ha₁ : Module.End.HasEigenvalue A.toLinearMap μ := h₁.lt zero_lt_one
        have hb₁ : Module.End.HasEigenvalue B.toLinearMap μ := h₂.lt zero_lt_one
        exact Set.disjoint_left.mp hdis ha₁.mem_spectrum hb₁.mem_spectrum
      intro x hx
      have hy : X x ∈ Module.End.maxGenEigenspace B.toLinearMap μ :=
        Module.End.mapsTo_genEigenspace_of_comp X hc μ ⊤ hx
      rw [hb, Submodule.mem_bot] at hy
      exact hy
    let T : Module.End K (U →ₗ[K] V) :=
      { toFun := fun X => F X - X
        map_add' := by
          intro X Y
          ext x
          change F (X + Y) x - (X x + Y x) = (F X x - X x) + (F Y x - Y x)
          rw [hF, hF, hF, LinearMap.add_apply, map_add, add_sub_add_comm]
        map_smul' := by
          intro a X
          ext x
          change F (a • X) x - a • X x = a • (F X x - X x)
          rw [hF, hF, LinearMap.smul_apply, map_smul, smul_sub] }
    have hin : Function.Injective T := by
      intro X Y h
      apply sub_eq_zero.mp
      apply hzero
      apply sub_eq_zero.mp
      change T (X - Y) = 0
      rw [map_sub, h, sub_self]
    have ht : ∀ X ∈ W, T X ∈ W := fun X hx => W.sub_mem (hW X hx) hx
    have hr : Function.Injective (T.restrict ht) := by
      intro X Y h
      exact Subtype.ext (hin (congrArg (fun Z : W => (Z : U →ₗ[K] V)) h))
    obtain ⟨X, hX⟩ := LinearMap.surjective_of_injective hr ⟨C,hC⟩
    have hx : T X = C := congrArg (fun Z : W => (Z : U →ₗ[K] V)) hX
    refine ⟨X, ⟨X.property, hx⟩, ?_⟩
    intro Y hY
    exact hin (hY.2.trans hx.symm)
  · intro h
    apply Set.disjoint_left.mpr
    intro μ ha hb
    have hna := Module.End.HasEigenvalue.of_mem_spectrum ha
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] at hna
    let D : Module.End K U := A.toLinearMap - μ • (1 : Module.End K U)
    have hr : D.range < ⊤ := by
      rw [lt_top_iff_ne_top, Ne, LinearMap.range_eq_top,
        ← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot]
      exact hna
    obtain ⟨φ, hφ, hk⟩ := D.range.exists_le_ker_of_lt_top hr
    have hφA (x : U) : φ (A x) = μ * φ x := by
      have hz : φ (D x) = 0 := hk ⟨x, rfl⟩
      change φ (A x - μ • x) = 0 at hz
      rw [map_sub, map_smul, smul_eq_mul] at hz
      exact sub_eq_zero.mp hz
    obtain ⟨v, hv⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hb).exists_hasEigenvector
    have hB : B v = μ • v := hv.apply_eq_smul
    let X : U →ₗ[K] V := φ.smulRight v
    have hx : F X = X := by
      ext x
      rw [hF]
      change B (φ (A.symm x) • v) = φ x • v
      have hx' := hφA (A.symm x)
      rw [A.apply_symm_apply] at hx'
      rw [map_smul, hB, smul_smul, mul_comm, ← hx']
    have hu := h ⊤ (fun _ _ => by simp) 0 (Submodule.zero_mem _)
    have h0 : X = 0 :=
      hu.unique ⟨by simp, sub_eq_zero.mpr hx⟩
        ⟨by simp, by ext x; rw [LinearMap.sub_apply, hF]; simp⟩
    apply hφ
    ext x
    have hzero : φ x • v = 0 := LinearMap.congr_fun h0 x
    exact (smul_eq_zero.mp hzero).resolve_right hv.2
