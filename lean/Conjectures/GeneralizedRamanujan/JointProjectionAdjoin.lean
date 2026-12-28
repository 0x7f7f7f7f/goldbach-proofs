import Mathlib
import Conjectures.GeneralizedRamanujan.FullBundleProjection.JointProjection

theorem Conjectures.GeneralizedRamanujan.JointProjectionAdjoin : (by
  classical
  exact ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (I : Type) (T : I → Module.End ℂ U), (∀ i j, Commute (T i) (T j)) →
    ∀ (χ : I → ℂ) (P : Module.End ℂ U), ResearchSupport.Defs.Ramanujan.C3.JointProjection T χ P →
    P ∈ Algebra.adjoin ℂ (Set.range T)) := by
  open ResearchSupport.Defs.Ramanujan.C3 in
    classical
    intro U _ _ _ I T hc χ P hp
    let A := Algebra.adjoin ℂ (Set.range T)
    let t : I → A := fun i => ⟨T i, Algebra.subset_adjoin ⟨i,rfl⟩⟩
    let L : I → Module.End ℂ A := fun i => Algebra.lmul ℂ A (t i)
    have hL (i j : I) : Commute (L i) (L j) := by
      have h : t i * t j = t j * t i := Subtype.ext (hc i j).eq
      change Algebra.lmul ℂ A (t i) * Algebra.lmul ℂ A (t j) =
        Algebra.lmul ℂ A (t j) * Algebra.lmul ℂ A (t i)
      rw [← map_mul, h, map_mul]
    obtain ⟨Q,hq,_⟩ := jointProject L hL χ
    have hs := jointSpan L hL
    have heq : (Q 1).val = P := by
      apply LinearMap.ext
      intro x
      let e : A →ₗ[ℂ] U := {
        toFun := fun a => a.val x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      have stable (b : I → ℂ) (a : A) (ha : JointVector L b a) : JointVector T b (e a) := by
        intro i
        obtain ⟨k,hk⟩ := ha i
        have step (u : A) : e ((L i - b i • 1) u) = (T i - b i • 1) (e u) := by
          rw [LinearMap.sub_apply, map_sub, LinearMap.smul_apply, map_smul,
            LinearMap.sub_apply, LinearMap.smul_apply]
          rfl
        have poweq (n : ℕ) : e (((L i - b i • 1)^n) a) = ((T i - b i • 1)^n) (e a) := by
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ', pow_succ' (T i - b i • 1), Module.End.mul_apply,
              step, ih, Module.End.mul_apply]
        exact ⟨k,by rw [← poweq, hk, map_zero]⟩
      have intertwine (a : A) : e (Q a) = P (e a) := by
        have ha : a ∈ Submodule.span ℂ {u | ∃ b, JointVector L b u} :=
          hs.symm ▸ (Submodule.mem_top : a ∈ (⊤ : Submodule ℂ A))
        induction ha using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨b,hb⟩ := hu
          by_cases h : b = χ
          · subst b
            rw [hq.2.1 _ hb,hp.2.1 _ (stable χ _ hb)]
          · rw [hq.2.2 _ h _ hb,hp.2.2 _ h _ (stable b _ hb),map_zero]
        | zero => simp
        | add u v _ _ hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]
        | smul a u _ hu => rw [map_smul,map_smul,map_smul,map_smul,hu]
      exact intertwine 1
    exact heq ▸ (Q 1).property
