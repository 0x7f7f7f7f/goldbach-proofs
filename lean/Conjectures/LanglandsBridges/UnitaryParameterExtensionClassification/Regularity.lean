import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Parameter

noncomputable section
open scoped Classical
namespace UPEC

theorem ParamAlg.toParam {Γ ι K k : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Field K] [Field k] [CharZero k] [IsAlgClosed k] [Algebra K k] [Algebra.IsAlgebraic K k]
    [TopologicalSpace k] [IsTopologicalRing k] {H : Subgroup Γ} {s : Γ} {τ : H →* H} {u : H}
    {I : ι → Subgroup Γ} {n : ℕ} {r : H →* Mat k n} {P : Γ → Mat k n}
    (hp : ParamAlg r P) (d : IndexData H s τ u) (hr : Red r) (ho : IsOpen (H : Set Γ))
    (hi : Set.Finite {i : ι | ¬ (I i ≤ H)})
    (hc : ∀ i j : Fin n, Continuous (fun h : H => r h i j))
    (hf : ∃ L : Subalgebra K k, FiniteDimensional K L ∧ ∀ (h : H) (i j : Fin n), r h i j ∈ L)
    (hram : Set.Finite {i : ι | ∃ h : H, (h : Γ) ∈ I i ∧ r h ≠ 1}) :
    Param K I r P := by
  have hmul (h : H) (g : Γ) : P ((h : Γ) * g) = r h * P g := by
    rw [hp.mul, hp.res, act, ite_eq_left h.property]
  refine ⟨hr, hp.unit, hp.res, hp.mul, ?_, ?_, ?_⟩
  · intro i j
    refine continuous_iff_continuousAt.mpr fun g => ?_
    let f := fun h : H => (h : Γ) * g
    have he : Topology.IsOpenEmbedding f :=
      (Homeomorph.mulRight g).isOpenEmbedding.comp ho.isOpenEmbedding_subtypeVal
    have hh : Continuous ((fun x : Γ => P x i j) ∘ f) := by
      change Continuous (fun h : H => P ((h : Γ) * g) i j)
      simp only [hmul, Matrix.mul_apply]
      exact continuous_finsetSum _ fun a _ => (hc i a).mul_const (P g a j)
    have ht := (he.continuousAt_iff (g := fun x : Γ => P x i j) (x := (1 : H))).mp
      hh.continuousAt
    simpa only [f, Subgroup.coe_one, one_mul] using ht
  · obtain ⟨L, hL, hmem⟩ := hf
    let S := Set.range (fun z : Fin n × Fin n => P s z.1 z.2)
    let A := Algebra.adjoin K S
    have hA : FiniteDimensional K A := Algebra.finite_adjoin_of_finite_of_isIntegral
      (Set.finite_range _) fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
    let B := L ⊔ A
    have hLB : L ≤ B := le_sup_left
    have hAB : A ≤ B := le_sup_right
    have hs (i j : Fin n) : P s i j ∈ A :=
      Algebra.subset_adjoin (show P s i j ∈ S from ⟨(i, j), rfl⟩)
    refine ⟨B, Subalgebra.finite_sup L A, ?_⟩
    intro g i j
    rcases d.cover g with hg | hg
    · let h : H := ⟨g, hg⟩
      change P (h : Γ) i j ∈ B
      rw [hp.res]
      exact hLB (hmem h i j)
    · let h : H := ⟨g * s⁻¹, hg⟩
      have hg' : g = (h : Γ) * s := (inv_mul_cancel_right g s).symm
      rw [hg', hmul, Matrix.mul_apply]
      exact B.sum_mem fun a _ => B.mul_mem (hLB (hmem h i a)) (hAB (hs a j))
  · apply (hi.union hram).subset
    rintro t ⟨g, hg, hbad⟩
    by_cases hin : I t ≤ H
    · let h : H := ⟨g, hin hg⟩
      refine Or.inr ⟨h, hg, ?_⟩
      rw [← hp.res]
      exact hbad.resolve_left (not_not.mpr (hin hg))
    · exact Or.inl hin

end UPEC
