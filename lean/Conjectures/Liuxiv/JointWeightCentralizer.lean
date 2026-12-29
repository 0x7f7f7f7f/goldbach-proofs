import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

theorem Conjectures.Liuxiv.JointWeightCentralizer : (∀ (K V I : Type) [Field K] [IsAlgClosed K] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V] (T : I → Module.End K V),
  (∀ i, (T i).IsSemisimple) → (∀ i j, Commute (T i) (T j)) →
  let E := fun χ : I → K => ⨅ i, Module.End.eigenspace (T i) (χ i)
  (⨆ χ, E χ) = ⊤ ∧
    ∀ u : Module.End K V, (∀ i, Commute u (T i)) ↔
      ∀ χ, ∀ x ∈ E χ, u x ∈ E χ) := by
  classical
  intro K V I _ _ _ _ _ T hs hc E
  have span : (⨆ χ, E χ) = ⊤ := by
    have h := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      T (fun i j _ => hc i j) (fun i => Module.End.iSup_maxGenEigenspace_eq_top (T i))
    have hgen : ∀ i μ, (T i).maxGenEigenspace μ = (T i).eigenspace μ :=
      fun i μ => (hs i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
    simp_rw [hgen] at h
    exact h
  refine ⟨span,?_⟩
  intro u
  constructor
  · intro comm χ x hx
    refine (Submodule.mem_iInf (fun j => (T j).eigenspace (χ j))).mpr fun i => Module.End.mem_eigenspace_iff.mpr ?_
    have hi := Module.End.mem_eigenspace_iff.mp
      (show x ∈ (T i).eigenspace (χ i) from (Submodule.mem_iInf (fun j => (T j).eigenspace (χ j))).mp hx i)
    calc
      T i (u x) = u (T i x) := DFunLike.congr_fun (comm i).eq.symm x
      _ = χ i • u x := by rw [hi, map_smul]
  · intro preserves i
    have hker : (⨆ χ, E χ) ≤ LinearMap.ker (u * T i - T i * u) := by
      refine iSup_le fun χ x hx => LinearMap.mem_ker.mpr ?_
      have hi := Module.End.mem_eigenspace_iff.mp
        (show x ∈ (T i).eigenspace (χ i) from (Submodule.mem_iInf (fun j => (T j).eigenspace (χ j))).mp hx i)
      have hu := Module.End.mem_eigenspace_iff.mp
        (show u x ∈ (T i).eigenspace (χ i) from (Submodule.mem_iInf (fun j => (T j).eigenspace (χ j))).mp (preserves χ x hx) i)
      change u (T i x) - T i (u x) = 0
      rw [hi,map_smul,hu,sub_self]
    rw [span,top_le_iff,LinearMap.ker_eq_top] at hker
    exact sub_eq_zero.mp hker
