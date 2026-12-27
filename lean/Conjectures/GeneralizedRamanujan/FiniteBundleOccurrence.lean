import Mathlib
import Conjectures.GeneralizedRamanujan.FullBundleProjection

open ResearchSupport.Defs.Ramanujan.C3
set_option maxHeartbeats 2000000 in
theorem Conjectures.GeneralizedRamanujan.FiniteBundleOccurrence : (by
  classical
  exact ∀ (A Γ M U : Type) [Ring A] [Algebra ℂ A] [Group Γ] (G J : Subgroup Aˣ) [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U] (T : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord Γ G J → Module.End ℂ U), (∀ i j, Commute (T i) (T j)) → ∀ (j : M →ₗ[ℂ] U) (σ : Γ →* G), (ResearchSupport.Defs.Ramanujan.C3.OccursOnFullSum T j σ ↔ (Function.Injective j ∧ ∀ s : Finset (ResearchSupport.Defs.Ramanujan.C3.ExcursionWord Γ G J), ∃ P : Module.End ℂ U, ResearchSupport.Defs.Ramanujan.C3.JointProjection (fun i : s => T i.val) (fun i => ResearchSupport.Defs.Ramanujan.C3.jointValue σ i.val) P ∧ ∃ x, P (j x) ≠ 0))) := by
  classical
  intro A Γ M U _ _ _ G J _ _ _ _ _ T hc j σ
  let I := ExcursionWord Γ G J
  let c : I → ℂ := jointValue σ
  let F (s : Finset I) := fun i : s => T i.val
  let C (s : Finset I) := fun i : s => c i.val
  have hf (s : Finset I) : ∀ i j, Commute (F s i) (F s j) :=
    fun i j => hc i.val j.val
  have hs := jointSpan T hc
  have compare (s : Finset I) (P Q : Module.End ℂ U)
      (hp : JointProjection T c P) (hq : JointProjection (F s) (C s) Q) (y : U) :
      P (Q y) = P y := by
    have hcomm : Commute P Q :=
      projectCommutes T hs c P hp Q (fun i =>
        projectCommutes (F s) (jointSpan _ (hf s)) _ Q hq (T i) (fun a => hc i a.val))
    have he : P (Q y) = Q (P y) := DFunLike.congr_fun hcomm.eq y
    exact he.trans (hq.2.1 _ (fun i => hp.1 y i.val))
  constructor
  · rintro ⟨_,hj,P,hp,x,hx⟩
    refine ⟨hj,fun s => ?_⟩
    obtain ⟨Q,hq,_⟩ := jointProject (F s) (hf s) (C s)
    refine ⟨Q,hq,x,fun he => hx ?_⟩
    rw [← compare s P Q hp hq,he,map_zero]
  · rintro ⟨hj,h⟩
    let V (s : Finset I) := jointSpace (F s) (C s)
    have hex : ∃ n : ℕ, ∃ s : Finset I, Module.finrank ℂ (V s) = n :=
      ⟨_,∅,rfl⟩
    obtain ⟨s,hsmin⟩ := Nat.find_spec hex
    obtain ⟨Q,hq,x,hx⟩ := h s
    obtain ⟨P,hp,_⟩ := jointProject T hc c
    refine ⟨hs,hj,P,hp,x,?_⟩
    have hv : JointVector T c (Q (j x)) := by
      intro i
      let r : Finset I := insert i s
      have hle : V r ≤ V s := by
        intro u hu
        apply (memJoint (F s) (C s) u).mpr
        exact fun a => (memJoint (F r) (C r) u).mp hu
          ⟨a.val,Finset.mem_insert_of_mem a.property⟩
      have dim : Module.finrank ℂ (V s) ≤ Module.finrank ℂ (V r) := by
        rw [hsmin]
        exact Nat.find_min' hex ⟨r,rfl⟩
      have eq := Submodule.eq_of_le_of_finrank_le hle dim
      have hy : Q (j x) ∈ V r := by
        rw [eq]
        exact (memJoint (F s) (C s) _).mpr (hq.1 _)
      exact (memJoint (F r) (C r) _).mp hy ⟨i,Finset.mem_insert_self _ _⟩
    rw [← compare s P Q hp hq,hp.2.1 _ hv]
    exact hx
