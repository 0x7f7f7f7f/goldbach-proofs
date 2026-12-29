import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverEarlyRootActualQuotientMatrix
import YesMetaZFC.SetTheory.Collapse.RelationBounded

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_early_skolem_microlevel_relation_quotient_truth_l
    {ω c cu B₀ C W U V Y e E E₀ ν Fₚ r₀ o o' i k s a u h h' H H' f₀ : M.Domain}
    (v : Fin 5 → M.Domain)
    (shape : Spred_d (kp_pair_l (ZF.modelsKP Z)) c (v 1) (v 2) (v 3))
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) cu B₀ C W U V)
    (collapse : Wc_iso_d C W Y e)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω ν Fₚ)
    (instruction : Rd_entry_d r₀ o Fₚ)
    (existsOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 o i s)
    (bodyInstruction : Rd_entry_d s o' Fₚ)
    (relOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 0 o' i k)
    (formula : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a ν Fₚ s)
    (microSpace : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω (v 1))
    (sourceSpace : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₀ ω U)
    (micro : ∃ n p f g,
      M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) p n (v 1) ∧ M.mem u (v 1) ∧
      Senv_fill_d (kp_pair_l (ZF.modelsKP Z)) ω u n p f ∧ Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f i h g ∧ M.mem g E ∧
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) k h' g ∧ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a g)
    (sourceAssignment : ∃ f₁,
      M.mem f₀ E₀ ∧ M.mem f₁ E₀ ∧ Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f₀ i H f₁ ∧
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) k H' f₁)
    (collapseLeft : Rd_entry_d H h e)
    (collapseRight : Rd_entry_d H' h' e)
    (distinct : H ≠ H') :
    Ssat_d (kp_pair_l (ZF.modelsKP Z)) U V E₀ Fₚ ν r₀ f₀ := by
  rcases micro with
    ⟨n, p, f, g, _nMem, params, uMem, fill, microUpdate, gMem, microRight, microTruth⟩
  rcases sourceAssignment with ⟨f₁, f₀Mem, f₁Mem, sourceUpdate, sourceRight⟩
  obtain_dep ⟨slotMem, _bodyBefore⟩ :=
    (program.2.2 r₀ o instruction).refs_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) existsOp
  have microLeft : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i h g :=
    (microUpdate.2 i h).mpr (Or.inl ⟨rfl, rfl⟩)
  have sourceLeft : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i H f₁ :=
    (sourceUpdate.2 i H).mpr (Or.inl ⟨rfl, rfl⟩)
  have fFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω (v 1) := fill.function_l (kp_pair_l (ZF.modelsKP Z)) params uMem
  have gFn₀ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g ω (v 1) := (microSpace g).mp gMem
  have hMem : M.mem h (v 1) := gFn₀.output_mem_of_pairMember microLeft
  have gFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g ω (v 1) :=
    microUpdate.function_l (kp_pair_l (ZF.modelsKP Z)) fFn slotMem hMem
  have h'Mem : M.mem h' (v 1) := gFn.output_mem_of_pairMember microRight
  have f₁Fn₀ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f₁ ω U := (sourceSpace f₁).mp f₁Mem
  have HMem : M.mem H U := f₁Fn₀.output_mem_of_pairMember sourceLeft
  have f₁Fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f₁ ω U :=
    sourceUpdate.function_l (kp_pair_l (ZF.modelsKP Z)) ((sourceSpace f₀).mp f₀Mem) slotMem HMem
  have H'Mem : M.mem H' U := f₁Fn.output_mem_of_pairMember sourceRight
  have HMemC : M.mem H C := sub.subset H HMem
  have H'MemC : M.mem H' C := sub.subset H' H'Mem
  have hY : M.mem h Y := (collapse.function.bound_l collapseLeft).2
  have h'Y : M.mem h' Y := (collapse.function.bound_l collapseRight).2
  have hne : h ≠ h' := by
    intro heq
    apply distinct
    exact collapse.injective H HMemC H' H'MemC h hY collapseLeft
      (heq.symm ▸ collapseRight)
  have microAtom : M.PairMember (kp_pair_l (ZF.modelsKP Z)) h h' (v 3) ↔ M.mem h h' := by
    rw [shape.2.2 h h']
    constructor
    · rintro ⟨_, _, hmem | ⟨heq, _⟩⟩
      · exact hmem
      · exact (hne heq).elim
    · intro hmem
      exact ⟨hMem, h'Mem, Or.inl hmem⟩
  have quotientAtom : M.PairMember (kp_pair_l (ZF.modelsKP Z)) H H' V ↔ M.mem h h' :=
    (sub.relation H H').trans ((and_iff_right HMem).trans ((and_iff_right H'Mem).trans
      (collapse.member H HMemC H' H'MemC h hY h' h'Y collapseLeft collapseRight)))
  obtain_dep ⟨_microTable, microEval⟩ :=
    seval_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (v 1) (v 3) E Fₚ program.2.1.1
  obtain_dep ⟨_sourceTable, sourceEval⟩ :=
    seval_exists_l (kp_pair_l (ZF.modelsKP Z)) Z U V E₀ Fₚ program.2.1.1
  have microRow : Ssat_d (kp_pair_l (ZF.modelsKP Z)) (v 1) (v 3) E Fₚ ν s g :=
    (satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 shape.1 formula microSpace).mp microTruth
  have microBody : Ssat_d (kp_pair_l (ZF.modelsKP Z)) (v 1) (v 3) E Fₚ ν s g ↔ M.mem h h' :=
    (ssat_rel_l (kp_pair_l (ZF.modelsKP Z)) Z program microEval bodyInstruction relOp microSpace gMem
      microLeft microRight).trans microAtom
  have sourceBody : Ssat_d (kp_pair_l (ZF.modelsKP Z)) U V E₀ Fₚ ν s f₁ ↔ M.mem h h' :=
    (ssat_rel_l (kp_pair_l (ZF.modelsKP Z)) Z program sourceEval bodyInstruction relOp sourceSpace f₁Mem
      sourceLeft sourceRight).trans quotientAtom
  exact (ssat_exists_l (kp_pair_l (ZF.modelsKP Z)) Z program sourceEval instruction existsOp f₀Mem).mpr
    ⟨H, f₁, HMem, sourceUpdate, sourceBody.mpr (microBody.mp microRow)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
