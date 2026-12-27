import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import Conjectures.YesMetaSetTheory.JensenSteelThickHullFirstExtenderFixation.ThickHullFirstExtender

theorem Conjectures.YesMetaSetTheory.JensenSteelThickHullFirstExtenderFixation :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω c₀ θ T Q G E n s k m q κ ℓ U f g h cO cX cY O X Y rO rX rY
      α H Hbar W V P F A cH rH cW cV rV cP rP i e t j seq row index
      labels skolem seed : M.Domain}
    (tree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω c₀ θ T Q G E) (sθ : M.mem s θ) (successor : M.SuccessorOf s n)
    (predecessor : YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k s) (move : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n q E) (payload : YesMetaZFC.SetTheory.LargeCardinal.It_payload_d q κ ℓ U)
    (ownerRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n cO Q) (parentRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k cX Q) (tipRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s cY Q)
    (firstArrow : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k s f) (tailArrow : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G s m g) (rightArrow : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k m h)
    (ownerMem : YesMetaZFC.SetTheory.Internal.Smem_d I cO O rO) (ownerTrans : M.TransitiveSet O) (power : YesMetaZFC.SetTheory.Internal.Sc_power_d O)
    (parentMem : YesMetaZFC.SetTheory.Internal.Smem_d I cX X rX) (parentTrans : M.TransitiveSet X)
    (tipMem : YesMetaZFC.SetTheory.Internal.Smem_d I cY Y rY) (tipTrans : M.TransitiveSet Y)
    (ordinal : M.IsOrdinal α) (seedLower : M.MemberSubset α seed)
    (trans : M.TransitiveSet Hbar) (collapse : YesMetaZFC.SetTheory.Mc_iso_d H Hbar F)
    (hull : YesMetaZFC.SetTheory.Fc_hull_d I ω W labels skolem seed H) (aH : M.mem A H)
    (leftSource : YesMetaZFC.SetTheory.Internal.Smem_d I cH Hbar rH)
    (middle : YesMetaZFC.SetTheory.Internal.Smem_d I cV V rV) (target : YesMetaZFC.SetTheory.Internal.Smem_d I cP P rP)
    (left : YesMetaZFC.SetTheory.Internal.Smap_d I ω cH cP Hbar P i) (first : YesMetaZFC.SetTheory.Internal.Smap_d I ω cW cV W V e)
    (tail : YesMetaZFC.SetTheory.Internal.Smap_d I ω cV cP V P t) (composite : M.IsSetFunction I j) (compose : YesMetaZFC.SetTheory.LargeCardinal.It_comp_d e t j)
    (extendFirst : ∀ x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y e)
    (extendTail : ∀ x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y g → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y t)
    (leftFixed : ∀ x, M.mem x α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x i)
    (tailFixed : ∀ x, M.mem x α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x g)
    (agrees : ∀ a d, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d A a F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a d i → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d A d j)
    (onSequence : M.mem row seq) (sequenceData : YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row index κ U)
    (nonreflect : ∀ r d p μ L E' b, M.mem r seq → YesMetaZFC.SetTheory.InnerModel.Rd_triple_d r d μ E' →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n p E → YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p μ L E' → M.mem μ α →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d A b e → ¬ (∀ x, M.mem x α → (M.mem x b ↔ M.mem x A))),
    ¬ M.mem κ α ∧ (∀ x, M.mem x α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x h ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x j) ∧
    ∃ a b d, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d A a F ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d A b e ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a d i ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b d t ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d A d j ∧
      ∀ x, M.mem x α → (M.mem x b ↔ M.mem x A) := by
  intro M Z
  dsimp only
  intro ω c₀ θ T Q G E n s k m q κ ℓ U f g h cO
  intro cX cY O X Y rO rX rY α H Hbar W V P F A cH rH cW
  intro cV rV cP rP i e t j seq row index labels skolem seed
  intro tree sθ successor predecessor move payload ownerRow parentRow tipRow firstArrow tailArrow
  intro rightArrow ownerMem ownerTrans power parentMem parentTrans tipMem tipTrans
  intro ordinal seedLower trans collapse hull aH leftSource middle target left first tail composite
  intro compose extendFirst extendTail leftFixed tailFixed agrees
  intro onSequence sequenceData nonreflect
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_hull_first_extender_fixed_l Z tree sθ
    successor predecessor move payload ownerRow parentRow tipRow firstArrow tailArrow rightArrow
    ownerMem ownerTrans power parentMem parentTrans tipMem tipTrans ordinal seedLower trans collapse
    hull aH leftSource middle target left first tail composite compose extendFirst extendTail
    leftFixed tailFixed agrees onSequence sequenceData nonreflect
