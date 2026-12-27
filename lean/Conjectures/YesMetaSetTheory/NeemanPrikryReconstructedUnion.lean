import Conjectures.YesMetaSetTheory.NeemanPrikryNestedNameValues.PrikryPairInternalFilter
import Conjectures.YesMetaSetTheory.NeemanPrikryReconstructedUnion.PrikryPairReconstructedUnion
import Conjectures.YesMetaSetTheory.NeemanPrikryReconstructedUnion.PrikryPairReverseRealization
import Conjectures.YesMetaSetTheory.NeemanPrikryReconstructedUnion.PrikryPairReverseNameValue
import Conjectures.YesMetaSetTheory.NeemanPrikryReconstructedUnion.PrikryPairReverseStemValue

theorem Conjectures.YesMetaSetTheory.NeemanPrikryReconstructedUnion :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {N : YesMetaZFC.SetTheory.Structure}
    (Z : M.Models YesMetaZFC.SetTheory.ZF) (W : N.Models YesMetaZFC.SetTheory.ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {ω X L₀ L₁ C₀ : M.Domain} {hLeft hRight : N.Domain}
    {split first : Nat} {cut : Nat → Nat}
    (g f : Nat → M.Domain) (candidate : M.Domain)
    (index : Nat → M.Domain) (leftPos rightPos : Nat → Nat)
    (indexInj : Function.Injective index) (indexIn : ∀ i, M.mem (index i) ω)
    (valuesIn : ∀ i, M.mem
      (YesMetaZFC.SetTheory.LargeCardinal.prikryJoinValue_l split cut first g f candidate i) X)
    (leftPositions : ∀ i,
      YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurnAt_l split cut (leftPos i) = .left ∧
      YesMetaZFC.SetTheory.LargeCardinal.prikryJoinLeft_l split cut (leftPos i) = i)
    (rightPositions : ∀ i,
      YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurnAt_l split cut (rightPos i) = .right ∧
      YesMetaZFC.SetTheory.LargeCardinal.prikryJoinRight_l split cut (rightPos i) = i)
    (cover : ∀ k, k = split ∨ ((∃ i, leftPos i = k) ∨ (∃ i, rightPos i = k)))
    (leftSlots : M.IsSetFunction
      (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) L₀)
    (leftSlotRead : ∀ i n, YesMetaZFC.Model.Forcing.Internal.Entry_d M i n L₀ ↔
      ∃ k, index k = i ∧ index (leftPos k) = n)
    (rightSlots : M.IsSetFunction
      (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) L₁)
    (rightSlotRead : ∀ i n, YesMetaZFC.Model.Forcing.Internal.Entry_d M i n L₁ ↔
      ∃ k, index (first + k) = i ∧ index (rightPos k) = n)
    (candidateRows : ∀ a, M.mem a C₀ ↔
      YesMetaZFC.SetTheory.KPair_d M a (index split) candidate)
    (leftRows : ∀ a, N.mem (e a) hLeft ↔ ∃ k,
      YesMetaZFC.SetTheory.KPair_d M a (index k) (g k))
    (rightRows : ∀ a, N.mem (e a) hRight ↔ ∃ k,
      YesMetaZFC.SetTheory.KPair_d M a (index k) (f k)),
    ∃ h : N.Domain, ∀ y, N.mem y h ↔ ∃ a k,
      YesMetaZFC.SetTheory.KPair_d M a (index k)
        (YesMetaZFC.SetTheory.LargeCardinal.prikryJoinValue_l split cut first g f candidate k) ∧
      e a = y := by
  intro M N Z W e inj full
  intro ω X L₀ L₁ C₀ hLeft hRight split first cut
  intro g f candidate index leftPos rightPos
  intro indexInj indexIn valuesIn leftPositions rightPositions cover
  intro leftSlots leftSlotRead rightSlots rightSlotRead candidateRows leftRows rightRows
  exact YesMetaZFC.SetTheory.LargeCardinal.prikry_join_reconstructed_union_l
    Z W e inj full g f candidate index leftPos rightPos
    indexInj indexIn valuesIn leftPositions rightPositions cover
    leftSlots leftSlotRead rightSlots rightSlotRead candidateRows leftRows rightRows
