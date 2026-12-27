import Conjectures.YesMetaSetTheory.NeemanPrikryNestedNameValues.PrikryPairExtensionValues
import Conjectures.YesMetaSetTheory.NeemanPrikryReverseNameRealization.PrikryPairReverseRealization
import Conjectures.YesMetaSetTheory.NeemanPrikryReverseNameRealization.PrikryPairReconstructedUnion
import Conjectures.YesMetaSetTheory.NeemanPrikryReverseNameRealization.PrikryPairReverseNameValue
import Conjectures.YesMetaSetTheory.NeemanPrikryReverseNameRealization.PrikryPairReverseStemValue

theorem Conjectures.YesMetaSetTheory.NeemanPrikryReverseNameRealization :
  ∀ {M : YesMetaZFC.SetTheory.Structure}
    (Z : M.Models YesMetaZFC.SetTheory.ZF) {P R : M.Domain} {leftPath : M.Domain → Prop},
  let U := YesMetaZFC.SetTheory.LargeCardinal.PrikryBranchFilter_d P leftPath
  let E := YesMetaZFC.Model.Forcing.Internal.extension_l M Z P R P U
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ (leftOrder : YesMetaZFC.Model.Forcing.Internal.Cond_order_d M P R P)
    (leftGeneric : YesMetaZFC.Model.Forcing.Internal.Generic_d M P R P U),
  let ZE := YesMetaZFC.Model.Forcing.Internal.preserves_zf_l leftOrder Z leftGeneric
  let IE := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP ZE)
  ∀ {Q B : E.Domain} {rightPath : E.Domain → Prop},
  let V := YesMetaZFC.SetTheory.LargeCardinal.PrikryBranchFilter_d Q rightPath
  let D := YesMetaZFC.Model.Forcing.Internal.extension_l E ZE Q B Q V
  ∀ {Pstar Rstar : M.Domain} {joinedPath : M.Domain → Prop},
  let Gstar := YesMetaZFC.SetTheory.LargeCardinal.PrikryBranchFilter_d Pstar joinedPath
  let EStar := YesMetaZFC.Model.Forcing.Internal.extension_l M Z Pstar Rstar Pstar Gstar
  ∀ (rightOrder : YesMetaZFC.Model.Forcing.Internal.Cond_order_d E Q B Q)
    (rightGeneric : YesMetaZFC.Model.Forcing.Internal.Generic_d E Q B Q V)
    (joinOrder : YesMetaZFC.Model.Forcing.Internal.Cond_order_d M Pstar Rstar Pstar)
    (joinGeneric : YesMetaZFC.Model.Forcing.Internal.Generic_d M Pstar Rstar Pstar Gstar)
    (wf : WellFounded M.mem)
    {ω X₀ F₀ T₀ A₀ G₀ : M.Domain} {ω' X' F' T' A' G' : E.Domain}
    (hw : M.IsOmega ω) (hw' : E.IsOmega ω')
    (leftSpace : YesMetaZFC.SetTheory.Fseq_space_d I ω X₀ F₀)
    (leftPair : YesMetaZFC.SetTheory.LargeCardinal.PrikryPair_d I ω F₀ T₀ A₀ G₀)
    (leftBranch : YesMetaZFC.SetTheory.LargeCardinal.PrikryPath_d F₀ T₀ leftPath)
    (leftMembers : ∀ p, M.mem p P ↔ ∃ s C, YesMetaZFC.SetTheory.KPair_d M p s C ∧
      YesMetaZFC.SetTheory.LargeCardinal.PrikryCondition_d I ω F₀ T₀ G₀ s C)
    (rightSpace : YesMetaZFC.SetTheory.Fseq_space_d IE ω' X' F')
    (rightPair : YesMetaZFC.SetTheory.LargeCardinal.PrikryPair_d IE ω' F' T' A' G')
    (rightBranch : YesMetaZFC.SetTheory.LargeCardinal.PrikryPath_d F' T' rightPath)
    (rightMembers : ∀ p, E.mem p Q ↔ ∃ s C, YesMetaZFC.SetTheory.KPair_d E p s C ∧
      YesMetaZFC.SetTheory.LargeCardinal.PrikryCondition_d IE ω' F' T' G' s C)
    {X F T L₀ L₁ C₀ : M.Domain} {split first : Nat} {cut : Nat → Nat}
    (g f : Nat → M.Domain) (candidate : M.Domain)
    (index leftAt rightAt joinedAt : Nat → M.Domain)
    (leftPos rightPos : Nat → Nat)
    (indexInj : Function.Injective index) (indexRead : ∀ a, M.mem a ω ↔ ∃ i, index i = a)
    (leftPositions : ∀ i,
      YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurnAt_l split cut (leftPos i) = .left ∧
      YesMetaZFC.SetTheory.LargeCardinal.prikryJoinLeft_l split cut (leftPos i) = i)
    (rightPositions : ∀ i,
      YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurnAt_l split cut (rightPos i) = .right ∧
      YesMetaZFC.SetTheory.LargeCardinal.prikryJoinRight_l split cut (rightPos i) = i)
    (cover : ∀ k, k = split ∨ ((∃ i, leftPos i = k) ∨ (∃ i, rightPos i = k)))
    (leftSlots : M.IsSetFunction I L₀)
    (leftSlotRead : ∀ i n, YesMetaZFC.Model.Forcing.Internal.Entry_d M i n L₀ ↔
      ∃ k, index k = i ∧ index (leftPos k) = n)
    (rightSlots : M.IsSetFunction I L₁)
    (rightSlotRead : ∀ i n, YesMetaZFC.Model.Forcing.Internal.Entry_d M i n L₁ ↔
      ∃ k, index (first + k) = i ∧ index (rightPos k) = n)
    (candidateRows : ∀ a, M.mem a C₀ ↔
      YesMetaZFC.SetTheory.KPair_d M a (index split) candidate)
    (leftPrefixes : ∀ s, leftPath s ↔ ∃ n, leftAt n = s)
    (leftEntries : ∀ n a, M.mem a (leftAt n) ↔ ∃ i, i < n ∧
      YesMetaZFC.SetTheory.KPair_d M a (index i) (g i))
    (rightPrefixes : ∀ s, rightPath s ↔ ∃ n,
      YesMetaZFC.Model.Forcing.Internal.Gval_d M P R P U (rightAt n) s)
    (rightEntries : ∀ n a, M.mem a (rightAt n) ↔ ∃ i, i < n ∧
      YesMetaZFC.SetTheory.KPair_d M a (index i) (f i))
    (joinedSpace : YesMetaZFC.SetTheory.Fseq_space_d I ω X F)
    (joinedTree : YesMetaZFC.SetTheory.Descriptive.Tree_d F T)
    (joinedBranch : YesMetaZFC.SetTheory.LargeCardinal.PrikryPath_d F T joinedPath)
    (joinedPrefixes : ∀ s, joinedPath s ↔ ∃ n, joinedAt n = s)
    (joinedEntries : ∀ n a, M.mem a (joinedAt n) ↔ ∃ k, k < n ∧
      YesMetaZFC.SetTheory.KPair_d M a (index k)
        (YesMetaZFC.SetTheory.LargeCardinal.prikryJoinValue_l split cut first g f candidate k))
    (joinedLengths : ∀ n, M.IsSetFunctionFromTo I (joinedAt n) (index n) X)
    (joinedPairs : ∀ p, M.mem p Pstar → ∃ s C, YesMetaZFC.SetTheory.KPair_d M p s C),
    ∃ (e : M.Domain → D.Domain) (h H : D.Domain),
      Function.Injective e ∧
      (∀ a y, D.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y) ∧
      (∀ a, ∃ x, YesMetaZFC.Model.Forcing.Internal.Gval_d M P R P U a x ∧
        YesMetaZFC.Model.Forcing.Internal.Gval_d E Q B Q V x (e a)) ∧
      (∀ y, D.mem y h ↔ ∃ s a, joinedPath s ∧ M.mem a s ∧ e a = y) ∧
      D.MemberSubset H (e Pstar) ∧ (∀ p, Gstar p ↔ D.mem (e p) H) ∧
      ∃ j : EStar.Domain → D.Domain, Function.Injective j ∧
        (∀ a y, D.mem y (j a) ↔ ∃ x : EStar.Domain, x ∈ a ∧ j x = y) ∧
        (∀ a x, YesMetaZFC.Model.Forcing.Internal.Gval_d M Pstar Rstar Pstar Gstar a x →
          j x = e a) ∧
        ∀ τ x, YesMetaZFC.Model.Forcing.Internal.Qval_d M Pstar Rstar Pstar Gstar τ x →
          ∃ S, YesMetaZFC.Model.Forcing.Internal.Supp_d M Pstar S ∧ M.mem τ S ∧
            YesMetaZFC.Model.Forcing.Internal.Nv_value_d H (e S) (e τ) (j x) := by
  intro M Z P R leftPath
  try dsimp only
  intro leftOrder leftGeneric
  try dsimp only
  intro Q B rightPath
  try dsimp only
  intro Pstar Rstar joinedPath
  try dsimp only
  intro rightOrder rightGeneric joinOrder joinGeneric wf
  intro ω X₀ F₀ T₀ A₀ G₀ ω' X' F' T' A' G' hw hw'
  intro leftSpace leftPair leftBranch leftMembers rightSpace rightPair rightBranch rightMembers
  intro X F T L₀ L₁ C₀ split first cut g f candidate index leftAt rightAt joinedAt leftPos rightPos
  intro indexInj indexRead leftPositions rightPositions cover leftSlots leftSlotRead rightSlots
  intro rightSlotRead candidateRows
  intro leftPrefixes leftEntries rightPrefixes rightEntries
  intro joinedSpace joinedTree joinedBranch joinedPrefixes joinedEntries joinedLengths joinedPairs
  exact YesMetaZFC.SetTheory.LargeCardinal.prikry_join_reverse_realization_l Z
    (P := P) (R := R) (leftPath := leftPath) leftOrder leftGeneric
    (Q := Q) (B := B) (rightPath := rightPath)
    (Pstar := Pstar) (Rstar := Rstar) (joinedPath := joinedPath)
    rightOrder rightGeneric joinOrder joinGeneric wf hw hw'
    leftSpace leftPair leftBranch leftMembers rightSpace rightPair rightBranch rightMembers
    (split := split) (first := first) (cut := cut) g f candidate index leftAt rightAt joinedAt
    leftPos rightPos indexInj indexRead leftPositions rightPositions cover leftSlots leftSlotRead
    rightSlots rightSlotRead candidateRows leftPrefixes leftEntries rightPrefixes rightEntries
    joinedSpace joinedTree joinedBranch joinedPrefixes joinedEntries joinedLengths joinedPairs
