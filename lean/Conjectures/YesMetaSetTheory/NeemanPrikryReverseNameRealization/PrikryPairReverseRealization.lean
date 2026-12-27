import Conjectures.YesMetaSetTheory.NeemanPrikryReverseNameRealization.PrikryPairReconstructedUnion
import Conjectures.YesMetaSetTheory.NeemanPrikryReverseNameRealization.ActualRealization

/-! # 在原两步扩张中实现复合名称

用两轮的原茎并名在实际名称商内求值。将左茎并沿第二轮的规范映射送入
两步扩张，与同一右枝的实际茎并一起重建复合枝和原复合偏序的接受集，
再对原复合名称按该接受集的边递归。

这是第 4.6.10 引理 (10) 反向包含的一段：复合偏序的整个名称商在两步扩张内
取得满成员映射。原复合泛型性（4.6.11–4.6.15）仍作为输入，不在此处包装
原包含。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {P R : M.Domain} {leftPath : M.Domain → Prop}

variable (leftOrder : Cond_order_d M P R P) (leftGeneric : Generic_d M P R P (PrikryBranchFilter_d P leftPath))
variable {Q B : ((extension_l M Z P R P (PrikryBranchFilter_d P leftPath))).Domain} {rightPath : ((extension_l M Z P R P (PrikryBranchFilter_d P leftPath))).Domain → Prop}

variable {Pstar Rstar : M.Domain} {joinedPath : M.Domain → Prop}

/-- 第 4.6.10 引理 (10) 的反向实现。实际两步扩张包含同一复合枝的茎并
    和原复合滤子，原复合名称的每个值都能按该滤子的接受边求出。 -/
theoremₛ prikry_join_reverse_realization_l
    (rightOrder : Cond_order_d (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) Q B Q) (rightGeneric : Generic_d (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) Q B Q (PrikryBranchFilter_d Q rightPath))
    (joinOrder : Cond_order_d M Pstar Rstar Pstar)
    (joinGeneric : Generic_d M Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath))
    (wf : WellFounded M.mem)
    {ω X₀ F₀ T₀ A₀ G₀ : M.Domain} {ω' X' F' T' A' G' : ((extension_l M Z P R P (PrikryBranchFilter_d P leftPath))).Domain}
    (hw : M.IsOmega ω) (hw' : ((extension_l M Z P R P (PrikryBranchFilter_d P leftPath))).IsOmega ω')
    (leftSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X₀ F₀) (leftPair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F₀ T₀ A₀ G₀)
    (leftBranch : PrikryPath_d F₀ T₀ leftPath)
    (leftMembers : ∀ p, M.mem p P ↔ ∃ s C, KPair_d M p s C ∧
      PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F₀ T₀ G₀ s C)
    (rightSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP (preserves_zf_l leftOrder Z leftGeneric))) ω' X' F') (rightPair : PrikryPair_d (kp_pair_l (ZF.modelsKP (preserves_zf_l leftOrder Z leftGeneric))) ω' F' T' A' G')
    (rightBranch : PrikryPath_d F' T' rightPath)
    (rightMembers : ∀ p, ((extension_l M Z P R P (PrikryBranchFilter_d P leftPath))).mem p Q ↔ ∃ s C, KPair_d (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) p s C ∧
      PrikryCondition_d (kp_pair_l (ZF.modelsKP (preserves_zf_l leftOrder Z leftGeneric))) ω' F' T' G' s C)
    {X F T L₀ L₁ C₀ : M.Domain} {split first : Nat} {cut : Nat → Nat}
    (g f : Nat → M.Domain) (candidate : M.Domain)
    (index leftAt rightAt joinedAt : Nat → M.Domain)
    (leftPos rightPos : Nat → Nat)
    (indexInj : Function.Injective index) (indexRead : ∀ a, M.mem a ω ↔ ∃ i, index i = a)
    (leftPositions : ∀ i, prikryJoinTurnAt_l split cut (leftPos i) = .left ∧
      prikryJoinLeft_l split cut (leftPos i) = i)
    (rightPositions : ∀ i, prikryJoinTurnAt_l split cut (rightPos i) = .right ∧
      prikryJoinRight_l split cut (rightPos i) = i)
    (cover : ∀ k, k = split ∨ ((∃ i, leftPos i = k) ∨ (∃ i, rightPos i = k)))
    (leftSlots : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) L₀)
    (leftSlotRead : ∀ i n, Entry_d M i n L₀ ↔ ∃ k, index k = i ∧ index (leftPos k) = n)
    (rightSlots : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) L₁)
    (rightSlotRead : ∀ i n, Entry_d M i n L₁ ↔
      ∃ k, index (first + k) = i ∧ index (rightPos k) = n)
    (candidateRows : ∀ a, M.mem a C₀ ↔ KPair_d M a (index split) candidate)
    (leftPrefixes : ∀ s, leftPath s ↔ ∃ n, leftAt n = s)
    (leftEntries : ∀ n a, M.mem a (leftAt n) ↔ ∃ i, i < n ∧ KPair_d M a (index i) (g i))
    (rightPrefixes : ∀ s, rightPath s ↔ ∃ n, Gval_d M P R P (PrikryBranchFilter_d P leftPath) (rightAt n) s)
    (rightEntries : ∀ n a, M.mem a (rightAt n) ↔ ∃ i, i < n ∧ KPair_d M a (index i) (f i))
    (joinedSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (joinedTree : Tree_d F T)
    (joinedBranch : PrikryPath_d F T joinedPath)
    (joinedPrefixes : ∀ s, joinedPath s ↔ ∃ n, joinedAt n = s)
    (joinedEntries : ∀ n a, M.mem a (joinedAt n) ↔ ∃ k, k < n ∧
      KPair_d M a (index k) (prikryJoinValue_l split cut first g f candidate k))
    (joinedLengths : ∀ n, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) (joinedAt n) (index n) X)
    (joinedPairs : ∀ p, M.mem p Pstar → ∃ s C, KPair_d M p s C) :
    ∃ (e : M.Domain → ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).Domain) (h H : ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).Domain),
      Function.Injective e ∧
      (∀ a y, ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y) ∧
      (∀ a, ∃ x, Gval_d M P R P (PrikryBranchFilter_d P leftPath) a x ∧ Gval_d (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) Q B Q (PrikryBranchFilter_d Q rightPath) x (e a)) ∧
      (∀ y, ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).mem y h ↔ ∃ s a, joinedPath s ∧ M.mem a s ∧ e a = y) ∧
      ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).MemberSubset H (e Pstar) ∧ (∀ p, (PrikryBranchFilter_d Pstar joinedPath) p ↔ ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).mem (e p) H) ∧
      ∃ j : ((extension_l M Z Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath))).Domain → ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).Domain, Function.Injective j ∧
        (∀ a y, ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).mem y (j a) ↔ ∃ x : ((extension_l M Z Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath))).Domain, x ∈ a ∧ j x = y) ∧
        (∀ a x, Gval_d M Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath) a x → j x = e a) ∧
        ∀ τ x, Qval_d M Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath) τ x →
          ∃ S, Supp_d M Pstar S ∧ M.mem τ S ∧ Nv_value_d H (e S) (e τ) (j x) := by
  let ZD := preserves_zf_l rightOrder (preserves_zf_l leftOrder Z leftGeneric) rightGeneric
  obtain ⟨_, h₀, _, e₀, e₀Inj, e₀Ground, leftUnion⟩ :=
    prikry_branch_stem_union_value_l Z hw leftSpace leftPair leftBranch leftOrder leftMembers leftGeneric
  obtain ⟨_, h₁, _, e₁, e₁Inj, e₁Ground, rightUnion⟩ :=
    prikry_branch_stem_union_value_l (preserves_zf_l leftOrder Z leftGeneric) hw' rightSpace rightPair rightBranch rightOrder rightMembers rightGeneric
  obtain ⟨p, hp⟩ := leftGeneric.inhabited
  obtain ⟨d₀, c₀, d₀Full, d₀Inj⟩ := check_map_l leftOrder Z leftGeneric hp
  obtain ⟨q, hq⟩ := rightGeneric.inhabited
  obtain ⟨d₁, c₁, d₁Full, d₁Inj⟩ := check_map_l rightOrder (preserves_zf_l leftOrder Z leftGeneric) rightGeneric hq
  have leftGround a x : Gval_d M P R P (PrikryBranchFilter_d P leftPath) a x ↔ d₀ a = x :=
    gval_check_map_l leftOrder Z leftGeneric hp d₀ c₀ a x
  have rightGround a x : Gval_d (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) Q B Q (PrikryBranchFilter_d Q rightPath) a x ↔ d₁ a = x :=
    gval_check_map_l rightOrder (preserves_zf_l leftOrder Z leftGeneric) rightGeneric hq d₁ c₁ a x
  have leftGroundEq a : d₀ a = e₀ a := (leftGround _ _).mp (e₀Ground a)
  have rightGroundEq a : d₁ a = e₁ a := (rightGround _ _).mp (e₁Ground a)
  let e (a : M.Domain) : ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).Domain := d₁ (d₀ a)
  have inj : Function.Injective e := by
    intro a b same
    have lifted : d₁ (d₀ a) = d₁ (d₀ b) := same
    exact d₀Inj (d₁Inj lifted)
  have full (a : M.Domain) (y : ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).Domain) :
      ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y :=
    image_full_comp_l (N := (extension_l M Z P R P (PrikryBranchFilter_d P leftPath))) (F := (extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))) d₀ d₁ d₀Full d₁Full a y
  have readLeft a : ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).mem (e a) (d₁ h₀) ↔ ∃ k, KPair_d M a (index k) (g k) := by
    change ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).mem (d₁ (d₀ a)) (d₁ h₀) ↔ ∃ k, KPair_d M a (index k) (g k)
    refine (image_member_l (M := (extension_l M Z P R P (PrikryBranchFilter_d P leftPath))) (N := (extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))) d₁ d₁Inj d₁Full).trans ?_
    rw [leftGroundEq a]
    refine (leftUnion (e₀ a)).trans ?_
    constructor
    · rintro ⟨s, b, hs, bs, ba⟩
      have eq := e₀Inj ba
      subst b
      obtain ⟨n, rfl⟩ := (leftPrefixes s).mp hs
      obtain ⟨k, _, code⟩ := (leftEntries n a).mp bs
      exact ⟨k, code⟩
    · rintro ⟨k, code⟩
      exact ⟨leftAt (k + 1), a, (leftPrefixes _).mpr ⟨k + 1, rfl⟩,
        (leftEntries (k + 1) a).mpr ⟨k, Nat.lt_succ_self _, code⟩, rfl⟩
  have readRight a : ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).mem (e a) h₁ ↔ ∃ k, KPair_d M a (index k) (f k) := by
    change ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).mem (d₁ (d₀ a)) h₁ ↔ ∃ k, KPair_d M a (index k) (f k)
    rw [rightGroundEq (d₀ a)]
    refine (rightUnion (e₁ (d₀ a))).trans ?_
    have leftMem {b c : M.Domain} : ((extension_l M Z P R P (PrikryBranchFilter_d P leftPath))).mem (d₀ b) (d₀ c) ↔ M.mem b c :=
      image_member_l (M := M) (N := (extension_l M Z P R P (PrikryBranchFilter_d P leftPath))) d₀ d₀Inj d₀Full
    constructor
    · rintro ⟨s, b, hs, bs, ba⟩
      have eq := e₁Inj ba
      subst b
      obtain ⟨n, value⟩ := (rightPrefixes s).mp hs
      have se := (leftGround _ _).mp value
      subst s
      obtain ⟨k, _, code⟩ := (rightEntries n a).mp (leftMem.mp bs)
      exact ⟨k, code⟩
    · rintro ⟨k, code⟩
      have row := (rightEntries (k + 1) a).mpr ⟨k, Nat.lt_succ_self _, code⟩
      exact ⟨d₀ (rightAt (k + 1)), d₀ a,
        (rightPrefixes _).mpr ⟨k + 1, (leftGround _ _).mpr rfl⟩, leftMem.mpr row, rfl⟩
  have indexIn i : M.mem (index i) ω := (indexRead _).mpr ⟨i, rfl⟩
  have valuesIn i : M.mem (prikryJoinValue_l split cut first g f candidate i) X := by
    obtain ⟨a, code⟩ := ((kp_pair_l (ZF.modelsKP Z))).total (index i) (prikryJoinValue_l split cut first g f candidate i)
    have row := (joinedEntries (i + 1) a).mpr ⟨i, Nat.lt_succ_self _, code⟩
    exact (joinedLengths (i + 1)).output_mem_of_pairMember ⟨a, code, row⟩
  obtain ⟨h, union⟩ := prikry_join_reconstructed_union_l Z ZD e inj full g f candidate index leftPos rightPos
    indexInj indexIn valuesIn leftPositions rightPositions cover leftSlots leftSlotRead rightSlots rightSlotRead
    candidateRows readLeft readRight
  have canonical y : ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).mem y h ↔ ∃ s a, joinedPath s ∧ M.mem a s ∧ e a = y := by
    refine (union y).trans ⟨?_, ?_⟩
    · rintro ⟨a, k, code, ay⟩
      exact ⟨joinedAt (k + 1), a, (joinedPrefixes _).mpr ⟨k + 1, rfl⟩,
        (joinedEntries (k + 1) a).mpr ⟨k, Nat.lt_succ_self _, code⟩, ay⟩
    · rintro ⟨s, a, hs, ha, ay⟩
      obtain ⟨n, rfl⟩ := (joinedPrefixes s).mp hs
      obtain ⟨k, _, code⟩ := (joinedEntries n a).mp ha
      exact ⟨a, k, code, ay⟩
  have reads a : ((extension_l (extension_l M Z P R P (PrikryBranchFilter_d P leftPath)) (preserves_zf_l leftOrder Z leftGeneric) Q B Q (PrikryBranchFilter_d Q rightPath))).mem (e a) h ↔ ∃ s, joinedPath s ∧ M.mem a s := by
    refine (canonical (e a)).trans ⟨?_, ?_⟩
    · rintro ⟨s, b, hs, hb, eq⟩
      exact ⟨s, hs, inj eq ▸ hb⟩
    · rintro ⟨s, hs, ha⟩
      exact ⟨s, a, hs, ha, rfl⟩
  have fullLengths n (nω : M.mem n ω) :
      ∃ s, joinedPath s ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X := by
    obtain ⟨k, rfl⟩ := (indexRead n).mp nω
    exact ⟨joinedAt k, (joinedPrefixes _).mpr ⟨k, rfl⟩, joinedLengths k⟩
  obtain ⟨H, bounded, hits⟩ := prikry_filter_from_union_l Z ZD e inj full
    joinedSpace joinedTree joinedBranch fullLengths joinedPairs reads
  obtain ⟨j, jInj, jFull, jGround, jValues⟩ :=
    nv_extension_realization_l Z ZD joinOrder joinGeneric e inj full hits bounded wf
  refine ⟨e, h, H, inj, full, ?_, canonical, bounded, hits, j, jInj, jFull, jGround, jValues⟩
  intro a
  exact ⟨d₀ a, (leftGround _ _).mpr rfl, (rightGround _ _).mpr rfl⟩

end YesMetaZFC.SetTheory.LargeCardinal
