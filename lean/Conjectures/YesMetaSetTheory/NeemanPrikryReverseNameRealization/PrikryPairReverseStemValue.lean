import Conjectures.YesMetaSetTheory.NeemanPrikryReverseNameRealization.PrikryPairReverseRealization

/-! # 复合茎并名的反向取值等式

固定一个可实现的目标名称：原复合偏序的规范茎并名。它在复合扩张中的值，
沿原分支（复合枝）和中间真值（两轮规范名的复合）回拉到两步扩张，与在那里
重建的复合茎并相等；它的原名称支撑同时给出该相等值。

输入 `canonical`、`j`、`jFull`、`jGround`、`jValues` 是
`prikry_join_reverse_realization_l` 的结论：那里的 `e` 是左轮规范名映射与
右轮规范名映射的复合，`H` 是原复合滤子的实际接受集。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v
variable {M : Structure.{u}} {D : Structure.{v}} (Z : M.Models ZF)
variable {Pstar Rstar : M.Domain} {joinedPath : M.Domain → Prop}

/-- 复合茎并名在两步扩张中的回拉等式：原分支上的每个前缀记录都落在重建的
    复合茎并里，反之亦然，故该名称的复合扩张值经 `j` 回拉后正是 `h`。 -/
theoremₛ prikry_join_reverse_stem_value_l (ZD : D.Models ZF)
    {ω X F T A G : M.Domain}
    (joinOrder : Cond_order_d M Pstar Rstar Pstar)
    (joinGeneric : Generic_d M Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath))
    (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T A G)
    (branch : PrikryPath_d F T joinedPath)
    (members : ∀ p, M.mem p Pstar ↔ ∃ s C, KPair_d M p s C ∧
      PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G s C)
    (e : M.Domain → D.Domain)
    {h H : D.Domain}
    (canonical : ∀ y, D.mem y h ↔ ∃ s a, joinedPath s ∧ M.mem a s ∧ e a = y)
    (j : ((extension_l M Z Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath))).Domain → D.Domain)
    (jFull : ∀ a y, D.mem y (j a) ↔ ∃ x : ((extension_l M Z Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath))).Domain, x ∈ a ∧ j x = y)
    (jGround : ∀ a x, Gval_d M Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath) a x → j x = e a)
    (jValues : ∀ τ x, Qval_d M Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath) τ x →
      ∃ S, Supp_d M Pstar S ∧ M.mem τ S ∧ Nv_value_d H (e S) (e τ) (j x)) :
    ∃ τ hStar S, Qval_d M Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath) τ hStar ∧
      Supp_d M Pstar S ∧ M.mem τ S ∧ Nv_value_d H (e S) (e τ) h ∧ j hStar = h := by
  obtain ⟨τ, hStar, value, eStar, _, ground, read⟩ :=
    prikry_branch_stem_union_value_l Z hw space pair branch joinOrder members joinGeneric
  have jh : j hStar = h := by
    apply ZD.1.eq_of_same_members (j hStar) h
    intro y
    constructor
    · intro hy
      obtain ⟨x, xh, rfl⟩ := (jFull hStar y).mp hy
      obtain ⟨s, b, hs, hb, rfl⟩ := (read x).mp xh
      rw [jGround b (eStar b) (ground b)]
      exact (canonical (e b)).mpr ⟨s, b, hs, hb, rfl⟩
    · intro hy
      obtain ⟨s, a, hs, ha, rfl⟩ := (canonical y).mp hy
      exact (jFull hStar (e a)).mpr ⟨eStar a, (read (eStar a)).mpr ⟨s, a, hs, ha, rfl⟩,
        jGround a (eStar a) (ground a)⟩
  obtain ⟨S, supp, τS, row⟩ := jValues τ hStar value
  refine ⟨τ, hStar, S, value, supp, τS, ?_, jh⟩
  rw [← jh]
  exact row

end YesMetaZFC.SetTheory.LargeCardinal
