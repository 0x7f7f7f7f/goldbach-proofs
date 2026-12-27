import Conjectures.YesMetaSetTheory.NeemanPrikryReverseNameRealization.PrikryPairReverseRealization

/-! # 复合名称值的回拉等式

对任意一个其复合扩张值由原分支前缀的规范名读出的原复合名称，沿原分支
（`j`）与中间真值（`e`）回拉后的值，等于两步扩张内重建的复合茎并 `h`；
同一原名称支撑同时给出该相等值。

`canonical`、`j`、`jFull`、`jGround`、`jValues` 是
`prikry_join_reverse_realization_l` 的结论。这里不调用原复合茎并名的构造，
只把该名称的规范读出 `readAll` 作为输入，所以本引理不依赖该读出的书写形状。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v
variable {M : Structure.{u}} {D : Structure.{v}} (Z : M.Models ZF)
variable {Pstar Rstar : M.Domain} {joinedPath : M.Domain → Prop}

/-- 复合扩张中取值由原分支规范名读出的原复合名称，经 `j` 回拉后正是两步
    扩张内重建的复合茎并。 -/
theoremₛ prikry_join_reverse_name_value_l (ZD : D.Models ZF)
    (e : M.Domain → D.Domain)
    {h H : D.Domain}
    (canonical : ∀ y, D.mem y h ↔ ∃ s a, joinedPath s ∧ M.mem a s ∧ e a = y)
    (j : ((extension_l M Z Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath))).Domain → D.Domain)
    (jFull : ∀ a y, D.mem y (j a) ↔ ∃ x : ((extension_l M Z Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath))).Domain, x ∈ a ∧ j x = y)
    (jGround : ∀ a x, Gval_d M Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath) a x → j x = e a)
    (jValues : ∀ τ x, Qval_d M Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath) τ x →
      ∃ S, Supp_d M Pstar S ∧ M.mem τ S ∧ Nv_value_d H (e S) (e τ) (j x))
    {τ : M.Domain} {hStar : ((extension_l M Z Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath))).Domain}
    (value : Qval_d M Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath) τ hStar)
    (eStar : M.Domain → ((extension_l M Z Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath))).Domain)
    (ground : ∀ a, Gval_d M Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath) a (eStar a))
    (readAll : ∀ y : ((extension_l M Z Pstar Rstar Pstar (PrikryBranchFilter_d Pstar joinedPath))).Domain,
      y ∈ hStar ↔ ∃ s b, joinedPath s ∧ M.mem b s ∧ eStar b = y) :
    ∃ S, Supp_d M Pstar S ∧ M.mem τ S ∧ Nv_value_d H (e S) (e τ) h ∧ j hStar = h := by
  have jh : j hStar = h := by
    apply ZD.1.eq_of_same_members (j hStar) h
    intro y
    constructor
    · intro hy
      obtain ⟨x, xh, rfl⟩ := (jFull hStar y).mp hy
      obtain ⟨s, b, hs, hb, rfl⟩ := (readAll x).mp xh
      rw [jGround b (eStar b) (ground b)]
      exact (canonical (e b)).mpr ⟨s, b, hs, hb, rfl⟩
    · intro hy
      obtain ⟨s, a, hs, ha, rfl⟩ := (canonical y).mp hy
      exact (jFull hStar (e a)).mpr ⟨eStar a, (readAll (eStar a)).mpr ⟨s, a, hs, ha, rfl⟩,
        jGround a (eStar a) (ground a)⟩
  obtain ⟨S, supp, τS, row⟩ := jValues τ hStar value
  refine ⟨S, supp, τS, ?_, jh⟩
  rw [← jh]
  exact row

end YesMetaZFC.SetTheory.LargeCardinal
