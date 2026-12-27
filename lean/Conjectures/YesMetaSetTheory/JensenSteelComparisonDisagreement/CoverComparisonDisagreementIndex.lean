import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.IndexedTreeCut
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix

/-! # 原比较的首次序列分歧

Steel 8.6 Claim 1 与 9.7。分歧由两个实际序列谓词的三元组判定。
同步比较的阶段索引与两个原树上的所属者位置分别读取。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

set_predicate Js_cover_sequence_disagree_d / js_cover_sequence_disagree_m (A B l) in M :=
  ⟪∃ r κ F, Rd_triple_d(r, l, κ, F) ∧ ((r ∈ A ∧ r ∉ B) ∨ (r ∈ B ∧ r ∉ A))⟫

/-- 比较下标为 `lh`，它以下的每一完整扩张子行在两侧同时出现或同时缺席。 -/
structure Js_cover_first_disagreement_d (A B l : M.Domain) : Prop where
  differs : Js_cover_sequence_disagree_d A B l
  below : ∀ i r κ F, M.mem i l → Rd_triple_d r i κ F → (M.mem r A ↔ M.mem r B)

def Js_cover_single_index_d (A l : M.Domain) : Prop :=
  ∀ r r' κ κ' F F', M.mem r A → M.mem r' A →
    Rd_triple_d r l κ F → Rd_triple_d r' l κ' F' → r = r'

/-- 同一索引各至多有一个扩张子时，实际选用行只出现在它的所属侧。
    两侧共有的完整扩张子行无法产生这个分歧。 -/
theoremₛ Js_cover_first_disagreement_d.selected_absent_l {A B l r κ F : M.Domain}
    (h : Js_cover_first_disagreement_d A B l) (singleA : Js_cover_single_index_d A l)
    (singleB : Js_cover_single_index_d B l) (owned : M.mem r A) (row : Rd_triple_d r l κ F) :
    ¬ M.mem r B := by
  intro hB
  obtain_dep ⟨p, k, H, tag, differs⟩ := h.differs
  rcases differs with ⟨pA, absent⟩ | ⟨pB, absent⟩
  · have same := singleA p r k κ H F pA owned tag row
    subst p
    exact absent hB
  · have same := singleB p r k κ H F pB hB tag row
    subst p
    exact absent owned

theoremₛ Js_cover_first_disagreement_d.symm_l {A B l : M.Domain}
    (h : Js_cover_first_disagreement_d A B l) : Js_cover_first_disagreement_d B A l := by
  obtain_dep ⟨r, κ, F, row, differs⟩ := h.differs
  exact ⟨⟨r, κ, F, row, differs.elim Or.inr Or.inl⟩, fun i p k H hi tag => (h.below i p k H hi tag).symm⟩

variable (Z : M.Models ZF)

include Z in
/-- 在实际序数界内分离有分歧的索引，取内部最小元。所得低段一致性
    检查完整三元组，因而也读取仅一侧有扩张子的索引。 -/
theoremₛ js_cover_first_disagreement_l {A B bound : M.Domain}
    (ob : M.IsOrdinal bound) (candidate : ∃ i, M.mem i bound ∧ Js_cover_sequence_disagree_d A B i) :
    ∃ l, M.mem l bound ∧ Js_cover_first_disagreement_d A B l := by
  have extensional : Extensional M := Z.1
  obtainₛ D, read := ⟪i ∈ bound | Js_cover_sequence_disagree_d(A, B, i)⟫ via Z
  obtain_dep ⟨i, ib, diff⟩ := candidate
  obtain_dep ⟨l, lD, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨i, (read i).mpr ⟨ib, diff⟩⟩
  obtain ⟨lb, witness⟩ := (read l).mp lD
  refine ⟨l, lb, ⟨witness, ?_⟩⟩
  intro j r κ F jl tag
  have noDiff : ¬ Js_cover_sequence_disagree_d A B j := fun h =>
    least j ((read j).mpr ⟨ob.transitive l lb j jl, h⟩) jl
  exact ⟨fun a => Classical.byContradiction (fun b => noDiff ⟨r, κ, F, tag, Or.inl ⟨a, b⟩⟩),
    fun b => Classical.byContradiction (fun a => noDiff ⟨r, κ, F, tag, Or.inr ⟨b, a⟩⟩)⟩

/-- 联合比较一行保存当时实际比较的两个原树节点。 -/
def Js_cover_synchronous_heads_d (H s i j : M.Domain) : Prop :=
  ∃ p, Rd_entry_d s p H ∧ KPair_d M p i j

/-- `H` 记录同步阶段。`J` 记录各分歧阶段选中的较小 Jensen 索引。 -/
structure Js_cover_disagreement_clock_d (β H J : M.Domain) : Prop where
  heads : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) H β
  indices : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) J
  increases : ∀ s t l l', M.mem s t → Rd_entry_d s l J → Rd_entry_d t l' J → M.mem l l'
  advances : ∀ s t i j i' j', M.mem s t →
    Js_cover_synchronous_heads_d H s i j → Js_cover_synchronous_heads_d H t i' j' →
    M.mem i i' ∧ M.mem j j'

/-- 从原索引的严格顺序恢复同步阶段的顺序，再读取两条各自的原树位置。 -/
theoremₛ Js_cover_disagreement_clock_d.owners_before_l {β H J s t i j i' j' l l' : M.Domain}
    (clock : Js_cover_disagreement_clock_d Z β H J)
    (early : Js_cover_synchronous_heads_d H s i j) (late : Js_cover_synchronous_heads_d H t i' j')
    (oldIndex : Rd_entry_d s l J) (nextIndex : Rd_entry_d t l' J)
    (ol' : M.IsOrdinal l') (order : M.mem l l') : M.mem i i' ∧ M.mem j j' := by
  have os : M.IsOrdinal s := by
    obtain_dep ⟨p, sp, _⟩ := early
    exact clock.heads.1.mem ((clock.heads.2.2 s).mpr ⟨p, sp⟩)
  have ot : M.IsOrdinal t := by
    obtain_dep ⟨q, tq, _⟩ := late
    exact clock.heads.1.mem ((clock.heads.2.2 t).mpr ⟨q, tq⟩)
  have before : M.mem s t := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) os ot with eq | st | ts
    · subst s
      have same := clock.indices.2 t l l' oldIndex nextIndex
      subst l
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) l' order).elim
    · exact st
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) l' (ol'.transitive l order l' (clock.increases t s l' l ts nextIndex oldIndex))).elim
  exact clock.advances s t i j i' j' before early late

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
