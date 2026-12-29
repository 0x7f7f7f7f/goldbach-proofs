import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Alphabet
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RootOrder

noncomputable section
open scoped Classical
open EIC
namespace ACG

theorem pair_high (K : Type) [Field K] {w : ℕ} (a b : Letter)
    (h : w < cost a + cost b) : pairV K a b ∈ high K w :=
  Submodule.subset_span ⟨a, b, h, rfl⟩

theorem pairV_comm (K : Type) [Field K] (a b : Letter) : pairV K a b = pairV K b a := by
  funext x
  exact mul_comm _ _

theorem cost_inl_cast (a : Root) : (cost (.inl a) : ℤ) = ht a.val ^ 2 := by
  rw [cost, Int.natCast_pow, Int.natAbs_sq]
  rfl

theorem cost_inr_eq (i : I) : cost (.inr i) = 0 := rfl

theorem cost_lt_of_outside {a b c d : Root} (hr : c.val + d.val = a.val + b.val)
    (ho : (ht c.val < ht a.val ∧ ht c.val < ht b.val) ∨
      (ht a.val < ht c.val ∧ ht b.val < ht c.val)) :
    cost (.inl a) + cost (.inl b) < cost (.inl c) + cost (.inl d) := by
  have he := congrArg ht hr
  rw [ht_add, ht_add] at he
  have hp : 0 < (ht c.val - ht a.val) * (ht c.val - ht b.val) := by
    rcases ho with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr ha) (sub_neg.mpr hb)
    · exact mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  apply Int.ofNat_lt.mp
  rw [Nat.cast_add, Nat.cast_add, cost_inl_cast, cost_inl_cast, cost_inl_cast, cost_inl_cast,
    show ht d.val = ht a.val + ht b.val - ht c.val by omega]
  nlinarith

end ACG
