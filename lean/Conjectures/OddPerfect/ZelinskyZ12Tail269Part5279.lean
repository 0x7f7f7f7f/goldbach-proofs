import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail269Part5279.Head

open Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact Zed08
theorem Conjectures.OddPerfect.ZelinskyZ12Tail269Part5279 : (∀ y u v : ℕ, ((19058581 ≤ y ∧ y < 19133029) ∨ (19319149 ≤ y ∧ y < 19393596) ∨ (22073709 ≤ y ∧ y < 22445947) ∨ (24642151 ≤ y ∧ y < 24753822) ∨ (35772063 ≤ y ∧ y < 36293197)) → y < u → u < v →
 y.Prime → u.Prime → v.Prime →
 362113005*y*u*v ≠ 362113024*(y-1)*(u-1)*(v-1)+3) := by
  intro y u v hr hyu huv py pu pv he
  have close : ∀ a b, Conjectures.OddPerfect.ZelinskyZ12Tail269Part5279.HalfFast.Ys 362113005 362113024 a b →
      a ≤ y → y < b → 5279 < y → False := by
    intro a b h hl hh hm
    apply h.block (m:=5279) y hl hh [u,v] (by unfold Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact.Field; decide)
    refine ⟨?_,?_,rfl,?_⟩
    · simp [List.pairwise_cons]
      omega
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      have hpr : i.Prime := by rcases hi with rfl|rfl|rfl <;> assumption
      exact ⟨hpr,hpr.odd_of_ne_two (by omega),by omega⟩
    · simp only [List.prod_cons,List.prod_nil,mProd_cons,show mProd [] = 1 by rfl,
        mul_one,← mul_assoc]
      exact he
  rcases hr with ⟨hl,hh⟩ | ⟨hl,hh⟩ | ⟨hl,hh⟩ | ⟨hl,hh⟩ | ⟨hl,hh⟩
  · exact close _ _ Conjectures.OddPerfect.ZelinskyZ12Tail269Part5279.HalfFast.left0 hl hh (by omega)
  · exact close _ _ Conjectures.OddPerfect.ZelinskyZ12Tail269Part5279.HalfFast.left1 hl hh (by omega)
  · exact close _ _ Conjectures.OddPerfect.ZelinskyZ12Tail269Part5279.HalfFast.left2 hl hh (by omega)
  · exact close _ _ Conjectures.OddPerfect.ZelinskyZ12Tail269Part5279.HalfFast.left3 hl hh (by omega)
  · exact close _ _ Conjectures.OddPerfect.ZelinskyZ12Tail269Part5279.HalfFast.left4 hl hh (by omega)
