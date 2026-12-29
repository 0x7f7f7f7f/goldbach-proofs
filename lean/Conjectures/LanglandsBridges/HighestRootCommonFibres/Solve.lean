import Conjectures.LanglandsBridges.HighestRootCommonFibres.SmallComparison
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Towers
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Bridge

noncomputable section
namespace HRC

private theorem flag_take {k : Type} [Field k] {n q : ℕ} {h : T n k}
    (hh : flag q h) (s : ℕ) : flag (h.take s).length (h.take s) :=
  ⟨rfl, fun l hl => hh.2 l (List.mem_of_mem_take hl)⟩

theorem solve (k : Type) [Field k] [NeZero (2 : ERL.F k)] (n q : ℕ)
    (hn : n = 2 ∨ n = 3) (_hq : 0 < q) : Goal k n q := by
  have cmp : compare_flags k n q := by
    intro i j h l hh hl
    rw [large_indep hn q j i l hl]
    exact small_iff hn q i h l ⟨rfl,hh.2⟩ ⟨rfl,hl.2⟩ (hh.1.trans hl.1.symm)
  refine ⟨?_,cmp,lift_flag hn q,towers hn q cmp⟩
  intro i h l hh hl s _
  refine small_iff hn q i _ _ (flag_take hh s) (flag_take hl s) ?_
  rw [List.length_take,List.length_take,hh.1,hl.1]

end HRC
