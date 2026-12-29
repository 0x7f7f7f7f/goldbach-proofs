import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.History

noncomputable section
open scoped Classical
namespace ETS

private theorem run_fold {k : Type} [Field k] (len : D → ℕ) (f : Coord k)
    (x w z : Vec k) (n : ℕ)
    (hv : ∀ i ∈ List.range n, Chain.val x w z i = jet len f (Chain.root i)) :
    ((List.range n).map Chain.root).foldl (act len f) (init k) = Chain.run x w z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hl := ih fun i hi => hv i (List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hi)))
    have hr := hv n (List.mem_range.mpr (Nat.lt_succ_self _))
    rw [List.range_succ, List.map_append, List.foldl_append, hl, Chain.run, hr]
    rfl

theorem word_run {k : Type} [Field k] (len : D → ℕ) (f : Coord k) :
    word len f = Chain.run (coX len f) (coW len f) (coZ len f) 24 := by
  have hroots : xs ++ ws ++ zs = (List.range 24).map Chain.root := rfl
  unfold word
  rw [hroots]
  apply run_fold
  rw [← List.map_inj_left]
  rfl

end ETS
