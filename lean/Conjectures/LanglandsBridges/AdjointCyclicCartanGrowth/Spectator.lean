import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.SpectatorStep
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.SpectatorTrace
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.CoreExact

noncomputable section
open scoped Classical
namespace ACG

variable {A K : Type} [Fintype A] [DecidableEq A] [Field K] [CharZero K]
  {N : A → A → Prop} {S : Finset A} {n : ℕ} {g : List A → K}

/-- A cocycle supported on words containing the connected core is exact if it
vanishes whenever the first letter lies outside that core. -/
theorem spectator_exact (hpos : Poset N) (hconn : connected N S) (hu : universal N S)
    (hs : 3 ≤ S.card) (hn : 3 ≤ n)
    (hfull : ∀ w, g w ≠ 0 → S ⊆ w.toFinset) (hd : deg n g)
    (ht : tail N g) (hc : cycsum K n g)
    (hz : ∀ y, y ∉ S → ∀ w, g (y :: w) = 0) :
    ∃ f, (∀ w, f w ≠ 0 → S ⊆ w.toFinset) ∧ deg n f ∧ graph N f ∧ del K n f = g := by
  exact Spectator.exact_of_core hu hs hn
    (fun _ _ hm hu' ht' hc' => core_exact hpos hconn hm hu' ht' hc') hfull hd ht hc hz

end ACG
