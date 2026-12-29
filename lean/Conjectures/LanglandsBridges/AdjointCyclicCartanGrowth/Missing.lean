import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Counts
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Periodic

noncomputable section
open scoped Classical
namespace ACG

variable {A : Type} [DecidableEq A] (N : A → A → Prop) (S : Finset A) (n : ℕ)

abbrev Missing :=
  {w : List A // w.length = n ∧ ¬ S ⊆ w.toFinset ∧ normal N w}

variable [Fintype A]

instance fintypeMissing : Fintype (Missing N S n) := by
  let : Finite (Missing N S n) := finite_words_where n (fun w => ¬ S ⊆ w.toFinset ∧ normal N w)
  exact Fintype.ofFinite _

theorem missing_card : Fintype.card (Missing N S n) = missN N S n :=
  (Nat.card_eq_fintype_card (α := Missing N S n)).symm

end ACG
