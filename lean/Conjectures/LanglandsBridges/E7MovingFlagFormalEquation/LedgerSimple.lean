import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.LedgerRows

noncomputable section
open scoped Classical
namespace EMF.Word

variable {A : Type} [CommRing A]

theorem read_simple (x y : T → A) :
    (∑ i : Fin 6, readRow x y (simpleList i)) + x 16 * readRow x y arm = chartL x y := by
  simp [chartL, Fin.sum_univ_succ, simpleList, simple0, simple1, simple2, simple3,
    simple4, simple5, arm, readRow, val, input, gl]
  ring!

theorem read_high (x y : T → A) (i : H) : readRow x y (highList i) = qf y i := by
  fin_cases i <;>
    simp [highList, high0, high1, high2, high3, high4, high5, high6, high7, high8,
      high9, readRow, val, input, qf] <;>
    ring!

end EMF.Word
