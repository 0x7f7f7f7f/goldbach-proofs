import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.LedgerRows

noncomputable section
open scoped Classical
namespace EMF.Word

set_option maxHeartbeats 12000000 in
theorem read_tan {A : Type} [CommRing A] (x y : T → A) (i : J) :
    readRow x y (tanList i) = (y 16 - pair x y) * y i.castSucc +
      ∑ r : H, qpol x (Pi.single i.castSucc (1 : A)) r * qf y r := by
  fin_cases i <;>
    norm_num [tanList, tan0, tan1, tan2, tan3, tan4, tan5, tan6, tan7, tan8, tan9,
      tan10, tan11, tan12, tan13, tan14, tan15, readRow, val, input, qf, qpol,
      pair, Fin.sum_univ_succ, Pi.single_apply] <;>
    ring

end EMF.Word
