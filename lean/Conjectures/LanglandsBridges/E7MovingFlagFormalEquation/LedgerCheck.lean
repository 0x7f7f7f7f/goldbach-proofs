import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.LedgerRows

noncomputable section
namespace EMF.Word


set_option maxHeartbeats 250000000 in
theorem ledger_rows :
    (∀ i : Fin 6, row tape (e i.castSucc) = simpleList i) ∧
    row tape (-beta) = arm ∧ row tape (-e 6) = last ∧
    (∀ i : J, row tape (-tangent i) = tanList i) ∧
    (∀ i : H, row tape (-deep i) = highList i) := by
  decide +kernel

end EMF.Word
