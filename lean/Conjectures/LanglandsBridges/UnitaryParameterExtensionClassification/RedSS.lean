import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.TransferTrace
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.FixedLift
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.LiftSS

noncomputable section
open scoped Classical
namespace UPEC

theorem ss_of_red {k H : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group H] {n : ℕ}
    (r : H →* Mat k n) (hr : Red r) : SS r := by
  refine ss_of_fixed_lift r ?_
  exact fixed_lift ((matRep r).linHom (matRep r)) (transfer_conjugation r hr)

end UPEC
