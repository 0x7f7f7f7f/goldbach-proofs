import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.OddIntegrality
import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.GlobalReciprocity

section IsogenyOdd

/-! Odd-place integrality for the marked rational isogeny. -/

namespace MazurTate

theorem isogeny_odd_integrality : DeskTargets.MazurIsogenyOddIntegrality :=
  CuspZeros.odd_integral_of_law (fun p _ _ => MazurQuotient.absoluteLaw p)

end MazurTate

end IsogenyOdd
