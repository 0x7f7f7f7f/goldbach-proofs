import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesClosing
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesData5A18
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesData6A8

/-! Existence of a finite list of admissible rational columns.

The first fan controls the five-factor integral. The second fan controls
the sum for six, seven and eight factors after projection to four shares.
The limiting nine-factor domain has zero volume. The passage to a common
positive margin for the columns and the lower cutoff is part of the
argument in the closing theorem. -/
namespace AdjacentPair.Shares

theorem witness : Witness :=
  Cone.Six.close Cone.Five.b1356 Cone.Six.b658

end AdjacentPair.Shares
