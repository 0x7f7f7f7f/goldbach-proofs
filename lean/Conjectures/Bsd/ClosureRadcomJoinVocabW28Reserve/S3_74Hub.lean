import Conjectures.Bsd.ClosureStage3AxisFoundation
import Conjectures.Bsd.Stage3AxisCenterL1
import Conjectures.Bsd.Stage3AxisRectangleL2
import Conjectures.Bsd.Stage3AxisTicketsL3

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
The three merged Stage 3 tasks reduce the rational rank lower bound to
AxisSource. The order source supplies this condition via the center task.
Both results below are conditional.
-/

namespace Conjectures.Bsd.RankLowerIndependentRational.Hub

open Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L
open Conjectures.Bsd.LowerDirectFasttrack

/-- AxisSource alone closes the frozen target, using merged L2 and L3. -/
theorem ofAxisSource (source : AxisSource) : RankLowerIndependentRationalProp :=
  lowerIndependent (fromAxisSource Conjectures.Bsd.Stage3AxisRectangleL2
    Conjectures.Bsd.Stage3AxisTicketsL3 source)

/-- OrderSource alone closes the frozen target, using merged L1, L2 and L3. -/
theorem ofOrderSource (source : OrderSource) : RankLowerIndependentRationalProp :=
  (endpointsOfTasks Conjectures.Bsd.Stage3AxisCenterL1 Conjectures.Bsd.Stage3AxisRectangleL2
    Conjectures.Bsd.Stage3AxisTicketsL3 source).1

end Conjectures.Bsd.RankLowerIndependentRational.Hub
