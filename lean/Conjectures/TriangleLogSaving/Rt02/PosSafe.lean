import Conjectures.TriangleLogSaving.Rt02.PosBase

/- SPDX-License-Identifier: Apache-2.0
   RT02. Witnesses use the RQ10.Positive tag and permutation checks. -/
open Finset RQTenRefine
namespace RTTwoPos

/-- The 48 masks covered on every extra row. -/
def safe : List ℕ :=
  [92, 108, 120, 1292, 2100, 2132, 2136, 2324, 2328, 2384, 3344, 16468, 18452, 18576, 18592, 19488, 33092, 34836, 34840, 34864, 34896, 34912, 34952, 35076, 35080, 35088, 35200, 35344, 35848, 51204, 51208, 65580, 65860, 65864, 66880, 67604, 67608, 67656, 67720, 67848, 67904, 81992, 84224, 98328, 100360, 100368, 114696, 114944]

end RTTwoPos
