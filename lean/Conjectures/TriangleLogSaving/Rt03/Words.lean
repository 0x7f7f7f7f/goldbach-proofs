import Conjectures.TriangleLogSaving.Rt03.Words0
import Conjectures.TriangleLogSaving.Rt03.Words1
import Conjectures.TriangleLogSaving.Rt03.Matrix
import Conjectures.TriangleLogSaving.Rq10.Vocabulary

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT03 from Goldbach-Proofs Rq10/Vocabulary.lean
   (revision 0b3fb913953ef7b011928fd4d7e8e32cea2a0465).
   The base permutation is fixed while groups may use different masks. -/

namespace RTThreeNo
open RQTenRefine

def directory : DB := .fork dictionary0 dictionary1

def readWord (w : ℕ) : ℕ :=
  let page := directory.get (w / 64)
  let width := page % 1024
  (page >>> (10+(w % 64)*width)) % (1 <<< width)

end RTThreeNo
