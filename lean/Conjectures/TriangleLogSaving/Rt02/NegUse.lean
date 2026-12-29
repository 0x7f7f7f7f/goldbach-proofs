import Conjectures.TriangleLogSaving.Rq10.Exam
import Conjectures.TriangleLogSaving.Rt02.PosBase

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT02 from Goldbach-Proofs Rq10/No.lean
   (revision 0b3fb913953ef7b011928fd4d7e8e32cea2a0465).
   This proof checks the requirements after omitting a base row. -/

namespace RTTwoNeg
open Finset RQTenData RQTenRefine

/- Every test used by a rejection must be valid after erasing i.
   In particular all nested rows are checked, not just the outer row. -/
def justified (i m z : ℕ) : Prop :=
  ∀ r ∈ range 51, let k := rowNo z r
    k < 73 ∧ side true k = true ∧
    ∀ j ∈ [number.get k, nested.get k, third.get k],
      j ∈ RQTenPub.bSet.erase i ∪ pick m ∧ j < 175

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem reject {i m z : ℕ} (h : Cleared (frame z) 0) (ok : justified i m z) :
    ¬ RTTwoPos.Relax i (pick m) := by
  rintro ⟨g,ht,hs⟩
  obtain ⟨σ,hp,hc,hl,cost⟩ := lower true ht hs
  refine RQTenRefine.root h (consistent hp hc z ?_)
  intro r hr
  obtain ⟨bound,sideok,needed⟩ := ok r (mem_range.mpr hr)
  refine ⟨bound,woven_of true hp hc hl bound (complete true _ bound sideok) ?_⟩
  intro j hj
  obtain ⟨h1,h2⟩ := needed j hj
  exact cost j h1 h2

def Denied (l : List (ℕ × ℕ)) :=
  ∀ z ∈ l, ¬RTTwoPos.Relax z.1 (pick z.2)

lemma done : Denied [] := by simp [Denied]

lemma add (i m : ℕ) {l : List (ℕ × ℕ)} (bad : ¬RTTwoPos.Relax i (pick m))
    (rest : Denied l) : Denied ((i,m)::l) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · exact bad
  exact rest p h

end RTTwoNeg
