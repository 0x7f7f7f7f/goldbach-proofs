import Conjectures.TriangleLogSaving.Rq10.No
import Conjectures.TriangleLogSaving.Rt03.Lower

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT03 from Goldbach-Proofs Rq10/No.lean
   (revision 0b3fb913953ef7b011928fd4d7e8e32cea2a0465).
   The base permutation is fixed while groups may use different masks. -/

namespace RTThreeNo
open Finset RQTenData RQTenRefine

/- The three four-row obstructions can use the older certificates.
   Check all nested requirements before invoking them. -/
def justified (m z : ℕ) : Prop :=
  ∀ r ∈ range 51, let k := rowNo z r
    k < 73 ∧ side false k = true ∧
    ∀ j ∈ [number.get k, nested.get k, third.get k],
      j ∈ RQTenPub.bSet ∪ pick m ∧ j < 175

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem reuse {m z : ℕ} (h : Cleared (frame z) 0) (ok : justified m z) :
    Impossible m := by
  rintro σ ⟨hp,hc,hl,cost⟩
  refine RQTenRefine.root h (consistent hp hc z ?_)
  intro r hr
  obtain ⟨bound,sideok,needed⟩ := ok r (mem_range.mpr hr)
  refine ⟨bound,woven_of false hp hc hl bound (complete false _ bound sideok) ?_⟩
  intro j hj
  obtain ⟨h1,h2⟩ := needed j hj
  exact cost j h1 h2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem reused8465 : Impossible 8465 :=
  reuse closed0_8465 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem reused8528 : Impossible 8528 :=
  reuse closed0_8528 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem reused98372 : Impossible 98372 :=
  reuse closed0_98372 (by unfold justified; decide +kernel)


def Rejected (ms : List ℕ) := ∀ m ∈ ms, Impossible m

lemma nil_rejected : Rejected [] := by simp [Rejected]

lemma consRejected (m : ℕ) {ms : List ℕ} (h : Impossible m) (hs : Rejected ms) :
    Rejected (m :: ms) := by
  intro n hn
  rcases List.mem_cons.mp hn with rfl|he
  · exact h
  exact hs n he

end RTThreeNo
