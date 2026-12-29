import Conjectures.TriangleLogSaving.Rq10.Engine

/- SPDX-License-Identifier: Apache-2.0
   This is the raw, uncompressed form of the RQ10 replay procedure.
   Adapted from Goldbach-Proofs Rq10/Engine.lean at revision
   0b3fb913953ef7b011928fd4d7e8e32cea2a0465. -/
open RQTenRefine
namespace RTFiveSteps

def verify (B : Bank) : Tree → ℕ → Bool
  | .endAt k c g, s => sub (B.goal g) (walk B k c s)
  | .choose k c a x y, s =>
    let t := walk B k c s
    verify B x (t ||| otherX B a) && verify B y (t ||| B.atom a)

theorem reject {B : Bank} {P : ℕ → Prop} {s : ℕ} (hc : Consistent B P)
    (tree : Tree) (h : free P s) : verify B tree s = false := by
  induction tree generalizing s with
  | endAt k c g =>
    rw [verify]
    exact Bool.eq_false_iff.mpr fun hh => hc.goals g (below (walk_ok hc k c h) hh)
  | choose k c a x y ihx ihy =>
    simp only [verify]
    have ht := walk_ok hc k c h
    rcases hc.dichotomy a with ha|ha
    · rw [ihx (join ht ha.1),Bool.false_and]
    rw [ihy (join ht ha.1),Bool.and_false]

theorem done (B : Bank) (tree : Tree) (h : verify B tree 0 = true) : Cleared B 0 := by
  intro P hc h0
  exact Bool.noConfusion (h.symm.trans (reject hc tree h0))

end RTFiveSteps
