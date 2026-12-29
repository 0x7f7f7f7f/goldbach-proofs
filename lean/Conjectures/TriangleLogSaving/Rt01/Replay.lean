import Conjectures.TriangleLogSaving.Rt01.Matrix

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT01 from congge114's Rq10 in goldbach-proofs,
   revision c6624f7bc668728ce800d2a1e6837c8083b12056.
   Modified for the exchange of paths centered at 49 and 116 and a
   single obstruction involving five rows. The case split and the
   incidence of local solutions used here were computed anew. -/

namespace RTTrace
open RQTenRefine

-- Each path stores raw sixteen-bit instructions consumed by walk.
-- A leaf identifies an obligatory set whose every bit was ruled out.
-- At a branch either assignment a is selected, excluding the other
-- choices for its variable, or every tuple containing a is excluded.
def replay : Tree → ℕ → Bool
  | .endAt n c g, s => sub (problem.goal g) (walk problem n c s)
  | .choose n c a l r, s =>
    let t := walk problem n c s
    replay l (t ||| otherX problem a) && replay r (t ||| problem.atom a)

theorem checked {tree : Tree} {s : ℕ} (valid : replay tree s = true) :
    Cleared problem s := by
  intro P hc hs
  induction tree generalizing s with
  | endAt n c g =>
    rw [replay] at valid
    exact hc.goals g (below (walk_ok hc n c hs) valid)
  | choose n c a l r hl hr =>
    rw [replay, Bool.and_eq_true] at valid
    have ht := walk_ok hc n c hs
    rcases hc.dichotomy a with ha|ha
    · exact hl valid.1 (join ht ha.1)
    exact hr valid.2 (join ht ha.1)

-- Cut the proof tree into independently checked subtrees. Each child
-- proves impossibility using only bits actually excluded on its path.
def connects (n c a s sl sr : ℕ) : Bool :=
  let t := walk problem n c s
  sub sl (t ||| otherX problem a) && sub sr (t ||| problem.atom a)

theorem combine (n c a : ℕ) {s sl sr : ℕ}
    (l : Cleared problem sl) (r : Cleared problem sr)
    (ok : connects n c a s sl sr = true) : Cleared problem s := by
  intro P hc hs
  rw [connects, Bool.and_eq_true] at ok
  have ht := walk_ok hc n c hs
  rcases hc.dichotomy a with ha|ha
  · exact l P hc (below (join ht ha.1) ok.1)
  exact r P hc (below (join ht ha.1) ok.2)

end RTTrace
