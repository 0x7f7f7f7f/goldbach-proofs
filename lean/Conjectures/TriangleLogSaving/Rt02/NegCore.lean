import Conjectures.TriangleLogSaving.Rq10.Data

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT02 from Goldbach-Proofs Rq10/Engine.lean
   (revision 0b3fb913953ef7b011928fd4d7e8e32cea2a0465).
   This proof checks the requirements after omitting a base row. -/
namespace RTTwoNeg
open RQTenRefine RQTenData
/- Each branch uses a raw sequence of 16-bit sound propagation steps.
   Its two children cover both outcomes of the indicated assignment. -/
def verify (b : Bank) : Tree → ℕ → Bool
  | .endAt n c g, s => sub (b.goal g) (walk b n c s)
  | .choose n c a x y, s =>
    let t := walk b n c s
    verify b x (t ||| otherX b a) && verify b y (t ||| b.atom a)

theorem impossible {b : Bank} {P : ℕ → Prop} {s : ℕ}
    (hc : Consistent b P) (tree : Tree) (h : free P s) :
    verify b tree s = false := by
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


theorem closeTree (z : ℕ) (tree : Tree) (test : verify (frame z) tree 0 = true) :
    Cleared (frame z) 0 := by
  intro P h hf
  have bad := impossible h tree hf
  rw [test] at bad
  contradiction

end RTTwoNeg
