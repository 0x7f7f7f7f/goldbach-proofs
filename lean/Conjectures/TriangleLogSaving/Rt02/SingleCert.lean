import Conjectures.TriangleLogSaving.Rt02.SingleIndex
import Conjectures.TriangleLogSaving.Rt02.SingleTree0
import Conjectures.TriangleLogSaving.Rt02.SingleTree1

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT02 from Goldbach-Proofs Rq10/Engine.lean
   (revision 0b3fb913953ef7b011928fd4d7e8e32cea2a0465).
   This proof checks the requirements after omitting a base row. -/
namespace RTTwoSingle
open RQTenRefine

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

def certificate : Tree := (.choose 85 0x8d2c8cacdd31dc318731bc6fe66b2c6b2beb2bab2b6b2aeb2aab2a6b29eb29aba1e8a1a8a0289f683027822681e681a680e680667f267ee67ea67e667e26c8e403a4ade1ada1ad21ac61ac21d75dd69dd65dd5ddd55dd4dd2859281927d9275926d9269926591a187d177a974997479770946ed4d30cd2ccd28cd24cd14cd10cd0ccd00ccf4c458a44ca440a438a148612c21282124211821142110210c210020fc20f820f020ec20e42 967 branch0 branch1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
theorem checked : verify frame certificate 0 = true := by decide +kernel

theorem exhausted : Cleared frame 0 := by
  intro P h hf
  have bad := impossible h certificate hf
  rw [checked] at bad
  contradiction

end RTTwoSingle
