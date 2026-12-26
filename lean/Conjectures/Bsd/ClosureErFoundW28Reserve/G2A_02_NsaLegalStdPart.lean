import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2NsaLegalStdPart

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- NSA legality, saturation, overspill and standard parts. -/

namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2A

open Conjectures.Bsd.ShaAvArenaV2

theorem nsa_overspill {p : NSA.Hy ℕ → Prop} (hp : Conjectures.Bsd.ShaInitialV2.W2.Legal p)
    (h : ∀ n : ℕ, p (NSA.std n)) : ∃ k, p k ∧ ∀ n : ℕ, NSA.std n ≤ k :=
  Conjectures.Bsd.ShaInitialV2.W2.overspill hp h

theorem nsa_saturation {I : NSA.Obj} (P : ℕ → I.El → Prop)
    (hp : ∀ n : ℕ, Conjectures.Bsd.ShaInitialV2.W2.Legal (P n))
    (h : ∀ n : ℕ, ∃ x, ∀ m ≤ n, P m x) : ∃ x, ∀ m : ℕ, P m x :=
  OAI.NumberTheory.RankCircuits.NSA.saturation P hp h

theorem nsa_initial_std {n : ℕ} {k : NSA.Hy ℕ} (h : k ≤ NSA.std n) :
    ∃ m ≤ n, k = NSA.std m :=
  NSA.initial_std h

end Conjectures.Bsd.ClosureErArithmeticRoot.G2A
