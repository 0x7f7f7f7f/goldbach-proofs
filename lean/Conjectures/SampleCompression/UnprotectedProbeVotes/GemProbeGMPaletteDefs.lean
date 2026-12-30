import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion

namespace GemProbe.High

open GV

abbrev len (k : ℕ) := 128*k + 2*k
abbrev big (k : ℕ) := 2*len k + 2*k
abbrev Key (k n : ℕ) := {J : Finset (Fin n) // J.card ≤ k}
abbrev Col (I : Type) (k n : ℕ) := I × Key k n
abbrev Trace (I : Type) (k n : ℕ) := Col I k n → Fin n → Bool
abbrev Event (I : Type) (k : ℕ) := Trace I k (big k) × Col I k (len k) × Key k (big k)

end GemProbe.High
