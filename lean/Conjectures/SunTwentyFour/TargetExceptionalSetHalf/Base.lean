import Conjectures.Oeis.Sun24ExceptionalSet11Part16
import Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp

-- We build on the definitions and estimates for Sun24ExceptionalSet11Part16
-- by allezgavin, and the community additive large sieve of Montgomery and Vaughan
-- from verified submission sub_18090ca87d868befaecbd8f883e07aaf.
open Finset S24
open scoped Classical
noncomputable section
namespace HalfSun
abbrev UnitsQ (q : ℕ) := (ZMod q)ˣ

def raw (q : ℕ) [NeZero q] (B : Finset (ℕ × ℕ)) (x : ZMod q) : ℂ :=
  V q B (fun _ => 1) x.val

def mass {q : ℕ} [NeZero q] (f : ZMod q → ℂ) : ℝ := ∑ x, ‖f x‖^2

def mix {q : ℕ} [NeZero q] (w : ZMod q → ℂ) (f : ZMod q → ℂ) (x : ZMod q) : ℂ :=
  ∑ c : (ZMod q)ˣ, w c * f (((c⁻¹ : (ZMod q)ˣ) : ZMod q)^4 * x)

def classSum (q : ℕ) [NeZero q] (B : ℕ → ℂ) (N : ℕ) (x : ZMod q) : ℂ :=
  ∑ u ∈ Icc 1 N, if (u:ZMod q) = x then B u else 0
