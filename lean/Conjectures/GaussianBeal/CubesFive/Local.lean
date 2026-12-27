import Conjectures.GaussianBeal.SeventeenThreeHigh.Core
import Conjectures.Erdos.Oai14Beal.CyclicPart01
import Conjectures.Goldbach.FctBalanced.DyadRates
import Conjectures.Goldbach.FctBalanced.Charts

/-
The loss at a ramified dyadic place can be 3/2 instead of 1.
The half-unit shift in the contact below keeps the same slope.
Adapted from the FiberLocal argument of OpenAI/math and its port
Conjectures.Erdos.Oai14Beal.CyclicPart01.
SPDX-License-Identifier: Apache-2.0
-/
noncomputable section
namespace CubesFive
open Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Fiber

def tax (p : ℕ) : ℝ := (if p = 2 then 1 else 0) + hex.vd p

lemma tax_nn (p : ℕ) : 0 ≤ tax p := by
  unfold tax
  split <;> linarith [hex.vd_nonneg p]

lemma tax_le (p : ℕ) : tax p ≤ 1 := by
  by_cases h : p = 2
  · norm_num [tax,h,vd,wild,n]
  · simpa [tax,h] using hex.vd_le p

section
variable {p : Nat.Primes} {x y z : PadicAlgCl p.val} {t u v g : ℝ}

structure Side (p : Nat.Primes) (x : PadicAlgCl p.val) (t : ℝ) : Prop where
  deep : t = 0 ∨ (if p.val = 2 then 2.5 else if p.val = 3 then 3.5 else 5) ≤ t
  jet : JExact x t (t - (if p.val = 2 then 3/2 else 1))
  unit : t = 0 → JExact x 0 (-tax p.val)

lemma Side.neg (h : Side p x t) : Side p (-x) t :=
  ⟨h.deep,h.jet.neg,fun e => (h.unit e).neg⟩

lemma Side.big (h : Side p x t) : t = 0 ∨ 2.5 ≤ t :=
  h.deep.imp_right fun e => by split_ifs at e <;> linarith

lemma Side.nn (h : Side p x t) : 0 ≤ t := by
  rcases h.big with h|h <;> linarith

end
def mark {K : Type*} [Field K] (r : K) := (1+r)/(1-r)
end CubesFive
