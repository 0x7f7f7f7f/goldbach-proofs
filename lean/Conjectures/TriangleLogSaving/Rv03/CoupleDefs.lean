import Conjectures.TriangleLogSaving.Am90a
import Conjectures.TriangleLogSaving.Br01.Z03Cube
import Conjectures.TriangleLogSaving.Rv03.CharDefs

noncomputable section
namespace TriangleRv03
open MeasureTheory PrimeRows

abbrev Ph (K : ℕ) := X K → ℕ → ℝ

def usual {K : ℕ} (q : ℕ) (d : ℕ → ℝ) : Ph K := fun x => angle q x + d
def mid {K : ℕ} (p : ℕ) (d : ℕ → ℝ) : Ph K := fun x =>
  (fun n => if n.factorization p = 2 then angle (p-1) x n else angle p x n) + d

def sig (K : ℕ) (a : ℕ → ℝ) (θ z : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 K, 2 * Complex.cos (θ + (a n : ℂ) - z*(Real.log n : ℂ)) /
    (Real.sqrt n : ℂ)

def ix (K n : ℕ) := Fin.ofNat (K+1) n

def replace {K : ℕ} (x y : X K) : X K :=
  Osc.choose ((high K).image (ix K)) x y

/- Use two independent samples of the single-prime coordinate.  Distinct
   corners couple those samples by assigning the second one to the square. -/
def flip {K : ℕ} (p : ℕ) (x : X K) : X K :=
  x ∘ Equiv.swap (ix K p) (ix K (p^2))

def corner {K : ℕ} (p : ℕ) (d : ℕ → ℝ) (i j : Bool) : Ph K :=
  fun x n => if n.factorization p = 2 then
    usual p d (if j then flip p x else x) n
  else usual p d (if i then flip p x else x) n

structure Valid {K : ℕ} (d : ℕ → ℝ) (a : Ph K) : Prop where
  cont : ∀ n ∈ Finset.Icc 1 K, Continuous (fun x => a x n)
  upper : ∀ (x y : X K) (θ z : ℂ),
    let φ := fun n : ℕ => θ.re + d n - z.re * Real.log n
    sig K (a (replace x y)) θ z = sig K (a x) θ z -
      upperBlock K z.im θ.im φ x + upperBlock K z.im θ.im φ y

structure Switch (K p : ℕ) : Prop where
  large : 1000 ≤ K
  prime : Nat.Prime p
  low : p^2 ≤ K
  high : K < p^3

end TriangleRv03
end
