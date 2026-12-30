import Conjectures.TriangleLogSaving.H1

/-!
These local support modules use the pulse, train, and size estimates
from our proof of TriangleLogSaving.Gs02. Only the common analytic
constructions needed for the present argument are included.
-/

namespace GS03Support
noncomputable section
open Finset TH
open scoped Classical

structure Packet (m P : ℕ) (Z : ℝ) (g : Seq) : Prop where
  bal : mass g P = 0
  small : ∀ i ∈ Icc 1 P, |g i| ≤ (1:ℝ)/4
  l1 : norm1 g P ≤ 4 * m * Z
  big : (m:ℝ) * Z^2 / 8 ≤ S g P P
  lower : ∀ t : ℕ, -((m:ℝ) * Z^2 / 10000) ≤ S g P t
  upper : ∀ t : ℕ, S g P t ≤ S g P P + (m:ℝ) * Z^2 / 10000
  en : ∀ h : ℕ, 1 ≤ h → ∀ T : Finset ℕ,
    (∑ x ∈ T, (D g P h x)^2) ≤ 1000 * Z^2 * min (h:ℝ) (P / 2^(10*m) : ℝ)
end
end GS03Support

namespace GS03Support
noncomputable section
open Finset TH
open scoped Classical

def three (d : ℕ) (g : Seq) := slide 0 d g - slide (2*d) d g

def dir (L : ℕ) (g : Seq) (p : Bool) : Seq := if p then rev L g else g

structure Seating (N L H : ℕ) (o : ℕ → ℕ) : Prop where
  zero : o 0 = 0
  fit : ∀ j < 2*H, o j + L ≤ N
  sep : ∀ i j, i < j → j < 2*H → o i + L ≤ o j
  next : ∀ i, i+1 < 2*H → o (i+1) ≤ o i + L + 1
  symm : ∀ i < 2*H, o i + L + o (2*H-1-i) = N

def train (L H d : ℕ) (o : ℕ → ℕ) (g : Seq) := grid (range (2*H)) o L (three d g)

end
end GS03Support
