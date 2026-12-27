import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Kernel
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Zeros

noncomputable section
namespace Annulus

def pairs (y v : ℝ) : ℕ := mult y * (mult v - if y = v then 1 else 0)

def tail (G : Finset ℝ) (b h T t : ℝ) : ℂ :=
  (∑ y ∈ G, ∑ v ∈ G.filter (fun v => b/h < |Real.log T*(y-v)|),
     (pairs y v : ℂ)*e (u T t y)*bil h (u T t y) (u T t v))/2

def pulseSum (G : Finset ℝ) (m : ℕ) (h T t : ℝ) : ℂ :=
  (h : ℂ) * ∑ y ∈ G, (mult y : ℂ) * e (u T t y) *
    ((B m : ℂ) * ann m (h*u T t y))

def cutDiff (G : Finset ℝ) (m : ℕ) (h T t : ℝ) : ℂ :=
  ((4 * Real.pi * h * B m : ℝ) : ℂ) * (tail G (B m) h T t - tail G (C m) h T t)

def sliceErr (G : Finset ℝ) (m : ℕ) (H T y z : ℝ) : ℂ :=
  (∑ v ∈ G.filter (fun v => B m < |Real.log T * (y-v)|/H ∧ |Real.log T * (y-v)|/H ≤ C m),
    (mult v : ℂ) * bil 1 z (z - Real.log T*(y-v)/H)) -
    ((H/(2*Real.pi):ℝ):ℂ) * ann m z

end Annulus
