import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic

open MeasureTheory
noncomputable section
namespace Annulus

def rho (y : ℝ) := (1/2 : ℂ)+(y : ℂ)*Complex.I
def mult (y : ℝ) := analyticOrderNatAt riemannZeta (rho y)
def Complete (T : ℝ) (G : Finset ℝ) : Prop :=
  (∀ y : ℝ, y ∈ G ↔ T < y ∧ y ≤ T+T ∧ riemannZeta (rho y) = 0) ∧
    ∀ y ∈ G, 0 < mult y
def u (T t y : ℝ) := Real.log T*(y-t)

def halfDisc (G : Finset ℝ) (T H a b y s : ℝ) : ℝ :=
  |(∑ v ∈ G.filter (fun v => a < s*(Real.log T*(y-v))/H ∧ s*(Real.log T*(y-v))/H ≤ b),
      (mult v : ℝ)) - H*(b-a)/(2*Real.pi)|

def ZWave (G : Finset ℝ) (h T t : ℝ) (V : ℝ → ℝ) : ℂ :=
  (h:ℂ) * ∑ y ∈ G, (mult y : ℂ) * e (u T t y) *
    ∫ z in subband, (V z : ℂ) * e (-(h*u T t y)*z)

end Annulus
