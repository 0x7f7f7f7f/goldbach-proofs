import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic

noncomputable section
namespace Annulus

def primes (T : ℝ) := (Finset.Icc 1 (N T)).filter Nat.Prime
def order (T : ℝ) : ℕ := 8*(N T)+9
def root (T : ℝ) (i : Fin (order T)) := e (2*Real.pi*i.val/order T)

def radius (T : ℝ) (p : ℕ) := Real.exp (-(x T p)) / Real.sqrt p

def atom (T : ℝ) (p : ℕ) (u v : ℝ) (i : Fin (order T)) : ℂ :=
  (1 - star (root T i) * (radius T p : ℂ) * e ((v-u)*x T p)) *
    ∑ k ∈ Finset.range (N T+1), (root T i * (radius T p : ℂ) * e (u*x T p))^k

def four (T : ℝ) (p : ℕ) (u v w r a b c d : ℝ) : ℂ :=
  (∑ i : Fin (order T), atom T p u a i * atom T p v b i *
    star (atom T p w c i) * star (atom T p r d i)) / order T

def pairCost (u v w r : ℝ) : ℝ :=
  1/(1+|u-w|)^2 * (1/(1+|v-r|)^2) + 1/(1+|u-r|)^2 * (1/(1+|v-w|)^2)

def shiftCost (T : ℝ) (k : ℕ) (u a : ℝ) : ℝ :=
  (1+|u|/Real.sqrt (Real.log T))^k * (1+|a|)^k

end Annulus
