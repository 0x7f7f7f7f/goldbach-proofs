import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Defs

noncomputable section
open Finset
open scoped Classical
namespace FourD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r T H K : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}
theorem prices {s : ℕ} (hq : 10^9 ≤ q) (hs : 2 ≤ s) (hsq : 20000*s ≤ q)
    (hr : r = q+s) (ht : T = q - 50 * (Nat.sqrt (q-1)+1+s)) (hh : H = 8*s)
    {a b c d A B C E : ℕ} (h : q < a+b+c+d)
    (h₁ : a+b ≤ T) (h₂ : c+d ≤ T)
    (ua : (r-1)*a ≤ A ∧ A ≤ r*a+H)
    (ub : (r-1)*b ≤ B ∧ B ≤ r*b+H)
    (uc : (r-1)*c ≤ C ∧ C ≤ r*c+H)
    (ud : (r-1)*d ≤ E ∧ E ≤ r*d+H) :
    q*r+1 ≤ A+B+C+E ∧ A+B+C+E ≤ 2*(q*(q-4*H)) := by
  have hpos : 0 < T := by omega
  have ht' : T + 50*s ≤ q := by omega
  have hq' : 1 ≤ q := by omega
  have hr' : r - 1 + 1 = q + s := by omega
  have hH : q - 4*H + 32*s = q := by omega
  constructor
  · calc
      q*r + 1 ≤ (r-1)*(q+1) := by
        have he := congrArg (fun t : ℕ => t*q) hr'
        rw [hr]
        rw [hr] at he hr'
        linarith only [he, hr', hs]
      _ ≤ (r-1)*(a+b+c+d) := Nat.mul_le_mul_left _ h
      _ ≤ A+B+C+E := by linarith only [ua.1, ub.1, uc.1, ud.1]
  · calc
      A+B+C+E ≤ r*(a+b+c+d) + 4*H := by
        linarith only [ua.2, ub.2, uc.2, ud.2]
      _ ≤ r*(2*T) + 4*H := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      _ ≤ 2*(q*(q-4*H)) := by
        have he := congrArg (fun t : ℕ => q*t) hH
        rw [hr]
        linarith only [Nat.mul_le_mul_left q ht', Nat.mul_le_mul_left s (show T ≤ q by omega),
          Nat.mul_le_mul_right s hq', he, hh]

end FourD
