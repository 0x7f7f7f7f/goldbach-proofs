import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

open Finset
namespace HD04.HB

abbrev Profile := ℕ × ℕ × ℕ × ℕ × ℕ

def box (Y : ℕ) : Finset Profile :=
  Icc 1 (10*Y^2000) ×ˢ Icc 1 (Y^25) ×ˢ Icc 1 (Y^25) ×ˢ Icc 1 (Y^25) ×ˢ Icc 1 (Y^25)

end HD04.HB
