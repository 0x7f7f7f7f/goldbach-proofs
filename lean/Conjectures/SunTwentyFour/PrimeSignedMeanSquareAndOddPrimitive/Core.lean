import Conjectures.Oeis.Sun24ExceptionalSet11Part16

/- Dilation of the weighted discrepancy in allezgavin’s certified exceptional-set estimate. -/
open Finset S24
open scoped Classical
noncomputable section
namespace OP

def dilErr (P L M r b n : ℕ) (z : ℕ × ℕ) : ℂ :=
  ∑ d ∈ Icc 1 (Qmax P), if b*d ≤ Qmax P ∧ d.Coprime M then
    toll P L r (b*d) (n - F0 z.1 z.2) * discrepancy d n z.1 z.2 else 0

end OP
end
