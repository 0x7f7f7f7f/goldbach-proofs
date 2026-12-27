import Mathlib
import Conjectures.GaussianBeal.QuinticSevenInner.R0
import Conjectures.GaussianBeal.QuinticSevenInner.R1
import Conjectures.GaussianBeal.QuinticSevenInner.R2
import Conjectures.GaussianBeal.QuinticSevenInner.R3
import Conjectures.GaussianBeal.QuinticSevenInner.R4
import Conjectures.GaussianBeal.QuinticSevenInner.R5
import Conjectures.GaussianBeal.QuinticSevenInner.R6
import Conjectures.GaussianBeal.QuinticSevenInner.R7
import Conjectures.GaussianBeal.QuinticSevenInner.R8
import Conjectures.GaussianBeal.QuinticSevenInner.R9
import Conjectures.GaussianBeal.QuinticSevenInner.R10
import Conjectures.GaussianBeal.QuinticSevenInner.R11
import Conjectures.GaussianBeal.QuinticSevenInner.R12
import Conjectures.GaussianBeal.QuinticSevenInner.R13
import Conjectures.GaussianBeal.QuinticSevenInner.R14
import Conjectures.GaussianBeal.QuinticSevenInner.R15
import Conjectures.GaussianBeal.QuinticSevenInner.R16
import Conjectures.GaussianBeal.QuinticSevenInner.R17
import Conjectures.GaussianBeal.QuinticSevenInner.R18
import Conjectures.GaussianBeal.QuinticSevenInner.R19
import Conjectures.GaussianBeal.QuinticSevenInner.R20
import Conjectures.GaussianBeal.QuinticSevenInner.R21
import Conjectures.GaussianBeal.QuinticSevenInner.R22
import Conjectures.GaussianBeal.QuinticSevenInner.R23
import Conjectures.GaussianBeal.QuinticSevenInner.R24
import Conjectures.GaussianBeal.QuinticSevenInner.R25
import Conjectures.GaussianBeal.QuinticSevenInner.R26
import Conjectures.GaussianBeal.QuinticSevenInner.R27
import Conjectures.GaussianBeal.QuinticSevenInner.R28
import Conjectures.GaussianBeal.QuinticSevenInner.R29
import Conjectures.GaussianBeal.QuinticSevenInner.R30
import Conjectures.GaussianBeal.QuinticSevenInner.R31
import Conjectures.GaussianBeal.QuinticSevenInner.R32
import Conjectures.GaussianBeal.QuinticSevenInner.R33
import Conjectures.GaussianBeal.QuinticSevenInner.R34
import Conjectures.GaussianBeal.QuinticSevenInner.R35
import Conjectures.GaussianBeal.QuinticSevenInner.R36
import Conjectures.GaussianBeal.QuinticSevenInner.R37
import Conjectures.GaussianBeal.QuinticSevenInner.R38
import Conjectures.GaussianBeal.QuinticSevenInner.R39
import Conjectures.GaussianBeal.QuinticSevenInner.R40
import Conjectures.GaussianBeal.QuinticSevenInner.R41
import Conjectures.GaussianBeal.QuinticSevenInner.R42
import Conjectures.GaussianBeal.QuinticSevenInner.R43
import Conjectures.GaussianBeal.QuinticSevenInner.R44
import Conjectures.GaussianBeal.QuinticSevenInner.R45
import Conjectures.GaussianBeal.QuinticSevenInner.R46
import Conjectures.GaussianBeal.QuinticSevenInner.R47
import Conjectures.GaussianBeal.QuinticSevenInner.R48

/-!
# (3,5,7) with `N(b) ≤ 1825676` and `N(c) ≤ 524287`

For each sector point `c = x + y i` (`0 ≤ y ≤ x`, `2 ≤ N(c) ≤ 524287`) the helper modules check by
kernel reduction (`decide +kernel`) a sieve of the whole box `|Re b|, |Im b| ≤ 1351` (which holds
every `b` with `N(b) ≤ 1825676`) by cube residues modulo the split primes `p ≡ 1 (mod 12)`,
`p ≤ 337`, with both images of `i`.  The `b` of a solution passes every gate; at 50 points a few
multiples of `c` remain, which contradicts `IsCoprime b c`.  The residue maps and `G33.block` come
from the merged library `Conjectures.GaussianBeal.ResidualNineteen.FinalStep`; the full-box sieve,
the gates, the survivor lists and the assembly are our own (`QuinticSevenInner.Base`, `.Gates`).
-/

namespace QSI

def allL : List Nat := rowsL0 ++ (rowsL1 ++ (rowsL2 ++ (rowsL3 ++ (rowsL4 ++ (rowsL5 ++ (rowsL6 ++ (rowsL7 ++ (rowsL8 ++ (rowsL9 ++ (rowsL10 ++ (rowsL11 ++ (rowsL12 ++ (rowsL13 ++ (rowsL14 ++ (rowsL15 ++ (rowsL16 ++ (rowsL17 ++ (rowsL18 ++ (rowsL19 ++ (rowsL20 ++ (rowsL21 ++ (rowsL22 ++ (rowsL23 ++ (rowsL24 ++ (rowsL25 ++ (rowsL26 ++ (rowsL27 ++ (rowsL28 ++ (rowsL29 ++ (rowsL30 ++ (rowsL31 ++ (rowsL32 ++ (rowsL33 ++ (rowsL34 ++ (rowsL35 ++ (rowsL36 ++ (rowsL37 ++ (rowsL38 ++ (rowsL39 ++ (rowsL40 ++ (rowsL41 ++ (rowsL42 ++ (rowsL43 ++ (rowsL44 ++ (rowsL45 ++ (rowsL46 ++ (rowsL47 ++ (rowsL48 ++ ([])))))))))))))))))))))))))))))))))))))))))))))))))

theorem allRows : ∀ t ∈ allL, RowGood t :=
  fa rowsOK0 (fa rowsOK1 (fa rowsOK2 (fa rowsOK3 (fa rowsOK4 (fa rowsOK5 (fa rowsOK6 (fa rowsOK7 (fa rowsOK8 (fa rowsOK9 (fa rowsOK10 (fa rowsOK11 (fa rowsOK12 (fa rowsOK13 (fa rowsOK14 (fa rowsOK15 (fa rowsOK16 (fa rowsOK17 (fa rowsOK18 (fa rowsOK19 (fa rowsOK20 (fa rowsOK21 (fa rowsOK22 (fa rowsOK23 (fa rowsOK24 (fa rowsOK25 (fa rowsOK26 (fa rowsOK27 (fa rowsOK28 (fa rowsOK29 (fa rowsOK30 (fa rowsOK31 (fa rowsOK32 (fa rowsOK33 (fa rowsOK34 (fa rowsOK35 (fa rowsOK36 (fa rowsOK37 (fa rowsOK38 (fa rowsOK39 (fa rowsOK40 (fa rowsOK41 (fa rowsOK42 (fa rowsOK43 (fa rowsOK44 (fa rowsOK45 (fa rowsOK46 (fa rowsOK47 (fa rowsOK48 (fa0)))))))))))))))))))))))))))))))))))))))))))))))))

theorem covers : ∀ x, x ≤ 724 → allL.contains x = true := by
  decide +kernel

end QSI

theorem Conjectures.GaussianBeal.QuinticSevenInner : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    2 ^ 85 < max (N b ^ 5) (N c ^ 7) →
    N b ≤ 1825676 →
    N c ≤ 524287 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 7) := by
  intro a b c
  dsimp only
  intro _ha _hb hc _hab _hac hbc _hH hB hC hsec
  obtain ⟨x, y, hx, hyx, hhi, hxr, hyi⟩ := QSI.cbox hc hC hsec
  exact QSI.allRows x (List.mem_of_elem_eq_true (QSI.covers x hx)) y hyx hhi a b c hxr hyi hc hbc hB
