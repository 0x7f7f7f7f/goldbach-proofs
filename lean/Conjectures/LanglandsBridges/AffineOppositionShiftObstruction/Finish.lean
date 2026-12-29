import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.SevenBridge
import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.EightBridge
import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.Residue
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.ETable
import Mathlib.Algebra.CharP.Algebra

noncomputable section
namespace Shift
open ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {k : Type} [Field k]

def Cases (p r n : ℕ) : Prop :=
  (p = 2 ∧ r = 2 ∧ n = 6) ∨ (p = 5 ∧ r = 8 ∧ n = 120)

theorem bound (hp : Cases p r n) (ha : Good p a) (i : Fin n) :
    (wt a i : ℤ) < ((p * (p+1) : ℕ) : ℤ) := by
  rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact Int.ofNat_lt.mpr (g_wt_lt ha i)
  · exact Int.ofNat_lt.mpr (e_wt_lt ha i)

theorem finish [CharP k p] (hp : Cases p r n) (ha : Good p a) (y : Slot r n → LaurentSeries k)
    (hy : Generic ((p * (p+1) : ℕ) : ℤ) 1 (fun i => ht (root a i)) y)
    (g : List (Bool × Fin n × LaurentSeries k)) (d : ℤ)
    (hd : d % ((p * (p+1) : ℕ) : ℤ) = ((p * (p+1) : ℕ) : ℤ) - 1)
    (hz : Generic ((p * (p+1) : ℕ) : ℤ) d (fun i => ht (root a i))
      (Matrix.vecMul y (g.map (signed a p)).prod)) : False := by
  have : CharP (LaurentSeries k) p := charP_of_injective_ringHom (algebraMap k (LaurentSeries k)).injective p
  rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact Seven.no_shift ha y hy g d hd hz g_step_mask
  · exact Eight.no_shift ha (e_wt_lt ha) y hy g d hd hz

end Shift
