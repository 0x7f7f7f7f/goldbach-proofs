import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitDepth

/-! Adapted ordered frames. A signed permutation records only the support
of a frame and need not itself have determinant one. -/

namespace LiuSplit

open LiuInert.Inert (Scale)

variable {k H : Type} [NontriviallyNormedField k] [Group H] {n q : ℕ}
  {ord : k → ℤ} {π : k}

def Signed (w : Equiv.Perm (Idx n)) : Prop := ∀ i, w (opp i) = opp (w i)

def TriFrame (A : Mat k n) (w : Equiv.Perm (Idx n)) : Prop :=
  ∀ i j, pos (w j) < pos i → A i j = 0

def shear (i j : Idx n) (t : k) : Mat k n :=
  1 + Matrix.single i j t - Matrix.single (opp j) (opp i) t

def HasShear (g : H →* Mat k n) : Prop :=
  ∀ i j : Idx n, i ≠ j → i ≠ opp j → ∀ t : k, ∃ a : H, g a = shear i j t

def Eliminates (s : Scale k q ord π) (g : H →* Mat k n) : Prop :=
  ∀ (x : Fin n → ℝ) (h : H), ∃ (a : H) (w : Equiv.Perm (Idx n)),
    a ∈ level s g x ∧ Signed w ∧ TriFrame (g (h*a)) w

def UnitUpper (g : H →* Mat k n) (w : Equiv.Perm (Idx n)) (a : H) : Prop :=
  (∀ i j, pos (w j) < pos (w i) → g a i j = 0) ∧ ∀ i, ‖g a i i‖ = 1

end LiuSplit
