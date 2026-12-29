import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitFrameDefs

/-! Interfaces for the split Iwahori calculation. -/

namespace LiuSplit

noncomputable section

open LiuInert.Inert (Scale)

variable {n q : ℕ} {k H : Type} [NontriviallyNormedField k] [Group H]
  {ord : k → ℤ} {π : k}

def Dominant (d : Fin n → ℤ) : Prop := (∀ i, 0 ≤ d i) ∧ Antitone d

/-- Compare pivot columns, scanning rows from the bottom. -/
def Before (w' w : Equiv.Perm (Idx n)) : Prop :=
  ∃ r, pos (w.symm r) < pos (w'.symm r) ∧ ∀ l, pos r < pos l → w'.symm l = w.symm l

def IwFixed (g : H →* Mat k n) (u : H → ℂ) : Prop :=
  ∀ a, Iw g a → rt a u = u

def avg {m : ℕ} (a : Fin m → H) (u : H → ℂ) : H → ℂ :=
  (m : ℂ)⁻¹ • ∑ j, rt (a j) u

def spec (α : Fin n → ℂ) (w : Equiv.Perm (Idx n)) (d : Fin n → ℤ) : ℂ :=
  ∏ i, α i ^ (Sum.elim d (-d) (w.symm (e i)))

def Calc (_s : Scale k q ord π) (g : H →* Mat k n) : Prop :=
  ∀ (d : Fin n → ℤ), Dominant d → ∃ (m : ℕ) (a : Fin m → H), 0 < m ∧
    ∀ α, (∀ i, α i ≠ 0) → ∀ u, PS g q ord α u → IwFixed g u →
      IwFixed g (avg a u) ∧
      ∀ w h, Signed w → TriFrame (g h) w →
        (∀ w' h', Signed w' → TriFrame (g h') w' → Before w' w → u h' = 0) →
        ∃ c : ℝ, 0 < c ∧ avg a u h = (c : ℂ) * spec α w d * u h

def Detection (_s : Scale k q ord π) (g : H →* Mat k n) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {α : Fin n → ℂ}
    {ρ : H →* Module.End ℂ V} {W : Submodule ℂ (H → ℂ)} {p : (H → ℂ) →ₗ[ℂ] V},
    Presents g q ord α ρ W p → ∀ v : V, v ≠ 0 → ∃ u ∈ W, p u ≠ 0 ∧ IwFixed g u

end

end LiuSplit
