import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Descent

noncomputable section
open scoped Classical
open Matrix
namespace MCV

structure StarAct (ι : Type) [Fintype ι] [DecidableEq ι] where
  ρ : Mat ℚ → Matrix ι ι ℚ
  one : ρ 1 = 1
  mul : ∀ A B, ρ (A * B) = ρ A * ρ B
  trans : ∀ A, ρ A.transpose = (ρ A).transpose

abbrev Slots (n : ℕ) := Fin n → Word 3

def block (n : ℕ) (A : Mat ℚ) : Matrix (Slots n) (Slots n) ℚ :=
  Matrix.of fun u v => ∏ i, liftMat A (u i) (v i)

def tower (n : ℕ) (c : Cub ℚ) : Slots n → ℚ := fun u => ∏ i, c (u i)

def Represents (q : Func) : Prop :=
  ∃ (ι : Type) (_fin : Fintype ι) (_dec : DecidableEq ι) (R : StarAct ι)
    (u v : ι → ℚ), ∀ A, q A = u ⬝ᵥ (R.ρ A *ᵥ v)

def DetPower (c : Cub ℚ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ detF ^ h ∈ cubicAlg c

def DualPower (c : Cub ℚ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ detF ^ h ∈ cubicAlg c ∧
    ∀ z : Word 3, (fun A : Mat ℚ => A.det ^ h * push (A⁻¹).transpose c z) ∈ cubicAlg c

end MCV
