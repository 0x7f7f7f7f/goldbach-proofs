import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Feature

noncomputable section
open scoped Classical
namespace MCV

def Canon (c : Cub ℚ) : Prop := Sym c ∧ CubInv c ∧ c ≠ 0

def Testing (c : Cub ℚ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (g : Mat K),
    g.det ≠ 0 → push g (qCub K c) = qCub K c →
    g.det = 1 ∧ ∀ (a b : ℕ) (F : Ten ℚ a b), Inv wt F →
      act g (g⁻¹).transpose (qTen K F) = qTen K F

def cov {a b : ℕ} (F : Ten ℚ a b) (x : Word a) (y : Word b) : P :=
  act gen gen.adjugate.transpose (qTen P F) x y

def AllLarge (c : Cub ℚ) (A : ℕ) : Prop :=
  ∀ (a b : ℕ) (F : Ten ℚ a b), Inv wt F → ∀ k : ℕ, A * (a+b+1) ≤ k →
    ∀ x y, (fun M : Mat ℚ => M.det^k * act M (M⁻¹).transpose F x y) ∈ cubicAlg c

def LeftPlace (c : Cub ℚ) (A : ℕ) : Prop :=
  ∀ (a b : ℕ) (F : Ten ℚ a b), Inv wt F → ∀ k : ℕ, A * (a+b+1) ≤ k →
    ∀ x y, (fun M N : Mat ℚ => M.det^k * act M N F x y) ∈ placeAlg c c True False

def RatGoal (A : ℕ) (c : Cub ℚ) : Prop :=
  ∀ (a b : ℕ) (F : Ten ℚ a b), Inv wt F →
    ∀ k l : ℕ, (k = 0 ∨ A * (a+b+1) ≤ k) →
      (l = 0 ∨ A * (a+b+1) ≤ l) → 0 < k+l →
      ∀ (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27))
        (q : (Fin b ⊕ (Fin l × I)) ≃ Fin (b+l*27)),
        padded F k l p q 1 1 ∈ spanDisjoint c c (a+k*27) (b+l*27) (0 < k) (0 < l)

def detHess (c : Cub ℚ) : Prop := ∃ α : ℚ, α ≠ 0 ∧
  ∀ x : V ℚ, (hess c x).det = α * (form c x x x)^9

end MCV
