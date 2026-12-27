import Mathlib

section
namespace HqqTwin
noncomputable section

/-- The primes in the two rational square classes of the simultaneous equations. -/
structure Pair (p q : ℕ) : Prop where
  pp : p.Prime
  qp : q.Prime
  lp : 25 < p
  lq : 25 < q
  p8 : p % 8 = 5
  q8 : q % 8 = 3
  nonsq : ¬IsSquare (q : ZMod p)

def Joint (r k : ℚ) : Prop :=
  ∃ t z y : ℚ, y ≠ 0 ∧ t^2 + 1 = r * z^2 ∧ t^2 - 1 = k * y^2

def Quartic (p q : ℕ) : Prop :=
  ∃ u v : ℚ, u ≠ 0 ∧ v ≠ 0 ∧ 1 - u^4 = (p : ℚ) * q * v^2

def Slopes (r x : ℚ) : Prop :=
  1 + r*x^2 ≠ 0 ∧ Joint r ((1+r*x^2)/2)

/-- Arbitrarily large finite rows of slopes whose difference sets have
positive relative size. The integer K need not be uniform in p. -/
def Rows (p : ℕ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ N₀ : ℕ, ∃ N a : ℕ, ∃ C : Finset ℤ,
    N₀ ≤ N ∧ 0 < a ∧ a ≤ N ∧
    (∀ b ∈ C, |b| ≤ N ∧ Slopes (p : ℚ) ((b : ℚ)/a)) ∧
    N ≤ K * ((C ×ˢ C).image (fun z => z.1 - z.2)).card

def Lambda (r l : ℚ) : Prop :=
  ∃ u : ℚ, 1-r*u^2 ≠ 0 ∧ l = 1/(1-r*u^2)

def Simple (r x : ℚ) : Prop :=
  ∃ u : ℚ, 1-r*u^2 ≠ 0 ∧ x = u/(1-r*u^2)

def Delta (r t : ℚ) : Prop :=
  ∃ a b c d : ℚ, Slopes r a ∧ Slopes r b ∧ Slopes r c ∧ Slopes r d ∧
    t = (a-b)-(c-d)

def Scale (r x : ℚ) : Prop :=
  ∃ l t u : ℚ, Lambda r l ∧ Delta r t ∧ Delta r u ∧ x = r*l*t*u

def Spread (r x : ℚ) : Prop :=
  ∃ a b u v l : ℚ, Simple r a ∧ Simple r b ∧ Scale r u ∧ Scale r v ∧ Lambda r l ∧
    x = a+b+u+l*v

def Test (r w : ℚ) : Prop :=
  w^2-r ≠ 0 ∧ Spread r (8*(1-1/(w^2-r)))

end
end HqqTwin
end

section
namespace HqqTwin
noncomputable section
open WeierstrassCurve Affine

def model : Affine ℚ := ⟨0,0,0,4,0⟩

abbrev A : Affine ℂ := model⁄ℂ
abbrev APt := A.Point

lemma model_eq : A = (⟨0,0,0,4,0⟩ : Affine ℂ) := by
  simp [A, model, Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map]

instance model_smooth : A.IsElliptic := by
  rw [model_eq]
  constructor
  norm_num [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, isUnit_iff_ne_zero]

lemma smooth_iff {x y : ℂ} : A.Nonsingular x y ↔ y^2 = x^3 + 4*x := by
  rw [← A.equation_iff_nonsingular, equation_iff, model_eq]
  simp

def cusp : APt := .some 2 4 (smooth_iff.mpr (by norm_num))

def action (g : ℂ ≃+* ℂ) : APt →+ APt :=
  Affine.Point.map (W' := model) g.toRatAlgEquiv.toAlgHom

lemma action_some (g : ℂ ≃+* ℂ) (x y : ℂ) (h : A.Nonsingular x y) :
    action g (.some x y h) = .some (g x) (g y) (smooth_iff.mpr (by
      simpa only [map_pow, map_mul, map_add, map_ofNat] using congrArg g (smooth_iff.mp h))) :=
  rfl

def Trace (p q : ℕ) : Prop :=
  ∃ a b : ℂ, a^2 = p ∧ b^2 = -(q : ℂ) ∧
    ∃ Z T : APt, (T = cusp ∨ T = -cusp) ∧
      ∀ g : ℂ ≃+* ℂ, g b = b →
        (g a = a → action g Z = Z) ∧ (g a = -a → Z + action g Z = T)

end
end HqqTwin
end
