import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.Real.Sqrt

section
namespace AV787

/-- Reduction to a positive density set of residues. -/
def Projection : Prop :=
  ∀ T : Finset ℤ, T.Nonempty →
    ∃ m : ℕ, 0 < m ∧ Odd m ∧ T.card ≤ m ∧
    ∃ (π : ℤ → ZMod m) (c : ℤ → Fin 2),
      m ≤ 10 * (T.image π).card ∧
      ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, c u = c v →
        u + v = w + w → π u + π v = π w + π w

/-- Independent sets for the ordered midpoint graph. -/
def Free {m : ℕ} (H E : Finset (ZMod m)) (f : ZMod m → ℕ) (B : Finset (ZMod m)) : Prop :=
  B ⊆ H ∧ ∀ u ∈ B, ∀ v ∈ B, u ≠ v → f u = f v →
    ∀ w : ZMod m, u + v = w + w → w ∉ E ∧ (w ∈ H → f w ≤ f u)

def OrderedBound : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop, 0 < m → Odd m →
    ∀ (H : Finset (ZMod m)) (f : ZMod m → ℕ), m ≤ 10 * H.card →
      ∃ B : Finset (ZMod m), Free H ∅ f B ∧ (Real.log (m : ℝ)) ^ 210 ≤ (B.card : ℝ)

end AV787
end

section
noncomputable section

namespace AV787

open Finset

variable {m : ℕ}

def den (P A : Finset (ZMod m)) : ℝ := ((P ∩ A).card : ℝ) / P.card

def hits (P F : Finset (ZMod m)) (v : ZMod m) : ℝ :=
  ((P.filter fun u => ∃ w ∈ F, u + v = w + w).card : ℝ) / P.card

def DensePairs (A F : Finset (ZMod m)) (K : ℝ) : Prop :=
  ∀ W : Finset (ZMod m), W ⊆ A → K < (W.card : ℝ) →
    ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ ∃ w ∈ F, u + v = w + w

/-- The two analytic inputs for the induction, following Korsky §§3-6.
    The level l is an upper bound on a region's complexity. -/
structure Geometry (m r : ℕ) [NeZero m] (K ε : ℝ) where
  region : Finset (ZMod m) → ℝ → Prop
  stable : Finset (ZMod m) → ℝ → Finset (ZMod m) → Prop
  start : region univ 1
  level : ∀ {P l}, region P l → 0 ≤ l
  large : ∀ {P l}, region P l → l ≤ (r : ℝ)^20 → 1 / ε ≤ (P.card : ℝ)
  stabilize : ∀ {P l H E} {δ : ℝ} {n : ℕ}, region P l → l ≤ (r : ℝ)^19 →
    1 / K^r ≤ δ → δ ≤ 1 / K → δ^3 ≤ den P H → den P E ≤ δ * den P H →
    1 ≤ n → n ≤ 2*r → ∀ A : Fin n → Finset (ZMod m), (∀ j, A j ⊆ H) →
    ∃ Q l', region Q l' ∧ l' ≤ l + (r : ℝ)^16 ∧ δ^5 ≤ den Q H ∧
      den Q E ≤ K * δ * den Q H ∧
      ∀ j, δ * den Q H ≤ den Q (A j) → stable Q l' (A j)
  split : ∀ {P l A F}, region P l → l ≤ (r : ℝ)^19 → stable P l A →
    1 / K^(9*r) ≤ den P A → den P F ≤ 2 * den P A → DensePairs A F K →
    (1 / K^5) * den P A ≤ den P F ∧
    ∀ E : Finset (ZMod m), ∃ Q : Fin r → Finset (ZMod m),
      (∀ i, ∃ l', region (Q i) l' ∧ l' ≤ l + (r : ℝ)^12) ∧
      (∀ i, 1 / K^10 ≤ den (Q i) A ∧
        den (Q i) E ≤ K^20 * (den P E + ε) / den P A) ∧
      ∀ i j, i < j → ∀ v ∈ Q j, hits (Q i) F v ≤ K^20 * den P F

def HasModels : Prop :=
  ∀ᶠ r : ℕ in Filter.atTop, ∀ (m : ℕ) [NeZero m], Odd m →
    (r : ℝ)^100 ≤ Real.log (m : ℝ) →
    Nonempty (Geometry m r ((2 : ℝ)^r) (1 / ((2 : ℝ)^r)^(r^2)))

end AV787
end
end

section
namespace AV787

open Finset

def Stable {m : ℕ} (r : ℕ) (ε : ℝ)
    (reg : Finset (ZMod m) → ℝ → Prop)
    (P : Finset (ZMod m)) (l : ℝ) (A : Finset (ZMod m)) : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (Q : ι → Finset (ZMod m)),
    (∀ i, ∃ l', reg (Q i) l' ∧ l' ≤ l + (r : ℝ)^12) →
    (∀ F, |((∑ i, den (Q i) F) / (Fintype.card ι : ℝ)) - den P F| ≤ 10 * ε) →
    (∑ i, |den (Q i) A - den P A|) / (Fintype.card ι : ℝ) ≤ den P A / 10000

def CanStabilize : Prop :=
  ∀ᶠ r : ℕ in Filter.atTop, ∀ (m : ℕ) [NeZero m]
    (reg : Finset (ZMod m) → ℝ → Prop),
    (∀ {P l}, reg P l → 0 ≤ l) →
    (∀ {P l}, reg P l → l ≤ (r : ℝ)^20 → P.Nonempty) →
    let K := (2 : ℝ)^r
    let ε := 1 / K^(r^2)
    ∀ {P l H E} {δ : ℝ} {n : ℕ}, reg P l → l ≤ (r : ℝ)^19 →
      1 / K^r ≤ δ → δ ≤ 1 / K → δ^3 ≤ den P H → den P E ≤ δ * den P H →
      1 ≤ n → n ≤ 2*r → ∀ A : Fin n → Finset (ZMod m), (∀ j, A j ⊆ H) →
      ∃ Q l', reg Q l' ∧ l' ≤ l + (r : ℝ)^16 ∧ δ^5 ≤ den Q H ∧
        den Q E ≤ K * δ * den Q H ∧
        ∀ j, δ * den Q H ≤ den Q (A j) → Stable r ε reg Q l' (A j)

end AV787
end

section
noncomputable section

namespace AV787

open Finset
open scoped Pointwise

variable {m : ℕ} [NeZero m]

def av (S : Finset (ZMod m)) (f : ZMod m → ℝ) : ℝ :=
  (∑ u ∈ S, f u) / (S.card : ℝ)

def smallShift (ε : ℝ) (B C : Finset (ZMod m)) : Prop :=
  C ⊆ B ∧ ∀ v ∈ C, ∀ f : ZMod m → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
    |av B (fun x => f (x+v)) - av B f| ≤ ε/10

def corr (U T : Finset (ZMod m)) (v : ZMod m) : ℝ :=
  ((T.filter fun f => f - v ∈ U).card : ℝ) / T.card

/-- The geometric facts needed for the region construction. -/
structure Frame (m r : ℕ) [NeZero m] (K ε : ℝ) where
  ball : Finset (ZMod m) → ℝ → Prop
  initial : ball univ 1
  level : ∀ {D l}, ball D l → 0 ≤ l
  nonempty : ∀ {D l}, ball D l → D.Nonempty
  symmetric : ∀ {D l}, ball D l → ∀ x ∈ D, -x ∈ D
  large : ∀ {D l}, ball D l → l ≤ (r : ℝ)^20 → 1 / ε ≤ (D.card : ℝ)
  double : ∀ {D l}, ball D l → ball (D.image fun x => x+x) l
  shrink : ∀ {D l}, ball D l → l ≤ (r : ℝ)^20 →
    ∃ C l', ball C l' ∧ l' ≤ l + (r : ℝ)^4 ∧ smallShift ε D C
  concentrate : ∀ {D l U T}, ball D l → l ≤ 2*(r : ℝ)^19 →
    U.Nonempty → T.Nonempty → (U.card : ℝ) ≤ K^3 * T.card →
    1 / K^(10*r) * D.card ≤ ((D.filter fun v => 1 / K^5 ≤ corr U T v).card : ℝ) →
    ∃ W l' z, ball W l' ∧ l' ≤ l + (r : ℝ)^10 ∧ smallShift ε D W ∧
      z ∈ D + D ∧ 1 / K^9 ≤ av T (fun f => den (W.image fun w => z + f + w) U)

def Frame.reg {r : ℕ} {K ε : ℝ} (b : Frame m r K ε) (P : Finset (ZMod m)) (l : ℝ) : Prop :=
  ∃ a D, b.ball D l ∧ P = D.image (fun x => a + x)

def CanSplit : Prop :=
  ∀ᶠ r : ℕ in Filter.atTop, ∀ (m : ℕ) [NeZero m], Odd m →
    let K := (2 : ℝ)^r
    let ε := 1 / K^(r^2)
    ∀ b : Frame m r K ε,
    ∀ {P l A F}, b.reg P l → l ≤ (r : ℝ)^19 → Stable r ε b.reg P l A →
      1 / K^(9*r) ≤ den P A → den P F ≤ 2 * den P A → DensePairs A F K →
      (1 / K^5) * den P A ≤ den P F ∧
      ∀ E : Finset (ZMod m), ∃ Q : Fin r → Finset (ZMod m),
        (∀ i, ∃ l', b.reg (Q i) l' ∧ l' ≤ l + (r : ℝ)^12) ∧
        (∀ i, 1 / K^10 ≤ den (Q i) A ∧
          den (Q i) E ≤ K^20 * (den P E + ε) / den P A) ∧
        ∀ i j, i < j → ∀ v ∈ Q j, hits (Q i) F v ≤ K^20 * den P F

end AV787
end
end

section
noncomputable section
namespace AV787

open Finset
open scoped Pointwise
variable {m : ℕ} [NeZero m]

def goodSums (K : ℝ) (D C U T : Finset (ZMod m)) : Finset (ZMod m) :=
  (D + C).filter fun v => 1 / K^7 ≤ corr U T v

def pairMass (X Y S : Finset (ZMod m)) (w : ZMod m) : ℝ :=
  (((X ×ˢ Y).filter fun e => e.1 + e.2 - w ∈ S).card : ℝ) / ((X.card : ℝ) * Y.card)

def CanSift : Prop :=
  ∀ᶠ r : ℕ in Filter.atTop, ∀ (m : ℕ) [NeZero m],
    let K := (2 : ℝ)^r
    let ε := 1 / K^(r^2)
    ∀ D C U T : Finset (ZMod m), D.Nonempty → C.Nonempty → smallShift ε D C →
      U.Nonempty → T.Nonempty → (U.card : ℝ) ≤ K^3 * T.card →
      1 / K^(10*r) * D.card ≤ ((D.filter fun v => 1 / K^5 ≤ corr U T v).card : ℝ) →
      ∃ X ⊆ D, ∃ Y ⊆ C, X.Nonempty ∧ Y.Nonempty ∧
        (D.card : ℝ) ≤ K^(220*r) * X.card ∧ (C.card : ℝ) ≤ K^(220*r) * Y.card ∧
        3/4 ≤ pairMass X Y (goodSums K D C U T) 0

end AV787
end
end

section
noncomputable section
namespace AV787

def Smp (b c : ℝ) (r : ℕ) : ℕ :=
  ⌈64 * (⌈1 + Real.log (min 1 (c / b))⁻¹⌉₊ : ℕ) /
    ((((1 / 16 : ℝ) / ((1000 * r^2 : ℕ) : ℝ)) / Real.exp 1) / 2) ^ 2⌉₊

def Dim (b c : ℝ) (r : ℕ) : ℕ :=
  ⌈8 * (1 + Real.log 4 + Smp b c r * Real.log (((2 : ℝ)^r)^(250*r)))⌉₊ + 1

def HasScales : Prop :=
  ∀ᶠ r : ℕ in Filter.atTop,
    let K := (2 : ℝ)^r
    ∀ (b c : ℝ), 0 < b → 0 < c → b ≤ 2 * K^(220*r) * c →
      ((Dim b c r : ℕ) : ℝ) ≤ (r : ℝ)^9 ∧
      (1 / K^(300*r) + 2 * (1 / 2 : ℝ)^(1000*r^2)) * Real.sqrt (b/c) ≤ 1/8
end AV787
end
end
