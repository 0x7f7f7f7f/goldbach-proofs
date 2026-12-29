import Mathlib

open Finset Real
open scoped Classical
noncomputable section
namespace EU6

abbrev Color (d : ℕ) := Fin d → Bool

def gate (Y Q P : ℕ) (x : ZMod P) : Prop :=
  Y^2000 ≤ x.val ∧ x.val ≤ 2*Y^2000 ∧ x.val % Q = 1

def supp (Y Q P : ℕ) (S : Finset ℕ) : Finset (ZMod P) :=
  ((range P).image fun n : ℕ => (n:ZMod P)).filter fun x => gate Y Q P x ∧ ∃ m ∈ S, m ∣ x.val

structure Side (Y Q P d T : ℕ) where
  D : Color d → Finset ℕ
  v : ZMod P → ℕ
  col : ℕ → Color d
  shape : ∀ i, ∀ m ∈ D i, Y^2000 < m*Y^6 ∧ m*Y^5 ≤ Y^2000 ∧
    ∀ p : ℕ, p.Prime → p ∣ m → Y^20 < p
  size : ∀ i, T ≤ (supp Y Q P (D i)).card ∧ (supp Y Q P (D i)).card ≤ T + Y^7
  vert : ∀ i, ∀ x ∈ supp Y Q P (D i), 0 < v x ∧ v x ≤ Y^1650 ∧
    v x ∣ x.val ∧ col (v x) = i

variable {Y Q P d T : ℕ}

def Side.pts (A : Side Y Q P d T) : Finset (ZMod P) :=
  univ.biUnion fun i => supp Y Q P (A.D i)

def graph (A B : Side Y Q P d T) (n : ZMod P) : Finset (ZMod P) :=
  A.pts.filter fun x => n - x ∈ B.pts

structure Product (Y Q P d T : ℕ) (C : Color d → ℕ) (k : ℕ)
    extends Side Y Q P d T where
  p : ℕ → ℕ
  t : ℕ → ℕ
  h : ℕ → ℕ
  r : ZMod P → ℕ
  dec : ∀ x ∈ toSide.pts, let v' := v x
    x.val = p v' * t v' * r x * h v' ∧
    (p v').Prime ∧ Y^k < p v' ∧ p v' ≤ Y^(k+4) ∧
    (t v').Prime ∧ C (col v') * Y^125 < t v' ∧ t v' ≤ 2 * C (col v') * Y^125 ∧
    (r x).Prime ∧ Y^400 < r x ∧ r x ≤ Y^496 ∧
    0 < h v' ∧ h v' ≤ Y^7 ∧ Nat.Coprime Q (h v')

def Supply : Prop :=
  ∀ (d Q : ℕ) (C : Color d → ℕ), 2 ≤ Q → (∀ i, 0 < C i) →
    (∀ i j, i ≠ j → 4*C i < C j ∨ 4*C j < C i) →
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ Y : ℕ in Filter.atTop, ∀ P : ℕ, P.Prime →
      100*Y^2000 < P → P ≤ 200*Y^2000 →
      let T := ⌊κ*(Y:ℝ)^2000 / log Y⌋₊
      Nonempty (Product Y Q P d T C 1456) ∧ Nonempty (Product Y Q P d T C 1376)

variable {α : Type}

def dev (E : Finset α) (l r : α → ℕ) (R : ℕ → Color d) (i j : Color d) : ℝ :=
  ∑ v ∈ E.image l, |(((E.filter fun e => l e = v ∧ R (r e) = i).card : ℝ) -
    (E.filter fun e => l e = v ∧ R (r e) = j).card)|

def Reg (E : Finset α) (l r : α → ℕ) (L R : ℕ → Color d) (b : ℝ) : Prop :=
  ∀ i j : Color d, dev E l r R i j ≤ b ∧ dev E r l L i j ≤ b

def Mixing : Prop :=
  ∀ (d Q : ℕ) (κ : ℝ), 2 ≤ Q → 0 < κ → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ Y : ℕ in Filter.atTop, ∀ P : ℕ, P.Prime → 100*Y^2000 < P → P ≤ 200*Y^2000 →
      let T := ⌊κ*(Y:ℝ)^2000 / log Y⌋₊
      ∀ A B : Side Y Q P d T, ∃ n : ZMod P,
        c*(Y:ℝ)^2000/(log Y)^2 ≤ ((graph A B n).card : ℝ) ∧
        Reg (graph A B n) A.v (fun x => B.v (n-x)) A.col B.col
          ((Y:ℝ)^2000 / (Y:ℝ)^(1/4:ℝ))

def orient (v : Color d) (f : Fin d → α → ℝ) (x y : α) : Prop :=
  ∀ j : Fin d, if v j then f j x < f j y else f j y < f j x

def Chain (v : Color d) (f : Fin d → α → ℝ) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → orient v f x y ∨ orient v f y x

def Entropy (d : ℕ) (η : ℝ) : Prop :=
  ∀ {α : Type} (S : Finset α) (f : Fin d → α → ℝ) (b : ℕ),
    S.Nonempty →
    (∀ v : Color d, ∃ W : Finset (Finset α), W.card ≤ b ∧
      (∀ t ∈ W, t ⊆ S ∧ Chain v f t) ∧
      ((S \ W.biUnion id).card : ℝ) ≤ η * S.card) →
    (S.card:ℝ) ≤ b * (S.card:ℝ)^(1/100000:ℝ)

def Flow : Prop :=
  ∀ (d : ℕ) (η : ℝ), 0 < d → 0 < η → Entropy d η → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ m : ℕ in Filter.atTop, ∀ {α : Type} (E : Finset α) (l r : α → ℕ)
      (L R : ℕ → Color d), E.card = m →
      Reg E l r L R ((m:ℝ)^(1-1/20000:ℝ)) →
      ∃ j : Fin d, ∃ H ⊆ E, δ*m ≤ (H.card : ℝ) ∧
        let U := H.filter fun e => L (l e) j = R (r e) j
        let V := H.filter fun e => L (l e) j ≠ R (r e) j
        ∀ v : ℕ, (U.filter fun e => l e = v).card = (V.filter fun e => l e = v).card ∧
          (U.filter fun e => r e = v).card = (V.filter fun e => r e = v).card

end EU6
