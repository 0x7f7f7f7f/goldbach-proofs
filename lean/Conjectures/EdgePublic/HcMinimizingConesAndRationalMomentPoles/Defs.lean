import Mathlib

noncomputable section
namespace ConeGF

abbrev N (r : ℕ) := Fin r → ℕ
abbrev E (r : ℕ) := Fin r → ℝ
variable {r : ℕ}

def X (n : N r) (i : Fin r) : ℝ := n i
def Q (r : ℕ) := {x : E r | ∀ i, 0 ≤ x i}
def L (w : N r) (D : ℕ) (x : E r) := (∑ i, (w i : ℝ) * x i) / D
def B (p K : ℕ) (x : E r) (u : Fin r × Fin K) := x u.1 / (p:ℝ)^u.2.val
def face (w : N r) (n : N r) := ∀ i, w i = 0 → n i = 0
def piece (p K : ℕ) (H : E r → ℝ) :=
  ∀ x ∈ Q r, ∃ v : Fin r → ℚ, ∀ y ∈ Q r,
    (∀ i j, B p K x i ≤ B p K x j → B p K y i ≤ B p K y j) →
    H y = ∑ i, (v i : ℝ)*y i
def comb {k : ℕ} (u : Fin k → N r) (z : Fin k → ℝ) (i : Fin r) :=
  ∑ j, z j * X (u j) i
def flat {k : ℕ} (w : N r) (D : ℕ) (H : E r → ℝ) (c : ℚ) (u : Fin k → N r) :=
  (∀ j, face w (u j)) ∧ Function.Injective (comb u) ∧
  ∀ z : Fin k → ℝ, (∀ j, 0 ≤ z j) → H (comb u z) = (c : ℝ) * L w D (comb u z)
def cover (w : N r) (H : E r → ℝ) :=
  ∃ (b : ℕ) (k : Fin b → ℕ) (v : (j : Fin b) → Fin (k j) → N r) (P : Fin b → Finset (N r)),
    (∀ j, Function.Injective (comb (v j)) ∧ (∀ l, face w (v j l)) ∧
      (∀ z : Fin (k j) → ℝ, (∀ l, 0 ≤ z l) →
        H (comb (v j) z) = ∑ l, z l * H (X (v j l))) ∧
      (∀ n, n ∈ P j ↔ (∃ z : Fin (k j) → ℝ,
        (∀ l, 0 ≤ z l ∧ z l < 1) ∧ X n = comb (v j) z))) ∧
    ∀ n, face w n → ∃ j, ∃ e ∈ P j, ∃ z : Fin (k j) → ℕ,
      ∀ i, n i = e i + ∑ l, z l * v j l i
def V (p K : ℕ) (m : N r → ℤ) (n : N r) :=
  ((List.range (Finset.univ.sup n)).map (fun t => m (fun i =>
    ((List.range K).filter (fun a => decide ((t+1) * p^a < n i))).length))).sum
def tail (μ : N r → ℝ) (n : N r) := ∑' y, if n ≤ y then μ y else 0
def moment (w : N r) (D q : ℕ) (μ : N r → ℝ) (s : ℝ) (n : N r) :=
  μ n * (q : ℝ) ^ (s * L w D (X n))
def bounds (w : N r) (D q : ℕ) (μ : N r → ℝ) (c : ℚ) (a : ℕ) :=
  ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ s : ℝ, (c:ℝ)-δ < s → s < (c:ℝ) →
    Summable (moment w D q μ s) ∧
    ((∑' n, moment w D q μ s n) * ((c:ℝ)-s)^a ≤ C) ∧
    1 ≤ C * (∑' n, moment w D q μ s n) * ((c:ℝ)-s)^a
def mono (z : E r) (n : N r) := ∏ i, (z i)^(n i)
def wt (w n : N r) := ∑ i, w i * n i
def dirOK (p K : ℕ) (n v : N r) :=
  (∀ i, n i = 0 → v i = 0) ∧
  (∀ i j, B p K (X n) i ≤ B p K (X n) j → B p K (X v) i ≤ B p K (X v) j) ∧
  (∀ i, p^K ∣ v i)
def law (p K q : ℕ) (H : E r → ℝ) (μ : N r → ℝ) :=
  (∀ n, ∃ x : ℚ, μ n = x) ∧
  ∀ n v, v ≠ 0 → dirOK p K n v →
    (∃ x : ℚ, (q : ℝ) ^ (-H (X v)) = x) ∧
    μ (n+v) = μ n * (q : ℝ) ^ (-H (X v))

end ConeGF
