import Mathlib

namespace TothAddCorrProof
noncomputable section
open scoped Classical

abbrev YSeq := ℕ → ℝ

def sortSeq (x : YSeq) (n : ℕ) : ℝ :=
  sSup {t : ℝ | 0 < t ∧ ∃ e : Fin (n + 1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}

def splitMergeK (f : YSeq → ℝ) (x : YSeq) : ℝ :=
  ∑' i, ∑' j, x i * x j * (if i = j then
    ∫ t in (0 : ℝ)..1, f (sortSeq (fun k => if k = 0 then t * x i else if k - 1 = i then (1 - t) * x i else x (k - 1)))
    else f (sortSeq (fun k => if k = i then x i + x j else if k = j then 0 else x k)))

def semiH (t : ℝ) (f : YSeq → ℝ) (x : YSeq) : ℝ :=
  Real.exp (-t) * ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f) x

def addF (g : ℝ → ℝ) (x : YSeq) : ℝ :=
  ∑' i, x i * g (x i)

def corrKernel (g h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (max x (1 - x))..1,
    (g x - g y) * (h x - h y) * Real.exp (-2 * t * x * y)

def snExpect {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), f σ) / (n.factorial : ℝ)

def snTransp {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, f (σ * Equiv.swap i j)) / ((n : ℝ) ^ 2)

def snSemi {n : ℕ} (t : ℝ) (f : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  Real.exp (-t) * ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (snTransp^[j] f) σ

def cycleCount {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun c : Equiv.Perm (Fin n) => c ∈ σ.cycleFactorsFinset ∧ c.support.card = k).card

def snAddF {n : ℕ} (g : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) / (n : ℝ)) * g ((k : ℝ) / (n : ℝ)) * (cycleCount k σ : ℝ)

def snCov {n : ℕ} (t : ℝ) (g h : ℝ → ℝ) : ℝ :=
  snExpect (n := n) (fun σ =>
    (snAddF (n := n) g σ - snExpect (n := n) (snAddF (n := n) g)) *
    (snSemi (n := n) t (snAddF (n := n) h) σ - snExpect (n := n) (snAddF (n := n) h)))

end
end TothAddCorrProof
