import Mathlib

/-! Prime factor shares and the rectangular columns seen by the arithmetic estimates. -/
namespace AdjacentPair.Shares
open Finset MeasureTheory
noncomputable section
open scoped Classical

/-- The marked factors appear in increasing order. The complement is nonempty. -/
structure Column where
  n : ℕ
  lo : Fin n → ℚ
  hi : Fin n → ℚ
  price : ℝ

def Column.contains (c : Column) (x : Fin c.n → ℝ) : Prop :=
  ∀ i, (c.lo i : ℝ) ≤ x i ∧ x i ≤ c.hi i

/-- The second pile is indexed by t. -/
def long {n : ℕ} (δ : ℝ) (t : Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  let w := ∑ i, x i
  let v := ∑ i ∈ t, x i
  let j := 2 * w - 1
  let h := v - j
  5 / 9 + δ ≤ w ∧ w + δ ≤ 23 / 36 ∧ δ ≤ h ∧ h + δ ≤ 1 / 6 ∧
    v + δ ≤ 11 / 36 ∧ j + 3 * v - 1 + δ ≤ 1 / 9 ∧
    j + δ ≤ w - v ∧ ∀ i ∈ t, h + δ ≤ x i

def admitted (δ : ℝ) (c : Column) : Prop :=
  1 ≤ c.n ∧ c.n ≤ 5 ∧ (∀ i, 0 < c.lo i ∧ c.lo i < c.hi i ∧ c.hi i < 1) ∧
    ((∀ x, c.contains x → 2 * (∑ i, x i) + δ ≤ 1 + 1 / 9) ∨
      ∃ t : Finset (Fin c.n), t.Nonempty ∧ t ≠ univ ∧ ∀ x, c.contains x → long δ t x)

def marks (c : Column) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∑ t : Fin c.n ↪o Fin k, if c.n < k ∧ c.contains (x ∘ t) then 1 else 0

def score (cs : List Column) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  1 + (cs.map (fun c => c.price * marks c x)).sum

def complete {d : ℕ} (z : Fin d → ℝ) : Fin (d+1) → ℝ :=
  Fin.snoc z (1 - ∑ i, z i)

def domain (s : ℝ) (d : ℕ) : Set (Fin d → ℝ) :=
  {z | StrictMono (complete z) ∧ ∀ i, s < complete z i}

def mass (s : ℝ) (cs : List Column) (d : ℕ) : ℝ :=
  ∫ z : Fin d → ℝ in domain s d, |score cs (complete z)| / ∏ i, complete z i

def total (s : ℝ) (cs : List Column) : ℝ :=
  ∑ d ∈ Icc 1 8, mass s cs d

def Witness : Prop :=
  ∃ (cs : List Column) (δ : ℝ), 0 < δ ∧ (∀ c ∈ cs, admitted δ c) ∧
    ∀ s ∈ Set.Ioo (1/9 - δ) (1/9), total s cs < 1

theorem sum_complete {d : ℕ} (z : Fin d → ℝ) : ∑ i, complete z i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [complete]

theorem score_nil {k : ℕ} (x : Fin k → ℝ) : score [] x = 1 := by simp [score]

theorem score_cons (cs : List Column) (c : Column) {k : ℕ} (x : Fin k → ℝ) :
    score (c :: cs) x = c.price * marks c x + score cs x := by
  simp [score]
  ring

theorem marks_eq_zero (c : Column) {k : ℕ} (x : Fin k → ℝ) (h : k ≤ c.n) :
    marks c x = 0 := by simp [marks, not_lt.mpr h]

theorem score_prime {δ : ℝ} (cs : List Column) (hcs : ∀ c ∈ cs, admitted δ c)
    (x : Fin 1 → ℝ) : score cs x = 1 := by
  unfold score
  rw [List.sum_eq_zero (fun z hz => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
    rw [marks_eq_zero c x (hcs c hc).1, mul_zero]), add_zero]

end
end AdjacentPair.Shares
