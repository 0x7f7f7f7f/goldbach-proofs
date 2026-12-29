import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Words

noncomputable section
open scoped Classical
namespace ACG

variable {A : Type} [Fintype A] [DecidableEq A]

def only (J : Finset A) (w : List A) : Prop := w.toFinset ⊆ J
def numN (N : A → A → Prop) (J : Finset A) (n : ℕ) :=
  Nat.card {w : List A // w.length = n ∧ only J w ∧ normal N w}
def numH (N : A → A → Prop) (n : ℕ) :=
  Nat.card {w : List A // w.length = n ∧ standard N w}
def numC (N : A → A → Prop) (J : Finset A) (n : ℕ) :=
  Nat.card {w : List A // w.length = n ∧ only J w ∧ closed N w}
def coreC (N : A → A → Prop) (S : Finset A) (n : ℕ) :=
  Nat.card {w : List A // w.length = n ∧ w.toFinset = S ∧ closed N w}
def missN (N : A → A → Prop) (S : Finset A) (n : ℕ) :=
  Nat.card {w : List A // w.length = n ∧ ¬ S ⊆ w.toFinset ∧ normal N w}

def matN (N : A → A → Prop) (J : Finset A) : Matrix (↥J) (↥J) ℝ :=
  Matrix.of fun x y => if N x.val y.val then 0 else 1

def GrowthData (N : A → A → Prop) (S : Finset A) : Prop :=
  Poset N ∧ connected N S ∧ universal N S ∧
  3 ≤ S.card ∧ Sᶜ.card ≤ 12 ∧ Fintype.card A ≤ 248 ∧
  (∃ x ∈ S, ¬ N x x) ∧
  ∃ v : (↥S) → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧
    ∀ i, 40 * v i ≤ (matN N S).mulVec v i

def ExpBound (R : ℝ) (f : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, (f n : ℝ) ≤ C * R ^ n

def Tiny (R : ℝ) (f : ℕ → ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < R ∧ ExpBound t f

end ACG
