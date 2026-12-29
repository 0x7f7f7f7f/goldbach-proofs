import Mathlib

noncomputable section
open scoped Classical Matrix
namespace UPEC

abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev RecMat (k : Type) (n m : ℕ) := Matrix (Fin n) (Fin m) k
abbrev Vec (k : Type) (n : ℕ) := Fin n → k

variable {k H : Type} [Field k] [Group H] {n m : ℕ}

def closedSubspace (k : Type) [Field k] {V : Type} [AddCommGroup V] [Module k V]
    (S : Set V) (hz : 0 ∈ S)
    (ha : ∀ {x y : V}, x ∈ S → y ∈ S → x + y ∈ S)
    (hs : ∀ (a : k) {x : V}, x ∈ S → a • x ∈ S) : Submodule k V :=
  ⟨⟨⟨S, ha⟩, hz⟩, hs⟩

def Stable (r : H → Mat k n) (U : Submodule k (Vec k n)) : Prop :=
  ∀ h : H, ∀ v : Vec k n, v ∈ U → (r h).mulVec v ∈ U

def SS (r : H → Mat k n) : Prop :=
  ∀ U, Stable r U → ∃ V, Stable r V ∧ IsCompl U V

def Irr (a : H → Mat k m) : Prop :=
  ∀ U, Stable a U → U = ⊥ ∨ U = ⊤

def HomSpace (r : H → Mat k n) (a : H → Mat k m) : Submodule k (RecMat k n m) := by
  refine closedSubspace k {X | ∀ h, r h * X = X * a h} ?_ ?_ ?_
  · simp
  · intro x y hx hy h
    rw [Matrix.mul_add, Matrix.add_mul, hx h, hy h]
  · intro c x hx h
    rw [Matrix.mul_smul, Matrix.smul_mul, hx h]

omit [Group H] in
theorem mem_homSpace {r : H → Mat k n} {a : H → Mat k m} {x : RecMat k n m} :
    x ∈ HomSpace r a ↔ ∀ h, r h * x = x * a h := Iff.rfl

def Mult (r : H → Mat k n) (a : H → Mat k m) := Module.finrank k (HomSpace r a)

def Dual (τ : H →* H) (a : H →* Mat k m) : H →* Mat k m where
  toFun h := (a ((τ h)⁻¹))ᵀ
  map_one' := by simp
  map_mul' x y := by simp

structure Twist (τ : H →* H) (u : H) : Prop where
  sq (h : H) : τ (τ h) = u * h * u⁻¹
  fix : τ u = u

structure Pair (τ : H →* H) (u : H) (r : H → Mat k n) (c : k) (B : Mat k n) : Prop where
  unit : IsUnit B
  inv (h : H) : (r h)ᵀ * B * r (τ h) = B
  sym : Bᵀ = c • (B * r u)

def Sign (τ : H →* H) (u : H) (a : H → Mat k m) (c : k) : Prop :=
  ∃ B : Mat k m, Pair τ u a c B

def IsomSet (r : H → Mat k n) (B C : Mat k n) : Set (Mat k n) :=
  {x | IsUnit x ∧ (∀ h, x * r h = r h * x) ∧ xᵀ * C * x = B}

def Red (r : H →* Mat k n) : Prop :=
  ∀ N : Submonoid (Mat k n),
    (∀ x ∈ N, x⁻¹ ∈ N ∧ (x - 1) ^ n = 0 ∧
      (∀ p : MvPolynomial (Fin n × Fin n) k,
        (∀ h : H, MvPolynomial.eval (fun i => r h i.1 i.2) p = 0) →
        MvPolynomial.eval (fun i => x i.1 i.2) p = 0)) →
    (∀ (x : Mat k n), x ∈ N → ∀ h : H, r h * x * r (h⁻¹) ∈ N) →
    ∀ x ∈ N, x = 1

def Balance (τ : H →* H) (u : H) (r : H → Mat k n) (ε : k) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ a : H →* Mat k m, Irr a →
    Mult r a = Mult r (Dual τ a) ∧ (Sign τ u a (-ε) → Even (Mult r a))

def Elliptic (τ : H →* H) (u : H) (r : H → Mat k n) (ε : k) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ a : H →* Mat k m, Irr a →
    Mult r a ≠ 0 → Mult r a = 1 ∧ Sign τ u a ε

end UPEC
