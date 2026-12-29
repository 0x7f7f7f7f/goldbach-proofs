import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common

noncomputable section
open scoped Classical Matrix
namespace UPEC

variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}

def eps (k : Type) [Field k] (n : ℕ) : k := (-1 : k) ^ (n - 1)

def pin (k : Type) [Field k] (n : ℕ) : Mat k n := Matrix.of (fun i j : Fin n =>
  if i.val + j.val + 1 = n then (-1 : k) ^ i.val else 0)

def theta (x : Mat k n) : Mat k n := pin k n * (x⁻¹)ᵀ * (pin k n)⁻¹

def act (H : Subgroup Γ) (g : Γ) (x : Mat k n) := if g ∈ H then x else theta x

structure IndexData (H : Subgroup Γ) (s : Γ) (τ : H →* H) (u : H) : Prop where
  out : s ∉ H
  cover (g : Γ) : g ∈ H ∨ g * s⁻¹ ∈ H
  conj (h : H) : (τ h : Γ) = s * (h : Γ) * s⁻¹
  square : (u : Γ) = s * s

variable {H : Subgroup Γ} {s : Γ} {τ : H →* H} {u : H}

theorem IndexData.twist (d : IndexData H s τ u) : Twist τ u := by
  constructor
  · intro h
    apply Subtype.ext
    simp only [d.conj, Subgroup.coe_mul, Subgroup.coe_inv, d.square]
    group
  · apply Subtype.ext
    rw [d.conj, d.square]
    group

structure ExtData (τ : H →* H) (u : H) (r : H →* Mat k n) (S : Mat k n) : Prop where
  unit : IsUnit S
  comm (h : H) : r (τ h) * S = S * theta (r h)
  sq : S * theta S = r u

def form (S : Mat k n) := (S * pin k n)⁻¹

structure ParamAlg (r : H →* Mat k n) (P : Γ → Mat k n) : Prop where
  unit (g : Γ) : IsUnit (P g)
  res (h : H) : P h = r h
  mul (g h : Γ) : P (g * h) = P g * act H g (P h)

def Inter (H : Subgroup Γ) (P Q : Γ → Mat k n) : Set (Mat k n) :=
  {x | IsUnit x ∧ ∀ g, x * P g = Q g * act H g x}

def Param (K : Type) [Field K] [Algebra K k] [TopologicalSpace Γ] [TopologicalSpace k]
    {ι : Type} (I : ι → Subgroup Γ) (r : H →* Mat k n) (P : Γ → Mat k n) : Prop :=
  Red r ∧ (∀ g, IsUnit (P g)) ∧ (∀ h : H, P h = r h) ∧
  (∀ g h, P (g * h) = P g * act H g (P h)) ∧
  (∀ i j : Fin n, Continuous (fun g => P g i j)) ∧
  (∃ L : Subalgebra K k, FiniteDimensional K L ∧
    ∀ (g : Γ) (i j : Fin n), P g i j ∈ L) ∧
  Set.Finite {i : ι | ∃ g ∈ I i, g ∉ H ∨ P g ≠ 1}

theorem Param.alg {K : Type} [Field K] [Algebra K k] [TopologicalSpace Γ] [TopologicalSpace k]
    {ι : Type} {I : ι → Subgroup Γ} {r : H →* Mat k n} {P : Γ → Mat k n}
    (h : Param K I r P) : ParamAlg r P :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

end UPEC
