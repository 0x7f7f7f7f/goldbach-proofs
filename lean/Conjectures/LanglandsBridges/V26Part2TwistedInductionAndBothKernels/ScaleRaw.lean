import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Setup

/-! Coordinates and hypotheses before normalizing the last summand of
the quadratic form. -/

noncomputable section
namespace TJ
open LiuInert LiuInert.Inert

namespace Input

variable {k : Type} [NontriviallyNormedField k] {n : ℕ}

def quad (d : k) (x : P k n) : k := (∑ i, x (e i) * x (f i)) + d*x Inert.z^2

def polar (d : k) (x y : P k n) : k := quad d (x+y) - quad d x - quad d y

def picked (hn : 2 ≤ n) (x : P k n) : Prop :=
  ∀ i, i ≠ e (hi hn) → i ≠ f (hi hn) → i ≠ Inert.z → x i = 0

def cut (L : P k n →ₗ[k] k) : Set (P k n) :=
  {x | (∀ i, grade n n i ≠ n → x i = 0) ∧ L x = 0}

def pg (hn : 2 ≤ n) : I n → ℕ :=
  let p := fun i : J n => if i = hi hn then n else i.val/2
  Sum.elim p (Sum.elim (fun j => 2*n-p j) (fun _ => n))

end Input

structure Raw (k G : Type) [NontriviallyNormedField k] [Group G] (n : ℕ) where
  hn : 2 ≤ n
  q : ℕ
  ord : k → ℤ
  π : k
  d : k
  ψ : k → ℂ
  hq : 2 ≤ q
  hd : d ≠ 0
  hp : π ≠ 0
  ho : ord π = 1
  na : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖
  norm : ∀ x : k, x ≠ 0 → ‖x‖ = (q : ℝ)^(-ord x)
  reps : IFreq.Reps k q
  add : ∀ x y, ψ (x+y) = ψ x * ψ y
  zero : ψ 0 = 1
  nontriv : ∃ x, ψ x ≠ 1
  eps : ∃ ε : ℝ, 0 < ε ∧ ∀ x, ‖x‖ < ε → ψ x = 1
  g : G →* M k n
  L : P k n →ₗ[k] k
  H : Subgroup G
  gi : Function.Injective g
  hg : ∀ X : M k n, X ∈ Set.range g ↔
    X.det = 1 ∧ ∀ x, Input.quad d (X.mulVec x) = Input.quad d x
  htail : ∀ i : J n, i ≠ hi hn → L (std (e i)) = 0 ∧ L (std (f i)) = 0
  hL : ∃ x, Input.picked hn x ∧ L x ≠ 0
  hZ : ∀ x ∈ Input.cut L, (∀ y ∈ Input.cut L, Input.polar d x y = 0) → x = 0
  hs : ∀ a, a ∈ H ↔ (∀ x ∈ Input.cut L, (g a).mulVec x ∈ Input.cut L) ∧
    (∀ x, (∀ y ∈ Input.cut L, Input.polar d x y = 0) → (g a).mulVec x = x) ∧
    ((2 : k) = 0 → Even (g a - 1).rank)
  α : Fin (n-1) → ℂ
  z : ℂ
  s : ℂ
  αne : ∀ i, α i ≠ 0
  zne : z ≠ 0
  sign : s = 1 ∨ s = -1

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}

namespace Raw
variable (R : Raw k G n)

abbrev Q : Inert.P k n → k := Input.quad R.d
abbrev pick : Inert.P k n → Prop := Input.picked R.hn

def P (a : G) : Prop := ∀ i j, Input.pg R.hn j < Input.pg R.hn i → R.g a i j = 0
abbrev N : G → Prop := U R.g
abbrev B : G → Prop := Flag.upper R.g

def ad (x : Inert.P k n) : Spin.M2 k :=
  !![x Inert.z, x (e (hi R.hn))/R.d; x (f (hi R.hn)), -x Inert.z]

def spin (a : G) (s c : ℂ) : Prop :=
  ∃ D : Spin.M2 k, D.det ≠ 0 ∧ c = s ^ R.ord D.det ∧
    ∀ x, R.pick x → D * R.ad x = R.ad ((R.g a).mulVec x) * D

def ζ (a : G) : ℂ :=
  R.ψ ((∑ i : Fin (n-1), R.g a (e ⟨i.val, by omega⟩) (e ⟨i.val+1, by omega⟩)) +
    R.L (fun j => R.g a j (f ⟨n-1, by have := R.hn; omega⟩)))

def A (z₀ : ℂ) (a : G) : ℂ :=
  (z₀ / (Real.sqrt R.q : ℂ)^3) ^ R.ord (R.g a (e (lo R.hn)) (e (lo R.hn))) *
    ∏ i : Fin (n-1), (R.α i / (R.q : ℂ)^(2*n-2*i.val-1)) ^ R.ord (blockDet R.g a i)

def D (a : G) : ℂ :=
  ∏ i : Fin (n-1), (R.α i / (R.q : ℂ)^(n-1-i.val)) ^
    R.ord (R.g a (e (Inert.tail i)) (e (Inert.tail i)))

def near (a : G) (ε : ℝ) : Prop := ∀ i j, ‖(R.g a - 1) i j‖ < ε
end Raw

structure Bridge (R : Raw k G n) (D : Setup k G n) : Prop where
  H : D.H = R.H
  q : D.q = R.q
  ord : D.ord = R.ord
  α : D.α = R.α
  z : D.z₀ = R.z
  s : D.s = R.s
  par : ∀ a, a ∈ D.parG ↔ R.P a
  un : ∀ a, a ∈ D.un ↔ R.N a
  upper : ∀ a, Flag.upper D.g a ↔ R.B a
  spin : ∀ a s c, Spin.value 1 (Spin.block D.hn (D.g a)) D.ord s c ↔ R.spin a s c
  xi : ∀ a, D.xi a = R.ζ a
  entry : ∀ a i j, D.g a (e i) (e j) = R.g a (e i) (e j)
  near : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a, D.near a δ → R.near a ε
  near' : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a, R.near a δ → D.near a ε
  iso : (∃ x, R.pick x ∧ R.L x = 0 ∧ x ≠ 0 ∧ R.Q x = 0) →
    ∃ x, (∀ i, i ≠ e (hi D.hn) → i ≠ f (hi D.hn) → i ≠ Inert.z → x i = 0) ∧
      D.L x = 0 ∧ x ≠ 0 ∧ Inert.Q x = 0

end TJ
