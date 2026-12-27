module

public import Mathlib

public section

noncomputable section

namespace Arbor

inductive Shape : Type
  | node (n : ℕ) (child : Fin n → Shape)

inductive Signed : Type
  | node (n : ℕ) (dir : Fin n → Bool) (child : Fin n → Signed)

def Signed.shape : Signed → Shape
  | .node n _ c => .node n (fun i => (c i).shape)

def Shape.edges : Shape → ℕ
  | .node n c => n + ∑ i : Fin n, (c i).edges

def avg {W : Type*} [Fintype W] (f : W → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card W

def step {W : Type*} [Fintype W] (K : W → W → ℝ) (s : Bool) (f : W → ℝ) (x : W) : ℝ :=
  avg (fun y => (1 + if s then K x y else K y x) * f y)

def msg {W : Type*} [Fintype W] (K : W → W → ℝ) : Signed → W → ℝ
  | .node n d c => fun x => ∏ i : Fin n, step K (d i) (msg K (c i)) x

def skew {W : Type*} (A : W → W → Prop) (x y : W) : ℝ := by
  classical
  exact (if A x y then 1 else 0) - (if A y x then 1 else 0)

def Holds {V W : Type*} (D : V → V → Prop) (A : W → W → Prop) (f : V → W) : Prop :=
  ∀ u v, D u v → A (f u) (f v)

def Respects {V : Type*} (T : SimpleGraph V) (S : Finset V) (D : V → V → Prop) : Prop :=
  (∀ u v, D u v → u ∈ S ∧ v ∈ S ∧ T.Adj u v) ∧
  (∀ u ∈ S, ∀ v ∈ S, T.Adj u v → (D u v ↔ ¬ D v u))

def Depends {V W : Type*} (S : Finset V) (g : (V → W) → ℝ) : Prop :=
  ∀ f h, (∀ v ∈ S, f v = h v) → g f = g h

inductive Layout {V : Type*} (T : SimpleGraph V) : Shape → V → Finset V → Prop
  | node {n : ℕ} {c : Fin n → Shape} {r : V} {S : Finset V}
      (u : Fin n → V) (B : Fin n → Finset V)
      (hr : r ∈ S) (hu : ∀ i, u i ∈ B i) (ha : ∀ i, r ∉ B i)
      (hb : ∀ i, B i ⊆ S)
      (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
      (hc : ∀ x ∈ S, x ≠ r → ∃ i, x ∈ B i)
      (he : ∀ i, ∀ x ∈ B i, T.Adj r x ↔ x = u i)
      (hn : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, ¬ T.Adj x y)
      (sub : ∀ i, Layout T (c i) (u i) (B i)) :
      Layout T (.node n c) r S

end Arbor
