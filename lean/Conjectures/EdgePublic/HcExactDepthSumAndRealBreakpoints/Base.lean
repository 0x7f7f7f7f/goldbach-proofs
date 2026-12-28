import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Depth

def layer {α : Type} [Fintype α] (g : Finset α → ℤ) (X : α → ℝ) : ℝ :=
  let S := Finset.univ.image X
  ∑ t ∈ S, (t - ((insert 0 (S.filter (fun s => s < t))).max'
        (by exact ⟨0, Finset.mem_insert_self _ _⟩))) *
        (g (univ.filter (fun a => t ≤ X a)) : ℝ)

def lo {α : Type} (s : Finset α) (X : α → ℝ) : ℝ :=
  if hs : s.Nonempty then s.inf' hs X else 0

def val {r K : ℕ} (m : (Fin r → ℕ) → ℤ) (s : Finset (Fin r × Fin K)) : ℤ :=
  m (fun i => (univ.filter (fun a : Fin K => (i,a) ∈ s)).card)

def coords {r : ℕ} (K p : ℕ) (x : Fin r → ℝ) (u : Fin r × Fin K) := x u.1 / (p:ℝ)^u.2.val
