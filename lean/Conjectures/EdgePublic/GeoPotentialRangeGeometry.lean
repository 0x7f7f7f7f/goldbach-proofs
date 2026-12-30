import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Smooth
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.RecoveryResult

/-
L-edge-public-geo-potential-range-geometry

Source: EDGE-Public, C1, sections 1–8, on the geometry of spherical
energy minimizers, cap discrepancy and quadrature.
https://github.com/LUOLINGc325/EDGE-Public/blob/31ec557648be74e08b66dc5161cf6b9b536c6875/papers/spherical-energy-and-magnetic-vortices/C1/paper.md#L1-L178

The proof develops the scale selection, background inversion and localized
rigidity arguments of C1. It uses one penalized anchor, weighted estimates
along rays, finite frequency cutoffs, clipping and contact averaged over
scales. All three kernels are included.

Mathlib contributors, Apache-2.0
https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842
We use polynomial approximation, Gamma integrals, the Gaussian Fourier
transform, inversion and Plancherel. The comparison of Fourier transforms
follows Mathlib's argument with smooth compactly supported tests.
-/

theorem Conjectures.EdgePublic.GeoPotentialRangeGeometry : (by
  classical
  exact (∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, -2 < s → s < (d:ℝ) →
let X := Fin (d+1) → ℝ
let sphere := fun x : X => ∑ i, (x i)^2 = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let kernel := fun r : ℝ =>
 if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let h := fun N : ℕ => (N:ℝ)^(-(1:ℝ)/d)
let admissible := fun (N : ℕ) (x : Fin N → X) =>
 (∀ i, sphere (x i)) ∧ (0 ≤ s → Function.Injective x)
let cost := fun (N : ℕ) (x : Fin N → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel (chord (x i) (x j))
let best := fun (N : ℕ) (x : Fin N → X) =>
 admissible N x ∧ ∀ y, admissible N y → cost N x ≤ cost N y
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 
∀ (N : ℕ), 2 ≤ N → ∀ x, best N x →

(∀ i j, i ≠ j → c*h N ≤ chord (x i) (x j)) ∧
(∀ z, sphere z → ∃ i, chord z (x i) ≤ C*h N))) := by
  exact PotentialRange.published_goal_of_recovery
    (fun _ hd _ hs hsd => PotentialRange.recovery_general hd hs hsd)
