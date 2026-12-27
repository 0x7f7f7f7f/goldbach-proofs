import Mathlib
import Conjectures.TriangleLogSaving.Ig04.Join

/-!
We use ordinary primes in the even layers and twice ordinary primes in
the odd layers. The reflected Euler factor yields a pair of leading
complex frequencies. The dyadic sampling estimate applies irrespective
of whether their angle is rational modulo a full turn.

The layered construction adapts quietsmile's verified proof of IS2
and its underlying Shape modules.
-/

theorem Conjectures.TriangleLogSaving.Ig04 : (RiemannHypothesis →
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
  ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
let diff := fun (P : ℕ → Bool) (N : ℕ) =>
 S (L P) N - S (fun n => ArithmeticFunction.vonMangoldt n) N
let law := fun (P : ℕ → Bool) (θ C : ℝ) =>
 0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ
let unit := fun N : ℕ => (N:ℝ)*Real.log (N:ℝ)^2
∃ (P : ℕ → Bool) (θ C : ℝ), law P θ C ∧
 ∀ j : ℕ, ∃ r : ℕ, j+2 ≤ r ∧ diff P (2^r) < -((j:ℝ)*unit (2^r))) := by

  intro hrh
  obtain ⟨R,D,hR,h⟩ := Ig04Core.witness hrh
  refine ⟨Shape.generators R,Shape.thetaB,max 1 D,⟨Shape.thetaB_pos,Shape.thetaB_lt,
    le_max_left _ _,?_⟩,h⟩
  intro x hx
  exact (hR.count _ hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (zero_le_one.trans hx) _))
