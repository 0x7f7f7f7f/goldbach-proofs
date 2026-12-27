import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Finish
import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Harmonic
import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Progression
import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Wave

theorem Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison : (by
  classical
  exact
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let P₀ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 64 : ℝ)⌋₊
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n a : ℕ) =>
      ∑ d ∈ a.divisors.filter (fun d => U n < d), μ d
    let V := fun (n lo hi m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        A n a * ArithmeticFunction.vonMangoldt (m / a)
    let ram := fun (b m : ℕ) =>
      ∑ d ∈ b.divisors.filter (fun d => d ∣ m), (d : ℝ) * μ (b / d)
    let sch := fun (C b : ℕ) =>
      ∑ t ∈ (Finset.Icc 1 (C / b)).filter (fun t => Nat.Coprime t b),
        μ t / (t : ℝ)
    let qwave := fun (n C B m : ℕ) =>
      ∑ p ∈ (Finset.range (n + 1)).filter (fun p =>
        Nat.Prime p ∧ P₀ n < p ∧
        (p : ℝ) * ((B : ℝ) + (1 / 2 : ℝ)) < (m : ℝ)),
        ∑ b ∈ (Finset.Icc 1 C).filter (fun b : ℕ =>
          (C : ℝ) / (Real.log (n : ℝ)) ^ (1024 : ℕ) < (b : ℝ) ∧ ¬ p ∣ b),
          μ b * sch C b * Real.log (p : ℝ) / ((b : ℝ) * (p : ℝ)) *
            ram (b * p) m
    let Q := fun (n B m : ℕ) =>
      qwave n B B m - qwave n (U n) B m
    let corr := fun (n : ℕ) (f g : ℕ → ℝ) =>
      ∑ m ∈ Finset.range (n + 1), f m * g (n - m)
    let qcorr := fun n : ℕ =>
      corr n (Q n (B₁ n)) (fun m => Q n (B₂ n) m - Q n (B₁ n) m)
    let F := fun n : ℕ =>
      corr n (V n (U n) (B₁ n)) (V n (B₁ n) (B₂ n)) - qcorr n
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)) := by
  obtain ⟨K,hK⟩ := B12P.harmonic_exists
  obtain ⟨C,hC⟩ := B12P.v_ap hK
  obtain ⟨A₀,hA⟩ := B12P.wave_est hK
  exact B12P.Core.finish (C := C) (A₀ := A₀) hK hC hA

