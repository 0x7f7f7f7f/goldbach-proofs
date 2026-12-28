import Mathlib
import Conjectures.Collatz.FourthCutProfile.CutProfileSharpCrude

theorem Conjectures.Collatz.FourthCutProfile : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let g : ℝ := (2 + Real.sqrt 3) / 6; ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n k y : ℕ, 0 < k → 20 * k ≤ n → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let S := (I (2 * n)).filter (fun x => U (2 * n) x = y); let E := ((S ×ˢ S).filter (fun w => J n w.1 = J n w.2)).card; 
    let P := (E : ℝ) / (S.card : ℝ)^2;
    0 < S.card ∧
    P * Real.sqrt k ≤ C * (g^k + (k : ℝ) / n * Real.exp (-c * (k : ℝ)^2 / n)) ∧
    (100 * k^2 ≤ n → c * g^k ≤ P * Real.sqrt k))) := by
  exact target_of_mid (CutProfileMain.mid_of_sharpM CutProfileSharp.sharp_band)
