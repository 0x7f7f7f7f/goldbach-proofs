import Mathlib
import Main
import Conjectures.Goldbach.BmorPsiPerQSmall.Assembly
import Conjectures.Cuts.Taskae6c37084cd335336bd8e620
import Conjectures.Cuts.Task2151d33a3e5e4c787ae85cb5
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4

theorem Conjectures.Goldbach.BmorPsiPerQSmall :
(let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx : (2 * 10 ^ 9 : ℝ) ≤ x),
        |ψAP x q a - x / (q.totient : ℝ)| ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x) := by
  exact Conjectures.Goldbach.BmorPsiPerQSmall.bmor_psi_per_q_small_of_parts
    LFunction_ne_zero_of_half_lt_re
    Conjectures.Cuts.Taskae6c37084cd335336bd8e620
    Conjectures.Cuts.Task2151d33a3e5e4c787ae85cb5
    Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7
    Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4
