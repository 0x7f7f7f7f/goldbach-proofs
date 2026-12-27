import Conjectures.Goldbach.JointshiftUniformThirteen.Transfer

/-!
For a fixed interior interval [A,B], the weighted sieve counts all rough
reflections, including primes. Dividing by the prime volume and then
removing the logarithmic weight costs at most 3.599 (B-A) on the scale Y.
A finite grid covers every moving window. Discarding prime reflections,
we use 3.604 for the window bound, 3.6 for the total mass, and 0.0086
for both ends together. The two-band sampler gives
  (201/202) * 3.604 * 3.6 + 2 * 4.00765 * 0.0086 < 13.

The interval sieve uses vege114514's compressed-window argument (ea9979e591)
and tazocin's Wu-Chen estimates (179912877b). The final sampling step uses
fchvvjchvccj-cmyk's RoughShiftUniformCost (0487b37fc9). See the accompanying
modules for the adapted arguments and their sources.
-/

open UniformCostResearch.RoughShift
open scoped Classical

theorem Conjectures.Goldbach.JointshiftUniformThirteen : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  let F (n : ℕ) (A : Finset ℕ) := ∑ a ∈ A, ∑ c ∈ A.erase a,
    ((((B n) ×ˢ (B n)).filter fun uv => uv.1+a = uv.2+c).card:ℝ)
  let ok (n : ℕ) (A : Finset ℕ) := (∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*Y n
  let cheap (n : ℕ) (t : ℝ) := ∃ A : Finset ℕ, ok n A ∧ (n:ℝ)*F n A ≤ t*((A.card:ℝ)*Y n)^2
  exact Ev fun n => cheap n 13) := by
  obtain ⟨M,hM,h⟩ := J13.sampling
  refine ⟨M,hM,?_⟩
  intro N hn he
  obtain ⟨A,_,_,_,ha,hk,hc⟩ := h N hn he
  have eq : ((Finset.Ico 2 N).filter fun x =>
      (∀ p : ℕ, p ∈ x.primeFactors → (N:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧
        ¬ x.Prime ∧ (N-x).Prime) = bad N := by
    ext x
    simp only [bad,rough,Finset.mem_filter,and_assoc]
  refine ⟨A,⟨ha,hk⟩,?_⟩
  rw [← eq] at hc
  exact hc
