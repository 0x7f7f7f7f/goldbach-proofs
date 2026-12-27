import Conjectures.Goldbach.RoughSiftedPrimeReflectionWithUniformSubtraction
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

private theorem deriveJointshiftMissDensity
    (base0 : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let L := Real.log (N:ℝ)
    let Y := 2 * (∏' p : Nat.Primes, if 2 < p.1 then
      1-1/((p.1:ℝ)-1)^2 else 1) *
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
      (N:ℝ)/L^2
    let z := (N:ℝ) ^ (50/309:ℝ)
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let D : Finset ℕ := R.filter (fun d : ℕ => (d:ℝ) * z ≤ (N:ℝ))
    let G := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card:ℝ)
    0 < Y ∧ ∀ c : ℝ, 0 ≤ c →
      ((3266958/1000000 - ε)*Y - G)*L ≤
        (∑ n ∈ R, (Real.log n - ArithmeticFunction.vonMangoldt n) *
            ((if (N-n).Prime then (1:ℝ) else 0)-c)) +
        (1+ε)*c*(N:ℝ)*(∑ d ∈ D, 1/(d:ℝ)))) : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  exact ∀ ε : ℝ, 0 < ε → Ev fun n => miss n → 0 < Y n ∧ 3266958/1000000 - ε ≤ b n) := by
  classical
  intro Ev miss Y B b ε hε
  obtain ⟨M,hm,main⟩ := base0 ε hε
  refine ⟨M,hm,?_⟩
  intro n hn en hn0
  have hn4 := hm.trans hn
  let R := (Finset.Ico 2 n).filter fun x =>
    ∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)
  have hnil : ((Finset.range n).filter fun p => p.Prime ∧ (n-p).Prime) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hl,ha,hb⟩ := Finset.mem_filter.mp hp
    have hpn := Finset.mem_range.mp hl
    exact hn0 ⟨p,n-p,ha,hb,by omega⟩
  obtain ⟨hy,hw⟩ := main n hn en
  refine ⟨hy,(le_div_iff₀ hy).mpr ?_⟩
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  apply le_of_mul_le_mul_right _ hlog
  have h := hw 0 le_rfl
  simp only [hnil,Finset.card_empty,Nat.cast_zero,sub_zero,mul_zero,zero_mul,add_zero] at h
  refine h.trans ?_
  have hB : B n = R.filter (fun x => ¬ x.Prime ∧ (n-x).Prime) := by
    rw [Finset.filter_filter]
  rw [hB,← nsmul_eq_mul,← Finset.sum_const,
    Finset.sum_filter (fun x : ℕ => ¬ x.Prime ∧ (n-x).Prime)]
  apply Finset.sum_le_sum
  intro x hx
  have hxn := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
  by_cases hp : (n-x).Prime
  · by_cases hq : x.Prime
    · simp [hp,hq,ArithmeticFunction.vonMangoldt_apply_prime hq]
    · simp only [hp,hq,not_false_eq_true,and_self,ite_true,mul_one]
      have xpos : 0 < x := by omega
      have lv : Real.log x ≤ Real.log n :=
        Real.log_le_log (by exact_mod_cast xpos) (by exact_mod_cast hxn.2.le)
      exact le_trans (sub_le_self _ ArithmeticFunction.vonMangoldt_nonneg) lv
  · simp [hp]

theorem Conjectures.Goldbach.JointshiftMissDensity : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  exact ∀ ε : ℝ, 0 < ε → Ev fun n => miss n → 0 < Y n ∧ 3266958/1000000 - ε ≤ b n) := by
  exact deriveJointshiftMissDensity Conjectures.Goldbach.RoughSiftedPrimeReflectionWithUniformSubtraction
