import Mathlib

import Conjectures.Goldbach.RoughShiftCertificate
import Conjectures.Goldbach.RoughSiftedPrimeReflectionWithUniformSubtraction

private theorem jointBarrierContradiction (n x t f : ℝ) (hn : 0 < n) (hx : 10*n ≤ x)
    (ht : 326695/100000*x ≤ t) (hf : n*f ≤ 1024/100*x^2)
    (he : t^2 ≤ 101/100*n*(f+t)) : False := by
  have xp : 0 < x := by linarith
  have tp : 0 < t := by linarith
  have a := mul_le_mul_of_nonneg_right hx tp.le
  have b := mul_le_mul_of_nonneg_right ht xp.le
  have c := mul_le_mul_of_nonneg_right ht tp.le
  nlinarith only [he,hf,a,b,c,sq_pos_of_pos xp]

private theorem privateMissDensity (hass : (by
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
  intro Ev miss Y B b ε he
  obtain ⟨M,hM,hu⟩ := hass ε he
  refine ⟨M,hM,?_⟩
  intro n hn hne hm
  have h4 : 4 ≤ n := hM.trans hn
  let R := (Finset.Ico 2 n).filter (fun u => ∀ p : ℕ, p ∈ u.primeFactors →
    (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ))
  have hB : B n = R.filter (fun u => ¬ u.Prime ∧ (n-u).Prime) := by
    ext u
    simp only [B,R,Finset.mem_filter,and_assoc]
  have hz : (Finset.range n).filter (fun p => p.Prime ∧ (n-p).Prime) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨h,hp,hq⟩ := Finset.mem_filter.mp hp
    have := Finset.mem_range.mp h
    exact hm ⟨p,n-p,hp,hq,by omega⟩
  obtain ⟨hy,h⟩ := hu n hn hne
  refine ⟨hy, (le_div_iff₀ hy).mpr ?_⟩
  have lp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hh := h 0 le_rfl
  simp only [hz,Finset.card_empty,Nat.cast_zero,sub_zero,mul_zero,zero_mul,add_zero] at hh
  apply le_of_mul_le_mul_right _ lp
  apply hh.trans
  change (∑ u ∈ R, (Real.log u - ArithmeticFunction.vonMangoldt u) *
          (if (n-u).Prime then (1:ℝ) else 0)) ≤ ((B n).card:ℝ) * Real.log n
  rw [hB, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter (fun u : ℕ => ¬ u.Prime ∧ (n-u).Prime)]
  apply Finset.sum_le_sum
  intro u hu
  by_cases hp : u.Prime
  · simp [hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
  by_cases hq : (n-u).Prime
  · simp only [hp,hq,not_false_eq_true,and_self,ite_true,mul_one]
    have hru := Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1
    exact (sub_le_self _ (ArithmeticFunction.vonMangoldt_nonneg (n := u))).trans
      (Real.log_le_log (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast hru.2.le))
  · simp [hq]

theorem Conjectures.Goldbach.JointshiftMissBarrier : (by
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
  exact Ev fun n => miss n → ∀ A : Finset ℕ, ok n A →
    (1024/100:ℝ)*((A.card:ℝ)*Y n)^2 < (n:ℝ)*F n A) := by
  intro Ev miss Y B b F ok cheap
  obtain ⟨M,hM,hm⟩ := privateMissDensity Conjectures.Goldbach.RoughSiftedPrimeReflectionWithUniformSubtraction (8/1000000) (by norm_num)
  refine ⟨M,hM,?_⟩
  intro n hn hne hmiss A ha
  obtain ⟨hy,hb⟩ := hm n hn hne hmiss
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hB (u : ℕ) (hu : u ∈ B n) : u < n :=
    (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).2
  change 3266958/1000000-8/1000000 ≤ ((B n).card:ℝ)/Y n at hb
  have hlow : 326695/100000 * Y n ≤ ((B n).card:ℝ) := by
    rw [show (326695/100000:ℝ) = 3266958/1000000-8/1000000 by norm_num]
    exact (le_div_iff₀ hy).mp hb
  by_contra! hbad
  apply jointBarrierContradiction n ((A.card:ℝ)*Y n) ((A.card:ℝ)*(B n).card) (F n A)
    np ha.2 _ hbad (RoughCertificate.energy n (B n) A hB ha.1)
  rw [← mul_assoc, mul_comm (326695/100000:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)

