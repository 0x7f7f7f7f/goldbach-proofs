import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet
import Conjectures.Goldbach.RoughShiftCertificate

import Conjectures.Goldbach.RoughSiftedPrimeReflectionWithUniformSubtraction

set_option maxHeartbeats 1500000 in
private theorem localMissDensity : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  exact ∀ ε : ℝ, 0 < ε → Ev fun n => miss n → 0 < Y n ∧ 3266958/1000000 - ε ≤ b n) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨M, hM, h⟩ := Conjectures.Goldbach.RoughSiftedPrimeReflectionWithUniformSubtraction ε hε
  refine ⟨M, hM, ?_⟩
  intro n hn he hm
  have hn4 := hM.trans hn
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hg : ((Finset.range n).filter (fun p => p.Prime ∧ (n-p).Prime)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp hpair
    have hp' := Finset.mem_range.mp hp
    exact hm ⟨p,n-p,hpair.1,hpair.2,by omega⟩
  have H := h n hn he
  obtain ⟨hy, hc⟩ := H
  have hs := hc 0 le_rfl
  simp only [hg, Finset.card_empty, Nat.cast_zero, sub_zero, mul_zero, zero_mul, add_zero] at hs
  refine ⟨hy, (le_div_iff₀ hy).mpr ?_⟩
  apply le_of_mul_le_mul_right _ hl
  apply hs.trans
  let R := (Finset.Ico 2 n).filter fun x =>
    ∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)
  have hbset : ((Finset.Ico 2 n).filter fun x =>
      (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime) =
      R.filter (fun x => ¬ x.Prime ∧ (n-x).Prime) := by
    unfold R
    rw [Finset.filter_filter]
  rw [hbset]
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter (fun x : ℕ => ¬ x.Prime ∧ (n-x).Prime)]
  refine Finset.sum_le_sum fun x hx => ?_
  by_cases hp : x.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  by_cases hq : (n-x).Prime
  · simp only [hp, hq, not_false_eq_true, and_self, if_true, mul_one]
    have hb : 2 ≤ x ∧ x < n := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
    exact (sub_le_self _ (ArithmeticFunction.vonMangoldt_nonneg (n := x))).trans
      (Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hb.2.le))
  · simp [hq]



open Filter
private theorem sparseCost (n x t f : ℝ) (hn : 0 < n) (hx : 10*n ≤ x)
    (ht : 259/100*x ≤ t)
    (hf : n*f ≤ 6352452/1000000*x^2)
    (he : t^2 ≤ 101/100*n*(f+t)) : False := by
  have xp : 0 < x := by linarith
  have tp : 0 < t := by linarith
  have u := mul_le_mul_of_nonneg_right hx tp.le
  have v := mul_le_mul_of_nonneg_right ht xp.le
  have w := mul_le_mul_of_nonneg_right ht tp.le
  nlinarith only [he,hf,u,v,w,sq_pos_of_pos xp]

set_option maxHeartbeats 1100000 in
private theorem sparseSmall (C : ℝ) (hc : 0 < C) :
    ∃ L : ℕ, ∀ n : ℕ, L ≤ n →
    C*((↑(3*n : ℕ):ℝ)^(1/3+1/60:ℝ))*Real.log n < (⌊(n:ℝ)^(2/5:ℝ)⌋₊:ℝ) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/20 by norm_num)).bound
    (show (0:ℝ) < (4*C*(3:ℝ)^(7/20:ℝ))⁻¹ by positivity)
  apply eventually_atTop.1
  filter_upwards [ht.eventually h, (tendsto_rpow_atTop (show (0:ℝ) < 2/5 by norm_num) |>.comp ht).eventually (eventually_ge_atTop (2:ℝ)), eventually_ge_atTop 1] with n hlog hpow hn
  have hx : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  change 2 ≤ (n:ℝ)^(2/5:ℝ) at hpow
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le (1/20:ℝ))] at hlog
  have hlog' := (le_inv_mul_iff₀ (by positivity : (0:ℝ) < 4*C*3^(7/20:ℝ))).mp
    ((le_abs_self (Real.log (n:ℝ))).trans hlog)
  have hbound := mul_le_mul_of_nonneg_left hlog' (Real.rpow_nonneg hx.le (7/20:ℝ))
  rw [← Real.rpow_add hx, show (7/20:ℝ)+1/20 = 2/5 by norm_num] at hbound
  push_cast
  rw [show (1/3:ℝ)+1/60 = 7/20 by norm_num, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hx.le]
  linarith only [hbound,hpow,Nat.lt_floor_add_one ((n:ℝ)^(2/5:ℝ))]

set_option maxHeartbeats 3500000 in
theorem Conjectures.Goldbach.JointshiftSparseElimination : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  let H (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
  let W (n : ℕ) := Finset.Icc 1 (H n)
  let stable (n : ℕ) := (W n).filter fun h => b n ≤ b (n+2*h) + 67/100
  let spread (n : ℕ) := (H n:ℝ) ≤ ((stable n).card:ℝ)*Real.log n
  exact (Ev fun n => 326695/100000 ≤ b n → spread n) → Ev fun n => ¬ miss n) := by
  classical
  intro Ev miss Y B b H W stable spread hs
  obtain ⟨S,_,hs⟩ := hs
  obtain ⟨D,hD,hd⟩ := localMissDensity (8/1000000) (by norm_num)
  obtain ⟨C,hC,hc⟩ := Conjectures.Goldbach.RoughShiftExceptionalSet (1/60) (by norm_num)
  obtain ⟨L,hl⟩ := sparseSmall C hC
  refine ⟨max (max S D) L,by omega,?_⟩
  intro n hn he hm
  have h4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hH : H n ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (2/5:ℝ))).trans
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (2/5:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hden : 326695/100000 ≤ b n :=
    le_trans (by norm_num : (326695/100000:ℝ) ≤ 3266958/1000000 - 8/1000000)
      (hd n (by omega) he hm).2
  have hlow : (H n:ℝ) ≤ ((stable n).card:ℝ)*Real.log n := hs n (by omega) he hden
  let good (m : ℕ) := ∃ A : Finset ℕ, (∀ a ∈ A, 100*a ≤ m) ∧
    10*(m:ℝ) ≤ (A.card:ℝ)*Y m ∧
    (m:ℝ)*(∑ a ∈ A, ∑ c ∈ A.erase a,
      ((((B m) ×ˢ (B m)).filter fun uv => uv.1+a = uv.2+c).card:ℝ)) ≤
      6352452/1000000*((A.card:ℝ)*Y m)^2
  let E := (Finset.Icc 4 (3*n)).filter fun m => Even m ∧ ¬ good m
  have hE : (E.card:ℝ) ≤ C * (↑(3*n : ℕ):ℝ)^(1/3+1/60:ℝ) := by
    simpa only [E,good,B,Y,Finset.filter_filter] using hc (3*n) (by omega)
  have she : (stable n).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun i => n+2*i)
    · intro i hi
      obtain ⟨hiw,his⟩ := Finset.mem_filter.mp (show i ∈ stable n from hi)
      have hiH : i ≤ H n := (Finset.mem_Icc.mp hiw).2
      change n+2*i ∈ E
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,he.add (even_two_mul i),?_⟩
      let m := n+2*i
      change b n ≤ b m + 67/100 at his
      have hb : 259/100 ≤ b m := by linarith only [his,hden]
      change ¬ good m
      rintro ⟨A,ha,hw,hf⟩
      have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by unfold m; omega)
      have yp : 0 < Y m := by
        by_contra! hy
        linarith only [mp,hw,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) A.card) hy]
      have ht : 259/100*Y m ≤ ((B m).card:ℝ) := (le_div_iff₀ yp).mp hb
      have hB : ∀ x ∈ B m, x < m := by
        intro x hx
        exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
      apply sparseCost m ((A.card:ℝ)*Y m) ((A.card:ℝ)*(B m).card) _ mp hw _ hf
        (RoughCertificate.energy m (B m) A hB ha)
      rw [← mul_assoc, mul_comm (259/100:ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
    · intro i _ j _ hij
      change n + 2*i = n + 2*j at hij
      omega
  have ub := (Nat.cast_le.mpr she : ((stable n).card:ℝ) ≤ E.card).trans hE
  exact (hl n (by omega)).not_ge (hlow.trans (mul_le_mul_of_nonneg_right ub (Real.log_nonneg hn1)))
