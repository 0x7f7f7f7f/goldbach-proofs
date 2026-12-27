import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.ProgressionSums

noncomputable section
namespace B12P.VAP
open Finset B12P.Core

def GrhBound (C : ℝ) : Prop :=
  ∀ q b M : ℕ, 0 < q → b.Coprime q → 2 ≤ M →
    |AP b q M ArithmeticFunction.vonMangoldt - (M : ℝ) / (q.totient : ℝ)| ≤
      C * Real.sqrt (M : ℝ) * Real.log (2 * (q : ℝ) * (M : ℝ)) ^ 2

def full (n q a M : ℕ) : ℝ :=
  ∑ r ∈ (range (M + 1)).filter (fun r => a * r % q = n % q),
    ArithmeticFunction.vonMangoldt r

lemma density_one {n q g : ℕ} (_hq : 0 < q) (hg : g ∈ q.divisors) :
    density n q g ≤ 1 := by
  have hm := Nat.div_pos (Nat.divisor_le hg) (Nat.pos_of_mem_divisors hg)
  have ht := Nat.totient_pos.mpr hm
  unfold density
  split
  · exact div_le_self zero_le_one (by exact_mod_cast ht)
  · exact zero_le_one

lemma class_exists {a n q : ℕ} (hq : 0 < q) (hn : a.gcd q ∣ n) :
    ∃ b : ℕ, (∀ r : ℕ, a * r % q = n % q ↔ r % (q / a.gcd q) = b % (q / a.gcd q)) ∧
      (b.Coprime (q / a.gcd q) ↔ (n / a.gcd q).Coprime (q / a.gcd q)) := by
  let g := a.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hq
  have hd : g ∣ a := Nat.gcd_dvd_left _ _
  have he : g ∣ q := Nat.gcd_dvd_right _ _
  have hc : (a / g).Coprime (q / g) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨t, ht, ht'⟩ := Nat.chineseRemainder hc 0 (n / g)
  obtain ⟨b,hb⟩ := Nat.modEq_zero_iff_dvd.mp ht
  rw [hb] at ht'
  refine ⟨b, ?_, ?_⟩
  · intro r
    have hdiv : a * r ≡ n [MOD q] ↔ a / g * r ≡ n / g [MOD q / g] := by
      rw [← Nat.ModEq.mul_left_cancel_iff' (m := q / g) hg.ne', ← mul_assoc,
        Nat.mul_div_cancel' hd, Nat.mul_div_cancel' he, Nat.mul_div_cancel' hn]
    change a * r ≡ n [MOD q] ↔ r ≡ b [MOD q / g]
    rw [hdiv]
    exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one (h.trans ht'.symm),
      fun h => (h.mul_left (a / g)).trans ht'⟩
  · have heq : (a / g * b).Coprime (q / g) ↔ (n / g).Coprime (q / g) := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, ht'.gcd_eq]
    exact ⟨fun h => heq.mp (hc.mul_left h),
      fun h => Nat.Coprime.of_dvd_left (dvd_mul_left _ _) (heq.mpr h)⟩

lemma nonunit {n b m M : ℕ} (hn : 1 ≤ n) (hM : M ≤ n) (hb : ¬ b.Coprime m) :
    |AP b m M ArithmeticFunction.vonMangoldt| ≤ T n := by
  classical
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd
    (show b.gcd m ≠ 1 from hb)
  have hpb := hpg.trans (Nat.gcd_dvd_left b m)
  have hpm := hpg.trans (Nat.gcd_dvd_right b m)
  let s := (range (M+1)).filter (fun r => r % m = b % m)
  let t := s.filter (fun r => ArithmeticFunction.vonMangoldt r ≠ 0)
  have hs : t ⊆ (p ^ Nat.log p n).divisors := by
    intro r hr
    obtain ⟨hr1,hr2⟩ := mem_filter.mp hr
    obtain ⟨hrM,hrb⟩ := mem_filter.mp hr1
    have hrn := (Nat.le_of_lt_succ (mem_range.mp hrM)).trans hM
    have hpr : p ∣ r := ((show r ≡ b [MOD m] from hrb).dvd_iff hpm).mpr hpb
    obtain ⟨p',k,hp',_,hpow⟩ := (isPrimePow_nat_iff r).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hr2)
    rw [← hpow] at hpr
    have hpq := (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hpr)
    rw [← hpq] at hpow
    rw [← hpow] at hrn ⊢
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt hrn),
      pow_ne_zero _ hp.ne_zero⟩
  have ht : ∑ r ∈ t, ArithmeticFunction.vonMangoldt r =
      ∑ r ∈ s, ArithmeticFunction.vonMangoldt r :=
    sum_filter_of_ne fun _ _ h => h
  change |∑ r ∈ s, ArithmeticFunction.vonMangoldt r| ≤ T n
  rw [← ht, abs_of_nonneg (sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
  refine (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
  rw [ArithmeticFunction.vonMangoldt_sum]
  exact (log_J (Nat.pow_log_le_self p (Nat.ne_of_gt hn))).trans (J_T n)

lemma small_full {n q a M : ℕ} (hM : M < 2) : full n q a M = 0 := by
  apply sum_eq_zero
  intro r hr
  have hrM := mem_range.mp (mem_filter.mp hr).1
  have h : r = 0 ∨ r = 1 := by omega
  rcases h with rfl|rfl <;> simp

lemma log_term {m M n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hM : 2 ≤ M) (hMn : M ≤ n) :
    Real.log (2 * (m : ℝ) * (M : ℝ)) ^ 2 ≤ 9 * T n ^ 2 := by
  have hM' : 0 < M := by omega
  have hl : 0 ≤ Real.log (2 * (m : ℝ) * (M : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    exact add_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) (log_nn m)) (log_nn M)
  have hu : Real.log (2 * (m : ℝ) * (M : ℝ)) ≤ 3 * T n := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      log_J hmn, log_J hMn, J_T n, T_one n]
  exact (pow_le_pow_left₀ hl hu 2).trans_eq (by ring)

lemma full_bound {C : ℝ} (hC : 0 < C) (hGrh : GrhBound C)
    {n q M : ℕ} (a : ℕ) (hn : 1 ≤ n) (hq : 0 < q) (hqn : q ≤ n) (hM : M ≤ n) :
    |full n q a M - (M : ℝ) * density n q (a.gcd q)| ≤
      9 * C * T n ^ 2 * Real.sqrt M + T n := by
  have ht := T_pos n
  have hsmall : T n ≤ 9 * C * T n ^ 2 * Real.sqrt M + T n :=
    le_add_of_nonneg_left (by positivity)
  let g := a.gcd q
  have hg : g ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hq.ne'⟩
  by_cases hM2 : 2 ≤ M
  · by_cases hd : g ∣ n
    · obtain ⟨b, hb, hc⟩ := class_exists (a := a) hq hd
      have he : full n q a M = AP b (q / g) M ArithmeticFunction.vonMangoldt := by
        unfold full AP
        congr 1
        ext r
        simp only [mem_filter, hb r, g]
      rw [he]
      by_cases hu : b.Coprime (q / g)
      · have hm := Nat.div_pos (Nat.divisor_le hg) (Nat.pos_of_mem_divisors hg)
        have hmn := (Nat.div_le_self q g).trans hqn
        have hdens : density n q g = 1 / ((q / g).totient : ℝ) :=
          ite_eq_left ⟨hd, hc.mp hu⟩
        rw [hdens, ← mul_div_assoc, mul_one]
        refine (hGrh _ _ _ hm hu hM2).trans ?_
        refine le_trans ?_ (le_add_of_nonneg_right ht.le)
        exact (mul_le_mul_of_nonneg_left (log_term hm hmn hM2 hM)
          (by positivity : 0 ≤ C * Real.sqrt M)).trans_eq (by ring)
      · have hdens : density n q g = 0 :=
          ite_eq_right fun h => hu (hc.mpr h.2)
        rw [hdens, mul_zero, sub_zero]
        exact (nonunit hn hM hu).trans hsmall
    · have hdens : density n q g = 0 := ite_eq_right fun h => hd h.1
      have hzero : full n q a M = 0 := by
        apply sum_eq_zero
        intro r hr
        have h : a * r ≡ n [MOD q] := (mem_filter.mp hr).2
        exact (hd ((h.dvd_iff (Nat.gcd_dvd_right a q)).mp
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a q) _))).elim
      rw [hdens, hzero, mul_zero, sub_zero, abs_zero]
      positivity
  · rw [small_full (lt_of_not_ge hM2), zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (density_nn _ _ _))]
    have hm1 : (M : ℝ) ≤ 1 := by exact_mod_cast (show M ≤ 1 by omega)
    refine le_trans ?_ ((T_one n).trans hsmall)
    exact (mul_le_mul hm1 (density_one hq hg) (density_nn _ _ _) zero_le_one).trans_eq
      (one_mul 1)

end B12P.VAP
