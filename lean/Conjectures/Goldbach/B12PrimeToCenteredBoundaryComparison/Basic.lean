import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Gcd
import Conjectures.Goldbach.B22PrimeNonzeroInteriorRecovery.Base

noncomputable section
namespace B12P.Core
open Finset

def J (n : ℕ) : ℝ := 1 + L n

lemma log_nn (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast h)

lemma log_mono {m n : ℕ} (h : m ≤ n) : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  rcases m.eq_zero_or_pos with hm|hm
  · simpa [hm] using log_nn n
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

lemma J_one (n : ℕ) : 1 ≤ J n := le_add_of_nonneg_right (log_nn n)
lemma J_pos (n : ℕ) : 0 < J n := zero_lt_one.trans_le (J_one n)
lemma log_J {m n : ℕ} (h : m ≤ n) : Real.log (m : ℝ) ≤ J n :=
  (log_mono h).trans (le_add_of_nonneg_left zero_le_one)
lemma J_T (n : ℕ) : J n ≤ T n := le_add_of_nonneg_right (by positivity)
lemma T_one (n : ℕ) : 1 ≤ T n := (J_one n).trans (J_T n)
lemma T_pos (n : ℕ) : 0 < T n := zero_lt_one.trans_le (T_one n)
lemma S_pos (n : ℕ) : 0 < S n := by unfold S; positivity
lemma tau_nn (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _
lemma tau_one {n : ℕ} (hn : 0 < n) : 1 ≤ tau n := by
  unfold tau
  have h : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩
  exact_mod_cast h
lemma tau_dvd {m n : ℕ} (hn : 0 < n) (h : m ∣ n) : tau m ≤ tau n :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn.ne' h))
lemma tau_T {m n : ℕ} (h : m ≤ n) : tau m ≤ T n := by
  refine le_trans ?_ (le_add_of_nonneg_left (J_pos n).le)
  apply Nat.cast_le.mpr
  exact Finset.le_sup (f := fun x : ℕ => x.divisors.card) (mem_range.mpr (Nat.lt_succ_of_le h))

lemma harmonic {m n : ℕ} (hm : m ≤ n) : ∑ i ∈ Icc 1 m, 1 / (i : ℝ) ≤ J n := by
  have h := GBNZ.divisor_moment m 0
  simp only [GBNZ.divisorMoment,pow_zero,pow_one] at h
  exact h.trans (add_le_add_right (log_mono hm) _)

lemma moment (n k : ℕ) (hk : 0 < k) :
    ∑ m ∈ range (n+1), tau m ^ k ≤ (n : ℝ) * J n ^ (2 ^ k : ℕ) := by
  have h : range (n+1) = insert 0 (Icc 1 n) := by
    ext m
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [h,sum_insert (by simp)]
  have hz : tau 0 = 0 := by simp [tau]
  rw [hz,zero_pow hk.ne',zero_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (GBNZ.divisor_moment n k) (Nat.cast_nonneg _))
  rw [GBNZ.divisorMoment, mul_sum]
  apply sum_le_sum
  intro m hm
  obtain ⟨hm1,hmn⟩ := mem_Icc.mp hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  unfold tau
  rw [← mul_div_assoc,le_div_iff₀ hm0,mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (by positivity)

lemma cut_one {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ ⌊(n : ℝ) ^ a⌋₊ :=
  Nat.le_floor (by simpa using (Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) ha))

lemma cut_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (h : a ≤ b) :
    ⌊(n : ℝ) ^ a⌋₊ ≤ ⌊(n : ℝ) ^ b⌋₊ :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h)

lemma P_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ P₀ n := cut_one hn (by norm_num)
lemma P_U {n : ℕ} (hn : 1 ≤ n) : P₀ n ≤ U n := cut_le hn (by norm_num)
lemma U_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ U n := (P_one hn).trans (P_U hn)
lemma U_B₁ {n : ℕ} (hn : 1 ≤ n) : U n ≤ B₁ n := cut_le hn (by norm_num)
lemma B₁_B₂ {n : ℕ} (hn : 1 ≤ n) : B₁ n ≤ B₂ n := cut_le hn (by norm_num)
lemma B₂_n {n : ℕ} (hn : 1 ≤ n) : B₂ n ≤ n := by
  simpa [B₂] using (cut_le hn (by norm_num : (1 / 3 : ℝ) ≤ 1))
lemma P_n {n : ℕ} (hn : 1 ≤ n) : P₀ n ≤ n :=
  (P_U hn).trans ((U_B₁ hn).trans ((B₁_B₂ hn).trans (B₂_n hn)))

lemma picked_sub (n B m : ℕ) : picked n B m ⊆ Icc 1 n := by
  intro p hp
  obtain ⟨hi,hprime,_⟩ := mem_filter.mp hp
  exact mem_Icc.mpr ⟨hprime.pos,Nat.le_of_lt_succ (mem_range.mp hi)⟩

lemma picked_mono (n B : ℕ) : Monotone (picked n B) := by
  intro m m' h p hp
  obtain ⟨hi,hprime,hp,hpm⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hi,hprime,hp,hpm.trans_le (by exact_mod_cast h)⟩

lemma H_mono (n B : ℕ) : Monotone (H n B) := by
  intro m m' h
  exact sum_le_sum_of_subset_of_nonneg (picked_mono n B h)
    (fun p _ _ => div_nonneg (log_nn p) (Nat.cast_nonneg _))

lemma H_nn (n B m : ℕ) : 0 ≤ H n B m :=
  sum_nonneg fun p _ => div_nonneg (log_nn p) (Nat.cast_nonneg _)

lemma H_J (n B m : ℕ) : H n B m ≤ J n ^ 2 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (picked_sub n B m)
    (fun p _ _ => div_nonneg (log_nn p) (Nat.cast_nonneg _))) ?_
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic (le_refl n)) (J_pos n).le)
  rw [mul_sum]
  exact sum_le_sum fun p hp => by
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (log_J (mem_Icc.mp hp).2) (by positivity)

lemma sum_div_bound {m : ℕ} (s : Finset ℕ) (hs : s ⊆ m.divisors)
    (f : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ d ∈ s, |f d| ≤ c) :
    |∑ d ∈ s, f d| ≤ tau m * c := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) hc

lemma A_tau (n m : ℕ) : |A n m| ≤ tau m := by
  simpa only [A,mul_one] using
    sum_div_bound _ (filter_subset (fun d => U n < d) m.divisors) mu zero_le_one
      (fun d _ => Gcd.mu_bound d)
lemma D_tau (n B m : ℕ) : |D n B m| ≤ tau m := by
  simpa only [D,mul_one] using
    sum_div_bound _ (filter_subset (fun d => U n < d ∧ d ≤ B) m.divisors) mu zero_le_one
      (fun d _ => Gcd.mu_bound d)
lemma W_tau (B m : ℕ) : |W B m| ≤ tau m := by
  simpa only [W,mul_one] using
    sum_div_bound _ (filter_subset (fun d => d ≤ B) m.divisors) mu zero_le_one
      (fun d _ => Gcd.mu_bound d)

lemma VM_J {m n : ℕ} (h : m ≤ n) : |ArithmeticFunction.vonMangoldt m| ≤ J n := by
  rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact ArithmeticFunction.vonMangoldt_le_log.trans (log_J h)

lemma V_tau {m n : ℕ} (h : m ≤ n) (lo B : ℕ) : |V n lo B m| ≤ tau m ^ 2 * J n := by
  rw [sq,mul_assoc]
  apply sum_div_bound _ (filter_subset _ _) _ (mul_nonneg (tau_nn _) (J_pos _).le)
  intro a ha
  have had := (mem_filter.mp ha).1
  have hma := Nat.mem_divisors.mp had
  rw [abs_mul]
  exact mul_le_mul ((A_tau n a).trans (tau_dvd (Nat.pos_of_ne_zero hma.2) hma.1))
    (VM_J ((Nat.div_le_self _ a).trans h)) (abs_nonneg _) (tau_nn _)

lemma R_tau {m n : ℕ} (h : m ≤ n) (B : ℕ) :
    |R n B m| ≤ 3 * tau m ^ 2 * J n ^ 2 := by
  rcases m.eq_zero_or_pos with hm|hm
  · simp [R,D,tau,hm]
  have ht := tau_one hm
  have hj := J_one n
  have h1 : |∑ d ∈ m.divisors.filter (fun d => U n < d ∧ d ≤ B),
      mu d * Real.log ((m / d : ℕ) : ℝ)| ≤ tau m * J n := by
    apply sum_div_bound _ (filter_subset _ _) _ (J_pos _).le
    intro d hd
    rw [abs_mul,abs_of_nonneg (log_nn _)]
    exact (mul_le_of_le_one_left (log_nn _) (Gcd.mu_bound _)).trans
      (log_J ((Nat.div_le_self _ d).trans h))
  have h2 : |∑ r ∈ m.divisors.filter (fun r => r ≤ P₀ n),
      ArithmeticFunction.vonMangoldt r * D n B (m / r)| ≤ tau m * (J n * tau m) := by
    apply sum_div_bound _ (filter_subset _ _) _ (mul_nonneg (J_pos _).le (tau_nn _))
    intro r hr
    have hrd := (mem_filter.mp hr).1
    rw [abs_mul]
    exact mul_le_mul (VM_J ((Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hrd)).trans h))
      ((D_tau n B _).trans (tau_dvd hm (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hrd))))
      (abs_nonneg _) (J_pos n).le
  have h3 : |H n B m * D n B m| ≤ J n ^ 2 * tau m := by
    rw [abs_mul,abs_of_nonneg (H_nn _ _ _)]
    exact mul_le_mul (H_J _ _ _) (D_tau _ _ _) (abs_nonneg _) (sq_nonneg _)
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3).trans ?_)
  have ht' : tau m ≤ tau m ^ 2 := le_self_pow₀ ht (by decide)
  have hj' : J n ≤ J n ^ 2 := le_self_pow₀ hj (by decide)
  calc
    _ ≤ tau m ^ 2 * J n ^ 2 + tau m ^ 2 * J n ^ 2 + tau m ^ 2 * J n ^ 2 := by
      rw [show tau m * (J n * tau m) = tau m ^ 2 * J n by ring, mul_comm (J n ^ 2) (tau m)]
      gcongr
    _ = _ := by ring

end B12P.Core
