import Mathlib

-- Adapted from Mesh12, SM12.BigPrimes (b327aa10), with a quantitative prime count.

noncomputable section

open Filter Nat
namespace AntiThree

private def upperPrimes (n : ℕ) : Finset ℕ :=
  (Finset.Ioc n (2*n)).filter Nat.Prime

-- Split the factorization at the two cutoffs in Mathlib.NumberTheory.Bertrand.
private lemma upperBinomial {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤
       (2*n) ^ (Nat.sqrt (2*n) + (upperPrimes n).card) * 4 ^ (2*n/3) := by
  let f := fun p : ℕ => p ^ (n.centralBinom.factorization p)
  let small := (Finset.Icc 1 (Nat.sqrt (2*n))) ∪ upperPrimes n
  let rest := (Finset.range (2*n+1)).filter (fun p => p ∉ small)
  let big := (Finset.range (2*n/3+1)).filter Nat.Prime
  have nn : 1 ≤ 2*n := by omega
  have hsmall : ∏ p ∈ (Finset.range (2*n+1)).filter (· ∈ small), f p ≤
      (2*n) ^ (Nat.sqrt (2*n) + (upperPrimes n).card) := by
    refine (Finset.prod_le_prod fun p _ =>
      (show f p ≤ 2*n from Nat.pow_factorization_choose_le nn)).trans ?_
    rw [Finset.prod_const]
    apply pow_right_mono₀ nn
    refine le_trans (Finset.card_le_card (show _ ⊆ small from ?_)) ?_
    · exact fun p hp => (Finset.mem_filter.mp hp).2
    · simpa [small] using Finset.card_union_le
        (Finset.Icc 1 (Nat.sqrt (2*n))) (upperPrimes n)
  have hrest : ∏ p ∈ rest, f p ≤ 4 ^ (2*n/3) := by
    let active := rest.filter (· ∈ big)
    have he : ∏ p ∈ active, f p = ∏ p ∈ rest, f p := by
      apply Finset.prod_filter_of_ne
      intro p hp hp1
      obtain ⟨hp2,hpe⟩ := Finset.mem_filter.mp hp
      have hpp : p.Prime := by
        by_contra hnp
        exact hp1 (by simp [f, Nat.factorization_eq_zero_of_not_prime _ hnp])
      have hpn : p ≤ n := by
        by_contra! hgt
        have hpl := Finset.mem_range.mp hp2
        exact hpe (Finset.mem_union.mpr (.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, by omega⟩, hpp⟩)))
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpp⟩
      by_contra! hgt
      exact hp1 (by simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
        hn hpn (by omega : 2*n < 3*p)])
    rw [← he]
    refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    refine le_trans (b := ∏ p ∈ active, p) (Finset.prod_le_prod ?_) ?_
    · intro p hp
      obtain ⟨hr,hb⟩ := Finset.mem_filter.mp hp
      have hpp := (Finset.mem_filter.mp hb).2
      have hlarge : Nat.sqrt (2*n) < p := by
        by_contra! hle
        exact (Finset.mem_filter.mp hr).2 (Finset.mem_union.mpr
          (.inl (Finset.mem_Icc.mpr ⟨hpp.pos, hle⟩)))
      exact (pow_right_mono₀ hpp.pos
        (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hlarge))).trans (pow_one p).le
    · refine Finset.prod_le_prod_of_subset_of_one_le ?_ ?_
      · exact fun p hp => (Finset.mem_filter.mp hp).2
      · exact fun p hp _ => (Finset.mem_filter.mp hp).2.pos
  rw [← Nat.prod_pow_factorization_centralBinom, ←
    Finset.prod_filter_mul_prod_filter_not _ (· ∈ small)]
  exact mul_le_mul' hsmall hrest

private lemma upperPower : ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, (m:ℝ) * Real.log (2*n) ≤ (n:ℝ) * Real.log 4 / 6 →
    (2*n) ^ (Nat.sqrt (2*n) + 29 + m) * 4 ^ (2*n/3) ≤ 4 ^ n := by
  have hpos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hs : Tendsto (fun n : ℕ => Real.sqrt ((2:ℝ)*n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0:ℝ) < 2))
  filter_upwards [eventually_ge_atTop 1, hs.eventually (eventually_ge_atTop 29),
    hs.eventually (Real.isLittleO_log_id_atTop.bound (by positivity :
      0 < Real.log 4 / 48))] with n hn hb hl
  intro m hmLog
  let x : ℝ := 2*n
  have hx : 0 < x := by unfold x; positivity
  have hlog : Real.log x ≤ 2*(Real.log 4/48)*Real.sqrt x := by
    have ht : Real.log (Real.sqrt x) ≤ Real.log 4/48 * Real.sqrt x := by
      simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using
        (le_trans (le_abs_self _) hl)
    rw [Real.log_sqrt hx.le] at ht
    linarith
  have hsqrt : (Nat.sqrt (2*n) : ℝ) ≤ Real.sqrt x := by
    simpa [x] using (Real.nat_sqrt_le_real_sqrt (a := 2*n))
  have hh : ((Nat.sqrt (2*n) + 29 : ℕ) : ℝ) ≤ 2*Real.sqrt x := by
    change (29:ℝ) ≤ Real.sqrt x at hb
    push_cast
    linarith
  have hh' : ((2*n/3 : ℕ) : ℝ) ≤ x/3 := by
    simpa [x] using (Nat.cast_div_le (α := ℝ) (m := 2*n) (n := 3))
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
  norm_num only [Nat.cast_ofNat, Nat.cast_mul]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have hu := mul_le_mul_of_nonneg_right hh' hpos.le
  have hm := (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (Nat.sqrt (2*n)+29))).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))
  have hsq := congrArg (fun t : ℝ => t * Real.log 4) (Real.sq_sqrt hx.le)
  dsimp only [x] at hm hu hsq
  rw [Nat.cast_add (Nat.sqrt (2*n) + 29) m]
  linarith


theorem primes : ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
  let top := Finset.univ.filter (fun p : Fin (K+1) => p.val.Prime ∧ K < 2*p.val)
  ∀ P : Finset (Fin (K+1)), P ⊆ top → top.card ≤ 2*P.card →
    12 ≤ P.card ∧ c * K ≤ (P.card:ℝ) * Real.log K := by
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 upperPower
  refine ⟨Real.log 4 / 36, by positivity, 2*n₀+100, by omega, ?_⟩
  intro K hK top P _ hP
  let n := K/2
  have hn : 2 < n := by unfold n; omega
  have hKn : 2*n ≤ K ∧ K ≤ 2*n+1 := by unfold n; omega
  let m := (upperPrimes n).card - 28
  have hm : (n:ℝ) * Real.log 4 / 6 < (m:ℝ) * Real.log (2*n) := by
    by_contra! hlt
    have hp := h₀ n (by unfold n; omega) m hlt
    have hb := Nat.four_pow_lt_mul_centralBinom n (by omega)
    refine hb.not_ge (le_trans ?_ hp)
    calc
      n * n.centralBinom ≤ 2*n * ((2*n) ^ (Nat.sqrt (2*n) + (upperPrimes n).card) *
          4 ^ (2*n/3)) := mul_le_mul' (by omega) (upperBinomial hn)
      _ ≤ _ := by
        rw [← mul_assoc, ← pow_succ']
        exact mul_le_mul' (pow_right_mono₀ (by omega) (by unfold m; omega)) le_rfl
  have hc : (upperPrimes n).card ≤ top.card := by
    refine Finset.card_le_card_of_injOn (fun p => ⟨p % (K+1), Nat.mod_lt _ (by omega)⟩) ?_ ?_
    · intro p hp
      obtain ⟨hi,hpr⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hi
      apply Finset.mem_filter.mpr
      simp only [Nat.mod_eq_of_lt (show p < K+1 by omega)]
      exact ⟨Finset.mem_univ _, hpr, by omega⟩
    · intro p hp q hq he
      have hp' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      have hq' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      simpa only [Nat.mod_eq_of_lt (show p < K+1 by omega),
        Nat.mod_eq_of_lt (show q < K+1 by omega)] using congrArg Fin.val he
  constructor
  · have hmp : 0 < m := by
      by_contra! hz
      rw [show m = 0 by omega, Nat.cast_zero, zero_mul] at hm
      exact (by positivity : 0 ≤ (n:ℝ) * Real.log 4 / 6).not_gt hm
    unfold m at hmp
    omega
  · have hK' : (K:ℝ) ≤ 3*n := by exact_mod_cast (show K ≤ 3*n by omega)
    have hlK := Real.log_le_log (by positivity : (0:ℝ) < 2*n)
      (show (2:ℝ)*n ≤ K by exact_mod_cast hKn.1)
    have hm' : (m:ℝ) ≤ 2*P.card := by
      exact_mod_cast (show m ≤ 2*P.card by unfold m; omega)
    have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
    linarith [mul_le_mul_of_nonneg_left hK' hl.le,
      mul_le_mul_of_nonneg_left hlK (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_right hm' hlog]

end AntiThree
