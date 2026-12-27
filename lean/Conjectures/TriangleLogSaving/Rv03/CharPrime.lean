import Conjectures.TriangleLogSaving.Rv03.CharDefs
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- The factorization split follows SM12.BigPrimes.  Its private estimate
   is reproduced here so the logarithmic cost of all large primes can
   be retained instead of merely selecting a fixed number of them. -/
noncomputable section
namespace TriangleRv03.CharBound
open Filter Nat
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

private lemma count_primes : ∀ᶠ n : ℕ in atTop,
    (2:ℝ)*n ≤ 50 * (upperPrimes n).card * Real.log (2*n) := by
  have hpos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hs : Tendsto (fun n : ℕ => Real.sqrt ((2:ℝ)*n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0:ℝ) < 2))
  filter_upwards [eventually_ge_atTop 4, hs.eventually (eventually_ge_atTop 1),
    hs.eventually (Real.isLittleO_log_id_atTop.bound (by positivity :
      0 < Real.log 4 / 48))] with n hn hb hl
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
  have hh : (Nat.sqrt (2*n) : ℝ) + 1 ≤ 2*Real.sqrt x := by
    change (1:ℝ) ≤ Real.sqrt x at hb
    linarith
  have hh' : ((2*n/3 : ℕ) : ℝ) ≤ x/3 := by
    simpa [x] using (Nat.cast_div_le (α := ℝ) (m := 2*n) (n := 3))
  have hb' : 4 ^ n ≤ (2*n) ^ (Nat.sqrt (2*n)+(upperPrimes n).card+1) * 4^(2*n/3) := by
    refine (Nat.four_pow_lt_mul_centralBinom n (by omega)).le.trans ?_
    rw [Nat.pow_succ',mul_assoc]
    exact mul_le_mul' (by omega) (upperBinomial (by omega))
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hb'
  norm_num only [Nat.cast_ofNat, Nat.cast_mul] at hb'
  have ht := Real.log_le_log (by positivity) hb'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
     Nat.cast_add,Nat.cast_add,Nat.cast_one] at ht
  have hu := mul_le_mul_of_nonneg_right hh' hpos.le
  have hm := (mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ (Nat.sqrt (2*n) : ℝ)+1 by positivity)).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))
  have hsq := congrArg (fun t : ℝ => t * Real.log 4) (Real.sq_sqrt hx.le)
  have hv : 3/4 ≤ Real.log 4 := by
    linarith [Real.one_sub_inv_le_log_of_pos (x:=4) (by norm_num)]
  have hw := mul_le_mul_of_nonneg_left hv hx.le
  dsimp only [x] at hm hu hsq hw hx
  linarith

theorem many : ∀ᶠ K : ℕ in atTop,
    64 ≤ (high K).card ∧ 1 ≤ Real.log K ∧ (K : ℝ) ≤ 100*(high K).card * Real.log K := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 count_primes
  filter_upwards [eventually_ge_atTop (2*n₀+10),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.bound
      (by norm_num : (0:ℝ)<1/6400))] with K hK hL hq
  change 1 ≤ Real.log (K:ℝ) at hL
  let n := K/2
  have hn : 2 < n := by unfold n; omega
  have hc : (upperPrimes n).card ≤ (high K).card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp,hpp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1,hp2⟩ := Finset.mem_Ioc.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp1, by unfold n at hp2; omega⟩,hpp⟩
  have ht : (2:ℝ)*n ≤ K := by exact_mod_cast (show 2*n ≤ K by unfold n;omega)
  have ht' : (K:ℝ) ≤ 2*(2*n) := by exact_mod_cast (show K ≤ 2*(2*n) by unfold n;omega)
  have hm : (K:ℝ) ≤ 100*(high K).card * Real.log K := by
    have hu := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ht)
      (show 0 ≤ (50:ℝ)*(upperPrimes n).card by positivity)
    have hv := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc)
      (zero_le_one.trans hL)
    linarith [h₀ n (by unfold n;omega)]
  refine ⟨?_,hL,hm⟩
  have hl : Real.log K ≤ 1/6400*(K:ℝ) := by
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) K)] using
      (le_trans (le_abs_self _) hq)
  have hh : (64:ℝ) ≤ (high K).card := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hL)
    linarith
  exact_mod_cast hh

end TriangleRv03.CharBound
end
