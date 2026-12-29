import Mathlib

/-! Fourier orthogonality and deletion of exceptional frequencies in a prime period. -/
namespace NatFourier

noncomputable section
open Finset
open scoped ComplexConjugate

def χ (p k q : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k * q / p)

theorem norm_χ (p k q : ℕ) : ‖χ p k q‖ = 1 := by
  convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * k * q / p) using 3
  unfold χ
  congr 1
  push_cast
  ring

theorem χ_comm (p k q : ℕ) : χ p k q = χ p q k := by
  unfold χ
  rw [mul_right_comm _ (k:ℂ)]

theorem χ_add (p k l q : ℕ) : χ p (k+l) q = χ p k q * χ p l q := by
  unfold χ
  rw [← Complex.exp_add, Nat.cast_add, mul_add, add_mul, add_div]

theorem χ_add_right (p k q r : ℕ) : χ p k (q+r) = χ p k q * χ p k r := by
  rw [χ_comm, χ_add, χ_comm p q, χ_comm p r]

theorem χ_mul (p c k q : ℕ) : χ p (c*k) q = χ p k q ^ c := by
  unfold χ
  rw [← Complex.exp_nat_mul, Nat.cast_mul]
  congr 1
  ring

theorem χ_mul_right (p k c q : ℕ) : χ p k (c*q) = χ p k q ^ c := by
  rw [χ_comm, χ_mul, χ_comm p q]

theorem χ_period (p k : ℕ) (hp : p ≠ 0) : χ p k p = 1 := by
  unfold χ
  rw [mul_div_cancel_right₀ _ (by exact_mod_cast hp : (p:ℂ) ≠ 0), mul_comm]
  exact Complex.exp_nat_mul_two_pi_mul_I k

theorem χ_add_period (p k q : ℕ) (hp : p ≠ 0) : χ p k (q+p) = χ p k q := by
  rw [χ_add_right, χ_period _ _ hp, mul_one]

theorem χ_mul_conj (p k q : ℕ) : χ p k q * conj (χ p k q) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_χ]
  norm_num

theorem χ_ne_zero (p k q : ℕ) : χ p k q ≠ 0 := Complex.exp_ne_zero _

theorem orthogonality {p : ℕ} (hp : Nat.Prime p) {c : ℕ} (hc : ¬ p ∣ c)
    {q r : ℕ} (hq : q < p) (hr : r < p) :
    (∑ k ∈ range p, χ p (c*k) q * conj (χ p (c*k) r)) = if q = r then (p:ℂ) else 0 := by
  by_cases he : q = r
  · simp [he, χ_mul_conj]
  have hprim : IsPrimitiveRoot (χ p c 1) p := by
    unfold χ
    rw [Nat.cast_one, mul_one, mul_div_assoc]
    exact Complex.isPrimitiveRoot_exp_of_coprime c p hp.ne_zero (hp.coprime_iff_not_dvd.mpr hc).symm
  have hpow (i : ℕ) : χ p c 1 ^ i = χ p c i := by rw [← χ_mul_right, mul_one]
  have hne : χ p c q * conj (χ p c r) ≠ 1 := by
    intro e
    apply he
    apply hprim.pow_inj hq hr
    rw [hpow, hpow]
    apply mul_right_cancel₀ (show conj (χ p c r) ≠ 0 by simpa using χ_ne_zero p c r)
    rw [e, χ_mul_conj]
  have hper (i : ℕ) : χ p c i ^ p = 1 := by
    rw [← χ_mul_right, mul_comm p i, χ_mul_right, χ_period _ _ hp.ne_zero, one_pow]
  have hfreq (i k : ℕ) : χ p (c*k) i = χ p c i ^ k := by rw [mul_comm, χ_mul]
  rw [ite_eq_right he]
  simp_rw [hfreq, map_pow, ← mul_pow]
  rw [geom_sum_eq hne, mul_pow, hper, ← map_pow, hper, map_one, one_mul, sub_self, zero_div]

private theorem norm_sq (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem expand (p u : ℕ) (Z : Finset ℕ) (v : ℕ → ℂ) :
    (∑ q ∈ Z, v q * χ p u q) * conj (∑ r ∈ Z, v r * χ p u r) =
      ∑ q ∈ Z, ∑ r ∈ Z, (v q * conj (v r)) * (χ p u q * conj (χ p u r)) := by
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [map_mul]
  ring

/-- Twisting the frequency by a unit modulo the prime period preserves total energy. -/
theorem parseval {p : ℕ} (hp : Nat.Prime p) {Z : Finset ℕ} (hz : Z ⊆ range p)
    {c : ℕ} (hc : ¬ p ∣ c) (v : ℕ → ℂ) :
    (∑ k ∈ range p, ‖∑ q ∈ Z, v q * χ p (c*k) q‖^2) =
      (p:ℝ) * ∑ q ∈ Z, ‖v q‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp_rw [norm_sq, expand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem q hq]
  · rw [orthogonality hp hc (mem_range.mp (hz hq)) (mem_range.mp (hz hq)), ite_eq_left rfl,
      mul_comm]
  · intro r hr hne
    rw [orthogonality hp hc (mem_range.mp (hz hq)) (mem_range.mp (hz hr)),
      ite_eq_right (Ne.symm hne), mul_zero]

/-- Frequencies violating the half-cardinality bound after tripling. -/
def bad (p : ℕ) (Z : Finset ℕ) : Finset ℕ :=
  (range p).filter (fun k => (Z.card:ℝ)/2 < ‖∑ q ∈ Z, χ p (3*k) q‖)

theorem bad_count {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p)
    {Z : Finset ℕ} (hz : Z ⊆ range p) (hZ : 0 < Z.card) :
    ((bad p Z).card:ℝ) ≤ 4*(p:ℝ)/Z.card := by
  have hcnt := parseval hp hz (c:=3) (Nat.not_dvd_of_pos_of_lt (by decide) h3) (fun _ => 1)
  simp only [one_mul, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcnt
  have hbw : ((bad p Z).card:ℝ) * ((Z.card:ℝ)/2)^2 ≤ p*(Z.card:ℝ) := by
    calc
      _ = ∑ _k ∈ bad p Z, ((Z.card:ℝ)/2)^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ bad p Z, ‖∑ q ∈ Z, χ p (3*k) q‖^2 := by
        refine sum_le_sum fun k hk => ?_
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hk).2.le _
      _ ≤ ∑ k ∈ range p, ‖∑ q ∈ Z, χ p (3*k) q‖^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = _ := hcnt
  have hz0 : (0:ℝ) < Z.card := by exact_mod_cast hZ
  rw [le_div_iff₀ hz0]
  apply le_of_mul_le_mul_right _ hz0
  linarith

/-- Retain both bounds on any given set of sample indices. -/
theorem retain {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) {X Y S : Finset ℕ}
    (hx : X ⊆ range p) (hy : Y ⊆ range p) (hs : S ⊆ range p)
    {n : ℝ} (hn : 0 < n) (hnX : n/5 ≤ X.card) (hnY : n/5 ≤ Y.card) :
    ∃ T ⊆ S, (S.card:ℝ) - 40*p/n ≤ T.card ∧
      ∀ k ∈ T, ‖∑ q ∈ X, χ p (3*k) q‖ ≤ (X.card:ℝ)/2 ∧
        ‖∑ q ∈ Y, χ p (3*k) q‖ ≤ (Y.card:ℝ)/2 := by
  have cost (Z : Finset ℕ) (hz : Z ⊆ range p) (hzn : n/5 ≤ Z.card) :
      ((bad p Z).card:ℝ) ≤ 20*(p:ℝ)/n := by
    have hz0 : (0:ℝ) < Z.card := lt_of_lt_of_le (by positivity) hzn
    refine (bad_count hp h3 hz (by exact_mod_cast hz0)).trans ?_
    rw [div_le_div_iff₀ hz0 hn]
    linarith [mul_le_mul_of_nonneg_left hzn (Nat.cast_nonneg (α:=ℝ) p)]
  let B := bad p X ∪ bad p Y
  refine ⟨S \ B, sdiff_subset, ?_, ?_⟩
  · have hsub : S ⊆ (S \ B) ∪ B := by
      intro k hk
      by_cases hkb : k ∈ B
      · exact mem_union.mpr (.inr hkb)
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hk, hkb⟩))
    have hsum : (S.card:ℝ) ≤ ((S \ B).card:ℝ) + B.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have hb : (B.card:ℝ) ≤ ((bad p X).card:ℝ) + (bad p Y).card := by
      exact_mod_cast card_union_le (bad p X) (bad p Y)
    rw [sub_le_iff_le_add]
    refine hsum.trans (add_le_add_right ?_ _)
    refine (hb.trans (add_le_add (cost X hx hnX) (cost Y hy hnY))).trans_eq ?_
    ring
  · intro k hk
    obtain ⟨hS,hnot⟩ := mem_sdiff.mp hk
    constructor
    · exact le_of_not_gt fun hg => hnot (mem_union.mpr (.inl (mem_filter.mpr ⟨hs hS,hg⟩)))
    · exact le_of_not_gt fun hg => hnot (mem_union.mpr (.inr (mem_filter.mpr ⟨hs hS,hg⟩)))

end
end NatFourier

/-! Prime counts, logarithmic window radii and angle estimates for interpolation. -/
namespace SampleGap

open Finset Filter Real

/-- Count primes strictly below the cut, whether or not the cut is prime. -/
noncomputable def primeCount (p : ℕ) : ℝ :=
  ((range p).filter Nat.Prime).card

theorem primeCount_eq (p : ℕ) : primeCount p = Nat.primeCounting' p := by
  rw [primeCount, ← Nat.primesBelow_eq_filter_range, Nat.primesBelow_card_eq_primeCounting']

theorem tendsto_primeCount : Tendsto primeCount atTop atTop := by
  simp_rw [show primeCount = fun p => (Nat.primeCounting' p : ℝ) from funext primeCount_eq]
  exact tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting'

private theorem div_log_pow (k : ℕ) :
    Tendsto (fun x : ℝ => x / (Real.log x)^k) atTop atTop := by
  apply ((Real.tendsto_exp_div_pow_atTop k).comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply, Real.exp_log hx]

theorem tendsto_primeCount_div_log :
    Tendsto (fun p => primeCount p / Real.log (primeCount p)) atTop atTop := by
  simpa only [Function.comp_def, pow_one] using (div_log_pow 1).comp tendsto_primeCount

/-- Chebyshev counts primes through p-1. Passing to p costs at most a factor two. -/
theorem primeCount_lower {p : ℕ} (hp : 5 ≤ p) :
    (p : ℝ) ≤ 4 * primeCount p * Real.log p := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h := Chebyshev.pi_ge_of_four_le (show 4 ≤ p-1 by omega)
  rw [Nat.primeCounting_sub_one, ← primeCount_eq, Nat.cast_sub (by omega), Nat.cast_one,
    div_le_iff₀ (Real.log_pos (by linarith))] at h
  have hlog := Real.log_le_log (show (0:ℝ) < p - 1 by linarith) (show (p:ℝ)-1 ≤ p by linarith)
  have hn : 0 ≤ primeCount p := by rw [primeCount_eq]; positivity
  have htwo : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_right htwo (show (0:ℝ) ≤ p-1 by linarith),
    mul_le_mul_of_nonneg_left hlog hn]

private theorem scales {p n L : ℝ} {N M : ℕ}
    (hp : 80 ≤ p) (hn : 23 ≤ n) (hl : 8000 ≤ L)
    (hLL : 6 * L^2 ≤ p) (hpn : p ≤ 8*n*L) (hnl : 800000*L ≤ n)
    (hN : (N:ℝ) ≤ 5*L + 1) (hM : 100*p/L ≤ M) (hM' : (M:ℝ) ≤ 100*p/L + 1) :
    100*N ≤ M ∧ 0 < M ∧ (M:ℝ) ≤ 801*n ∧
      π*M/p ≤ 1/10 ∧ 300 ≤ π*M/p*L ∧ 40*p/n ≤ (M:ℝ)/2000000 := by
  have hp0 : 0 < p := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hl0 : 0 < L := by linarith
  have hml := (div_le_iff₀ hl0).mp hM
  have hmp : 100*p/L ≤ p/80 := by
    rw [div_le_div_iff₀ hl0 (by norm_num : (0:ℝ) < 80)]
    linarith [mul_le_mul_of_nonneg_left hl hp0.le]
  have hm0 : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hM
  refine ⟨?_, by exact_mod_cast hm0, ?_, ?_, ?_, ?_⟩
  · have h : 100*(N:ℝ) ≤ M := by
      refine le_trans ?_ hM
      rw [le_div_iff₀ hl0]
      nlinarith [mul_le_mul_of_nonneg_right hN hl0.le]
    exact_mod_cast h
  · have h : 100*p/L ≤ 800*n := by
      rw [div_le_iff₀ hl0]
      linarith
    linarith
  · rw [div_le_iff₀ hp0]
    linarith [mul_le_mul_of_nonneg_right (show π ≤ 4 by linarith [Real.pi_lt_d2]) hm0.le]
  · rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
    linarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (mul_nonneg hm0.le hl0.le)]
  · rw [div_le_div_iff₀ hn0 (by norm_num : (0:ℝ) < 2000000)]
    linarith [mul_le_mul_of_nonneg_left hnl hm0.le]

theorem primeCount_le (p : ℕ) : primeCount p ≤ p := by
  have h : ((range p).filter Nat.Prime).card ≤ p :=
    (card_filter_le _ _).trans_eq (card_range _)
  unfold primeCount
  exact_mod_cast h

/-- The weaker explicit Chebyshev estimate bootstraps to p ≤ n², so one
may replace log p with twice log n in the upper bound for p. -/
theorem primeCount_comparison :
    ∀ᶠ p : ℕ in atTop,
      6 * (log (primeCount p))^2 ≤ p ∧ (p:ℝ) ≤ 8 * primeCount p * log (primeCount p) := by
  have hlim : Tendsto (fun p : ℕ => (p:ℝ) / (log (p:ℝ))^2) atTop atTop :=
    (div_log_pow 2).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (5:ℕ), tendsto_primeCount.eventually_ge_atTop 1,
    hlim.eventually_ge_atTop 16] with p hp hn hsq
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hn0 : 0 < primeCount p := lt_of_lt_of_le zero_lt_one hn
  have hlog : 0 < log p := Real.log_pos (by linarith)
  have hsq' := (le_div_iff₀ (sq_pos_of_pos hlog)).mp hsq
  have hlo := primeCount_lower hp
  have hc : 4 * log p ≤ primeCount p := by
    apply le_of_mul_le_mul_right _ hlog
    linarith
  have hsmall : (p:ℝ) ≤ (primeCount p)^2 := by
    linarith [mul_le_mul_of_nonneg_left hc hn0.le]
  constructor
  · have h := pow_le_pow_left₀ (Real.log_nonneg hn)
      (Real.log_le_log hn0 (primeCount_le p)) 2
    linarith [sq_nonneg (log p)]
  · have h := Real.log_le_log hp0 hsmall
    rw [Real.log_pow] at h
    push_cast at h
    linarith [mul_le_mul_of_nonneg_left h hn0.le]

/-- Simultaneous WC04 window estimates, valid along all natural cutoffs. -/
theorem prime_window :
    ∀ᶠ p : ℕ in atTop,
      let n := primeCount p
      let L := Real.log n
      let M := ⌈100 * (p:ℝ) / L⌉₊
      let N := ⌈5 * L⌉₊
      let β := π * M / (p:ℝ)
      23 ≤ n ∧ 100*N ≤ M ∧ 0 < M ∧ (M:ℝ) ≤ 801*n ∧
        β ≤ 1/10 ∧ 300 ≤ β*L ∧ 40*(p:ℝ)/n ≤ (M:ℝ)/2000000 := by
  filter_upwards [eventually_ge_atTop (80:ℕ), tendsto_primeCount.eventually_ge_atTop 23,
    (Real.tendsto_log_atTop.comp tendsto_primeCount).eventually_ge_atTop 8000,
    tendsto_primeCount_div_log.eventually_ge_atTop 800000, primeCount_comparison] with p hp hn hl hq hc
  intro n L M N β
  have hp' : (80:ℝ) ≤ p := by exact_mod_cast hp
  change 8000 ≤ L at hl
  have hl0 : 0 < L := lt_of_lt_of_le (by norm_num) hl
  have hnL : 800000*L ≤ n := (le_div_iff₀ hl0).mp hq
  exact ⟨hn, scales hp' hn hl hc.1 hc.2 hnL
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 5*L)).le (Nat.le_ceil _)
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 100*(p:ℝ)/L)).le⟩

end SampleGap

/-! Absorb the constant in a fourth-moment estimate, uniformly in the period. -/
namespace SampleGap

open Filter Real

noncomputable def gain : ℝ := 1 / (20000 * 8 * (16 * 576 * 256^2))

theorem gain_pos : 0 < gain := by unfold gain; positivity

/-- Half the exponent pays for the fixed prefactor. The fourth root costs a factor four. -/
theorem last_mile :
    ∀ᶠ n : ℝ in atTop, ∀ p s δ : ℝ, 0 < p → 100*p/log n/2000000 ≤ s → 0 ≤ δ →
      δ^4 ≤ (576 + 4/3 + 432*128^2) * exp (-s / (16*576*256^2*(p/n))) →
      δ ≤ exp (-gain*n/log n) := by
  let A : ℝ := 576 + 4/3 + 432*128^2
  have hA : 0 < A := by unfold A; positivity
  have hg : 0 < 4*gain := mul_pos (by norm_num) gain_pos
  have hlim : Tendsto (fun x : ℝ => x / log x) atTop atTop := by
    apply ((Real.tendsto_exp_div_pow_atTop 1).comp Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply, exp_log hx, pow_one]
  filter_upwards [eventually_gt_atTop (1:ℝ), hlim.eventually_ge_atTop (log A / (4*gain))]
    with n hn hlarge
  intro p s δ hp hs hδ hfour
  have hn0 := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  have hcost : log A ≤ 4*gain*(n/log n) := (div_le_iff₀' hg).mp hlarge
  have hdecay : 8*gain*(n/log n) ≤ s / (16*576*256^2*(p/n)) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hs
    unfold gain
    field_simp
    norm_num
  refine (pow_le_pow_iff_left₀ hδ (exp_pos _).le (show (4:ℕ) ≠ 0 by decide)).mp
    (hfour.trans ?_)
  change A * _ ≤ _
  rw [← Real.exp_log hA, ← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp, neg_div,
    mul_div_assoc]
  push_cast
  linarith only [hcost, hdecay]

end SampleGap

/-!
# Two independent sign tables on a partition

The free positions split into two disjoint parts of size at least one fifth of
the original set. Boolean tables on these two parts encode each subset of
the free positions exactly once.
-/

namespace FourCorners

open Finset
open scoped Classical

theorem exists_partition {P S : Finset ℕ} (hS : S ⊆ P) (hsize : 2 * S.card ≤ P.card)
    (hP : 23 ≤ (P.card : ℝ)) :
    ∃ X Y : Finset ℕ, Disjoint X Y ∧ X ∪ Y = P \ S ∧
      (P.card : ℝ) / 5 ≤ X.card ∧ (P.card : ℝ) / 5 ≤ Y.card := by
  let D := P \ S
  have hD : D.card = P.card - S.card := card_sdiff_of_subset hS
  have hp : 23 ≤ P.card := by exact_mod_cast hP
  obtain ⟨X, hX, hx⟩ := exists_subset_card_eq (show D.card / 2 ≤ D.card by omega)
  have hy := card_sdiff_of_subset hX
  refine ⟨X, D \ X, disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁),
    union_sdiff_of_subset hX, ?_, ?_⟩
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
    exact_mod_cast (show P.card ≤ X.card * 5 by omega)
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
    exact_mod_cast (show P.card ≤ (D \ X).card * 5 by omega)

/-- The subset of positions whose assigned Boolean is true. -/
def subsetOf (X Y : Finset ℕ) (x : ↥X → Bool) (y : ↥Y → Bool) : Finset ℕ :=
  (X ∪ Y).filter fun q =>
    (if hx : q ∈ X then x ⟨q, hx⟩ else false) ||
    (if hy : q ∈ Y then y ⟨q, hy⟩ else false)

variable {X Y : Finset ℕ}

theorem subsetOf_subset (x : ↥X → Bool) (y : ↥Y → Bool) : subsetOf X Y x y ⊆ X ∪ Y :=
  filter_subset _ _

@[simp] theorem mem_subsetOf_left (hXY : Disjoint X Y) (x : ↥X → Bool) (y : ↥Y → Bool)
    (q : ↥X) : q.val ∈ subsetOf X Y x y ↔ x q = true := by
  simp [subsetOf, q.property, disjoint_left.mp hXY q.property]

@[simp] theorem mem_subsetOf_right (hXY : Disjoint X Y) (x : ↥X → Bool) (y : ↥Y → Bool)
    (q : ↥Y) : q.val ∈ subsetOf X Y x y ↔ y q = true := by
  simp [subsetOf, q.property, disjoint_left.mp hXY.symm q.property]

private def tables (X Y J : Finset ℕ) : (↥X → Bool) × (↥Y → Bool) :=
  (fun q => decide (q.val ∈ J), fun q => decide (q.val ∈ J))

private lemma tables_subsetOf (hXY : Disjoint X Y) (x : ↥X → Bool) (y : ↥Y → Bool) :
    tables X Y (subsetOf X Y x y) = (x, y) := by
  apply Prod.ext
  · funext q
    simp [tables, hXY]
  · funext q
    simp [tables, hXY]

private lemma subsetOf_tables (hXY : Disjoint X Y) {J : Finset ℕ} (hJ : J ⊆ X ∪ Y) :
    subsetOf X Y (tables X Y J).1 (tables X Y J).2 = J := by
  ext q
  by_cases hq : q ∈ X ∪ Y
  · rcases mem_union.mp hq with hx | hy
    · simpa only [tables, decide_eq_true_eq] using
        mem_subsetOf_left hXY (tables X Y J).1 (tables X Y J).2 ⟨q, hx⟩
    · simpa only [tables, decide_eq_true_eq] using
        mem_subsetOf_right hXY (tables X Y J).1 (tables X Y J).2 ⟨q, hy⟩
  · exact iff_of_false (fun h => hq (subsetOf_subset _ _ h)) (fun h => hq (hJ h))

/-- Counting successful subsets is the same as counting successful pairs
of Boolean tables. No restrictions on the predicate are needed. -/
theorem subset_count (hXY : Disjoint X Y) (g : Finset ℕ → Prop) :
    ((X ∪ Y).powerset.filter g).card =
      (univ.filter (fun z : (↥X → Bool) × (↥Y → Bool) =>
        g (subsetOf X Y z.1 z.2))).card := by
  refine card_bij' (fun J _ => tables X Y J) (fun z _ => subsetOf X Y z.1 z.2) ?_ ?_ ?_ ?_
  · intro J hJ
    obtain ⟨hm, hg⟩ := mem_filter.mp hJ
    exact mem_filter.mpr ⟨mem_univ _, by rwa [subsetOf_tables hXY (mem_powerset.mp hm)]⟩
  · intro z hz
    exact mem_filter.mpr ⟨mem_powerset.mpr (subsetOf_subset z.1 z.2), (mem_filter.mp hz).2⟩
  · intro J hJ
    exact subsetOf_tables hXY (mem_powerset.mp (mem_filter.mp hJ).1)
  · intro z _
    exact tables_subsetOf hXY z.1 z.2

/-- The uniform subset probability expressed in the two tables used by
the four-corner inequality. -/
theorem subset_probability (hXY : Disjoint X Y) (g : Finset ℕ → Prop) :
    (((X ∪ Y).powerset.filter g).card : ℝ) / (X ∪ Y).powerset.card =
      ((univ.filter (fun z : (↥X → Bool) × (↥Y → Bool) =>
        g (subsetOf X Y z.1 z.2))).card : ℝ) /
        ((Fintype.card (↥X → Bool) : ℝ) * Fintype.card (↥Y → Bool)) := by
  have hall := subset_count hXY (fun _ => True)
  simp only [filter_true, card_univ, Fintype.card_prod] at hall
  rw [subset_count hXY g, hall, Nat.cast_mul]

end FourCorners

/-! Four corners under the uniform measure, allowing repeated samples. -/

namespace FourCorners

open Finset
open scoped Classical BigOperators

section Uniform

variable {α β : Type} [Fintype α] [Fintype β]

private lemma mean_prod (g : α × β → ℝ) :
    (𝔼 z, g z) = 𝔼 x, 𝔼 y, g (x, y) :=
  expect_product univ univ g

private lemma mean_sq (g : α → ℝ) :
    (𝔼 x, g x) ^ 2 ≤ 𝔼 x, g x ^ 2 := by
  cases isEmpty_or_nonempty α with
  | inl h => simp [Finset.expect]
  | inr h =>
    simpa [Fintype.expect_const] using
      expect_mul_sq_le_sq_mul_sq univ g (fun _ => (1 : ℝ))

/-- Squaring the mean duplicates the second variable and keeps the first shared. -/
private lemma duplicate (g : α → β → ℝ) :
    (𝔼 x, 𝔼 y, g x y) ^ 2 ≤ 𝔼 yy : β × β, 𝔼 x, g x yy.1 * g x yy.2 := by
  refine (mean_sq (fun x => 𝔼 y, g x y)).trans_eq ?_
  rw [expect_comm univ univ (fun (yy : β × β) x => g x yy.1 * g x yy.2)]
  simp_rw [mean_prod, sq, Fintype.expect_mul_expect]

/-- Two applications of Cauchy-Schwarz give the four-corner inequality. -/
theorem rectangle (g : α → β → ℝ) :
    (𝔼 z : α × β, g z.1 z.2) ^ 4 ≤
      𝔼 z : (α × α) × (β × β),
        (g z.1.1 z.2.1 * g z.1.1 z.2.2) * (g z.1.2 z.2.1 * g z.1.2 z.2.2) := by
  rw [mean_prod, show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (duplicate g) 2).trans ?_
  rw [mean_prod (α := α × α) (β := β × β)]
  exact duplicate (fun (yy : β × β) (x : α) => g x yy.1 * g x yy.2)

private noncomputable def hit (p : Prop) : ℝ := if p then 1 else 0

private lemma hit_and (p q : Prop) : hit (p ∧ q) = hit p * hit q := by
  by_cases h : p <;> simp [hit, h]

private lemma mean_hit (p : α × β → Prop) [DecidablePred p] :
    (𝔼 z, hit (p z)) =
      ((univ.filter p).card : ℝ) / ((Fintype.card α : ℝ) * Fintype.card β) := by
  have eq : ∀ z, hit (p z) = if p z then (1 : ℝ) else 0 := by
    intro z
    by_cases h : p z <;> simp [hit, h]
  simp_rw [eq]
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter]
  simp [Fintype.card_prod]

end Uniform

abbrev X (A : Type) := A → Bool
abbrev Y (B : Type) := B → Bool
abbrev XX (A : Type) := A × Bool → Bool
abbrev YY (B : Type) := B × Bool → Bool

variable {A B : Type}

def pick (x : XX A) (i : Bool) : X A := fun a => x (a, i)

/-- Splitting a paired assignment gives two independent assignments. -/
def slices (A : Type) : XX A ≃ X A × X A where
  toFun x := (pick x false, pick x true)
  invFun p z := if z.2 then p.2 z.1 else p.1 z.1
  left_inv x := by
    funext ⟨a, i⟩
    cases i <;> rfl
  right_inv _ := rfl

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

noncomputable def rect (f : X A → Y B → Prop) : Finset (XX A × YY B) :=
  univ.filter fun z => ∀ i j : Bool, f (pick z.1 i) (pick z.2 j)

/-- The probability of success on all four corners dominates the fourth power
of the single-pair success probability. -/
theorem rect_bound (f : X A → Y B → Prop) :
    (((univ.filter (fun z : X A × Y B => f z.1 z.2)).card : ℝ) /
      ((Fintype.card (X A) : ℝ) * Fintype.card (Y B))) ^ 4 ≤
    ((rect f).card : ℝ) / ((Fintype.card (XX A) : ℝ) * Fintype.card (YY B)) := by
  unfold rect
  rw [← mean_hit, ← mean_hit]
  refine (rectangle (fun x y => hit (f x y))).trans_eq ?_
  symm
  refine Fintype.expect_equiv ((slices A).prodCongr (slices B)) _ _ ?_
  rintro ⟨x, y⟩
  simp only [Bool.forall_bool, hit_and]
  rfl

end FourCorners

/-!
# Mixed differences of cubic observations

Take the difference at two base points. An alternating sum on a rectangle
of perturbations isolates exactly its bilinear term. The two coordinates of
each perturbation are unrestricted complex numbers.
-/

noncomputable section

namespace MixedCubic

def gap (a b c d x y : ℂ) : ℂ :=
  (a + x)^2 * (b + y) - (c + x)^2 * (d + y)

/-- The rectangle difference needs no distributional hypotheses. -/
theorem rectangle (a b c d x x' s s' y y' t t' : ℂ) :
    (gap a b c d (x+y) (s+t) - gap a b c d (x'+y) (s'+t)) -
      (gap a b c d (x+y') (s+t') - gap a b c d (x'+y') (s'+t')) =
      2 * ((b-d)*(x-x')*(y-y') + (a-c)*((x-x')*(t-t')+(s-s')*(y-y'))) := by
  unfold gap
  ring

def amp (a b : ℂ) : ℝ := max ‖a‖ ‖b‖

theorem normalized {a b : ℂ} (h : 0 < amp a b) :
    max ‖b / amp a b‖ ‖a / amp a b‖ = 1 := by
  rw [norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,
    max_div_div_right h.le, max_comm]
  exact div_self h.ne'

private theorem pairs {x y z w : ℂ} {r : ℝ}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖(x-y)-(z-w)‖ ≤ 4*r := by
  linarith [norm_sub_le (x-y) (z-w), norm_sub_le x y, norm_sub_le z w]

/-- If all four discrepancies are small relative to the amplitude, the
corresponding normalized bilinear form has small magnitude. -/
theorem small {a b c d x x' s s' y y' t t' U V W Z : ℂ} {n : ℝ}
    (hn : 23 ≤ n) (ha : 2/n^2 < ‖a-c‖)
    (hU : x-x' = (Real.sqrt n : ℂ)*U) (hV : s-s' = (Real.sqrt n : ℂ)*V)
    (hW : y-y' = (Real.sqrt n : ℂ)*W) (hZ : t-t' = (Real.sqrt n : ℂ)*Z)
    (h₀₀ : ‖gap a b c d (x+y) (s+t)‖ ≤ 2/n^3)
    (h₁₀ : ‖gap a b c d (x'+y) (s'+t)‖ ≤ 2/n^3)
    (h₀₁ : ‖gap a b c d (x+y') (s+t')‖ ≤ 2/n^3)
    (h₁₁ : ‖gap a b c d (x'+y') (s'+t')‖ ≤ 2/n^3) :
    let m := amp (a-c) (b-d)
    ‖U * (((b-d)/m) * W + ((a-c)/m) * Z) + V * (((a-c)/m) * W)‖ ≤ 1/256 := by
  intro m
  have np : 0 < n := by linarith
  have hm : 2/n^2 < m := lt_of_lt_of_le ha (le_max_left _ _)
  have mp : 0 < m := lt_trans (by positivity) hm
  have mn : (m:ℂ) ≠ 0 := by exact_mod_cast mp.ne'
  have nrt : (Real.sqrt n : ℂ)^2 = n := by exact_mod_cast Real.sq_sqrt np.le
  have h := pairs h₀₀ h₁₀ h₀₁ h₁₁
  rw [rectangle, hU, hV, hW, hZ] at h
  have scale :
      2 * ((b-d)*((Real.sqrt n : ℂ)*U)*((Real.sqrt n : ℂ)*W) +
        (a-c)*(((Real.sqrt n : ℂ)*U)*((Real.sqrt n : ℂ)*Z) +
          ((Real.sqrt n : ℂ)*V)*((Real.sqrt n : ℂ)*W))) =
      ((2*n*m:ℝ) : ℂ) *
        (U * (((b-d)/m) * W + ((a-c)/m) * Z) + V * (((a-c)/m) * W)) := by
    push_cast
    field_simp
    linear_combination ((b-d)*U*W + (a-c)*(U*Z+V*W)) * nrt
  rw [scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  apply (mul_le_mul_iff_right₀ (show 0 < 2*n*m by positivity)).mp
  refine h.trans ?_
  have hmn := (div_lt_iff₀ (by positivity : 0 < n^2)).mp hm
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hmn.le (sq_nonneg n),
    show (23:ℝ)^2 ≤ n^2 by gcongr]

end MixedCubic
end
