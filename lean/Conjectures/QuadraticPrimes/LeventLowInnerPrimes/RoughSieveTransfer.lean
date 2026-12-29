import Mathlib
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.RoughSieveIdentities

noncomputable section

open scoped Classical

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

/-
  Wave 3 Module 8: Rough sieve transfer framework for QP-0038 Path B
  (R4 Section 6.1-6.2, incorporating Referee Minor #1 and Minor #2).
  Connects the exact combinatorial identities in RoughSieveIdentities to the
  upper-sieve comparison between the physical sequence A(k) and the model M(k)
  via Type I (below-threshold) and Type II (first-crossing & interval-deletion) errors.
-/

/-! ### 1. Rough upper-sieve weight W(k) and interval-filtered weight W_filt(k) -/

/-- The raw nonneg rough sieve weight W(k) = 1_{S_small(k) = empty} * (1 - |S_med(k)| + C(|S_med(k)|, 2)). -/
def roughWeight (S_small S_med : ℕ → Finset ℕ) (k : ℕ) : ℝ :=
  if S_small k = ∅ then
    (1 : ℝ) - ((S_med k).card : ℝ) + (((S_med k).card.choose 2 : ℕ) : ℝ)
  else 0

/-- The filtered rough upper-sieve weight obtained by deleting all moduli with a prime factor in S_del(k). -/
def filteredRoughWeight (S_small S_med S_del : ℕ → Finset ℕ) (k : ℕ) : ℝ :=
  if (S_del k).Nonempty then 0 else roughWeight S_small S_med k

theorem roughWeight_nonneg (S_small S_med : ℕ → Finset ℕ) (k : ℕ) :
    0 ≤ roughWeight S_small S_med k := by
  unfold roughWeight
  split_ifs
  · exact sieve_weight_poly_nonneg_real (S_med k).card
  · exact le_rfl

theorem filteredRoughWeight_nonneg (S_small S_med S_del : ℕ → Finset ℕ) (k : ℕ) :
    0 ≤ filteredRoughWeight S_small S_med S_del k := by
  unfold filteredRoughWeight
  split_ifs
  · exact le_rfl
  · exact roughWeight_nonneg S_small S_med k

/-- Filtered weight equals raw weight minus the deleted-interval contribution. -/
theorem filteredRoughWeight_eq_sub (S_small S_med S_del : ℕ → Finset ℕ) (k : ℕ) :
    filteredRoughWeight S_small S_med S_del k =
      roughWeight S_small S_med k - (if (S_del k).Nonempty then roughWeight S_small S_med k else 0) := by
  unfold filteredRoughWeight
  split_ifs <;> ring

/-- On any target prime p whose small, medium, and deleted prime-factor sets are all empty,
    filteredRoughWeight equals 1. -/
theorem filteredRoughWeight_eq_one_of_empty (S_small S_med S_del : ℕ → Finset ℕ) {p : ℕ}
    (h1 : S_small p = ∅) (h2 : S_med p = ∅) (h3 : S_del p = ∅) :
    filteredRoughWeight S_small S_med S_del p = 1 := by
  unfold filteredRoughWeight roughWeight
  have hnot : ¬ (S_del p).Nonempty := by simp [h3]
  rw [if_neg hnot, if_pos h1, h2]
  norm_num

/-! ### 2. Exact Type I / Type II splitting of roughWeight via Eq. (45) -/

/-- Below-threshold Mobius sum (Type I piece) for finite set S and threshold R. -/
def belowThresholdMobius (S : Finset ℕ) (R : ℕ) : ℝ :=
  ∑ T ∈ S.powerset.filter (fun T => setProd T < R), (mobiusSign T : ℝ)

/-- First-crossing Mobius sum (Type II piece) for finite set S and threshold R. -/
def firstCrossMobius (S : Finset ℕ) (R : ℕ) : ℝ :=
  ∑ T ∈ S.powerset.filter (fun T => IsFirstCrossMin S R T), (mobiusSign T : ℝ)

/-- Real-valued version of R4 Eq. (45): 1_{S = empty} = belowThresholdMobius S R + firstCrossMobius S R. -/
theorem indicator_empty_eq_below_add_cross (S : Finset ℕ) (R : ℕ) (hR : 2 ≤ R)
    (hpos : ∀ p ∈ S, 1 ≤ p) :
    (if S = ∅ then (1 : ℝ) else 0) = belowThresholdMobius S R + firstCrossMobius S R := by
  have hint := descending_first_cross_identity S R hR hpos
  have hreal : ((if S = ∅ then (1 : ℤ) else 0 : ℤ) : ℝ) =
      (((∑ T ∈ S.powerset.filter (fun T => setProd T < R), mobiusSign T)
        + ∑ T ∈ S.powerset.filter (fun T => IsFirstCrossMin S R T), mobiusSign T : ℤ) : ℝ) := by
    exact_mod_cast hint
  have hlhs : ((if S = ∅ then (1 : ℤ) else 0 : ℤ) : ℝ) = if S = ∅ then (1 : ℝ) else 0 := by
    split_ifs <;> simp
  rw [hlhs] at hreal
  simpa [belowThresholdMobius, firstCrossMobius] using hreal

/-- Type I part of roughWeight with 0-mark threshold R0 and 1/2-mark threshold R1(p0). -/
def roughWeightTypeI (S_small S_med : ℕ → Finset ℕ) (R₀ : ℕ) (R₁ : ℕ → ℕ) (k : ℕ) : ℝ :=
  belowThresholdMobius (S_small k) R₀
    - (∑ p₀ ∈ S_med k, belowThresholdMobius (S_small k) (R₁ p₀))
    + ∑ p₀ ∈ S_med k, ∑ _p₁ ∈ (S_med k).filter (fun p₁ => p₁ < p₀),
        belowThresholdMobius (S_small k) (R₁ p₀)

/-- First-crossing Type II part of roughWeight (0-mark, 1-mark, and ordered 2-mark branches). -/
def roughWeightCrossII (S_small S_med : ℕ → Finset ℕ) (R₀ : ℕ) (R₁ : ℕ → ℕ) (k : ℕ) : ℝ :=
  firstCrossMobius (S_small k) R₀
    - (∑ p₀ ∈ S_med k, firstCrossMobius (S_small k) (R₁ p₀))
    + ∑ p₀ ∈ S_med k, ∑ _p₁ ∈ (S_med k).filter (fun p₁ => p₁ < p₀),
        firstCrossMobius (S_small k) (R₁ p₀)

/-- Exact identity splitting roughWeight(k) into its Type I trunc and first-crossing Type II part
    (R4 Section 6.2 + Referee Minor #2 ordered 2-mark decomposition). -/
theorem roughWeight_eq_typeI_add_crossII (S_small S_med : ℕ → Finset ℕ) (R₀ : ℕ) (R₁ : ℕ → ℕ) (k : ℕ)
    (hR₀ : 2 ≤ R₀) (hR₁ : ∀ p₀ ∈ S_med k, 2 ≤ R₁ p₀)
    (hpos : ∀ p ∈ S_small k, 1 ≤ p) :
    roughWeight S_small S_med k =
      roughWeightTypeI S_small S_med R₀ R₁ k + roughWeightCrossII S_small S_med R₀ R₁ k := by
  have h0 := indicator_empty_eq_below_add_cross (S_small k) R₀ hR₀ hpos
  have h1 : ∀ p₀ ∈ S_med k,
      (if S_small k = ∅ then (1 : ℝ) else 0) =
        belowThresholdMobius (S_small k) (R₁ p₀) + firstCrossMobius (S_small k) (R₁ p₀) :=
    fun p₀ hp₀ => indicator_empty_eq_below_add_cross (S_small k) (R₁ p₀) (hR₁ p₀ hp₀) hpos
  have hpoly := sieve_weight_ordered_expansion (S_med k)
  have hraw : roughWeight S_small S_med k =
      (if S_small k = ∅ then (1 : ℝ) else 0) *
        ((1 : ℝ) - ((S_med k).card : ℝ) + (((S_med k).card.choose 2 : ℕ) : ℝ)) := by
    unfold roughWeight
    split_ifs <;> ring
  rw [hraw, hpoly]
  have hsum1 : (∑ p₀ ∈ S_med k, (if S_small k = ∅ then (1 : ℝ) else 0)) =
      (∑ p₀ ∈ S_med k, belowThresholdMobius (S_small k) (R₁ p₀))
      + (∑ p₀ ∈ S_med k, firstCrossMobius (S_small k) (R₁ p₀)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p₀ hp₀ => h1 p₀ hp₀)
  have hsum2 : (∑ p₀ ∈ S_med k, ∑ _p₁ ∈ (S_med k).filter (fun p₁ => p₁ < p₀),
        (if S_small k = ∅ then (1 : ℝ) else 0)) =
      (∑ p₀ ∈ S_med k, ∑ _p₁ ∈ (S_med k).filter (fun p₁ => p₁ < p₀),
        belowThresholdMobius (S_small k) (R₁ p₀))
      + (∑ p₀ ∈ S_med k, ∑ _p₁ ∈ (S_med k).filter (fun p₁ => p₁ < p₀),
        firstCrossMobius (S_small k) (R₁ p₀)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p₀ hp₀
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => h1 p₀ hp₀)
  have hmul1 : (if S_small k = ∅ then (1 : ℝ) else 0) * (∑ _p₀ ∈ S_med k, (1 : ℝ)) =
      ∑ p₀ ∈ S_med k, (if S_small k = ∅ then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  have hmul2 : (if S_small k = ∅ then (1 : ℝ) else 0) *
        (∑ p₀ ∈ S_med k, ∑ _p₁ ∈ (S_med k).filter (fun p₁ => p₁ < p₀), (1 : ℝ)) =
      ∑ p₀ ∈ S_med k, ∑ _p₁ ∈ (S_med k).filter (fun p₁ => p₁ < p₀),
        (if S_small k = ∅ then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p₀ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  unfold roughWeightTypeI roughWeightCrossII
  have hexp :
      (if S_small k = ∅ then (1 : ℝ) else 0) *
        (1 - (∑ _p₀ ∈ S_med k, (1 : ℝ))
          + ∑ p₀ ∈ S_med k, ∑ _p₁ ∈ (S_med k).filter (fun p₁ => p₁ < p₀), (1 : ℝ))
      = (if S_small k = ∅ then (1 : ℝ) else 0)
        - (if S_small k = ∅ then (1 : ℝ) else 0) * (∑ _p₀ ∈ S_med k, (1 : ℝ))
        + (if S_small k = ∅ then (1 : ℝ) else 0) *
            (∑ p₀ ∈ S_med k, ∑ _p₁ ∈ (S_med k).filter (fun p₁ => p₁ < p₀), (1 : ℝ)) := by ring
  rw [hexp, hmul1, hmul2, hsum1, hsum2, h0]
  ring

/-! ### 3. Deleted-interval contribution with Minor #1 quotient form -/

/-- Exact deleted-interval weight via Referee Minor #1:
    for I = primes in [x^A, x^C], if roughWeight depends only on primes < x^A,
    then 1_{exists p in I, p | k} * W(k) = sum_{p in I, p | k} 1_{p <= min(I cap div(k/p))} * W(k/p). -/
def deletedIntervalWeight (S_small S_med : ℕ → Finset ℕ) (I : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ p ∈ I.filter (fun p => p ∣ k),
    if (∀ q ∈ I.filter (fun q => q ∣ k / p), p ≤ q) then
      roughWeight S_small S_med (k / p)
    else 0

theorem filteredRoughWeight_eq_three_pieces
    (S_small S_med : ℕ → Finset ℕ) (I : Finset ℕ) (R₀ : ℕ) (R₁ : ℕ → ℕ) (k : ℕ)
    (hk : 0 < k) (hI_prime : ∀ p ∈ I, Nat.Prime p)
    (hR₀ : 2 ≤ R₀) (hR₁ : ∀ p₀ ∈ S_med k, 2 ≤ R₁ p₀)
    (hpos : ∀ p ∈ S_small k, 1 ≤ p)
    (hW_inv : ∀ p ∈ I, p ∣ k → roughWeight S_small S_med k = roughWeight S_small S_med (k / p)) :
    filteredRoughWeight S_small S_med (fun m => I.filter (fun p => p ∣ m)) k =
      roughWeightTypeI S_small S_med R₀ R₁ k
      + roughWeightCrossII S_small S_med R₀ R₁ k
      - deletedIntervalWeight S_small S_med I k := by
  rw [filteredRoughWeight_eq_sub]
  have hdel := rough_weight_delete_interval_identity hk I hI_prime (roughWeight S_small S_med) hW_inv
  have hraw := roughWeight_eq_typeI_add_crossII S_small S_med R₀ R₁ k hR₀ hR₁ hpos
  unfold deletedIntervalWeight
  rw [hdel, hraw]

/-! ### 4. Upper-sieve transfer inequality on any modulus block -/

/-- Master transfer theorem for Path B (R4 Section 6.2):
    On any finite modulus block K_blk containing target primes P_tgt, with nonnegative block
    weight W_blk, nonnegative physical sequence A, and model sequence M, if the Type I error,
    first-crossing Type II error, and deleted-interval Type II error are bounded by E_I, E_II, E_del,
    then sum_{p in P_tgt} W_blk(p) * A(p) <= sum_{k in K_blk} W_blk(k) * W_filt(k) * M(k) + E_I + E_II + E_del. -/
theorem block_upper_sieve_transfer
    (K_blk P_tgt : Finset ℕ) (hP_sub : P_tgt ⊆ K_blk)
    (S_small S_med : ℕ → Finset ℕ) (I : Finset ℕ) (R₀ : ℕ) (R₁ : ℕ → ℕ)
    (W_blk A M : ℕ → ℝ) (E_I E_II E_del : ℝ)
    (hW_blk : ∀ k ∈ K_blk, 0 ≤ W_blk k)
    (hA : ∀ k ∈ K_blk, 0 ≤ A k)
    (hk_pos : ∀ k ∈ K_blk, 0 < k)
    (hI_prime : ∀ p ∈ I, Nat.Prime p)
    (hR₀ : 2 ≤ R₀)
    (hR₁ : ∀ k ∈ K_blk, ∀ p₀ ∈ S_med k, 2 ≤ R₁ p₀)
    (hpos : ∀ k ∈ K_blk, ∀ p ∈ S_small k, 1 ≤ p)
    (hW_inv : ∀ k ∈ K_blk, ∀ p ∈ I, p ∣ k →
      roughWeight S_small S_med k = roughWeight S_small S_med (k / p))
    (hP_one : ∀ p ∈ P_tgt,
      S_small p = ∅ ∧ S_med p = ∅ ∧ I.filter (fun q => q ∣ p) = ∅)
    (hE_I : |∑ k ∈ K_blk, W_blk k * roughWeightTypeI S_small S_med R₀ R₁ k * (A k - M k)| ≤ E_I)
    (hE_II : |∑ k ∈ K_blk, W_blk k * roughWeightCrossII S_small S_med R₀ R₁ k * (A k - M k)| ≤ E_II)
    (hE_del : |∑ k ∈ K_blk, W_blk k * deletedIntervalWeight S_small S_med I k * (A k - M k)| ≤ E_del) :
    (∑ p ∈ P_tgt, W_blk p * A p) ≤
      (∑ k ∈ K_blk,
        W_blk k * filteredRoughWeight S_small S_med (fun m => I.filter (fun q => q ∣ m)) k * M k)
      + E_I + E_II + E_del := by
  let Wf := filteredRoughWeight S_small S_med (fun m => I.filter (fun q => q ∣ m))
  have hprime_le : (∑ p ∈ P_tgt, W_blk p * A p) ≤ ∑ k ∈ K_blk, W_blk k * Wf k * A k := by
    have hEq : (∑ p ∈ P_tgt, W_blk p * A p) = ∑ p ∈ P_tgt, W_blk p * Wf p * A p := by
      apply Finset.sum_congr rfl
      intro p hp
      rcases hP_one p hp with ⟨h1, h2, h3⟩
      have hwf1 : Wf p = 1 := filteredRoughWeight_eq_one_of_empty S_small S_med
        (fun m => I.filter (fun q => q ∣ m)) h1 h2 h3
      rw [hwf1, mul_one]
    rw [hEq]
    apply Finset.sum_le_sum_of_subset_of_nonneg hP_sub
    intro k hk _
    have h1 := hW_blk k hk
    have h2 : 0 ≤ Wf k := filteredRoughWeight_nonneg _ _ _ k
    have h3 := hA k hk
    positivity
  have hdiff :
      (∑ k ∈ K_blk, W_blk k * Wf k * A k) - (∑ k ∈ K_blk, W_blk k * Wf k * M k) =
      (∑ k ∈ K_blk, W_blk k * roughWeightTypeI S_small S_med R₀ R₁ k * (A k - M k))
      + (∑ k ∈ K_blk, W_blk k * roughWeightCrossII S_small S_med R₀ R₁ k * (A k - M k))
      - (∑ k ∈ K_blk, W_blk k * deletedIntervalWeight S_small S_med I k * (A k - M k)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have h3p := filteredRoughWeight_eq_three_pieces S_small S_med I R₀ R₁ k
      (hk_pos k hk) hI_prime hR₀ (hR₁ k hk) (hpos k hk) (hW_inv k hk)
    change W_blk k * Wf k * A k - W_blk k * Wf k * M k = _
    have hwf : Wf k = roughWeightTypeI S_small S_med R₀ R₁ k
        + roughWeightCrossII S_small S_med R₀ R₁ k
        - deletedIntervalWeight S_small S_med I k := h3p
    rw [hwf]
    ring
  have h1 := (abs_le.mp hE_I).2
  have h2 := (abs_le.mp hE_II).2
  have h3 := (abs_le.mp hE_del).1
  linarith

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes
