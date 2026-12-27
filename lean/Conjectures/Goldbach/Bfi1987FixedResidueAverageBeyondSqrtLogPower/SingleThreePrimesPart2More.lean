import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleSeparation
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleThreePrimesPart2
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ThreePrimesPart2
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

def sg20_shortIcc (Y : ℝ) (j J t : ℕ) : Finset ℕ := Finset.Icc (h5ThreePrimes_shortLo j J t) (h5ThreePrimes_shortHi Y j J t)

lemma sg20_sum_Icc_eq_one_add_short_intervals {β : Type*} [AddCommMonoid β]
    {Y : ℝ} {J : ℕ} (hY : 1 ≤ Y) (hJ : 1 ≤ J) (f : ℕ → β) :
    (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, f d) =
      f 1 + ∑ j ∈ Finset.range (Nat.log 2 ⌊Y⌋₊ + 1), ∑ t ∈ Finset.range J, ∑ d ∈ sg20_shortIcc Y j J t, f d := by
  let kY : ℕ := Nat.log 2 ⌊Y⌋₊ + 1
  have hFlY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor hY
  have hIccSplit : Finset.Icc 1 ⌊Y⌋₊ = insert 1 (Finset.Ioc 1 ⌊Y⌋₊) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hIccSplit, Finset.sum_insert (by simp)]
  congr 1
  have hSlice : ∀ j ∈ Finset.range kY,
      (Finset.range J).biUnion (sg20_shortIcc Y j J) = Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) ⌊Y⌋₊) := fun j _ => by
    have h2jDiff : 2 * 2 ^ j - 2 ^ j = 2 ^ j := by omega
    have hBi := biUnion_subIoc (a := 2 ^ j) (b := 2 * 2 ^ j) (K := J) (by omega) hJ
    ext d; simp only [Finset.mem_biUnion, Finset.mem_range, sg20_shortIcc, h5ThreePrimes_shortLo, h5ThreePrimes_shortHi, Finset.mem_Icc, Finset.mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨t, ht, h1, h2, h3⟩
      have hmem : d ∈ subIoc (2 ^ j) (2 * 2 ^ j) J t := by
        dsimp [subIoc]; rw [h2jDiff]; exact Finset.mem_Ioc.mpr ⟨by omega, h2⟩
      have hmem2 : d ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j) := subIoc_subset hJ ht hmem
      exact ⟨(Finset.mem_Ioc.mp hmem2).1, (Finset.mem_Ioc.mp hmem2).2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hmem : d ∈ (Finset.range J).biUnion (subIoc (2 ^ j) (2 * 2 ^ j) J) := by
        rw [hBi]; exact Finset.mem_Ioc.mpr ⟨h1, h2⟩
      obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp hmem
      dsimp [subIoc] at hdt; rw [h2jDiff] at hdt
      obtain ⟨hd1, hd2⟩ := Finset.mem_Ioc.mp hdt
      exact ⟨t, Finset.mem_range.mp ht, by omega, hd2, h3⟩
  have hDisjT : ∀ j : ℕ, Set.PairwiseDisjoint (Finset.range J : Set ℕ) (sg20_shortIcc Y j J) := fun j t₁ ht₁ t₂ ht₂ hne => by
    have h2jDiff : 2 * 2 ^ j - 2 ^ j = 2 ^ j := by omega
    have hD := pairwiseDisjoint_subIoc (2 ^ j) (2 * 2 ^ j) J ht₁ ht₂ hne
    refine Finset.disjoint_left.mpr fun d h1 h2 => ?_
    have hSub : ∀ t, sg20_shortIcc Y j J t ⊆ subIoc (2 ^ j) (2 * 2 ^ j) J t := fun t u hu => by
      obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp hu
      dsimp [subIoc]; rw [h2jDiff]; exact Finset.mem_Ioc.mpr ⟨by dsimp [h5ThreePrimes_shortLo] at hu1; omega, hu2.trans (min_le_left _ _)⟩
    exact Finset.disjoint_left.mp hD (hSub t₁ h1) (hSub t₂ h2)
  have hOuterEq : Finset.Ioc 1 ⌊Y⌋₊ = (Finset.range kY).biUnion (fun j => Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) ⌊Y⌋₊)) := by
    ext d; simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range, le_min_iff]
    constructor
    · rintro ⟨hd1, hdY⟩
      have hmem := h5ThreePrimes_Ioc_one_subset_biUnion_dyadicIoc ⌊Y⌋₊ (Finset.mem_Ioc.mpr ⟨hd1, hdY⟩)
      obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hdj
      rw [mul_one, show (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) by norm_cast, Nat.floor_natCast] at hlo
      rw [mul_one, show (2 : ℝ) * (2 : ℝ) ^ j = ((2 * 2 ^ j : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast] at hhi
      exact ⟨j, Finset.mem_range.mp hj, hlo, hhi, hdY⟩
    · rintro ⟨j, _, hlo, _, hdY⟩
      exact ⟨lt_of_le_of_lt (Nat.one_le_pow j 2 (by norm_num)) hlo, hdY⟩
  have hDisjJ : Set.PairwiseDisjoint (Finset.range kY : Set ℕ) (fun j => Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) ⌊Y⌋₊)) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun d h1 h2 => ?_
    obtain ⟨h1a, h1b⟩ := Finset.mem_Ioc.mp h1; obtain ⟨h2a, h2b⟩ := Finset.mem_Ioc.mp h2
    have h1c := h1b.trans (min_le_left _ _); have h2c := h2b.trans (min_le_left _ _)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hgt
      omega
  rw [hOuterEq, Finset.sum_biUnion hDisjJ]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← hSlice j hj, Finset.sum_biUnion (hDisjT j)]

lemma sg20_harmonic_sum_le_log2_add_two (M : ℕ) :
    (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ)) ≤ (Nat.log 2 M : ℝ) + 2 := by
  by_cases hM : M = 0
  · subst hM; simp
  · have hSub : Finset.Icc 1 M ⊆ insert 1 ((Finset.range (Nat.log 2 M + 1)).biUnion
        (fun j => Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j))) := by
      intro d hd
      obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
      by_cases hdEq : d = 1
      · exact Finset.mem_insert.mpr (Or.inl hdEq)
      · refine Finset.mem_insert.mpr (Or.inr ?_)
        have hmem := h5ThreePrimes_Ioc_one_subset_biUnion_dyadicIoc M (Finset.mem_Ioc.mpr ⟨by omega, hdM⟩)
        obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hdj
        rw [mul_one, show (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) by norm_cast, Nat.floor_natCast] at hlo
        rw [mul_one, show (2 : ℝ) * (2 : ℝ) ^ j = ((2 * 2 ^ j : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast] at hhi
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_Ioc.mpr ⟨hlo, hhi⟩⟩
    have hDisjJ : Set.PairwiseDisjoint (Finset.range (Nat.log 2 M + 1) : Set ℕ) (fun j => Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j)) := by
      intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun d h1 h2 => ?_
      obtain ⟨h1a, h1b⟩ := Finset.mem_Ioc.mp h1; obtain ⟨h2a, h2b⟩ := Finset.mem_Ioc.mp h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hgt
        omega
    have hEachJ : ∀ j : ℕ, (∑ d ∈ Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j), (1 : ℝ) / (d : ℝ)) ≤ 1 := fun j => by
      have h2jPos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos (show 0 < 2 by norm_num)
      calc _ ≤ ∑ _d ∈ Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j), (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            exact one_div_le_one_div_of_le h2jPos (by exact_mod_cast (Finset.mem_Ioc.mp hd).1.le)
        _ = ((Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j)).card : ℝ) * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by simp
        _ = ((2 ^ j : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
            rw [Nat.card_Ioc, show 2 * 2 ^ j - 2 ^ j = 2 ^ j by omega]
        _ = 1 := mul_one_div_cancel h2jPos.ne'
    have hNotIn : (1 : ℕ) ∉ (Finset.range (Nat.log 2 M + 1)).biUnion (fun j => Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j)) := by
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc, not_exists, not_and]
      intro j _ h1 _; exact absurd h1 (not_lt.mpr (Nat.one_le_pow j 2 (by norm_num)))
    calc _ ≤ ∑ d ∈ insert 1 ((Finset.range (Nat.log 2 M + 1)).biUnion (fun j => Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j))),
              (1 : ℝ) / (d : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ = 1 + ∑ d ∈ (Finset.range (Nat.log 2 M + 1)).biUnion (fun j => Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j)),
              (1 : ℝ) / (d : ℝ) := by rw [Finset.sum_insert hNotIn]; norm_num
      _ = 1 + ∑ j ∈ Finset.range (Nat.log 2 M + 1), ∑ d ∈ Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j), (1 : ℝ) / (d : ℝ) := by
            rw [Finset.sum_biUnion hDisjJ]
      _ ≤ 1 + ∑ _j ∈ Finset.range (Nat.log 2 M + 1), (1 : ℝ) := add_le_add le_rfl (Finset.sum_le_sum fun j _ => hEachJ j)

      _ = (Nat.log 2 M : ℝ) + 2 := by simp; ring

lemma sg20_sepCK_def (B₀ r : ℕ) (A : ℝ) :
    h5ThreePrimes_sepCK B₀ r A = ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 2 * r) + 300⌉₊ := by
  exact sg20_keepNat_eq _

lemma sg20_threePrimes_decouple_d_diff_eq
    {a : ℤ} {x Y : ℝ} {L U J : ℕ} {S_a S_b : Finset ℕ} {w_a w_b α : ℕ → ℂ} {A_of : ℕ → ℕ}
    (hY1 : 1 ≤ Y) (hJge1 : 1 ≤ J) (hL1 : 1 ≤ L)
    (hAofOnPiece : ∀ j ∈ Finset.range (Nat.log 2 ⌊Y⌋₊ + 1), ∀ t ∈ Finset.range J, ∀ d ∈ sg20_shortIcc Y j J t,
      A_of d = h5ThreePrimes_shortLo j J t)
    (hAof2A : ∀ d ∈ Finset.Ioc 1 ⌊Y⌋₊, 1 ≤ A_of d ∧ d ≤ 2 * A_of d)
    (q : ℕ) :
    let kY : ℕ := Nat.log 2 ⌊Y⌋₊ + 1
    let All := ((S_a ×ˢ S_b) ×ˢ (Finset.Icc 1 ⌊Y⌋₊ ×ˢ Finset.Icc 1 U)).filter (fun t => t.2.1 * t.2.2 ≤ 2 * U)
    let isBadDN : ℕ → ℕ → Prop := fun d n =>
      d ∈ Finset.Ioc 1 ⌊Y⌋₊ ∧ IsRoughGt (z0Param x) n ∧
      ((d * n ∈ Finset.Icc L U) ≠ (n ∈ Finset.Icc ((L - 1) / A_of d + 1) (U / A_of d)))
    let Bad_dec := All.filter (fun t => isBadDN t.2.1 t.2.2)
    let prod4 : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2
    let coeff4 : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun t =>
      (if t.2.1 * t.2.2 ∈ Finset.Icc L U then (1 : ℂ) else -1) * (w_a t.1.1 * w_b t.1.2 * α t.2.1)
    (∑ u ∈ S_a, ∑ v ∈ S_b, ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
        ∑ n ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
          if d * n ∈ Finset.Icc L U then w_a u * w_b v * α d * apWeightC a q (u * v * d * n) else 0) -
     ((∑ u ∈ S_a, ∑ v ∈ S_b, ∑ n ∈ (Finset.Icc L U).filter (IsRoughGt (z0Param x)),
          w_a u * w_b v * α 1 * apWeightC a q (u * v * 1 * n)) +
      ∑ j ∈ Finset.range kY, ∑ t ∈ Finset.range J,
        let A_jt := h5ThreePrimes_shortLo j J t
        let B_jt := h5ThreePrimes_shortHi Y j J t
        ∑ u ∈ S_a, ∑ v ∈ S_b, ∑ d ∈ Finset.Icc A_jt B_jt,
          ∑ n ∈ (Finset.Icc ((L - 1) / A_jt + 1) (U / A_jt)).filter (IsRoughGt (z0Param x)),
            w_a u * w_b v * α d * apWeightC a q (u * v * d * n)) =
    ∑ t ∈ Bad_dec, coeff4 t * apWeightC a q (prod4 t) := by
  intro kY All isBadDN Bad_dec prod4 coeff4
  have hLhs1 : (∑ u ∈ S_a, ∑ v ∈ S_b, ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
        ∑ n ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
          if d * n ∈ Finset.Icc L U then w_a u * w_b v * α d * apWeightC a q (u * v * d * n) else 0) =
      (∑ u ∈ S_a, ∑ v ∈ S_b, ∑ n ∈ (Finset.Icc L U).filter (IsRoughGt (z0Param x)),
          w_a u * w_b v * α 1 * apWeightC a q (u * v * 1 * n)) +
      (∑ u ∈ S_a, ∑ v ∈ S_b, ∑ d ∈ Finset.Ioc 1 ⌊Y⌋₊, ∑ n ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
          if d * n ∈ Finset.Icc L U then w_a u * w_b v * α d * apWeightC a q (u * v * d * n) else 0) := by
    have hFlY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor hY1
    have hSplit : Finset.Icc 1 ⌊Y⌋₊ = insert 1 (Finset.Ioc 1 ⌊Y⌋₊) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    simp_rw [hSplit, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Ioc 1 ⌊Y⌋₊), Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, one_mul]
    constructor
    · rintro ⟨⟨_, _⟩, hL, hU⟩; exact ⟨⟨hL, hU⟩, by assumption⟩
    · rintro ⟨⟨hL, hU⟩, hR⟩; exact ⟨⟨⟨hL1.trans hL, hU⟩, hR⟩, hL, hU⟩
  have hRhs2 : (∑ j ∈ Finset.range kY, ∑ t ∈ Finset.range J,
        let A_jt := h5ThreePrimes_shortLo j J t
        let B_jt := h5ThreePrimes_shortHi Y j J t
        ∑ u ∈ S_a, ∑ v ∈ S_b, ∑ d ∈ Finset.Icc A_jt B_jt,
          ∑ n ∈ (Finset.Icc ((L - 1) / A_jt + 1) (U / A_jt)).filter (IsRoughGt (z0Param x)),
            w_a u * w_b v * α d * apWeightC a q (u * v * d * n)) =
      ∑ u ∈ S_a, ∑ v ∈ S_b, ∑ d ∈ Finset.Ioc 1 ⌊Y⌋₊, ∑ n ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
        if n ∈ Finset.Icc ((L - 1) / A_of d + 1) (U / A_of d)
        then w_a u * w_b v * α d * apWeightC a q (u * v * d * n) else 0 := by
    have hSwapUV : ∀ (g : ℕ → ℕ → ℕ → ℕ → ℂ),
        (∑ j ∈ Finset.range kY, ∑ t ∈ Finset.range J, ∑ u ∈ S_a, ∑ v ∈ S_b, g j t u v) =
        ∑ u ∈ S_a, ∑ v ∈ S_b, ∑ j ∈ Finset.range kY, ∑ t ∈ Finset.range J, g j t u v := fun g => by
      calc _ = ∑ j ∈ Finset.range kY, ∑ u ∈ S_a, ∑ v ∈ S_b, ∑ t ∈ Finset.range J, g j t u v := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hSwapUV]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hPart := sg20_sum_Icc_eq_one_add_short_intervals hY1 hJge1
      (fun d => if d = 1 then (0 : ℂ) else
        ∑ n ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
          if n ∈ Finset.Icc ((L - 1) / A_of d + 1) (U / A_of d)
          then w_a u * w_b v * α d * apWeightC a q (u * v * d * n) else 0)
    have hIccS : Finset.Icc 1 ⌊Y⌋₊ = insert 1 (Finset.Ioc 1 ⌊Y⌋₊) := by
      have hFlY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor hY1
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hIccS, Finset.sum_insert (by simp)] at hPart
    simp only [↓reduceIte, zero_add] at hPart
    have hOnIoc : (∑ d ∈ Finset.Ioc 1 ⌊Y⌋₊, if d = 1 then (0 : ℂ) else
          ∑ n ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
            if n ∈ Finset.Icc ((L - 1) / A_of d + 1) (U / A_of d)
            then w_a u * w_b v * α d * apWeightC a q (u * v * d * n) else 0) =
        ∑ d ∈ Finset.Ioc 1 ⌊Y⌋₊, ∑ n ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
          if n ∈ Finset.Icc ((L - 1) / A_of d + 1) (U / A_of d)
          then w_a u * w_b v * α d * apWeightC a q (u * v * d * n) else 0 :=
      Finset.sum_congr rfl fun d hd => by
        have : d ≠ 1 := by have := (Finset.mem_Ioc.mp hd).1; omega
        simp only [this, ↓reduceIte]
    rw [← hOnIoc, hPart]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun t ht =>
      Finset.sum_congr rfl fun d hd => ?_
    have hdNe1 : d ≠ 1 := by
      have h1 : 2 ^ j < h5ThreePrimes_shortLo j J t := Nat.lt_succ_of_le (Nat.le_add_right _ _)
      have h2 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have h3 := (Finset.mem_Icc.mp hd).1; omega
    simp only [hdNe1, ↓reduceIte, hAofOnPiece j hj t ht d hd]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
    have hDivLe : U / h5ThreePrimes_shortLo j J t ≤ U := Nat.div_le_self U _
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hR⟩; exact ⟨⟨⟨Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hlo, hhi.trans hDivLe⟩, hR⟩, hlo, hhi⟩
    · rintro ⟨⟨⟨_, _⟩, hR⟩, hlo, hhi⟩; exact ⟨⟨hlo, hhi⟩, hR⟩
  rw [hLhs1, hRhs2, add_sub_add_left_eq_sub]
  simp_rw [← Finset.sum_sub_distrib]
  rw [show (∑ u ∈ S_a, ∑ v ∈ S_b, ∑ d ∈ Finset.Ioc 1 ⌊Y⌋₊, ∑ n ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
        ((if d * n ∈ Finset.Icc L U then w_a u * w_b v * α d * apWeightC a q (u * v * d * n) else 0) -
         (if n ∈ Finset.Icc ((L - 1) / A_of d + 1) (U / A_of d) then w_a u * w_b v * α d * apWeightC a q (u * v * d * n) else 0))) =
      ∑ t ∈ (S_a ×ˢ S_b) ×ˢ (Finset.Ioc 1 ⌊Y⌋₊ ×ˢ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x))),
        ((if t.2.1 * t.2.2 ∈ Finset.Icc L U then w_a t.1.1 * w_b t.1.2 * α t.2.1 * apWeightC a q (prod4 t) else 0) -
         (if t.2.2 ∈ Finset.Icc ((L - 1) / A_of t.2.1 + 1) (U / A_of t.2.1)
          then w_a t.1.1 * w_b t.1.2 * α t.2.1 * apWeightC a q (prod4 t) else 0)) by
    symm; rw [Finset.sum_product, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_product ..]
  have hBadSubProd : Bad_dec ⊆ (S_a ×ˢ S_b) ×ˢ (Finset.Ioc 1 ⌊Y⌋₊ ×ˢ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x))) := by
    intro t ht
    obtain ⟨htAll, hdIoc, hnR, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨huv, hdn⟩ := Finset.mem_product.mp (Finset.mem_filter.mp htAll).1
    exact Finset.mem_product.mpr ⟨huv, Finset.mem_product.mpr ⟨hdIoc, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hdn).2, hnR⟩⟩⟩
  symm
  refine Finset.sum_subset_zero_on_sdiff hBadSubProd ?_ ?_
  · intro t ht
    obtain ⟨htP, htNot⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨huv, hdn⟩ := Finset.mem_product.mp htP
    obtain ⟨hdIoc, hnF⟩ := Finset.mem_product.mp hdn
    obtain ⟨hnI, hnR⟩ := Finset.mem_filter.mp hnF
    have hdIcc : t.2.1 ∈ Finset.Icc 1 ⌊Y⌋₊ := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hdIoc).1; omega, (Finset.mem_Ioc.mp hdIoc).2⟩
    by_cases h1 : t.2.1 * t.2.2 ∈ Finset.Icc L U
    · by_cases h2 : t.2.2 ∈ Finset.Icc ((L - 1) / A_of t.2.1 + 1) (U / A_of t.2.1)
      · simp [h1, h2]
      · exfalso
        have hle2U : t.2.1 * t.2.2 ≤ 2 * U := (Finset.mem_Icc.mp h1).2.trans (by omega)
        exact htNot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huv, Finset.mem_product.mpr ⟨hdIcc, hnI⟩⟩, hle2U⟩,
          hdIoc, hnR, by simp [h1, h2]⟩)
    · by_cases h2 : t.2.2 ∈ Finset.Icc ((L - 1) / A_of t.2.1 + 1) (U / A_of t.2.1)
      · exfalso
        obtain ⟨hA1, hd2A⟩ := hAof2A t.2.1 hdIoc
        have hAn : t.2.2 * A_of t.2.1 ≤ U := (Nat.le_div_iff_mul_le (by omega)).mp (Finset.mem_Icc.mp h2).2
        have hAn' : A_of t.2.1 * t.2.2 ≤ U := by rwa [mul_comm] at hAn
        have hle2U : t.2.1 * t.2.2 ≤ 2 * U := (Nat.mul_le_mul_right t.2.2 hd2A).trans (by linarith only [hAn'])
        exact htNot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huv, Finset.mem_product.mpr ⟨hdIcc, hnI⟩⟩, hle2U⟩,
          hdIoc, hnR, by simp [h1, h2]⟩)
      · simp [h1, h2]
  · intro t ht
    obtain ⟨_, _, _, hNeq⟩ := Finset.mem_filter.mp ht
    dsimp only [coeff4]
    by_cases h1 : t.2.1 * t.2.2 ∈ Finset.Icc L U
    · have h2 : t.2.2 ∉ Finset.Icc ((L - 1) / A_of t.2.1 + 1) (U / A_of t.2.1) := by
        intro h2; exact hNeq (by simp [h1, h2])
      simp only [h1, h2, ↓reduceIte, one_mul, sub_zero]
    · have h2 : t.2.2 ∈ Finset.Icc ((L - 1) / A_of t.2.1 + 1) (U / A_of t.2.1) := by
        by_contra h2; exact hNeq (by simp [h1, h2])
      simp only [h1, h2, ↓reduceIte]; ring

lemma sg_h5ThreePrimes_threePrimes_decouple_d_le
    {a : ℤ} {A c₂ : ℝ} (hA : 0 < A) (hc2 : 0 < c₂) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ Y P_a P_b P_c : ℝ) (L U : ℕ) (S_a S_b : Finset ℕ) (w_a w_b α : ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ Y → Y ≤ x ^ ((1 : ℝ) / 16) →
        x ^ ((1 : ℝ) / 7) ≤ P_c →
        1 ≤ P_a → 1 ≤ P_b → P_a * P_b * P_c ≤ c₂ * x →
        1 ≤ L → U ≤ ⌊2 * P_c⌋₊ →
        (∀ u ∈ S_a, 1 ≤ u ∧ u ≤ ⌊4 * P_a⌋₊) →
        (∀ v ∈ S_b, 1 ≤ v ∧ v ≤ ⌊4 * P_b⌋₊) →
        DivisorBounded 1 w_a → DivisorBounded 1 w_b → (∀ d, ‖α d‖ ≤ 1) →
        let J : ℕ := ⌊(Real.log x) ^ (h5ThreePrimes_smallSetsExp 2 3 A + 2)⌋₊
        let kY : ℕ := Nat.log 2 ⌊Y⌋₊ + 1
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖(∑ u ∈ S_a, ∑ v ∈ S_b, ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
                ∑ n ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
                  if d * n ∈ Finset.Icc L U then w_a u * w_b v * α d * apWeightC a (q₁ * q₂) (u * v * d * n) else 0) -
             ((∑ u ∈ S_a, ∑ v ∈ S_b, ∑ n ∈ (Finset.Icc L U).filter (IsRoughGt (z0Param x)),
                  w_a u * w_b v * α 1 * apWeightC a (q₁ * q₂) (u * v * 1 * n)) +
              ∑ j ∈ Finset.range kY, ∑ t ∈ Finset.range J,
                let A_jt := h5ThreePrimes_shortLo j J t
                let B_jt := h5ThreePrimes_shortHi Y j J t
                ∑ u ∈ S_a, ∑ v ∈ S_b, ∑ d ∈ Finset.Icc A_jt B_jt,
                  ∑ n ∈ (Finset.Icc ((L - 1) / A_jt + 1) (U / A_jt)).filter (IsRoughGt (z0Param x)),
                    w_a u * w_b v * α d * apWeightC a (q₁ * q₂) (u * v * d * n))‖ ≤
          C_dec * x / (Real.log x) ^ A := by
  let E_bad : ℕ := h5ThreePrimes_smallSetsExp 2 3 A
  let E_dec : ℕ := E_bad + 2
  obtain ⟨C_dec, hCdecPos, x_ss, hxSS16, hSS⟩ :=
    sg_h5ThreePrimes_threePrimes_smallSets_q1q2_le (ι := (ℕ × ℕ) × (ℕ × ℕ)) 2 3 a A (64 * c₂) (1024 * c₂) hA (by positivity) (by positivity)
  have hEv : ∀ᶠ x : ℝ in atTop, 4 * (Real.log x) ^ E_dec ≤ x ^ ((9 : ℝ) / 112) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (E_dec : ℝ) (by norm_num : (0 : ℝ) < 9 / 112)).bound (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogPos.le _),
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16]) _), Real.rpow_natCast] at hx
    linarith only [hx]
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  refine ⟨C_dec, hCdecPos, max x_ss x_ev, hxSS16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ Y P_a P_b P_c L U S_a S_b w_a w_b α hx0 hQ1 hQ2 hQ34 hY1 hY16 hPc14 hPa1 hPb1 hProdLe
    hL1 hUle hSa hSb hDivA hDivB hα1 J kY
  have hxSS : x_ss ≤ x := (le_max_left _ _).trans hx0
  have hx16 : 16 ≤ x := hxSS16.trans hxSS
  have hxPos : 0 < x := by linarith only [hx16]
  have hLog4x : 4 * (Real.log x) ^ E_dec ≤ x ^ ((9 : ℝ) / 112) := hxEv x ((le_max_right _ _).trans hx0)
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  have hJgeHalf : (1 / 2) * (Real.log x) ^ E_dec ≤ (J : ℝ) := by
    have h1 : (Real.log x) ^ E_dec < (J : ℝ) + 1 := Nat.lt_floor_add_one ((Real.log x) ^ E_dec)
    have h2 : (2 : ℝ) ≤ (Real.log x) ^ E_dec :=
      hlogGe2.trans (by
        have hE1 : 1 ≤ E_dec := by have := h5ThreePrimes_smallSetsExp_ge_two 2 3 A; dsimp [E_dec, E_bad]; omega
        simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [hlogGe2]) hE1)
    linarith only [h1, h2]
  have hJge1 : 1 ≤ J := Nat.le_floor (one_le_pow₀ (by linarith only [hlogGe2]))
  have hJlePow : (J : ℝ) ≤ (Real.log x) ^ E_dec := Nat.floor_le (pow_nonneg hlogPos.le E_dec)
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJge1

  have hUniquePiece : ∀ d ∈ Finset.Ioc 1 ⌊Y⌋₊,
      ∃ j ∈ Finset.range kY, ∃ t ∈ Finset.range J, d ∈ sg20_shortIcc Y j J t := fun d hd => by
    obtain ⟨hd1, hdY⟩ := Finset.mem_Ioc.mp hd
    have hmem := h5ThreePrimes_Ioc_one_subset_biUnion_dyadicIoc ⌊Y⌋₊ (Finset.mem_Ioc.mpr ⟨hd1, hdY⟩)
    obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hdj
    rw [mul_one, show (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) by norm_cast, Nat.floor_natCast] at hlo
    rw [mul_one, show (2 : ℝ) * (2 : ℝ) ^ j = ((2 * 2 ^ j : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast] at hhi
    have hBi := biUnion_subIoc (a := 2 ^ j) (b := 2 * 2 ^ j) (K := J) (by omega) hJge1
    have h2jDiff : 2 * 2 ^ j - 2 ^ j = 2 ^ j := by omega
    have hmem2 : d ∈ (Finset.range J).biUnion (subIoc (2 ^ j) (2 * 2 ^ j) J) := by
      rw [hBi]; exact Finset.mem_Ioc.mpr ⟨hlo, hhi⟩
    obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp hmem2
    dsimp [subIoc] at hdt; rw [h2jDiff] at hdt
    obtain ⟨hd1', hd2'⟩ := Finset.mem_Ioc.mp hdt
    exact ⟨j, hj, t, ht, Finset.mem_Icc.mpr ⟨by dsimp [h5ThreePrimes_shortLo]; omega, le_min hd2' hdY⟩⟩
  let A_of : ℕ → ℕ := fun d =>
    if hd : d ∈ Finset.Ioc 1 ⌊Y⌋₊ then
      h5ThreePrimes_shortLo (hUniquePiece d hd).choose J (hUniquePiece d hd).choose_spec.2.choose
    else 1
  have hAofProps : ∀ d ∈ Finset.Ioc 1 ⌊Y⌋₊,
      1 ≤ A_of d ∧ A_of d ≤ d ∧ (d : ℝ) ≤ (A_of d : ℝ) * (1 + 1 / (J : ℝ)) ∧ d ≤ 2 * A_of d := fun d hd => by
    simp only [A_of, hd, ↓reduceDIte]
    set j := (hUniquePiece d hd).choose
    set t := (hUniquePiece d hd).choose_spec.2.choose
    have ht : t < J := Finset.mem_range.mp (hUniquePiece d hd).choose_spec.2.choose_spec.1
    have hdIn : d ∈ sg20_shortIcc Y j J t := (hUniquePiece d hd).choose_spec.2.choose_spec.2
    obtain ⟨hdLo, hdHi⟩ := Finset.mem_Icc.mp hdIn
    have hSP := h5ThreePrimes_isShortPiece_shortIcc (by linarith only [hY1]) hJge1 ht (hdLo.trans hdHi)
    have hdLeB : (d : ℝ) ≤ (h5ThreePrimes_shortHi Y j J t : ℝ) := by exact_mod_cast hdHi
    have hdLe2A : d ≤ 2 * h5ThreePrimes_shortLo j J t := by
      have : (h5ThreePrimes_shortHi Y j J t : ℝ) ≤ 2 * (h5ThreePrimes_shortLo j J t : ℝ) := by
        have h1J : (1 : ℝ) / (J : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hJge1) hJpos.le
        nlinarith only [hSP.2.2.2.1, h1J, Nat.cast_nonneg (α := ℝ) (h5ThreePrimes_shortLo j J t)]
      exact_mod_cast (hdLeB.trans this)
    exact ⟨hSP.1, hdLo, hdLeB.trans hSP.2.2.2.1, hdLe2A⟩
  have hAofOnPiece : ∀ j ∈ Finset.range kY, ∀ t ∈ Finset.range J, ∀ d ∈ sg20_shortIcc Y j J t,
      A_of d = h5ThreePrimes_shortLo j J t := fun j hj t ht d hd => by
    obtain ⟨hdLo, hdHi⟩ := Finset.mem_Icc.mp hd
    have h2j1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    have h2jLtLo : 2 ^ j < h5ThreePrimes_shortLo j J t := Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have hdIoc : d ∈ Finset.Ioc 1 ⌊Y⌋₊ := Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt h2j1 (h2jLtLo.trans_le hdLo), hdHi.trans (min_le_right _ _)⟩
    simp only [A_of, hdIoc, ↓reduceDIte]
    set j' := (hUniquePiece d hdIoc).choose
    set t' := (hUniquePiece d hdIoc).choose_spec.2.choose
    have ht' : t' < J := Finset.mem_range.mp (hUniquePiece d hdIoc).choose_spec.2.choose_spec.1
    have hdIn' : d ∈ sg20_shortIcc Y j' J t' := (hUniquePiece d hdIoc).choose_spec.2.choose_spec.2
    have hSP1 := h5ThreePrimes_isShortPiece_shortIcc (by linarith only [hY1]) hJge1 (Finset.mem_range.mp ht) (hdLo.trans hdHi)
    have hSP2 := h5ThreePrimes_isShortPiece_shortIcc (by linarith only [hY1]) hJge1 ht' ((Finset.mem_Icc.mp hdIn').1.trans (Finset.mem_Icc.mp hdIn').2)
    have hjEq : j' = j := by
      have h1a : 2 ^ j < d := h2jLtLo.trans_le hdLo
      have h1b : d ≤ 2 * 2 ^ j := by have := hSP1.2.2.2.2.2.2.2.2; rw [show (2 : ℝ) * ((2 ^ j : ℕ) : ℝ) = ((2 * 2 ^ j : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast] at this; exact hdHi.trans this
      have h2a : 2 ^ j' < d := (Nat.lt_succ_of_le (Nat.le_add_right _ _)).trans_le (Finset.mem_Icc.mp hdIn').1
      have h2b : d ≤ 2 * 2 ^ j' := by have := hSP2.2.2.2.2.2.2.2.2; rw [show (2 : ℝ) * ((2 ^ j' : ℕ) : ℝ) = ((2 * 2 ^ j' : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast] at this; exact (Finset.mem_Icc.mp hdIn').2.trans this
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 * 2 ^ j' ≤ 2 ^ j := by rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have : 2 * 2 ^ j ≤ 2 ^ j' := by rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hgt
        omega
    subst hjEq
    have htEq : t' = t := by
      by_contra hne
      have h2jDiff : 2 * 2 ^ j' - 2 ^ j' = 2 ^ j' := by omega
      have hD := pairwiseDisjoint_subIoc (2 ^ j') (2 * 2 ^ j') J (Finset.mem_range.mpr ht') ht hne
      have hSub : ∀ s, sg20_shortIcc Y j' J s ⊆ subIoc (2 ^ j') (2 * 2 ^ j') J s := fun s u hu => by
        obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp hu
        dsimp [subIoc]; rw [h2jDiff]; exact Finset.mem_Ioc.mpr ⟨by dsimp [h5ThreePrimes_shortLo] at hu1; omega, hu2.trans (min_le_left _ _)⟩
      exact Finset.disjoint_left.mp hD (hSub t' hdIn') (hSub t hd)
    rw [htEq]

  let All := ((S_a ×ˢ S_b) ×ˢ (Finset.Icc 1 ⌊Y⌋₊ ×ˢ Finset.Icc 1 U)).filter (fun t => t.2.1 * t.2.2 ≤ 2 * U)
  let isBadDN : ℕ → ℕ → Prop := fun d n =>
    d ∈ Finset.Ioc 1 ⌊Y⌋₊ ∧ IsRoughGt (z0Param x) n ∧
    ((d * n ∈ Finset.Icc L U) ≠ (n ∈ Finset.Icc ((L - 1) / A_of d + 1) (U / A_of d)))
  let Bad_dec := All.filter (fun t => isBadDN t.2.1 t.2.2)
  let prod4 : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2
  let coeff4 : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun t =>
    let sgn : ℂ := if t.2.1 * t.2.2 ∈ Finset.Icc L U then 1 else -1
    sgn * (w_a t.1.1 * w_b t.1.2 * α t.2.1)

  have hDiffEq : ∀ q : ℕ,
      (∑ u ∈ S_a, ∑ v ∈ S_b, ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
          ∑ n ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
            if d * n ∈ Finset.Icc L U then w_a u * w_b v * α d * apWeightC a q (u * v * d * n) else 0) -
       ((∑ u ∈ S_a, ∑ v ∈ S_b, ∑ n ∈ (Finset.Icc L U).filter (IsRoughGt (z0Param x)),
            w_a u * w_b v * α 1 * apWeightC a q (u * v * 1 * n)) +
        ∑ j ∈ Finset.range kY, ∑ t ∈ Finset.range J,
          let A_jt := h5ThreePrimes_shortLo j J t
          let B_jt := h5ThreePrimes_shortHi Y j J t
          ∑ u ∈ S_a, ∑ v ∈ S_b, ∑ d ∈ Finset.Icc A_jt B_jt,
            ∑ n ∈ (Finset.Icc ((L - 1) / A_jt + 1) (U / A_jt)).filter (IsRoughGt (z0Param x)),
              w_a u * w_b v * α d * apWeightC a q (u * v * d * n)) =
      ∑ t ∈ Bad_dec, coeff4 t * apWeightC a q (prod4 t) := fun q =>
    sg20_threePrimes_decouple_d_diff_eq hY1 hJge1 hL1 hAofOnPiece (fun d hd => ⟨(hAofProps d hd).1, (hAofProps d hd).2.2.2⟩) q
  simp_rw [hDiffEq]

  have hProdBd : ∀ t ∈ All, 1 ≤ prod4 t ∧ prod4 t ≤ ⌊64 * c₂ * x⌋₊ := fun t ht => by
    obtain ⟨htP, hdn2U⟩ := Finset.mem_filter.mp ht
    obtain ⟨huv, hdn⟩ := Finset.mem_product.mp htP
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨hd, hn⟩ := Finset.mem_product.mp hdn
    obtain ⟨hu1, huHi⟩ := hSa t.1.1 hu
    obtain ⟨hv1, hvHi⟩ := hSb t.1.2 hv
    have hd1 : 1 ≤ t.2.1 := (Finset.mem_Icc.mp hd).1
    have hn1 : 1 ≤ t.2.2 := (Finset.mem_Icc.mp hn).1
    refine ⟨by dsimp [prod4]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu1 hv1) hd1) hn1, Nat.le_floor ?_⟩
    have huR : (t.1.1 : ℝ) ≤ 4 * P_a := (Nat.cast_le.mpr huHi).trans (Nat.floor_le (by linarith only [hPa1]))
    have hvR : (t.1.2 : ℝ) ≤ 4 * P_b := (Nat.cast_le.mpr hvHi).trans (Nat.floor_le (by linarith only [hPb1]))
    have hdnR : ((t.2.1 * t.2.2 : ℕ) : ℝ) ≤ 4 * P_c := by
      have hUR : (U : ℝ) ≤ 2 * P_c := (Nat.cast_le.mpr hUle).trans (Nat.floor_le (by linarith only [hPc14, show (0 : ℝ) ≤ x ^ ((1 : ℝ) / 7) by positivity]))
      have : ((t.2.1 * t.2.2 : ℕ) : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast hdn2U
      linarith only [this, hUR]
    dsimp [prod4]; push_cast
    calc (t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)
        = ((t.1.1 : ℝ) * (t.1.2 : ℝ)) * ((t.2.1 : ℝ) * (t.2.2 : ℝ)) := by ring
      _ ≤ ((4 * P_a) * (4 * P_b)) * (4 * P_c) :=
          mul_le_mul (mul_le_mul huR hvR (Nat.cast_nonneg _) (by linarith only [hPa1]))
            (by simpa only [Nat.cast_mul] using hdnR) (by positivity) (by positivity)
      _ = 64 * (P_a * P_b * P_c) := by ring
      _ ≤ 64 * (c₂ * x) := mul_le_mul_of_nonneg_left hProdLe (by norm_num)
      _ = 64 * c₂ * x := by ring
  have hCoeffBd : ∀ t ∈ All, ‖coeff4 t‖ ≤ ((prod4 t).divisors.card : ℝ) ^ 2 := fun t ht => by
    obtain ⟨htP, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨huv, hdn⟩ := Finset.mem_product.mp htP
    have hu1 : 1 ≤ t.1.1 := (hSa t.1.1 (Finset.mem_product.mp huv).1).1
    have hv1 : 1 ≤ t.1.2 := (hSb t.1.2 (Finset.mem_product.mp huv).2).1
    have hpr1 : 1 ≤ prod4 t := (hProdBd t ht).1
    have hpr0 : prod4 t ≠ 0 := by omega
    have hDu : (t.1.1.divisors.card : ℝ) ≤ ((prod4 t).divisors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 ⟨t.1.2 * t.2.1 * t.2.2, by dsimp [prod4]; ring⟩))
    have hDv : (t.1.2.divisors.card : ℝ) ≤ ((prod4 t).divisors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 ⟨t.1.1 * t.2.1 * t.2.2, by dsimp [prod4]; ring⟩))
    have hSgn : ‖(if t.2.1 * t.2.2 ∈ Finset.Icc L U then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
    dsimp only [coeff4]; rw [norm_mul, hSgn, one_mul, norm_mul, norm_mul]
    have hwa : ‖w_a t.1.1‖ ≤ ((prod4 t).divisors.card : ℝ) := by
      have := hDivA t.1.1 hu1; rw [Real.rpow_one] at this; exact this.trans hDu
    have hwb : ‖w_b t.1.2‖ ≤ ((prod4 t).divisors.card : ℝ) := by
      have := hDivB t.1.2 hv1; rw [Real.rpow_one] at this; exact this.trans hDv
    calc ‖w_a t.1.1‖ * ‖w_b t.1.2‖ * ‖α t.2.1‖
        ≤ (((prod4 t).divisors.card : ℝ) * ((prod4 t).divisors.card : ℝ)) * 1 :=
          mul_le_mul (mul_le_mul hwa hwb (norm_nonneg _) (Nat.cast_nonneg _)) (hα1 t.2.1) (norm_nonneg _) (by positivity)
      _ = ((prod4 t).divisors.card : ℝ) ^ 2 := by ring
  have hFib : ∀ n ∈ Finset.Icc 1 ⌊64 * c₂ * x⌋₊, (All.filter (fun t => prod4 t = n)).card ≤ n.divisors.card ^ 3 := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    let f : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × ℕ := fun t => ((t.1.1, t.1.2), t.2.1)
    have hInj : Set.InjOn f (All.filter (fun t => prod4 t = n)) := by
      intro t₁ h1 t₂ h2 heq
      have hp1 : prod4 t₁ = n := (Finset.mem_filter.mp h1).2
      have hp2 : prod4 t₂ = n := (Finset.mem_filter.mp h2).2
      have h1a : t₁.1.1 = t₂.1.1 := congrArg (fun z => z.1.1) heq
      have h1b : t₁.1.2 = t₂.1.2 := congrArg (fun z => z.1.2) heq
      have h1c : t₁.2.1 = t₂.2.1 := congrArg (fun z => z.2) heq
      have hpos : 0 < t₁.1.1 * t₁.1.2 * t₁.2.1 := by
        have := (hProdBd t₁ (Finset.mem_filter.mp h1).1).1; dsimp [prod4] at this; exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at this; omega
      have h1d : t₁.2.2 = t₂.2.2 := Nat.eq_of_mul_eq_mul_left hpos (by dsimp [prod4] at hp1 hp2; rw [h1a, h1b, h1c] at hp1 ⊢; exact hp1.trans hp2.symm)
      ext <;> assumption
    have hImg : (All.filter (fun t => prod4 t = n)).image f ⊆ (n.divisors ×ˢ n.divisors) ×ˢ n.divisors := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      have hp : t.1.1 * t.1.2 * t.2.1 * t.2.2 = n := (Finset.mem_filter.mp ht).2
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨⟨t.1.2 * t.2.1 * t.2.2, by linarith only [hp, show t.1.1 * (t.1.2 * t.2.1 * t.2.2) = t.1.1 * t.1.2 * t.2.1 * t.2.2 by ring]⟩, hn0⟩,
         Nat.mem_divisors.mpr ⟨⟨t.1.1 * t.2.1 * t.2.2, by linarith only [hp, show t.1.2 * (t.1.1 * t.2.1 * t.2.2) = t.1.1 * t.1.2 * t.2.1 * t.2.2 by ring]⟩, hn0⟩⟩,
        Nat.mem_divisors.mpr ⟨⟨t.1.1 * t.1.2 * t.2.2, by linarith only [hp, show t.2.1 * (t.1.1 * t.1.2 * t.2.2) = t.1.1 * t.1.2 * t.2.1 * t.2.2 by ring]⟩, hn0⟩⟩
    calc (All.filter (fun t => prod4 t = n)).card = ((All.filter (fun t => prod4 t = n)).image f).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ ((n.divisors ×ˢ n.divisors) ×ˢ n.divisors).card := Finset.card_le_card hImg
      _ = n.divisors.card ^ 3 := by simp [Finset.card_product]; ring

  have hBadCard : (Bad_dec.card : ℝ) ≤ (1024 * c₂) * x / (Real.log x) ^ E_bad := by
    let BadDN : ℕ → Finset ℕ := fun d => (Finset.Icc 1 U).filter (fun n => isBadDN d n)
    have hBadSubProd : Bad_dec ⊆ (S_a ×ˢ S_b) ×ˢ ((Finset.Ioc 1 ⌊Y⌋₊).sigma BadDN).map
        ⟨fun p => (p.1, p.2), by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl⟩ := by
      intro t ht
      obtain ⟨htAll, hBad⟩ := Finset.mem_filter.mp ht
      obtain ⟨huv, hdn⟩ := Finset.mem_product.mp (Finset.mem_filter.mp htAll).1
      refine Finset.mem_product.mpr ⟨huv, Finset.mem_map.mpr ⟨⟨t.2.1, t.2.2⟩, ?_, rfl⟩⟩
      exact Finset.mem_sigma.mpr ⟨hBad.1, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hdn).2, hBad⟩⟩
    have hEachD : ∀ d ∈ Finset.Ioc 1 ⌊Y⌋₊, ((BadDN d).card : ℝ) ≤ 16 * P_c / ((d : ℝ) * (J : ℝ)) := by
      intro d hd
      by_cases hLU : L ≤ U
      · obtain ⟨hA1, hAd, hdRatio, hd2A⟩ := hAofProps d hd
        have hApos : (0 : ℝ) < (A_of d : ℝ) := by exact_mod_cast hA1
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by have := (Finset.mem_Ioc.mp hd).1; omega)
        have hSub2 : BadDN d ⊆
            Finset.Icc ⌊(L : ℝ) / ((A_of d : ℝ) * (1 + 1 / (J : ℝ)))⌋₊ ⌊(L : ℝ) / (A_of d : ℝ)⌋₊ ∪
            Finset.Icc ⌊(U : ℝ) / ((A_of d : ℝ) * (1 + 1 / (J : ℝ)))⌋₊ ⌊(U : ℝ) / (A_of d : ℝ)⌋₊ := by
          intro n hn
          obtain ⟨hnI, _, _, hNeq⟩ := Finset.mem_filter.mp hn
          have hIffA : n ∈ Finset.Icc ((L - 1) / A_of d + 1) (U / A_of d) ↔ L ≤ A_of d * n ∧ A_of d * n ≤ U := by
            simp only [Finset.mem_Icc]
            constructor
            · rintro ⟨h1, h2⟩
              have hlt : (L - 1) / A_of d < n := by omega
              have hlt' : L - 1 < n * A_of d := (Nat.div_lt_iff_lt_mul (by omega : 0 < A_of d)).mp hlt
              have hle' : n * A_of d ≤ U := (Nat.le_div_iff_mul_le (by omega : 0 < A_of d)).mp h2
              rw [mul_comm] at hlt' hle'
              exact ⟨by omega, hle'⟩
            · rintro ⟨h1, h2⟩
              have h1' : L - 1 < n * A_of d := by rw [mul_comm]; omega
              have h2' : n * A_of d ≤ U := by rw [mul_comm]; exact h2
              have hlt : (L - 1) / A_of d < n := (Nat.div_lt_iff_lt_mul (by omega : 0 < A_of d)).mpr h1'
              exact ⟨by omega, (Nat.le_div_iff_mul_le (by omega : 0 < A_of d)).mpr h2'⟩
          by_cases h1 : d * n ∈ Finset.Icc L U
          · have h2 : ¬ (L ≤ A_of d * n ∧ A_of d * n ≤ U) := fun h => hNeq (by simp [h1, hIffA.mpr h])
            have hAnU : A_of d * n ≤ U := (Nat.mul_le_mul_right n hAd).trans (Finset.mem_Icc.mp h1).2
            have hAnLtL : A_of d * n < L := by omega
            have hLleDn : L ≤ d * n := (Finset.mem_Icc.mp h1).1
            refine Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
            · exact Nat.floor_le_of_le (by
                rw [div_le_iff₀ (by positivity)]
                have h1R : (L : ℝ) ≤ (d : ℝ) * (n : ℝ) := by exact_mod_cast hLleDn
                calc (L : ℝ) ≤ (d : ℝ) * (n : ℝ) := h1R
                  _ ≤ ((A_of d : ℝ) * (1 + 1 / (J : ℝ))) * (n : ℝ) := mul_le_mul_of_nonneg_right hdRatio (Nat.cast_nonneg n)
                  _ = (n : ℝ) * ((A_of d : ℝ) * (1 + 1 / (J : ℝ))) := by ring)
            · exact Nat.le_floor (by
                rw [le_div_iff₀ hApos]
                have : (A_of d : ℝ) * (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hAnLtL.le
                linarith only [this])
          · have h2 : L ≤ A_of d * n ∧ A_of d * n ≤ U := by
              by_contra h2; exact hNeq (by simp [h1, show n ∉ Finset.Icc ((L - 1) / A_of d + 1) (U / A_of d) from fun h => h2 (hIffA.mp h)])
            have hLleDn : L ≤ d * n := h2.1.trans (Nat.mul_le_mul_right n hAd)
            have hUltDn : U < d * n := by by_contra hle; exact h1 (Finset.mem_Icc.mpr ⟨hLleDn, by omega⟩)
            refine Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
            · exact Nat.floor_le_of_le (by
                rw [div_le_iff₀ (by positivity)]
                have h1R : (U : ℝ) ≤ (d : ℝ) * (n : ℝ) := by exact_mod_cast hUltDn.le
                calc (U : ℝ) ≤ (d : ℝ) * (n : ℝ) := h1R
                  _ ≤ ((A_of d : ℝ) * (1 + 1 / (J : ℝ))) * (n : ℝ) := mul_le_mul_of_nonneg_right hdRatio (Nat.cast_nonneg n)
                  _ = (n : ℝ) * ((A_of d : ℝ) * (1 + 1 / (J : ℝ))) := by ring)
            · exact Nat.le_floor (by
                rw [le_div_iff₀ hApos]
                have : (A_of d : ℝ) * (n : ℝ) ≤ (U : ℝ) := by exact_mod_cast h2.2
                linarith only [this])
        have hWinCard : ∀ M : ℕ, (M : ℝ) ≤ 2 * P_c →
            ((Finset.Icc ⌊(M : ℝ) / ((A_of d : ℝ) * (1 + 1 / (J : ℝ)))⌋₊ ⌊(M : ℝ) / (A_of d : ℝ)⌋₊).card : ℝ) ≤
            2 * P_c / ((A_of d : ℝ) * (J : ℝ)) + 2 := fun M hMle => by
          let a' := ⌊(M : ℝ) / ((A_of d : ℝ) * (1 + 1 / (J : ℝ)))⌋₊
          let b' := ⌊(M : ℝ) / (A_of d : ℝ)⌋₊
          have hCard : ((Finset.Icc a' b').card : ℝ) ≤ (b' : ℝ) - (a' : ℝ) + 1 := by
            have hab : a' ≤ b' := Nat.floor_mono
              (div_le_div_of_nonneg_left (Nat.cast_nonneg M) hApos
                (by nlinarith only [hApos, show (0 : ℝ) < 1 / (J : ℝ) by positivity]))
            rw [Nat.card_Icc, show b' + 1 - a' = b' - a' + 1 by omega, Nat.cast_add, Nat.cast_one, Nat.cast_sub hab]
          have hbLe : (b' : ℝ) ≤ (M : ℝ) / (A_of d : ℝ) := Nat.floor_le (by positivity)
          have haGt : (M : ℝ) / ((A_of d : ℝ) * (1 + 1 / (J : ℝ))) - 1 < (a' : ℝ) := by
            linarith [Nat.lt_floor_add_one ((M : ℝ) / ((A_of d : ℝ) * (1 + 1 / (J : ℝ))))]
          have hDiff : (M : ℝ) / (A_of d : ℝ) - (M : ℝ) / ((A_of d : ℝ) * (1 + 1 / (J : ℝ))) ≤
              (M : ℝ) / ((A_of d : ℝ) * (J : ℝ)) := by
            have h1 : (M : ℝ) / (A_of d : ℝ) - (M : ℝ) / ((A_of d : ℝ) * (1 + 1 / (J : ℝ))) =
                (M : ℝ) / ((A_of d : ℝ) * ((J : ℝ) + 1)) := by
              field_simp [hApos.ne', hJpos.ne', (show (0 : ℝ) < (J : ℝ) + 1 by linarith).ne']; ring
            rw [h1]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) (by nlinarith only [hApos])
          have hM2 : (M : ℝ) / ((A_of d : ℝ) * (J : ℝ)) ≤ 2 * P_c / ((A_of d : ℝ) * (J : ℝ)) :=
            div_le_div_of_nonneg_right hMle (by positivity)
          linarith only [hCard, hbLe, haGt, hDiff, hM2]
        have hU2Pc : (U : ℝ) ≤ 2 * P_c := (Nat.cast_le.mpr hUle).trans (Nat.floor_le (by linarith only [hPc14, show (0 : ℝ) ≤ x ^ ((1 : ℝ) / 7) by positivity]))
        have hL2Pc : (L : ℝ) ≤ 2 * P_c := (Nat.cast_le.mpr hLU).trans hU2Pc
        have hTwo : ((BadDN d).card : ℝ) ≤ 4 * P_c / ((A_of d : ℝ) * (J : ℝ)) + 4 := by
          calc ((BadDN d).card : ℝ)
              ≤ ((Finset.Icc ⌊(L : ℝ) / ((A_of d : ℝ) * (1 + 1 / (J : ℝ)))⌋₊ ⌊(L : ℝ) / (A_of d : ℝ)⌋₊).card : ℝ) +
                ((Finset.Icc ⌊(U : ℝ) / ((A_of d : ℝ) * (1 + 1 / (J : ℝ)))⌋₊ ⌊(U : ℝ) / (A_of d : ℝ)⌋₊).card : ℝ) := by
                exact_mod_cast ((Finset.card_le_card hSub2).trans (Finset.card_union_le _ _))
            _ ≤ (2 * P_c / ((A_of d : ℝ) * (J : ℝ)) + 2) + (2 * P_c / ((A_of d : ℝ) * (J : ℝ)) + 2) := add_le_add (hWinCard L hL2Pc) (hWinCard U hU2Pc)

            _ = 4 * P_c / ((A_of d : ℝ) * (J : ℝ)) + 4 := by ring
        have h4le : (4 : ℝ) ≤ P_c / ((d : ℝ) * (J : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hdY : (d : ℝ) ≤ x ^ ((1 : ℝ) / 16) := ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le (by linarith only [hY1]))).trans hY16
          calc 4 * ((d : ℝ) * (J : ℝ)) = (d : ℝ) * (4 * (J : ℝ)) := by ring
            _ ≤ x ^ ((1 : ℝ) / 16) * (4 * (Real.log x) ^ E_dec) :=
                mul_le_mul hdY (by linarith only [hJlePow]) (by positivity) (by positivity)
            _ ≤ x ^ ((1 : ℝ) / 16) * x ^ ((9 : ℝ) / 112) := mul_le_mul_of_nonneg_left hLog4x (by positivity)
            _ = x ^ ((1 : ℝ) / 7) := by rw [← Real.rpow_add hxPos]; norm_num
            _ ≤ P_c := hPc14
        have h4to8 : 4 * P_c / ((A_of d : ℝ) * (J : ℝ)) ≤ 8 * P_c / ((d : ℝ) * (J : ℝ)) := by
          have h2A : (d : ℝ) / 2 ≤ (A_of d : ℝ) := by
            have : (d : ℝ) ≤ 2 * (A_of d : ℝ) := by exact_mod_cast hd2A
            linarith only [this]
          have h1 : 4 * P_c / ((A_of d : ℝ) * (J : ℝ)) ≤ 4 * P_c / (((d : ℝ) / 2) * (J : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith only [hPc14, show (0 : ℝ) ≤ x ^ ((1 : ℝ) / 7) by positivity]) (by positivity)
              (mul_le_mul_of_nonneg_right h2A hJpos.le)
          linarith only [h1, show 4 * P_c / (((d : ℝ) / 2) * (J : ℝ)) = 8 * P_c / ((d : ℝ) * (J : ℝ)) by field_simp [hdpos.ne', hJpos.ne']; ring]
        have hPcNn : 0 ≤ P_c / ((d : ℝ) * (J : ℝ)) := by
          have : 0 ≤ P_c := (Real.rpow_nonneg hxPos.le _).trans hPc14
          exact div_nonneg this (by positivity)
        have h16eq : 16 * P_c / ((d : ℝ) * (J : ℝ)) = 16 * (P_c / ((d : ℝ) * (J : ℝ))) := by ring
        have h8eq : 8 * P_c / ((d : ℝ) * (J : ℝ)) = 8 * (P_c / ((d : ℝ) * (J : ℝ))) := by ring
        linarith only [hTwo, h4le, h4to8, hPcNn, h16eq, h8eq]
      · have hEmpty : BadDN d = ∅ := by
          ext n; simp only [BadDN, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, _, _, hNeq⟩
          have h1 : d * n ∉ Finset.Icc L U := fun h => hLU ((Finset.mem_Icc.mp h).1.trans (Finset.mem_Icc.mp h).2)
          have h2 : n ∉ Finset.Icc ((L - 1) / A_of d + 1) (U / A_of d) := fun h => by
            have hle : U / A_of d ≤ (L - 1) / A_of d := Nat.div_le_div_right (by omega)
            have := (Finset.mem_Icc.mp h).1; have := (Finset.mem_Icc.mp h).2; omega
          exact hNeq (by simp [h1, h2])
        rw [hEmpty, Finset.card_empty, Nat.cast_zero]
        have : 0 ≤ P_c := (Real.rpow_nonneg hxPos.le _).trans hPc14
        exact div_nonneg (by linarith only [this]) (by positivity)
    have hSaCard : (S_a.card : ℝ) ≤ 4 * P_a :=
      (Nat.cast_le.mpr ((Finset.card_le_card (fun u hu => Finset.mem_Icc.mpr (hSa u hu))).trans_eq (by simp [Nat.card_Icc]))).trans
        (Nat.floor_le (by linarith only [hPa1]))
    have hSbCard : (S_b.card : ℝ) ≤ 4 * P_b :=
      (Nat.cast_le.mpr ((Finset.card_le_card (fun v hv => Finset.mem_Icc.mpr (hSb v hv))).trans_eq (by simp [Nat.card_Icc]))).trans
        (Nat.floor_le (by linarith only [hPb1]))
    have hHarm : (∑ d ∈ Finset.Ioc 1 ⌊Y⌋₊, (1 : ℝ) / (d : ℝ)) ≤ 4 * Real.log x := by
      have hSub : Finset.Ioc 1 ⌊Y⌋₊ ⊆ Finset.Icc 1 ⌊Y⌋₊ := fun d hd =>
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hd).1; omega, (Finset.mem_Ioc.mp hd).2⟩
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)).trans (sg20_harmonic_sum_le_log2_add_two ⌊Y⌋₊)
      have hYleX : (⌊Y⌋₊ : ℝ) ≤ x := (Nat.floor_le (by linarith only [hY1])).trans
        (hY16.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans_eq (Real.rpow_one x)))
      have h2pow : ((2 : ℝ) ^ Nat.log 2 ⌊Y⌋₊) ≤ x := by
        have hfl1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor hY1
        have hle : (2 ^ Nat.log 2 ⌊Y⌋₊ : ℕ) ≤ ⌊Y⌋₊ := Nat.pow_log_le_self 2 (by omega)
        exact (by exact_mod_cast hle : ((2 : ℝ) ^ Nat.log 2 ⌊Y⌋₊) ≤ (⌊Y⌋₊ : ℝ)).trans hYleX
      have hLg2 : (Nat.log 2 ⌊Y⌋₊ : ℝ) ≤ 2 * Real.log x := by
        have h1' := Real.log_le_log (by positivity) h2pow
        rw [Real.log_pow] at h1'
        have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith only [h1', hlog2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊Y⌋₊)]
      linarith only [h1, hLg2, hlogGe2]
    have hSumDN : (((Finset.Ioc 1 ⌊Y⌋₊).sigma BadDN).card : ℝ) ≤ 64 * P_c * Real.log x / (J : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc _ ≤ ∑ d ∈ Finset.Ioc 1 ⌊Y⌋₊, (16 * P_c / ((d : ℝ) * (J : ℝ))) := Finset.sum_le_sum hEachD
        _ = (16 * P_c / (J : ℝ)) * ∑ d ∈ Finset.Ioc 1 ⌊Y⌋₊, (1 : ℝ) / (d : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
        _ ≤ (16 * P_c / (J : ℝ)) * (4 * Real.log x) :=
            mul_le_mul_of_nonneg_left hHarm (div_nonneg (mul_nonneg (by norm_num) ((Real.rpow_nonneg hxPos.le _).trans hPc14)) hJpos.le)
        _ = 64 * P_c * Real.log x / (J : ℝ) := by ring
    have hCardLe : (Bad_dec.card : ℝ) ≤ 1024 * c₂ * x * Real.log x / (J : ℝ) := by
      have hc1 : (Bad_dec.card : ℝ) ≤ (S_a.card : ℝ) * (S_b.card : ℝ) * (((Finset.Ioc 1 ⌊Y⌋₊).sigma BadDN).card : ℝ) := by
        have := Finset.card_le_card hBadSubProd
        rw [Finset.card_product, Finset.card_product, Finset.card_map] at this
        exact_mod_cast this
      calc (Bad_dec.card : ℝ)
          ≤ ((4 * P_a) * (4 * P_b)) * (64 * P_c * Real.log x / (J : ℝ)) :=
            hc1.trans (mul_le_mul (mul_le_mul hSaCard hSbCard (Nat.cast_nonneg _) (by linarith only [hPa1]))
              hSumDN (Nat.cast_nonneg _) (by positivity))
        _ = 1024 * (P_a * P_b * P_c) * Real.log x / (J : ℝ) := by ring
        _ ≤ 1024 * (c₂ * x) * Real.log x / (J : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProdLe (by norm_num)) hlogPos.le) hJpos.le
        _ = 1024 * c₂ * x * Real.log x / (J : ℝ) := by ring
    have hLogJ : Real.log x / (J : ℝ) ≤ 1 / (Real.log x) ^ E_bad := by
      rw [div_le_div_iff₀ hJpos (pow_pos hlogPos E_bad), one_mul]
      have hPow2 : (Real.log x) * (Real.log x) ^ E_bad ≤ (1 / 2) * (Real.log x) ^ E_dec := by
        have hEq : (Real.log x) ^ E_dec = (Real.log x) ^ E_bad * (Real.log x) ^ 2 := by dsimp [E_dec, E_bad]; rw [pow_add]
        have hsq : Real.log x ≤ (1 / 2) * (Real.log x) ^ 2 := by nlinarith only [hlogGe2]
        rw [hEq]
        calc Real.log x * (Real.log x) ^ E_bad = (Real.log x) ^ E_bad * Real.log x := mul_comm _ _
          _ ≤ (Real.log x) ^ E_bad * ((1 / 2) * (Real.log x) ^ 2) := mul_le_mul_of_nonneg_left hsq (pow_nonneg hlogPos.le _)
          _ = (1 / 2) * ((Real.log x) ^ E_bad * (Real.log x) ^ 2) := by ring
      linarith only [hPow2, hJgeHalf]
    calc (Bad_dec.card : ℝ) ≤ 1024 * c₂ * x * (Real.log x / (J : ℝ)) := by linarith only [hCardLe, show 1024 * c₂ * x * Real.log x / (J : ℝ) = 1024 * c₂ * x * (Real.log x / (J : ℝ)) by ring]
      _ ≤ 1024 * c₂ * x * (1 / (Real.log x) ^ E_bad) := mul_le_mul_of_nonneg_left hLogJ (by positivity)
      _ = 1024 * c₂ * x / (Real.log x) ^ E_bad := by ring
  exact hSS x Q₁ Q₂ All Bad_dec prod4 coeff4 hxSS hQ1 hQ2 hQ34 (Finset.filter_subset _ _) hProdBd hCoeffBd hFib hBadCard

lemma sg20_prod_rpow_ite_two {r : ℕ} {a b : Fin r} (hab : a ≠ b) (n : Fin r → ℕ) (c : ℝ) :
    (∏ i : Fin r, (n i : ℝ) ^ (if i = a ∨ i = b then c else 0)) =
      (n a : ℝ) ^ c * (n b : ℝ) ^ c := by
  have hSub : ({a, b} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hSub]
  · rw [Finset.prod_pair hab]; simp
  · intro i _ hi
    have hna : i ≠ a := fun h => hi (by simp [h])
    have hnb : i ≠ b := fun h => hi (by simp [h])
    simp [hna, hnb]

lemma sg20_prod_rpow_ite_three {r : ℕ} {a b d : Fin r} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (n : Fin r → ℕ) (c : ℝ) :
    (∏ i : Fin r, (n i : ℝ) ^ (if i = a ∨ i = b ∨ i = d then c else 0)) =
      (n a : ℝ) ^ c * (n b : ℝ) ^ c * (n d : ℝ) ^ c := by
  have hSub : ({a, b, d} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hSub]
  · rw [Finset.prod_insert (by simp [hab, had]), Finset.prod_pair hbd]
    simp [mul_assoc]
  · intro i _ hi
    have hna : i ≠ a := fun h => hi (by simp [h])
    have hnb : i ≠ b := fun h => hi (by simp [h])
    have hnd : i ≠ d := fun h => hi (by simp [h])
    simp [hna, hnb, hnd]

def sg20_vtermCond {r : ℕ} (iD? : Option (Fin r)) (iP iN : Fin r) (y_lo : ℝ) (L U : ℕ) (n : Fin r → ℕ) : Prop :=
  match iD? with
  | none => n iP * n iN ∈ Finset.Icc L U
  | some iD => y_lo < (n iD : ℝ) * (n iP : ℝ) ∧ n iD * n iP * n iN ∈ Finset.Icc L U

lemma sg_h5ThreePrimes_sep_vterm_box_le
    {r : ℕ} (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := h5ThreePrimes_sepCK B₀ r A
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ y_lo C_box : ℝ) (L U : ℕ) (N : Fin r → ℝ)
        (iD? : Option (Fin r)) (iP iN : Fin r) (α : (Fin r → ℕ) → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        (∀ i, 1 ≤ N i) → (∏ i : Fin r, N i) ≤ c₂ * x →
        1 ≤ L → 0 ≤ C_box →
        iP ≠ iN →
        (iD? = none → (Real.log x) ^ C_K ≤ max (N iP) (N iN)) →
        (∀ iD, iD? = some iD → iD ≠ iP ∧ iD ≠ iN ∧ 0 < y_lo ∧
          (Real.log x) ^ C_K ≤ max (N iD) (N iP) ∧
          (Real.log x) ^ C_K ≤ max (max (N iD) (N iP)) (N iN)) →
        (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin r, n i).divisors.card : ℝ) ^ B₀) →
        (∀ (lo hi : Fin r → ℕ),
          (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
          ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)),
                α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖ ≤
            C_box * x / (Real.log x) ^ (A + ((r * C_K : ℕ) : ℝ))) →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ dyadicBox N,
              if (match iD? with
                  | none => n iP * n iN ∈ Finset.Icc L U
                  | some iD => y_lo < (n iD : ℝ) * (n iP : ℝ) ∧ n iD * n iP * n iN ∈ Finset.Icc L U)
              then α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₀, hx0_16, hSep⟩ := sg_separation_monomial_apC (r := r) B₀ 150 a A c₂ hA hc2
  have hCKeq : C_K = ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 2 * r) + 300⌉₊ := sg20_sepCK_def B₀ r A
  rw [← hCKeq] at hSep
  refine ⟨C_err, hCerrPos, x₀, hx0_16, ?_⟩
  intro x Q₁ Q₂ y_lo C_box L U N iD? iP iN α hx0 hQ1 hQ2 hQ34 hN1 hNprod hL1 hCboxNn hPN hPivN hDinfo hαBd hBox
  have hx16 : 16 ≤ x := hx0_16.trans hx0
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by linarith only [hlogGe2]))
  have hKleLog : (K : ℝ) ≤ (Real.log x) ^ C_K := Nat.floor_le (by positivity)
  have hSepWidth_two : ∀ (a' b' piv : Fin r) (c : ℝ) (hc : c ≠ 0) (hp : piv = a' ∨ piv = b') (bd : ℝ) (st : Bool),
      (MonomialConstraint.mk (fun i => if i = a' ∨ i = b' then c else 0) bd st piv (by simp [hp, hc])).sepWidth ≤ 40 := by
    intro a' b' piv c hc hp bd st
    dsimp [MonomialConstraint.sepWidth]
    have hSum : (∑ i : Fin r, |if i = a' ∨ i = b' then c else 0|) ≤ 2 * |c| := by
      have hSub : ({a', b'} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      have hEq : (∑ i : Fin r, |if i = a' ∨ i = b' then c else 0|) =
          ∑ i ∈ ({a', b'} : Finset (Fin r)), |if i = a' ∨ i = b' then c else 0| := by
        symm; refine Finset.sum_subset hSub fun i _ hi => ?_
        have h1 : i ≠ a' := fun h => hi (by simp [h])
        have h2 : i ≠ b' := fun h => hi (by simp [h])
        simp [h1, h2]
      rw [hEq]
      calc _ ≤ ∑ _i ∈ ({a', b'} : Finset (Fin r)), |c| := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
        _ = (({a', b'} : Finset (Fin r)).card : ℝ) * |c| := by simp
        _ ≤ 2 * |c| := mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_two)) (abs_nonneg c)
    have hPivEq : |if piv = a' ∨ piv = b' then c else 0| = |c| := by simp [hp]
    rw [hPivEq]
    have hFrac : 12 * (∑ i : Fin r, |if i = a' ∨ i = b' then c else 0|) / |c| ≤ 24 := by
      rw [div_le_iff₀ (abs_pos.mpr hc)]; linarith only [hSum]
    have hCeil : ⌈12 * (∑ i : Fin r, |if i = a' ∨ i = b' then c else 0|) / |c|⌉₊ ≤ 24 := Nat.ceil_le.mpr (by norm_num; exact hFrac)
    omega
  have hSepWidth_three : ∀ (a' b' d' piv : Fin r) (c : ℝ) (hc : c ≠ 0) (hp : piv = a' ∨ piv = b' ∨ piv = d') (bd : ℝ) (st : Bool),
      (MonomialConstraint.mk (fun i => if i = a' ∨ i = b' ∨ i = d' then c else 0) bd st piv (by simp [hp, hc])).sepWidth ≤ 45 := by
    intro a' b' d' piv c hc hp bd st
    dsimp [MonomialConstraint.sepWidth]
    have hSum : (∑ i : Fin r, |if i = a' ∨ i = b' ∨ i = d' then c else 0|) ≤ 3 * |c| := by
      have hSub : ({a', b', d'} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      have hEq : (∑ i : Fin r, |if i = a' ∨ i = b' ∨ i = d' then c else 0|) =
          ∑ i ∈ ({a', b', d'} : Finset (Fin r)), |if i = a' ∨ i = b' ∨ i = d' then c else 0| := by
        symm; refine Finset.sum_subset hSub fun i _ hi => ?_
        have h1 : i ≠ a' := fun h => hi (by simp [h])
        have h2 : i ≠ b' := fun h => hi (by simp [h])
        have h3 : i ≠ d' := fun h => hi (by simp [h])
        simp [h1, h2, h3]
      rw [hEq]
      have hCard3 : ({a', b', d'} : Finset (Fin r)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      calc _ ≤ ∑ _i ∈ ({a', b', d'} : Finset (Fin r)), |c| := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
        _ = (({a', b', d'} : Finset (Fin r)).card : ℝ) * |c| := by simp
        _ ≤ 3 * |c| := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard3) (abs_nonneg c)
    have hPivEq : |if piv = a' ∨ piv = b' ∨ piv = d' then c else 0| = |c| := by simp [hp]
    rw [hPivEq]
    have hFrac : 12 * (∑ i : Fin r, |if i = a' ∨ i = b' ∨ i = d' then c else 0|) / |c| ≤ 36 := by
      rw [div_le_iff₀ (abs_pos.mpr hc)]; linarith only [hSum]
    have hCeil : ⌈12 * (∑ i : Fin r, |if i = a' ∨ i = b' ∨ i = d' then c else 0|) / |c|⌉₊ ≤ 36 := Nat.ceil_le.mpr (by norm_num; exact hFrac)
    omega

  have hConstraints : ∃ constraints : List (MonomialConstraint r),
      (constraints.map MonomialConstraint.sepWidth).sum ≤ 150 ∧
      (∀ c ∈ constraints, (K : ℝ) ≤ N c.pivot) ∧
      ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔ sg20_vtermCond iD? iP iN y_lo L U n := by
    cases iD? with
    | none =>
      have hMaxPN : (Real.log x) ^ C_K ≤ max (N iP) (N iN) := hPivN rfl
      let piv2 : Fin r := if N iN ≤ N iP then iP else iN
      have hpiv2 : piv2 = iP ∨ piv2 = iN := by dsimp [piv2]; split_ifs <;> simp
      have hPiv2Ge : (K : ℝ) ≤ N piv2 := by
        dsimp [piv2]; split_ifs with hNP
        · exact hKleLog.trans ((max_eq_left hNP) ▸ hMaxPN)
        · exact hKleLog.trans ((max_eq_right (le_of_not_ge hNP)) ▸ hMaxPN)
      let cUp : MonomialConstraint r :=
        ⟨fun i => if i = iP ∨ i = iN then 1 else 0, (U : ℝ), false, piv2, by simp [hpiv2]⟩
      let cLo : MonomialConstraint r :=
        ⟨fun i => if i = iP ∨ i = iN then -1 else 0, (L : ℝ)⁻¹, false, piv2, by simp [hpiv2]⟩
      refine ⟨[cUp, cLo], ?_, ?_, ?_⟩
      · have h1 := hSepWidth_two iP iN piv2 1 one_ne_zero hpiv2 (U : ℝ) false
        have h2 := hSepWidth_two iP iN piv2 (-1) (by norm_num) hpiv2 (L : ℝ)⁻¹ false
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cUp, cLo]
        omega
      · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact hPiv2Ge
      · intro n hn
        have hPpos : (0 : ℝ) < (n iP : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn iP)).1; exact_mod_cast (show 0 < n iP by omega)
        have hNpos : (0 : ℝ) < (n iN : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn iN)).1; exact_mod_cast (show 0 < n iN by omega)
        have hUp : cUp.holds n ↔ n iP * n iN ≤ U := by
          dsimp [MonomialConstraint.holds, cUp]
          rw [sg20_prod_rpow_ite_two hPN, Real.rpow_one, Real.rpow_one]; exact_mod_cast Iff.rfl
        have hLo : cLo.holds n ↔ L ≤ n iP * n iN := by
          dsimp [MonomialConstraint.holds, cLo]
          rw [sg20_prod_rpow_ite_two hPN, Real.rpow_neg_one, Real.rpow_neg_one, ← mul_inv,
              inv_le_inv₀ (mul_pos hPpos hNpos) (by exact_mod_cast hL1)]
          exact_mod_cast Iff.rfl
        simp only [sg20_vtermCond, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Finset.mem_Icc, hUp, hLo]
        exact and_comm
    | some iD =>
      obtain ⟨hDP, hDN, hyPos, hMaxDP, hMaxDPN⟩ := hDinfo iD rfl
      let pivY : Fin r := if N iP ≤ N iD then iD else iP
      have hpivY : pivY = iD ∨ pivY = iP := by dsimp [pivY]; split_ifs <;> simp
      let piv3 : Fin r := if N iN ≤ max (N iD) (N iP) then pivY else iN
      have hpiv3 : piv3 = iD ∨ piv3 = iP ∨ piv3 = iN := by
        dsimp [piv3]; split_ifs
        · rcases hpivY with h | h <;> simp [h]
        · exact Or.inr (Or.inr rfl)
      have hPivYGe : (K : ℝ) ≤ N pivY := by
        dsimp [pivY]; split_ifs with hPD
        · exact hKleLog.trans ((max_eq_left hPD) ▸ hMaxDP)
        · exact hKleLog.trans ((max_eq_right (le_of_not_ge hPD)) ▸ hMaxDP)
      have hPiv3Ge : (K : ℝ) ≤ N piv3 := by
        dsimp [piv3]; split_ifs with hNle
        · have hMaxEq : N pivY = max (N iD) (N iP) := by
            dsimp [pivY]; split_ifs with hPD
            · exact (max_eq_left hPD).symm
            · exact (max_eq_right (le_of_not_ge hPD)).symm
          rw [hMaxEq]
          exact hKleLog.trans ((max_eq_left hNle) ▸ hMaxDPN)
        · exact hKleLog.trans ((max_eq_right (le_of_not_ge hNle)) ▸ hMaxDPN)
      let cY : MonomialConstraint r :=
        ⟨fun i => if i = iD ∨ i = iP then -1 else 0, y_lo⁻¹, true, pivY, by simp [hpivY]⟩
      let cUp : MonomialConstraint r :=
        ⟨fun i => if i = iD ∨ i = iP ∨ i = iN then 1 else 0, (U : ℝ), false, piv3, by simp [hpiv3]⟩
      let cLo : MonomialConstraint r :=
        ⟨fun i => if i = iD ∨ i = iP ∨ i = iN then -1 else 0, (L : ℝ)⁻¹, false, piv3, by simp [hpiv3]⟩
      refine ⟨[cY, cUp, cLo], ?_, ?_, ?_⟩
      · have h1 := hSepWidth_two iD iP pivY (-1) (by norm_num) hpivY y_lo⁻¹ true
        have h2 := hSepWidth_three iD iP iN piv3 1 one_ne_zero hpiv3 (U : ℝ) false
        have h3 := hSepWidth_three iD iP iN piv3 (-1) (by norm_num) hpiv3 (L : ℝ)⁻¹ false
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cY, cUp, cLo]
        omega
      · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact hPivYGe
        · exact hPiv3Ge
        · exact hPiv3Ge
      · intro n hn
        have hDpos : (0 : ℝ) < (n iD : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn iD)).1; exact_mod_cast (show 0 < n iD by omega)
        have hPpos : (0 : ℝ) < (n iP : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn iP)).1; exact_mod_cast (show 0 < n iP by omega)
        have hNpos : (0 : ℝ) < (n iN : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn iN)).1; exact_mod_cast (show 0 < n iN by omega)
        have hY : cY.holds n ↔ y_lo < (n iD : ℝ) * (n iP : ℝ) := by
          dsimp [MonomialConstraint.holds, cY]
          rw [sg20_prod_rpow_ite_two hDP, Real.rpow_neg_one, Real.rpow_neg_one, ← mul_inv]
          exact inv_lt_inv₀ (mul_pos hDpos hPpos) hyPos
        have hUp : cUp.holds n ↔ n iD * n iP * n iN ≤ U := by
          dsimp [MonomialConstraint.holds, cUp]
          rw [sg20_prod_rpow_ite_three hDP hDN hPN, Real.rpow_one, Real.rpow_one, Real.rpow_one]
          exact_mod_cast Iff.rfl
        have hLo : cLo.holds n ↔ L ≤ n iD * n iP * n iN := by
          dsimp [MonomialConstraint.holds, cLo]
          rw [sg20_prod_rpow_ite_three hDP hDN hPN, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one, ← mul_inv, ← mul_inv,
              inv_le_inv₀ (mul_pos (mul_pos hDpos hPpos) hNpos) (by exact_mod_cast hL1)]
          exact_mod_cast Iff.rfl
        simp only [sg20_vtermCond, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Finset.mem_Icc, hY, hUp, hLo]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩
  obtain ⟨constraints, hWsum, hPivot, hHoldsIff⟩ := hConstraints
  have hRewrite : ∀ q : ℕ,
      (∑ n ∈ dyadicBox N,
        if (match iD? with
            | none => n iP * n iN ∈ Finset.Icc L U
            | some iD => y_lo < (n iD : ℝ) * (n iP : ℝ) ∧ n iD * n iP * n iN ∈ Finset.Icc L U)
        then α n * apWeightC a q (∏ i : Fin r, n i) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin r, n i) := fun q => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => by
      change (if sg20_vtermCond iD? iP iN y_lo L U n then α n * apWeightC a q (∏ i : Fin r, n i) else 0) = _
      exact if_congr (hHoldsIff n hn).symm rfl rfl
  simp_rw [hRewrite]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx0 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  refine hSepRes.trans ?_
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin r => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + ((r * C_K : ℕ) : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin r → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin r → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hBoxEq : subBox N K j = Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)) := by
      ext n; simp only [subBox, Fintype.mem_piFinset, subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]
      exact forall_congr' fun i => by omega
    rw [hBoxEq]
    refine hBox lo hi fun i => ⟨Nat.lt_succ_of_le (Nat.le_add_right _ _), ?_⟩
    have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
    have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
    have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
    dsimp [hi]; omega
  have hCardG : (((Fintype.piFinset fun _ : Fin r => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (r * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin r => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ r :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc _ ≤ (K : ℝ) ^ r := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg K) hKleLog r
      _ = (Real.log x) ^ (r * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin r => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin r => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + ((r * C_K : ℕ) : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin r => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + ((r * C_K : ℕ) : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (r * C_K) * (C_box * x / (Real.log x) ^ (A + ((r * C_K : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (r * C_K)).ne']
  linarith only [hSumGood, show C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]

end
end Conjectures.Goldbach.Maynard11over21.Single
