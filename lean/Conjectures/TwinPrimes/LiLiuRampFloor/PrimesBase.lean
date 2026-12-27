import Mathlib
import Conjectures.TwinPrimes.LiLiuRampFloor.SwarSieve

/-!
Kernel-certified odd prime list up to 3179 for segmented bitmask sieving.
-/

open TwinRamp.Sieve

namespace TwinRamp.PrimesBase

def psSmall : List Nat := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]

theorem psSmall_odd : ∀ p ∈ psSmall, Odd p := by
  intro p hp
  have h : psSmall.all (fun q => q % 2 == 1) = true := by decide +kernel
  have hm := (List.all_eq_true.mp h) p hp
  exact Nat.odd_iff.mpr (beq_iff_eq.mp hm)

theorem psSmall_lt : ∀ p ∈ psSmall, 1 < p ∧ p < 59 := by
  intro p hp
  have h : psSmall.all (fun q => decide (1 < q ∧ q < 59)) = true := by decide +kernel
  exact decide_eq_true_eq.mp ((List.all_eq_true.mp h) p hp)

theorem psSmall_mem : ∀ q : Nat, q ∈ psSmall ↔ q.Prime ∧ Odd q ∧ 3 ≤ q ∧ q < 59 := by
  intro q
  constructor
  · intro hq
    have h : psSmall.all (fun r => decide (r.Prime ∧ Odd r ∧ 3 ≤ r ∧ r < 59)) = true := by
      decide +kernel
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp h) q hq)
  · rintro ⟨hqp, _, hq3, hq59⟩
    have h : (List.range 59).all (fun r =>
        !decide r.Prime || decide (r < 3) || decide (r ∈ psSmall)) = true := by
      decide +kernel
    have hm := (List.all_eq_true.mp h) q (List.mem_range.mpr hq59)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hm
    rcases hm with (hnp | hlt) | hin
    · exact absurd hqp hnp
    · omega
    · exact hin

def psMaskTail : Nat := primeMask 29 1561 psSmall

theorem psMaskTail_spec : ∀ j < 1561, psMaskTail.testBit j = decide (Nat.Prime (2 * (29 + j) + 1)) := by
  intro j hj
  refine primeMask_testBit (by decide) psSmall_odd psSmall_lt ?_ (by decide) hj
  intro q hqp hq3 hqsq
  have hq59 : q < 59 := by
    by_contra h
    push Not at h
    have : 59 * 59 ≤ q * q := Nat.mul_le_mul h h
    omega
  exact (psSmall_mem q).mpr ⟨hqp, hqp.odd_of_ne_two (by omega), hq3, hq59⟩

def psAll : List Nat := psSmall ++ bitmaskToList 29 1561 psMaskTail

theorem psAll_mem (q : Nat) :
    q ∈ psAll ↔ q.Prime ∧ Odd q ∧ 3 ≤ q ∧ q ≤ 3179 := by
  rw [psAll, List.mem_append, psSmall_mem, mem_bitmaskToList (by decide) psMaskTail_spec]
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> exact ⟨h1, h2, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hlt : q < 59
    · exact Or.inl ⟨h1, h2, h3, hlt⟩
    · exact Or.inr ⟨h1, h2, by omega, by omega⟩

theorem psAll_odd : ∀ p ∈ psAll, Odd p := fun p hp => ((psAll_mem p).mp hp).2.1

def psUpTo (B : Nat) : List Nat := psAll.filter (fun p => decide (p < B))

theorem psUpTo_odd (B : Nat) : ∀ p ∈ psUpTo B, Odd p :=
  fun p hp => psAll_odd p (List.mem_filter.mp hp).1

theorem psUpTo_lt (B : Nat) : ∀ p ∈ psUpTo B, 1 < p ∧ p < B := by
  intro p hp
  obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
  have h := (psAll_mem p).mp hp1
  exact ⟨by omega, decide_eq_true_eq.mp hp2⟩

theorem psUpTo_cov (B U : Nat) (hB : B ≤ 3180) (hBU : U < B * B) :
    ∀ q : Nat, q.Prime → 3 ≤ q → q * q ≤ U → q ∈ psUpTo B := by
  intro q hqp hq3 hqsq
  have hqB : q < B := by
    by_contra h
    push Not at h
    have : B * B ≤ q * q := Nat.mul_le_mul h h
    omega
  exact List.mem_filter.mpr ⟨(psAll_mem q).mpr ⟨hqp, hqp.odd_of_ne_two (by omega), hq3, by omega⟩,
    decide_eq_true hqB⟩

end TwinRamp.PrimesBase
