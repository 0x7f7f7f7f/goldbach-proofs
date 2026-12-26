import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.PrimeIdealFibre
import Conjectures.Bsd.ClosureExportErAnalyticCut

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
/- The degree-one ideal sum over ℚ is precisely the sum of log primes.
   We use the norm fibres and estimates of the ported degree-one count. -/

noncomputable section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2C1

open NumberField Finset Real
open scoped NumberField Classical
open ErAnalyticCut.PNT

/- Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   RankCircuits/Analytic/PNT.lean, using the analytic cut's logp and W. -/
private theorem finite_logp_le (x : ℝ) : {p : Nat.Primes | logp p ≤ x}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt (exp x)
  apply Set.Finite.of_injOn _ Subtype.val_injective.injOn (Set.finite_Iio n)
  intro p (hp : logp p ≤ x)
  change p.val < n
  unfold logp at hp
  rw [log_le_iff_le_exp (by exact_mod_cast p.property.pos)] at hp
  exact_mod_cast hp.trans_lt hn

private def primesLE (x : ℝ) : Finset Nat.Primes := (finite_logp_le x).toFinset

private theorem mem_primesLE {x : ℝ} {p : Nat.Primes} :
    p ∈ primesLE x ↔ logp p ≤ x := Set.Finite.mem_toFinset _

private theorem W_eq_sum (x : ℝ) : W x = ∑ p ∈ primesLE x, logp p := by
  rw [W, tsum_eq_sum (s := primesLE x)]
  · exact Finset.sum_congr rfl fun p hp => ite_eq_left (mem_primesLE.mp hp)
  · exact fun p hp => ite_eq_right (mt mem_primesLE.mpr hp)

private theorem logp_nonneg (p : Nat.Primes) : 0 ≤ logp p :=
  log_nonneg (by exact_mod_cast p.property.one_lt.le)

theorem W_mono : Monotone W := by
  intro x y h
  rw [W_eq_sum, W_eq_sum]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_primesLE.mpr ((mem_primesLE.mp hp).trans h))
    (fun p _ _ => logp_nonneg p)

theorem W_nonneg (x : ℝ) : 0 ≤ W x := by
  rw [W_eq_sum]
  exact sum_nonneg fun p _ => logp_nonneg p

theorem rational_fibre (m : ℕ) :
    G2C1EAOne.a ℚ m = if m.Prime then 1 else 0 := by
  split
  next hp =>
    let P : Ideal (𝓞 ℚ) := Ideal.span {(m : 𝓞 ℚ)}
    have hn : P.absNorm = m := by
      rw [show P = Ideal.span {(m : 𝓞 ℚ)} from rfl, Ideal.absNorm_span_natCast,
        RingOfIntegers.rank, Module.finrank_self, pow_one]
    have hP : P ≠ ⊥ := by
      change Ideal.span {(m : 𝓞 ℚ)} ≠ ⊥
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr hp.ne_zero
    have hpr : P.absNorm.Prime := hn.symm ▸ hp
    have hmem : P ∈ G2C1EAOne.bucket ℚ m := by
      refine mem_filter.mpr ⟨G2C1EAOne.mem_one.mpr ⟨hn.le, hP, ?_, hpr⟩, hn⟩
      exact Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hpr)
    refine le_antisymm (by simpa using (G2C1EAOne.bucket_le ℚ m).2) ?_
    unfold G2C1EAOne.a
    exact_mod_cast (show 1 ≤ (G2C1EAOne.bucket ℚ m).card from card_pos.mpr ⟨P, hmem⟩)
  next hp =>
    have he : G2C1EAOne.bucket ℚ m = ∅ := by
      apply eq_empty_of_forall_notMem
      intro P hP
      obtain ⟨h, hn⟩ := mem_filter.mp hP
      exact hp (hn ▸ (G2C1EAOne.mem_one.mp h).2.2.2)
    simp [G2C1EAOne.a, he]

theorem rational_log_sum (x : ℝ) :
    W x = ∑ P ∈ G2C1EAOne.pool ℚ ⌊exp x⌋₊,
      if P.absNorm.Prime then log (P.absNorm : ℝ) else 0 := by
  rw [W_eq_sum, ← G2C1EAOne.sum_log]
  simp_rw [rational_fibre, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  have hlog (p : Nat.Primes) : p ∈ primesLE x ↔ p.val ≤ ⌊exp x⌋₊ := by
    rw [mem_primesLE, logp, log_le_iff_le_exp (by exact_mod_cast p.property.pos),
      Nat.le_floor_iff (exp_pos x).le]
  refine sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p.property.two_le, (hlog p).mp hp⟩, p.property⟩
  · intro p _ q _ h
    exact Subtype.ext h
  · intro n hn
    obtain ⟨h, hp⟩ := mem_filter.mp hn
    exact ⟨⟨n, hp⟩, (hlog ⟨n, hp⟩).mpr (mem_Icc.mp h).2, rfl⟩
  · intro p _
    rfl

end Conjectures.Bsd.ClosureErArithmeticRoot.G2C1
