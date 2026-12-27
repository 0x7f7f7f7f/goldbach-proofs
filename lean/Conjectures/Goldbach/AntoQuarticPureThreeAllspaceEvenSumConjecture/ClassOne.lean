import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.Coordinates

-- SPDX-License-Identifier: Apache-2.0
-- The reduction to small norms follows dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FieldSupply,
-- and the Apache-2.0 quartic-2 development (gb_agoc_zfourth2_acct1).

/-!
The Minkowski bound is below ten. The primes above two and three
are principal. There are no residue fields of order five or seven.
-/
open NumberField Module
open scoped Classical nonZeroDivisors

noncomputable section
namespace Quartic3.Field

lemma root_prime : Prime root := by
  have h : good (0,1,0,0) := by unfold good; decide +kernel
  simpa [ofQuad_def] using prime_of_good h

lemma next_prime : Prime (1 + root) := by
  have h : good (1,1,0,0) := by unfold good; decide +kernel
  simpa [ofQuad_def] using prime_of_good h

lemma max_span {a : O} (hp : Prime a) : (Ideal.span {a}).IsMaximal :=
  ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp hp.ne_zero)

lemma above_three {I : Ideal O} (hp : I.IsPrime) (h : (3:O) ∈ I) :
    I = Ideal.span {root} := by
  have hr : root ∈ I := hp.mem_of_pow_mem 4 (by rwa [root_quart])
  exact ((max_span root_prime).eq_of_le hp.ne_top ((Ideal.span_singleton_le_iff_mem I).mpr hr)).symm

lemma next_mem {I : Ideal O} (hp : I.IsPrime) (h : (2:O) ∈ I) : 1 + root ∈ I := by
  apply hp.mem_of_pow_mem 4
  rw [show (1+root)^4 = 2 * (2+2*root+3*root^2+2*root^3) by linear_combination root_quart]
  exact I.mul_mem_right _ h

lemma above_two {I : Ideal O} (hp : I.IsPrime) (h : (2:O) ∈ I) :
    I = Ideal.span {1 + root} :=
  ((max_span next_prime).eq_of_le hp.ne_top
    ((Ideal.span_singleton_le_iff_mem I).mpr (next_mem hp h))).symm

lemma even_mem {I : Ideal O} (hp : I.IsPrime) (h : I.absNorm = 2)
    (z : Quad) (hz : Admissible z) : ofQuad z ∈ I := by
  rcases z with ⟨a,b,c,d⟩
  obtain ⟨k,hk⟩ := hz
  change a+b+c+d = k+k at hk
  have h₂ : (2:O) ∈ I := by simpa [h] using Ideal.absNorm_mem I
  have h₁ : root - 1 ∈ I := by
    rw [show root - 1 = (1 + root) - 2 by ring]
    exact I.sub_mem (next_mem hp h₂) h₂
  have he : (a:O)+b+c+d=k+k := by exact_mod_cast hk
  rw [ofQuad_def, show (a:O)+b*root+c*root^2+d*root^3 =
    2*k + (root-1)*(b+c*(root+1)+d*(root^2+root+1)) by linear_combination he]
  exact I.add_mem (I.mul_mem_right _ h₂) (I.mul_mem_right _ h₁)

lemma root_span_norm : (Ideal.span {root}).absNorm = 3 := by
  rw [Ideal.absNorm_span_singleton]
  have hr : ofQuad (0,1,0,0) = root := by simp [ofQuad_def]
  rw [← hr,norm_eq]
  decide

lemma small_odd_impossible (I : Ideal O) [I.IsMaximal]
    (h : I.absNorm = 5 ∨ I.absNorm = 7) : False := by
  let k := O ⧸ I
  let : Field k := Ideal.Quotient.field I
  have hc : Nat.card k = I.absNorm := (Ideal.absNorm_eq_natCard I).symm
  let : Finite k := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype k := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at hc
  let r : k := Ideal.Quotient.mk I root
  have he : r^4 = 3 := by
    simpa only [map_pow,map_ofNat] using congrArg (Ideal.Quotient.mk I) root_quart
  have hr : r ≠ 0 := by
    intro hr
    have hm := Ideal.Quotient.eq_zero_iff_mem.mp hr
    have eq := (max_span root_prime).eq_of_le (Ideal.IsPrime.ne_top (inferInstance : I.IsPrime))
      ((Ideal.span_singleton_le_iff_mem I).mpr hm)
    rw [← eq,root_span_norm] at h
    omega
  have hu := FiniteField.pow_card_sub_one_eq_one r hr
  rw [hc] at hu
  have ht : (I.absNorm:k) = 0 := by
    have ht' := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem I)
    simpa using ht'
  rcases h with h|h
  · rw [h] at hu ht
    change r^4 = 1 at hu
    rw [he] at hu
    norm_num at ht
    exact one_ne_zero (show (1:k)=0 by linear_combination ht - 2*hu)
  · rw [h] at hu ht
    change r^6 = 1 at hu
    have ht' : (3:k)^3 = 1 := by rw [← he,←pow_mul,show 4*3 = 6*2 by decide,pow_mul,hu,one_pow]
    norm_num at ht
    exact one_ne_zero (show (1:k)=0 by linear_combination 3*ht' - 11*ht)

instance principal_ring : IsPrincipalIdealRing O := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hp hle
  rw [rank, complex_count, discr] at hle
  have hb : ((I : Ideal O).absNorm:ℝ) < 10 := by
    apply hle.trans_lt
    have hs : Real.sqrt 6912 < 83.2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hπ : 4 / Real.pi < 4 / 3.14 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d2
    norm_num [Nat.factorial]
    nlinarith [Real.sqrt_nonneg 6912]
  have hm : (I : Ideal O).absNorm < 10 := by exact_mod_cast hb
  have hpos := Ideal.absNorm_pos_of_nonZeroDivisors I
  have ho : (I : Ideal O).absNorm ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  let : (I : Ideal O).IsMaximal := hp.isMaximal (nonZeroDivisors.coe_ne_zero I)
  have ha := Ideal.absNorm_mem (I : Ideal O)
  have hc : (2:O) ∈ (I : Ideal O) ∨ (3:O) ∈ (I : Ideal O) := by
    have hodd := small_odd_impossible (I : Ideal O)
    have h0 := hp.mem_or_mem (show (2:O)^3 * 3^2 ∈ (I : Ideal O) by
      have hd : (I : Ideal O).absNorm ∣ 72 := by
        have h5 : (I : Ideal O).absNorm ≠ 5 := fun e => hodd (Or.inl e)
        have h7 : (I : Ideal O).absNorm ≠ 7 := fun e => hodd (Or.inr e)
        interval_cases (I : Ideal O).absNorm <;> first | decide | omega
      rw [show (2:O)^3 * 3^2 = ((72 : ℕ):O) by norm_num]
      exact (I : Ideal O).mem_of_dvd (Nat.cast_dvd_cast hd) ha)
    exact h0.imp (hp.mem_of_pow_mem 3) (hp.mem_of_pow_mem 2)
  rcases hc with h|h
  · rw [above_two hp h]
    exact ⟨1+root,rfl⟩
  · rw [above_three hp h]
    exact ⟨root,rfl⟩

theorem class_one : classNumber K = 1 := NumberField.classNumber_eq_one_iff.mpr principal_ring
end Quartic3.Field
end
