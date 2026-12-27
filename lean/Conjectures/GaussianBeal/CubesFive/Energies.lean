import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2

/-
SPDX-License-Identifier: Apache-2.0
Two three-band profiles for the quadratic and quartic square marks.
Adapted from Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Energies and Scale.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
Mass, archimedean contribution and prime overlaps of the three-cell profile.
-/
noncomputable section
namespace OrderTriple.Energy
open Real OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

def LQB : Cell := ⟨1/3,35/75,1⟩
def MQB : Cell := ⟨35/75,35/39,2⟩
def HQB : Cell := ⟨35/39,1,1⟩

def RQB (_k : Cover) : ℝ := LQB.mass + MQB.mass + HQB.mass

lemma R_valQB (k : Cover) : RQB k = 214/195 := by norm_num [RQB,Cell.mass,LQB,MQB,HQB]

lemma mass_posQB (k : Cover) : 0 < RQB k := by norm_num [R_valQB]

def archQB (_k : Cover) := same LQB + same MQB + same HQB + cross LQB MQB +
    cross LQB HQB + cross MQB HQB +
    reflection LQB LQB + reflection LQB MQB + reflection LQB HQB +
    reflection MQB LQB + reflection MQB MQB + reflection MQB HQB +
    reflection HQB LQB + reflection HQB MQB + reflection HQB HQB

def overlapQB (_k : Cover) (q : ℝ) :=
    intersection LQB LQB q + intersection LQB MQB q + intersection LQB HQB q +
    intersection MQB LQB q + intersection MQB MQB q + intersection MQB HQB q +
    intersection HQB LQB q + intersection HQB MQB q + intersection HQB HQB q

lemma largeQB {q : ℝ} (k : Cover) (hq : 5 ≤ q) : overlapQB k q = 0 := by
  have hz (a b : Cell) (ha : a.hi ≤ 1) (hb : 1/5 ≤ b.lo) : intersection a b q = 0 := by
    have hh : a.hi/q ≤ 1/5 := by
      rw [div_le_iff₀ (by linarith : 0 < q)]; linarith
    rw [intersection,max_eq_left (sub_nonpos.mpr
      ((min_le_left ..).trans (hh.trans (hb.trans (le_max_right ..))))),mul_zero]
  rw [overlapQB,hz LQB LQB,hz LQB MQB,hz LQB HQB,hz MQB LQB,hz MQB MQB,hz MQB HQB,hz HQB LQB,hz HQB MQB,hz HQB HQB] <;>
    norm_num [LQB,MQB,HQB]

def contactQB (k : Cover) (p : Nat.Primes) :=
  log p.val * (∑ᶠ i : ℕ, overlapQB k (p.val^(i+1) : ℕ))

lemma contact_eqQB (k : Cover) (p : Nat.Primes) :
    contactQB k p = log p.val * (overlapQB k p.val + overlapQB k (p.val^2 : ℕ)) := by
  have h : Function.support (fun i : ℕ => overlapQB k (p.val^(i+1) : ℕ)) ⊆
      (↑({0,1} : Finset ℕ) : Set ℕ) := by
    intro i hi
    by_contra hi'
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi'
    have hl : 5 ≤ p.val ^ (i+1) := calc
      5 ≤ (2:ℕ)^3 := by decide
      _ ≤ p.val ^ 3 := Nat.pow_le_pow_left p.prop.two_le _
      _ ≤ p.val ^ (i+1) := Nat.pow_le_pow_right p.prop.pos (by omega)
    have h : 5 ≤ p.val ^ (i+1) := by omega
    exact hi (largeQB k (by exact_mod_cast h))
  rw [contactQB,finsum_eq_sum_of_support_subset _ h]; simp

lemma supportQB (k : Cover) : Function.support (contactQB k) ⊆
    (↑({p₂,p₃} : Finset Nat.Primes) : Set Nat.Primes) := by
  intro p hp
  by_contra hn
  have hl : 5 ≤ p.val := by
    have hp₂ : p.val ≠ 2 := fun h => hn (by
      have : p = p₂ := Subtype.ext h
      simp [this])
    have hp₃ : p.val ≠ 3 := fun h => hn (by
      have : p = p₃ := Subtype.ext h
      simp [this])
    have hp₄ : p.val ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ p.prop)
    have := p.prop.two_le
    omega
  have hl' : 5 ≤ p.val^2 := hl.trans (Nat.le_self_pow (by decide) p.val)
  apply hp
  rw [contact_eqQB,largeQB k (by exact_mod_cast hl),largeQB k (by exact_mod_cast hl'),
    zero_add,mul_zero]

def CQB (k : Cover) := ∑ᶠ p, contactQB k p

lemma total_contactQB (K : Type) [Field K] [NumberField K] (k : Cover) :
    Total (fun v : FinPlace K => contactQB k v.resPrime) (CQB k) :=
  total_resPrime K (Finset.finite_toSet _ |>.subset (supportQB k))

end OrderTriple.Energy
end

/-
The scaled profile has integer frequency endpoints 35, 39, 75, 105.
-/
noncomputable section
namespace OrderTriple.Energy
open Real OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

def LQS : Cell := ⟨1/105,1/75,1⟩
def MQS : Cell := ⟨1/75,1/39,2⟩
def HQS : Cell := ⟨1/39,1/35,1⟩

def RQS (_k : Cover) : ℝ := LQS.mass + MQS.mass + HQS.mass

lemma R_valQS (k : Cover) : RQS k = 214/6825 := by norm_num [RQS,Cell.mass,LQS,MQS,HQS]

lemma mass_posQS (k : Cover) : 0 < RQS k := by norm_num [R_valQS]

def archQS (_k : Cover) := same LQS + same MQS + same HQS + cross LQS MQS +
    cross LQS HQS + cross MQS HQS +
    reflection LQS LQS + reflection LQS MQS + reflection LQS HQS +
    reflection MQS LQS + reflection MQS MQS + reflection MQS HQS +
    reflection HQS LQS + reflection HQS MQS + reflection HQS HQS

def overlapQS (_k : Cover) (q : ℝ) :=
    intersection LQS LQS q + intersection LQS MQS q + intersection LQS HQS q +
    intersection MQS LQS q + intersection MQS MQS q + intersection MQS HQS q +
    intersection HQS LQS q + intersection HQS MQS q + intersection HQS HQS q

lemma largeQS {q : ℝ} (k : Cover) (hq : 5 ≤ q) : overlapQS k q = 0 := by
  have hz (a b : Cell) (ha : a.hi ≤ 1/35) (hb : 1/175 ≤ b.lo) : intersection a b q = 0 := by
    have hh : a.hi/q ≤ 1/175 := by
      rw [div_le_iff₀ (by linarith : 0 < q)]; linarith
    rw [intersection,max_eq_left (sub_nonpos.mpr
      ((min_le_left ..).trans (hh.trans (hb.trans (le_max_right ..))))),mul_zero]
  rw [overlapQS,hz LQS LQS,hz LQS MQS,hz LQS HQS,hz MQS LQS,hz MQS MQS,hz MQS HQS,hz HQS LQS,hz HQS MQS,hz HQS HQS] <;>
    norm_num [LQS,MQS,HQS]

def contactQS (k : Cover) (p : Nat.Primes) :=
  log p.val * (∑ᶠ i : ℕ, overlapQS k (p.val^(i+1) : ℕ))

lemma contact_eqQS (k : Cover) (p : Nat.Primes) :
    contactQS k p = log p.val * (overlapQS k p.val + overlapQS k (p.val^2 : ℕ)) := by
  have h : Function.support (fun i : ℕ => overlapQS k (p.val^(i+1) : ℕ)) ⊆
      (↑({0,1} : Finset ℕ) : Set ℕ) := by
    intro i hi
    by_contra hi'
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi'
    have hl : 5 ≤ p.val ^ (i+1) := calc
      5 ≤ (2:ℕ)^3 := by decide
      _ ≤ p.val ^ 3 := Nat.pow_le_pow_left p.prop.two_le _
      _ ≤ p.val ^ (i+1) := Nat.pow_le_pow_right p.prop.pos (by omega)
    have h : 5 ≤ p.val ^ (i+1) := by omega
    exact hi (largeQS k (by exact_mod_cast h))
  rw [contactQS,finsum_eq_sum_of_support_subset _ h]; simp

lemma supportQS (k : Cover) : Function.support (contactQS k) ⊆
    (↑({p₂,p₃} : Finset Nat.Primes) : Set Nat.Primes) := by
  intro p hp
  by_contra hn
  have hl : 5 ≤ p.val := by
    have hp₂ : p.val ≠ 2 := fun h => hn (by
      have : p = p₂ := Subtype.ext h
      simp [this])
    have hp₃ : p.val ≠ 3 := fun h => hn (by
      have : p = p₃ := Subtype.ext h
      simp [this])
    have hp₄ : p.val ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ p.prop)
    have := p.prop.two_le
    omega
  have hl' : 5 ≤ p.val^2 := hl.trans (Nat.le_self_pow (by decide) p.val)
  apply hp
  rw [contact_eqQS,largeQS k (by exact_mod_cast hl),largeQS k (by exact_mod_cast hl'),
    zero_add,mul_zero]

def CQS (k : Cover) := ∑ᶠ p, contactQS k p

lemma total_contactQS (K : Type) [Field K] [NumberField K] (k : Cover) :
    Total (fun v : FinPlace K => contactQS k v.resPrime) (CQS k) :=
  total_resPrime K (Finset.finite_toSet _ |>.subset (supportQS k))

end OrderTriple.Energy
end

/-
Evaluating the two contributions to the fee.
-/
noncomputable section
namespace OrderTriple.Energy
open Real

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma C_valQB (k : Cover) : CQB k = (41/130)*log 2 := by
  rw [CQB,finsum_eq_sum_of_support_subset _ (supportQB k),Finset.sum_pair (by decide : p₂ ≠ p₃),
    contact_eqQB,contact_eqQB]
  norm_num [p₂,p₃,overlapQB,intersection,LQB,MQB,HQB] <;> ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma arch_valQB (k : Cover) : archQB k =
    (-191/195)*Γ + (-739/195)*log 2 + (37/65)*log 3 + (48/13)*log 5 + (28/65)*log 7 + (-66/65)*log 11 + (-1)*log 13 + (-133/195)*log 19 + (37/39)*log 37 := by
  norm_num [archQB,same,cross,reflection,LQB,MQB,HQB,F]
  have h4 : log 4 = log 2+log 2 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h8 : log 8 = log 2+log 4 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h14 : log 14 = log 2+log 7 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h15 : log 15 = log 3+log 5 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h16 : log 16 = log 2+log 8 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h22 : log 22 = log 2+log 11 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h28 : log 28 = log 2+log 14 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h35 : log 35 = log 5+log 7 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h39 : log 39 = log 3+log 13 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h65 : log 65 = log 5+log 13 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h70 : log 70 = log 2+log 35 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h74 : log 74 = log 2+log 37 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h133 : log 133 = log 7+log 19 := by
    rw [← log_mul (by norm_num : (7:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h195 : log 195 = log 3+log 65 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h266 : log 266 = log 2+log 133 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  simp (disch := norm_num) only [log_div,log_one,h4,h8,h14,h15,h16,h22,h28,h35,h39,h65,h70,h74,h133,h195,h266]
  ring

end OrderTriple.Energy

namespace OrderTriple
open Real Energy

def Cover.feeQB (k : Cover) := (archQB k + CQB k)/(2*RQB k)

lemma fee_eqQB (k : Cover) : (archQB k + CQB k)/(2*RQB k) = k.feeQB := rfl

end OrderTriple
end

/-
Rational enclosures for the logarithms in the fee.
-/
noncomputable section
namespace OrderTriple
open Real Energy

lemma lxQB7 : 1945910148/1000000000 ≤ log 7 ∧ log 7 ≤ 1945910151/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 7 1 1945910148 1945910151 (by decide) (by decide +kernel)

lemma lxQB11 : 2397895271/1000000000 ≤ log 11 ∧ log 11 ≤ 2397895274/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 11 1 2397895271 2397895274 (by decide) (by decide +kernel)

lemma lxQB13 : 2564949356/1000000000 ≤ log 13 ∧ log 13 ≤ 2564949359/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 13 1 2564949356 2564949359 (by decide) (by decide +kernel)

lemma lxQB17 : 2833213343/1000000000 ≤ log 17 ∧ log 17 ≤ 2833213346/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 17 1 2833213343 2833213346 (by decide) (by decide +kernel)

lemma lxQB19 : 2944438978/1000000000 ≤ log 19 ∧ log 19 ≤ 2944438981/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 19 1 2944438978 2944438981 (by decide) (by decide +kernel)

lemma lxQB23 : 3135494214/1000000000 ≤ log 23 ∧ log 23 ≤ 3135494217/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 23 1 3135494214 3135494217 (by decide) (by decide +kernel)

lemma lxQB43 : 3761200114/1000000000 ≤ log 43 ∧ log 43 ≤ 3761200117/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 43 1 3761200114 3761200117 (by decide) (by decide +kernel)

lemma lxQB37 : 3610917909/1000000000 ≤ log 37 ∧ log 37 ≤ 3610917916/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 37 1 3610917909 3610917916 (by decide) (by decide +kernel)

lemma fee_upperQB (k : Cover) : k.feeQB < -0.43275 := by
  rw [Cover.feeQB,arch_valQB,C_valQB,R_valQB,div_lt_iff₀ (by norm_num)]
  linarith only [gamma_lower,log_two_gt_d9,log_three_lt_d9,log_five_lt_d9,
    lxQB7.2,lxQB11.1,lxQB13.1,lxQB19.1,lxQB37.2]

end OrderTriple
end

/-
The change of scale cancels in the normalized inequality.
-/
noncomputable section
namespace OrderTriple.Energy
open Real

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma C_valQS (k : Cover) : CQS k = CQB k / 35 := by
  rw [C_valQB]
  rw [CQS,finsum_eq_sum_of_support_subset _ (supportQS k),Finset.sum_pair (by decide : p₂ ≠ p₃),
    contact_eqQS,contact_eqQS]
  norm_num [p₂,p₃,overlapQS,intersection,LQS,MQS,HQS] <;> ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma arch_valQS (k : Cover) : archQS k = archQB k / 35 := by
  rw [arch_valQB]
  norm_num [archQS,same,cross,reflection,LQS,MQS,HQS,F]
  have h4 : log 4 = log 2+log 2 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h8 : log 8 = log 2+log 4 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h16 : log 16 = log 2+log 8 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h22 : log 22 = log 2+log 11 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h25 : log 25 = log 5+log 5 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h35 : log 35 = log 5+log 7 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h38 : log 38 = log 2+log 19 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h39 : log 39 = log 3+log 13 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h65 : log 65 = log 5+log 13 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h74 : log 74 = log 2+log 37 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h75 : log 75 = log 3+log 25 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h91 : log 91 = log 7+log 13 := by
    rw [← log_mul (by norm_num : (7:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h105 : log 105 = log 3+log 35 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h175 : log 175 = log 5+log 35 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h325 : log 325 = log 5+log 65 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h455 : log 455 = log 5+log 91 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h525 : log 525 = log 3+log 175 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h975 : log 975 = log 3+log 325 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h1365 : log 1365 = log 3+log 455 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  simp (disch := norm_num) only [log_div,log_one,h4,h8,h16,h22,h25,h35,h38,h39,h65,h74,h75,h91,h105,h175,h325,h455,h525,h975,h1365]
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma scalarQS_ok (k : Cover) : CQS k - 1.6*RQS k ≤ archQS k := by
  have hΓ : Γ ≤ 2.75 := by
    have h := log_le_log (by positivity : 0 < 2*π) (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow,Nat.cast_ofNat] at h
    unfold Γ
    linarith only [h,log_two_lt_d9,eulerMascheroniConstant_lt_two_thirds]
  rw [C_valQS,R_valQS,arch_valQS,C_valQB,arch_valQB]
  linarith only [hΓ,log_two_lt_d9,log_three_gt_d9,log_five_gt_d9,
    lxQB7.1,lxQB11.2,lxQB13.2,lxQB19.2,lxQB37.1]

end OrderTriple.Energy
namespace OrderTriple
open Energy

lemma fee_eqQS (k : Cover) : (archQS k + CQS k)/(2*RQS k) = k.feeQB := by
  rw [Cover.feeQB,arch_valQS,C_valQS,R_valQS,R_valQB]
  ring

end OrderTriple
end

/-
Mass, archimedean contribution and prime overlaps of the three-cell profile.
-/
noncomputable section
namespace OrderTriple.Energy
open Real OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

def LFB : Cell := ⟨1/3,35/90,1⟩
def MFB : Cell := ⟨35/90,35/45,2⟩
def HFB : Cell := ⟨35/45,1,1⟩

def RFB (_k : Cover) : ℝ := LFB.mass + MFB.mass + HFB.mass

lemma R_valFB (k : Cover) : RFB k = 19/18 := by norm_num [RFB,Cell.mass,LFB,MFB,HFB]

lemma mass_posFB (k : Cover) : 0 < RFB k := by norm_num [R_valFB]

def archFB (_k : Cover) := same LFB + same MFB + same HFB + cross LFB MFB +
    cross LFB HFB + cross MFB HFB +
    reflection LFB LFB + reflection LFB MFB + reflection LFB HFB +
    reflection MFB LFB + reflection MFB MFB + reflection MFB HFB +
    reflection HFB LFB + reflection HFB MFB + reflection HFB HFB

def overlapFB (_k : Cover) (q : ℝ) :=
    intersection LFB LFB q + intersection LFB MFB q + intersection LFB HFB q +
    intersection MFB LFB q + intersection MFB MFB q + intersection MFB HFB q +
    intersection HFB LFB q + intersection HFB MFB q + intersection HFB HFB q

lemma largeFB {q : ℝ} (k : Cover) (hq : 5 ≤ q) : overlapFB k q = 0 := by
  have hz (a b : Cell) (ha : a.hi ≤ 1) (hb : 1/5 ≤ b.lo) : intersection a b q = 0 := by
    have hh : a.hi/q ≤ 1/5 := by
      rw [div_le_iff₀ (by linarith : 0 < q)]; linarith
    rw [intersection,max_eq_left (sub_nonpos.mpr
      ((min_le_left ..).trans (hh.trans (hb.trans (le_max_right ..))))),mul_zero]
  rw [overlapFB,hz LFB LFB,hz LFB MFB,hz LFB HFB,hz MFB LFB,hz MFB MFB,hz MFB HFB,hz HFB LFB,hz HFB MFB,hz HFB HFB] <;>
    norm_num [LFB,MFB,HFB]

def contactFB (k : Cover) (p : Nat.Primes) :=
  log p.val * (∑ᶠ i : ℕ, overlapFB k (p.val^(i+1) : ℕ))

lemma contact_eqFB (k : Cover) (p : Nat.Primes) :
    contactFB k p = log p.val * (overlapFB k p.val + overlapFB k (p.val^2 : ℕ)) := by
  have h : Function.support (fun i : ℕ => overlapFB k (p.val^(i+1) : ℕ)) ⊆
      (↑({0,1} : Finset ℕ) : Set ℕ) := by
    intro i hi
    by_contra hi'
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi'
    have hl : 5 ≤ p.val ^ (i+1) := calc
      5 ≤ (2:ℕ)^3 := by decide
      _ ≤ p.val ^ 3 := Nat.pow_le_pow_left p.prop.two_le _
      _ ≤ p.val ^ (i+1) := Nat.pow_le_pow_right p.prop.pos (by omega)
    have h : 5 ≤ p.val ^ (i+1) := by omega
    exact hi (largeFB k (by exact_mod_cast h))
  rw [contactFB,finsum_eq_sum_of_support_subset _ h]; simp

lemma supportFB (k : Cover) : Function.support (contactFB k) ⊆
    (↑({p₂,p₃} : Finset Nat.Primes) : Set Nat.Primes) := by
  intro p hp
  by_contra hn
  have hl : 5 ≤ p.val := by
    have hp₂ : p.val ≠ 2 := fun h => hn (by
      have : p = p₂ := Subtype.ext h
      simp [this])
    have hp₃ : p.val ≠ 3 := fun h => hn (by
      have : p = p₃ := Subtype.ext h
      simp [this])
    have hp₄ : p.val ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ p.prop)
    have := p.prop.two_le
    omega
  have hl' : 5 ≤ p.val^2 := hl.trans (Nat.le_self_pow (by decide) p.val)
  apply hp
  rw [contact_eqFB,largeFB k (by exact_mod_cast hl),largeFB k (by exact_mod_cast hl'),
    zero_add,mul_zero]

def CFB (k : Cover) := ∑ᶠ p, contactFB k p

lemma total_contactFB (K : Type) [Field K] [NumberField K] (k : Cover) :
    Total (fun v : FinPlace K => contactFB k v.resPrime) (CFB k) :=
  total_resPrime K (Finset.finite_toSet _ |>.subset (supportFB k))

end OrderTriple.Energy
end

/-
The scaled profile has integer frequency endpoints 35, 45, 90, 105.
-/
noncomputable section
namespace OrderTriple.Energy
open Real OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

def LFS : Cell := ⟨1/105,1/90,1⟩
def MFS : Cell := ⟨1/90,1/45,2⟩
def HFS : Cell := ⟨1/45,1/35,1⟩

def RFS (_k : Cover) : ℝ := LFS.mass + MFS.mass + HFS.mass

lemma R_valFS (k : Cover) : RFS k = 19/630 := by norm_num [RFS,Cell.mass,LFS,MFS,HFS]

lemma mass_posFS (k : Cover) : 0 < RFS k := by norm_num [R_valFS]

def archFS (_k : Cover) := same LFS + same MFS + same HFS + cross LFS MFS +
    cross LFS HFS + cross MFS HFS +
    reflection LFS LFS + reflection LFS MFS + reflection LFS HFS +
    reflection MFS LFS + reflection MFS MFS + reflection MFS HFS +
    reflection HFS LFS + reflection HFS MFS + reflection HFS HFS

def overlapFS (_k : Cover) (q : ℝ) :=
    intersection LFS LFS q + intersection LFS MFS q + intersection LFS HFS q +
    intersection MFS LFS q + intersection MFS MFS q + intersection MFS HFS q +
    intersection HFS LFS q + intersection HFS MFS q + intersection HFS HFS q

lemma largeFS {q : ℝ} (k : Cover) (hq : 5 ≤ q) : overlapFS k q = 0 := by
  have hz (a b : Cell) (ha : a.hi ≤ 1/35) (hb : 1/175 ≤ b.lo) : intersection a b q = 0 := by
    have hh : a.hi/q ≤ 1/175 := by
      rw [div_le_iff₀ (by linarith : 0 < q)]; linarith
    rw [intersection,max_eq_left (sub_nonpos.mpr
      ((min_le_left ..).trans (hh.trans (hb.trans (le_max_right ..))))),mul_zero]
  rw [overlapFS,hz LFS LFS,hz LFS MFS,hz LFS HFS,hz MFS LFS,hz MFS MFS,hz MFS HFS,hz HFS LFS,hz HFS MFS,hz HFS HFS] <;>
    norm_num [LFS,MFS,HFS]

def contactFS (k : Cover) (p : Nat.Primes) :=
  log p.val * (∑ᶠ i : ℕ, overlapFS k (p.val^(i+1) : ℕ))

lemma contact_eqFS (k : Cover) (p : Nat.Primes) :
    contactFS k p = log p.val * (overlapFS k p.val + overlapFS k (p.val^2 : ℕ)) := by
  have h : Function.support (fun i : ℕ => overlapFS k (p.val^(i+1) : ℕ)) ⊆
      (↑({0,1} : Finset ℕ) : Set ℕ) := by
    intro i hi
    by_contra hi'
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi'
    have hl : 5 ≤ p.val ^ (i+1) := calc
      5 ≤ (2:ℕ)^3 := by decide
      _ ≤ p.val ^ 3 := Nat.pow_le_pow_left p.prop.two_le _
      _ ≤ p.val ^ (i+1) := Nat.pow_le_pow_right p.prop.pos (by omega)
    have h : 5 ≤ p.val ^ (i+1) := by omega
    exact hi (largeFS k (by exact_mod_cast h))
  rw [contactFS,finsum_eq_sum_of_support_subset _ h]; simp

lemma supportFS (k : Cover) : Function.support (contactFS k) ⊆
    (↑({p₂,p₃} : Finset Nat.Primes) : Set Nat.Primes) := by
  intro p hp
  by_contra hn
  have hl : 5 ≤ p.val := by
    have hp₂ : p.val ≠ 2 := fun h => hn (by
      have : p = p₂ := Subtype.ext h
      simp [this])
    have hp₃ : p.val ≠ 3 := fun h => hn (by
      have : p = p₃ := Subtype.ext h
      simp [this])
    have hp₄ : p.val ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ p.prop)
    have := p.prop.two_le
    omega
  have hl' : 5 ≤ p.val^2 := hl.trans (Nat.le_self_pow (by decide) p.val)
  apply hp
  rw [contact_eqFS,largeFS k (by exact_mod_cast hl),largeFS k (by exact_mod_cast hl'),
    zero_add,mul_zero]

def CFS (k : Cover) := ∑ᶠ p, contactFS k p

lemma total_contactFS (K : Type) [Field K] [NumberField K] (k : Cover) :
    Total (fun v : FinPlace K => contactFS k v.resPrime) (CFS k) :=
  total_resPrime K (Finset.finite_toSet _ |>.subset (supportFS k))

end OrderTriple.Energy
end

/-
Evaluating the two contributions to the fee.
-/
noncomputable section
namespace OrderTriple.Energy
open Real

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma C_valFB (k : Cover) : CFB k = (1/3)*log 2 := by
  rw [CFB,finsum_eq_sum_of_support_subset _ (supportFB k),Finset.sum_pair (by decide : p₂ ≠ p₃),
    contact_eqFB,contact_eqFB]
  norm_num [p₂,p₃,overlapFB,intersection,LFB,MFB,HFB] <;> ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma arch_valFB (k : Cover) : archFB k =
    (-11/12)*Γ + (145/36)*log 2 + (5/12)*log 3 + (-35/18)*log 5 + (7/18)*log 7 + (-11/36)*log 11 + (13/36)*log 13 := by
  norm_num [archFB,same,cross,reflection,LFB,MFB,HFB,F]
  have h4 : log 4 = log 2+log 2 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h6 : log 6 = log 2+log 3 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h8 : log 8 = log 2+log 4 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h9 : log 9 = log 3+log 3 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h10 : log 10 = log 2+log 5 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h14 : log 14 = log 2+log 7 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h16 : log 16 = log 2+log 8 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h18 : log 18 = log 2+log 9 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h25 : log 25 = log 5+log 5 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  simp (disch := norm_num) only [log_div,log_one,h4,h6,h8,h9,h10,h14,h16,h18,h25]
  ring

end OrderTriple.Energy

namespace OrderTriple
open Real Energy

def Cover.feeFB (k : Cover) := (archFB k + CFB k)/(2*RFB k)

lemma fee_eqFB (k : Cover) : (archFB k + CFB k)/(2*RFB k) = k.feeFB := rfl

end OrderTriple
end

/-
Rational enclosures for the logarithms in the fee.
-/
noncomputable section
namespace OrderTriple
open Real Energy

lemma lxFB7 : 1945910148/1000000000 ≤ log 7 ∧ log 7 ≤ 1945910151/1000000000 :=
  lxQB7

lemma lxFB11 : 2397895271/1000000000 ≤ log 11 ∧ log 11 ≤ 2397895274/1000000000 :=
  lxQB11

lemma lxFB13 : 2564949356/1000000000 ≤ log 13 ∧ log 13 ≤ 2564949359/1000000000 :=
  lxQB13

lemma lxFB17 : 2833213343/1000000000 ≤ log 17 ∧ log 17 ≤ 2833213346/1000000000 :=
  lxQB17

lemma lxFB19 : 2944438978/1000000000 ≤ log 19 ∧ log 19 ≤ 2944438981/1000000000 :=
  lxQB19

lemma lxFB23 : 3135494214/1000000000 ≤ log 23 ∧ log 23 ≤ 3135494217/1000000000 :=
  lxQB23

lemma lxFB43 : 3761200114/1000000000 ≤ log 43 ∧ log 43 ≤ 3761200117/1000000000 :=
  lxQB43

lemma fee_upperFB (k : Cover) : k.feeFB < -0.43215 := by
  rw [Cover.feeFB,arch_valFB,C_valFB,R_valFB,div_lt_iff₀ (by norm_num)]
  linarith only [gamma_lower,log_two_lt_d9,log_three_lt_d9,log_five_gt_d9,
    lxFB7.2,lxFB11.1,lxFB13.2]

end OrderTriple
end

/-
The change of scale cancels in the normalized inequality.
-/
noncomputable section
namespace OrderTriple.Energy
open Real

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma C_valFS (k : Cover) : CFS k = CFB k / 35 := by
  rw [C_valFB]
  rw [CFS,finsum_eq_sum_of_support_subset _ (supportFS k),Finset.sum_pair (by decide : p₂ ≠ p₃),
    contact_eqFS,contact_eqFS]
  norm_num [p₂,p₃,overlapFS,intersection,LFS,MFS,HFS] <;> ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma arch_valFS (k : Cover) : archFS k = archFB k / 35 := by
  rw [arch_valFB]
  norm_num [archFS,same,cross,reflection,LFS,MFS,HFS,F]
  have h4 : log 4 = log 2+log 2 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h8 : log 8 = log 2+log 4 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h15 : log 15 = log 3+log 5 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h16 : log 16 = log 2+log 8 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h21 : log 21 = log 3+log 7 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h30 : log 30 = log 2+log 15 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h35 : log 35 = log 5+log 7 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h45 : log 45 = log 3+log 15 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h63 : log 63 = log 3+log 21 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h90 : log 90 = log 2+log 45 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h105 : log 105 = log 3+log 35 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h126 : log 126 = log 2+log 63 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h315 : log 315 = log 3+log 105 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h630 : log 630 = log 2+log 315 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  simp (disch := norm_num) only [log_div,log_one,h4,h8,h15,h16,h21,h30,h35,h45,h63,h90,h105,h126,h315,h630]
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma scalarFS_ok (k : Cover) : CFS k - 1.6*RFS k ≤ archFS k := by
  have hΓ : Γ ≤ 2.75 := by
    have h := log_le_log (by positivity : 0 < 2*π) (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow,Nat.cast_ofNat] at h
    unfold Γ
    linarith only [h,log_two_lt_d9,eulerMascheroniConstant_lt_two_thirds]
  rw [C_valFS,R_valFS,arch_valFS,C_valFB,arch_valFB]
  linarith only [hΓ,log_two_gt_d9,log_three_gt_d9,log_five_lt_d9,
    lxFB7.1,lxFB11.2,lxFB13.1]

end OrderTriple.Energy
namespace OrderTriple
open Energy

lemma fee_eqFS (k : Cover) : (archFS k + CFS k)/(2*RFS k) = k.feeFB := by
  rw [Cover.feeFB,arch_valFS,C_valFS,R_valFS,R_valFB]
  ring

end OrderTriple
end
