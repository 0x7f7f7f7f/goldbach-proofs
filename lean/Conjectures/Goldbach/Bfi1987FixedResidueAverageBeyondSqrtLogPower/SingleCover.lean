import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleTheta
-- SPDX-License-Identifier: Apache-2.0

/- The logarithmic count and dyadic covering steps adapt the proof of
thm11_psi_of_prime_interval_grh by Goldbach Proofs contributors, in the
Apache-2.0 module Maynard2025FixedResidue11over21ConvenientDivisors.PsiFromPrimes. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
variable [band : Band]

lemma cover_nonneg (s : Finset ℕ) (t : ℕ → Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ i ∈ s, ∑ b ∈ t i, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hu := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hn : 0 ≤ ∑ b ∈ t i ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith only [hu,hn,ih]

lemma theta_covered {a : ℤ} {x Q A C : ℝ}
    (hx16 : 16 ≤ x) (hQ1 : 1 ≤ Q) (hQx : Q ≤ x) (hc : 0 < C)
    (h : ∀ U : ℝ, 1 ≤ U → U ≤ Q →
      ∑ q ∈ (dyadicIoc U).filter (fun q => Nat.Coprime q a.natAbs), |thetaDisc a x q| ≤
        C*x/(Real.log x)^(A+1)) :
    ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), |thetaDisc a x q| ≤
      3*C*x/(Real.log x)^A := by
  have hxPos : 0 < x := by linarith
  have hlogPos := Real.log_pos (show 1 < x by linarith)
  have hlogGe2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  let K := Nat.log 2 ⌊Q⌋₊ + 1
  let T (k : ℕ) := (dyadicIoc ((2:ℝ)^k)).filter (fun q => Nat.Coprime q a.natAbs)
  let S := (Finset.Icc 2 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)
  have h₁ : (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs) ⊆ insert 1 S := by
    intro q hq
    obtain ⟨hq1,hq2⟩ := mem_filter.mp hq
    rw [mem_Icc] at hq1
    by_cases he : q = 1
    · exact mem_insert.mpr (.inl he)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hq1.2⟩,hq2⟩))
  have hsub : S ⊆ (range K).biUnion T := by
    intro q hq
    obtain ⟨hI,hcop⟩ := mem_filter.mp hq
    obtain ⟨k,hk,hD⟩ := mem_biUnion.mp (cover_two _ hI)
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hD,hcop⟩⟩
  have hf : 1 ≤ ⌊Q⌋₊ := Nat.le_floor hQ1
  have hpow : (2:ℝ)^(Nat.log 2 ⌊Q⌋₊) ≤ Q :=
    (show (2:ℝ)^(Nat.log 2 ⌊Q⌋₊) ≤ (⌊Q⌋₊ : ℝ) by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)).trans (Nat.floor_le (by linarith))
  have hK : (K:ℝ) ≤ 3*Real.log x := by
    have hlog := Real.log_le_log (by positivity) (hpow.trans hQx)
    rw [Real.log_pow] at hlog
    have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    dsimp [K]; push_cast; nlinarith only [hlog,hlog2,hlogGe2]
  calc
    _ ≤ ∑ q ∈ insert 1 S, |thetaDisc a x q| :=
      sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => abs_nonneg _)
    _ = ∑ q ∈ S, |thetaDisc a x q| := by
      have hn : 1 ∉ S := by simp [S]
      rw [sum_insert hn,show thetaDisc a x 1 = 0 by simp [thetaDisc,apWeightR],abs_zero,zero_add]
    _ ≤ ∑ q ∈ (range K).biUnion T, |thetaDisc a x q| :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ k ∈ range K, ∑ q ∈ T k, |thetaDisc a x q| :=
      cover_nonneg _ _ _ (fun _ => abs_nonneg _)
    _ ≤ ∑ _k ∈ range K, C*x/(Real.log x)^(A+1) := by
      refine sum_le_sum fun k hk => h _ (one_le_pow₀ (by norm_num)) ?_
      have hk' : k ≤ Nat.log 2 ⌊Q⌋₊ := Nat.le_of_lt_succ (mem_range.mp hk)
      exact (pow_le_pow_right₀ (by norm_num) hk').trans hpow
    _ = K * (C*x/(Real.log x)^(A+1)) := by simp
    _ ≤ (3*Real.log x)*(C*x/(Real.log x)^(A+1)) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by rw [Real.rpow_add hlogPos, Real.rpow_one]; field_simp

lemma coprime_one_filter (a : ℤ) :
    ({1} : Finset ℕ).filter (fun q => Nat.Coprime q a.natAbs) = {1} := by
  ext n
  rw [mem_filter,mem_singleton]
  exact ⟨fun h => h.1,fun h => ⟨h,by rw [h]; simp⟩⟩

lemma theta_all (hPrime : SinglePrimeHyp) {a : ℤ} (ha : a ≠ 0) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ x Q : ℝ, x₀ ≤ x → 1 ≤ Q → Q ≤ x ^ ((1:ℝ)/2 + Band.radius/100) →
        ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), |thetaDisc a x q| ≤
          C*x / (Real.log x)^A := by
  have hb := Band.pos
  obtain ⟨C,hC,x₀,hx₀,h⟩ := weighted_dyad hPrime a ha (Band.radius/100) (A+1)
    (by positivity) (by positivity)
  refine ⟨3*C,by positivity,x₀,hx₀,?_⟩
  intro x Q hx hQ1 hQ
  have hx16 := hx₀.trans hx
  have hQx : Q ≤ x := hQ.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16] : 1 ≤ x)
      (show (1:ℝ)/2 + Band.radius/100 ≤ 1 by linarith only [Band.small]))
  apply theta_covered hx16 hQ1 hQx hC
  intro U hU hUQ
  have hreg : UpperModuli x (Band.radius/100) 1 U :=
    ⟨le_rfl,hU,rfl,by linarith,hUQ.trans hQ⟩
  have hdy := h x 1 U hx hreg
  simpa only [first_one,coprime_one_filter,sum_singleton,one_mul] using hdy

end Conjectures.Goldbach.Maynard11over21.Single
