import Conjectures.Goldbach.RoughShiftUniformCost.Part012
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CentralCount
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutReady
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates
import Conjectures.Goldbach.RoughShiftUniformCost.Part014

/-! 只取双筛构造中的上界部分。交给高模数分布定理的权是小素数上权和外层上权的卷积。 -/

namespace UniformCostResearch.RoughShift
open Real Filter Wang2 WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open Wang2.Pack (Weight Ready)
open private Wang2.Layer.tiny_seed_pair Wang2.Layer.sandwich from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates
noncomputable section

structure HighCertificate (k N J : ℕ) (w : Weight) : Prop where
  ready : Ready k N J w
  point : ∀ m ≠ 0, sieveSetIndicator (sieving N) m ≤ divisorSum w m
  price : (N:ℝ) * Count.Price k w ≤ 2 * deepRate * base N

theorem high_price {k N : ℕ} {e η : ℝ} {a b : Weight}
    (hn : 2 ≤ N) (hu : N ≤ 2^k) (hη : η ≤ stage.z) (he : 0 < e)
    (hc : (densityLimit stage.z+e)*highEnvelope e ≤ 2*deepRate)
    (hs : SeedPair η e N a b) (hv : densityRatio stage.z N ≤ densityLimit stage.z+e)
    (ho : oddTotientMass (stage.D true N) (stage.large true η N) ≤
      rosserDensityProduct (stage.primes η N) * (suzukiContinuousUpperFactor deepParam + e)) :
    (N:ℝ) * Count.Price k (presievedUpper b (stage.large true η N)) ≤ 2*deepRate*base N := by
  have hh := stage.outer_prime true (η := η) (L := N)
  have hh' := stage.outer_support true η (L := N)
  have hm := (presievedRosser_totient_mass (band_disjoint η stage.z N)
    a b (stage.large true η N) (stage.large true η N)
    hs.lower.prime hs.upper.prime hh hh (stage.total_budget true hu)
    hs.lower.support hs.upper.support hh' hh').2
  have hf := add_pos high_factor_pos he
  have h₁ := mul_le_mul_of_nonneg_left ho ((density_nonneg η N).trans hs.massV)
  have h₂ := mul_le_mul_of_nonneg_right hs.massU
    (mul_nonneg (density_band_nonneg η stage.z N) hf.le)
  have h₃ : Count.Price k (presievedUpper b (stage.large true η N)) ≤
      rosserDensityProduct (primeSet stage.z N)*highEnvelope e := by
    rw [Count.Price,hm,← density_split (by omega : 1 ≤ N) hη]
    apply (h₁.trans h₂).trans_eq
    unfold highEnvelope
    ring
  have hh₁ := (mul_le_mul_of_nonneg_right hv (mul_nonneg (exp_pos _).le hf.le)).trans hc
  have h := mul_le_mul_of_nonneg_right hh₁ (base_pos universal_half hn).le
  rw [mul_right_comm (densityRatio _ _),densityRatio_eq hn,mul_assoc (N:ℝ)] at h
  exact (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)).trans h

theorem high_certificates :
    ∃ J, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∃ w : Weight, HighCertificate k N J w := by
  obtain ⟨e,he,hc⟩ := high_margin
  obtain ⟨η,hη,hη',hs⟩ := Wang2.Layer.tiny_seed_pair he
  obtain ⟨J,hJ,hr⟩ := stage.both_ready hη
  have hz : η ≤ stage.z := by linarith only [hη',stage.zlo]
  have hv := densityRatio_bounds stage.zpos (by linarith only [stage.zhi]) he
  refine ⟨J,hJ,?_⟩
  filter_upwards [hr,eventually_on_block hs,eventually_on_block (high_band he),
    eventually_on_block hv,eventually_on_block (Wang2.Layer.sandwich stage)]
    with k hr hs hm hv hp N hn hl hu
  obtain ⟨a,b,hs⟩ := hs N hl
  refine ⟨presievedUpper b (stage.large true η N),hr N hn hl hu true b hs.upper,?_,
    high_price hn hu hz he hc hs (hv N hl).2 (hm N hl η)⟩
  intro m h
  have hd := (presievedRosser_pointwise (band_disjoint η stage.z N)
    a b (stage.tested false k η N) (stage.large true η N) hs.lower.prime hs.upper.prime
    (fun n hn => stage.outer_prime false n (Wang2.Cut.weight_ne hn).2)
    (stage.outer_prime true) h (hs.pointwise m h) (hp N hl k η m h)).2
  rw [band_union (by omega : 1 ≤ N) hz] at hd
  exact hd

end
end UniformCostResearch.RoughShift

/-! 把经过三元组截断的权用在中心素数区间上，并给出带新价格的证书。 -/

namespace UniformCostResearch.RoughShift
open Real Filter Wang2 WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open Wang2.Pack (Weight Ready)
open private Wang2.Layer.tiny_seed_pair from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates
noncomputable section


namespace SiftPlan
variable (p : SiftPlan)

structure Certificate (k N J : ℕ) (w : Weight) : Prop where
  ready : Ready k N J w
  point : ∀ m ≠ 0, sieveSetIndicator (primeSet p.z N) m ≤ divisorSum w m
  tight : (N:ℝ) * Count.Price k w ≤ 2 * p.rate * base N

theorem raised_price {k N : ℕ} {e η : ℝ} {a b : Weight}
    (hn : 2 ≤ N) (hu : N ≤ 2^k) (hη : η ≤ p.z) (he : 0 < e)
    (hc : (densityLimit p.z+e)*p.raisedEnvelope e ≤ 2*p.rate)
    (hs : SeedPair η e N a b) (hv : densityRatio p.z N ≤ densityLimit p.z+e)
    (ho : oddTotientMass (prunedD N) (prunedTested p.z k η N) ≤
      rosserDensityProduct (band η p.z N) * (p.raisedUpper + e)) :
    (N:ℝ) * Count.Price k (presievedUpper b (prunedTested p.z k η N)) ≤ 2*p.rate*base N := by
  have hh := pruned_prime (z := p.z) (k := k) (η := η) (L := N)
  have hh' := pruned_support (z := p.z) (k := k) (η := η) (L := N)
  have htot := (Nat.mul_le_mul_left (smallLevel N) (prunedD_le (show 1 ≤ N by omega))).trans
    (stage.total_budget false hu)
  have hm := (presievedRosser_totient_mass (band_disjoint η p.z N)
    a b (prunedTested p.z k η N) (prunedTested p.z k η N)
    hs.lower.prime hs.upper.prime hh hh htot
    hs.lower.support hs.upper.support hh' hh').2
  have hf := add_pos p.raised_factor_pos he
  have h₁ := mul_le_mul_of_nonneg_left ho ((density_nonneg η N).trans hs.massV)
  have h₂ := mul_le_mul_of_nonneg_right hs.massU
    (mul_nonneg (density_band_nonneg η p.z N) hf.le)
  have h₃ : Count.Price k (presievedUpper b (prunedTested p.z k η N)) ≤
      rosserDensityProduct (primeSet p.z N)*p.raisedEnvelope e := by
    rw [Count.Price,hm,← density_split (by omega : 1 ≤ N) hη]
    apply (h₁.trans h₂).trans_eq
    unfold raisedEnvelope
    ring
  have hh₁ := (mul_le_mul_of_nonneg_right hv (mul_nonneg (exp_pos _).le hf.le)).trans hc
  have h := mul_le_mul_of_nonneg_right hh₁ (base_pos universal_half hn).le
  rw [mul_right_comm (densityRatio _ _),densityRatio_eq hn,mul_assoc (N:ℝ)] at h
  exact (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)).trans h

theorem raised_point :
    ∀ᶠ N : ℕ in atTop, ∀ (k : ℕ) (η : ℝ), ∀ m ≠ 0,
      sieveSetIndicator (band η p.z N) m ≤ divisorSum (prunedTested p.z k η N) m := by
  have hz : p.z * 1 < prunedLevel := by
    unfold prunedLevel
    linarith only [p.zhi]
  filter_upwards [cut_level p.zpos.le zero_lt_one hz,
    (floor_power_tendsto (show 0 < prunedLevel by norm_num [prunedLevel])).eventually_ge_atTop 2]
    with N hc hd k η m hm
  rw [div_one,Real.rpow_one] at hc
  have hD (q) (hp : q ∈ band η p.z N) : q < prunedD N :=
    (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hc)
  exact pruned_divisor_sum k _ _ hm (fun _ hp => (band_info hp).1) hD hd

theorem raised_certificates :
    ∃ J, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∃ w : Weight, p.Certificate k N J w := by
  obtain ⟨e,he,hc⟩ := p.raised_margin
  obtain ⟨η,hη,hη',hs⟩ := Wang2.Layer.tiny_seed_pair he
  obtain ⟨J,hJ,hr⟩ := pruned_ready p.zpos p.zhi hη
  have hz : η ≤ p.z := by linarith only [hη',p.zlo]
  have hv := densityRatio_bounds p.zpos (by linarith only [p.zhi]) he
  refine ⟨J,hJ,?_⟩
  filter_upwards [hr,eventually_on_block hs,eventually_on_block (p.raised_band he),
    eventually_on_block hv,eventually_on_block p.raised_point,eventually_ge_atTop 100000]
    with k hr hs hm hv ht hk N hn hl hu
  obtain ⟨a,b,hs⟩ := hs N hl
  have hprice := p.raised_price hn hu hz he hc hs (hv N hl).2 (hm N hl hu hk hη'.le)
  refine ⟨presievedUpper b (prunedTested p.z k η N),hr N hn hl hu b hs.upper,?_,hprice⟩
  intro m h
  have hzero : divisorSum (0 : Weight) m ≤ sieveSetIndicator (band η p.z N) m := by
    simp only [divisorSum,zero_apply,Finset.sum_const_zero,sieveSetIndicator]
    split <;> norm_num
  have hd := (presievedRosser_pointwise (band_disjoint η p.z N)
    a b 0 (prunedTested p.z k η N) hs.lower.prime hs.upper.prime
    (fun n hn => (hn (by simp)).elim) pruned_prime h (hs.pointwise m h)
    ⟨hzero, ht N hl k η m h⟩).2
  rw [band_union (by omega : 1 ≤ N) hz] at hd
  exact hd

end SiftPlan

end
end UniformCostResearch.RoughShift
