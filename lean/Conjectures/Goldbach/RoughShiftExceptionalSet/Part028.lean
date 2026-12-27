import Conjectures.Goldbach.RoughShiftExceptionalSet.Part010
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CentralCount
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutReady
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part027

/-! 只取双筛构造中的上界部分。交给高模数分布定理的权是小素数上权和外层上权的卷积。 -/

namespace ExceptionalSetResearch.RoughShift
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
end ExceptionalSetResearch.RoughShift

/-! 按原始反射方向恢复筛权收入。固定的核心区间换成任意两个端点截出的子区间。 -/

namespace ExceptionalSetResearch.RoughShift
open Filter Finset Real Wang2 WangSieve Dyadic2k.RI
open Wang2.Blocks ExceptionalSetResearch.Moving Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight assess save clean clean_apply)
open scoped Classical
noncomputable section

variable {k N J : ℕ} {w : Weight} (bounds : ℕ → ℕ × ℕ)

theorem pband_subset (N U V : ℕ) : pband N U V ⊆ Wang2.Count.pool N := by
  intro p hp
  obtain ⟨hn,hl,hc,hp,_,_⟩ := mem_filter.mp hp
  exact Wang2.Count.mem_pool.mpr ⟨⟨hl,mem_range.mp hn⟩,hp,hc⟩

theorem crop_theta_value (N n : ℕ) :
    cropped bounds N (clean N Wang2.Count.thetaWeight) n =
    if n ∈ pband N (bounds N).1 (bounds N).2 then log n else 0 := by
  have hr : n ∈ Ioc (cropLo bounds N) (cropHi bounds N) ↔
      n < N ∧ N < 100000*n ∧ (bounds N).1 < n ∧ n ≤ (bounds N).2 := by
    rw [mem_Ioc,cropLo,cropHi]
    omega
  simp only [cropped,cut_apply,hr,clean_apply,Wang2.Count.theta_apply,pband,mem_filter,mem_range]
  split_ifs <;> first | rfl | exfalso; tauto

theorem pband_kernel (s : Site k N) (d : ℕ) :
    hbCentered N d (cropped bounds N (clean N Wang2.Count.thetaWeight)) =
      ∑ p ∈ pband N (bounds N).1 (bounds N).2, log p * hbKernel N d p := by
  let S := pband N (bounds N).1 (bounds N).2
  have he : S ⊆ (Ico 1 N).filter Odd := by
    intro p hp
    have hh := Wang2.Count.mem_pool.mp (pband_subset _ _ _ hp)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hh.2.1.pos,hh.1.2⟩, Nat.coprime_two_right.mp
      (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp s.even) hh.2.2.symm)⟩
  have hf : ((Ico 1 N).filter Odd).filter (· ∈ S) = S := by
    ext p
    rw [mem_filter,and_iff_right_iff_imp]
    exact fun h => he h
  unfold hbCentered
  simp only [crop_theta_value,ite_mul,zero_mul,← sum_filter]
  rw [show ((Ico 1 N).filter Odd).filter (· ∈ pband N (bounds N).1 (bounds N).2) = _ from hf]

def cropRevenue (N U V : ℕ) (w : Weight) :=
  ∑ p ∈ pband N U V, log p * divisorSum w (N-p)

theorem crop_price [R6Large (2^k)] (s : Site k N) (hw : Wang2.Count.Scope k w) :
    cropProbe bounds (2^k) N w (clean N Wang2.Count.thetaWeight) =
      cropRevenue N (bounds N).1 (bounds N).2 w -
        pvolume N (bounds N).1 (bounds N).2 * Wang2.Count.Price k w := by
  simp only [cropProbe,action,assess,pband_kernel bounds s,mul_sum]
  rw [sum_comm,cropRevenue,pvolume,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := pband_subset _ _ _ hp
  rw [← mul_sub,← Wang2.Count.kernel_reflection s hw (Wang2.Count.pool_lt h)
    (fun d hd => Wang2.Count.pool_unit s hw h hd),assess,mul_sum]
  exact sum_congr rfl fun d _ => by ring

theorem revenue_upper {U V : ℕ} (hn : 2 ≤ N) (hw : HighCertificate k N J w) :
    psift N U V ≤ cropRevenue N U V w := by
  rw [psift,sum_filter,cropRevenue]
  refine sum_le_sum fun p hp => ?_
  have h := Wang2.Count.mem_pool.mp (pband_subset _ _ _ hp)
  have hl : 0 ≤ log p := log_nonneg (Nat.one_le_cast.mpr h.2.1.one_le)
  have ht : 0 < N-p := Nat.sub_pos_of_lt h.1.2
  apply le_trans _ (mul_le_mul_of_nonneg_left (hw.point _ ht.ne') hl)
  by_cases hr : N-p ∈ rough N
  · have hav : ∀ q ∈ sieving N, ¬q ∣ N-p := by
      intro q hq hd
      have hq' := sieve_mem hq
      have hge : (N:ℝ)^alpha ≤ q := (mem_filter.mp hr).2 q
        (Nat.mem_primeFactors.mpr ⟨hq'.1,hd,ht.ne'⟩)
      exact (cutoff_lt hn).not_ge (hge.trans (Nat.cast_le.mpr hq'.2.2))
    rw [ite_eq_left hr,sieveSetIndicator,ite_eq_left hav,mul_one]
  · rw [ite_eq_right hr,sieveSetIndicator]
    apply mul_nonneg hl
    split <;> norm_num

end
end ExceptionalSetResearch.RoughShift
