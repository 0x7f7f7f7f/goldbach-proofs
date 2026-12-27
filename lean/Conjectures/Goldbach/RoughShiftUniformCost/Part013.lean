import Conjectures.Goldbach.RoughShiftUniformCost.Part003
import Conjectures.Goldbach.RoughShiftUniformCost.Part012

/-! 用三元组零次和一次矩对所有被截断分支统一计价。 -/

namespace UniformCostResearch.RoughShift
open Finset Filter WangSieve Wang2 Wang2.Cut Dyadic2k.RI
open scoped Classical
noncomputable section

theorem injective_cost {α β : Type*} [Nonempty β] {S : Finset α} {T : Finset β}
    {f : α → ℝ} {g : β → ℝ} (back : β → α)
    (hg : ∀ j ∈ T, 0 ≤ g j)
    (h : ∀ i ∈ S, ∃ j ∈ T, back j = i ∧ f i ≤ g j) :
    (∑ i ∈ S, f i) ≤ ∑ j ∈ T, g j := by
  choose! u hu he using h
  calc
    _ ≤ ∑ i ∈ S, g (u i) := sum_le_sum fun i hi => (he i hi).2
    _ = ∑ j ∈ S.image u, g j := by
      symm
      apply sum_image
      intro i hi j hj hij
      exact (he i hi).1.symm.trans ((congrArg back hij).trans (he j hj).1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hu)
      (fun j hj _ => hg j hj)

def rateA := (4.009/floorShare)/(2*floorShare)
def rateB := 0.008/(2*floorShare)
def cutCharge : ℝ := 1228/1000000

def tripleFee (N : ℕ) (s : PrimeTriple) :=
  rateA*tripleTerm N 1 s + rateB*tripleTerm N 0 s

theorem rates_pos : 0 < rateA ∧ 0 < rateB := by norm_num [rateA,rateB,floorShare]

theorem total_charge : rateA * tripleBound 1 + rateB * tripleBound 0 ≤ cutCharge := by
  norm_num [rateA,rateB,tripleBound,totalRoom,prunedLevel,volSlack,floorShare,denom,cutCharge]

theorem fee_formula (N : ℕ) (s : PrimeTriple) :
    tripleFee N s = triWeight s * ((4.009*(triSlack N s/floorShare)+0.008)/(2*floorShare)) := by
  unfold tripleFee rateA rateB tripleTerm triWeight triSlack
  rw [pow_one,pow_zero]
  ring

theorem fee_props {N : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    {s : PrimeTriple} (hs : s ∈ primeTriples N P) :
    floorShare ≤ logShare N s.1 ∧ 0 ≤ triSlack N s ∧
      triSlack N s ≤ logShare N s.1/2 ∧ 0 ≤ triWeight s ∧ 0 ≤ tripleFee N s := by
  obtain ⟨hr,h⟩ := mem_sigma.mp hs
  obtain ⟨hq,hp⟩ := mem_sigma.mp h
  have hf := (mem_filter.mp hr).2.1
  have h₁ := (mem_filter.mp hq).2.1
  obtain ⟨h₂,h₃⟩ := (mem_filter.mp hp).2
  have hw : ∀ p ∈ P, 0 ≤ phiWeight p := fun p hp => (phiWeight_bounds (hP p hp).2).1
  have hW : 0 ≤ triWeight s := mul_nonneg (hw _ (mem_filter.mp hr).1)
    (mul_nonneg (hw _ (mem_filter.mp hq).1) (hw _ (mem_filter.mp hp).1))
  have hΔ : 0 ≤ triSlack N s := sub_nonneg.mpr h₃
  refine ⟨hf,hΔ,?_,hW,?_⟩
  · unfold triSlack topRoom prunedLevel
    unfold floorShare at hf
    linarith only [hf,h₁,h₂]
  rw [fee_formula]
  have := floorShare_pos
  positivity

theorem charge_le {N : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (h : VolumeLaw N) : (∑ s ∈ primeTriples N P, tripleFee N s) ≤ cutCharge := by
  unfold tripleFee
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (h.triple_bound hP 1) rates_pos.1.le)
    (mul_le_mul_of_nonneg_left (h.triple_bound hP 0) rates_pos.2.le)).trans total_charge

theorem pruned_charge (z : ℝ) (hz : z ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ {k : ℕ} {η : ℝ}, N ≤ 2^k → 100000 ≤ k → η ≤ 1/10^10 →
      let P := band η z N
      (∑ F ∈ P.powerset.filter (PrunedFirst k (prunedD N)),
        lost P (prunedD N) F) * densityLimit z ≤ rosserDensityProduct P * cutCharge := by
  filter_upwards [lost_price_tight,volume_law,eventually_gt_atTop 1]
    with N hprice hvol hN k η hu hk hη P
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have hP : ∀ p ∈ P, p.Prime ∧ 2 < p := fun _ h => band_gt h
  have hd := density_band_nonneg η z N
  let g (s : PrimeTriple) := rosserDensityProduct P * tripleFee N s
  rw [sum_mul]
  have hT : (∑ s ∈ primeTriples N P, g s) ≤ rosserDensityProduct P * cutCharge := by
    unfold g
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (charge_le hP hvol) hd
  apply le_trans _ hT
  apply injective_cost tripleSet (fun s hs => mul_nonneg hd (fee_props hP hs).2.2.2.2)
  intro F hF
  obtain ⟨hsub,hf⟩ := mem_filter.mp hF
  have hsub' := mem_powerset.mp hsub
  obtain ⟨s,hs,he,hr,hw,hΔ⟩ := first_triple hN' hu hk hP hsub' hf
  obtain ⟨ht,h₀,h₁,hW,_⟩ := fee_props hP hs
  refine ⟨s,hs,he,?_⟩
  have ht' : 0.01 ≤ logShare N s.1 := (show (0.01:ℝ) ≤ floorShare by norm_num [floorShare]).trans ht
  have h := hprice (θ := prunedLevel) hη hz
    (by norm_num [prunedLevel]) hsub' hf.nonempty
  change 0.01 ≤ logShare N (F.min' hf.nonempty) →
    0 ≤ prunedLevel - (∑ p ∈ F, logShare N p) - 2*logShare N (F.min' hf.nonempty) →
    prunedLevel - (∑ p ∈ F, logShare N p) - 2*logShare N (F.min' hf.nonempty) ≤
      logShare N (F.min' hf.nonempty)/2 →
    lost P (prunedD N) F * densityLimit z ≤ rosserDensityProduct P *
      ((∏ p ∈ F, 1 / ((p:ℝ)-1)) * ((4.009*((prunedLevel - (∑ p ∈ F, logShare N p) -
        2*logShare N (F.min' hf.nonempty))/logShare N (F.min' hf.nonempty))+0.008)/
        (2*logShare N (F.min' hf.nonempty)))) at h
  rw [hΔ,← hr,hw] at h
  refine (h ht' h₀ h₁).trans ?_
  rw [fee_formula]
  apply mul_le_mul_of_nonneg_left _ hd
  apply mul_le_mul_of_nonneg_left _ hW
  have hpos := floorShare_pos
  have hpos' := hpos.trans_le ht
  gcongr

end
end UniformCostResearch.RoughShift
