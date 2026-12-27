import Conjectures.Goldbach.RoughShiftUniformCost.Part001
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutPointwise
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutTail
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutMass

/-!
上筛在最小素数处分对。插入导致截断时，原集合恰含两个素因子。
由 Goldbach-Proofs 贡献者的 WeakChenLi2026S2SieveLower.CutPointwise 改写。
来源为研究台 f2c997a6 版本，原始筛层来自 logtrusoul 等贡献者。
按 Apache License 2.0 授权，见 tools/rough_shift/LICENSE-GOLDBACH.txt。
-/

open Finset Dyadic2k.RI
open scoped Classical
open private Dyadic2k.RI.upperRosserSetWeight_pair_nonneg
    Dyadic2k.RI.divisorSum_eq_gcd_of_support
    Dyadic2k.RI.sum_divisors_eq_sum_primeFactors_powerset
    Dyadic2k.RI.upperRosserWeight_prod_eq_setWeight
  from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers

namespace UniformCostResearch.RoughShift
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open Wang2 Wang2.Sort
open scoped Classical
noncomputable section


variable {D k q : ℕ} {s : Finset ℕ}

def keptSet (k D : ℕ) (s : Finset ℕ) : ℝ :=
  if tagOK k s then upperRosserSetWeight D s else 0

theorem tagOK_mono {t : Finset ℕ} (hst : s ⊆ t) (ht : tagOK k t) : tagOK k s :=
  (card_le_card (filter_subset_filter _ hst)).trans ht

theorem prune_at_two (hqs : q ∉ s) (hq : ∀ p ∈ s, q ≤ p)
    (hs : tagOK k s) (hf : ¬ tagOK k (insert q s)) : s.card = 2 := by
  have hbig : thirdTag < bin k q := by
    by_contra hh
    apply hf
    simpa only [tagOK,filter_insert,ite_eq_right hh] using hs
  have he : (s.filter fun p => thirdTag < bin k p) = s :=
    filter_eq_self.mpr fun p hp => hbig.trans_le (JointTenth.Sort.bin_mono k (hq p hp))
  rw [tagOK,he] at hs
  rw [tagOK,filter_insert,ite_eq_left hbig,he,card_insert_of_notMem hqs] at hf
  omega

theorem kept_pair_nonneg (k : ℕ) (hqs : q ∉ s) (hpr : q.Prime)
    (hqD : q < D) (hq : ∀ p ∈ s, q ≤ p) :
    0 ≤ keptSet k D s + keptSet k D (insert q s) := by
  unfold keptSet
  by_cases hi : tagOK k (insert q s)
  · rw [ite_eq_left hi,ite_eq_left (tagOK_mono (subset_insert _ _) hi)]
    exact Dyadic2k.RI.upperRosserSetWeight_pair_nonneg hqs hpr hqD hq
  rw [ite_eq_right hi,add_zero]
  split
  next hs =>
    have h := prune_at_two hqs hq hs hi
    unfold upperRosserSetWeight
    split <;> norm_num [h]
  exact le_rfl

private theorem kept_sum (k : ℕ) {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    0 ≤ ∑ s ∈ S.powerset, keptSet k D s := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := insert_erase hqS
  rw [← hST, sum_powerset_insert hqT, ← sum_add_distrib]
  apply Finset.sum_nonneg
  intro s hs
  have hsub : s ⊆ T := mem_powerset.mp hs
  apply kept_pair_nonneg k (fun h => hqT (hsub h)) (hprime q hqS) (hD q hqS)
  intro p hp
  exact min'_le S p (erase_subset q S (hsub hp))

theorem upper_prod_set {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hsub : s ⊆ P) (D : ℕ) :
    rosserArithmeticWeight P D true (s.prod id) = upperRosserSetWeight D s := by
  have hpf := Nat.primeFactors_prod hP
  have hsq : Squarefree (∏ p ∈ P, p) := by
    have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rwa [hpf] at h
  exact Dyadic2k.RI.upperRosserWeight_prod_eq_setWeight hsq (by rwa [hpf] : s ⊆ (∏ p ∈ P, p).primeFactors)

theorem pruned_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hsub : s ⊆ P)
    (k : ℕ) (D : ℕ) :
    prunedWeight k D P (s.prod id) = keptSet k D s := by
  have hpf : (s.prod id).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => hP p (hsub hp)
  rw [pruned_apply, hpf, upper_prod_set hP hsub, keptSet]

theorem pruned_divisor_sum (k : ℕ) (P : Finset ℕ) (D : ℕ)
    {m : ℕ} (hm : m ≠ 0) (hPr : ∀ p ∈ P, p.Prime) (hD : ∀ p ∈ P, p < D) (hD1 : 1 < D) :
    sieveSetIndicator P m ≤ divisorSum (prunedWeight k D P) m := by
  let W := ∏ p ∈ P, p
  have hW : 0 < W := prod_pos (fun p hp => (hPr p hp).pos)
  have hPf : W.primeFactors = P := Nat.primeFactors_prod hPr
  have hsq : Squarefree W := by
    have hs := Nat.squarefree_prod_primeFactors W
    rwa [hPf] at hs
  have hsupp (d : ℕ) (hd : d ∉ W.divisors) : prunedWeight k D P d = 0 := by
    by_contra hh
    apply pruned_ne hh
    change upperRosserWeight W D d = 0
    simp [upperRosserWeight, hd]
  rw [Dyadic2k.RI.divisorSum_eq_gcd_of_support _ hm hW.ne' hsupp]
  let n := m.gcd W
  have hnW : n ∣ W := Nat.gcd_dvd_right _ _
  have hsub : n.primeFactors ⊆ P := by
    rw [← hPf]
    exact Nat.primeFactors_mono hnW hW.ne'
  have hnsq := hsq.squarefree_of_dvd hnW
  change _ ≤ (∑ d ∈ n.divisors, prunedWeight k D P d)
  rw [Dyadic2k.RI.sum_divisors_eq_sum_primeFactors_powerset hnsq]
  have hsum : (∑ s ∈ n.primeFactors.powerset, prunedWeight k D P (s.prod id)) =
      ∑ s ∈ n.primeFactors.powerset, keptSet k D s :=
    sum_congr rfl fun s hs => pruned_prod hPr ((mem_powerset.mp hs).trans hsub) _ _
  rw [hsum]
  by_cases hn : n = 1
  · have hav : ∀ p ∈ P, ¬p ∣ m := by
      intro p hp hpm
      have hpW : p ∣ W := dvd_prod_of_mem _ hp
      exact (hPr p hp).not_dvd_one (hn ▸ (show p ∣ n from Nat.dvd_gcd hpm hpW))
    rw [hn, sieveSetIndicator, ite_eq_left hav]
    simp [keptSet, tagOK, upperRosserSetWeight, UpperRosserAdmissibleSet, hD1]
  have hne : n.primeFactors.Nonempty := by
    rw [nonempty_iff_ne_empty]
    exact fun h => (Nat.primeFactors_eq_empty.mp h).elim hnsq.ne_zero hn
  have hbad : ¬ ∀ p ∈ P, ¬p ∣ m := by
    obtain ⟨p,hp⟩ := hne
    exact fun h => h p (hsub hp) ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left m W))
  rw [sieveSetIndicator,ite_eq_right hbad]
  exact kept_sum k hne (fun p hp => hPr _ (hsub hp)) (fun p hp => hD _ (hsub hp))

end
end UniformCostResearch.RoughShift

/-!
按前三个大标签分解上筛权，被删去的尾部带负号并使用普通下筛。
由 Goldbach-Proofs 贡献者的 WeakChenLi2026S2SieveLower.CutTail 改写。
来源为研究台 f2c997a6 版本，原始筛层来自 logtrusoul 等贡献者。
按 Apache License 2.0 授权，见 tools/rough_shift/LICENSE-GOLDBACH.txt。
-/

namespace UniformCostResearch.RoughShift
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open Wang2 Wang2.Sort
open scoped Classical
noncomputable section

open Wang2.Cut
open private Wang2.Cut.Begins Wang2.Cut.nested Wang2.Cut.split_sum
  Wang2.Cut.expand_left Wang2.Cut.expand_right from Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutTail

variable {P F G s t : Finset ℕ} {D k p q : ℕ}

structure PrunedFirst (k D : ℕ) (F : Finset ℕ) : Prop where
  card : F.card = 3
  big : ∀ p ∈ F, thirdTag < bin k p
  small : F.prod id < D
  legal : UpperRosserAdmissibleSet D F

theorem PrunedFirst.nonempty (h : PrunedFirst k D F) : F.Nonempty :=
  card_pos.mp (by rw [h.card]; decide)

theorem PrunedFirst.bad (h : PrunedFirst k D F) : ¬tagOK k F := by
  rw [tagOK,filter_eq_self.mpr h.big,h.card]
  decide

theorem PrunedFirst.unique (ha : PrunedFirst k D F) (hb : PrunedFirst k D G)
    (hf : Wang2.Cut.Begins F s) (hg : Wang2.Cut.Begins G s) : F = G := by
  obtain ⟨p,_,rfl⟩ := hf
  obtain ⟨q,_,rfl⟩ := hg
  rcases le_total p q with h | h
  · symm
    exact eq_of_subset_of_card_le (fun _ hx => mem_filter.mpr
      ⟨(mem_filter.mp hx).1,h.trans (mem_filter.mp hx).2⟩)
      (by rw [ha.card,hb.card])
  exact eq_of_subset_of_card_le (fun _ hx => mem_filter.mpr
      ⟨(mem_filter.mp hx).1,h.trans (mem_filter.mp hx).2⟩)
    (by rw [ha.card,hb.card])

private theorem triple_head (hbad : ¬tagOK k s) :
    ∃ p ∈ s, (s.filter (p ≤ ·)).card = 3 ∧ thirdTag < bin k p := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hne : s.Nonempty := by
      by_contra! h
      exact hbad (by simp [h,tagOK])
    let p := s.min' hne
    have hp : p ∈ s := s.min'_mem hne
    have hmin (q) (hq : q ∈ s) : p ≤ q := min'_le _ _ hq
    have hsub : s.erase p ⊆ s := erase_subset _ _
    by_cases hs : tagOK k (s.erase p)
    · have hh : ¬tagOK k (insert p (s.erase p)) := by rwa [insert_erase hp]
      have hc := prune_at_two (notMem_erase _ _) (fun q hq => hmin q (hsub hq)) hs hh
      refine ⟨p,hp,?_,?_⟩
      · rw [filter_eq_self.mpr hmin]
        rw [card_erase_of_mem hp] at hc
        omega
      by_contra h
      apply hh
      simpa only [tagOK,filter_insert,ite_eq_right h] using hs
    obtain ⟨q,hq,h₃,hb⟩ := ih (s.erase p) (erase_ssubset hp) hs
    refine ⟨q,hsub hq,?_,hb⟩
    have hq' := lt_of_le_of_ne (hmin q (hsub hq)) (mem_erase.mp hq).1.symm
    have he : s.filter (q ≤ ·) = (s.erase p).filter (q ≤ ·) := by
      ext x
      rw [mem_filter,mem_filter,mem_erase]
      exact ⟨fun h => ⟨⟨(hq'.trans_le h.2).ne',h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    rwa [he]

private theorem pruned_first_exists (hpr : ∀ p ∈ s, p.Prime)
    (h : s.prod id < D) (hleg : UpperRosserAdmissibleSet D s)
    (hbad : ¬tagOK k s) : ∃ F, PrunedFirst k D F ∧ Wang2.Cut.Begins F s := by
  obtain ⟨p,hp,hc,hb⟩ := triple_head hbad
  refine ⟨s.filter (p ≤ ·),⟨hc,?_,?_,?_⟩,p,hp,rfl⟩
  · exact fun q hq => hb.trans_le (JointTenth.Sort.bin_mono k (mem_filter.mp hq).2)
  · exact lt_of_le_of_lt (prod_le_prod_of_subset_of_one_le (filter_subset _ s)
      (fun q hq _ => (hpr q hq).pos)) h
  · intro q hq he
    obtain ⟨hq,hpq⟩ := mem_filter.mp hq
    rw [Wang2.Cut.nested s hpq] at he ⊢
    exact hleg q hq he

private theorem pruned_diff (hss : s ⊆ P) (hp : ∀ p ∈ P, p.Prime) (D : ℕ)
    (k : ℕ) (g : Finset ℕ → ℝ) :
    (upperRosserSetWeight D s - keptSet k D s) * g s =
      ∑ F ∈ P.powerset.filter (PrunedFirst k D),
        if Wang2.Cut.Begins F s then upperRosserSetWeight D s * g s else 0 := by
  by_cases ha : tagOK k s
  · rw [keptSet, ite_eq_left ha, sub_self, zero_mul]
    symm
    apply sum_eq_zero
    intro F hF
    apply ite_eq_right
    rintro ⟨p,hp,rfl⟩
    have hf := (mem_filter.mp hF).2
    exact hf.bad (tagOK_mono (filter_subset _ _) ha)
  rw [keptSet, ite_eq_right ha, sub_zero]
  by_cases hleg : s.prod id < D ∧ UpperRosserAdmissibleSet D s
  · obtain ⟨F,hF,hb⟩ := pruned_first_exists (fun p h => hp p (hss h)) hleg.1 hleg.2 ha
    have hf : F ⊆ P := by
      obtain ⟨p,_,rfl⟩ := hb
      exact (filter_subset _ s).trans hss
    rw [sum_eq_single_of_mem F (mem_filter.mpr ⟨mem_powerset.mpr hf,hF⟩)]
    · rw [ite_eq_left hb]
    · intro G hG hne
      exact ite_eq_right (fun hg => hne (PrunedFirst.unique (mem_filter.mp hG).2 hF hg hb))
  have hz : upperRosserSetWeight D s = 0 := by
    rw [upperRosserSetWeight, ite_eq_right hleg]
  simp [hz]

theorem pruned_sum_diff (k : ℕ) (P : Finset ℕ) (D : ℕ) (hp : ∀ p ∈ P, p.Prime)
    (g : Finset ℕ → ℝ) :
    (∑ s ∈ P.powerset, (upperRosserSetWeight D s - keptSet k D s) * g s) =
      ∑ F ∈ P.powerset.filter (PrunedFirst k D), ∑ t ∈ (remain P F).powerset,
        upperRosserSetWeight D (F ∪ t) * g (F ∪ t) := by
  rw [sum_congr rfl (fun s hs => pruned_diff (mem_powerset.mp hs) hp D k g),sum_comm]
  refine sum_congr rfl fun F hf => ?_
  obtain ⟨hF,hf⟩ := mem_filter.mp hf
  exact Wang2.Cut.split_sum (mem_powerset.mp hF) hf.nonempty (fun s => upperRosserSetWeight D s * g s)


theorem PrunedFirst.rest_bound (hf : PrunedFirst k D F) (hF : ∀ p ∈ F, p.Prime) (a : ℕ) :
    a < restLevel D F ↔ (F.prod id) * a < D := by
  have hpos : 0 < F.prod id := prod_pos (fun p hp => (hF p hp).pos)
  have hD : 0 < D := hpos.trans hf.small
  change a < (D - 1) / (F.prod id) + 1 ↔ _
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hpos, Nat.le_sub_one_iff_lt hD, mul_comm]

private theorem pruned_tail_test (hf : PrunedFirst k D F) (hF : ∀ p ∈ F, p.Prime)
    (ht : t ⊆ remain P F) (hp : p ∈ t) :
    (¬Even ((F ∪ t).filter (p ≤ ·)).card →
      ((F ∪ t).filter (p ≤ ·)).prod id * p ^ 2 < D) ↔
      (Even (t.filter (p ≤ ·)).card →
        (t.filter (p ≤ ·)).prod id * p ^ 2 < restLevel D F) := by
  have hdis := remain_disjoint ((filter_subset (p ≤ ·) t).trans ht)
  simp only [Wang2.Cut.expand_right ht hp,card_union_of_disjoint hdis,Nat.even_add,hf.card,show ¬Even 3 from by decide,false_iff,not_not,
    prod_union hdis,mul_assoc,hf.rest_bound hF]

theorem PrunedFirst.tail_legal (hf : PrunedFirst k D F) (hF : ∀ p ∈ F, p.Prime)
    (ht : t ⊆ remain P F) :
    UpperRosserAdmissibleSet D (F ∪ t) ↔ LowerRosserAdmissibleSet (restLevel D F) t := by
  constructor
  · intro h p hp
    exact (pruned_tail_test hf hF ht hp).mp (h p (mem_union_right _ hp))
  · intro h p hp
    rcases mem_union.mp hp with hp | hp
    · rw [Wang2.Cut.expand_left ht hp]
      exact hf.legal _ hp
    · exact (pruned_tail_test hf hF ht hp).mpr (h _ hp)

theorem PrunedFirst.tail_weight (hf : PrunedFirst k D F) (hF : ∀ p ∈ F, p.Prime)
    (ht : t ⊆ remain P F) :
    upperRosserSetWeight D (F ∪ t) = -lowerRosserSetWeight (restLevel D F) t := by
  have hd := remain_disjoint ht
  simp only [upperRosserSetWeight,lowerRosserSetWeight,prod_union hd,
    card_union_of_disjoint hd,Nat.even_add,hf.card,hf.tail_legal hF ht,hf.rest_bound hF]
  split
  · by_cases he : Even t.card <;> norm_num [he]
  · simp

end
end UniformCostResearch.RoughShift

/-!
上筛的截断损失等于所有首个三元组的下筛密度之和。
由 Goldbach-Proofs 贡献者的 WeakChenLi2026S2SieveLower.CutMass 改写。
来源为研究台 f2c997a6 版本，原始筛层来自 logtrusoul 等贡献者。
按 Apache License 2.0 授权，见 tools/rough_shift/LICENSE-GOLDBACH.txt。
-/

namespace UniformCostResearch.RoughShift
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open Wang2 Wang2.Sort
open scoped Classical
noncomputable section

open Wang2.Cut
open private Wang2.Cut.set_sum from Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutMass

theorem upper_mass (P : Finset ℕ) (D : ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Odd p) :
    oddTotientMass D (rosserArithmeticWeight P D true) =
      ∑ s ∈ P.powerset, upperRosserSetWeight D s * ∏ p ∈ s, 1 / ((p : ℝ) - 1) := by
  have hpr : ∀ p ∈ P, p.Prime := fun p h => (hP p h).1
  have hf (n : ℕ) (hn : rosserArithmeticWeight P D true n ≠ 0) :=
    rosserArithmeticWeight_support P D true hP hn
  rw [Wang2.Cut.set_sum P D _ hpr (fun n hn => ⟨(hf n hn).1,(hf n hn).2.1,(hf n hn).2.2.1⟩)]
  refine sum_congr rfl fun s hs => ?_
  rw [upper_prod_set hpr (mem_powerset.mp hs)]

theorem kept_mass (k : ℕ) (P : Finset ℕ) (D : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) :
    oddTotientMass D (prunedWeight k D P) =
      ∑ s ∈ P.powerset, keptSet k D s * ∏ p ∈ s, 1 / ((p : ℝ) - 1) := by
  have hpr : ∀ p ∈ P, p.Prime := fun p h => (hP p h).1
  have hf (n : ℕ) (hn : prunedWeight k D P n ≠ 0) := rosserArithmeticWeight_support P D true hP (pruned_ne hn)
  rw [Wang2.Cut.set_sum P D _ hpr (fun n hn => ⟨(hf n hn).1,(hf n hn).2.1,(hf n hn).2.2.1⟩)]
  refine sum_congr rfl fun s hs => ?_
  rw [pruned_prod hpr (mem_powerset.mp hs)]

theorem pruned_mass_eq (k : ℕ) (P : Finset ℕ) (D : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) :
    oddTotientMass D (prunedWeight k D P) =
      oddTotientMass D (rosserArithmeticWeight P D true) +
        ∑ F ∈ P.powerset.filter (PrunedFirst k D), lost P D F := by
  rw [show ∀ a b c : ℝ, a = b+c ↔ b-a = -c by intros; constructor <;> intro h <;> linarith,
    upper_mass P D hP, kept_mass k P D hP, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [pruned_sum_diff k P D (fun p hp => (hP p hp).1),← sum_neg_distrib]
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨hs,hf⟩ := mem_filter.mp hF
  have hpf : ∀ p ∈ F, p.Prime := fun p h => (hP p (mem_powerset.mp hs h)).1
  have hr : ∀ p ∈ remain P F, p.Prime ∧ Odd p := fun p h => hP p (mem_filter.mp h).1
  rw [lost, ordinary_mass _ _ hr, mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hsub := mem_powerset.mp ht
  rw [hf.tail_weight hpf hsub, prod_union (remain_disjoint hsub),neg_mul,mul_left_comm]


end
end UniformCostResearch.RoughShift
