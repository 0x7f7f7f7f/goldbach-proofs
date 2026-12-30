import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.ArcDiscrepancy
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26

open Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.ArcDiscrepancy
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25

/-!
# Section 15.9 eq (Q26): Cut-Segment Geometry and Without-Replacement Concentration

1. Box-injection miss probability `boxInj_miss_prob_le` and arc miss bound `boxInj_arc_miss_prob_le`.
2. Cut-segment decomposition `outLen`, `segPerm`, `inLen`, `inArc`, `segWeight`, `cutMass`, `maxUncut`.
3. Q26 expectations: `E[∑ w_j^2] ≤ C/k`, `E[maxUncut] ≤ C/√k`, `E|W - eta_L| ≤ C/√k + C Φ(⌊V^{1/4}⌋)`.
-/

section BoxInjMissBounds

/-- Falling factorial ratio bound: `(M - a).descFactorial k / M.descFactorial k ≤ exp(-k * a / M)`. -/
lemma descFactorial_ratio_le_exp {M a k : ℕ} (hM : 1 ≤ M) (haM : a ≤ M) (hkM : k ≤ M) :
    ((M - a).descFactorial k : ℝ) / (M.descFactorial k : ℝ) ≤
      Real.exp (-((k : ℝ) * (a : ℝ) / (M : ℝ))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hratio : ((M - a).descFactorial k : ℝ) / (M.descFactorial k : ℝ) ≤
      (1 - (a : ℝ) / (M : ℝ)) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkM' : k ≤ M := Nat.le_of_succ_le hkM
      have ih' := ih hkM'
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
          mul_div_mul_comm, pow_succ']
      have hden_pos : (0 : ℝ) < ((M - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1a : 0 ≤ 1 - (a : ℝ) / (M : ℝ) := by
        rw [sub_nonneg, div_le_one hMpos]; exact_mod_cast haM
      have hstep : ((M - a - k : ℕ) : ℝ) / ((M - k : ℕ) : ℝ) ≤ 1 - (a : ℝ) / (M : ℝ) := by
        by_cases hle : a + k ≤ M
        · have hsub1 : ((M - a - k : ℕ) : ℝ) = (M : ℝ) - (a : ℝ) - (k : ℝ) := by
            have h1 : M - a - k = M - (a + k) := Nat.sub_sub M a k
            rw [h1, Nat.cast_sub hle, Nat.cast_add]; ring
          have hsub2 : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hkM'
          rw [hsub1, hsub2, div_le_iff₀ (by linarith : 0 < (M : ℝ) - (k : ℝ))]
          have h1 : (1 - (a : ℝ) / (M : ℝ)) * ((M : ℝ) - (k : ℝ)) =
              (M : ℝ) - (a : ℝ) - (k : ℝ) + (a : ℝ) * (k : ℝ) / (M : ℝ) := by
            field_simp [hMpos.ne']; ring
          rw [h1]; have : 0 ≤ (a : ℝ) * (k : ℝ) / (M : ℝ) := by positivity
          linarith
        · have hz : M - a - k = 0 := by omega
          rw [hz, Nat.cast_zero, zero_div]; exact h1a
      exact mul_le_mul hstep ih' (by positivity) h1a
  refine hratio.trans ?_
  have h1a_nn : 0 ≤ 1 - (a : ℝ) / (M : ℝ) := by
    rw [sub_nonneg, div_le_one hMpos]; exact_mod_cast haM
  calc (1 - (a : ℝ) / (M : ℝ)) ^ k
      ≤ (Real.exp (-((a : ℝ) / (M : ℝ)))) ^ k :=
        pow_le_pow_left₀ h1a_nn (by
          have := Real.add_one_le_exp (-((a : ℝ) / (M : ℝ))); linarith) k
    _ = Real.exp ((k : ℝ) * (-((a : ℝ) / (M : ℝ)))) := (Real.exp_nat_mul _ k).symm
    _ = Real.exp (-((k : ℝ) * (a : ℝ) / (M : ℝ))) := by congr 1; ring

/-- Probability that a uniform `t : BoxInj d l r k` completely avoids `A : Finset (X d l)`
is at most `exp(-k * |(A ∩ box 0 r)| / r^d)`. -/
theorem boxInj_miss_prob_le {d l r k : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ l + 3) (hkr : k ≤ r ^ d)
    (A : Finset (X d l)) :
    boxInjAvg d l r k (fun t => if ∀ i : Fin k, (t i).1 ∉ A then (1 : ℝ) else 0) ≤
      Real.exp (-((k : ℝ) * (((A ∩ box d l 0 r).card : ℝ) / ((r ^ d : ℕ) : ℝ)))) := by
  classical
  have hBI_pos : (0 : ℝ) < (Fintype.card (BoxInj d l r k) : ℝ) := Nat.cast_pos.mpr (card_boxInj_pos hr hkr)
  have hbox_card : (box d l 0 r).card = r ^ d := card_box d l 0 r hr
  have hM1 : 1 ≤ r ^ d := Nat.one_le_pow d r hr1
  let GoodSub := { x : { y : X d l // y ∈ box d l 0 r } // x.1 ∉ A }
  have hGood_card : Fintype.card GoodSub = r ^ d - (A ∩ box d l 0 r).card := by
    have h1 : Fintype.card GoodSub =
        ((box d l 0 r).filter (fun y => y ∉ A)).card := by
      let e : GoodSub ≃ { y : X d l // y ∈ (box d l 0 r).filter (fun y => y ∉ A) } :=
        { toFun := fun x => ⟨x.1.1, mem_filter.mpr ⟨x.1.2, x.2⟩⟩
          invFun := fun y => ⟨⟨y.1, (mem_filter.mp y.2).1⟩, (mem_filter.mp y.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_coe]
    have h2 : ((box d l 0 r).filter (fun y => y ∉ A)).card + (A ∩ box d l 0 r).card = (box d l 0 r).card := by
      rw [← card_union_of_disjoint (by
        rw [disjoint_left]; intro y hy1 hy2
        exact (mem_filter.mp hy1).2 (mem_inter.mp hy2).1)]
      congr 1; ext y; simp only [mem_union, mem_filter, mem_inter]
      constructor
      · rintro (⟨hb, _⟩ | ⟨_, hb⟩) <;> exact hb
      · intro hb; by_cases hA : y ∈ A
        · exact Or.inr ⟨hA, hb⟩
        · exact Or.inl ⟨hb, hA⟩
    rw [h1, ← hbox_card]; omega
  have hfilt_card : (univ.filter (fun t : BoxInj d l r k => ∀ i : Fin k, (t i).1 ∉ A)).card =
      (r ^ d - (A ∩ box d l 0 r).card).descFactorial k := by
    let e : { t : BoxInj d l r k // ∀ i : Fin k, (t i).1 ∉ A } ≃ (Fin k ↪ GoodSub) :=
      { toFun := fun t => ⟨fun i => ⟨t.1 i, t.2 i⟩, fun _ _ h => t.1.injective (congrArg Subtype.val h)⟩
        invFun := fun f => ⟨⟨fun i => (f i).1, fun _ _ h => f.injective (Subtype.ext h)⟩, fun i => (f i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard_sub : (univ.filter (fun t : BoxInj d l r k => ∀ i : Fin k, (t i).1 ∉ A)).card =
        Fintype.card { t : BoxInj d l r k // ∀ i : Fin k, (t i).1 ∉ A } := by
      rw [Fintype.card_subtype]
    rw [hcard_sub, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, hGood_card]
  have hcard_all : Fintype.card (BoxInj d l r k) = (r ^ d).descFactorial k := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, hbox_card, Fintype.card_fin]
  have havg_eq : boxInjAvg d l r k (fun t => if ∀ i : Fin k, (t i).1 ∉ A then (1 : ℝ) else 0) =
      (((r ^ d - (A ∩ box d l 0 r).card).descFactorial k : ℝ)) / (((r ^ d).descFactorial k : ℝ)) := by
    unfold boxInjAvg
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hfilt_card, hcard_all, one_div_mul_eq_div]
  rw [havg_eq]
  have haM : (A ∩ box d l 0 r).card ≤ r ^ d := by
    rw [← hbox_card]; exact card_le_card inter_subset_right
  have hle := descFactorial_ratio_le_exp hM1 haM hkr
  simpa [mul_div_assoc] using hle

/-- Arc miss probability in terms of `arcDiscrep d l r z σ`. -/
theorem boxInj_arc_miss_prob_le {d l r k : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ l + 3) (hkr : k ≤ r ^ d)
    (σ : Equiv.Perm (X d l)) (z x : X d l) (n : ℕ) (hn : n ≤ len d l σ x) :
    boxInjAvg d l r k (fun t => if ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x n then (1 : ℝ) else 0) ≤
      Real.exp (-(k : ℝ) * max 0 ((n : ℝ) / (V d l : ℝ) - arcDiscrep d l r z σ)) := by
  classical
  let A : Finset (X d l) := (arc d l σ x n).image (fun y => y - z)
  have hiff : ∀ t : BoxInj d l r k,
      (∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x n) ↔ (∀ i : Fin k, (t i).1 ∉ A) := by
    intro t; constructor
    · intro h i hmem
      rcases mem_image.mp hmem with ⟨y, hy, heq⟩
      exact h i (by unfold shiftedCut; rw [← heq, sub_add_cancel]; exact hy)
    · intro h i hmem
      exact h i (mem_image.mpr ⟨(t i).1 + z, hmem, add_sub_cancel_right _ _⟩)
  have heq_avg : boxInjAvg d l r k (fun t => if ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x n then (1 : ℝ) else 0) =
      boxInjAvg d l r k (fun t => if ∀ i : Fin k, (t i).1 ∉ A then (1 : ℝ) else 0) := by
    unfold boxInjAvg; congr 1; apply sum_congr rfl; intro t _; dsimp only
    by_cases h : ∀ i : Fin k, (t i).1 ∉ A
    · rw [if_pos ((hiff t).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((hiff t).mp h')), if_neg h]
  rw [heq_avg]
  have hcard_inter : (A ∩ box d l 0 r).card = (arc d l σ x n ∩ box d l z r).card := by
    refine Finset.card_bij (fun y _ => y + z) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
    · intro y hy
      rcases mem_inter.mp hy with ⟨hyA, hyB⟩
      rcases mem_image.mp hyA with ⟨w, hw, rfl⟩
      rw [sub_add_cancel]
      refine mem_inter.mpr ⟨hw, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      have h1 := (mem_filter.mp hyB).2 j
      simpa using h1
    · intro w hw
      rcases mem_inter.mp hw with ⟨hwA, hwB⟩
      refine ⟨w - z, mem_inter.mpr ⟨mem_image.mpr ⟨w, hwA, rfl⟩, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩,
        sub_add_cancel w z⟩
      have h1 := (mem_filter.mp hwB).2 j
      simpa using h1
  have hdisc : |(((arc d l σ x n ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d) - (n : ℝ) / (V d l : ℝ)| ≤
      arcDiscrep d l r z σ := by
    unfold arcDiscrep
    have hbdd : BddAbove {t : ℝ | ∃ x : X d l, ∃ n : ℕ, n ≤ len d l σ x ∧
        t = |(((arc d l σ x n ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d) - (n : ℝ) / V d l|} :=
      ⟨1, fun t ht => (arcDiscrep_set_bddAbove d l r z σ hr1 hr t ht).2⟩
    exact le_csSup hbdd ⟨x, n, hn, rfl⟩
  have hfrac_ge : max 0 ((n : ℝ) / (V d l : ℝ) - arcDiscrep d l r z σ) ≤
      ((A ∩ box d l 0 r).card : ℝ) / ((r ^ d : ℕ) : ℝ) := by
    rw [hcard_inter, show ((r ^ d : ℕ) : ℝ) = (r : ℝ) ^ d by push_cast; rfl]
    apply max_le (by positivity)
    have hlow := (abs_le.mp hdisc).1
    linarith
  have hmiss := boxInj_miss_prob_le hr1 hr hkr A
  refine hmiss.trans (Real.exp_le_exp.mpr ?_)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- Averaging over uniform `z : X d l` and `t : BoxInj d l r k`, any single vertex `v` is hit
by `shiftedCut t z` with exact probability `k / V`. -/
lemma avg_z_boxInj_hit_prob {d l r k : ℕ} (hr : r ≤ l + 3) (hkr : k ≤ r ^ d) (v : X d l) :
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t => if ∃ i : Fin k, shiftedCut t z i = v then (1 : ℝ) else 0) =
      (k : ℝ) / (V d l : ℝ) := by
  classical
  have hBI_pos : (0 : ℝ) < (Fintype.card (BoxInj d l r k) : ℝ) := Nat.cast_pos.mpr (card_boxInj_pos hr hkr)
  have hper_t : ∀ t : BoxInj d l r k,
      (∑ z : X d l, if ∃ i : Fin k, shiftedCut t z i = v then (1 : ℝ) else 0) = (k : ℝ) := by
    intro t
    have hfilt : (univ.filter (fun z : X d l => ∃ i : Fin k, shiftedCut t z i = v)) =
        (univ : Finset (Fin k)).image (fun i => v - (t i).1) := by
      apply Finset.ext; intro z
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, shiftedCut]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi, add_sub_cancel_left]⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, by simp⟩
    rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul, mul_one]
    have hinj : Function.Injective (fun i : Fin k => v - (t i).1) := fun i j h => by
      have : (t i).1 = (t j).1 := sub_right_inj.mp h
      exact t.injective (Subtype.ext this)
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  unfold boxInjAvg
  rw [← mul_sum, sum_comm]
  simp_rw [hper_t, sum_const, card_univ, nsmul_eq_mul]
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  field_simp [hBI_pos.ne', hV_pos.ne']

end BoxInjMissBounds

/-! ## Section 2: Cut-Segment Geometry (`outLen`, `segPerm`, `inLen`, `inArc`, `segWeight`) -/

section CutSegmentGeometry

/-- Outgoing segment length from cutpoint `T i` to the next cutpoint along `σ`. -/
def outLen (d l : ℕ) {k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (i : Fin k) : ℕ :=
  ((List.range (V d l + 1)).filter (fun m => decide (0 < m ∧ ∃ j : Fin k, (σ : X d l → X d l)^[m] (T i) = T j))).headD 0

lemma outLen_spec {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (i : Fin k) :
    1 ≤ outLen d l σ T i ∧
    outLen d l σ T i ≤ len d l σ (T i) ∧
    (∃ j : Fin k, (σ : X d l → X d l)^[outLen d l σ T i] (T i) = T j) ∧
    (∀ m, 0 < m → m < outLen d l σ T i → ∀ j : Fin k, (σ : X d l → X d l)^[m] (T i) ≠ T j) := by
  let p : ℕ → Bool := fun m => decide (0 < m ∧ ∃ j : Fin k, (σ : X d l → X d l)^[m] (T i) = T j)
  set L := (List.range (V d l + 1)).filter p
  have hlen_mem : len d l σ (T i) ∈ L := by
    obtain ⟨hp, hle, hhit, _⟩ := len_spec d l σ (T i)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hp, i, hhit⟩⟩
  have hne : L ≠ [] := fun h => by rw [h] at hlen_mem; exact List.not_mem_nil hlen_mem
  cases hL : L with
  | nil => exact (hne hL).elim
  | cons a rest =>
    have ha_eq : outLen d l σ T i = a := by unfold outLen; change L.headD 0 = a; rw [hL]; rfl
    rw [ha_eq]
    have ha_mem : a ∈ L := by rw [hL]; exact List.mem_cons_self
    have ha_p : 0 < a ∧ ∃ j : Fin k, (σ : X d l → X d l)^[a] (T i) = T j :=
      of_decide_eq_true (List.mem_filter.mp ha_mem).2
    have hsorted : L.Pairwise (· < ·) := (List.pairwise_lt_range).filter p
    rw [hL] at hsorted
    have ha_min : ∀ m ∈ L, a ≤ m := by
      intro m hm; rw [hL] at hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 m hm')
    refine ⟨ha_p.1, ha_min _ hlen_mem, ha_p.2, fun m hm0 hma j hj => ?_⟩
    have hm_le_V : m < V d l + 1 := by
      have ha_lt : a < V d l + 1 := List.mem_range.mp (List.mem_filter.mp ha_mem).1; omega
    have hm_mem : m ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hm_le_V, decide_eq_true ⟨hm0, j, hj⟩⟩
    have := ha_min m hm_mem; omega

/-- Induced successor permutation on the `k` cutpoints along `σ`. -/
noncomputable def segPerm {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective
    (fun i => Classical.choose (outLen_spec σ T i).2.2.1)
    ((Finite.injective_iff_bijective).mp fun i₁ i₂ heq => by
      have h1 := Classical.choose_spec (outLen_spec σ T i₁).2.2.1
      have h2 := Classical.choose_spec (outLen_spec σ T i₂).2.2.1
      rw [heq] at h1
      have hcomb : (σ : X d l → X d l)^[outLen d l σ T i₁] (T i₁) =
          (σ : X d l → X d l)^[outLen d l σ T i₂] (T i₂) := h1.trans h2.symm
      have hlen_eq : outLen d l σ T i₁ = outLen d l σ T i₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : (σ : X d l → X d l)^[outLen d l σ T i₂ - outLen d l σ T i₁] (T i₂) = T i₁ := by
            have hd' : outLen d l σ T i₂ = outLen d l σ T i₁ + (outLen d l σ T i₂ - outLen d l σ T i₁) := by omega
            rw [hd', Function.iterate_add_apply] at hcomb
            exact (σ.injective.iterate (outLen d l σ T i₁) hcomb).symm
          exact (outLen_spec σ T i₂).2.2.2 _ (by omega) (by have := (outLen_spec σ T i₁).1; omega) i₁ hsub
        · have hsub : (σ : X d l → X d l)^[outLen d l σ T i₁ - outLen d l σ T i₂] (T i₁) = T i₂ := by
            have hd' : outLen d l σ T i₁ = outLen d l σ T i₂ + (outLen d l σ T i₁ - outLen d l σ T i₂) := by omega
            rw [hd', Function.iterate_add_apply] at hcomb
            exact σ.injective.iterate (outLen d l σ T i₂) hcomb
          exact (outLen_spec σ T i₁).2.2.2 _ (by omega) (by have := (outLen_spec σ T i₂).1; omega) i₂ hsub
      rw [hlen_eq] at hcomb
      exact hT (σ.injective.iterate (outLen d l σ T i₂) hcomb))

lemma segPerm_spec {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) (i : Fin k) :
    (σ : X d l → X d l)^[outLen d l σ T i] (T i) = T (segPerm σ T hT i) :=
  Classical.choose_spec (outLen_spec σ T i).2.2.1

/-- Incoming arc length ending at `T j`. -/
noncomputable def inLen {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) (j : Fin k) : ℕ :=
  outLen d l σ T ((segPerm σ T hT)⁻¹ j)

/-- Incoming arc vertices `(T (segPerm⁻¹ j), ..., T j]` (left-open, right-closed). -/
noncomputable def inArc {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) (j : Fin k) : Finset (X d l) :=
  (Icc 1 (inLen σ T hT j)).image (fun m => (σ : X d l → X d l)^[m] (T ((segPerm σ T hT)⁻¹ j)))

lemma inLen_pos {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (j : Fin k) : 1 ≤ inLen σ T hT j :=
  (outLen_spec σ T _).1

lemma inLen_le_len {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (j : Fin k) : inLen σ T hT j ≤ len d l σ (T ((segPerm σ T hT)⁻¹ j)) :=
  (outLen_spec σ T _).2.1

lemma iterate_inLen_eq {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (j : Fin k) :
    (σ : X d l → X d l)^[inLen σ T hT j] (T ((segPerm σ T hT)⁻¹ j)) = T j := by
  unfold inLen
  rw [segPerm_spec σ T hT]
  exact congrArg T (Equiv.apply_symm_apply (segPerm σ T hT) j)

lemma card_inArc {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (j : Fin k) : (inArc σ T hT j).card = inLen σ T hT j := by
  unfold inArc
  have hinj : Set.InjOn (fun m => (σ : X d l → X d l)^[m] (T ((segPerm σ T hT)⁻¹ j)))
      ((Icc 1 (inLen σ T hT j) : Finset ℕ) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp only at heq
    have h1 := mem_Icc.mp (Finset.mem_coe.mp hm₁)
    have h2 := mem_Icc.mp (Finset.mem_coe.mp hm₂)
    have hle := inLen_le_len σ T hT j
    obtain ⟨_, _, _, hmin⟩ := len_spec d l σ (T ((segPerm σ T hT)⁻¹ j))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : (σ : X d l → X d l)^[m₂ - m₁] (T ((segPerm σ T hT)⁻¹ j)) = T ((segPerm σ T hT)⁻¹ j) := by
        have hd' : m₂ = m₁ + (m₂ - m₁) := by omega
        rw [hd', Function.iterate_add_apply] at heq
        exact (σ.injective.iterate m₁ heq).symm
      exact hmin (m₂ - m₁) (by omega) (by omega) hsub
    · have hsub : (σ : X d l → X d l)^[m₁ - m₂] (T ((segPerm σ T hT)⁻¹ j)) = T ((segPerm σ T hT)⁻¹ j) := by
        have hd' : m₁ = m₂ + (m₁ - m₂) := by omega
        rw [hd', Function.iterate_add_apply] at heq
        exact σ.injective.iterate m₂ heq
      exact hmin (m₁ - m₂) (by omega) (by omega) hsub
  rw [card_image_of_injOn hinj, Nat.card_Icc]; have := inLen_pos σ T hT j; omega

lemma inArc_disjoint {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) :
    Disjoint (inArc σ T hT j₁) (inArc σ T hT j₂) := by
  rw [Finset.disjoint_left]; intro v hv1 hv2
  rcases mem_image.mp hv1 with ⟨m₁, hm₁, rfl⟩
  rcases mem_image.mp hv2 with ⟨m₂, hm₂, heq⟩
  have h1 := mem_Icc.mp hm₁
  have h2 := mem_Icc.mp hm₂
  set i₁ := (segPerm σ T hT)⁻¹ j₁
  set i₂ := (segPerm σ T hT)⁻¹ j₂
  set L₁ := inLen σ T hT j₁
  set L₂ := inLen σ T hT j₂
  by_cases hle : L₁ - m₁ ≤ L₂ - m₂
  · have happ := congrArg (fun x => (σ : X d l → X d l)^[L₁ - m₁] x) heq
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show L₁ - m₁ + m₁ = L₁ by omega, iterate_inLen_eq] at happ
    by_cases hlt : L₁ - m₁ + m₂ < L₂
    · exact (outLen_spec σ T i₂).2.2.2 (L₁ - m₁ + m₂) (by omega) hlt j₁ happ
    · have heqL : L₁ - m₁ + m₂ = L₂ := by omega
      rw [heqL, iterate_inLen_eq] at happ
      exact hne (hT happ.symm)
  · have happ := congrArg (fun x => (σ : X d l → X d l)^[L₂ - m₂] x) heq.symm
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show L₂ - m₂ + m₂ = L₂ by omega, iterate_inLen_eq] at happ
    have hlt : L₂ - m₂ + m₁ < L₁ := by omega
    exact (outLen_spec σ T i₁).2.2.2 (L₂ - m₂ + m₁) (by omega) hlt j₂ happ

/-- Normalized segment weight `w_j = inLen j / V`. -/
noncomputable def segWeight {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) (j : Fin k) : ℝ :=
  (inLen σ T hT j : ℝ) / (V d l : ℝ)

/-- Total cut mass `W = ∑ j, w_j`. -/
noncomputable def cutMass {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) : ℝ :=
  ∑ j : Fin k, segWeight σ T hT j

open Classical in
/-- Maximum normalized length among all uncut cycles of `σ`. -/
noncomputable def maxUncut {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) : ℝ :=
  (((univ.filter (fun v : X d l => ∀ j : Fin k, T j ∉ cycleFinset σ v)).sup (fun v => len d l σ v) : ℕ) : ℝ) /
    (V d l : ℝ)

/-- The disjoint union of all `inArc j` equals the set of all vertices on cut cycles of `σ`. -/
lemma biUnion_inArc_eq {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) :
    (univ : Finset (Fin k)).biUnion (inArc σ T hT) =
      univ.filter (fun v : X d l => ∃ j : Fin k, T j ∈ cycleFinset σ v) := by
  classical
  ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨j, hv⟩
    rcases mem_image.mp hv with ⟨m, hm, rfl⟩
    have h1 := mem_Icc.mp hm
    refine ⟨j, ?_⟩
    have hreach : (σ : X d l → X d l)^[inLen σ T hT j - m]
        ((σ : X d l → X d l)^[m] (T ((segPerm σ T hT)⁻¹ j))) = T j := by
      rw [← Function.iterate_add_apply, show inLen σ T hT j - m + m = inLen σ T hT j by omega,
          iterate_inLen_eq]
    rw [mem_cycleFinset_iff_exists_iterate]
    exact ⟨inLen σ T hT j - m, hreach⟩
  · rintro ⟨j₀, hj₀⟩
    -- Find the smallest `r ≥ 0` such that `σ^[r] v ∈ Set.range T`:
    have hex_r : ∃ r : ℕ, ∃ j : Fin k, (σ : X d l → X d l)^[r] v = T j := by
      unfold cycleFinset at hj₀
      rcases mem_image.mp hj₀ with ⟨r, _, hr⟩
      exact ⟨r, j₀, hr⟩
    set r := Nat.find hex_r
    obtain ⟨j, hj⟩ := Nat.find_spec hex_r
    have hr_min : ∀ r' < r, ∀ j' : Fin k, (σ : X d l → X d l)^[r'] v ≠ T j' :=
      fun r' hr' j' heq => Nat.find_min hex_r hr' ⟨j', heq⟩
    have hr_lt : r < inLen σ T hT j := by
      by_contra hge; push Not at hge
      set L := inLen σ T hT j
      set i := (segPerm σ T hT)⁻¹ j
      have h1 : (σ : X d l → X d l)^[L] ((σ : X d l → X d l)^[r - L] v) = (σ : X d l → X d l)^[L] (T i) := by
        rw [← Function.iterate_add_apply, show L + (r - L) = r by omega, hj, iterate_inLen_eq]
      have h2 : (σ : X d l → X d l)^[r - L] v = T i := σ.injective.iterate L h1
      have hLpos := inLen_pos σ T hT j
      exact hr_min (r - L) (by omega) i h2
    refine ⟨j, mem_image.mpr ⟨inLen σ T hT j - r, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    have happ : (σ : X d l → X d l)^[r] ((σ : X d l → X d l)^[inLen σ T hT j - r] (T ((segPerm σ T hT)⁻¹ j))) =
        (σ : X d l → X d l)^[r] v := by
      rw [← Function.iterate_add_apply, show r + (inLen σ T hT j - r) = inLen σ T hT j by omega,
          iterate_inLen_eq, hj]
    exact σ.injective.iterate r happ

end CutSegmentGeometry

/-! ## Section 3: Q26 Expectations (`E[∑ w_j^2]`, `E[maxUncut]`, `E|W - eta_L|`) -/

section Q26Expectations

/-- Forward distance `D_v ∈ [1, len σ v]` to the first cutpoint along `σ`. -/
def hitDist {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (v : X d l) : ℕ :=
  ((List.range (len d l σ v)).filter (fun r => decide (∃ j : Fin k, (σ : X d l → X d l)^[r] v = T j))).headD
    (len d l σ v - 1) + 1

lemma hitDist_le_len {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (v : X d l) :
    hitDist σ T v ≤ len d l σ v := by
  unfold hitDist
  set L := (List.range (len d l σ v)).filter (fun r => decide (∃ j : Fin k, (σ : X d l → X d l)^[r] v = T j))
  cases hL : L with
  | nil => have := len_pos d l σ v; simp; omega
  | cons a rest =>
    have ha : a ∈ List.range (len d l σ v) := (List.mem_filter.mp (hL ▸ List.mem_cons_self)).1
    have hlt := List.mem_range.mp ha
    simp; omega

/-- Pointwise quadratic-weight bound `∑ j, w_j^2 ≤ (2 / V^2) * ∑ v, D_v`. -/
lemma sum_segWeight_sq_le_hitDist {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) :
    ∑ j : Fin k, (segWeight σ T hT j) ^ 2 ≤
      (2 / (V d l : ℝ) ^ 2) * ∑ v : X d l, (hitDist σ T v : ℝ) := by
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  -- On each `inArc j`, for `v = σ^[m] (T (segPerm⁻¹ j))` (`1 ≤ m ≤ L_j`), `hitDist σ T v = L_j - m + 1`:
  have hper_j : ∀ j : Fin k,
      (inLen σ T hT j : ℝ) ^ 2 ≤ 2 * ∑ v ∈ inArc σ T hT j, (hitDist σ T v : ℝ) := by
    intro j
    set L := inLen σ T hT j
    set i := (segPerm σ T hT)⁻¹ j
    have hD_val : ∀ m ∈ Icc 1 L, hitDist σ T ((σ : X d l → X d l)^[m] (T i)) = L - m + 1 := by
      intro m hm
      rcases mem_Icc.mp hm with ⟨hm1, hmL⟩
      set v := (σ : X d l → X d l)^[m] (T i)
      have hlen_v : len d l σ v = len d l σ (T i) := len_iterate_eq d l σ (T i) m
      have hL_le : L ≤ len d l σ (T i) := inLen_le_len σ T hT j
      have hL_eq : L = outLen d l σ T i := rfl
      have hLm_lt : L - m < len d l σ v := by rw [hlen_v]; omega
      have hhit : (σ : X d l → X d l)^[L - m] v = T j := by
        dsimp only [v]; rw [← Function.iterate_add_apply, show L - m + m = L by omega, iterate_inLen_eq]
      have hmin : ∀ r < L - m, ∀ j' : Fin k, (σ : X d l → X d l)^[r] v ≠ T j' := by
        intro r hr j' heq
        dsimp only [v] at heq; rw [← Function.iterate_add_apply] at heq
        exact (outLen_spec σ T i).2.2.2 (r + m) (by omega) (by rw [← hL_eq]; omega) j' heq
      unfold hitDist
      set F := (List.range (len d l σ v)).filter (fun r => decide (∃ j' : Fin k, (σ : X d l → X d l)^[r] v = T j'))
      have hmemF : L - m ∈ F :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hLm_lt, decide_eq_true ⟨j, hhit⟩⟩
      cases hF : F with
      | nil => rw [hF] at hmemF; exact (List.not_mem_nil hmemF).elim
      | cons a rest =>
        have ha_mem : a ∈ F := hF ▸ List.mem_cons_self
        have hsorted : F.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
        rw [hF] at hsorted
        have ha_le : a ≤ L - m := by
          rw [hF] at hmemF
          rcases List.mem_cons.mp hmemF with rfl | hmem'
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 _ hmem')
        have ha_ge : L - m ≤ a := by
          by_contra hlt; push Not at hlt
          obtain ⟨j', hj'⟩ := of_decide_eq_true (List.mem_filter.mp ha_mem).2
          exact hmin a hlt j' hj'
        have ha_eq : a = L - m := le_antisymm ha_le ha_ge
        simp [ha_eq]
    have hinj : Set.InjOn (fun m => (σ : X d l → X d l)^[m] (T i)) ((Icc 1 L : Finset ℕ) : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      dsimp only at heq
      rcases mem_Icc.mp (Finset.mem_coe.mp hm₁) with ⟨hm1_lo, hm1_hi⟩
      rcases mem_Icc.mp (Finset.mem_coe.mp hm₂) with ⟨hm2_lo, hm2_hi⟩
      have hL_le : L ≤ len d l σ (T i) := inLen_le_len σ T hT j
      obtain ⟨_, _, _, hmin⟩ := len_spec d l σ (T i)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : (σ : X d l → X d l)^[m₂ - m₁] (T i) = T i := by
          have hd' : m₂ = m₁ + (m₂ - m₁) := by omega
          rw [hd', Function.iterate_add_apply] at heq; exact (σ.injective.iterate m₁ heq).symm
        exact hmin (m₂ - m₁) (by omega) (by omega) hsub
      · have hsub : (σ : X d l → X d l)^[m₁ - m₂] (T i) = T i := by
          have hd' : m₁ = m₂ + (m₁ - m₂) := by omega
          rw [hd', Function.iterate_add_apply] at heq; exact σ.injective.iterate m₂ heq
        exact hmin (m₁ - m₂) (by omega) (by omega) hsub
    have hsum_eq : ∑ v ∈ inArc σ T hT j, (hitDist σ T v : ℝ) = ∑ m ∈ Icc 1 L, ((L - m + 1 : ℕ) : ℝ) := by
      unfold inArc
      rw [Finset.sum_image hinj]
      exact sum_congr rfl fun m hm => by exact_mod_cast hD_val m hm
    have htri : (L : ℝ) ^ 2 ≤ 2 * ∑ m ∈ Icc 1 L, ((L - m + 1 : ℕ) : ℝ) := by
      have hnat : L * L ≤ 2 * ∑ m ∈ Icc 1 L, (L - m + 1) := by
        have hsum_bij : ∑ m ∈ Icc 1 L, (L - m + 1) = ∑ t ∈ range L, (t + 1) := by
          refine Finset.sum_bij (fun m _ => L - m) ?_ ?_ ?_ ?_
          · intro m hm; exact mem_range.mpr (by have := mem_Icc.mp hm; omega)
          · intro m₁ hm₁ m₂ hm₂ h; have := mem_Icc.mp hm₁; have := mem_Icc.mp hm₂; omega
          · intro t ht; refine ⟨L - t, mem_Icc.mpr ⟨by have := mem_range.mp ht; omega, by omega⟩, by have := mem_range.mp ht; omega⟩
          · intro m hm; rfl
        rw [hsum_bij]
        have hind : ∀ n : ℕ, n * n ≤ 2 * ∑ t ∈ range n, (t + 1) := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [sum_range_succ]; nlinarith
        exact hind L
      have hR : ((L * L : ℕ) : ℝ) ≤ ((2 * ∑ m ∈ Icc 1 L, (L - m + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hR
      simpa [sq] using hR
    rw [hsum_eq]; exact htri
  have hsum_inArc : ∑ j : Fin k, ∑ v ∈ inArc σ T hT j, (hitDist σ T v : ℝ) ≤
      ∑ v : X d l, (hitDist σ T v : ℝ) := by
    rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hne => inArc_disjoint σ T hT hne)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  have hsum_sq : ∑ j : Fin k, (segWeight σ T hT j) ^ 2 =
      (1 / (V d l : ℝ) ^ 2) * ∑ j : Fin k, (inLen σ T hT j : ℝ) ^ 2 := by
    unfold segWeight; rw [mul_sum]; apply sum_congr rfl; intro j _; ring
  rw [hsum_sq]
  calc (1 / (V d l : ℝ) ^ 2) * ∑ j : Fin k, (inLen σ T hT j : ℝ) ^ 2
      ≤ (1 / (V d l : ℝ) ^ 2) * ∑ j : Fin k, (2 * ∑ v ∈ inArc σ T hT j, (hitDist σ T v : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hper_j j) (by positivity)
    _ = (2 / (V d l : ℝ) ^ 2) * ∑ j : Fin k, ∑ v ∈ inArc σ T hT j, (hitDist σ T v : ℝ) := by
        rw [← mul_sum]; ring
    _ ≤ (2 / (V d l : ℝ) ^ 2) * ∑ v : X d l, (hitDist σ T v : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_inArc (by positivity)

/-- Conditional expectation of `∑ w_j^2` over uniform `t : BoxInj d l r k` for fixed `(σ, z)`. -/
theorem boxInjAvg_segWeight_sq_le {d l r k : ℕ} (hk1 : 1 ≤ k) (hr1 : 1 ≤ r) (hr : r ≤ l + 3)
    (hkr : k ≤ r ^ d) (σ : Equiv.Perm (X d l)) (z : X d l) :
    boxInjAvg d l r k (fun t => ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) ≤
      2 * (arcDiscrep d l r z σ + 3 / (V d l : ℝ) + 1 / (k : ℝ)) := by
  classical
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hBI_pos : (0 : ℝ) < (Fintype.card (BoxInj d l r k) : ℝ) := Nat.cast_pos.mpr (card_boxInj_pos hr hkr)
  set Δ := arcDiscrep d l r z σ
  have hΔ_nn : 0 ≤ Δ := arcDiscrep_nonneg d l r z σ hr1 hr
  -- Bound `boxInjAvg (hitDist σ (shiftedCut t z) v)` for each vertex `v`:
  have hDv_ub : ∀ v : X d l,
      boxInjAvg d l r k (fun t => (hitDist σ (shiftedCut t z) v : ℝ)) ≤
        Δ * (V d l : ℝ) + 3 + (V d l : ℝ) / (k : ℝ) := by
    intro v
    -- Write `hitDist = 1 + ∑_{m=1}^{len v - 1} 1_{m < hitDist}`:
    have hD_expand : ∀ t : BoxInj d l r k,
        (hitDist σ (shiftedCut t z) v : ℝ) ≤
          1 + ∑ m ∈ Icc 1 (len d l σ v),
            if ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ v m then (1 : ℝ) else 0 := by
      intro t
      have hD_ge1 : 1 ≤ hitDist σ (shiftedCut t z) v := Nat.succ_le_succ (Nat.zero_le _)
      have hD_le : hitDist σ (shiftedCut t z) v ≤ len d l σ v := hitDist_le_len σ (shiftedCut t z) v
      have hsub_ind : ∀ m ∈ Icc 1 (hitDist σ (shiftedCut t z) v - 1),
          ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ v m := by
        intro m hm i hmem
        have hm1 := mem_Icc.mp hm
        rcases mem_image.mp hmem with ⟨r', hr', hr'eq⟩
        have hr'_lt : r' < m := mem_range.mp hr'
        have hr'_lt_len : r' < len d l σ v := by omega
        -- Then `r'` is in the filtered list for `hitDist`, so `hitDist ≤ r' + 1 ≤ m`, contradiction!
        unfold hitDist at hm1
        set F := (List.range (len d l σ v)).filter
          (fun r'' => decide (∃ j : Fin k, (σ : X d l → X d l)^[r''] v = shiftedCut t z j))
        have hmemF : r' ∈ F := List.mem_filter.mpr ⟨List.mem_range.mpr hr'_lt_len, decide_eq_true ⟨i, hr'eq⟩⟩
        cases hF : F with
        | nil => rw [hF] at hmemF; exact (List.not_mem_nil hmemF).elim
        | cons a rest =>
          have hsorted : F.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
          rw [hF] at hsorted hmemF
          have ha_le : a ≤ r' := by
            rcases List.mem_cons.mp hmemF with rfl | hmem'
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 r' hmem')
          have hhead : F.headD (len d l σ v - 1) = a := by rw [hF]; rfl
          have : F.headD (len d l σ v - 1) + 1 ≤ m := by omega
          omega
      have hcard_le : (hitDist σ (shiftedCut t z) v - 1 : ℕ) ≤
          ((Icc 1 (len d l σ v)).filter (fun m => ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ v m)).card := by
        calc hitDist σ (shiftedCut t z) v - 1
            = (Icc 1 (hitDist σ (shiftedCut t z) v - 1)).card := by rw [Nat.card_Icc]; omega
          _ ≤ _ := card_le_card fun m hm =>
              mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm).1, by have := (mem_Icc.mp hm).2; omega⟩, hsub_ind m hm⟩
      have hR : ((hitDist σ (shiftedCut t z) v : ℕ) : ℝ) ≤
          1 + (((Icc 1 (len d l σ v)).filter (fun m => ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ v m)).card : ℝ) := by
        have hnat : hitDist σ (shiftedCut t z) v ≤
            1 + ((Icc 1 (len d l σ v)).filter (fun m => ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ v m)).card := by omega
        exact_mod_cast hnat
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact hR
    have havg_step : boxInjAvg d l r k (fun t => (hitDist σ (shiftedCut t z) v : ℝ)) ≤
        1 + ∑ m ∈ Icc 1 (len d l σ v), Real.exp (-(k : ℝ) * max 0 ((m : ℝ) / (V d l : ℝ) - Δ)) := by
      have h1 : boxInjAvg d l r k (fun t => (hitDist σ (shiftedCut t z) v : ℝ)) ≤
          boxInjAvg d l r k (fun t => 1 + ∑ m ∈ Icc 1 (len d l σ v),
            if ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ v m then (1 : ℝ) else 0) := by
        unfold boxInjAvg; exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hD_expand t) (by positivity)
      have h2 : boxInjAvg d l r k (fun t => 1 + ∑ m ∈ Icc 1 (len d l σ v),
            if ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ v m then (1 : ℝ) else 0) =
          1 + ∑ m ∈ Icc 1 (len d l σ v),
            boxInjAvg d l r k (fun t => if ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ v m then (1 : ℝ) else 0) := by
        unfold boxInjAvg
        rw [sum_add_distrib, mul_add, sum_const, card_univ, nsmul_eq_mul, mul_one,
            one_div_mul_cancel hBI_pos.ne', sum_comm, mul_sum]
      rw [h2] at h1
      refine h1.trans (add_le_add le_rfl (sum_le_sum fun m hm => ?_))
      exact boxInj_arc_miss_prob_le hr1 hr hkr σ z v m (mem_Icc.mp hm).2
    -- Split `m ∈ Icc 1 (len v)` at `M₀ = ⌊Δ * V⌋ + 1`:
    set M₀ : ℕ := Nat.floor (Δ * (V d l : ℝ)) + 1
    have hM0_le : (M₀ : ℝ) ≤ Δ * (V d l : ℝ) + 1 := by
      dsimp only [M₀]; rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le (mul_nonneg hΔ_nn hV_pos.le)]
    have hM0_gt : Δ * (V d l : ℝ) < (M₀ : ℝ) := by
      dsimp only [M₀]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    set q : ℝ := Real.exp (-((k : ℝ) / (V d l : ℝ)))
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_lt_zero]; positivity)
    have hgeom_ub : ∀ n : ℕ, ∑ s ∈ range n, q ^ s ≤ 1 + (V d l : ℝ) / (k : ℝ) := by
      intro n
      have h1 : ∑ s ∈ range n, q ^ s = (1 - q ^ n) / (1 - q) := by
        rw [geom_sum_eq hq_lt1.ne]; field_simp [sub_ne_zero.mpr hq_lt1.ne, sub_ne_zero.mpr hq_lt1.ne']
        ring
      have h1q : (k : ℝ) / (V d l : ℝ) / (1 + (k : ℝ) / (V d l : ℝ)) ≤ 1 - q := by
        have hx : 0 < (k : ℝ) / (V d l : ℝ) := div_pos hk_pos hV_pos
        have hexp : 1 + (k : ℝ) / (V d l : ℝ) ≤ Real.exp ((k : ℝ) / (V d l : ℝ)) := by
          linarith [Real.add_one_le_exp ((k : ℝ) / (V d l : ℝ))]
        have hq_le : q ≤ 1 / (1 + (k : ℝ) / (V d l : ℝ)) := by
          dsimp only [q]; rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by linarith) hexp
        have hdiff : 1 - 1 / (1 + (k : ℝ) / (V d l : ℝ)) = ((k : ℝ) / (V d l : ℝ)) / (1 + (k : ℝ) / (V d l : ℝ)) := by
          field_simp [(by linarith : (1 : ℝ) + (k : ℝ) / (V d l : ℝ) ≠ 0)]; ring
        linarith
      rw [h1]
      have hnum : 1 - q ^ n ≤ 1 := by linarith [pow_nonneg hq_pos.le n]
      have h1q_pos : 0 < 1 - q := by linarith
      calc (1 - q ^ n) / (1 - q) ≤ 1 / (1 - q) := div_le_div_of_nonneg_right hnum h1q_pos.le
        _ ≤ 1 / (((k : ℝ) / (V d l : ℝ)) / (1 + (k : ℝ) / (V d l : ℝ))) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) h1q
        _ = 1 + (V d l : ℝ) / (k : ℝ) := by field_simp [hk_pos.ne', hV_pos.ne']; ring
    have hsum_split : ∑ m ∈ Icc 1 (len d l σ v), Real.exp (-(k : ℝ) * max 0 ((m : ℝ) / (V d l : ℝ) - Δ)) ≤
        (M₀ : ℝ) + (1 + (V d l : ℝ) / (k : ℝ)) := by
      have hpart : ∑ m ∈ Icc 1 (len d l σ v), Real.exp (-(k : ℝ) * max 0 ((m : ℝ) / (V d l : ℝ) - Δ)) =
          (∑ m ∈ (Icc 1 (len d l σ v)).filter (fun m => m ≤ M₀),
            Real.exp (-(k : ℝ) * max 0 ((m : ℝ) / (V d l : ℝ) - Δ))) +
          (∑ m ∈ (Icc 1 (len d l σ v)).filter (fun m => M₀ < m),
            Real.exp (-(k : ℝ) * max 0 ((m : ℝ) / (V d l : ℝ) - Δ))) := by
        rw [← sum_union (by rw [disjoint_left]; intro m h1 h2; simp only [mem_filter] at h1 h2; omega)]
        congr 1; ext m; simp only [mem_union, mem_filter]
        exact ⟨fun h => by by_cases hle : m ≤ M₀; exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, by omega⟩,
               fun h => h.elim And.left And.left⟩
      rw [hpart]
      have hlow : (∑ m ∈ (Icc 1 (len d l σ v)).filter (fun m => m ≤ M₀),
            Real.exp (-(k : ℝ) * max 0 ((m : ℝ) / (V d l : ℝ) - Δ))) ≤ (M₀ : ℝ) := by
        calc _ ≤ ∑ _m ∈ (Icc 1 (len d l σ v)).filter (fun m => m ≤ M₀), (1 : ℝ) :=
              sum_le_sum fun m _ => Real.exp_le_one_iff.mpr (by nlinarith [le_max_left (0 : ℝ) ((m : ℝ) / (V d l : ℝ) - Δ)])
          _ = (((Icc 1 (len d l σ v)).filter (fun m => m ≤ M₀)).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ((Icc 1 M₀).card : ℝ) := by
              exact_mod_cast card_le_card fun m hm => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1, (mem_filter.mp hm).2⟩
          _ = (M₀ : ℝ) := by rw [Nat.card_Icc]; simp
      have hhi : (∑ m ∈ (Icc 1 (len d l σ v)).filter (fun m => M₀ < m),
            Real.exp (-(k : ℝ) * max 0 ((m : ℝ) / (V d l : ℝ) - Δ))) ≤ 1 + (V d l : ℝ) / (k : ℝ) := by
        have hsub : (Icc 1 (len d l σ v)).filter (fun m => M₀ < m) ⊆
            (range (len d l σ v)).image (fun s => M₀ + 1 + s) := by
          intro m hm
          have h1 := mem_Icc.mp (mem_filter.mp hm).1
          have h2 := (mem_filter.mp hm).2
          exact mem_image.mpr ⟨m - (M₀ + 1), mem_range.mpr (by omega), by omega⟩
        calc _ ≤ ∑ m ∈ (range (len d l σ v)).image (fun s => M₀ + 1 + s),
              Real.exp (-(k : ℝ) * max 0 ((m : ℝ) / (V d l : ℝ) - Δ)) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
          _ = ∑ s ∈ range (len d l σ v),
              Real.exp (-(k : ℝ) * max 0 (((M₀ + 1 + s : ℕ) : ℝ) / (V d l : ℝ) - Δ)) := by
              rw [Finset.sum_image (fun a _ b _ h => by omega)]
          _ ≤ ∑ s ∈ range (len d l σ v), q ^ s := by
              apply sum_le_sum; intro s _
              have hqs : q ^ s = Real.exp (-((k : ℝ) * (s : ℝ) / (V d l : ℝ))) := by
                dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
              rw [hqs]; apply Real.exp_le_exp.mpr
              have hge_s : (s : ℝ) / (V d l : ℝ) ≤ max 0 (((M₀ + 1 + s : ℕ) : ℝ) / (V d l : ℝ) - Δ) := by
                refine le_trans ?_ (le_max_right _ _)
                rw [div_le_iff₀ hV_pos]
                have hcast : ((M₀ + 1 + s : ℕ) : ℝ) = (M₀ : ℝ) + 1 + (s : ℝ) := by push_cast; ring
                have hmul : (((M₀ + 1 + s : ℕ) : ℝ) / (V d l : ℝ) - Δ) * (V d l : ℝ) =
                    (M₀ : ℝ) + 1 + (s : ℝ) - Δ * (V d l : ℝ) := by
                  rw [hcast]; field_simp [hV_pos.ne']
                linarith
              rw [show -((k : ℝ) * (s : ℝ) / (V d l : ℝ)) = -(k : ℝ) * ((s : ℝ) / (V d l : ℝ)) by ring]
              exact mul_le_mul_of_nonpos_left hge_s (neg_nonpos.mpr (Nat.cast_nonneg k))
          _ ≤ 1 + (V d l : ℝ) / (k : ℝ) := hgeom_ub (len d l σ v)
      linarith
    linarith [havg_step, hsum_split, hM0_le]
  -- Combine `sum_segWeight_sq_le_hitDist` with `hDv_ub`:
  have havg_sq : boxInjAvg d l r k (fun t => ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) ≤
      (2 / (V d l : ℝ) ^ 2) * ∑ v : X d l, boxInjAvg d l r k (fun t => (hitDist σ (shiftedCut t z) v : ℝ)) := by
    have h1 : boxInjAvg d l r k (fun t => ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) ≤
        boxInjAvg d l r k (fun t => (2 / (V d l : ℝ) ^ 2) * ∑ v : X d l, (hitDist σ (shiftedCut t z) v : ℝ)) := by
      unfold boxInjAvg
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => sum_segWeight_sq_le_hitDist σ _ _) (by positivity)
    refine h1.trans (le_of_eq ?_)
    unfold boxInjAvg
    rw [← mul_sum, ← mul_assoc, mul_comm (1 / (Fintype.card (BoxInj d l r k) : ℝ)), mul_assoc,
        sum_comm, mul_sum, ← mul_sum]
  calc _ ≤ (2 / (V d l : ℝ) ^ 2) * ∑ v : X d l, (Δ * (V d l : ℝ) + 3 + (V d l : ℝ) / (k : ℝ)) :=
        havg_sq.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => hDv_ub v) (by positivity))
    _ = 2 * (Δ + 3 / (V d l : ℝ) + 1 / (k : ℝ)) := by
        rw [sum_const, card_univ, card_X, nsmul_eq_mul]; field_simp [hV_pos.ne', hk_pos.ne']

/-- Conditional bound on the fraction of vertices on uncut cycles of length `> δ * V`. -/
lemma boxInjAvg_uncut_large_le {d l r k : ℕ} (hk1 : 1 ≤ k) (hr1 : 1 ≤ r) (hr : r ≤ l + 3)
    (hkr : k ≤ r ^ d) (σ : Equiv.Perm (X d l)) (z : X d l) {δ : ℝ} (hδ : 0 < δ) :
    boxInjAvg d l r k (fun t =>
      (1 / (V d l : ℝ)) *
        ((univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
          ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ)) ≤
      (if δ / 2 < arcDiscrep d l r z σ then (1 : ℝ) else Real.exp (-((k : ℝ) * δ / 2))) := by
  classical
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hBI_pos : (0 : ℝ) < (Fintype.card (BoxInj d l r k) : ℝ) := Nat.cast_pos.mpr (card_boxInj_pos hr hkr)
  by_cases hbig : δ / 2 < arcDiscrep d l r z σ
  · rw [if_pos hbig]
    unfold boxInjAvg
    calc (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ t : BoxInj d l r k, _
        ≤ (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ _t : BoxInj d l r k, (1 : ℝ) := by
          apply mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by positivity)
          have hcard : ((univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
              ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ) ≤ (V d l : ℝ) := by
            have : (univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
                ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card ≤ (univ : Finset (X d l)).card :=
              card_filter_le _ _
            rw [card_univ, card_X] at this; exact_mod_cast this
          rw [one_div_mul_eq_div, div_le_one hV_pos]; exact hcard
      _ = 1 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel hBI_pos.ne']
  · rw [if_neg hbig]; push Not at hbig
    have hrew : boxInjAvg d l r k (fun t =>
          (1 / (V d l : ℝ)) *
            ((univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
              ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ)) =
        (1 / (V d l : ℝ)) * ∑ v : X d l,
          if δ * (V d l : ℝ) < (len d l σ v : ℝ) then
            boxInjAvg d l r k (fun t => if ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v then (1 : ℝ) else 0)
          else 0 := by
      unfold boxInjAvg
      have hcard_eq : ∀ t : BoxInj d l r k,
          ((univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
            ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ) =
          ∑ v : X d l, if δ * (V d l : ℝ) < (len d l σ v : ℝ) then
            (if ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v then (1 : ℝ) else 0) else 0 := fun t => by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        apply sum_congr rfl; intro v _
        by_cases h1 : δ * (V d l : ℝ) < (len d l σ v : ℝ) <;>
          by_cases h2 : ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v <;> simp [h1, h2]
      simp_rw [hcard_eq, ← mul_sum]
      rw [← mul_assoc, mul_comm (1 / (Fintype.card (BoxInj d l r k) : ℝ)), mul_assoc, sum_comm, mul_sum]
      congr 1; apply sum_congr rfl; intro v _
      by_cases h1 : δ * (V d l : ℝ) < (len d l σ v : ℝ)
      · simp [h1]
      · simp [h1]
    rw [hrew]
    calc (1 / (V d l : ℝ)) * ∑ v : X d l, _
        ≤ (1 / (V d l : ℝ)) * ∑ _v : X d l, Real.exp (-((k : ℝ) * δ / 2)) := by
          apply mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) (by positivity)
          by_cases h1 : δ * (V d l : ℝ) < (len d l σ v : ℝ)
          · rw [if_pos h1]
            have hcyc_eq : cycleFinset σ v = arc d l σ v (len d l σ v) := by
              unfold cycleFinset arc; rw [len_eq_cycleLen d l σ v]
            rw [hcyc_eq]
            have hmiss := boxInj_arc_miss_prob_le hr1 hr hkr σ z v (len d l σ v) le_rfl
            refine hmiss.trans (Real.exp_le_exp.mpr ?_)
            have hge : δ / 2 ≤ max 0 ((len d l σ v : ℝ) / (V d l : ℝ) - arcDiscrep d l r z σ) := by
              refine le_trans ?_ (le_max_right _ _)
              have hdiv : δ < (len d l σ v : ℝ) / (V d l : ℝ) := (lt_div_iff₀ hV_pos).mpr h1
              linarith
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith
          · rw [if_neg h1]; exact (Real.exp_pos _).le
      _ = Real.exp (-((k : ℝ) * δ / 2)) := by
          rw [sum_const, card_univ, card_X, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]

/-- Pointwise bound on `maxUncut σ T` via `δ` plus the fraction of vertices on uncut cycles `> δ V`. -/
lemma maxUncut_le_delta_add_uncutLarge {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) {δ : ℝ} (hδ : 0 ≤ δ) :
    maxUncut σ T ≤ δ + (1 / (V d l : ℝ)) *
      ((univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
        ∀ j : Fin k, T j ∉ cycleFinset σ v)).card : ℝ) := by
  classical
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  unfold maxUncut
  set U := univ.filter (fun v : X d l => ∀ j : Fin k, T j ∉ cycleFinset σ v)
  by_cases hU : U.Nonempty
  · obtain ⟨v₀, hv₀, hv₀_max⟩ := Finset.exists_mem_eq_sup U hU (fun v => len d l σ v)
    rw [hv₀_max]
    by_cases hbig : δ * (V d l : ℝ) < (len d l σ v₀ : ℝ)
    · have hsub : cycleFinset σ v₀ ⊆ univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
          ∀ j : Fin k, T j ∉ cycleFinset σ v) := by
        intro w hw
        have hlen_w : len d l σ w = len d l σ v₀ := by
          unfold cycleFinset at hw; rcases mem_image.mp hw with ⟨m, _, rfl⟩
          exact len_iterate_eq d l σ v₀ m
        have hcyc_w : cycleFinset σ w = cycleFinset σ v₀ := by
          rcases (mem_cycleFinset_iff_exists_iterate σ v₀ w).mp hw with ⟨m, rfl⟩
          ext u
          rw [mem_cycleFinset_iff_exists_iterate, mem_cycleFinset_iff_exists_iterate]
          constructor
          · rintro ⟨r, rfl⟩; exact ⟨r + m, Function.iterate_add_apply _ _ _ _⟩
          · rintro ⟨r, rfl⟩
            obtain ⟨hpos, _, hper, _⟩ := len_spec d l σ v₀
            have hpow : ∀ q : ℕ, (σ : X d l → X d l)^[q * len d l σ v₀] v₀ = v₀ := fun q => by
              induction q with
              | zero => rw [zero_mul]; rfl
              | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
            refine ⟨r + m * len d l σ v₀ - m, ?_⟩
            rw [← Function.iterate_add_apply,
              show r + m * len d l σ v₀ - m + m = r + m * len d l σ v₀ by
                have : m ≤ m * len d l σ v₀ := Nat.le_mul_of_pos_right m hpos; omega,
              Function.iterate_add_apply, hpow m]
        refine mem_filter.mpr ⟨mem_univ w, by rwa [hlen_w], fun j hj => ?_⟩
        rw [hcyc_w] at hj
        exact (mem_filter.mp hv₀).2 j hj
      have hcard_cyc : (cycleFinset σ v₀).card = len d l σ v₀ := by
        rw [card_cycleFinset, ← len_eq_cycleLen d l σ v₀]
      have hle_card : (len d l σ v₀ : ℝ) ≤
          ((univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
            ∀ j : Fin k, T j ∉ cycleFinset σ v)).card : ℝ) := by
        rw [← hcard_cyc]; exact_mod_cast card_le_card hsub
      have hdiv : (len d l σ v₀ : ℝ) / (V d l : ℝ) ≤
          (1 / (V d l : ℝ)) * ((univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
            ∀ j : Fin k, T j ∉ cycleFinset σ v)).card : ℝ) := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hle_card hV_pos.le
      linarith
    · push Not at hbig
      have h1 : (len d l σ v₀ : ℝ) / (V d l : ℝ) ≤ δ := (div_le_iff₀ hV_pos).mpr hbig
      have h2 : 0 ≤ (1 / (V d l : ℝ)) *
          ((univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
            ∀ j : Fin k, T j ∉ cycleFinset σ v)).card : ℝ) := by positivity
      linarith
  · rw [not_nonempty_iff_eq_empty.mp hU, Finset.sup_empty]
    simp only [bot_eq_zero', Nat.cast_zero, zero_div]
    positivity

/-- Pointwise comparison between `cutMass σ T hT` and global `longFrac d l 0 (l + 3) n₀ σ`
at `n₀ := ⌊√V⌋`:
- Upper: `cutMass ≤ longFrac_global + k * n₀ / V`
- Lower: `longFrac_global - cutMass ≤ frac(n₀ < len ≤ δ V) + frac(len > δ V ∧ uncut)`. -/
lemma abs_cutMass_sub_longFrac_le {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) {n₀ : ℕ} {δ : ℝ} :
    |cutMass σ T hT - longFrac d l 0 (l + 3) n₀ σ| ≤
      (k : ℝ) * (n₀ : ℝ) / (V d l : ℝ) +
      (1 / (V d l : ℝ)) * ((univ.filter (fun v : X d l => n₀ < len d l σ v ∧ (len d l σ v : ℝ) ≤ δ * (V d l : ℝ))).card : ℝ) +
      (1 / (V d l : ℝ)) * ((univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
        ∀ j : Fin k, T j ∉ cycleFinset σ v)).card : ℝ) := by
  classical
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  set CutSet := univ.filter (fun v : X d l => ∃ j : Fin k, T j ∈ cycleFinset σ v)
  set LongSet := univ.filter (fun v : X d l => n₀ < len d l σ v)
  have hW_eq : cutMass σ T hT = (CutSet.card : ℝ) / (V d l : ℝ) := by
    unfold cutMass segWeight
    rw [← sum_div]
    congr 1
    have h1 : (∑ j : Fin k, inLen σ T hT j) = CutSet.card := by
      have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin k)) (inArc σ T hT) :=
        fun j₁ _ j₂ _ hne => inArc_disjoint σ T hT hne
      dsimp only [CutSet]
      rw [← biUnion_inArc_eq σ T hT, card_biUnion hdisj]
      exact sum_congr rfl fun j _ => (card_inArc σ T hT j).symm
    exact_mod_cast h1
  have hLF_eq : longFrac d l 0 (l + 3) n₀ σ = (LongSet.card : ℝ) / (V d l : ℝ) := by
    unfold longFrac; rw [box_full, card_univ, card_X]
  rw [hW_eq, hLF_eq, abs_le]
  constructor
  · -- Lower side: `LongSet \ CutSet ⊆ {n₀ < len ≤ δ V} ∪ {len > δ V ∧ uncut}`:
    have hsub : LongSet \ CutSet ⊆
        univ.filter (fun v : X d l => n₀ < len d l σ v ∧ (len d l σ v : ℝ) ≤ δ * (V d l : ℝ)) ∪
        univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
          ∀ j : Fin k, T j ∉ cycleFinset σ v) := by
      intro v hv
      rcases mem_sdiff.mp hv with ⟨hL, hnotC⟩
      have hn0 : n₀ < len d l σ v := (mem_filter.mp hL).2
      have huncut : ∀ j : Fin k, T j ∉ cycleFinset σ v := by
        intro j hj; exact hnotC (mem_filter.mpr ⟨mem_univ v, j, hj⟩)
      by_cases hle : (len d l σ v : ℝ) ≤ δ * (V d l : ℝ)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hn0, hle⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ v, not_le.mp hle, huncut⟩)
    have hcard_le : LongSet.card ≤ CutSet.card +
        (univ.filter (fun v : X d l => n₀ < len d l σ v ∧ (len d l σ v : ℝ) ≤ δ * (V d l : ℝ))).card +
        (univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
          ∀ j : Fin k, T j ∉ cycleFinset σ v)).card := by
      have h1 : LongSet.card ≤ CutSet.card + (LongSet \ CutSet).card := by
        have := card_sdiff_add_card_inter LongSet CutSet
        have h2 : (LongSet ∩ CutSet).card ≤ CutSet.card := card_le_card inter_subset_right
        omega
      have h2 := (card_le_card hsub).trans (card_union_le _ _)
      omega
    have hR : (LongSet.card : ℝ) ≤ (CutSet.card : ℝ) +
        ((univ.filter (fun v : X d l => n₀ < len d l σ v ∧ (len d l σ v : ℝ) ≤ δ * (V d l : ℝ))).card : ℝ) +
        ((univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
          ∀ j : Fin k, T j ∉ cycleFinset σ v)).card : ℝ) := by exact_mod_cast hcard_le
    have hdiv := div_le_div_of_nonneg_right hR hV_pos.le
    have hk_nn : 0 ≤ (k : ℝ) * (n₀ : ℝ) / (V d l : ℝ) := by positivity
    rw [add_div, add_div] at hdiv
    simp only [one_div_mul_eq_div]; linarith
  · -- Upper side: `CutSet \ LongSet ⊆ ⋃_{j : len(T j) ≤ n₀} cycleFinset σ (T j)` has card `≤ k * n₀`:
    have hsub : CutSet \ LongSet ⊆
        (univ.filter (fun j : Fin k => len d l σ (T j) ≤ n₀)).biUnion (fun j => cycleFinset σ (T j)) := by
      intro v hv
      rcases mem_sdiff.mp hv with ⟨hC, hnotL⟩
      rcases (mem_filter.mp hC).2 with ⟨j, hj⟩
      have hv_le : len d l σ v ≤ n₀ := not_lt.mp (fun h => hnotL (mem_filter.mpr ⟨mem_univ v, h⟩))
      rcases (mem_cycleFinset_iff_exists_iterate σ v (T j)).mp hj with ⟨m, hm_eq⟩
      have hlen_j : len d l σ (T j) = len d l σ v := by rw [← hm_eq]; exact len_iterate_eq d l σ v m
      refine mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, by omega⟩, ?_⟩
      rw [mem_cycleFinset_iff_exists_iterate]
      obtain ⟨hpos, _, hper, _⟩ := len_spec d l σ v
      have hpow : ∀ q : ℕ, (σ : X d l → X d l)^[q * len d l σ v] v = v := fun q => by
        induction q with
        | zero => rw [zero_mul]; rfl
        | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
      refine ⟨m * len d l σ v - m, ?_⟩
      rw [← hm_eq, ← Function.iterate_add_apply,
        show m * len d l σ v - m + m = m * len d l σ v by
          have : m ≤ m * len d l σ v := Nat.le_mul_of_pos_right m hpos; omega]
      exact hpow m
    have hcard_small : (CutSet \ LongSet).card ≤ k * n₀ := by
      calc (CutSet \ LongSet).card
          ≤ ((univ.filter (fun j : Fin k => len d l σ (T j) ≤ n₀)).biUnion (fun j => cycleFinset σ (T j))).card :=
            card_le_card hsub
        _ ≤ ∑ j ∈ univ.filter (fun j : Fin k => len d l σ (T j) ≤ n₀), (cycleFinset σ (T j)).card := card_biUnion_le
        _ ≤ ∑ _j ∈ univ.filter (fun j : Fin k => len d l σ (T j) ≤ n₀), n₀ := by
            apply sum_le_sum; intro j hj
            rw [card_cycleFinset, ← len_eq_cycleLen d l σ (T j)]
            exact (mem_filter.mp hj).2
        _ = (univ.filter (fun j : Fin k => len d l σ (T j) ≤ n₀)).card * n₀ := by rw [sum_const, smul_eq_mul]
        _ ≤ k * n₀ := Nat.mul_le_mul_right n₀ ((card_filter_le _ _).trans (by simp))
    have hcard_le : CutSet.card ≤ LongSet.card + k * n₀ := by
      have := card_sdiff_add_card_inter CutSet LongSet
      have h2 : (CutSet ∩ LongSet).card ≤ LongSet.card := card_le_card inter_subset_right
      omega
    have hR : (CutSet.card : ℝ) ≤ (LongSet.card : ℝ) + (k : ℝ) * (n₀ : ℝ) := by exact_mod_cast hcard_le
    have hdiv := div_le_div_of_nonneg_right hR hV_pos.le
    rw [add_div] at hdiv
    have hnn1 : 0 ≤ (1 / (V d l : ℝ)) * ((univ.filter (fun v : X d l => n₀ < len d l σ v ∧ (len d l σ v : ℝ) ≤ δ * (V d l : ℝ))).card : ℝ) := by positivity
    have hnn2 : 0 ≤ (1 / (V d l : ℝ)) * ((univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧ ∀ j : Fin k, T j ∉ cycleFinset σ v)).card : ℝ) := by positivity
    linarith

end Q26Expectations

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
