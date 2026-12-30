import Mathlib
import Conjectures.EdgePublic.TothSubsequentialDust.MeckeExposedRings
import Conjectures.EdgePublic.TothSubsequentialDust.MultiPeriodDecay

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothSubDust

/-!
# Segment-by-Segment Duhamel `ℓ¹` Comparison & Piece (ii) Diagonal Bound

This module completes the comparison between the continuous-time hole-walk propagator
`contProp d l β T ω t₁ t₂` (and its transpose and powers `contKernel ^ j`) and the
unconstrained torus simple random walk `P_RW d l (t₂ - t₁)`, and derives the Piece (ii)
diagonal bound `diag_multiperiod_le` for `E[((contKernel ^ j) x x)]` (`x ∈ T`, `1 ≤ j`).
-/

section L1Comparison

private lemma continuous_finset_sum_hrc {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_hrc {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b ∧
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp⟩
  | insert i t hi ih =>
    have ⟨ht_int, ht_eq⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hi_int := hf i (Finset.mem_insert_self i t)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi_int.add ht_int, by rw [intervalIntegral.integral_add hi_int ht_int, ht_eq]⟩

private lemma integrable_finset_sum_hrc {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_hrc {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_hrc t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma list_prod_transpose {d l : ℕ} (L : List (Matrix (X d l) (X d l) ℝ)) :
    L.prod.transpose = (L.reverse.map Matrix.transpose).prod := by
  induction L with
  | nil => simp
  | cons A tl ih =>
    rw [List.prod_cons, Matrix.transpose_mul, List.reverse_cons, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, ih]

private lemma permMatX_one {d l : ℕ} :
    permMatX (1 : Equiv.Perm (X d l)) = 1 := by
  ext x y; simp [permMatX, Matrix.one_apply, eq_comm]

private lemma permMatX_jumpPerm_transpose {d l : ℕ} (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (r : Fin ω.1.1) :
    (permMatX (jumpPerm d l T ω r)).transpose = permMatX (jumpPerm d l T ω r) := by
  unfold jumpPerm
  split_ifs
  · exact permMatX_step_transpose (ω.1.2.2 r)
  · rw [permMatX_one, Matrix.transpose_one]

private lemma clamp_ringTime_sub_eq_segDur {t₁ t₂ r₁ r₂ : ℝ} (h12 : t₁ ≤ t₂) (hr : r₁ ≤ r₂) :
    min t₂ (max t₁ r₂) - min t₂ (max t₁ r₁) = max 0 (min t₂ r₂ - max t₁ r₁) := by
  simp only [max_def, min_def]; split_ifs <;> linarith

private lemma sum_segDur_take {d l : ℕ} {β t₁ t₂ : ℝ} (hβ : 0 < β) (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (_ht2 : t₂ ≤ β) {ωc : TimedConf (E d l)} (hsim : ωc.2.1 ∈ simplex ωc.1 β) :
    ∀ k ≤ ωc.1 + 1,
      (((List.finRange (ωc.1 + 1)).take k).map fun j => segDur β ωc t₁ t₂ j.val).sum =
        min t₂ (max t₁ (ringTime β ωc k)) - t₁ := by
  intro k; induction k with
  | zero =>
    intro _
    rw [List.take_zero, List.map_nil, List.sum_nil, ringTime_zero, max_eq_left ht1,
      min_eq_right h12, sub_self]
  | succ k ih =>
    intro hk
    have hlt : k < ωc.1 + 1 := by omega
    have htake : (List.finRange (ωc.1 + 1)).take (k + 1) =
        (List.finRange (ωc.1 + 1)).take k ++ [⟨k, hlt⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hlt]), List.getElem_finRange, Option.toList_some]
      rfl
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih (by omega)]
    have hr := ringTime_mono hβ hsim (Nat.le_succ k) hlt
    change min t₂ (max t₁ (ringTime β ωc k)) - t₁ +
        max 0 (min t₂ (ringTime β ωc (k + 1)) - max t₁ (ringTime β ωc k)) =
      min t₂ (max t₁ (ringTime β ωc (k + 1))) - t₁
    rw [← clamp_ringTime_sub_eq_segDur h12 hr]; ring

private lemma sum_segDur_drop {d l : ℕ} {β t₁ t₂ : ℝ} (hβ : 0 < β) (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (ht2 : t₂ ≤ β) {ωc : TimedConf (E d l)} (hsim : ωc.2.1 ∈ simplex ωc.1 β)
    (k : ℕ) (hk : k ≤ ωc.1 + 1) :
    (((List.finRange (ωc.1 + 1)).drop k).map fun j => segDur β ωc t₁ t₂ j.val).sum =
      t₂ - min t₂ (max t₁ (ringTime β ωc k)) := by
  have htot := sum_segDur_take hβ ht1 h12 ht2 hsim (ωc.1 + 1) le_rfl
  rw [List.take_of_length_le (by simp), ringTime_last, max_eq_right (h12.trans ht2),
    min_eq_left ht2] at htot
  have hsplit : (((List.finRange (ωc.1 + 1)).take k).map fun j => segDur β ωc t₁ t₂ j.val).sum +
      (((List.finRange (ωc.1 + 1)).drop k).map fun j => segDur β ωc t₁ t₂ j.val).sum =
      ((List.finRange (ωc.1 + 1)).map fun j => segDur β ωc t₁ t₂ j.val).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  rw [sum_segDur_take hβ ht1 h12 ht2 hsim k hk, htot] at hsplit
  linarith

private lemma list_prod_P_RW {d l : ℕ} {ι : Type*} (L : List ι) (f : ι → ℝ) :
    (L.map fun i => P_RW d l (f i)).prod = P_RW d l (L.map f).sum := by
  induction L with
  | nil => simp [P_RW_zero]
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ih, P_RW_add]

private lemma suffix_finRange_reverse_eq {m : ℕ} {a : Fin m} {tl : List (Fin m)}
    (hsuf : (a :: tl) <:+ (List.finRange m).reverse) :
    tl = ((List.finRange m).take a.val).reverse := by
  rcases hsuf with ⟨pref, hpref⟩
  have hsplit : List.finRange m =
      (List.finRange m).take a.val ++ a :: (List.finRange m).drop (a.val + 1) := by
    have h1 := (List.take_append_drop a.val (List.finRange m)).symm
    have h2 : (List.finRange m).drop a.val = a :: (List.finRange m).drop (a.val + 1) := by
      have hlen : a.val < (List.finRange m).length := by simp [a.isLt]
      rw [← List.cons_getElem_drop_succ (h := hlen)]
      congr 1; simp
    rwa [h2] at h1
  have hrev := congrArg List.reverse hsplit
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at hrev
  have hnd : (List.finRange m).reverse.Nodup := List.nodup_reverse.mpr (List.nodup_finRange m)
  have heq : pref ++ a :: tl =
      ((List.finRange m).drop (a.val + 1)).reverse ++ a :: ((List.finRange m).take a.val).reverse :=
    hpref.trans hrev
  have hnot1 : a ∉ pref := by
    rw [← hpref] at hnd
    exact fun h => (List.nodup_append.mp hnd).2.2 a h a List.mem_cons_self rfl
  have hnot2 : a ∉ ((List.finRange m).drop (a.val + 1)).reverse := by
    rw [hrev] at hnd
    exact fun h => (List.nodup_append.mp hnd).2.2 a h a List.mem_cons_self rfl
  have heq_len : pref.length = ((List.finRange m).drop (a.val + 1)).reverse.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun L : List (Fin m) => L[pref.length]?) heq
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left hlt] at hget
      exact hnot2 (List.mem_iff_getElem?.mpr ⟨pref.length, hget.symm⟩)
    · have hget := congrArg (fun L : List (Fin m) => L[((List.finRange m).drop (a.val + 1)).reverse.length]?) heq
      rw [List.getElem?_append_left hgt, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero] at hget
      exact hnot1 (List.mem_iff_getElem?.mpr ⟨((List.finRange m).drop (a.val + 1)).reverse.length, hget⟩)
  have hdrop := congrArg (List.drop pref.length) heq
  rw [List.drop_left, heq_len, List.drop_left] at hdrop
  exact List.cons.inj hdrop |>.2

private lemma suffix_finRange_eq {m : ℕ} {a : Fin m} {tl : List (Fin m)}
    (hsuf : (a :: tl) <:+ List.finRange m) :
    tl = (List.finRange m).drop (a.val + 1) := by
  rcases hsuf with ⟨pref, hpref⟩
  have h1 : List.finRange m = (List.finRange m).take a.val ++ a :: (List.finRange m).drop (a.val + 1) := by
    have h0 := (List.take_append_drop a.val (List.finRange m)).symm
    have h2 : (List.finRange m).drop a.val = a :: (List.finRange m).drop (a.val + 1) := by
      have hlen : a.val < (List.finRange m).length := by simp [a.isLt]
      rw [← List.cons_getElem_drop_succ (h := hlen)]
      congr 1; simp
    rwa [h2] at h0
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  have heq : pref ++ a :: tl = (List.finRange m).take a.val ++ a :: (List.finRange m).drop (a.val + 1) :=
    hpref.trans h1
  have hnot1 : a ∉ pref := by
    rw [← hpref] at hnd
    exact fun h => (List.nodup_append.mp hnd).2.2 a h a List.mem_cons_self rfl
  have hnot2 : a ∉ (List.finRange m).take a.val := by
    rw [h1] at hnd
    exact fun h => (List.nodup_append.mp hnd).2.2 a h a List.mem_cons_self rfl
  have heq_len : pref.length = ((List.finRange m).take a.val).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun L : List (Fin m) => L[pref.length]?) heq
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left hlt] at hget
      exact hnot2 (List.mem_iff_getElem?.mpr ⟨pref.length, hget.symm⟩)
    · have hget := congrArg (fun L : List (Fin m) => L[((List.finRange m).take a.val).length]?) heq
      rw [List.getElem?_append_left hgt, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero] at hget
      exact hnot1 (List.mem_iff_getElem?.mpr ⟨((List.finRange m).take a.val).length, hget⟩)
  have hdrop := congrArg (List.drop pref.length) heq
  rw [List.drop_left, heq_len, List.drop_left] at hdrop
  exact List.cons.inj hdrop |>.2

private lemma sum_edges_add_tip {d l : ℕ} (v : X d l → ℝ) :
    (∑ e : E d l, (v e.1 + v (tip e))) = 2 * (d : ℝ) * ∑ w : X d l, v w := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ e : E d l, v e.1) = (d : ℝ) * ∑ w : X d l, v w := by
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (∑ e : E d l, v (tip e)) = (d : ℝ) * ∑ w : X d l, v w := by
    rw [Fintype.sum_prod_type_right]
    have hbij (i : Fin d) : (∑ w : X d l, v (tip (w, i))) = ∑ w : X d l, v w := by
      let eqI : X d l ≃ X d l :=
        { toFun := fun w => tip (w, i)
          invFun := fun w => fun j => if j = i then w j - 1 else w j
          left_inv := fun w => by funext j; by_cases hj : j = i <;> simp [tip, hj]
          right_inv := fun w => by funext j; by_cases hj : j = i <;> simp [tip, hj] }
      exact Equiv.sum_comp eqI v
    simp_rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h2]; ring

/-- Gluing segment integrals with `segBlocked j` into a single `[t₁, t₂]` integral with `contBlockedAt u`. -/
private lemma glue_segBlocked_integral {d l : ℕ} {β t₁ t₂ : ℝ}
    (hβ : 0 < β) (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ β)
    (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)}
    (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (F : Finset (X d l) → ℝ → ℝ) (hF_cont : ∀ B : Finset (X d l), Continuous (F B)) :
    let cT (k : ℕ) : ℝ := min t₂ (max t₁ (ringTime β ω.1 k))
    (∑ j : Fin (ω.1.1 + 1), ∫ u in (cT j.val)..(cT (j.val + 1)), F (segBlocked d l T ω j.val) u) =
      ∫ u in t₁..t₂, F (contBlockedAt d l T u ω) u := by
  intro cT
  have hcT_le (j : Fin (ω.1.1 + 1)) : cT j.val ≤ cT (j.val + 1) := by
    have hr := ringTime_mono hβ hsim (Nat.le_succ j.val) j.isLt
    exact min_le_min_left t₂ (max_le_max_left t₁ hr)
  have hseg_eq (j : Fin (ω.1.1 + 1)) :
      (∫ u in (cT j.val)..(cT (j.val + 1)), F (segBlocked d l T ω j.val) u) =
        ∫ u in (cT j.val)..(cT (j.val + 1)), F (contBlockedAt d l T u ω) u ∧
      IntervalIntegrable (fun u => F (contBlockedAt d l T u ω) u) volume (cT j.val) (cT (j.val + 1)) := by
    rcases eq_or_lt_of_le (hcT_le j) with heq | hlt
    · rw [heq]
      exact ⟨by simp, IntervalIntegrable.refl⟩
    · have hr1_lt : ringTime β ω.1 j.val < t₂ := by
        by_contra hge; push Not at hge
        have h1 : cT j.val = t₂ := min_eq_left (hge.trans (le_max_right _ _))
        have hr := ringTime_mono hβ hsim (Nat.le_succ j.val) j.isLt
        have h2 : cT (j.val + 1) = t₂ := min_eq_left ((hge.trans hr).trans (le_max_right _ _))
        linarith
      have hr2_gt : t₁ < ringTime β ω.1 (j.val + 1) := by
        by_contra hle; push Not at hle
        have hr := ringTime_mono hβ hsim (Nat.le_succ j.val) j.isLt
        have h1 : cT j.val = t₁ := by
          dsimp only [cT]; rw [max_eq_left (hr.trans hle), min_eq_right h12]
        have h2 : cT (j.val + 1) = t₁ := by
          dsimp only [cT]; rw [max_eq_left hle, min_eq_right h12]
        linarith
      have hagree : ∀ u ∈ Set.Ioo (cT j.val) (cT (j.val + 1)),
          F (contBlockedAt d l T u ω) u = F (segBlocked d l T ω j.val) u := by
        intro u ⟨hu1, hu2⟩
        have hr1_le : ringTime β ω.1 j.val ≤ cT j.val :=
          le_min hr1_lt.le (le_max_right _ _)
        have hr2_ge : cT (j.val + 1) ≤ ringTime β ω.1 (j.val + 1) :=
          (min_le_right _ _).trans (max_le hr2_gt.le le_rfl)
        rw [contBlockedAt_eq_segBlocked hβ T hsim j (lt_of_le_of_lt hr1_le hu1) (lt_of_lt_of_le hu2 hr2_ge)]
      have hint_j : IntegrableOn (F (segBlocked d l T ω j.val)) (Set.Ioo (cT j.val) (cT (j.val + 1))) volume :=
        (hF_cont _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hint_g_oo : IntegrableOn (fun u => F (contBlockedAt d l T u ω) u)
          (Set.Ioo (cT j.val) (cT (j.val + 1))) volume :=
        hint_j.congr_fun (fun u hu => (hagree u hu).symm) measurableSet_Ioo
      have hint_g_oc : IntegrableOn (fun u => F (contBlockedAt d l T u ω) u)
          (Set.Ioc (cT j.val) (cT (j.val + 1))) volume :=
        hint_g_oo.congr_set_ae Ioo_ae_eq_Ioc.symm
      have h_eq : (∫ u in (cT j.val)..(cT (j.val + 1)), F (segBlocked d l T ω j.val) u) =
          ∫ u in (cT j.val)..(cT (j.val + 1)), F (contBlockedAt d l T u ω) u := by
        rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun u hu => (hagree u hu).symm
      exact ⟨h_eq, (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr hint_g_oc⟩
  have hsum_rew : (∑ j : Fin (ω.1.1 + 1), ∫ u in (cT j.val)..(cT (j.val + 1)), F (segBlocked d l T ω j.val) u) =
      ∑ k ∈ Finset.range (ω.1.1 + 1), ∫ u in (cT k)..(cT (k + 1)), F (contBlockedAt d l T u ω) u := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ∫ u in (cT k)..(cT (k + 1)), F (segBlocked d l T ω k) u)]
    exact Finset.sum_congr rfl fun k hk => (hseg_eq ⟨k, Finset.mem_range.mp hk⟩).1
  rw [hsum_rew]
  have hglue := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun u => F (contBlockedAt d l T u ω) u) (a := cT) (n := ω.1.1 + 1)
    (fun k hk => (hseg_eq ⟨k, hk⟩).2)
  rw [hglue]
  have hc0 : cT 0 = t₁ := by
    dsimp only [cT]; rw [ringTime_zero, max_eq_left ht1, min_eq_right h12]
  have hcN : cT (ω.1.1 + 1) = t₂ := by
    dsimp only [cT]; rw [ringTime_last, max_eq_right (h12.trans ht2), min_eq_left ht2]
  rw [hc0, hcN]

/-- Pointwise Duhamel `ℓ¹` comparison bound for `contProp d l β T ω t₁ t₂ - P_RW d l (t₂ - t₁)` on `simplex`. -/
lemma l1Norm_contProp_sub_P_RW_pointwise {d l : ℕ} {β t₁ t₂ : ℝ}
    (hβ : 0 < β) (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ β)
    (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)}
    (hsim : ω.1.2.1 ∈ simplex ω.1.1 β) (x : X d l) :
    l1Norm ((contProp d l β T ω t₁ t₂ - P_RW d l (t₂ - t₁)).mulVec (deltaX x)) ≤
      (∫ u in t₁..t₂, ∑ e : E d l,
        if e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω
        then 2 * (P_RW d l (u - t₁) e.1 x + P_RW d l (u - t₁) (tip e) x) else 0) +
      (∑ r : Fin ω.1.1, if t₁ < ω.1.2.1 r ∧ ω.1.2.1 r ≤ t₂ ∧ isExposedRing d l T ω r
        then 2 * (P_RW d l (ω.1.2.1 r - t₁) (ω.1.2.2 r).1 x + P_RW d l (ω.1.2.1 r - t₁) (tip (ω.1.2.2 r)) x) else 0) := by
  let L := (List.finRange (ω.1.1 + 1)).reverse
  let A (j : Fin (ω.1.1 + 1)) := segStep d l β T ω t₁ t₂ j
  let B (j : Fin (ω.1.1 + 1)) := P_RW d l (segDur β ω.1 t₁ t₂ j.val)
  have hcont_eq : contProp d l β T ω t₁ t₂ = (L.map A).prod := by
    unfold contProp; rw [ite_eq_left hsim]
  have hPRW_eq : P_RW d l (t₂ - t₁) = (L.map B).prod := by
    rw [list_prod_P_RW]
    congr 1
    have hrev : (L.map fun j => segDur β ω.1 t₁ t₂ j.val).sum =
        ((List.finRange (ω.1.1 + 1)).map fun j => segDur β ω.1 t₁ t₂ j.val).sum := by
      dsimp only [L]; rw [List.map_reverse, List.sum_reverse]
    rw [hrev]
    have htot := sum_segDur_take hβ ht1 h12 ht2 hsim (ω.1.1 + 1) le_rfl
    rw [List.take_of_length_le (by simp), ringTime_last, max_eq_right (h12.trans ht2), min_eq_left ht2] at htot
    exact htot.symm
  let cT (k : ℕ) : ℝ := min t₂ (max t₁ (ringTime β ω.1 k))
  let Fdiff (Blk : Finset (X d l)) (u : ℝ) : ℝ :=
    ∑ e : E d l, if e.1 ∈ Blk ∨ tip e ∈ Blk
      then 2 * (P_RW d l (u - t₁) e.1 x + P_RW d l (u - t₁) (tip e) x) else 0
  have hFdiff_cont (Blk : Finset (X d l)) : Continuous (Fdiff Blk) := by
    refine continuous_finset_sum_hrc Finset.univ _ fun e _ => ?_
    by_cases h : e.1 ∈ Blk ∨ tip e ∈ Blk
    · simp only [ite_eq_left h]
      have hPRW_cont (z : X d l) : Continuous (fun u : ℝ => P_RW d l (u - t₁) z x) := by
        have hc := (continuous_matExp_mulVec (holeLap d l ∅) (deltaX x)).comp
          (continuous_id.sub (continuous_const (y := t₁)))
        exact ((continuous_apply z).comp hc).congr fun u => mulVec_deltaX (P_RW d l (u - t₁)) x z
      exact continuous_const.mul ((hPRW_cont e.1).add (hPRW_cont (tip e)))
    · simp only [ite_eq_right h]; exact continuous_const
  let diffInt (j : Fin (ω.1.1 + 1)) : ℝ :=
    ∫ u in (cT j.val)..(cT (j.val + 1)), Fdiff (segBlocked d l T ω j.val) u
  let jumpBd (j : Fin (ω.1.1 + 1)) : ℝ :=
    if h : j.val < ω.1.1 then
      if t₁ < ω.1.2.1 ⟨j.val, h⟩ ∧ ω.1.2.1 ⟨j.val, h⟩ ≤ t₂ ∧ isExposedRing d l T ω ⟨j.val, h⟩
      then 2 * (P_RW d l (ω.1.2.1 ⟨j.val, h⟩ - t₁) (ω.1.2.2 ⟨j.val, h⟩).1 x +
        P_RW d l (ω.1.2.1 ⟨j.val, h⟩ - t₁) (tip (ω.1.2.2 ⟨j.val, h⟩)) x) else 0
    else 0
  have hstep (j : Fin (ω.1.1 + 1)) (tl : List (Fin (ω.1.1 + 1))) (hsuf : (j :: tl) <:+ L) :
      l1Norm ((A j - B j).mulVec ((tl.map B).prod.mulVec (deltaX x))) ≤ diffInt j + jumpBd j := by
    have htl := suffix_finRange_reverse_eq hsuf
    have htl_prod : (tl.map B).prod = P_RW d l (cT j.val - t₁) := by
      rw [htl, list_prod_P_RW]
      congr 1
      rw [List.map_reverse, List.sum_reverse]
      exact sum_segDur_take hβ ht1 h12 ht2 hsim j.val j.isLt.le
    rw [htl_prod]
    have hcT_le : cT j.val ≤ cT (j.val + 1) := by
      have hr := ringTime_mono hβ hsim (Nat.le_succ j.val) j.isLt
      exact min_le_min_left t₂ (max_le_max_left t₁ hr)
    have hdur_eq : segDur β ω.1 t₁ t₂ j.val = cT (j.val + 1) - cT j.val := by
      have hr := ringTime_mono hβ hsim (Nat.le_succ j.val) j.isLt
      exact (clamp_ringTime_sub_eq_segDur h12 hr).symm
    have ht1_le_cT : t₁ ≤ cT j.val := le_min h12 (le_max_left _ _)
    let v_a : X d l → ℝ := (P_RW d l (cT j.val - t₁)).mulVec (deltaX x)
    let diffMat := matExp (segDur β ω.1 t₁ t₂ j.val • holeLap d l (segBlocked d l T ω j.val))
    let Jmat : Matrix (X d l) (X d l) ℝ :=
      if h : j.val < ω.1.1 then
        if t₁ < ω.1.2.1 ⟨j.val, h⟩ ∧ ω.1.2.1 ⟨j.val, h⟩ ≤ t₂
        then permMatX (jumpPerm d l T ω ⟨j.val, h⟩) else 1
      else 1
    have hA_eq : A j = Jmat * diffMat := by
      dsimp only [A, segStep, Jmat, diffMat]
      split_ifs <;> simp
    have hJ_ds : isDoublyStoch Jmat := by
      dsimp only [Jmat]; split_ifs
      · exact isDoublyStoch_permMatX _
      · exact isDoublyStoch_one
      · exact isDoublyStoch_one
    have hsplit : (A j - B j).mulVec v_a =
        (Jmat - 1).mulVec ((B j).mulVec v_a) + Jmat.mulVec ((diffMat - B j).mulVec v_a) := by
      rw [hA_eq]
      have hmat : Jmat * diffMat - B j = (Jmat - 1) * B j + Jmat * (diffMat - B j) := by
        simp [Matrix.sub_mul, Matrix.mul_sub]
      rw [hmat, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hsplit]
    have htri := l1Norm_add_le ((Jmat - 1).mulVec ((B j).mulVec v_a)) (Jmat.mulVec ((diffMat - B j).mulVec v_a))
    have hds := l1Norm_mulVec_le_of_isDoublyStoch hJ_ds ((diffMat - B j).mulVec v_a)
    -- Bound diffusion part via `l1Norm_matExp_holeLap_sub_P_RW_le` + `integral_comp_add_right`
    have hdiff_le : l1Norm ((diffMat - B j).mulVec v_a) ≤ diffInt j := by
      have hdu := l1Norm_matExp_holeLap_sub_P_RW_le (segBlocked d l T ω j.val)
        (τ := segDur β ω.1 t₁ t₂ j.val) (le_max_left 0 _) v_a
      refine hdu.trans ?_
      rw [hdur_eq]
      let g_u (u : ℝ) : ℝ :=
        l1Norm ((holeLap d l ∅ - holeLap d l (segBlocked d l T ω j.val)).mulVec
          ((P_RW d l (u - t₁)).mulVec (deltaX x)))
      have hg_cont : Continuous g_u := by
        unfold g_u l1Norm
        refine continuous_finset_sum_hrc Finset.univ _ fun z _ => Continuous.abs ?_
        have hc := (continuous_matExp_mulVec (holeLap d l ∅) (deltaX x)).comp
          (continuous_id.sub (continuous_const (y := t₁)))
        exact continuous_finset_sum_hrc Finset.univ _ fun w _ =>
          continuous_const.mul ((continuous_apply w).comp hc)
      have hsub_var : (∫ s in (0 : ℝ)..(cT (j.val + 1) - cT j.val),
            l1Norm ((holeLap d l ∅ - holeLap d l (segBlocked d l T ω j.val)).mulVec ((P_RW d l s).mulVec v_a))) =
          ∫ u in (cT j.val)..(cT (j.val + 1)), g_u u := by
        have hcomp := intervalIntegral.integral_comp_add_right g_u (a := 0) (b := cT (j.val + 1) - cT j.val) (cT j.val)
        have ha : 0 + cT j.val = cT j.val := zero_add _
        have hb : cT (j.val + 1) - cT j.val + cT j.val = cT (j.val + 1) := sub_add_cancel _ _
        rw [ha, hb] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun s _ => ?_
        dsimp only [g_u, v_a]
        rw [Matrix.mulVec_mulVec (deltaX x) (P_RW d l s), ← P_RW_add]
        have htime : s + (cT j.val - t₁) = (s + cT j.val) - t₁ := by ring
        rw [htime]
      rw [hsub_var]
      refine intervalIntegral.integral_mono_on hcT_le (hg_cont.intervalIntegrable _ _)
        ((hFdiff_cont _).intervalIntegrable _ _) fun u hu => ?_
      have hu_ge : 0 ≤ u - t₁ := by linarith [hu.1, ht1_le_cT]
      have hv_nn : ∀ w : X d l, 0 ≤ (P_RW d l (u - t₁)).mulVec (deltaX x) w := fun w => by
        rw [mulVec_deltaX]; exact (isDoublyStoch_P_RW hu_ge).1 w x
      refine (l1Norm_holeLap_diff_le (segBlocked d l T ω j.val) hv_nn).trans_eq ?_
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs
      · rw [mulVec_deltaX, mulVec_deltaX]
      · rfl
    -- Bound jump part via `l1Norm_permMatX_step_sub_one_le`
    have hjump_le : l1Norm ((Jmat - 1).mulVec ((B j).mulVec v_a)) ≤ jumpBd j := by
      have hBv : (B j).mulVec v_a = (P_RW d l (cT (j.val + 1) - t₁)).mulVec (deltaX x) := by
        dsimp only [B, v_a]
        rw [hdur_eq, Matrix.mulVec_mulVec, ← P_RW_add]
        have ht : cT (j.val + 1) - cT j.val + (cT j.val - t₁) = cT (j.val + 1) - t₁ := by ring
        rw [ht]
      rw [hBv]
      dsimp only [Jmat, jumpBd]
      by_cases hlt : j.val < ω.1.1
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        by_cases hwin : t₁ < ω.1.2.1 ⟨j.val, hlt⟩ ∧ ω.1.2.1 ⟨j.val, hlt⟩ ≤ t₂
        · rw [ite_eq_left hwin]
          have hcT_eq : cT (j.val + 1) = ω.1.2.1 ⟨j.val, hlt⟩ := by
            dsimp only [cT]
            rw [ringTime_succ_of_lt β ω.1 hlt, max_eq_right hwin.1.le, min_eq_right hwin.2]
          rw [hcT_eq]
          unfold jumpPerm
          by_cases hex : isExposedRing d l T ω ⟨j.val, hlt⟩
          · rw [ite_eq_left hex, ite_eq_left ⟨hwin.1, hwin.2, hex⟩]
            have hv_nn : ∀ w : X d l, 0 ≤ (P_RW d l (ω.1.2.1 ⟨j.val, hlt⟩ - t₁)).mulVec (deltaX x) w := fun w => by
              rw [mulVec_deltaX]; exact (isDoublyStoch_P_RW (sub_nonneg.mpr hwin.1.le)).1 w x
            refine (l1Norm_permMatX_step_sub_one_le (ω.1.2.2 ⟨j.val, hlt⟩) hv_nn).trans_eq ?_
            rw [mulVec_deltaX, mulVec_deltaX]
          · have hnot : ¬ (t₁ < ω.1.2.1 ⟨j.val, hlt⟩ ∧ ω.1.2.1 ⟨j.val, hlt⟩ ≤ t₂ ∧ isExposedRing d l T ω ⟨j.val, hlt⟩) :=
              fun h => hex h.2.2
            rw [ite_eq_right hex, ite_eq_right hnot, permMatX_one, sub_self, Matrix.zero_mulVec, l1Norm_zero]
        · have hnot : ¬ (t₁ < ω.1.2.1 ⟨j.val, hlt⟩ ∧ ω.1.2.1 ⟨j.val, hlt⟩ ≤ t₂ ∧ isExposedRing d l T ω ⟨j.val, hlt⟩) :=
            fun h => hwin ⟨h.1, h.2.1⟩
          rw [ite_eq_right hwin, ite_eq_right hnot, sub_self, Matrix.zero_mulVec, l1Norm_zero]
      · rw [dite_eq_right hlt, dite_eq_right hlt, sub_self, Matrix.zero_mulVec, l1Norm_zero]
    linarith only [htri, hds, hdiff_le, hjump_le]
  rw [hcont_eq, hPRW_eq]
  have hprod_bd := l1Norm_list_prod_sub_le A B (fun j => isDoublyStoch_segStep β T ω t₁ t₂ j)
    L (deltaX x) (fun j => diffInt j + jumpBd j) hstep
  have hsum_eq : (L.map fun j => diffInt j + jumpBd j).sum =
      (∑ j : Fin (ω.1.1 + 1), diffInt j) + (∑ j : Fin (ω.1.1 + 1), jumpBd j) := by
    dsimp only [L]
    rw [List.map_reverse, List.sum_reverse]
    have hfin (f : Fin (ω.1.1 + 1) → ℝ) : ((List.finRange (ω.1.1 + 1)).map f).sum = ∑ j : Fin (ω.1.1 + 1), f j := by
      rw [← Fin.sum_univ_def]
    rw [hfin, Finset.sum_add_distrib]
  have hdiff_glue : (∑ j : Fin (ω.1.1 + 1), diffInt j) =
      ∫ u in t₁..t₂, Fdiff (contBlockedAt d l T u ω) u :=
    glue_segBlocked_integral hβ ht1 h12 ht2 T hsim Fdiff hFdiff_cont
  have hjump_sum : (∑ j : Fin (ω.1.1 + 1), jumpBd j) =
      ∑ r : Fin ω.1.1, if t₁ < ω.1.2.1 r ∧ ω.1.2.1 r ≤ t₂ ∧ isExposedRing d l T ω r
        then 2 * (P_RW d l (ω.1.2.1 r - t₁) (ω.1.2.2 r).1 x + P_RW d l (ω.1.2.1 r - t₁) (tip (ω.1.2.2 r)) x) else 0 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : jumpBd (Fin.last ω.1.1) = 0 := by
      dsimp only [jumpBd, Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [jumpBd, Fin.val_castSucc]; rw [dite_eq_left r.isLt]
  rw [hsum_eq, hdiff_glue, hjump_sum] at hprod_bd
  exact hprod_bd

/-- Pointwise Duhamel `ℓ¹` comparison bound for `(contProp d l β T ω t₁ t₂)ᵀ - P_RW d l (t₂ - t₁)` on `simplex`. -/
lemma l1Norm_contProp_transpose_sub_P_RW_pointwise {d l : ℕ} {β t₁ t₂ : ℝ}
    (hβ : 0 < β) (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ β)
    (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)}
    (hsim : ω.1.2.1 ∈ simplex ω.1.1 β) (x : X d l) :
    l1Norm (((contProp d l β T ω t₁ t₂).transpose - P_RW d l (t₂ - t₁)).mulVec (deltaX x)) ≤
      (∫ u in t₁..t₂, ∑ e : E d l,
        if e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω
        then 2 * (P_RW d l (t₂ - u) e.1 x + P_RW d l (t₂ - u) (tip e) x) else 0) +
      (∑ r : Fin ω.1.1, if t₁ < ω.1.2.1 r ∧ ω.1.2.1 r ≤ t₂ ∧ isExposedRing d l T ω r
        then 2 * (P_RW d l (t₂ - ω.1.2.1 r) (ω.1.2.2 r).1 x + P_RW d l (t₂ - ω.1.2.1 r) (tip (ω.1.2.2 r)) x) else 0) := by
  let L := List.finRange (ω.1.1 + 1)
  let A (j : Fin (ω.1.1 + 1)) := (segStep d l β T ω t₁ t₂ j).transpose
  let B (j : Fin (ω.1.1 + 1)) := P_RW d l (segDur β ω.1 t₁ t₂ j.val)
  have hcont_eq : (contProp d l β T ω t₁ t₂).transpose = (L.map A).prod := by
    unfold contProp; rw [ite_eq_left hsim, list_prod_transpose, ← List.map_reverse,
      List.reverse_reverse, List.map_map]; rfl
  have hPRW_eq : P_RW d l (t₂ - t₁) = (L.map B).prod := by
    rw [list_prod_P_RW]
    congr 1
    have htot := sum_segDur_take hβ ht1 h12 ht2 hsim (ω.1.1 + 1) le_rfl
    rw [List.take_of_length_le (by simp), ringTime_last, max_eq_right (h12.trans ht2), min_eq_left ht2] at htot
    exact htot.symm
  let cT (k : ℕ) : ℝ := min t₂ (max t₁ (ringTime β ω.1 k))
  let Fdiff (Blk : Finset (X d l)) (u : ℝ) : ℝ :=
    ∑ e : E d l, if e.1 ∈ Blk ∨ tip e ∈ Blk
      then 2 * (P_RW d l (t₂ - u) e.1 x + P_RW d l (t₂ - u) (tip e) x) else 0
  have hFdiff_cont (Blk : Finset (X d l)) : Continuous (Fdiff Blk) := by
    refine continuous_finset_sum_hrc Finset.univ _ fun e _ => ?_
    by_cases h : e.1 ∈ Blk ∨ tip e ∈ Blk
    · simp only [ite_eq_left h]
      have hPRW_cont (z : X d l) : Continuous (fun u : ℝ => P_RW d l (t₂ - u) z x) := by
        have hc := (continuous_matExp_mulVec (holeLap d l ∅) (deltaX x)).comp
          ((continuous_const (y := t₂)).sub continuous_id)
        exact ((continuous_apply z).comp hc).congr fun u => mulVec_deltaX (P_RW d l (t₂ - u)) x z
      exact continuous_const.mul ((hPRW_cont e.1).add (hPRW_cont (tip e)))
    · simp only [ite_eq_right h]; exact continuous_const
  let diffInt (j : Fin (ω.1.1 + 1)) : ℝ :=
    ∫ u in (cT j.val)..(cT (j.val + 1)), Fdiff (segBlocked d l T ω j.val) u
  let jumpBd (j : Fin (ω.1.1 + 1)) : ℝ :=
    if h : j.val < ω.1.1 then
      if t₁ < ω.1.2.1 ⟨j.val, h⟩ ∧ ω.1.2.1 ⟨j.val, h⟩ ≤ t₂ ∧ isExposedRing d l T ω ⟨j.val, h⟩
      then 2 * (P_RW d l (t₂ - ω.1.2.1 ⟨j.val, h⟩) (ω.1.2.2 ⟨j.val, h⟩).1 x +
        P_RW d l (t₂ - ω.1.2.1 ⟨j.val, h⟩) (tip (ω.1.2.2 ⟨j.val, h⟩)) x) else 0
    else 0
  have hstep (j : Fin (ω.1.1 + 1)) (tl : List (Fin (ω.1.1 + 1))) (hsuf : (j :: tl) <:+ L) :
      l1Norm ((A j - B j).mulVec ((tl.map B).prod.mulVec (deltaX x))) ≤ diffInt j + jumpBd j := by
    have htl := suffix_finRange_eq hsuf
    have htl_prod : (tl.map B).prod = P_RW d l (t₂ - cT (j.val + 1)) := by
      rw [htl, list_prod_P_RW]
      congr 1
      exact sum_segDur_drop hβ ht1 h12 ht2 hsim (j.val + 1) j.isLt
    rw [htl_prod]
    have hcT_le : cT j.val ≤ cT (j.val + 1) := by
      have hr := ringTime_mono hβ hsim (Nat.le_succ j.val) j.isLt
      exact min_le_min_left t₂ (max_le_max_left t₁ hr)
    have hdur_eq : segDur β ω.1 t₁ t₂ j.val = cT (j.val + 1) - cT j.val := by
      have hr := ringTime_mono hβ hsim (Nat.le_succ j.val) j.isLt
      exact (clamp_ringTime_sub_eq_segDur h12 hr).symm
    have hcT_le_t2 : cT (j.val + 1) ≤ t₂ := min_le_left _ _
    let v_b : X d l → ℝ := (P_RW d l (t₂ - cT (j.val + 1))).mulVec (deltaX x)
    let diffMat := matExp (segDur β ω.1 t₁ t₂ j.val • holeLap d l (segBlocked d l T ω j.val))
    let Jmat : Matrix (X d l) (X d l) ℝ :=
      if h : j.val < ω.1.1 then
        if t₁ < ω.1.2.1 ⟨j.val, h⟩ ∧ ω.1.2.1 ⟨j.val, h⟩ ≤ t₂
        then permMatX (jumpPerm d l T ω ⟨j.val, h⟩) else 1
      else 1
    have hA_eq : A j = diffMat * Jmat := by
      dsimp only [A, segStep, Jmat, diffMat]
      split_ifs with hlt hwin
      · rw [Matrix.transpose_mul, matExp_holeLap_transpose, permMatX_jumpPerm_transpose]
      · rw [Matrix.one_mul, matExp_holeLap_transpose, Matrix.mul_one]
      · rw [matExp_holeLap_transpose, Matrix.mul_one]
    have hdiff_ds : isDoublyStoch diffMat := isDoublyStoch_matExp_holeLap _ (le_max_left 0 _)
    have hsplit : (A j - B j).mulVec v_b =
        (diffMat - B j).mulVec v_b + diffMat.mulVec ((Jmat - 1).mulVec v_b) := by
      rw [hA_eq]
      have hmat : diffMat * Jmat - B j = (diffMat - B j) + diffMat * (Jmat - 1) := by
        simp [Matrix.mul_sub]
      rw [hmat, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    rw [hsplit]
    have htri := l1Norm_add_le ((diffMat - B j).mulVec v_b) (diffMat.mulVec ((Jmat - 1).mulVec v_b))
    have hds := l1Norm_mulVec_le_of_isDoublyStoch hdiff_ds ((Jmat - 1).mulVec v_b)
    -- Bound diffusion part via `l1Norm_matExp_holeLap_sub_P_RW_le` + `integral_comp_sub_left`
    have hdiff_le : l1Norm ((diffMat - B j).mulVec v_b) ≤ diffInt j := by
      have hdu := l1Norm_matExp_holeLap_sub_P_RW_le (segBlocked d l T ω j.val)
        (τ := segDur β ω.1 t₁ t₂ j.val) (le_max_left 0 _) v_b
      refine hdu.trans ?_
      rw [hdur_eq]
      let g_u (u : ℝ) : ℝ :=
        l1Norm ((holeLap d l ∅ - holeLap d l (segBlocked d l T ω j.val)).mulVec
          ((P_RW d l (t₂ - u)).mulVec (deltaX x)))
      have hg_cont : Continuous g_u := by
        unfold g_u l1Norm
        refine continuous_finset_sum_hrc Finset.univ _ fun z _ => Continuous.abs ?_
        have hc := (continuous_matExp_mulVec (holeLap d l ∅) (deltaX x)).comp
          ((continuous_const (y := t₂)).sub continuous_id)
        exact continuous_finset_sum_hrc Finset.univ _ fun w _ =>
          continuous_const.mul ((continuous_apply w).comp hc)
      have hsub_var : (∫ s in (0 : ℝ)..(cT (j.val + 1) - cT j.val),
            l1Norm ((holeLap d l ∅ - holeLap d l (segBlocked d l T ω j.val)).mulVec ((P_RW d l s).mulVec v_b))) =
          ∫ u in (cT j.val)..(cT (j.val + 1)), g_u u := by
        have hcomp := intervalIntegral.integral_comp_sub_left g_u (a := 0) (b := cT (j.val + 1) - cT j.val) (cT (j.val + 1))
        have ha : cT (j.val + 1) - (cT (j.val + 1) - cT j.val) = cT j.val := by ring
        have hb : cT (j.val + 1) - 0 = cT (j.val + 1) := sub_zero _
        rw [ha, hb] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun s _ => ?_
        dsimp only [g_u, v_b]
        rw [Matrix.mulVec_mulVec (deltaX x) (P_RW d l s), ← P_RW_add]
        have htime : s + (t₂ - cT (j.val + 1)) = t₂ - (cT (j.val + 1) - s) := by ring
        rw [htime]
      rw [hsub_var]
      refine intervalIntegral.integral_mono_on hcT_le (hg_cont.intervalIntegrable _ _)
        ((hFdiff_cont _).intervalIntegrable _ _) fun u hu => ?_
      have hu_ge : 0 ≤ t₂ - u := by linarith [hu.2, hcT_le_t2]
      have hv_nn : ∀ w : X d l, 0 ≤ (P_RW d l (t₂ - u)).mulVec (deltaX x) w := fun w => by
        rw [mulVec_deltaX]; exact (isDoublyStoch_P_RW hu_ge).1 w x
      refine (l1Norm_holeLap_diff_le (segBlocked d l T ω j.val) hv_nn).trans_eq ?_
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs
      · rw [mulVec_deltaX, mulVec_deltaX]
      · rfl
    -- Bound jump part via `l1Norm_permMatX_step_sub_one_le`
    have hjump_le : l1Norm ((Jmat - 1).mulVec v_b) ≤ jumpBd j := by
      dsimp only [v_b, Jmat, jumpBd]
      by_cases hlt : j.val < ω.1.1
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        by_cases hwin : t₁ < ω.1.2.1 ⟨j.val, hlt⟩ ∧ ω.1.2.1 ⟨j.val, hlt⟩ ≤ t₂
        · rw [ite_eq_left hwin]
          have hcT_eq : cT (j.val + 1) = ω.1.2.1 ⟨j.val, hlt⟩ := by
            dsimp only [cT]
            rw [ringTime_succ_of_lt β ω.1 hlt, max_eq_right hwin.1.le, min_eq_right hwin.2]
          rw [hcT_eq]
          unfold jumpPerm
          by_cases hex : isExposedRing d l T ω ⟨j.val, hlt⟩
          · rw [ite_eq_left hex, ite_eq_left ⟨hwin.1, hwin.2, hex⟩]
            have hv_nn : ∀ w : X d l, 0 ≤ (P_RW d l (t₂ - ω.1.2.1 ⟨j.val, hlt⟩)).mulVec (deltaX x) w := fun w => by
              rw [mulVec_deltaX]; exact (isDoublyStoch_P_RW (sub_nonneg.mpr hwin.2)).1 w x
            refine (l1Norm_permMatX_step_sub_one_le (ω.1.2.2 ⟨j.val, hlt⟩) hv_nn).trans_eq ?_
            rw [mulVec_deltaX, mulVec_deltaX]
          · have hnot : ¬ (t₁ < ω.1.2.1 ⟨j.val, hlt⟩ ∧ ω.1.2.1 ⟨j.val, hlt⟩ ≤ t₂ ∧ isExposedRing d l T ω ⟨j.val, hlt⟩) :=
              fun h => hex h.2.2
            rw [ite_eq_right hex, ite_eq_right hnot, permMatX_one, sub_self, Matrix.zero_mulVec, l1Norm_zero]
        · have hnot : ¬ (t₁ < ω.1.2.1 ⟨j.val, hlt⟩ ∧ ω.1.2.1 ⟨j.val, hlt⟩ ≤ t₂ ∧ isExposedRing d l T ω ⟨j.val, hlt⟩) :=
            fun h => hwin ⟨h.1, h.2.1⟩
          rw [ite_eq_right hwin, ite_eq_right hnot, sub_self, Matrix.zero_mulVec, l1Norm_zero]
      · rw [dite_eq_right hlt, dite_eq_right hlt, sub_self, Matrix.zero_mulVec, l1Norm_zero]
    linarith only [htri, hds, hdiff_le, hjump_le]
  rw [hcont_eq, hPRW_eq]
  have hprod_bd := l1Norm_list_prod_sub_le A B
    (fun j => isDoublyStoch_transpose (isDoublyStoch_segStep β T ω t₁ t₂ j))
    L (deltaX x) (fun j => diffInt j + jumpBd j) hstep
  have hsum_eq : (L.map fun j => diffInt j + jumpBd j).sum =
      (∑ j : Fin (ω.1.1 + 1), diffInt j) + (∑ j : Fin (ω.1.1 + 1), jumpBd j) := by
    dsimp only [L]
    rw [← Fin.sum_univ_def, Finset.sum_add_distrib]
  have hdiff_glue : (∑ j : Fin (ω.1.1 + 1), diffInt j) =
      ∫ u in t₁..t₂, Fdiff (contBlockedAt d l T u ω) u :=
    glue_segBlocked_integral hβ ht1 h12 ht2 T hsim Fdiff hFdiff_cont
  have hjump_sum : (∑ j : Fin (ω.1.1 + 1), jumpBd j) =
      ∑ r : Fin ω.1.1, if t₁ < ω.1.2.1 r ∧ ω.1.2.1 r ≤ t₂ ∧ isExposedRing d l T ω r
        then 2 * (P_RW d l (t₂ - ω.1.2.1 r) (ω.1.2.2 r).1 x + P_RW d l (t₂ - ω.1.2.1 r) (tip (ω.1.2.2 r)) x) else 0 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : jumpBd (Fin.last ω.1.1) = 0 := by
      dsimp only [jumpBd, Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [jumpBd, Fin.val_castSucc]; rw [dite_eq_left r.isLt]
  rw [hsum_eq, hdiff_glue, hjump_sum] at hprod_bd
  exact hprod_bd

/-- Fubini expectation bound for the time-integrated blocked-edge diffusion error. -/
private lemma integral_diffusion_blocked_le {d l : ℕ} (hd : 1 ≤ d) {β q t₁ t₂ C_pair : ℝ}
    (hβ : 0 < β) (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ β)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hCp : 0 ≤ C_pair) (T : Finset (X d l))
    (havoid : ∀ x : X d l, probAvoid d l β q {x} ≤ C_pair)
    (g : ℝ → X d l → ℝ) (hg_cont : ∀ w : X d l, Continuous (fun u => g u w))
    (hg_nn : ∀ u ∈ Set.Icc t₁ t₂, ∀ w : X d l, 0 ≤ g u w)
    (hg_sum : ∀ u ∈ Set.Icc t₁ t₂, (∑ w : X d l, g u w) ≤ 1) :
    let D (ω : TimedConf (E d l) × (X d l → Bool)) : ℝ :=
      ∫ u in t₁..t₂, ∑ e : E d l,
        if e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω
        then 2 * (g u e.1 + g u (tip e)) else 0
    Integrable D (jointMeasure d l β q) ∧
    (∫ ω, D ω ∂(jointMeasure d l β q)) ≤ 8 * (d : ℝ) * C_pair * (t₂ - t₁) := by
  intro D
  set μ := jointMeasure d l β q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβ.le hq0 hq1
  let ν_t : Measure ℝ := volume.restrict (Set.Ioc t₁ t₂)
  have : IsFiniteMeasure ν_t := ⟨by simp [ν_t, Real.volume_Ioc]⟩
  let φ (p : ℝ × (TimedConf (E d l) × (X d l → Bool))) : ℝ :=
    ∑ e : E d l, if e.1 ∈ contBlockedAt d l T p.1 p.2 ∨ tip e ∈ contBlockedAt d l T p.1 p.2
      then 2 * (g p.1 e.1 + g p.1 (tip e)) else 0
  have hφ_meas : Measurable φ := by
    have hmB := measurable_uncurry_contBlockedAt hd T
    refine Finset.measurable_sum Finset.univ fun e _ => ?_
    have hmSet : MeasurableSet {p : ℝ × (TimedConf (E d l) × (X d l → Bool)) |
        e.1 ∈ contBlockedAt d l T p.1 p.2 ∨ tip e ∈ contBlockedAt d l T p.1 p.2} := by
      have hpre : {p : ℝ × (TimedConf (E d l) × (X d l → Bool)) |
          e.1 ∈ contBlockedAt d l T p.1 p.2 ∨ tip e ∈ contBlockedAt d l T p.1 p.2} =
          (fun p : ℝ × (TimedConf (E d l) × (X d l → Bool)) => contBlockedAt d l T p.1 p.2) ⁻¹'
            {B : Finset (X d l) | e.1 ∈ B ∨ tip e ∈ B} := by
        ext p; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [hpre]; exact hmB MeasurableSet.of_discrete
    exact Measurable.ite hmSet
      (measurable_const.mul (((hg_cont e.1).measurable.comp measurable_fst).add
        ((hg_cont (tip e)).measurable.comp measurable_fst)))
      measurable_const
  have hφ_ae_bd : ∀ᵐ p ∂(ν_t.prod μ), ‖φ p‖ ≤ 4 * (d : ℝ) := by
    have hmem_t : ∀ᵐ p ∂(ν_t.prod μ), p.1 ∈ Set.Ioc t₁ t₂ :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem_t] with ⟨u, ω⟩ hu
    have hu_cc : u ∈ Set.Icc t₁ t₂ := ⟨hu.1.le, hu.2⟩
    have hnn : 0 ≤ φ (u, ω) := Finset.sum_nonneg fun e _ => by
      split_ifs
      · exact mul_nonneg zero_le_two (add_nonneg (hg_nn u hu_cc _) (hg_nn u hu_cc _))
      · exact le_rfl
    have hle : φ (u, ω) ≤ 4 * (d : ℝ) := by
      calc φ (u, ω)
          ≤ ∑ e : E d l, 2 * (g u e.1 + g u (tip e)) := Finset.sum_le_sum fun e _ => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg zero_le_two (add_nonneg (hg_nn u hu_cc _) (hg_nn u hu_cc _))
        _ = 2 * ∑ e : E d l, (g u e.1 + g u (tip e)) := (Finset.mul_sum _ _ _).symm
        _ = 4 * (d : ℝ) * ∑ w : X d l, g u w := by rw [sum_edges_add_tip]; ring
        _ ≤ 4 * (d : ℝ) * 1 := mul_le_mul_of_nonneg_left (hg_sum u hu_cc) (by positivity)
        _ = 4 * (d : ℝ) := mul_one _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle
  have hφ_int : Integrable φ (ν_t.prod μ) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable (4 * (d : ℝ)) hφ_ae_bd
  have hD_eq : D = fun ω => ∫ u, φ (u, ω) ∂ν_t := by
    funext ω; dsimp only [D, ν_t, φ]; exact intervalIntegral.integral_of_le h12
  have hD_int : Integrable D μ := by
    rw [hD_eq]; exact hφ_int.integral_prod_right
  refine ⟨hD_int, ?_⟩
  rw [hD_eq, ← MeasureTheory.integral_prod_symm φ hφ_int, MeasureTheory.integral_prod φ hφ_int]
  -- Bound the inner `μ`-integral for every `u ∈ Ioc t₁ t₂`!
  have hinner_le (u : ℝ) (hu : u ∈ Set.Ioc t₁ t₂) :
      (∫ ω, φ (u, ω) ∂μ) ≤ 8 * (d : ℝ) * C_pair := by
    have hu_cc : u ∈ Set.Icc t₁ t₂ := ⟨hu.1.le, hu.2⟩
    have hu0 : 0 ≤ u := ht1.trans hu.1.le
    have huβ : u ≤ β := hu.2.trans ht2
    have hterm_int (e : E d l) : Integrable (fun ω =>
        if e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω
        then 2 * (g u e.1 + g u (tip e)) else 0) μ := by
      have hmSet : MeasurableSet {ω | e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω} :=
        (measurable_contBlockedAt T u) (MeasurableSet.of_discrete (s := {B : Finset (X d l) | e.1 ∈ B ∨ tip e ∈ B}))
      exact Integrable.of_bound (Measurable.ite hmSet measurable_const measurable_const).aestronglyMeasurable
        |2 * (g u e.1 + g u (tip e))| (Eventually.of_forall fun ω => by
          split_ifs
          · exact le_rfl
          · simp)
    have hsum_eq : (∫ ω, φ (u, ω) ∂μ) =
        ∑ e : E d l, ∫ ω, (if e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω
          then 2 * (g u e.1 + g u (tip e)) else 0) ∂μ :=
      integral_finset_sum_hrc Finset.univ _ fun e _ => hterm_int e
    rw [hsum_eq]
    have he_le (e : E d l) :
        (∫ ω, (if e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω
          then 2 * (g u e.1 + g u (tip e)) else 0) ∂μ) ≤
        (2 * C_pair) * (2 * (g u e.1 + g u (tip e))) := by
      let S_e : Set (TimedConf (E d l) × (X d l → Bool)) :=
        {ω | e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω}
      have hSe_meas : MeasurableSet S_e :=
        (measurable_contBlockedAt T u) (MeasurableSet.of_discrete (s := {B : Finset (X d l) | e.1 ∈ B ∨ tip e ∈ B}))
      have hind_eq : (fun ω => if e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω
            then 2 * (g u e.1 + g u (tip e)) else 0) =
          S_e.indicator (fun _ => 2 * (g u e.1 + g u (tip e))) := by
        funext ω; simp [S_e, Set.indicator]
      rw [hind_eq, integral_indicator_const _ hSe_meas, smul_eq_mul, Measure.real]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg zero_le_two (add_nonneg (hg_nn u hu_cc _) (hg_nn u hu_cc _)))
      have hsub : S_e ⊆ {ω | (({e.1} : Finset (X d l)) : Set (X d l)) ⊆ (contBlockedAt d l T u ω : Set (X d l))} ∪
          {ω | (({tip e} : Finset (X d l)) : Set (X d l)) ⊆ (contBlockedAt d l T u ω : Set (X d l))} := by
        intro ω hω; rcases hω with h1 | h2
        · left; intro z hz; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz; subst hz; exact h1
        · right; intro z hz; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz; subst hz; exact h2
      have hle1 := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (μ := μ) hsub)).trans
        ((ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
          (measure_union_le _ _)).trans_eq (ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)))
      have hb1 := (prob_contBlockedAt_le_probAvoid hu0 huβ hq0 hq1 T {e.1}).trans (havoid e.1)
      have hb2 := (prob_contBlockedAt_le_probAvoid hu0 huβ hq0 hq1 T {tip e}).trans (havoid (tip e))
      linarith only [hle1, hb1, hb2]
    calc (∑ e : E d l, ∫ ω, (if e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω
            then 2 * (g u e.1 + g u (tip e)) else 0) ∂μ)
        ≤ ∑ e : E d l, (2 * C_pair) * (2 * (g u e.1 + g u (tip e))) :=
          Finset.sum_le_sum fun e _ => he_le e
      _ = (4 * C_pair) * ∑ e : E d l, (g u e.1 + g u (tip e)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
      _ = 8 * (d : ℝ) * C_pair * ∑ w : X d l, g u w := by rw [sum_edges_add_tip]; ring
      _ ≤ 8 * (d : ℝ) * C_pair * 1 := mul_le_mul_of_nonneg_left (hg_sum u hu_cc) (by positivity)
      _ = 8 * (d : ℝ) * C_pair := mul_one _
  have hint_outer : Integrable (fun u => ∫ ω, φ (u, ω) ∂μ) ν_t := hφ_int.integral_prod_left
  have hle_const := integral_mono_ae hint_outer (integrable_const (8 * (d : ℝ) * C_pair))
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => hinner_le u hu)
  refine hle_const.trans_eq ?_
  rw [integral_const, Measure.real, smul_eq_mul]
  dsimp only [ν_t]
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr h12)]
  ring

/-- Expected `ℓ¹` comparison bound for `contProp d l β T ω t₁ t₂ - P_RW d l (t₂ - t₁)`. -/
theorem integral_l1Norm_contProp_sub_P_RW_le {d l : ℕ} (hd : 1 ≤ d) {β q t₁ t₂ C_pair : ℝ}
    (hβ : 0 < β) (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ β)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hCp : 0 ≤ C_pair) (T : Finset (X d l))
    (havoid : ∀ x : X d l, probAvoid d l β q {x} ≤ C_pair)
    (hrT_bd : ∀ e : E d l, rT d l β q {e.1, tip e} ≤ C_pair)
    (x : X d l) :
    (∫ ω, l1Norm ((contProp d l β T ω t₁ t₂ - P_RW d l (t₂ - t₁)).mulVec (deltaX x))
      ∂(jointMeasure d l β q)) ≤
      16 * (d : ℝ) * C_pair * (t₂ - t₁) := by
  set μ := jointMeasure d l β q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβ.le hq0 hq1
  let g (u : ℝ) (w : X d l) : ℝ := P_RW d l (u - t₁) w x
  have hg_cont (w : X d l) : Continuous (fun u => g u w) := by
    have hc := (continuous_matExp_mulVec (holeLap d l ∅) (deltaX x)).comp
      (continuous_id.sub (continuous_const (y := t₁)))
    exact ((continuous_apply w).comp hc).congr fun u => mulVec_deltaX (P_RW d l (u - t₁)) x w
  have hg_nn (u : ℝ) (hu : u ∈ Set.Icc t₁ t₂) (w : X d l) : 0 ≤ g u w :=
    (isDoublyStoch_P_RW (sub_nonneg.mpr hu.1)).1 w x
  have hg_sum (u : ℝ) (hu : u ∈ Set.Icc t₁ t₂) : (∑ w : X d l, g u w) ≤ 1 :=
    ((isDoublyStoch_P_RW (sub_nonneg.mpr hu.1)).2.2 x).le
  have ⟨hD_int, hD_le⟩ := integral_diffusion_blocked_le hd hβ ht1 h12 ht2 hq0 hq1 hCp T havoid
    g hg_cont hg_nn hg_sum
  let w_ring (u : ℝ) (e : E d l) : ℝ := 2 * (|g u e.1| + |g u (tip e)|)
  have hw_cont (e : E d l) : Continuous (fun u => w_ring u e) :=
    continuous_const.mul ((hg_cont e.1).abs.add (hg_cont (tip e)).abs)
  have hw_nn (u : ℝ) (e : E d l) : 0 ≤ w_ring u e := by dsimp only [w_ring]; positivity
  have ⟨hJ_int, hJ_le⟩ := integral_exposed_rings_le hβ ht1 h12 ht2 hq0 hq1 hCp T hrT_bd w_ring hw_cont hw_nn
  have hJ_eval : (2 * C_pair) * (∑ e : E d l, ∫ u in t₁..t₂, w_ring u e) = 8 * (d : ℝ) * C_pair * (t₂ - t₁) := by
    rw [← (intervalIntegral_finset_sum_hrc Finset.univ _ fun e _ => (hw_cont e).intervalIntegrable t₁ t₂).2]
    have hpt (u : ℝ) (hu : u ∈ Set.Icc t₁ t₂) : (∑ e : E d l, w_ring u e) = 4 * (d : ℝ) := by
      have heq : (∑ e : E d l, w_ring u e) = 2 * ∑ e : E d l, (g u e.1 + g u (tip e)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [w_ring]; rw [abs_of_nonneg (hg_nn u hu _), abs_of_nonneg (hg_nn u hu _)]
      rw [heq, sum_edges_add_tip, (isDoublyStoch_P_RW (sub_nonneg.mpr hu.1)).2.2 x]; ring
    have hint_eq : (∫ u in t₁..t₂, ∑ e : E d l, w_ring u e) = ∫ _u in t₁..t₂, (4 * (d : ℝ)) :=
      intervalIntegral.integral_congr fun u hu => by rw [Set.uIcc_of_le h12] at hu; exact hpt u hu
    rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hLHS_int : Integrable (fun ω => l1Norm ((contProp d l β T ω t₁ t₂ - P_RW d l (t₂ - t₁)).mulVec (deltaX x))) μ := by
    have hm : Measurable (fun ω => l1Norm ((contProp d l β T ω t₁ t₂ - P_RW d l (t₂ - t₁)).mulVec (deltaX x))) := by
      unfold l1Norm
      refine Finset.measurable_sum Finset.univ fun w _ => ?_
      have heq : (fun ω => |(contProp d l β T ω t₁ t₂ - P_RW d l (t₂ - t₁)).mulVec (deltaX x) w|) =
          fun ω => |contProp d l β T ω t₁ t₂ w x - P_RW d l (t₂ - t₁) w x| := by
        funext ω; rw [mulVec_deltaX, Matrix.sub_apply]
      rw [heq]
      exact ((measurable_contProp_entry β T t₁ t₂ w x).sub measurable_const).abs
    refine Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (l1Norm_nonneg _)]
    have htri := (l1Norm_add_le ((contProp d l β T ω t₁ t₂).mulVec (deltaX x))
      (-((P_RW d l (t₂ - t₁)).mulVec (deltaX x)))).trans_eq' (by rw [← sub_eq_add_neg, ← Matrix.sub_mulVec])
    rw [l1Norm_neg] at htri
    have h1 := l1Norm_mulVec_le_of_isDoublyStoch (isDoublyStoch_contProp β T ω t₁ t₂) (deltaX x)
    have h2 := l1Norm_mulVec_le_of_isDoublyStoch (isDoublyStoch_P_RW (sub_nonneg.mpr h12)) (deltaX x)
    have hdx : l1Norm (deltaX x) = 1 := by
      unfold l1Norm deltaX
      rw [Finset.sum_eq_single x]
      · simp
      · intro w _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith only [htri, h1, h2, hdx]
  have hsim_ae : ∀ᵐ ω ∂μ, ω.1.2.1 ∈ simplex ω.1.1 β :=
    Measure.quasiMeasurePreserving_fst.ae (simplex_ae_pois hβ.le)
  have hae_le : ∀ᵐ ω ∂μ,
      l1Norm ((contProp d l β T ω t₁ t₂ - P_RW d l (t₂ - t₁)).mulVec (deltaX x)) ≤
      (∫ u in t₁..t₂, ∑ e : E d l,
        if e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω
        then 2 * (g u e.1 + g u (tip e)) else 0) +
      (∑ r : Fin ω.1.1, if t₁ < ω.1.2.1 r ∧ ω.1.2.1 r ≤ t₂ ∧ isExposedRing d l T ω r
        then w_ring (ω.1.2.1 r) (ω.1.2.2 r) else 0) := by
    filter_upwards [hsim_ae] with ω hsim
    refine (l1Norm_contProp_sub_P_RW_pointwise hβ ht1 h12 ht2 T hsim x).trans ?_
    refine add_le_add le_rfl (Finset.sum_le_sum fun r _ => ?_)
    split_ifs with hr
    · have hu : ω.1.2.1 r ∈ Set.Icc t₁ t₂ := ⟨hr.1.le, hr.2.1⟩
      dsimp only [w_ring, g]
      rw [abs_of_nonneg (hg_nn _ hu _), abs_of_nonneg (hg_nn _ hu _)]
    · exact le_rfl
  have hint_le := integral_mono_ae hLHS_int (hD_int.add hJ_int) hae_le
  have hadd_eq := integral_add hD_int hJ_int
  change (∫ ω, l1Norm ((contProp d l β T ω t₁ t₂ - P_RW d l (t₂ - t₁)).mulVec (deltaX x)) ∂μ) ≤
      (∫ ω, (∫ u in t₁..t₂, ∑ e : E d l,
          if e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω
          then 2 * (g u e.1 + g u (tip e)) else 0) +
        (∑ r : Fin ω.1.1, if t₁ < ω.1.2.1 r ∧ ω.1.2.1 r ≤ t₂ ∧ isExposedRing d l T ω r
          then w_ring (ω.1.2.1 r) (ω.1.2.2 r) else 0) ∂μ) at hint_le
  linarith only [hint_le, hadd_eq, hD_le, hJ_le, hJ_eval]

/-- Expected `ℓ¹` comparison bound for `(contProp d l β T ω t₁ t₂)ᵀ - P_RW d l (t₂ - t₁)`. -/
theorem integral_l1Norm_contProp_transpose_sub_P_RW_le {d l : ℕ} (hd : 1 ≤ d) {β q t₁ t₂ C_pair : ℝ}
    (hβ : 0 < β) (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ β)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hCp : 0 ≤ C_pair) (T : Finset (X d l))
    (havoid : ∀ x : X d l, probAvoid d l β q {x} ≤ C_pair)
    (hrT_bd : ∀ e : E d l, rT d l β q {e.1, tip e} ≤ C_pair)
    (x : X d l) :
    (∫ ω, l1Norm (((contProp d l β T ω t₁ t₂).transpose - P_RW d l (t₂ - t₁)).mulVec (deltaX x))
      ∂(jointMeasure d l β q)) ≤
      16 * (d : ℝ) * C_pair * (t₂ - t₁) := by
  set μ := jointMeasure d l β q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβ.le hq0 hq1
  let g (u : ℝ) (w : X d l) : ℝ := P_RW d l (t₂ - u) w x
  have hg_cont (w : X d l) : Continuous (fun u => g u w) := by
    have hc := (continuous_matExp_mulVec (holeLap d l ∅) (deltaX x)).comp
      ((continuous_const (y := t₂)).sub continuous_id)
    exact ((continuous_apply w).comp hc).congr fun u => mulVec_deltaX (P_RW d l (t₂ - u)) x w
  have hg_nn (u : ℝ) (hu : u ∈ Set.Icc t₁ t₂) (w : X d l) : 0 ≤ g u w :=
    (isDoublyStoch_P_RW (sub_nonneg.mpr hu.2)).1 w x
  have hg_sum (u : ℝ) (hu : u ∈ Set.Icc t₁ t₂) : (∑ w : X d l, g u w) ≤ 1 :=
    ((isDoublyStoch_P_RW (sub_nonneg.mpr hu.2)).2.2 x).le
  have ⟨hD_int, hD_le⟩ := integral_diffusion_blocked_le hd hβ ht1 h12 ht2 hq0 hq1 hCp T havoid
    g hg_cont hg_nn hg_sum
  let w_ring (u : ℝ) (e : E d l) : ℝ := 2 * (|g u e.1| + |g u (tip e)|)
  have hw_cont (e : E d l) : Continuous (fun u => w_ring u e) :=
    continuous_const.mul ((hg_cont e.1).abs.add (hg_cont (tip e)).abs)
  have hw_nn (u : ℝ) (e : E d l) : 0 ≤ w_ring u e := by dsimp only [w_ring]; positivity
  have ⟨hJ_int, hJ_le⟩ := integral_exposed_rings_le hβ ht1 h12 ht2 hq0 hq1 hCp T hrT_bd w_ring hw_cont hw_nn
  have hJ_eval : (2 * C_pair) * (∑ e : E d l, ∫ u in t₁..t₂, w_ring u e) = 8 * (d : ℝ) * C_pair * (t₂ - t₁) := by
    rw [← (intervalIntegral_finset_sum_hrc Finset.univ _ fun e _ => (hw_cont e).intervalIntegrable t₁ t₂).2]
    have hpt (u : ℝ) (hu : u ∈ Set.Icc t₁ t₂) : (∑ e : E d l, w_ring u e) = 4 * (d : ℝ) := by
      have heq : (∑ e : E d l, w_ring u e) = 2 * ∑ e : E d l, (g u e.1 + g u (tip e)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [w_ring]; rw [abs_of_nonneg (hg_nn u hu _), abs_of_nonneg (hg_nn u hu _)]
      rw [heq, sum_edges_add_tip, (isDoublyStoch_P_RW (sub_nonneg.mpr hu.2)).2.2 x]; ring
    have hint_eq : (∫ u in t₁..t₂, ∑ e : E d l, w_ring u e) = ∫ _u in t₁..t₂, (4 * (d : ℝ)) :=
      intervalIntegral.integral_congr fun u hu => by rw [Set.uIcc_of_le h12] at hu; exact hpt u hu
    rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hLHS_int : Integrable (fun ω => l1Norm (((contProp d l β T ω t₁ t₂).transpose - P_RW d l (t₂ - t₁)).mulVec (deltaX x))) μ := by
    have hm : Measurable (fun ω => l1Norm (((contProp d l β T ω t₁ t₂).transpose - P_RW d l (t₂ - t₁)).mulVec (deltaX x))) := by
      unfold l1Norm
      refine Finset.measurable_sum Finset.univ fun w _ => ?_
      have heq : (fun ω => |((contProp d l β T ω t₁ t₂).transpose - P_RW d l (t₂ - t₁)).mulVec (deltaX x) w|) =
          fun ω => |contProp d l β T ω t₁ t₂ x w - P_RW d l (t₂ - t₁) w x| := by
        funext ω; rw [mulVec_deltaX, Matrix.sub_apply, Matrix.transpose_apply]
      rw [heq]
      exact ((measurable_contProp_entry β T t₁ t₂ x w).sub measurable_const).abs
    refine Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (l1Norm_nonneg _)]
    have htri := (l1Norm_add_le ((contProp d l β T ω t₁ t₂).transpose.mulVec (deltaX x))
      (-((P_RW d l (t₂ - t₁)).mulVec (deltaX x)))).trans_eq' (by rw [← sub_eq_add_neg, ← Matrix.sub_mulVec])
    rw [l1Norm_neg] at htri
    have h1 := l1Norm_mulVec_le_of_isDoublyStoch (isDoublyStoch_transpose (isDoublyStoch_contProp β T ω t₁ t₂)) (deltaX x)
    have h2 := l1Norm_mulVec_le_of_isDoublyStoch (isDoublyStoch_P_RW (sub_nonneg.mpr h12)) (deltaX x)
    have hdx : l1Norm (deltaX x) = 1 := by
      unfold l1Norm deltaX
      rw [Finset.sum_eq_single x]
      · simp
      · intro w _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith only [htri, h1, h2, hdx]
  have hsim_ae : ∀ᵐ ω ∂μ, ω.1.2.1 ∈ simplex ω.1.1 β :=
    Measure.quasiMeasurePreserving_fst.ae (simplex_ae_pois hβ.le)
  have hae_le : ∀ᵐ ω ∂μ,
      l1Norm (((contProp d l β T ω t₁ t₂).transpose - P_RW d l (t₂ - t₁)).mulVec (deltaX x)) ≤
      (∫ u in t₁..t₂, ∑ e : E d l,
        if e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω
        then 2 * (g u e.1 + g u (tip e)) else 0) +
      (∑ r : Fin ω.1.1, if t₁ < ω.1.2.1 r ∧ ω.1.2.1 r ≤ t₂ ∧ isExposedRing d l T ω r
        then w_ring (ω.1.2.1 r) (ω.1.2.2 r) else 0) := by
    filter_upwards [hsim_ae] with ω hsim
    refine (l1Norm_contProp_transpose_sub_P_RW_pointwise hβ ht1 h12 ht2 T hsim x).trans ?_
    refine add_le_add le_rfl (Finset.sum_le_sum fun r _ => ?_)
    split_ifs with hr
    · have hu : ω.1.2.1 r ∈ Set.Icc t₁ t₂ := ⟨hr.1.le, hr.2.1⟩
      dsimp only [w_ring, g]
      rw [abs_of_nonneg (hg_nn _ hu _), abs_of_nonneg (hg_nn _ hu _)]
    · exact le_rfl
  have hint_le := integral_mono_ae hLHS_int (hD_int.add hJ_int) hae_le
  have hadd_eq := integral_add hD_int hJ_int
  change (∫ ω, l1Norm (((contProp d l β T ω t₁ t₂).transpose - P_RW d l (t₂ - t₁)).mulVec (deltaX x)) ∂μ) ≤
      (∫ ω, (∫ u in t₁..t₂, ∑ e : E d l,
          if e.1 ∈ contBlockedAt d l T u ω ∨ tip e ∈ contBlockedAt d l T u ω
          then 2 * (g u e.1 + g u (tip e)) else 0) +
        (∑ r : Fin ω.1.1, if t₁ < ω.1.2.1 r ∧ ω.1.2.1 r ≤ t₂ ∧ isExposedRing d l T ω r
          then w_ring (ω.1.2.1 r) (ω.1.2.2 r) else 0) ∂μ) at hint_le
  linarith only [hint_le, hadd_eq, hD_le, hJ_le, hJ_eval]

private lemma measurable_contKernel_pow_entry {d l : ℕ} (β : ℝ) (T : Finset (X d l)) :
    ∀ (k : ℕ) (y x : X d l), Measurable fun ω => ((contKernel d l β T ω) ^ k) y x := by
  intro k; induction k with
  | zero =>
    intro y x; simp only [pow_zero]; exact measurable_const
  | succ k ih =>
    intro y x
    have heq : (fun ω => ((contKernel d l β T ω) ^ (k + 1)) y x) =
        fun ω => ∑ w : X d l, ((contKernel d l β T ω) ^ k) y w * contKernel d l β T ω w x := by
      funext ω; rw [pow_succ, Matrix.mul_apply]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun w _ =>
      (ih y w).mul (measurable_contKernel_entry β T w x)

private lemma isDoublyStoch_pow {d l : ℕ} {M : Matrix (X d l) (X d l) ℝ} (hM : isDoublyStoch M) :
    ∀ k : ℕ, isDoublyStoch (M ^ k) := by
  intro k; induction k with
  | zero => simpa using isDoublyStoch_one
  | succ k ih => rw [pow_succ]; exact isDoublyStoch_mul ih hM

/-- Expected `ℓ¹` comparison bound for `(contKernel d l β T ω) ^ j - P_RW d l (j * β)`. -/
theorem integral_l1Norm_contKernel_pow_sub_P_RW_le {d l : ℕ} (hd : 1 ≤ d) {β q C_pair : ℝ}
    (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hCp : 0 ≤ C_pair) (T : Finset (X d l))
    (havoid : ∀ x : X d l, probAvoid d l β q {x} ≤ C_pair)
    (hrT_bd : ∀ e : E d l, rT d l β q {e.1, tip e} ≤ C_pair) :
    ∀ (j : ℕ) (x : X d l),
      (∫ ω, l1Norm (((contKernel d l β T ω) ^ j - P_RW d l ((j : ℝ) * β)).mulVec (deltaX x))
        ∂(jointMeasure d l β q)) ≤
        16 * (d : ℝ) * C_pair * ((j : ℝ) * β) := by
  set μ := jointMeasure d l β q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβ.le hq0 hq1
  have hint_l1 (k : ℕ) (x : X d l) :
      Integrable (fun ω => l1Norm (((contKernel d l β T ω) ^ k - P_RW d l ((k : ℝ) * β)).mulVec (deltaX x))) μ := by
    have hm : Measurable (fun ω => l1Norm (((contKernel d l β T ω) ^ k - P_RW d l ((k : ℝ) * β)).mulVec (deltaX x))) := by
      unfold l1Norm
      refine Finset.measurable_sum Finset.univ fun w _ => ?_
      have heq : (fun ω => |((contKernel d l β T ω) ^ k - P_RW d l ((k : ℝ) * β)).mulVec (deltaX x) w|) =
          fun ω => |((contKernel d l β T ω) ^ k) w x - P_RW d l ((k : ℝ) * β) w x| := by
        funext ω; rw [mulVec_deltaX, Matrix.sub_apply]
      rw [heq]
      exact ((measurable_contKernel_pow_entry β T k w x).sub measurable_const).abs
    refine Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (l1Norm_nonneg _)]
    have htri := (l1Norm_add_le (((contKernel d l β T ω) ^ k).mulVec (deltaX x))
      (-((P_RW d l ((k : ℝ) * β)).mulVec (deltaX x)))).trans_eq' (by rw [← sub_eq_add_neg, ← Matrix.sub_mulVec])
    rw [l1Norm_neg] at htri
    have h1 := l1Norm_mulVec_le_of_isDoublyStoch (isDoublyStoch_pow (isDoublyStoch_contKernel β T ω) k) (deltaX x)
    have h2 := l1Norm_mulVec_le_of_isDoublyStoch (isDoublyStoch_P_RW (t := (k : ℝ) * β) (by positivity)) (deltaX x)
    have hdx : l1Norm (deltaX x) = 1 := by
      unfold l1Norm deltaX; rw [Finset.sum_eq_single x]
      · simp
      · intro w _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith only [htri, h1, h2, hdx]
  intro j; induction j with
  | zero =>
    intro x
    simp only [pow_zero, Nat.cast_zero, zero_mul, P_RW_zero, sub_self, Matrix.zero_mulVec,
      l1Norm_zero, integral_zero, mul_zero, le_rfl]
  | succ j ih =>
    intro x
    have hpt (ω : TimedConf (E d l) × (X d l → Bool)) :
        l1Norm (((contKernel d l β T ω) ^ (j + 1) - P_RW d l (((j + 1 : ℕ) : ℝ) * β)).mulVec (deltaX x)) ≤
        (∑ y : X d l, P_RW d l ((j : ℝ) * β) y x *
          l1Norm ((contKernel d l β T ω - P_RW d l β).mulVec (deltaX y))) +
        l1Norm (((contKernel d l β T ω) ^ j - P_RW d l ((j : ℝ) * β)).mulVec (deltaX x)) := by
      set K := contKernel d l β T ω
      have hPRW_succ : P_RW d l (((j + 1 : ℕ) : ℝ) * β) = P_RW d l β * P_RW d l ((j : ℝ) * β) := by
        rw [← P_RW_add]; congr 1; push_cast; ring
      have hmat : K ^ (j + 1) - P_RW d l (((j + 1 : ℕ) : ℝ) * β) =
          (K - P_RW d l β) * P_RW d l ((j : ℝ) * β) + K * (K ^ j - P_RW d l ((j : ℝ) * β)) := by
        rw [pow_succ', hPRW_succ]; simp [Matrix.sub_mul, Matrix.mul_sub]
      rw [hmat, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have htri := l1Norm_add_le ((K - P_RW d l β).mulVec ((P_RW d l ((j : ℝ) * β)).mulVec (deltaX x)))
        (K.mulVec ((K ^ j - P_RW d l ((j : ℝ) * β)).mulVec (deltaX x)))
      have hds := l1Norm_mulVec_le_of_isDoublyStoch (isDoublyStoch_contKernel β T ω)
        ((K ^ j - P_RW d l ((j : ℝ) * β)).mulVec (deltaX x))
      have hfirst : l1Norm ((K - P_RW d l β).mulVec ((P_RW d l ((j : ℝ) * β)).mulVec (deltaX x))) ≤
          ∑ y : X d l, P_RW d l ((j : ℝ) * β) y x * l1Norm ((K - P_RW d l β).mulVec (deltaX y)) := by
        have hvec : (K - P_RW d l β).mulVec ((P_RW d l ((j : ℝ) * β)).mulVec (deltaX x)) =
            fun z => ∑ y : X d l, (P_RW d l ((j : ℝ) * β) y x • (K - P_RW d l β).mulVec (deltaX y)) z := by
          funext z
          conv_lhs => rw [vec_eq_sum_deltaX ((P_RW d l ((j : ℝ) * β)).mulVec (deltaX x))]
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single y]
          · simp [deltaX]; ring
          · intro w _ hne; simp [deltaX, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hvec]
        refine (l1Norm_sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
        rw [l1Norm_smul, abs_of_nonneg ((isDoublyStoch_P_RW (by positivity)).1 y x)]
      linarith only [htri, hds, hfirst]
    have hsum_int : Integrable (fun ω =>
        ∑ y : X d l, P_RW d l ((j : ℝ) * β) y x *
          l1Norm ((contKernel d l β T ω - P_RW d l β).mulVec (deltaX y))) μ :=
      integrable_finset_sum_hrc Finset.univ _ fun y _ => by
        have h1 := hint_l1 1 y
        simp only [pow_one, Nat.cast_one, one_mul] at h1
        exact h1.const_mul _
    have hint_le := integral_mono (hint_l1 (j + 1) x) (hsum_int.add (hint_l1 j x)) hpt
    have hadd_eq := integral_add hsum_int (hint_l1 j x)
    have hsum_eq := integral_finset_sum_hrc Finset.univ
      (fun y ω => P_RW d l ((j : ℝ) * β) y x *
        l1Norm ((contKernel d l β T ω - P_RW d l β).mulVec (deltaX y)))
      fun y _ => by
        have h1 := hint_l1 1 y
        simp only [pow_one, Nat.cast_one, one_mul] at h1
        exact h1.const_mul _
    have h1step (y : X d l) :
        (∫ ω, l1Norm ((contKernel d l β T ω - P_RW d l β).mulVec (deltaX y)) ∂μ) ≤
          16 * (d : ℝ) * C_pair * β := by
      have h := integral_l1Norm_contProp_sub_P_RW_le hd hβ (t₁ := 0) (t₂ := β) le_rfl hβ.le le_rfl hq0 hq1 hCp T havoid hrT_bd y
      unfold contKernel; simpa only [sub_zero] using h
    have hfirst_int : (∑ y : X d l, ∫ ω, P_RW d l ((j : ℝ) * β) y x *
          l1Norm ((contKernel d l β T ω - P_RW d l β).mulVec (deltaX y)) ∂μ) ≤
        16 * (d : ℝ) * C_pair * β := by
      calc (∑ y : X d l, ∫ ω, P_RW d l ((j : ℝ) * β) y x *
              l1Norm ((contKernel d l β T ω - P_RW d l β).mulVec (deltaX y)) ∂μ)
          = ∑ y : X d l, P_RW d l ((j : ℝ) * β) y x *
              ∫ ω, l1Norm ((contKernel d l β T ω - P_RW d l β).mulVec (deltaX y)) ∂μ :=
            Finset.sum_congr rfl fun y _ => integral_const_mul _ _
        _ ≤ ∑ y : X d l, P_RW d l ((j : ℝ) * β) y x * (16 * (d : ℝ) * C_pair * β) :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (h1step y) ((isDoublyStoch_P_RW (by positivity)).1 y x)
        _ = (∑ y : X d l, P_RW d l ((j : ℝ) * β) y x) * (16 * (d : ℝ) * C_pair * β) :=
            (Finset.sum_mul _ _ _).symm
        _ = 16 * (d : ℝ) * C_pair * β := by
            rw [(isDoublyStoch_P_RW (by positivity)).2.2 x, one_mul]
    have hih := ih x
    have halg : 16 * (d : ℝ) * C_pair * β + 16 * (d : ℝ) * C_pair * ((j : ℝ) * β) =
        16 * (d : ℝ) * C_pair * (((j + 1 : ℕ) : ℝ) * β) := by push_cast; ring
    change (∫ ω, l1Norm (((contKernel d l β T ω) ^ (j + 1) - P_RW d l (((j + 1 : ℕ) : ℝ) * β)).mulVec (deltaX x)) ∂μ) ≤
      (∫ ω, (∑ y : X d l, P_RW d l ((j : ℝ) * β) y x *
          l1Norm ((contKernel d l β T ω - P_RW d l β).mulVec (deltaX y))) +
        l1Norm (((contKernel d l β T ω) ^ j - P_RW d l ((j : ℝ) * β)).mulVec (deltaX x)) ∂μ) at hint_le
    linarith only [hint_le, hadd_eq, hsum_eq, hfirst_int, hih, halg]

end L1Comparison

section PieceTwoDiag

/-- Entrywise bound on `killedProp u β x w` for ALL `w : X d l` (both blocked and unblocked!)
when `x ∈ T` and `badNashDur ≤ β / 100`. -/
private lemma killedProp_row_le_of_mem_T {d l : ℕ} {β A C_dec u : ℝ}
    (hβ : 1 ≤ β) (hu0 : 0 ≤ u) (hu_len : β / 3 ≤ β - u)
    (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)}
    (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    {x : X d l} (hxT : x ∈ T)
    (hdecay_single : ∀ (w y : X d l),
      w ∉ segBlocked d l T ω (segIdxLe ω.1 u) →
      y ∉ segBlocked d l T ω (segIdxLe ω.1 β) →
      killedProp d l β T ω x A u β y w ≤ C_dec * β ^ (-(d : ℝ) / 2))
    (hCdec : 0 ≤ C_dec) (w : X d l) :
    killedProp d l β T ω x A u β x w ≤ C_dec * β ^ (-(d : ℝ) / 2) := by
  have hβpos : 0 < β := by linarith
  have hx_not_blk0 : x ∉ contBlocked0 d l T ω :=
    contBlocked0_disjoint_T d l T ω hxT
  have hsegβ : segBlocked d l T ω (segIdxLe ω.1 β) = contBlocked0 d l T ω := by
    rw [segIdxLe_beta hsim]; exact segBlocked_last_eq_contBlocked0 d l T ω
  have hx_not_blkβ : x ∉ segBlocked d l T ω (segIdxLe ω.1 β) := by
    rwa [hsegβ]
  by_cases hw : w ∈ segBlocked d l T ω (segIdxLe ω.1 u)
  · have hvan : ∀ y ∈ segBlocked d l T ω (segIdxLe ω.1 β), deltaX x y = 0 := by
      intro y hy; dsimp only [deltaX]
      rw [ite_eq_right (fun h : y = x => hx_not_blkβ (h ▸ hy))]
    have h0 := killedProp_transpose_mulVec_vanishes_on_segBlocked hβpos T hsim x A hu0
      (by linarith) le_rfl hvan w hw
    rw [mulVec_deltaX, Matrix.transpose_apply] at h0
    rw [h0]; positivity
  · exact hdecay_single w x hw hx_not_blkβ

/-- Unified diagonal splitting bound for `E[((contProp u β * A_mat) x x)]` (`x ∈ T`). -/
private lemma diag_split_le {d l M_nash : ℕ} (hd : 1 ≤ d) {β q A C_pair C_dec c_exit δ_reg δ_G u t_A E_A : ℝ}
    (hβ : 1 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hCp : 0 ≤ C_pair) (hCdec : 0 ≤ C_dec)
    (hu0 : 0 ≤ u) (hu_len : β / 3 ≤ β - u) (htA : β / 2 ≤ t_A)
    (T : Finset (X d l)) {x : X d l} (hxT : x ∈ T)
    (havoid : ∀ z : X d l, probAvoid d l β q {z} ≤ C_pair)
    (hrT_bd : ∀ e : E d l, rT d l β q {e.1, tip e} ≤ C_pair)
    (A_mat : (TimedConf (E d l) × (X d l → Bool)) → Matrix (X d l) (X d l) ℝ)
    (hA_meas : ∀ w : X d l, Measurable fun ω => A_mat ω w x)
    (hA_ds : ∀ ω, isDoublyStoch (A_mat ω))
    (hA_l1 : (∫ ω, l1Norm ((A_mat ω - P_RW d l t_A).mulVec (deltaX x)) ∂(jointMeasure d l β q)) ≤ E_A)
    (hexit : (∫ ω, (∑ w : X d l, (contProp d l β T ω u β x w - killedProp d l β T ω x A u β x w))
      ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β))
    (hdecay : ∀ {ω : TimedConf (E d l) × (X d l → Bool)}, ω.1.2.1 ∈ simplex ω.1.1 β →
      badNashDur d l β T (liftAround d l 0 x) A M_nash ω ≤ β / 100 →
      ∀ (w y : X d l), w ∉ segBlocked d l T ω (segIdxLe ω.1 u) →
        y ∉ segBlocked d l T ω (segIdxLe ω.1 β) →
        killedProp d l β T ω x A u β y w ≤ C_dec * β ^ (-(d : ℝ) / 2))
    (hbadNash : (jointMeasure d l β q {ω | β / 100 < badNashDur d l β T (liftAround d l 0 x) A M_nash ω}).toReal ≤
      100 * (δ_reg + δ_G)) :
    (∫ ω, (contProp d l β T ω u β * A_mat ω) x x ∂(jointMeasure d l β q)) ≤
      P_RW d l ((β - u) + t_A) 0 0 +
      P_RW d l (β / 2) 0 0 * (16 * (d : ℝ) * C_pair * (β - u)) +
      C_dec * β ^ (-(d : ℝ) / 2) * E_A +
      2 * Real.exp (-c_exit * β) +
      200 * (δ_reg + δ_G) := by
  have hβpos : 0 < β := by linarith
  have huβ : u ≤ β := by linarith
  have htA0 : 0 ≤ t_A := by linarith
  set μ := jointMeasure d l β q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβpos.le hq0 hq1
  let badSet : Set (TimedConf (E d l) × (X d l → Bool)) :=
    {ω | β / 100 < badNashDur d l β T (liftAround d l 0 x) A M_nash ω}
  have hbad_meas : MeasurableSet badSet :=
    measurableSet_lt measurable_const (measurable_badNashDur d l β T (liftAround d l 0 x) A M_nash)
  -- Pointwise decomposition on `simplex`
  let T1 (ω : TimedConf (E d l) × (X d l → Bool)) : ℝ :=
    P_RW d l (β / 2) 0 0 *
      l1Norm (((contProp d l β T ω u β).transpose - P_RW d l (β - u)).mulVec (deltaX x))
  let T2 (ω : TimedConf (E d l) × (X d l → Bool)) : ℝ :=
    2 * ∑ w : X d l, (contProp d l β T ω u β x w - killedProp d l β T ω x A u β x w)
  let T3 (ω : TimedConf (E d l) × (X d l → Bool)) : ℝ :=
    C_dec * β ^ (-(d : ℝ) / 2) * l1Norm ((A_mat ω - P_RW d l t_A).mulVec (deltaX x))
  let T4 (ω : TimedConf (E d l) × (X d l → Bool)) : ℝ :=
    if ω ∈ badSet then 2 else 0
  have hsim_ae : ∀ᵐ ω ∂μ, ω.1.2.1 ∈ simplex ω.1.1 β :=
    Measure.quasiMeasurePreserving_fst.ae (simplex_ae_pois hβpos.le)
  have hpt_ae : ∀ᵐ ω ∂μ,
      (contProp d l β T ω u β * A_mat ω) x x ≤
        P_RW d l ((β - u) + t_A) 0 0 + T1 ω + T2 ω + T3 ω + T4 ω := by
    filter_upwards [hsim_ae] with ω hsim
    have hsplit : (contProp d l β T ω u β * A_mat ω) x x =
        P_RW d l ((β - u) + t_A) 0 0 +
        (∑ w : X d l, (contProp d l β T ω u β x w - P_RW d l (β - u) x w) * P_RW d l t_A w x) +
        (∑ w : X d l, (contProp d l β T ω u β x w - killedProp d l β T ω x A u β x w) *
          (A_mat ω w x - P_RW d l t_A w x)) +
        (∑ w : X d l, killedProp d l β T ω x A u β x w * (A_mat ω w x - P_RW d l t_A w x)) := by
      have hPRW_diag : (∑ w : X d l, P_RW d l (β - u) x w * P_RW d l t_A w x) =
          P_RW d l ((β - u) + t_A) 0 0 := by
        change (P_RW d l (β - u) * P_RW d l t_A) x x = _
        rw [← P_RW_add, P_RW_diag_eq]
      rw [Matrix.mul_apply, ← hPRW_diag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hsplit]
    -- Bound term 1 using `P_RW t_A w x ≤ P_RW t_A 0 0 ≤ P_RW (β/2) 0 0`
    have hle1 : (∑ w : X d l, (contProp d l β T ω u β x w - P_RW d l (β - u) x w) * P_RW d l t_A w x) ≤ T1 ω := by
      have hPRW_le (w : X d l) : P_RW d l t_A w x ≤ P_RW d l (β / 2) 0 0 :=
        (P_RW_le_diag htA0 x w).trans (P_RW_diag_antitone (by positivity) htA)
      have hP0_nn : 0 ≤ P_RW d l (β / 2) 0 0 := (isDoublyStoch_P_RW (by positivity)).1 0 0
      calc (∑ w : X d l, (contProp d l β T ω u β x w - P_RW d l (β - u) x w) * P_RW d l t_A w x)
          ≤ ∑ w : X d l, |contProp d l β T ω u β x w - P_RW d l (β - u) x w| * P_RW d l (β / 2) 0 0 :=
            Finset.sum_le_sum fun w _ => by
              have h1 := le_abs_self ((contProp d l β T ω u β x w - P_RW d l (β - u) x w) * P_RW d l t_A w x)
              rw [abs_mul, abs_of_nonneg ((isDoublyStoch_P_RW htA0).1 w x)] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left (hPRW_le w) (abs_nonneg _))
        _ = P_RW d l (β / 2) 0 0 * ∑ w : X d l, |contProp d l β T ω u β x w - P_RW d l (β - u) x w| := by
            rw [← Finset.sum_mul, mul_comm]
        _ = T1 ω := by
            dsimp only [T1, l1Norm]; congr 1
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [mulVec_deltaX, Matrix.sub_apply, Matrix.transpose_apply]
            have hsym := congrFun (congrFun (P_RW_transpose d l (β - u)) w) x
            simp only [Matrix.transpose_apply] at hsym
            rw [hsym]
    -- Bound term 2 using `0 ≤ contProp - killedProp` and `|A_mat w x - P_RW t_A w x| ≤ 2`
    have hle2 : (∑ w : X d l, (contProp d l β T ω u β x w - killedProp d l β T ω x A u β x w) *
        (A_mat ω w x - P_RW d l t_A w x)) ≤ T2 ω := by
      dsimp only [T2]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have hdiff_nn : 0 ≤ contProp d l β T ω u β x w - killedProp d l β T ω x A u β x w :=
        sub_nonneg.mpr ((killedProp_bounds d l β T ω x A u β).2 x w)
      have hA_le1 : A_mat ω w x ≤ 1 := by
        calc A_mat ω w x ≤ ∑ z : X d l, A_mat ω z x :=
              Finset.single_le_sum (fun z _ => (hA_ds ω).1 z x) (Finset.mem_univ w)
          _ = 1 := (hA_ds ω).2.2 x
      have hP_le1 : P_RW d l t_A w x ≤ 1 := by
        calc P_RW d l t_A w x ≤ ∑ z : X d l, P_RW d l t_A z x :=
              Finset.single_le_sum (fun z _ => (isDoublyStoch_P_RW htA0).1 z x) (Finset.mem_univ w)
          _ = 1 := (isDoublyStoch_P_RW htA0).2.2 x
      have hgap : A_mat ω w x - P_RW d l t_A w x ≤ 2 := by
        linarith [(hA_ds ω).1 w x, (isDoublyStoch_P_RW htA0).1 w x, hA_le1, hP_le1]
      nlinarith
    -- Bound term 3+4 by splitting on `ω ∈ badSet` vs `ω ∉ badSet`!
    have hle34 : (∑ w : X d l, killedProp d l β T ω x A u β x w * (A_mat ω w x - P_RW d l t_A w x)) ≤
        T3 ω + T4 ω := by
      by_cases hbad : ω ∈ badSet
      · have hT3_nn : 0 ≤ T3 ω := mul_nonneg (mul_nonneg hCdec (Real.rpow_nonneg hβpos.le _)) (l1Norm_nonneg _)
        have hT4_eq : T4 ω = 2 := ite_eq_left hbad
        have hbd2 : (∑ w : X d l, killedProp d l β T ω x A u β x w * (A_mat ω w x - P_RW d l t_A w x)) ≤ 2 := by
          calc (∑ w : X d l, killedProp d l β T ω x A u β x w * (A_mat ω w x - P_RW d l t_A w x))
              ≤ ∑ w : X d l, contProp d l β T ω u β x w * 2 := Finset.sum_le_sum fun w _ => by
                have hk_nn := (killedProp_bounds d l β T ω x A u β).1 x w
                have hk_le := (killedProp_bounds d l β T ω x A u β).2 x w
                have hA_le1 : A_mat ω w x ≤ 1 :=
                  (Finset.single_le_sum (fun z _ => (hA_ds ω).1 z x) (Finset.mem_univ w)).trans_eq ((hA_ds ω).2.2 x)
                have hgap : A_mat ω w x - P_RW d l t_A w x ≤ 2 := by
                  linarith [(isDoublyStoch_P_RW htA0).1 w x, hA_le1]
                exact (mul_le_mul_of_nonneg_left hgap hk_nn).trans (mul_le_mul_of_nonneg_right hk_le zero_le_two)
            _ = (∑ w : X d l, contProp d l β T ω u β x w) * 2 := (Finset.sum_mul _ _ _).symm
            _ = 2 := by rw [(isDoublyStoch_contProp β T ω u β).2.1 x, one_mul]
        linarith only [hT3_nn, hT4_eq, hbd2]
      · have hgood : badNashDur d l β T (liftAround d l 0 x) A M_nash ω ≤ β / 100 := not_lt.mp hbad
        have hT4_nn : 0 ≤ T4 ω := by dsimp only [T4]; rw [ite_eq_right hbad]
        have hrow (w : X d l) : killedProp d l β T ω x A u β x w ≤ C_dec * β ^ (-(d : ℝ) / 2) :=
          killedProp_row_le_of_mem_T hβ hu0 hu_len T hsim hxT (hdecay hsim hgood) hCdec w
        have hbd3 : (∑ w : X d l, killedProp d l β T ω x A u β x w * (A_mat ω w x - P_RW d l t_A w x)) ≤ T3 ω := by
          calc (∑ w : X d l, killedProp d l β T ω x A u β x w * (A_mat ω w x - P_RW d l t_A w x))
              ≤ ∑ w : X d l, (C_dec * β ^ (-(d : ℝ) / 2)) * |A_mat ω w x - P_RW d l t_A w x| :=
                Finset.sum_le_sum fun w _ => by
                  have h1 : killedProp d l β T ω x A u β x w * (A_mat ω w x - P_RW d l t_A w x) ≤
                      killedProp d l β T ω x A u β x w * |A_mat ω w x - P_RW d l t_A w x| :=
                    mul_le_mul_of_nonneg_left (le_abs_self _) ((killedProp_bounds d l β T ω x A u β).1 x w)
                  exact h1.trans (mul_le_mul_of_nonneg_right (hrow w) (abs_nonneg _))
            _ = (C_dec * β ^ (-(d : ℝ) / 2)) * ∑ w : X d l, |A_mat ω w x - P_RW d l t_A w x| :=
                (Finset.mul_sum _ _ _).symm
            _ = T3 ω := by
                dsimp only [T3, l1Norm]; congr 1
                refine Finset.sum_congr rfl fun w _ => by rw [mulVec_deltaX, Matrix.sub_apply]
        linarith only [hT4_nn, hbd3]
    linarith only [hle1, hle2, hle34]
  -- Integrability of LHS and T1..T4
  have hLHS_int : Integrable (fun ω => (contProp d l β T ω u β * A_mat ω) x x) μ := by
    have hm : Measurable (fun ω => (contProp d l β T ω u β * A_mat ω) x x) := by
      have heq : (fun ω => (contProp d l β T ω u β * A_mat ω) x x) =
          fun ω => ∑ w : X d l, contProp d l β T ω u β x w * A_mat ω w x := by
        funext ω; rw [Matrix.mul_apply]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun w _ =>
        (measurable_contProp_entry β T u β x w).mul (hA_meas w)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    have hds := isDoublyStoch_mul (isDoublyStoch_contProp β T ω u β) (hA_ds ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (hds.1 x x)]
    exact (Finset.single_le_sum (fun w _ => hds.1 x w) (Finset.mem_univ x)).trans_eq (hds.2.1 x)
  have hT1_int : Integrable T1 μ := by
    have hm : Measurable T1 := measurable_const.mul (Finset.measurable_sum Finset.univ fun w _ => by
      have heq : (fun ω => |((contProp d l β T ω u β).transpose - P_RW d l (β - u)).mulVec (deltaX x) w|) =
          fun ω => |contProp d l β T ω u β x w - P_RW d l (β - u) w x| := by
        funext ω; rw [mulVec_deltaX, Matrix.sub_apply, Matrix.transpose_apply]
      rw [heq]; exact ((measurable_contProp_entry β T u β x w).sub measurable_const).abs)
    refine Integrable.of_bound hm.aestronglyMeasurable (P_RW d l (β / 2) 0 0 * 2) (Eventually.of_forall fun ω => ?_)
    have hP0_nn : 0 ≤ P_RW d l (β / 2) 0 0 := (isDoublyStoch_P_RW (by positivity)).1 0 0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hP0_nn (l1Norm_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ hP0_nn
    have htri := (l1Norm_add_le ((contProp d l β T ω u β).transpose.mulVec (deltaX x))
      (-((P_RW d l (β - u)).mulVec (deltaX x)))).trans_eq' (by rw [← sub_eq_add_neg, ← Matrix.sub_mulVec])
    rw [l1Norm_neg] at htri
    have h1 := l1Norm_mulVec_le_of_isDoublyStoch (isDoublyStoch_transpose (isDoublyStoch_contProp β T ω u β)) (deltaX x)
    have h2 := l1Norm_mulVec_le_of_isDoublyStoch (isDoublyStoch_P_RW (sub_nonneg.mpr huβ)) (deltaX x)
    have hdx : l1Norm (deltaX x) = 1 := by
      unfold l1Norm deltaX; rw [Finset.sum_eq_single x]
      · simp
      · intro w _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith only [htri, h1, h2, hdx]
  have hT2_int : Integrable T2 μ := by
    have hm : Measurable T2 := measurable_const.mul (Finset.measurable_sum Finset.univ fun w _ =>
      (measurable_contProp_entry β T u β x w).sub (measurable_killedProp_entry β T x A u β x w))
    refine Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun ω => ?_)
    have hnn : 0 ≤ T2 ω := mul_nonneg zero_le_two (Finset.sum_nonneg fun w _ =>
      sub_nonneg.mpr ((killedProp_bounds d l β T ω x A u β).2 x w))
    have hle : T2 ω ≤ 2 := by
      dsimp only [T2]
      have h1 : (∑ w : X d l, (contProp d l β T ω u β x w - killedProp d l β T ω x A u β x w)) ≤ 1 := by
        calc (∑ w : X d l, (contProp d l β T ω u β x w - killedProp d l β T ω x A u β x w))
            ≤ ∑ w : X d l, contProp d l β T ω u β x w := Finset.sum_le_sum fun w _ =>
              sub_le_self _ ((killedProp_bounds d l β T ω x A u β).1 x w)
          _ = 1 := (isDoublyStoch_contProp β T ω u β).2.1 x
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle
  have hT3_int : Integrable T3 μ := by
    have hm : Measurable T3 := measurable_const.mul (Finset.measurable_sum Finset.univ fun w _ => by
      have heq : (fun ω => |(A_mat ω - P_RW d l t_A).mulVec (deltaX x) w|) =
          fun ω => |A_mat ω w x - P_RW d l t_A w x| := by
        funext ω; rw [mulVec_deltaX, Matrix.sub_apply]
      rw [heq]; exact ((hA_meas w).sub measurable_const).abs)
    refine Integrable.of_bound hm.aestronglyMeasurable (C_dec * β ^ (-(d : ℝ) / 2) * 2) (Eventually.of_forall fun ω => ?_)
    have hCnn : 0 ≤ C_dec * β ^ (-(d : ℝ) / 2) := mul_nonneg hCdec (Real.rpow_nonneg hβpos.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCnn (l1Norm_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ hCnn
    have htri := (l1Norm_add_le ((A_mat ω).mulVec (deltaX x))
      (-((P_RW d l t_A).mulVec (deltaX x)))).trans_eq' (by rw [← sub_eq_add_neg, ← Matrix.sub_mulVec])
    rw [l1Norm_neg] at htri
    have h1 := l1Norm_mulVec_le_of_isDoublyStoch (hA_ds ω) (deltaX x)
    have h2 := l1Norm_mulVec_le_of_isDoublyStoch (isDoublyStoch_P_RW htA0) (deltaX x)
    have hdx : l1Norm (deltaX x) = 1 := by
      unfold l1Norm deltaX; rw [Finset.sum_eq_single x]
      · simp
      · intro w _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith only [htri, h1, h2, hdx]
  have hT4_int : Integrable T4 μ :=
    Integrable.of_bound (Measurable.ite hbad_meas measurable_const measurable_const).aestronglyMeasurable 2
      (Eventually.of_forall fun ω => by dsimp only [T4]; split_ifs <;> norm_num)
  -- Integrate and combine!
  have hi01 : Integrable (fun ω => P_RW d l ((β - u) + t_A) 0 0 + T1 ω) μ :=
    (integrable_const _).add hT1_int
  have hi012 : Integrable (fun ω => P_RW d l ((β - u) + t_A) 0 0 + T1 ω + T2 ω) μ :=
    hi01.add hT2_int
  have hi0123 : Integrable (fun ω => P_RW d l ((β - u) + t_A) 0 0 + T1 ω + T2 ω + T3 ω) μ :=
    hi012.add hT3_int
  have hrhs_int : Integrable (fun ω => P_RW d l ((β - u) + t_A) 0 0 + T1 ω + T2 ω + T3 ω + T4 ω) μ :=
    hi0123.add hT4_int
  have hint_le := integral_mono_ae hLHS_int hrhs_int hpt_ae
  have ha4 := integral_add hi0123 hT4_int
  have ha3 := integral_add hi012 hT3_int
  have ha2 := integral_add hi01 hT2_int
  have ha1 := integral_add (integrable_const (P_RW d l ((β - u) + t_A) 0 0)) hT1_int
  have ha0 : (∫ _ω, P_RW d l ((β - u) + t_A) 0 0 ∂μ) = P_RW d l ((β - u) + t_A) 0 0 := by
    rw [integral_const, probReal_univ, one_smul]
  have hI1 : (∫ ω, T1 ω ∂μ) ≤ P_RW d l (β / 2) 0 0 * (16 * (d : ℝ) * C_pair * (β - u)) := by
    dsimp only [T1]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_l1Norm_contProp_transpose_sub_P_RW_le hd hβpos hu0 huβ le_rfl hq0 hq1 hCp T havoid hrT_bd x)
      ((isDoublyStoch_P_RW (by positivity)).1 0 0)
  have hI2 : (∫ ω, T2 ω ∂μ) ≤ 2 * Real.exp (-c_exit * β) := by
    dsimp only [T2]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hexit zero_le_two
  have hI3 : (∫ ω, T3 ω ∂μ) ≤ C_dec * β ^ (-(d : ℝ) / 2) * E_A := by
    dsimp only [T3]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hA_l1 (mul_nonneg hCdec (Real.rpow_nonneg hβpos.le _))
  have hI4 : (∫ ω, T4 ω ∂μ) ≤ 200 * (δ_reg + δ_G) := by
    have hind : T4 = badSet.indicator (fun _ => (2 : ℝ)) := by
      funext ω; simp [T4, Set.indicator]
    rw [hind, integral_indicator_const _ hbad_meas, smul_eq_mul, Measure.real]
    linarith only [hbadNash]
  linarith only [hint_le, ha4, ha3, ha2, ha1, ha0, hI1, hI2, hI3, hI4]

/-- **Piece (ii) (Multi-period Diagonal Bound)**: for EVERY `j ≥ 1` and `x ∈ T`,
`E[((contKernel ^ j) x x)] ≤ P_RW (j * β) 0 0 + P_RW (β/2) 0 0 * (16 d C_pair β)
  + C_dec β^(-d/2) * (16 d C_pair j β) + 2 exp(-c_exit β) + 200 (δ_reg + δ_G)`. -/
theorem diag_multiperiod_le {d l M_nash : ℕ} (hd : 1 ≤ d) {β q A C_pair C_dec c_exit δ_reg δ_G : ℝ}
    (hβ : 1 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hCp : 0 ≤ C_pair) (hCdec : 0 ≤ C_dec)
    (T : Finset (X d l)) {x : X d l} (hxT : x ∈ T)
    (havoid : ∀ z : X d l, probAvoid d l β q {z} ≤ C_pair)
    (hrT_bd : ∀ e : E d l, rT d l β q {e.1, tip e} ≤ C_pair)
    (hexit : ∀ u : ℝ, 0 ≤ u → u ≤ β →
      (∫ ω, (∑ w : X d l, (contProp d l β T ω u β x w - killedProp d l β T ω x A u β x w))
        ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β))
    (hdecay : ∀ {ω : TimedConf (E d l) × (X d l → Bool)}, ω.1.2.1 ∈ simplex ω.1.1 β →
      badNashDur d l β T (liftAround d l 0 x) A M_nash ω ≤ β / 100 →
      ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → β / 3 ≤ t₂ - t₁ → t₂ ≤ β →
      ∀ (w y : X d l), w ∉ segBlocked d l T ω (segIdxLe ω.1 t₁) →
        y ∉ segBlocked d l T ω (segIdxLe ω.1 t₂) →
        killedProp d l β T ω x A t₁ t₂ y w ≤ C_dec * β ^ (-(d : ℝ) / 2))
    (hbadNash : (jointMeasure d l β q {ω | β / 100 < badNashDur d l β T (liftAround d l 0 x) A M_nash ω}).toReal ≤
      100 * (δ_reg + δ_G))
    {j : ℕ} (hj : 1 ≤ j) :
    (∫ ω, ((contKernel d l β T ω) ^ j) x x ∂(jointMeasure d l β q)) ≤
      P_RW d l ((j : ℝ) * β) 0 0 +
      P_RW d l (β / 2) 0 0 * (16 * (d : ℝ) * C_pair * β) +
      C_dec * β ^ (-(d : ℝ) / 2) * (16 * (d : ℝ) * C_pair * ((j : ℝ) * β)) +
      2 * Real.exp (-c_exit * β) +
      200 * (δ_reg + δ_G) := by
  have hβpos : 0 < β := by linarith
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  by_cases hj1 : j = 1
  · subst hj1
    have hmul (ω : TimedConf (E d l) × (X d l → Bool)) :
        ((contKernel d l β T ω) ^ 1) x x = (contProp d l β T ω (β / 2) β * contProp d l β T ω 0 (β / 2)) x x := by
      rw [pow_one]; unfold contKernel
      rw [contProp_mul hβpos T ω le_rfl (by linarith) (by linarith) le_rfl]
    simp_rw [hmul]
    have hbd := diag_split_le (M_nash := M_nash) hd hβ hq0 hq1 hCp hCdec (u := β / 2) (t_A := β / 2)
      (E_A := 16 * (d : ℝ) * C_pair * (β / 2)) (by linarith) (by linarith) le_rfl T hxT havoid hrT_bd
      (fun ω => contProp d l β T ω 0 (β / 2))
      (fun w => measurable_contProp_entry β T 0 (β / 2) w x)
      (fun ω => isDoublyStoch_contProp β T ω 0 (β / 2))
      (by
        have h := integral_l1Norm_contProp_sub_P_RW_le hd hβpos (t₁ := 0) (t₂ := β / 2)
          le_rfl (by linarith) (by linarith) hq0 hq1 hCp T havoid hrT_bd x
        simpa only [sub_zero] using h)
      (hexit (β / 2) (by linarith) (by linarith))
      (fun hsim hgood w y hw hy => hdecay hsim hgood (by linarith) (by linarith) le_rfl w y hw hy)
      hbadNash
    have htime : β - β / 2 + β / 2 = ((1 : ℕ) : ℝ) * β := by simp only [Nat.cast_one, one_mul]; ring
    rw [htime] at hbd
    have hP0_nn : 0 ≤ P_RW d l (β / 2) 0 0 := (isDoublyStoch_P_RW (by positivity)).1 0 0
    have h1 : P_RW d l (β / 2) 0 0 * (16 * (d : ℝ) * C_pair * (β - β / 2)) ≤
        P_RW d l (β / 2) 0 0 * (16 * (d : ℝ) * C_pair * β) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hP0_nn
    have h2 : C_dec * β ^ (-(d : ℝ) / 2) * (16 * (d : ℝ) * C_pair * (β / 2)) ≤
        C_dec * β ^ (-(d : ℝ) / 2) * (16 * (d : ℝ) * C_pair * (((1 : ℕ) : ℝ) * β)) :=
      mul_le_mul_of_nonneg_left
        (by simp only [Nat.cast_one, one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (mul_nonneg hCdec (Real.rpow_nonneg hβpos.le _))
    linarith only [hbd, h1, h2]
  · have hj2 : 2 ≤ j := by omega
    have hmul (ω : TimedConf (E d l) × (X d l → Bool)) :
        ((contKernel d l β T ω) ^ j) x x =
          (contProp d l β T ω 0 β * (contKernel d l β T ω) ^ (j - 1)) x x := by
      have hpow : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hpow, pow_succ']
      rfl
    simp_rw [hmul]
    have htA_ge : β / 2 ≤ (((j - 1 : ℕ) : ℝ) * β) := by
      have h1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - 1)
      nlinarith
    have hbd := diag_split_le (M_nash := M_nash) hd hβ hq0 hq1 hCp hCdec (u := 0) (t_A := ((j - 1 : ℕ) : ℝ) * β)
      (E_A := 16 * (d : ℝ) * C_pair * (((j - 1 : ℕ) : ℝ) * β)) le_rfl (by linarith) htA_ge T hxT havoid hrT_bd
      (fun ω => (contKernel d l β T ω) ^ (j - 1))
      (fun w => measurable_contKernel_pow_entry β T (j - 1) w x)
      (fun ω => isDoublyStoch_pow (isDoublyStoch_contKernel β T ω) (j - 1))
      (integral_l1Norm_contKernel_pow_sub_P_RW_le hd hβpos hq0 hq1 hCp T havoid hrT_bd (j - 1) x)
      (hexit 0 le_rfl hβpos.le)
      (fun hsim hgood w y hw hy => hdecay hsim hgood le_rfl (by linarith) le_rfl w y hw hy)
      hbadNash
    have htime : β - 0 + ((j - 1 : ℕ) : ℝ) * β = (j : ℝ) * β := by
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub hj, Nat.cast_one]
      rw [hcast]; ring
    rw [htime, sub_zero] at hbd
    have hle_j : 16 * (d : ℝ) * C_pair * (((j - 1 : ℕ) : ℝ) * β) ≤
        16 * (d : ℝ) * C_pair * ((j : ℝ) * β) := by
      have hcast : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
      have hfac : 0 ≤ 16 * (d : ℝ) * C_pair * β := by positivity
      have h1 : 16 * (d : ℝ) * C_pair * (((j - 1 : ℕ) : ℝ) * β) =
          (16 * (d : ℝ) * C_pair * β) * ((j - 1 : ℕ) : ℝ) := by ring
      have h2 : 16 * (d : ℝ) * C_pair * ((j : ℝ) * β) =
          (16 * (d : ℝ) * C_pair * β) * (j : ℝ) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hcast hfac
    have h2 := mul_le_mul_of_nonneg_left hle_j (mul_nonneg hCdec (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2)))
    linarith only [hbd, h2]

end PieceTwoDiag

end TothSubDust
