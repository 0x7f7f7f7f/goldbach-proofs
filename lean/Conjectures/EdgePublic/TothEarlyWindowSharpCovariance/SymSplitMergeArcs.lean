import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeGaps

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeArcs

open Finset BigOperators Equiv
open scoped Classical
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeGaps


/-! ## Section 1: Descending Ranks `descRank`, Multiset Bounds, and Cycle Sum Identity -/

noncomputable def descRank (m : Multiset ℝ) (i : ℕ) : ℝ :=
  (m.sort (· ≥ ·)).getD i 0

lemma descRank_nonneg {m : Multiset ℝ} (hm : ∀ x ∈ m, 0 ≤ x) (i : ℕ) :
    0 ≤ descRank m i := by
  unfold descRank
  by_cases hi : i < (m.sort (· ≥ ·)).length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hm _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]

private lemma list_filter_length_eq_finset_card (L : List ℝ) (P : ℝ → Prop) [DecidablePred P] :
    (L.filter (fun x => decide (P x))).length =
      ((Finset.range L.length).filter (fun j => ∃ h : j < L.length, P L[j])).card := by
  have hfin : (L.filter (fun x => decide (P x))).length =
      ((List.finRange L.length).filter (fun j => decide (P L[j.val]))).length := by
    have hmap : L = (List.finRange L.length).map (fun j => L[j.val]) := by
      apply List.ext_getElem <;> simp
    conv_lhs => rw [hmap, List.filter_map, List.length_map]
    rfl
  rw [hfin, ← List.toFinset_card_of_nodup ((List.nodup_finRange L.length).filter _)]
  refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
  · intro j hj
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, j.isLt, hj⟩
  · intro _ _ _ _ h; exact Fin.ext h
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjr, _, hP⟩
    exact ⟨⟨j, Finset.mem_range.mp hjr⟩, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]; exact hP, rfl⟩

lemma descRank_gt_iff {m : Multiset ℝ} (_hm : ∀ x ∈ m, 0 ≤ x) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    t < descRank m i ↔ i < (m.filter (fun x => t < x)).card := by
  set L := m.sort (· ≥ ·)
  have hpw : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort m (· ≥ ·)
  have hcoe : (L : Multiset ℝ) = m := Multiset.sort_eq m (· ≥ ·)
  have hcard : (m.filter (fun x => t < x)).card = (L.filter (fun x => decide (t < x))).length := by
    rw [← hcoe, Multiset.filter_coe, Multiset.coe_card]
  rw [hcard, list_filter_length_eq_finset_card]
  unfold descRank; change t < L.getD i 0 ↔ _
  constructor
  · intro hlt
    have hi : i < L.length := by
      by_contra hge; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hlt; linarith
    rw [List.getD_eq_getElem _ _ hi] at hlt
    have hsub : Finset.range (i + 1) ⊆
        (Finset.range L.length).filter (fun j => ∃ h : j < L.length, t < L[j]) := fun j hj => by
      have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      rcases eq_or_lt_of_le hjle with rfl | hjlt
      · exact hlt
      · exact lt_of_lt_of_le hlt (List.pairwise_iff_getElem.mp hpw j i (by omega) hi hjlt)
    have hle := Finset.card_le_card hsub; rw [Finset.card_range] at hle; omega
  · intro hlt
    have hi : i < L.length := by
      have := Finset.card_le_card (Finset.filter_subset
        (fun j => ∃ h : j < L.length, t < L[j]) (Finset.range L.length))
      rw [Finset.card_range] at this; omega
    rw [List.getD_eq_getElem _ _ hi]
    by_contra hle; push Not at hle
    have hsub : (Finset.range L.length).filter (fun j => ∃ h : j < L.length, t < L[j]) ⊆
        Finset.range i := fun j hj => by
      rcases Finset.mem_filter.mp hj with ⟨hjr, _, hP⟩
      rw [Finset.mem_range]; by_contra hge
      have hij : i ≤ j := Nat.le_of_not_lt hge
      have hlj : L[j]'(Finset.mem_range.mp hjr) ≤ L[i]'hi := by
        rcases eq_or_lt_of_le hij with rfl | hltij
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hpw i j hi (Finset.mem_range.mp hjr) hltij
      linarith
    have hle2 := Finset.card_le_card hsub; rw [Finset.card_range] at hle2; omega

lemma descRank_ge_iff {m : Multiset ℝ} (_hm : ∀ x ∈ m, 0 ≤ x) {t : ℝ} (ht : 0 < t) (i : ℕ) :
    t ≤ descRank m i ↔ i < (m.filter (fun x => t ≤ x)).card := by
  set L := m.sort (· ≥ ·)
  have hpw : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort m (· ≥ ·)
  have hcoe : (L : Multiset ℝ) = m := Multiset.sort_eq m (· ≥ ·)
  have hcard : (m.filter (fun x => t ≤ x)).card = (L.filter (fun x => decide (t ≤ x))).length := by
    rw [← hcoe, Multiset.filter_coe, Multiset.coe_card]
  rw [hcard, list_filter_length_eq_finset_card]
  unfold descRank; change t ≤ L.getD i 0 ↔ _
  constructor
  · intro hle
    have hi : i < L.length := by
      by_contra hge; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hle; linarith
    rw [List.getD_eq_getElem _ _ hi] at hle
    have hsub : Finset.range (i + 1) ⊆
        (Finset.range L.length).filter (fun j => ∃ h : j < L.length, t ≤ L[j]) := fun j hj => by
      have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      rcases eq_or_lt_of_le hjle with rfl | hjlt
      · exact hle
      · exact hle.trans (List.pairwise_iff_getElem.mp hpw j i (by omega) hi hjlt)
    have h1 := Finset.card_le_card hsub; rw [Finset.card_range] at h1; omega
  · intro hlt
    have hi : i < L.length := by
      have := Finset.card_le_card (Finset.filter_subset
        (fun j => ∃ h : j < L.length, t ≤ L[j]) (Finset.range L.length))
      rw [Finset.card_range] at this; omega
    rw [List.getD_eq_getElem _ _ hi]
    by_contra hlt2; push Not at hlt2
    have hsub : (Finset.range L.length).filter (fun j => ∃ h : j < L.length, t ≤ L[j]) ⊆
        Finset.range i := fun j hj => by
      rcases Finset.mem_filter.mp hj with ⟨hjr, _, hP⟩
      rw [Finset.mem_range]; by_contra hge
      have hij : i ≤ j := Nat.le_of_not_lt hge
      have hlj : L[j]'(Finset.mem_range.mp hjr) ≤ L[i]'hi := by
        rcases eq_or_lt_of_le hij with rfl | hltij
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hpw i j hi (Finset.mem_range.mp hjr) hltij
      linarith
    have h1 := Finset.card_le_card hsub; rw [Finset.card_range] at h1; omega

lemma descRank_add_bounded {A B : Multiset ℝ} (hA : ∀ x ∈ A, 0 ≤ x) (hB : ∀ x ∈ B, 0 ≤ x)
    {M : ℝ} (hM : 0 ≤ M) (hBM : ∀ x ∈ B, x ≤ M) (i : ℕ) :
    descRank A i ≤ descRank (A + B) i ∧ descRank (A + B) i ≤ descRank A i + M := by
  have hAB : ∀ x ∈ A + B, 0 ≤ x := fun x hx => (Multiset.mem_add.mp hx).elim (hA x) (hB x)
  constructor
  · by_contra hlt; push Not at hlt
    set t := descRank (A + B) i
    have ht : 0 ≤ t := descRank_nonneg hAB i
    have h1 := (descRank_gt_iff hA ht i).mp hlt
    have h2 : (A.filter (fun x => t < x)).card ≤ ((A + B).filter (fun x => t < x)).card := by
      rw [Multiset.filter_add, Multiset.card_add]; omega
    exact lt_irrefl t ((descRank_gt_iff hAB ht i).mpr (lt_of_lt_of_le h1 h2))
  · by_contra hgt; push Not at hgt
    set T := max (descRank A i) M
    have hT0 : 0 ≤ T := le_max_of_le_right hM
    have hTlt : T < descRank (A + B) i :=
      lt_of_le_of_lt (max_le (by linarith) (by linarith [descRank_nonneg hA i])) hgt
    have hcard := (descRank_gt_iff hAB hT0 i).mp hTlt
    have hBe : B.filter (fun x => T < x) = 0 :=
      Multiset.eq_zero_iff_forall_notMem.mpr fun x hx =>
        not_lt_of_ge ((hBM x (Multiset.mem_filter.mp hx).1).trans (le_max_right _ _))
          (Multiset.mem_filter.mp hx).2
    rw [Multiset.filter_add, hBe, add_zero] at hcard
    exact not_lt_of_ge (le_max_left _ M) ((descRank_gt_iff hA hT0 i).mpr hcard)

lemma descRank_abs_sub_le {ι : Type*} (s : Finset ι) {v w : ι → ℝ}
    (hv : ∀ a ∈ s, 0 ≤ v a) (hw : ∀ a ∈ s, 0 ≤ w a) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a ∈ s, |v a - w a| ≤ ε) (i : ℕ) :
    |descRank (s.val.map v) i - descRank (s.val.map w) i| ≤ ε := by
  have hle : ∀ (v w : ι → ℝ), (∀ a ∈ s, 0 ≤ v a) → (∀ a ∈ s, 0 ≤ w a) →
      (∀ a ∈ s, v a ≤ w a + ε) →
      descRank (s.val.map v) i ≤ descRank (s.val.map w) i + ε := by
    intro v w hv hw hvw
    have hvm : ∀ x ∈ s.val.map v, 0 ≤ x := fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩; exact hv a ha
    have hwm : ∀ x ∈ s.val.map w, 0 ≤ x := fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩; exact hw a ha
    by_contra hgt; push Not at hgt
    set t := descRank (s.val.map w) i
    have ht : 0 ≤ t := descRank_nonneg hwm i
    have h1 := (descRank_gt_iff hvm (by linarith) i).mp hgt
    have h2 : ((s.val.map v).filter (fun x => t + ε < x)).card ≤
        ((s.val.map w).filter (fun x => t < x)).card := by
      rw [Multiset.filter_map, Multiset.card_map, Multiset.filter_map, Multiset.card_map]
      change (s.filter (fun a => t + ε < v a)).card ≤ (s.filter (fun a => t < w a)).card
      exact Finset.card_le_card fun a ha => by
        rcases Finset.mem_filter.mp ha with ⟨has, hlt⟩
        exact Finset.mem_filter.mpr ⟨has, by linarith [hvw a has]⟩
    exact lt_irrefl t ((descRank_gt_iff hwm ht i).mpr (lt_of_lt_of_le h1 h2))
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hle v w hv hw (fun a ha => by linarith [(abs_sub_le_iff.mp (h a ha)).1])],
         by linarith [hle w v hw hv (fun a ha => by linarith [(abs_sub_le_iff.mp (h a ha)).2])]⟩

lemma ranksK_eq_descRank_cyclesOf {k : ℕ} (hk : 1 ≤ k) (π : Perm (Fin k)) (i : ℕ) :
    ranksK k π i = descRank ((cyclesOf π).val.map (fun C => (C.card : ℝ) / (k : ℝ))) i := by
  set m : Multiset ℝ := (cyclesOf π).val.map (fun C => (C.card : ℝ) / (k : ℝ))
  have hm : ∀ x ∈ m, 0 ≤ x := fun x hx => by
    rcases Multiset.mem_map.mp hx with ⟨C, _, rfl⟩; positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmem_int : ∃ n : ℕ, n ≤ k ∧ descRank m i = (n : ℝ) / (k : ℝ) := by
    unfold descRank
    by_cases hi : i < (m.sort (· ≥ ·)).length
    · rw [List.getD_eq_getElem _ _ hi]
      rcases Multiset.mem_map.mp ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)) with
        ⟨C, _, heq⟩
      exact ⟨C.card, (Finset.card_le_univ C).trans (le_of_eq (Fintype.card_fin k)), heq.symm⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      exact ⟨0, Nat.zero_le k, by simp⟩
  rcases hmem_int with ⟨n, hnk, hn_eq⟩
  rw [hn_eq]; unfold ranksK; congr 1; norm_cast
  have hiff : ∀ j : ℕ, 1 ≤ j → ((i : ℝ) < aboveK k π j ↔ j ≤ n) := by
    intro j hj
    rw [aboveK_eq_card_cyclesOf]
    have hcard : ((cyclesOf π).filter (fun C => j ≤ C.card)).card =
        (m.filter (fun x => (j : ℝ) / (k : ℝ) ≤ x)).card := by
      simp only [m, Multiset.filter_map, Multiset.card_map]
      have : (cyclesOf π).filter (fun C => j ≤ C.card) =
          (cyclesOf π).filter (fun C => (j : ℝ) / (k : ℝ) ≤ (C.card : ℝ) / (k : ℝ)) := by
        ext C; simp only [Finset.mem_filter, and_congr_right_iff]
        intro _; rw [div_le_div_iff_of_pos_right hkpos, Nat.cast_le]
      rw [this]; rfl
    rw [Nat.cast_lt, hcard, ← descRank_ge_iff hm (div_pos (Nat.cast_pos.mpr hj) hkpos) i, hn_eq,
      div_le_div_iff_of_pos_right hkpos, Nat.cast_le]
  apply le_antisymm
  · exact Finset.sup_le fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact Nat.zero_le n
      · exact (hiff j hjpos).mp (Finset.mem_filter.mp hj).2
  · rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · exact Nat.zero_le _
    · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), (hiff n hnpos).mpr le_rfl⟩)

lemma exp_cycle_sum_sq (m : ℕ) (d : Fin m → ℝ) :
    unifK m (fun ρ => ∑ C ∈ cyclesOf ρ, (∑ i ∈ C, d i) ^ 2) =
      (1 / 2 : ℝ) * (∑ i : Fin m, (d i) ^ 2 + (∑ i : Fin m, d i) ^ 2) := by
  have hexp : ∀ ρ : Perm (Fin m),
      ∑ C ∈ cyclesOf ρ, (∑ i ∈ C, d i) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (if ρ.SameCycle i j then (1 : ℝ) else 0) * (d i * d j) := by
    intro ρ
    rw [← sum_cyclesOf_biUnion ρ]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, ← sum_cyclesOf_biUnion ρ]
    rw [← Finset.add_sum_erase _ _ hC]
    have hrest : ∑ C' ∈ (cyclesOf ρ).erase C, ∑ j ∈ C',
        (if ρ.SameCycle i j then (1 : ℝ) else 0) * (d i * d j) = 0 :=
      Finset.sum_eq_zero fun C' hC' => Finset.sum_eq_zero fun j hj => by
        have hns : ¬ ρ.SameCycle i j := fun hsc => by
          rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hC') with ⟨y, _, rfl⟩
          exact Finset.ne_of_mem_erase hC'
            (orbitOf_eq_iff.mpr ((mem_orbitOf.mp hi).trans (hsc.trans (mem_orbitOf.mp hj).symm)).symm)
        simp [hns]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
    have hsc : ρ.SameCycle i j := (mem_orbitOf.mp hi).symm.trans (mem_orbitOf.mp hj)
    simp [hsc]
  simp_rw [hexp, unifK_sum]
  have hterm : ∀ i j : Fin m,
      unifK m (fun ρ => (if ρ.SameCycle i j then (1 : ℝ) else 0) * (d i * d j)) =
        (if i = j then (1 : ℝ) else 1 / 2) * (d i * d j) := by
    intro i j
    have hrw : (fun ρ : Perm (Fin m) => (if ρ.SameCycle i j then (1 : ℝ) else 0) * (d i * d j)) =
        fun ρ => (d i * d j) * (if ρ.SameCycle i j then (1 : ℝ) else 0) := by ext ρ; ring
    rw [hrw, unifK_smul]
    split_ifs with hij
    · subst hij; simp [Perm.SameCycle.refl, unifK_const]
    · rw [prob_sameCycle hij]; ring
  simp_rw [hterm]
  have hsplit : ∀ i j : Fin m,
      (if i = j then (1 : ℝ) else 1 / 2) * (d i * d j) =
        (1 / 2 : ℝ) * (d i * d j) + (if i = j then (1 / 2 : ℝ) * (d i) ^ 2 else 0) := by
    intro i j; split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
  simp only [↓reduceIte]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-! ## Section 2: Intrinsic Incoming/Outgoing Arcs and Reconnection Cycle Decomposition -/

def outArc {k : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k)) (x : Fin k) : ℕ :=
  ((List.range (k + 1)).filter
    (fun r => decide (0 < r ∧ (τ : Fin k → Fin k)^[r] x ∈ S))).headD 0

def inArc {k : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k)) (x : Fin k) : ℕ :=
  outArc τ⁻¹ S x

private lemma outArc_spec {k : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k)) {x : Fin k} (hx : x ∈ S) :
    0 < outArc τ S x ∧ outArc τ S x ≤ lenK k τ x ∧
    (τ : Fin k → Fin k)^[outArc τ S x] x ∈ S ∧
    ∀ j, 0 < j → j < outArc τ S x → (τ : Fin k → Fin k)^[j] x ∉ S := by
  set L := (List.range (k + 1)).filter
    (fun r => decide (0 < r ∧ (τ : Fin k → Fin k)^[r] x ∈ S)) with hL_def
  have hlen_mem : lenK k τ x ∈ L := by
    simp only [hL_def, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨Nat.lt_succ_of_le (lenK_le k τ x), lenK_pos k τ x, by rw [iterate_lenK]; exact hx⟩
  have hpw : L.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  cases hL : L with
  | nil => rw [hL] at hlen_mem; exact absurd hlen_mem List.not_mem_nil
  | cons a tl =>
    have hhead : outArc τ S x = a := by unfold outArc; rw [← hL_def, hL]; rfl
    rw [hhead]
    have ha_mem : a ∈ L := by rw [hL]; exact List.mem_cons_self
    simp only [hL_def, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha_mem
    have hale : a ≤ lenK k τ x := by
      rw [hL] at hlen_mem
      rcases List.mem_cons.mp hlen_mem with rfl | htl
      · exact le_rfl
      · rw [hL] at hpw; exact le_of_lt ((List.pairwise_cons.mp hpw).1 _ htl)
    refine ⟨ha_mem.2.1, hale, ha_mem.2.2, ?_⟩
    intro j hj0 hja hjin
    have hj_mem : j ∈ a :: tl := by
      rw [← hL, hL_def, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by have := lenK_le k τ x; omega, hj0, hjin⟩
    rcases List.mem_cons.mp hj_mem with rfl | htl
    · exact lt_irrefl _ hja
    · rw [hL] at hpw
      exact not_lt_of_gt hja ((List.pairwise_cons.mp hpw).1 j htl)

private lemma perm_inv_iterate_apply {α : Type*} (τ : Perm α) (n : ℕ) (x : α) :
    ((τ⁻¹ : Perm α) : α → α)^[n] ((τ : α → α)^[n] x) = x := by
  rw [← Perm.coe_pow, ← Perm.coe_pow, inv_pow, Perm.inv_def, Equiv.symm_apply_apply]

private lemma perm_iterate_inv_apply {α : Type*} (τ : Perm α) (n : ℕ) (x : α) :
    (τ : α → α)^[n] (((τ⁻¹ : Perm α) : α → α)^[n] x) = x := by
  rw [← Perm.coe_pow, ← Perm.coe_pow, inv_pow, Perm.inv_def, Equiv.apply_symm_apply]

lemma lenK_inv (k : ℕ) (τ : Perm (Fin k)) (x : Fin k) : lenK k τ⁻¹ x = lenK k τ x := by
  apply lenK_eq_of_period (lenK_pos k τ x)
  · calc ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[lenK k τ x] x
        = ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[lenK k τ x] ((τ : Fin k → Fin k)^[lenK k τ x] x) := by
          rw [iterate_lenK]
      _ = x := perm_inv_iterate_apply τ (lenK k τ x) x
  · intro j hj0 hjlt heq
    have hper : (τ : Fin k → Fin k)^[j] x = x := by
      calc (τ : Fin k → Fin k)^[j] x
          = (τ : Fin k → Fin k)^[j] (((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[j] x) := by rw [heq]
        _ = x := perm_iterate_inv_apply τ j x
    have := lenK_minimal k τ x hj0 hper; omega

lemma inArc_spec {k : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k)) {x : Fin k} (hx : x ∈ S) :
    0 < inArc τ S x ∧ inArc τ S x ≤ lenK k τ x ∧
    ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[inArc τ S x] x ∈ S ∧
    ∀ j, 0 < j → j < inArc τ S x → ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[j] x ∉ S := by
  have h := outArc_spec τ⁻¹ S hx
  rw [lenK_inv] at h
  exact h

private lemma outArc_eq_inArc_next {k : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k)) {x : Fin k}
    (hx : x ∈ S) :
    outArc τ S x = inArc τ S ((τ : Fin k → Fin k)^[outArc τ S x] x) := by
  set r := outArc τ S x
  set y := (τ : Fin k → Fin k)^[r] x
  have hspec := outArc_spec τ S hx
  have hyS : y ∈ S := hspec.2.2.1
  have hin := inArc_spec τ S hyS
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    set s := inArc τ S y
    have hsub : ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[s] y = (τ : Fin k → Fin k)^[r - s] x := by
      dsimp only [y]
      conv_lhs => rw [show r = s + (r - s) by omega]
      rw [Function.iterate_add_apply, perm_inv_iterate_apply]
    have hmem : (τ : Fin k → Fin k)^[r - s] x ∈ S := hsub ▸ hin.2.2.1
    exact hspec.2.2.2 (r - s) (by omega) (by omega) hmem
  · by_contra hlt; push Not at hlt
    have hret : ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[r] y = x := perm_inv_iterate_apply τ r x
    exact hin.2.2.2 r hspec.1 hlt (hret ▸ hx)

private lemma inArc_eq_outArc_prev {k : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k)) {y : Fin k}
    (hy : y ∈ S) :
    inArc τ S y = outArc τ S (((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[inArc τ S y] y) := by
  have h := outArc_eq_inArc_next τ⁻¹ S hy
  simpa [inArc, inv_inv] using h

private def arcSet {k : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k)) (x : Fin k) : Finset (Fin k) :=
  (Finset.range (inArc τ S x)).image (fun r => ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[r] x)

private lemma card_arcSet {k : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k)) {x : Fin k} (hx : x ∈ S) :
    (arcSet τ S x).card = inArc τ S x := by
  unfold arcSet
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  have hin := inArc_spec τ S hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hper : ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[b - a] x = x := by
      apply τ⁻¹.injective.iterate a
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]; exact hab.symm
    exact hin.2.2.2 (b - a) (by omega) (by omega) (by rw [hper]; exact hx)
  · have hper : ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[a - b] x = x := by
      apply τ⁻¹.injective.iterate b
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]; exact hab
    exact hin.2.2.2 (a - b) (by omega) (by omega) (by rw [hper]; exact hx)

private lemma arcSet_disjoint {k : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k))
    {x y : Fin k} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    Disjoint (arcSet τ S x) (arcSet τ S y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  rcases Finset.mem_image.mp hzx with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hzy with ⟨b, hb, hba⟩
  rw [Finset.mem_range] at ha hb
  have hinx := inArc_spec τ S hx
  have hiny := inArc_spec τ S hy
  rcases lt_trichotomy a b with h | rfl | h
  · have hEq : ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[b - a] y = x := by
      apply τ⁻¹.injective.iterate a
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]; exact hba
    exact hiny.2.2.2 (b - a) (by omega) (by omega) (hEq ▸ hx)
  · exact hxy (τ⁻¹.injective.iterate a hba).symm
  · have hEq : ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[a - b] x = y := by
      apply τ⁻¹.injective.iterate b
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]; exact hba.symm
    exact hinx.2.2.2 (a - b) (by omega) (by omega) (hEq ▸ hy)

private lemma mem_hitCycles_iff_exists_arcSet {k : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k))
    (z : Fin k) :
    (∃ C ∈ hitCycles τ S, z ∈ C) ↔ ∃ x ∈ S, z ∈ arcSet τ S x := by
  constructor
  · rintro ⟨C, hC, hzC⟩
    rcases Finset.mem_filter.mp hC with ⟨hCcyc, ⟨w, hw⟩⟩
    rcases Finset.mem_inter.mp hw with ⟨hwC, hwS⟩
    have hzw : τ.SameCycle z w := by
      rcases Finset.mem_image.mp hCcyc with ⟨u, _, rfl⟩
      exact (mem_orbitOf.mp hzC).symm.trans (mem_orbitOf.mp hwC)
    have hne : (Finset.univ.filter (fun r : Fin (lenK k τ z) =>
        (τ : Fin k → Fin k)^[r.val] z ∈ S)).Nonempty := by
      obtain ⟨r, hr, rfl⟩ := sameCycle_iff_exists_lt_lenK.mp hzw
      exact ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩⟩
    let r₀ := (Finset.univ.filter (fun r : Fin (lenK k τ z) =>
      (τ : Fin k → Fin k)^[r.val] z ∈ S)).min' hne
    have hr0_mem : (τ : Fin k → Fin k)^[r₀.val] z ∈ S := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    set x := (τ : Fin k → Fin k)^[r₀.val] z
    refine ⟨x, hr0_mem, Finset.mem_image.mpr ⟨r₀.val, Finset.mem_range.mpr ?_,
      perm_inv_iterate_apply τ r₀.val z⟩⟩
    by_contra hge; push Not at hge
    set s := inArc τ S x
    have hin := inArc_spec τ S hr0_mem
    have hs_pos : 0 < s := hin.1
    have hprev : (τ : Fin k → Fin k)^[r₀.val - s] z = ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[s] x := by
      dsimp only [x]
      conv_rhs => rw [show r₀.val = s + (r₀.val - s) by omega]
      rw [Function.iterate_add_apply, perm_inv_iterate_apply]
    have hlt_mem : (⟨r₀.val - s, by have := r₀.isLt; omega⟩ : Fin (lenK k τ z)) ∈
        Finset.univ.filter (fun r : Fin (lenK k τ z) => (τ : Fin k → Fin k)^[r.val] z ∈ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev.symm ▸ hin.2.2.1⟩
    have hle := Finset.min'_le _ _ hlt_mem
    change r₀.val ≤ r₀.val - s at hle; omega
  · rintro ⟨x, hxS, hzx⟩
    rcases Finset.mem_image.mp hzx with ⟨r, _, rfl⟩
    refine ⟨orbitOf τ x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),
      ⟨x, Finset.mem_inter.mpr ⟨self_mem_orbitOf τ x, hxS⟩⟩⟩, ?_⟩
    rw [mem_orbitOf]
    exact ⟨-(r : ℤ), by rw [zpow_neg, zpow_natCast, ← inv_pow, Perm.coe_pow]⟩

lemma sum_inArc_eq_sub_uncut {k : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k)) :
    ∑ x ∈ S, inArc τ S x + ∑ C ∈ cyclesOf τ \ hitCycles τ S, C.card = k := by
  have hhit_bi : (hitCycles τ S).biUnion id = S.biUnion (arcSet τ S) := by
    ext z; simp only [Finset.mem_biUnion, id_eq]; exact mem_hitCycles_iff_exists_arcSet τ S z
  have hcard1 : ((hitCycles τ S).biUnion id).card = ∑ x ∈ S, inArc τ S x := by
    rw [hhit_bi, Finset.card_biUnion (fun x hx y hy hne => arcSet_disjoint τ S hx hy hne)]
    exact Finset.sum_congr rfl fun x hx => card_arcSet τ S hx
  have hcard2 : ((hitCycles τ S).biUnion id).card = ∑ C ∈ hitCycles τ S, C.card :=
    Finset.card_biUnion (fun C₁ h1 C₂ h2 hne =>
      orbitOf_disjoint_of_ne (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne)
  have htot : ∑ C ∈ cyclesOf τ, C.card = k := by
    rw [← Finset.card_biUnion (fun C₁ h1 C₂ h2 hne => orbitOf_disjoint_of_ne h1 h2 hne)]
    change ((cyclesOf τ).biUnion id).card = k
    rw [cyclesOf_biUnion, Finset.card_univ, Fintype.card_fin]
  have hsub_hit : hitCycles τ S ⊆ cyclesOf τ := Finset.filter_subset _ _
  have hsplit : ∑ C ∈ hitCycles τ S, C.card + ∑ C ∈ cyclesOf τ \ hitCycles τ S, C.card =
      ∑ C ∈ cyclesOf τ, C.card := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_hit]
  omega

private noncomputable def nextFinPerm {k m : ℕ} (τ : Perm (Fin k)) (ι : Fin m ↪ Fin k) :
    Perm (Fin m) :=
  let S := Finset.univ.image ι
  have hmem_out : ∀ i : Fin m, ∃ j : Fin m, ι j = (τ : Fin k → Fin k)^[outArc τ S (ι i)] (ι i) :=
    fun i => Finset.mem_image.mp (outArc_spec τ S (Finset.mem_image_of_mem ι (Finset.mem_univ i))).2.2.1
      |>.imp fun j hj => hj.2
  have hmem_in : ∀ i : Fin m, ∃ j : Fin m,
      ι j = ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[inArc τ S (ι i)] (ι i) :=
    fun i => Finset.mem_image.mp (inArc_spec τ S (Finset.mem_image_of_mem ι (Finset.mem_univ i))).2.2.1
      |>.imp fun j hj => hj.2
  { toFun := fun i => Classical.choose (hmem_out i)
    invFun := fun i => Classical.choose (hmem_in i)
    left_inv := fun i => by
      apply ι.injective
      have h1 := Classical.choose_spec (hmem_out i)
      have h2 := Classical.choose_spec (hmem_in (Classical.choose (hmem_out i)))
      rw [h2, h1, ← outArc_eq_inArc_next τ S (Finset.mem_image_of_mem ι (Finset.mem_univ i)),
        perm_inv_iterate_apply]
    right_inv := fun i => by
      apply ι.injective
      have h1 := Classical.choose_spec (hmem_in i)
      have h2 := Classical.choose_spec (hmem_out (Classical.choose (hmem_in i)))
      rw [h2, h1, ← inArc_eq_outArc_prev τ S (Finset.mem_image_of_mem ι (Finset.mem_univ i)),
        perm_iterate_inv_apply] }

private lemma nextFinPerm_apply {k m : ℕ} (τ : Perm (Fin k)) (ι : Fin m ↪ Fin k) (i : Fin m) :
    ι (nextFinPerm τ ι i) = (τ : Fin k → Fin k)^[outArc τ (Finset.univ.image ι) (ι i)] (ι i) :=
  Classical.choose_spec (Finset.mem_image.mp
    (outArc_spec τ (Finset.univ.image ι) (Finset.mem_image_of_mem ι (Finset.mem_univ i))).2.2.1
      |>.imp fun _ hj => hj.2)

private lemma cyclesOf_reconnected_multiset {k m : ℕ} (τ : Perm (Fin k))
    (ι : Fin m ↪ Fin k) (ρ : Perm (Fin m)) :
    let S := Finset.univ.image ι
    let σ := nextFinPerm τ ι * ρ
    ((cyclesOf (τ * embedPerm ι ρ)).val.map (fun C => (C.card : ℝ) / (k : ℝ))) =
      ((cyclesOf σ).val.map (fun D => ∑ i ∈ D, (inArc τ S (ι i) : ℝ) / (k : ℝ))) +
      ((cyclesOf τ \ hitCycles τ S).val.map (fun C => (C.card : ℝ) / (k : ℝ))) := by
  intro S σ
  set τ' := τ * embedPerm ι ρ
  have hS_iff : ∀ x, x ∈ S ↔ ∃ i : Fin m, ι i = x := fun x => by simp [S]
  have hstep_arc : ∀ j : Fin m,
      let i := σ j
      let L := inArc τ S (ι i)
      (∀ r : ℕ, 1 ≤ r → r ≤ L →
        (τ' : Fin k → Fin k)^[r] (ι j) = ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[L - r] (ι i)) ∧
      (τ' : Fin k → Fin k)^[L] (ι j) = ι i := by
    intro j; dsimp only
    set i := σ j
    set L := inArc τ S (ι i)
    have hL_eq : outArc τ S (ι (ρ j)) = L := by
      have h1 := outArc_eq_inArc_next τ S (Finset.mem_image_of_mem ι (Finset.mem_univ (ρ j)))
      have h2 := nextFinPerm_apply τ ι (ρ j)
      change outArc τ S (ι (ρ j)) = inArc τ S (ι (nextFinPerm τ ι (ρ j)))
      rw [h2]; exact h1
    have hout := outArc_spec τ S (Finset.mem_image_of_mem ι (Finset.mem_univ (ρ j)))
    have hi_eq : (τ : Fin k → Fin k)^[L] (ι (ρ j)) = ι i := by
      rw [← hL_eq, ← nextFinPerm_apply τ ι (ρ j)]; rfl
    have hpart : ∀ r : ℕ, 1 ≤ r → r ≤ L →
        (τ' : Fin k → Fin k)^[r] (ι j) = (τ : Fin k → Fin k)^[r] (ι (ρ j)) := by
      intro r hr1 hrle
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · change τ (embedPerm ι ρ (ι j)) = τ (ι (ρ j)); rw [embedPerm_apply_mem]
        · rw [Function.iterate_succ_apply', ih hrpos (by omega)]
          change τ (embedPerm ι ρ ((τ : Fin k → Fin k)^[r] (ι (ρ j)))) = _
          have hnotS : (τ : Fin k → Fin k)^[r] (ι (ρ j)) ∉ S :=
            hout.2.2.2 r hrpos (by omega)
          have hnot : ∀ a : Fin m, ι a ≠ (τ : Fin k → Fin k)^[r] (ι (ρ j)) :=
            fun a ha => hnotS ((hS_iff _).mpr ⟨a, ha⟩)
          rw [embedPerm_apply_not_mem ι ρ hnot]
          exact (Function.iterate_succ_apply' (τ : Fin k → Fin k) r (ι (ρ j))).symm
    refine ⟨fun r hr1 hrle => ?_, by rw [hpart L (by omega) le_rfl, hi_eq]⟩
    have hL_split : (τ : Fin k → Fin k)^[L] (ι (ρ j)) =
        (τ : Fin k → Fin k)^[L - r] ((τ : Fin k → Fin k)^[r] (ι (ρ j))) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hrle]
    rw [hpart r hr1 hrle, ← hi_eq, hL_split, perm_inv_iterate_apply]
  -- Define C_D for each D ∈ cyclesOf σ
  let CD : Finset (Fin m) → Finset (Fin k) := fun D => D.biUnion (fun i => arcSet τ S (ι i))
  have hCD_orbit : ∀ D ∈ cyclesOf σ, CD D ∈ cyclesOf τ' := by
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨i₀, _, rfl⟩
    have hsc_step : ∀ j : Fin m, τ'.SameCycle (ι j) (ι (σ j)) := fun j =>
      sameCycle_iff_exists_nat_iterate.mpr ⟨inArc τ S (ι (σ j)), (hstep_arc j).2⟩
    have hsc_iter : ∀ n : ℕ, τ'.SameCycle (ι i₀) (ι ((σ : Fin m → Fin m)^[n] i₀)) := by
      intro n; induction n with
      | zero => exact Perm.SameCycle.refl _ _
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hsc_step _)
    have hclosed : ∀ x ∈ CD (orbitOf σ i₀), τ' x ∈ CD (orbitOf σ i₀) := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨i, hiD, hxi⟩
      rcases Finset.mem_image.mp hxi with ⟨s, hs, rfl⟩
      rw [Finset.mem_range] at hs
      rcases Nat.eq_zero_or_pos s with rfl | hspos
      · simp only [Function.iterate_zero, id_eq]
        have hmem_next : σ i ∈ orbitOf σ i₀ :=
          mem_orbitOf.mpr ((mem_orbitOf.mp hiD).trans ⟨1, by simp⟩)
        have hLpos := (inArc_spec τ S (Finset.mem_image_of_mem ι (Finset.mem_univ (σ i)))).1
        have h1 := (hstep_arc i).1 1 le_rfl hLpos
        simp only [Function.iterate_one] at h1
        refine Finset.mem_biUnion.mpr ⟨σ i, hmem_next, ?_⟩
        rw [h1]
        exact Finset.mem_image.mpr ⟨inArc τ S (ι (σ i)) - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · have hin := inArc_spec τ S (Finset.mem_image_of_mem ι (Finset.mem_univ i))
        have hnotS : ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[s] (ι i) ∉ S :=
          hin.2.2.2 s hspos hs
        have hnot : ∀ a : Fin m, ι a ≠ ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[s] (ι i) :=
          fun a ha => hnotS ((hS_iff _).mpr ⟨a, ha⟩)
        have hstep : τ' (((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[s] (ι i)) =
            ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[s - 1] (ι i) := by
          change τ (embedPerm ι ρ (((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[s] (ι i))) = _
          rw [embedPerm_apply_not_mem ι ρ hnot]
          have h1 : ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[s] (ι i) =
              τ⁻¹ (((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[s - 1] (ι i)) := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega]
            exact Function.iterate_succ_apply' ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k) (s - 1) (ι i)
          rw [h1, Perm.inv_def, Equiv.apply_symm_apply]
        rw [hstep]
        exact Finset.mem_biUnion.mpr ⟨i, hiD, Finset.mem_image.mpr
          ⟨s - 1, Finset.mem_range.mpr (by omega), rfl⟩⟩
    have heq : CD (orbitOf σ i₀) = orbitOf τ' (ι i₀) := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_biUnion.mp hx with ⟨i, hiD, hxi⟩
        rcases Finset.mem_image.mp hxi with ⟨s, hs, rfl⟩
        rw [Finset.mem_range] at hs
        have hjD : σ⁻¹ i ∈ orbitOf σ i₀ :=
          mem_orbitOf.mpr ((mem_orbitOf.mp hiD).trans ⟨-1, by simp⟩)
        obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_iterate.mp (mem_orbitOf.mp hjD)
        have h1 := hn ▸ hsc_iter n
        have h2 : τ'.SameCycle (ι (σ⁻¹ i)) (((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[s] (ι i)) := by
          have hσinv : σ (σ⁻¹ i) = i := by rw [Perm.inv_def, Equiv.apply_symm_apply]
          have hsub := (hstep_arc (σ⁻¹ i)).1 (inArc τ S (ι i) - s) (by omega) (by rw [hσinv]; omega)
          simp only [hσinv] at hsub
          have heq_s : inArc τ S (ι i) - (inArc τ S (ι i) - s) = s := by omega
          rw [heq_s] at hsub
          exact sameCycle_iff_exists_nat_iterate.mpr ⟨inArc τ S (ι i) - s, hsub⟩
        exact mem_orbitOf.mpr (h1.trans h2)
      · intro hx
        obtain ⟨r, rfl⟩ := sameCycle_iff_exists_nat_iterate.mp (mem_orbitOf.mp hx)
        clear hx
        induction r with
        | zero =>
          exact Finset.mem_biUnion.mpr ⟨i₀, self_mem_orbitOf σ i₀,
            Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr
              (inArc_spec τ S (Finset.mem_image_of_mem ι (Finset.mem_univ i₀))).1, rfl⟩⟩
        | succ r ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
    rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hunhit_orbit : ∀ C ∈ cyclesOf τ \ hitCycles τ S, C ∈ cyclesOf τ' := by
    intro C hC
    rcases Finset.mem_sdiff.mp hC with ⟨hCcyc, hnot⟩
    have hdisj : Disjoint C S := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hCcyc, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    rcases Finset.mem_image.mp hCcyc with ⟨x, _, rfl⟩
    have hiter : ∀ r : ℕ, (τ' : Fin k → Fin k)^[r] x = (τ : Fin k → Fin k)^[r] x := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        change τ (embedPerm ι ρ ((τ : Fin k → Fin k)^[r] x)) = _
        have hmemC : (τ : Fin k → Fin k)^[r] x ∈ orbitOf τ x :=
          mem_orbitOf.mpr (sameCycle_iff_exists_nat_iterate.mpr ⟨r, rfl⟩)
        have hnotS : (τ : Fin k → Fin k)^[r] x ∉ S := Finset.disjoint_left.mp hdisj hmemC
        rw [embedPerm_apply_not_mem ι ρ (fun a ha => hnotS ((hS_iff _).mpr ⟨a, ha⟩))]
    have heq : orbitOf τ x = orbitOf τ' x := by
      ext y; simp only [mem_orbitOf, sameCycle_iff_exists_nat_iterate, hiter]
    rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hCD_inj : Set.InjOn CD (cyclesOf σ) := by
    intro D₁ hD₁ D₂ hD₂ heq
    ext i
    have hmem_iff : ∀ D, i ∈ D ↔ ι i ∈ CD D := fun D => by
      simp only [CD, Finset.mem_biUnion]
      constructor
      · intro hiD
        exact ⟨i, hiD, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr
          (inArc_spec τ S (Finset.mem_image_of_mem ι (Finset.mem_univ i))).1, rfl⟩⟩
      · rintro ⟨j, hjD, hmem⟩
        by_cases hij : i = j
        · exact hij ▸ hjD
        · exfalso
          have hdisj := arcSet_disjoint τ S (Finset.mem_image_of_mem ι (Finset.mem_univ i))
            (Finset.mem_image_of_mem ι (Finset.mem_univ j)) (ι.injective.ne hij)
          have hi0 : ι i ∈ arcSet τ S (ι i) := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr
            (inArc_spec τ S (Finset.mem_image_of_mem ι (Finset.mem_univ i))).1, rfl⟩
          exact Finset.disjoint_left.mp hdisj hi0 hmem
    rw [hmem_iff D₁, hmem_iff D₂, heq]
  have hdisj_sets : Disjoint ((cyclesOf σ).image CD) (cyclesOf τ \ hitCycles τ S) := by
    rw [Finset.disjoint_left]
    intro C hC1 hC2
    rcases Finset.mem_image.mp hC1 with ⟨D, hD, rfl⟩
    rcases Finset.mem_image.mp hD with ⟨i₀, _, rfl⟩
    have hi0 : ι i₀ ∈ CD (orbitOf σ i₀) := Finset.mem_biUnion.mpr ⟨i₀, self_mem_orbitOf σ i₀,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr
        (inArc_spec τ S (Finset.mem_image_of_mem ι (Finset.mem_univ i₀))).1, rfl⟩⟩
    rcases Finset.mem_sdiff.mp hC2 with ⟨hCcyc, hnot⟩
    exact hnot (Finset.mem_filter.mpr ⟨hCcyc,
      ⟨ι i₀, Finset.mem_inter.mpr ⟨hi0, Finset.mem_image_of_mem ι (Finset.mem_univ i₀)⟩⟩⟩)
  have hpart : cyclesOf τ' = (cyclesOf σ).image CD ∪ (cyclesOf τ \ hitCycles τ S) := by
    apply Finset.Subset.antisymm
    · intro C hC
      rcases Finset.mem_image.mp hC with ⟨z, _, rfl⟩
      by_cases hhit : ∃ x ∈ S, z ∈ arcSet τ S x
      · rcases hhit with ⟨x, hxS, hzx⟩
        rcases (hS_iff x).mp hxS with ⟨i, rfl⟩
        have hmemD : z ∈ CD (orbitOf σ i) := Finset.mem_biUnion.mpr ⟨i, self_mem_orbitOf σ i, hzx⟩
        have hCDc := hCD_orbit (orbitOf σ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have heq : orbitOf τ' z = CD (orbitOf σ i) := by
          rcases Finset.mem_image.mp hCDc with ⟨u, _, hCDu⟩
          rw [← hCDu] at hmemD ⊢
          exact orbitOf_eq_of_sameCycle (mem_orbitOf.mp hmemD)
        rw [heq]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · have hnot_hit : orbitOf τ z ∈ cyclesOf τ \ hitCycles τ S := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z), fun hm => ?_⟩
          exact hhit ((mem_hitCycles_iff_exists_arcSet τ S z).mp ⟨orbitOf τ z, hm, self_mem_orbitOf τ z⟩)
        have hC' := hunhit_orbit (orbitOf τ z) hnot_hit
        have heq : orbitOf τ' z = orbitOf τ z := by
          rcases Finset.mem_image.mp hC' with ⟨u, _, hu⟩
          have hz_in : z ∈ orbitOf τ' u := hu ▸ self_mem_orbitOf τ z
          rw [← hu]; exact orbitOf_eq_of_sameCycle (mem_orbitOf.mp hz_in)
        rw [heq]; exact Finset.mem_union_right _ hnot_hit
    · refine Finset.union_subset ?_ hunhit_orbit
      intro C hC; rcases Finset.mem_image.mp hC with ⟨D, hD, rfl⟩; exact hCD_orbit D hD
  have hCD_card : ∀ D ∈ cyclesOf σ, ((CD D).card : ℝ) / (k : ℝ) =
      ∑ i ∈ D, (inArc τ S (ι i) : ℝ) / (k : ℝ) := by
    intro D _
    rw [← Finset.sum_div, ← Nat.cast_sum]
    congr 1; norm_cast
    rw [Finset.card_biUnion (fun i _ j _ hne =>
      arcSet_disjoint τ S (Finset.mem_image_of_mem ι (Finset.mem_univ i))
        (Finset.mem_image_of_mem ι (Finset.mem_univ j)) (ι.injective.ne hne))]
    exact Finset.sum_congr rfl fun i _ =>
      card_arcSet τ S (Finset.mem_image_of_mem ι (Finset.mem_univ i))
  have hpart_val : (cyclesOf τ').val =
      ((cyclesOf σ).image CD).val + (cyclesOf τ \ hitCycles τ S).val := by
    rw [hpart, ← Finset.disjUnion_eq_union _ _ hdisj_sets]; rfl
  rw [hpart_val, Multiset.map_add]
  congr 1
  have himg_val : ((cyclesOf σ).image CD).val = (cyclesOf σ).val.map CD :=
    Finset.image_val_of_injOn hCD_inj
  rw [himg_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun D hD => hCD_card D hD

lemma H_m_eq_avg_subset_descRank {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k)
    (g : (ℕ → ℝ) → ℝ) (τ : Perm (Fin k)) :
    H_m k m (fun π => g (ranksK k π)) τ =
      (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
        if hS : S.card = m then
          let w : Fin m → ℝ := fun q => (inArc τ S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ)
          unifK m (fun ρ => g (descRank
            (((cyclesOf ρ).val.map (fun D => ∑ i ∈ D, sortAsc w i)) +
             ((cyclesOf τ \ hitCycles τ S).val.map (fun C => (C.card : ℝ) / (k : ℝ))))))
        else 0 := by
  -- For any ι with image S, ∑ ρ, g (ranksK k (τ * embedPerm ι ρ)) equals the sorted descRank avg
  have hfiber_val : ∀ (S : Finset (Fin k)) (hS : S.card = m) (ι : Fin m ↪ Fin k),
      Finset.univ.image ι = S →
      (1 / (m.factorial : ℝ)) * ∑ ρ : Perm (Fin m), g (ranksK k (τ * embedPerm ι ρ)) =
        let w : Fin m → ℝ := fun q => (inArc τ S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ)
        unifK m (fun ρ => g (descRank
          (((cyclesOf ρ).val.map (fun D => ∑ i ∈ D, sortAsc w i)) +
           ((cyclesOf τ \ hitCycles τ S).val.map (fun C => (C.card : ℝ) / (k : ℝ)))))) := by
    intro S hS ι himg
    dsimp only
    set w : Fin m → ℝ := fun q => (inArc τ S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ)
    let ι₀ : Fin m ↪ Fin k := (Tuple.sort w).toEmbedding.trans (S.orderEmbOfFin hS).toEmbedding
    have hι₀_img : Finset.univ.image ι₀ = S := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hr := Finset.range_orderEmbOfFin S hS
      rw [← Finset.mem_coe, ← hr]; simp only [Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ => ⟨Tuple.sort w i, hi⟩,
             fun ⟨q, hq⟩ => ⟨(Tuple.sort w)⁻¹ q, by
               change (S.orderEmbOfFin hS) (Tuple.sort w ((Tuple.sort w)⁻¹ q)) = x
               rw [Perm.inv_def, Equiv.apply_symm_apply]; exact hq⟩⟩
    have hι_eq : ∃ γ : Perm (Fin m), ι = γ.toEmbedding.trans ι₀ := by
      have hbij : ∀ i : Fin m, ∃ j : Fin m, ι₀ j = ι i := fun i => by
        have hx : ι i ∈ S := himg ▸ Finset.mem_image_of_mem ι (Finset.mem_univ i)
        rw [← hι₀_img] at hx
        rcases Finset.mem_image.mp hx with ⟨j, _, hj⟩; exact ⟨j, hj⟩
      let γFun : Fin m → Fin m := fun i => Classical.choose (hbij i)
      have hγ_spec : ∀ i, ι₀ (γFun i) = ι i := fun i => Classical.choose_spec (hbij i)
      have hγ_inj : Function.Injective γFun := fun a b hab =>
        ι.injective (by rw [← hγ_spec a, ← hγ_spec b, hab])
      let γ : Perm (Fin m) := Equiv.ofBijective γFun (Finite.injective_iff_bijective.mp hγ_inj)
      exact ⟨γ, Function.Embedding.ext fun i => (hγ_spec i).symm⟩
    rcases hι_eq with ⟨γ, rfl⟩
    have hconj : ∀ ρ : Perm (Fin m),
        embedPerm (γ.toEmbedding.trans ι₀) ρ = embedPerm ι₀ (γ * ρ * γ⁻¹) := by
      intro ρ; refine Perm.ext fun x => ?_
      by_cases hx : x ∈ S
      · rw [← hι₀_img] at hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        have h1 := embedPerm_apply_mem (γ.toEmbedding.trans ι₀) ρ (γ⁻¹ j)
        have h2 := embedPerm_apply_mem ι₀ (γ * ρ * γ⁻¹) j
        have harg : (γ.toEmbedding.trans ι₀) (γ⁻¹ j) = ι₀ j := by
          change ι₀ (γ (γ⁻¹ j)) = ι₀ j; rw [Perm.inv_def, Equiv.apply_symm_apply]
        rw [harg] at h1; rw [h1, h2]; rfl
      · have h1 : ∀ i, (γ.toEmbedding.trans ι₀) i ≠ x := fun i hi =>
          hx (hι₀_img ▸ Finset.mem_image.mpr ⟨γ i, Finset.mem_univ _, hi⟩)
        have h2 : ∀ i, ι₀ i ≠ x := fun i hi =>
          hx (hι₀_img ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
        rw [embedPerm_apply_not_mem _ _ h1, embedPerm_apply_not_mem _ _ h2]
    calc (1 / (m.factorial : ℝ)) * ∑ ρ : Perm (Fin m), g (ranksK k (τ * embedPerm (γ.toEmbedding.trans ι₀) ρ))
        = unifK m (fun ρ => g (ranksK k (τ * embedPerm ι₀ (γ * ρ * γ⁻¹)))) := by
          unfold unifK; simp_rw [hconj]
      _ = unifK m (fun ρ => g (ranksK k (τ * embedPerm ι₀ ρ))) :=
          unifK_conj m γ (fun ρ => g (ranksK k (τ * embedPerm ι₀ ρ)))
      _ = unifK m (fun ρ => g (ranksK k (τ * embedPerm ι₀ ((nextFinPerm τ ι₀)⁻¹ * ρ)))) :=
          (unifK_mul_left m (nextFinPerm τ ι₀)⁻¹ (fun ρ => g (ranksK k (τ * embedPerm ι₀ ρ)))).symm
      _ = unifK m (fun ρ => g (descRank
            (((cyclesOf ρ).val.map (fun D => ∑ i ∈ D, sortAsc w i)) +
             ((cyclesOf τ \ hitCycles τ S).val.map (fun C => (C.card : ℝ) / (k : ℝ)))))) := by
          congr 1; ext ρ; congr 1; ext i
          rw [ranksK_eq_descRank_cyclesOf hk]
          have hms := cyclesOf_reconnected_multiset τ ι₀ ((nextFinPerm τ ι₀)⁻¹ * ρ)
          have hmul : nextFinPerm τ ι₀ * ((nextFinPerm τ ι₀)⁻¹ * ρ) = ρ := by
            rw [← mul_assoc, mul_inv_cancel, one_mul]
          simp only [hι₀_img, hmul] at hms
          rw [hms]; rfl
  -- Count fibers of ι ↦ univ.image ι
  have hfiber_card : ∀ (S : Finset (Fin k)), S.card = m →
      ((Finset.univ : Finset (Fin m ↪ Fin k)).filter
        (fun ι : Fin m ↪ Fin k => Finset.univ.image ι = S)).card =
        m.factorial := by
    intro S hS
    let ι₀ : Fin m ↪ Fin k := (S.orderEmbOfFin hS).toEmbedding
    have hι₀_img : Finset.univ.image ι₀ = S := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hr := Finset.range_orderEmbOfFin S hS
      rw [← Finset.mem_coe, ← hr]; simp only [Set.mem_range]; rfl
    have hfact : m.factorial = (Finset.univ : Finset (Perm (Fin m))).card := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hfact]
    symm
    refine Finset.card_bij (fun γ _ => γ.toEmbedding.trans ι₀) ?_ ?_ ?_
    · intro γ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [← hι₀_img, Finset.mem_image]
      exact ⟨fun ⟨i, hi⟩ => ⟨γ i, Finset.mem_univ _, hi⟩,
             fun ⟨j, _, hj⟩ => ⟨γ⁻¹ j, by
               change ι₀ (γ (γ⁻¹ j)) = x
               rw [Perm.inv_def, Equiv.apply_symm_apply]; exact hj⟩⟩
    · intro γ₁ _ γ₂ _ heq
      refine Perm.ext fun i => ι₀.injective (congrFun (congrArg DFunLike.coe heq) i)
    · intro ι hι
      have himg := (Finset.mem_filter.mp hι).2
      have hbij : ∀ i : Fin m, ∃ j : Fin m, ι₀ j = ι i := fun i => by
        have hx : ι i ∈ S := himg ▸ Finset.mem_image_of_mem ι (Finset.mem_univ i)
        rw [← hι₀_img] at hx
        rcases Finset.mem_image.mp hx with ⟨j, _, hj⟩; exact ⟨j, hj⟩
      let γFun : Fin m → Fin m := fun i => Classical.choose (hbij i)
      have hγ_spec : ∀ i, ι₀ (γFun i) = ι i := fun i => Classical.choose_spec (hbij i)
      have hγ_inj : Function.Injective γFun := fun a b hab =>
        ι.injective (by rw [← hγ_spec a, ← hγ_spec b, hab])
      let γ : Perm (Fin m) := Equiv.ofBijective γFun (Finite.injective_iff_bijective.mp hγ_inj)
      exact ⟨γ, Finset.mem_univ _, Function.Embedding.ext fun i => hγ_spec i⟩
  have hcard_emb : Fintype.card (Fin m ↪ Fin k) = k.choose m * m.factorial := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun ι : Fin m ↪ Fin k => Finset.univ.image ι) (t := subsetsK k m)
      (fun ι _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]⟩)]
    have hconst : ∑ S ∈ subsetsK k m, ((Finset.univ : Finset (Fin m ↪ Fin k)).filter
        (fun ι : Fin m ↪ Fin k => Finset.univ.image ι = S)).card = ∑ _S ∈ subsetsK k m, m.factorial :=
      Finset.sum_congr rfl fun S hS => hfiber_card S (Finset.mem_filter.mp hS).2
    rw [hconst, Finset.sum_const, smul_eq_mul, card_subsetsK]
  unfold H_m
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun ι : Fin m ↪ Fin k => Finset.univ.image ι) (t := subsetsK k m)
    (fun ι _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]⟩)]
  dsimp only
  rw [hcard_emb, Nat.cast_mul]
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hc0 : (k.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hmk))
  have hpull : (1 / ((k.choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ))) *
      ∑ S ∈ subsetsK k m, ∑ ι ∈ Finset.univ.filter (fun ι : Fin m ↪ Fin k => Finset.univ.image ι = S),
        ∑ ρ : Perm (Fin m), g (ranksK k (τ * embedPerm ι ρ)) =
      (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
        (1 / (m.factorial : ℝ)) * ∑ ι ∈ Finset.univ.filter (fun ι : Fin m ↪ Fin k => Finset.univ.image ι = S),
          ((1 / (m.factorial : ℝ)) * ∑ ρ : Perm (Fin m), g (ranksK k (τ * embedPerm ι ρ))) := by
    simp_rw [← Finset.mul_sum]; field_simp [hm0, hc0]
  rw [hpull]; congr 1
  refine Finset.sum_congr rfl fun S hS_mem => ?_
  have hS : S.card = m := (Finset.mem_filter.mp hS_mem).2
  simp only [hS, ↓reduceDIte]
  rw [Finset.sum_congr rfl fun ι hι => hfiber_val S hS ι (Finset.mem_filter.mp hι).2,
    Finset.sum_const, nsmul_eq_mul, hfiber_card S hS, ← mul_assoc, one_div_mul_cancel hm0, one_mul]

/-! ## Section 3: Block-Cyclic Representative `IsBlockCyclic` and Arc Comparison -/

def IsBlockCyclic {k : ℕ} (τ : Perm (Fin k)) : Prop :=
  ∀ C ∈ cyclesOf τ, ∃ L : ℕ, ∃ _ : L + C.card ≤ k,
    (∀ x : Fin k, x ∈ C ↔ L ≤ x.val ∧ x.val < L + C.card) ∧
    (∀ r : ℕ, (hr : r < C.card) →
      τ ⟨L + r, by omega⟩ =
        ⟨L + (r + 1) % C.card, by have := Nat.mod_lt (r + 1) (by omega : 0 < C.card); omega⟩)

lemma exists_conj_isBlockCyclic {k : ℕ} (π : Perm (Fin k)) :
    ∃ φ : Perm (Fin k), IsBlockCyclic (φ⁻¹ * π * φ) := by
  let cycL : List (Finset (Fin k)) := (cyclesOf π).toList
  have hnd_cyc : cycL.Nodup := Finset.nodup_toList _
  let cycNodes : Finset (Fin k) → List (Fin k) := fun C =>
    if hne : C.Nonempty then
      (List.range C.card).map (fun r => (π : Fin k → Fin k)^[r] (C.min' hne))
    else []
  let allNodes : List (Fin k) := cycL.flatMap cycNodes
  have hnode_mem : ∀ C ∈ cyclesOf π, ∀ x, x ∈ cycNodes C ↔ x ∈ C := by
    intro C hC x
    rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
    have hne : (orbitOf π u).Nonempty := ⟨u, self_mem_orbitOf π u⟩
    simp only [cycNodes, hne, ↓reduceDIte, List.mem_map, List.mem_range]
    set x₀ := (orbitOf π u).min' hne
    have hx0 : x₀ ∈ orbitOf π u := Finset.min'_mem _ hne
    have horb : orbitOf π x₀ = orbitOf π u := orbitOf_eq_of_sameCycle (mem_orbitOf.mp hx0)
    rw [← horb, card_orbitOf, mem_orbitOf, sameCycle_iff_exists_lt_lenK]
  have hnode_len : ∀ C ∈ cyclesOf π, (cycNodes C).length = C.card := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
    have hne : (orbitOf π u).Nonempty := ⟨u, self_mem_orbitOf π u⟩
    simp [cycNodes, hne]
  have hnode_nd : ∀ C ∈ cyclesOf π, (cycNodes C).Nodup := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
    have hne : (orbitOf π u).Nonempty := ⟨u, self_mem_orbitOf π u⟩
    set x₀ := (orbitOf π u).min' hne
    have hx0 : x₀ ∈ orbitOf π u := Finset.min'_mem _ hne
    have hcard : (orbitOf π u).card = lenK k π x₀ := by
      rw [← orbitOf_eq_of_sameCycle (mem_orbitOf.mp hx0), card_orbitOf]
    simp only [cycNodes, hne, ↓reduceDIte]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · have hper : (π : Fin k → Fin k)^[b - a] x₀ = x₀ := by
        apply π.injective.iterate a
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]; exact hab.symm
      have := lenK_minimal k π x₀ (by omega) hper; omega
    · have hper : (π : Fin k → Fin k)^[a - b] x₀ = x₀ := by
        apply π.injective.iterate b
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]; exact hab
      have := lenK_minimal k π x₀ (by omega) hper; omega
  have hall_nd : allNodes.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun C hC => hnode_nd C ((Finset.mem_toList).mp hC), ?_⟩
    exact hnd_cyc.imp_of_mem fun {C₁ C₂} h1 h2 hne x hx1 hx2 => by
      have hC1 := (Finset.mem_toList).mp h1
      have hC2 := (Finset.mem_toList).mp h2
      exact Finset.disjoint_left.mp (orbitOf_disjoint_of_ne hC1 hC2 hne)
        ((hnode_mem C₁ hC1 x).mp hx1) ((hnode_mem C₂ hC2 x).mp hx2)
  have hall_len : allNodes.length = k := by
    rw [List.length_flatMap]
    have h1 : (cycL.map (fun C => (cycNodes C).length)).sum = (cycL.map Finset.card).sum := by
      congr 1; exact List.map_congr_left fun C hC => hnode_len C ((Finset.mem_toList).mp hC)
    rw [h1]
    have h2 : (cycL.map Finset.card).sum = ∑ C ∈ cyclesOf π, C.card := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [h2, ← Finset.card_biUnion (fun C₁ h1 C₂ h2 hne => orbitOf_disjoint_of_ne h1 h2 hne)]
    change ((cyclesOf π).biUnion id).card = k
    rw [cyclesOf_biUnion, Finset.card_univ, Fintype.card_fin]
  let φFun : Fin k → Fin k := fun p => allNodes[p.val]'(by omega)
  have hφ_inj : Function.Injective φFun := fun a b hab => Fin.ext
    ((List.Nodup.getElem_inj_iff hall_nd).mp hab)
  let φ : Perm (Fin k) := Equiv.ofBijective φFun (Finite.injective_iff_bijective.mp hφ_inj)
  refine ⟨φ, ?_⟩
  intro D hD
  rcases Finset.mem_image.mp hD with ⟨p₀, _, rfl⟩
  let C := orbitOf π (φ p₀)
  have hC : C ∈ cyclesOf π := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hC_in : C ∈ cycL := (Finset.mem_toList).mpr hC
  obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hC_in
  let L := (l₁.flatMap cycNodes).length
  have hflat : allNodes = l₁.flatMap cycNodes ++ cycNodes C ++ l₂.flatMap cycNodes := by
    change cycL.flatMap cycNodes = _
    rw [hl_eq, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hC_len := hnode_len C hC
  have hLk : L + C.card ≤ k := by
    have h := congrArg List.length hflat
    rw [hall_len, List.length_append, List.length_append, hC_len] at h; omega
  have hneC : C.Nonempty := ⟨φ p₀, self_mem_orbitOf π (φ p₀)⟩
  set x₀ := C.min' hneC
  have hφ_block : ∀ r : ℕ, (hr : r < C.card) →
      φ ⟨L + r, by omega⟩ = (π : Fin k → Fin k)^[r] x₀ := by
    intro r hr
    change allNodes[L + r]'(by omega) = _
    have hget : allNodes[L + r]'(by omega) = (cycNodes C)[r]'(by omega) := by
      have h1 : (l₁.flatMap cycNodes ++ cycNodes C ++ l₂.flatMap cycNodes)[L + r]'(by
          rw [← hflat]; omega) = (cycNodes C)[r]'(by omega) := by
        rw [List.getElem_append_left (by simp [L, hC_len]; omega),
          List.getElem_append_right (by omega)]
        simp [L]
      simpa [hflat] using h1
    rw [hget]
    simp [cycNodes, hneC, x₀]
  have hmem_D : ∀ x : Fin k, x ∈ orbitOf (φ⁻¹ * π * φ) p₀ ↔ L ≤ x.val ∧ x.val < L + C.card := by
    intro x
    have h1 : x ∈ orbitOf (φ⁻¹ * π * φ) p₀ ↔ φ x ∈ C := by
      rw [mem_orbitOf, mem_orbitOf]
      have hsc := sameCycle_iff_exists_nat_iterate (π := φ⁻¹ * π * φ) (x := p₀) (y := x)
      have hsc2 := sameCycle_iff_exists_nat_iterate (π := π) (x := φ p₀) (y := φ x)
      rw [hsc, hsc2]
      have hit : ∀ n, ((φ⁻¹ * π * φ : Perm (Fin k)) : Fin k → Fin k)^[n] p₀ = x ↔
          (π : Fin k → Fin k)^[n] (φ p₀) = φ x := fun n => by
        have h := iterate_perm_conj φ⁻¹ π n (φ p₀)
        rw [inv_inv, show φ⁻¹ (φ p₀) = p₀ from by rw [Perm.inv_def, Equiv.symm_apply_apply]] at h
        constructor
        · intro heq; rw [← heq, h, Perm.inv_def, Equiv.apply_symm_apply]
        · intro heq; rw [h, heq, Perm.inv_def, Equiv.symm_apply_apply]
      exact exists_congr hit
    rw [h1, ← hnode_mem C hC (φ x)]
    constructor
    · intro hmem
      obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
      rw [hC_len] at hr
      have hget' : (cycNodes C)[r]'(by omega) = (π : Fin k → Fin k)^[r] x₀ := by
        simp [cycNodes, hneC, x₀]
      have hx_eq : x = ⟨L + r, by omega⟩ := φ.injective (by rw [hφ_block r hr, ← hget', hget])
      rw [hx_eq]; dsimp only; omega
    · rintro ⟨hlo, hhi⟩
      have hEq : x = ⟨L + (x.val - L), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hEq, hφ_block (x.val - L) (by omega)]
      simp only [cycNodes, hneC, ↓reduceDIte, List.mem_map, List.mem_range]
      exact ⟨x.val - L, by omega, rfl⟩
  have hD_card : (orbitOf (φ⁻¹ * π * φ) p₀).card = C.card := by
    have heq : orbitOf (φ⁻¹ * π * φ) p₀ =
        (Finset.range C.card).attach.image (fun r => (⟨L + r.1, by have := Finset.mem_range.mp r.2; omega⟩ : Fin k)) := by
      ext x; rw [hmem_D]
      simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff,
        true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨x.val - L, by omega, by omega⟩,
             fun ⟨r, hr, heq⟩ => ⟨by omega, by omega⟩⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_attach, Finset.card_range]
  refine ⟨L, hD_card ▸ hLk, fun x => by rw [hD_card]; exact hmem_D x, ?_⟩
  intro r hr
  have hrC : r < C.card := hD_card ▸ hr
  have hgoal : (φ⁻¹ * π * φ) ⟨L + r, by omega⟩ =
      ⟨L + (r + 1) % C.card, by have := Nat.mod_lt (r + 1) (by omega : 0 < C.card); omega⟩ := by
    apply φ.injective
    have hL1 : φ ((φ⁻¹ * π * φ) ⟨L + r, by omega⟩) = π (φ ⟨L + r, by omega⟩) := by
      change φ (φ⁻¹ (π (φ ⟨L + r, by omega⟩))) = _; rw [Perm.inv_def, Equiv.apply_symm_apply]
    rw [hL1, hφ_block r hrC, hφ_block ((r + 1) % C.card) (Nat.mod_lt _ (by omega))]
    rw [← Function.iterate_succ_apply' (π : Fin k → Fin k) r x₀]
    by_cases hlast : r + 1 < C.card
    · rw [Nat.mod_eq_of_lt hlast]
    · have heq : r + 1 = C.card := by omega
      change (π : Fin k → Fin k)^[r + 1] x₀ = (π : Fin k → Fin k)^[(r + 1) % C.card] x₀
      rw [heq, Nat.mod_self, Function.iterate_zero, id_eq]
      have hlen_x0 : lenK k π x₀ = C.card := by
        rw [← card_orbitOf, orbitOf_eq_of_sameCycle (mem_orbitOf.mp (Finset.min'_mem _ hneC))]
      rw [← hlen_x0, iterate_lenK]
  exact hgoal.trans (Fin.ext (by dsimp only; rw [hD_card]))

noncomputable def blockRep {k : ℕ} (π : Perm (Fin k)) : Perm (Fin k) :=
  (Classical.choose (exists_conj_isBlockCyclic π))⁻¹ * π *
    Classical.choose (exists_conj_isBlockCyclic π)

lemma blockRep_isBlockCyclic {k : ℕ} (π : Perm (Fin k)) :
    IsBlockCyclic (blockRep π) :=
  Classical.choose_spec (exists_conj_isBlockCyclic π)

lemma H_m_blockRep_eq {k m : ℕ} (g : (ℕ → ℝ) → ℝ) (π : Perm (Fin k)) :
    H_m k m (fun τ => g (ranksK k τ)) (blockRep π) = H_m k m (fun τ => g (ranksK k τ)) π := by
  set φ := Classical.choose (exists_conj_isBlockCyclic π)
  unfold blockRep H_m; congr 1
  refine Fintype.sum_equiv (Equiv.ofBijective (fun ι : Fin m ↪ Fin k => ι.trans φ.toEmbedding)
    ⟨fun _ _ h => Function.Embedding.ext fun i => φ.injective (congrFun (congrArg DFunLike.coe h) i),
     fun ι' => ⟨ι'.trans φ⁻¹.toEmbedding, Function.Embedding.ext fun i => by
       change φ (φ⁻¹ (ι' i)) = ι' i; rw [Perm.inv_def, Equiv.apply_symm_apply]⟩⟩) _ _ fun ι => ?_
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hconj : φ * (φ⁻¹ * π * φ * embedPerm ι ρ) * φ⁻¹ =
      π * embedPerm (ι.trans φ.toEmbedding) ρ := by
    have hemb : φ * embedPerm ι ρ * φ⁻¹ = embedPerm (ι.trans φ.toEmbedding) ρ := by
      refine Perm.ext fun x => ?_
      by_cases h : ∃ i, φ (ι i) = x
      · rcases h with ⟨i, rfl⟩
        change φ (embedPerm ι ρ (φ⁻¹ (φ (ι i)))) = _
        rw [Perm.inv_def, Equiv.symm_apply_apply, embedPerm_apply_mem]
        exact (embedPerm_apply_mem (ι.trans φ.toEmbedding) ρ i).symm
      · push Not at h
        have h1 : ∀ i, ι i ≠ φ⁻¹ x := fun i hi => h i (by rw [hi, Perm.inv_def, Equiv.apply_symm_apply])
        have h2 : ∀ i, (ι.trans φ.toEmbedding) i ≠ x := fun i => h i
        change φ (embedPerm ι ρ (φ⁻¹ x)) = _
        rw [embedPerm_apply_not_mem ι ρ h1, Perm.inv_def, Equiv.apply_symm_apply,
          embedPerm_apply_not_mem _ ρ h2]
    rw [← hemb]; group
  apply congrArg g
  ext i
  change ranksK k (φ⁻¹ * π * φ * embedPerm ι ρ) i =
    ranksK k (π * embedPerm (ι.trans φ.toEmbedding) ρ) i
  rw [← ranksK_conj_inv k φ, hconj]

private lemma orbitOf_blockRep_image {k : ℕ} (π : Perm (Fin k)) (x : Fin k) :
    let φ := Classical.choose (exists_conj_isBlockCyclic π)
    (orbitOf (blockRep π) x).image φ = orbitOf π (φ x) := by
  intro φ
  ext y; simp only [Finset.mem_image, mem_orbitOf, sameCycle_iff_exists_nat_iterate]
  constructor
  · rintro ⟨z, ⟨n, hn⟩, rfl⟩
    refine ⟨n, ?_⟩
    have h := iterate_perm_conj φ⁻¹ π n (φ x)
    rw [inv_inv, show φ⁻¹ (φ x) = x from by rw [Perm.inv_def, Equiv.symm_apply_apply]] at h
    change ((φ⁻¹ * π * φ : Perm (Fin k)) : Fin k → Fin k)^[n] x = z at hn
    rw [← hn, h, Perm.inv_def, Equiv.apply_symm_apply]
  · rintro ⟨n, rfl⟩
    refine ⟨((blockRep π : Perm (Fin k)) : Fin k → Fin k)^[n] x, ⟨n, rfl⟩, ?_⟩
    have h := iterate_perm_conj φ⁻¹ π n (φ x)
    rw [inv_inv, show φ⁻¹ (φ x) = x from by rw [Perm.inv_def, Equiv.symm_apply_apply]] at h
    change φ (((φ⁻¹ * π * φ : Perm (Fin k)) : Fin k → Fin k)^[n] x) = _
    rw [h, Perm.inv_def, Equiv.apply_symm_apply]

lemma card_cyclesOf_blockRep_filter {k : ℕ} (π : Perm (Fin k)) (ℓ : ℕ) :
    ((cyclesOf (blockRep π)).filter (fun C => C.card = ℓ)).card =
      ((cyclesOf π).filter (fun C => C.card = ℓ)).card := by
  set φ := Classical.choose (exists_conj_isBlockCyclic π)
  refine Finset.card_bij (fun C _ => C.image φ) ?_ ?_ ?_
  · intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCcyc, hcard⟩
    rcases Finset.mem_image.mp hCcyc with ⟨x, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, by rw [Finset.card_image_of_injective _ φ.injective, hcard]⟩
    rw [orbitOf_blockRep_image]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro _ _ _ _ heq; exact Finset.image_injective φ.injective heq
  · intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hDcyc, hcard⟩
    rcases Finset.mem_image.mp hDcyc with ⟨y, _, rfl⟩
    have heq : (orbitOf (blockRep π) (φ⁻¹ y)).image φ = orbitOf π y := by
      rw [orbitOf_blockRep_image, Perm.inv_def, Equiv.apply_symm_apply]
    refine ⟨orbitOf (blockRep π) (φ⁻¹ y), Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, heq⟩
    rw [← Finset.card_image_of_injective _ φ.injective, heq, hcard]

lemma card_hitCycles_blockRep {k : ℕ} (π : Perm (Fin k)) (S : Finset (Fin k)) :
    let φ := Classical.choose (exists_conj_isBlockCyclic π)
    (hitCycles (blockRep π) S).card = (hitCycles π (S.image φ)).card := by
  intro φ
  refine Finset.card_bij (fun C _ => C.image φ) ?_ ?_ ?_
  · intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCcyc, ⟨x, hx⟩⟩
    rcases Finset.mem_inter.mp hx with ⟨hxC, hxS⟩
    rcases Finset.mem_image.mp hCcyc with ⟨u, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, ⟨φ x, Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ hxC, Finset.mem_image_of_mem _ hxS⟩⟩⟩
    rw [orbitOf_blockRep_image]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro _ _ _ _ h; exact Finset.image_injective φ.injective h
  · intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hDcyc, ⟨y, hy⟩⟩
    rcases Finset.mem_inter.mp hy with ⟨hyD, hyS⟩
    rcases Finset.mem_image.mp hyS with ⟨x, hxS, rfl⟩
    rcases Finset.mem_image.mp hDcyc with ⟨u, _, rfl⟩
    have heq : (orbitOf (blockRep π) (φ⁻¹ u)).image φ = orbitOf π u := by
      rw [orbitOf_blockRep_image, Perm.inv_def, Equiv.apply_symm_apply]
    refine ⟨orbitOf (blockRep π) (φ⁻¹ u), Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ⟨x, Finset.mem_inter.mpr ⟨?_, hxS⟩⟩⟩, heq⟩
    rw [← heq] at hyD
    rcases Finset.mem_image.mp hyD with ⟨z, hz, hzx⟩
    exact φ.injective hzx ▸ hz

def isFirstPt {k m : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k)) (hS : S.card = m)
    (q : Fin m) : Prop :=
  let s := S.orderEmbOfFin hS
  ∀ q' : Fin m, τ.SameCycle (s q) (s q') → q ≤ q'

lemma card_firstPt_eq_hitCycles {k m : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k))
    (hS : S.card = m) :
    (Finset.univ.filter (isFirstPt τ S hS)).card = (hitCycles τ S).card := by
  set s := S.orderEmbOfFin hS
  have hrange : ∀ x, x ∈ S ↔ ∃ q : Fin m, s q = x := fun x => by
    have := Finset.range_orderEmbOfFin S hS; rw [← Finset.mem_coe, ← this, Set.mem_range]
  refine Finset.card_bij (fun q _ => orbitOf τ (s q)) ?_ ?_ ?_
  · intro q _
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      ⟨s q, Finset.mem_inter.mpr ⟨self_mem_orbitOf τ (s q), (hrange _).mpr ⟨q, rfl⟩⟩⟩⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have hsc : τ.SameCycle (s q₁) (s q₂) := orbitOf_eq_iff.mp heq
    exact le_antisymm ((Finset.mem_filter.mp hq₁).2 q₂ hsc)
      ((Finset.mem_filter.mp hq₂).2 q₁ hsc.symm)
  · intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCcyc, ⟨x, hx⟩⟩
    rcases Finset.mem_inter.mp hx with ⟨hxC, hxS⟩
    obtain ⟨q₀, rfl⟩ := (hrange x).mp hxS
    have hne : (Finset.univ.filter (fun q : Fin m => τ.SameCycle (s q₀) (s q))).Nonempty :=
      ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Perm.SameCycle.refl _ _⟩⟩
    let qm := (Finset.univ.filter (fun q : Fin m => τ.SameCycle (s q₀) (s q))).min' hne
    have hqm_sc : τ.SameCycle (s q₀) (s qm) := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    refine ⟨qm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q' hsc =>
      Finset.min'_le _ q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqm_sc.trans hsc⟩)⟩, ?_⟩
    rcases Finset.mem_image.mp hCcyc with ⟨u, _, rfl⟩
    exact orbitOf_eq_of_sameCycle ((mem_orbitOf.mp hxC).trans hqm_sc)

lemma inArc_eq_bigGapInt_of_not_firstPt {k m : ℕ} {τ : Perm (Fin k)} (hbc : IsBlockCyclic τ)
    (S : Finset (Fin k)) (hS : S.card = m) {q : Fin m} (hnf : ¬ isFirstPt τ S hS q) :
    inArc τ S ((S.orderEmbOfFin hS) q) = bigGapInt S hS q := by
  set s := S.orderEmbOfFin hS
  have hrange : ∀ x, x ∈ S ↔ ∃ r : Fin m, s r = x := fun x => by
    have := Finset.range_orderEmbOfFin S hS; rw [← Finset.mem_coe, ← this, Set.mem_range]
  dsimp only [isFirstPt] at hnf; push Not at hnf
  rcases hnf with ⟨q', hsc', hq'lt⟩
  have hqpos : 0 < q.val := by have : q'.val < q.val := hq'lt; omega
  let q1 : Fin m := ⟨q.val - 1, by omega⟩
  have hgap : bigGapInt S hS q = (s q).val - (s q1).val := by simp [bigGapInt, s, hqpos, q1]
  rw [hgap]
  obtain ⟨L, hLk, hCmem, hCstep⟩ := hbc (orbitOf τ (s q)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hsq_mem := (hCmem (s q)).mp (self_mem_orbitOf τ (s q))
  have hsq'_mem := (hCmem (s q')).mp (mem_orbitOf.mpr hsc')
  have hq'le1 : q' ≤ q1 := by show q'.val ≤ q.val - 1; have : q'.val < q.val := hq'lt; omega
  have hq1lt : q1 < q := by show q.val - 1 < q.val; omega
  have hv_le1 : (s q').val ≤ (s q1).val := s.monotone hq'le1
  have hv_lt2 : (s q1).val < (s q).val := s.strictMono hq1lt
  have hsq1_in : L ≤ (s q1).val ∧ (s q1).val < L + (orbitOf τ (s q)).card := ⟨by omega, by omega⟩
  -- Walking backwards along τ⁻¹ from s q for d ≤ (s q).val - L subtracts d from val
  have hback : ∀ d : ℕ, d ≤ (s q).val - L →
      ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[d] (s q) = ⟨(s q).val - d, by omega⟩ := by
    intro d hd; induction d with
    | zero => ext; simp
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      rw [Perm.inv_def, Equiv.symm_apply_eq]
      have hr : (s q).val - (d + 1) - L < (orbitOf τ (s q)).card := by omega
      have hst := hCstep ((s q).val - (d + 1) - L) hr
      have h1 : L + ((s q).val - (d + 1) - L) = (s q).val - (d + 1) := by omega
      have h2 : (((s q).val - (d + 1) - L) + 1) % (orbitOf τ (s q)).card =
          (s q).val - d - L := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h3 : L + ((s q).val - d - L) = (s q).val - d := by omega
      convert hst.symm using 1
      · ext; dsimp only; rw [h2, h3]
      · congr 1; ext; dsimp only; exact h1.symm
  have hin := inArc_spec τ S ((hrange _).mpr ⟨q, rfl⟩)
  have hd_le : (s q).val - (s q1).val ≤ (s q).val - L := by omega
  have hhit : ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[(s q).val - (s q1).val] (s q) = s q1 := by
    rw [hback _ hd_le]; ext; dsimp only; omega
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    exact hin.2.2.2 ((s q).val - (s q1).val) (by omega) hgt
      (by rw [hhit]; exact (hrange _).mpr ⟨q1, rfl⟩)
  · by_contra hlt; push Not at hlt
    have hmem := hin.2.2.1
    rw [hback _ (by omega)] at hmem
    obtain ⟨r, hr⟩ := (hrange _).mp hmem
    have hrval : (s r).val = (s q).val - inArc τ S (s q) := by rw [hr]
    have hr_lt : r < q := by
      by_contra hge; push Not at hge; have := s.monotone hge; change (s q).val ≤ (s r).val at this
      have := hin.1; omega
    have hr_le : r ≤ q1 := by show r.val ≤ q.val - 1; have : r.val < q.val := hr_lt; omega
    have := s.monotone hr_le; change (s r).val ≤ (s q1).val at this; omega

/-! ## Section 4: Subset Disjointness, `E[U^2] ≤ 8/m^2`, Q40 Tail, and `M` Tail -/

noncomputable def uncutMass {k : ℕ} (τ : Perm (Fin k)) (S : Finset (Fin k)) : ℝ :=
  ∑ C ∈ cyclesOf τ \ hitCycles τ S, (C.card : ℝ) / (k : ℝ)

lemma uncutMass_blockRep {k : ℕ} (π : Perm (Fin k)) (S : Finset (Fin k)) :
    let φ := Classical.choose (exists_conj_isBlockCyclic π)
    uncutMass (blockRep π) S = uncutMass π (S.image φ) := by
  intro φ
  unfold uncutMass
  refine sum_bij (fun C _ => C.image φ) ?_ ?_ ?_
    (fun C _ => by rw [card_image_of_injective _ φ.injective])
  · intro C hC
    rcases mem_sdiff.mp hC with ⟨hCcyc, hnot⟩
    rcases mem_image.mp hCcyc with ⟨u, _, rfl⟩
    refine mem_sdiff.mpr ⟨by rw [orbitOf_blockRep_image]; exact mem_image_of_mem _ (mem_univ _),
      fun hm => hnot (mem_filter.mpr ⟨hCcyc, ?_⟩)⟩
    rcases (mem_filter.mp hm).2 with ⟨y, hy⟩
    rcases mem_inter.mp hy with ⟨hyO, hyS⟩
    rcases mem_image.mp hyS with ⟨x, hxS, rfl⟩
    rcases mem_image.mp hyO with ⟨z, hz, hzx⟩
    exact ⟨x, mem_inter.mpr ⟨φ.injective hzx ▸ hz, hxS⟩⟩
  · intro _ _ _ _ h; exact image_injective φ.injective h
  · intro D hD
    rcases mem_sdiff.mp hD with ⟨hDcyc, hnot⟩
    rcases mem_image.mp hDcyc with ⟨u, _, rfl⟩
    have heq : (orbitOf (blockRep π) (φ⁻¹ u)).image φ = orbitOf π u := by
      rw [orbitOf_blockRep_image, Perm.inv_def, Equiv.apply_symm_apply]
    refine ⟨orbitOf (blockRep π) (φ⁻¹ u), mem_sdiff.mpr
      ⟨mem_image_of_mem _ (mem_univ _), fun hm => hnot (mem_filter.mpr ⟨hDcyc, ?_⟩)⟩, heq⟩
    rcases (mem_filter.mp hm).2 with ⟨x, hx⟩
    rcases mem_inter.mp hx with ⟨hxO, hxS⟩
    exact ⟨φ x, mem_inter.mpr ⟨heq ▸ mem_image_of_mem _ hxO, mem_image_of_mem _ hxS⟩⟩


end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeArcs
