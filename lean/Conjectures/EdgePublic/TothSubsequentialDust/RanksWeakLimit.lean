import Mathlib
import Conjectures.EdgePublic.TothSubsequentialDust.BaseAvg

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set

namespace TothSubDust

/-!
# Cycle Ranks Combinatorics & Subsequential Weak-Limit Transfer

Proves:
1. Exact characterization of `above` and `ranks` via sorted cycle lengths of `σ : Equiv.Perm (X d l)`:
   `ranks d l σ` is antitone, nonnegative, sums to `1`, satisfies `ranks i ≤ 1 / (i + 1)`,
   the short-cycle upper bound `(∑ i < M, ranks i) + (#{x | len x ≤ B} / V) ≤ 1 + M * B / V`,
   and the soft-pin exponential comparison
   `f_{K, J}(ranks d l σ) ≤ exp(K^2 / V) * S_K(d, l, K, σ) + K / (J + 1)`.
2. A.s. nonnegativity and summability `∑' i, Y θ i ≤ 1` for any subsequential weak limit `(Y, ν)`.
3. **Step 2A (Moment-to-a.s. transfer)**: if `avg (S_K^m) ≤ (u + δ)^m + δ` for large `K` then `l`,
   then `ν {θ | 1 - ∑' i, Y θ i ≤ u} = 1`.
-/

section RanksCombinatorics

/-- Exact definition of `above` matching the frozen statement. -/
noncomputable def above (d l : ℕ) (σ : Equiv.Perm (X d l)) (j : ℕ) : ℝ :=
  ∑ x : X d l, if j ≤ len d l σ x then (1 : ℝ) / len d l σ x else 0

/-- Exact definition of `ranks` matching the frozen statement. -/
noncomputable def ranks (d l : ℕ) (σ : Equiv.Perm (X d l)) (i : ℕ) : ℝ :=
  ((((Finset.range (V d l + 1)).filter (fun j => (i : ℝ) < above d l σ j)).sup id : ℕ) : ℝ) / V d l

/-- Soft-pin average `S_K(σ) = (1 / V) * ∑ x, (1 - K / V) ^ (len x)`. -/
noncomputable def softPinAvg (d l : ℕ) (K : ℝ) (σ : Equiv.Perm (X d l)) : ℝ :=
  (∑ x : X d l, (1 - K / (V d l : ℝ)) ^ (len d l σ x)) / (V d l : ℝ)

/-- Continuous bounded test function `f_{K, J}(y)` on `ℕ → ℝ`. -/
noncomputable def testDust (K : ℝ) (J : ℕ) (y : ℕ → ℝ) : ℝ :=
  max 0 (min 1 (1 - ∑ i ∈ Finset.range J, max 0 (y i) * (1 - Real.exp (-K * max 0 (y i)))))

lemma cycleSet_eq_of_mem_base {d l : ℕ} (σ : Equiv.Perm (X d l)) {x y : X d l}
    (hy : y ∈ cycleSet d l σ x) : cycleSet d l σ y = cycleSet d l σ x := by
  ext z
  rw [mem_cycleSet_iff_iterate, mem_cycleSet_iff_iterate]
  obtain ⟨k, rfl⟩ := (mem_cycleSet_iff_iterate d l σ x y).mp hy
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + k, by rw [Function.iterate_add_apply]⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨hpos, _, hret, _⟩ := len_spec d l σ x
    have hmul (q : ℕ) : (σ : X d l → X d l)^[len d l σ x * q] x = x := by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hret, ih]
    let q := k / len d l σ x + 1
    have hk_le : k ≤ len d l σ x * q := by
      dsimp only [q]
      have h1 : k < len d l σ x * (k / len d l σ x) + len d l σ x := by
        have := Nat.div_add_mod k (len d l σ x)
        have := Nat.mod_lt k hpos
        omega
      nlinarith
    refine ⟨m + (len d l σ x * q - k), ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_assoc, Nat.sub_add_cancel hk_le,
      Function.iterate_add_apply, hmul]

lemma mem_cycleSet_self_base {d l : ℕ} (σ : Equiv.Perm (X d l)) (x : X d l) :
    x ∈ cycleSet d l σ x :=
  (mem_cycleSet_iff_iterate d l σ x x).mpr ⟨0, rfl⟩

/-- The finite set of distinct cycles of `σ`. -/
noncomputable def cyclesOf (d l : ℕ) (σ : Equiv.Perm (X d l)) : Finset (Finset (X d l)) :=
  (Finset.univ : Finset (X d l)).image (cycleSet d l σ)

/-- Sum of any function of `len d l σ x` over `x : X d l` equals the weighted sum over `cyclesOf`. -/
lemma sum_len_eq_sum_cycles {d l : ℕ} (σ : Equiv.Perm (X d l)) (g : ℕ → ℝ) :
    (∑ x : X d l, g (len d l σ x)) = ∑ c ∈ cyclesOf d l σ, (c.card : ℝ) * g c.card := by
  have hpart : (Finset.univ : Finset (X d l)) = (cyclesOf d l σ).biUnion id := by
    ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, cyclesOf, Finset.mem_image, id_eq, true_iff]
    exact ⟨cycleSet d l σ x, ⟨x, trivial, rfl⟩, mem_cycleSet_self_base σ x⟩
  have hdisj : Set.PairwiseDisjoint (cyclesOf d l σ : Set (Finset (X d l))) id := by
    intro c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_image.mp hc₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨x₂, _, rfl⟩
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rw [← cycleSet_eq_of_mem_base σ hz₁, ← cycleSet_eq_of_mem_base σ hz₂]
  conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun c hc => ?_
  rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
  have hlen (y : X d l) (hy : y ∈ cycleSet d l σ x) : len d l σ y = (cycleSet d l σ x).card := by
    rw [len_eq_cycleSet_card, cycleSet_eq_of_mem_base σ hy]
  calc (∑ y ∈ cycleSet d l σ x, g (len d l σ y))
      = ∑ _y ∈ cycleSet d l σ x, g (cycleSet d l σ x).card :=
        Finset.sum_congr rfl fun y hy => by rw [hlen y hy]
    _ = ((cycleSet d l σ x).card : ℝ) * g (cycleSet d l σ x).card := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- `above d l σ j` equals the number of cycles of `σ` of cardinality at least `j`. -/
lemma above_eq_card_cycles (d l : ℕ) (σ : Equiv.Perm (X d l)) (j : ℕ) :
    above d l σ j = (((cyclesOf d l σ).filter fun c => j ≤ c.card).card : ℝ) := by
  unfold above
  rw [sum_len_eq_sum_cycles σ (fun n => if j ≤ n then (1 : ℝ) / (n : ℝ) else 0)]
  have hterm (c : Finset (X d l)) (hc : c ∈ cyclesOf d l σ) :
      (c.card : ℝ) * (if j ≤ c.card then (1 : ℝ) / (c.card : ℝ) else 0) =
      if j ≤ c.card then (1 : ℝ) else 0 := by
    rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
    have hc_pos : (0 : ℝ) < ((cycleSet d l σ x).card : ℝ) := by
      rw [← len_eq_cycleSet_card]; exact_mod_cast (len_spec d l σ x).1
    split_ifs
    · field_simp [hc_pos.ne']
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Cycle lengths of `σ` sorted in descending order (padded with `0`). -/
noncomputable def sortedCycleLens (d l : ℕ) (σ : Equiv.Perm (X d l)) : List ℕ :=
  ((cyclesOf d l σ).val.map Finset.card).sort (· ≥ ·)

/-- `i`-th largest cycle length of `σ` (`0` if `i ≥ (cyclesOf d l σ).card`). -/
noncomputable def nthCycleLen (d l : ℕ) (σ : Equiv.Perm (X d l)) (i : ℕ) : ℕ :=
  (sortedCycleLens d l σ).getD i 0

private lemma sortedCycleLens_length (d l : ℕ) (σ : Equiv.Perm (X d l)) :
    (sortedCycleLens d l σ).length = (cyclesOf d l σ).card := by
  unfold sortedCycleLens
  rw [Multiset.length_sort, Multiset.card_map, Finset.card_def]

private lemma sortedCycleLens_sorted (d l : ℕ) (σ : Equiv.Perm (X d l)) :
    (sortedCycleLens d l σ).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

private lemma nthCycleLen_antitone (d l : ℕ) (σ : Equiv.Perm (X d l)) :
    Antitone (nthCycleLen d l σ) := by
  intro a b hab
  unfold nthCycleLen
  set L := sortedCycleLens d l σ
  by_cases hb : b < L.length
  · have ha : a < L.length := lt_of_le_of_lt hab hb
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (sortedCycleLens_sorted d l σ) a b ha hb hlt
  · rw [List.getD_eq_default _ _ (not_lt.mp hb)]
    exact Nat.zero_le _

private lemma nthCycleLen_pos_of_lt (d l : ℕ) (σ : Equiv.Perm (X d l))
    {i : ℕ} (hi : i < (cyclesOf d l σ).card) : 0 < nthCycleLen d l σ i := by
  unfold nthCycleLen
  have hlen := sortedCycleLens_length d l σ
  rw [List.getD_eq_getElem _ _ (by omega)]
  have hmem : (sortedCycleLens d l σ)[i]'(by omega) ∈ sortedCycleLens d l σ := List.getElem_mem _
  have hmem_ms : (sortedCycleLens d l σ)[i]'(by omega) ∈ (cyclesOf d l σ).val.map Finset.card := by
    rwa [← Multiset.mem_sort (· ≥ ·)]
  rcases Multiset.mem_map.mp hmem_ms with ⟨c, hc, hceq⟩
  rcases Finset.mem_image.mp (Finset.mem_def.mpr hc) with ⟨x, _, rfl⟩
  rw [← hceq, ← len_eq_cycleSet_card]
  exact (len_spec d l σ x).1

private lemma nthCycleLen_le_V (d l : ℕ) (σ : Equiv.Perm (X d l)) (i : ℕ) :
    nthCycleLen d l σ i ≤ V d l := by
  unfold nthCycleLen
  by_cases hi : i < (sortedCycleLens d l σ).length
  · rw [List.getD_eq_getElem _ _ hi]
    have hmem : (sortedCycleLens d l σ)[i]'hi ∈ sortedCycleLens d l σ := List.getElem_mem _
    have hmem_ms : (sortedCycleLens d l σ)[i]'hi ∈ (cyclesOf d l σ).val.map Finset.card := by
      rwa [← Multiset.mem_sort (· ≥ ·)]
    rcases Multiset.mem_map.mp hmem_ms with ⟨c, _, hc⟩
    rw [← hc]
    exact (Finset.card_le_univ c).trans_eq (card_X d l)
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; exact Nat.zero_le _

private lemma count_ge_eq_card_cycles_ge (d l : ℕ) (σ : Equiv.Perm (X d l)) (j : ℕ) :
    ((Finset.range (cyclesOf d l σ).card).filter fun i => j ≤ nthCycleLen d l σ i).card =
      ((cyclesOf d l σ).filter fun c => j ≤ c.card).card := by
  have hms_eq : ((sortedCycleLens d l σ : Multiset ℕ).filter fun n => j ≤ n) =
      (((cyclesOf d l σ).val.map Finset.card).filter fun n => j ≤ n) := by
    unfold sortedCycleLens; rw [Multiset.sort_eq]
  have hcard_ms := congrArg Multiset.card hms_eq
  have hRHS : Multiset.card (((cyclesOf d l σ).val.map Finset.card).filter fun n => j ≤ n) =
      ((cyclesOf d l σ).filter fun c => j ≤ c.card).card := by
    rw [Multiset.filter_map, Multiset.card_map]; rfl
  have hLHS : Multiset.card ((sortedCycleLens d l σ : Multiset ℕ).filter fun n => j ≤ n) =
      ((Finset.range (cyclesOf d l σ).card).filter fun i => j ≤ nthCycleLen d l σ i).card := by
    rw [Multiset.filter_coe, Multiset.coe_card, ← List.countP_eq_length_filter]
    have hlen := sortedCycleLens_length d l σ
    set L := sortedCycleLens d l σ
    have hcp : L.countP (fun n => decide (j ≤ n)) =
        ((Finset.range L.length).filter fun i => j ≤ L.getD i 0).card := by
      have h1 : ∀ (xs : List ℕ), xs.countP (fun n => decide (j ≤ n)) =
          ((Finset.range xs.length).filter fun i => j ≤ xs.getD i 0).card := by
        intro xs; induction xs with
        | nil => simp
        | cons a tl ih =>
          rw [List.countP_cons, List.length_cons, ih]
          have hsplit : (Finset.range (tl.length + 1)).filter (fun i => j ≤ (a :: tl).getD i 0) =
              (if j ≤ a then {0} else ∅) ∪
                ((Finset.range tl.length).filter (fun i => j ≤ tl.getD i 0)).image (· + 1) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
            cases i with
            | zero =>
              simp only [Nat.zero_lt_succ, true_and, List.getD_cons_zero]
              by_cases hja : j ≤ a <;> simp [hja]
            | succ k =>
              simp only [Nat.succ_lt_succ_iff, List.getD_cons_succ]
              have hnot0 : k + 1 ∉ (if j ≤ a then ({0} : Finset ℕ) else ∅) := by
                split_ifs <;> simp
              simp only [hnot0, false_or]
              constructor
              · intro hk; exact ⟨k, hk, rfl⟩
              · rintro ⟨m, hm, hmk⟩; have : m = k := by omega
                rwa [← this]
          have hdisj : Disjoint (if j ≤ a then ({0} : Finset ℕ) else ∅)
              (((Finset.range tl.length).filter (fun i => j ≤ tl.getD i 0)).image (· + 1)) := by
            refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
            rcases Finset.mem_image.mp hi2 with ⟨m, _, rfl⟩
            split_ifs at hi1 <;> simp at hi1
          rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Nat.succ_injective]
          by_cases hja : j ≤ a <;> simp [hja, Nat.add_comm]
      exact h1 L
    simpa [L, hlen, nthCycleLen] using hcp
  rw [← hLHS, ← hRHS, hcard_ms]

/-- **Exact characterization**: `ranks d l σ i = (nthCycleLen d l σ i : ℝ) / V d l`. -/
theorem ranks_eq_nthCycleLen_div (d l : ℕ) (σ : Equiv.Perm (X d l)) (i : ℕ) :
    ranks d l σ i = (nthCycleLen d l σ i : ℝ) / (V d l : ℝ) := by
  unfold ranks
  congr 1; congr 1
  have hiff (j : ℕ) (hj : 1 ≤ j) :
      (i : ℝ) < above d l σ j ↔ j ≤ nthCycleLen d l σ i := by
    rw [above_eq_card_cycles, ← count_ge_eq_card_cycles_ge, Nat.cast_lt]
    constructor
    · intro hlt
      by_cases hi : i < (cyclesOf d l σ).card
      · by_contra hgt; push Not at hgt
        have hsub : ((Finset.range (cyclesOf d l σ).card).filter fun r => j ≤ nthCycleLen d l σ r) ⊆
            Finset.range i := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
          by_contra hir; push Not at hir
          have hanti := nthCycleLen_antitone d l σ hir
          omega
        have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_range i)
        omega
      · have hle : ((Finset.range (cyclesOf d l σ).card).filter fun r => j ≤ nthCycleLen d l σ r).card ≤
            (cyclesOf d l σ).card :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
        omega
    · intro hjle
      have hi : i < (cyclesOf d l σ).card := by
        by_contra hge
        have h0 : nthCycleLen d l σ i = 0 := by
          unfold nthCycleLen
          rw [List.getD_eq_default _ _ (by rw [sortedCycleLens_length]; omega)]
        omega
      have hsub : Finset.range (i + 1) ⊆
          (Finset.range (cyclesOf d l σ).card).filter fun r => j ≤ nthCycleLen d l σ r := by
        intro r hr
        simp only [Finset.mem_range, Finset.mem_filter] at hr ⊢
        refine ⟨by omega, hjle.trans (nthCycleLen_antitone d l σ (by omega))⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      omega
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0; exact Nat.zero_le _
    · exact (hiff j (by omega)).mp hj.2
  · by_cases h0 : nthCycleLen d l σ i = 0
    · rw [h0]; exact Nat.zero_le _
    · have hpos1 : 1 ≤ nthCycleLen d l σ i := Nat.one_le_iff_ne_zero.mpr h0
      refine Finset.le_sup (f := id) ?_
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (nthCycleLen_le_V d l σ i), (hiff _ hpos1).mpr le_rfl⟩

/-- Any function `g : ℕ → ℝ` with `g 0 = 0` summed over `i < V d l` matches the cycle sum! -/
lemma sum_nthCycleLen_eq_sum_cycles {d l : ℕ} (σ : Equiv.Perm (X d l)) (g : ℕ → ℝ) (hg0 : g 0 = 0) :
    (∑ i ∈ Finset.range (V d l), g (nthCycleLen d l σ i)) =
      ∑ c ∈ cyclesOf d l σ, g c.card := by
  have hK_le_V : (cyclesOf d l σ).card ≤ V d l := by
    have hsum := sum_len_eq_sum_cycles σ (fun _ => (1 : ℝ))
    have h1 : (cyclesOf d l σ).card ≤ ∑ c ∈ cyclesOf d l σ, c.card := by
      have : (cyclesOf d l σ).card = ∑ _c ∈ cyclesOf d l σ, 1 := by simp
      rw [this]
      refine Finset.sum_le_sum fun c hc => ?_
      rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
      rw [← len_eq_cycleSet_card]; exact (len_spec d l σ x).1
    have h2 : (∑ c ∈ cyclesOf d l σ, c.card) = V d l := by
      have hcast : ((∑ c ∈ cyclesOf d l σ, c.card : ℕ) : ℝ) = (V d l : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one] at hsum
        simpa only [mul_one, Nat.cast_sum] using hsum.symm
      exact_mod_cast hcast
    omega
  have htrim : (∑ i ∈ Finset.range (V d l), g (nthCycleLen d l σ i)) =
      ∑ i ∈ Finset.range (cyclesOf d l σ).card, g (nthCycleLen d l σ i) := by
    rw [← Finset.sum_subset (Finset.range_mono hK_le_V)]
    intro i hi hnot
    simp only [Finset.mem_range] at hi hnot
    have h0 : nthCycleLen d l σ i = 0 := by
      unfold nthCycleLen
      rw [List.getD_eq_default _ _ (by rw [sortedCycleLens_length]; omega)]
    rw [h0, hg0]
  rw [htrim]
  have hlen := sortedCycleLens_length d l σ
  set L := sortedCycleLens d l σ
  have hlist_sum : (∑ i ∈ Finset.range (cyclesOf d l σ).card, g (nthCycleLen d l σ i)) =
      (L.map g).sum := by
    have h1 : ∀ xs : List ℕ, (∑ i ∈ Finset.range xs.length, g (xs.getD i 0)) = (xs.map g).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons a tl ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons,
          List.getD_cons_zero, add_comm]
        congr 1
    simpa [L, hlen, nthCycleLen] using h1 L
  rw [hlist_sum, ← Multiset.sum_coe, ← Multiset.map_coe]
  have hcoe : (L : Multiset ℕ) = (cyclesOf d l σ).val.map Finset.card := Multiset.sort_eq _ _
  rw [hcoe, Multiset.map_map]
  rfl

lemma ranks_nonneg (d l : ℕ) (σ : Equiv.Perm (X d l)) (i : ℕ) : 0 ≤ ranks d l σ i := by
  rw [ranks_eq_nthCycleLen_div]; positivity

lemma ranks_antitone (d l : ℕ) (σ : Equiv.Perm (X d l)) : Antitone (ranks d l σ) := by
  intro a b hab
  rw [ranks_eq_nthCycleLen_div, ranks_eq_nthCycleLen_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (nthCycleLen_antitone d l σ hab)) (Nat.cast_nonneg _)

lemma ranks_eq_zero_of_ge_V (d l : ℕ) (σ : Equiv.Perm (X d l)) {i : ℕ} (hi : V d l ≤ i) :
    ranks d l σ i = 0 := by
  rw [ranks_eq_nthCycleLen_div]
  have hK_le_V : (cyclesOf d l σ).card ≤ V d l := by
    have hsum := sum_len_eq_sum_cycles σ (fun _ => (1 : ℝ))
    have h1 : (cyclesOf d l σ).card ≤ ∑ c ∈ cyclesOf d l σ, c.card := by
      have : (cyclesOf d l σ).card = ∑ _c ∈ cyclesOf d l σ, 1 := by simp
      rw [this]; refine Finset.sum_le_sum fun c hc => ?_
      rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
      rw [← len_eq_cycleSet_card]; exact (len_spec d l σ x).1
    have h2 : (∑ c ∈ cyclesOf d l σ, c.card) = V d l := by
      have hcast : ((∑ c ∈ cyclesOf d l σ, c.card : ℕ) : ℝ) = (V d l : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one] at hsum
        simpa only [mul_one, Nat.cast_sum] using hsum.symm
      exact_mod_cast hcast
    omega
  have h0 : nthCycleLen d l σ i = 0 := by
    unfold nthCycleLen
    rw [List.getD_eq_default _ _ (by rw [sortedCycleLens_length]; omega)]
  rw [h0, Nat.cast_zero, zero_div]

lemma sum_ranks_range_V (d l : ℕ) (σ : Equiv.Perm (X d l)) :
    (∑ i ∈ Finset.range (V d l), ranks d l σ i) = 1 := by
  have hVpos : (0 : ℝ) < (V d l : ℝ) := by exact_mod_cast V_pos d l
  simp_rw [ranks_eq_nthCycleLen_div]
  rw [← Finset.sum_div, sum_nthCycleLen_eq_sum_cycles σ (fun n => (n : ℝ)) (by simp)]
  have hsum := sum_len_eq_sum_cycles σ (fun _ => (1 : ℝ))
  have hV : (∑ c ∈ cyclesOf d l σ, (c.card : ℝ)) = (V d l : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one] at hsum
    simpa only [mul_one] using hsum.symm
  rw [hV, div_self hVpos.ne']

lemma sum_ranks_range_le_one (d l : ℕ) (σ : Equiv.Perm (X d l)) (M : ℕ) :
    (∑ i ∈ Finset.range M, ranks d l σ i) ≤ 1 := by
  by_cases hM : M ≤ V d l
  · rw [← sum_ranks_range_V d l σ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM)
      (fun i _ _ => ranks_nonneg d l σ i)
  · rw [← sum_ranks_range_V d l σ]
    refine le_of_eq (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm
    exact ranks_eq_zero_of_ge_V d l σ (by simp only [Finset.mem_range] at hi; omega)

lemma ranks_le_inv_succ (d l : ℕ) (σ : Equiv.Perm (X d l)) (i : ℕ) :
    ranks d l σ i ≤ 1 / ((i + 1 : ℕ) : ℝ) := by
  have hi_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hi_pos]
  calc ranks d l σ i * ((i + 1 : ℕ) : ℝ)
      = ∑ _r ∈ Finset.range (i + 1), ranks d l σ i := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ r ∈ Finset.range (i + 1), ranks d l σ r :=
        Finset.sum_le_sum fun r hr => ranks_antitone d l σ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    _ ≤ 1 := sum_ranks_range_le_one d l σ (i + 1)

/-- **Half 1 combinatorial bound**:
`(∑ i < M, ranks d l σ i) + (#{x | len x ≤ B} / V) ≤ 1 + M * B / V`. -/
lemma sum_ranks_add_short_frac_le (d l : ℕ) (σ : Equiv.Perm (X d l)) (M B : ℕ) :
    (∑ i ∈ Finset.range M, ranks d l σ i) +
      (((Finset.univ.filter fun x : X d l => len d l σ x ≤ B).card : ℕ) : ℝ) / (V d l : ℝ) ≤
      1 + ((M * B : ℕ) : ℝ) / (V d l : ℝ) := by
  have hVpos : (0 : ℝ) < (V d l : ℝ) := by exact_mod_cast V_pos d l
  have hshort : (((Finset.univ.filter fun x : X d l => len d l σ x ≤ B).card : ℕ) : ℝ) =
      ∑ i ∈ Finset.range (V d l), if nthCycleLen d l σ i ≤ B then (nthCycleLen d l σ i : ℝ) else 0 := by
    have h1 : (((Finset.univ.filter fun x : X d l => len d l σ x ≤ B).card : ℕ) : ℝ) =
        ∑ x : X d l, if len d l σ x ≤ B then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, sum_len_eq_sum_cycles σ (fun n => if n ≤ B then (1 : ℝ) else 0)]
    have h2 : (∑ c ∈ cyclesOf d l σ, (c.card : ℝ) * (if c.card ≤ B then (1 : ℝ) else 0)) =
        ∑ c ∈ cyclesOf d l σ, if c.card ≤ B then (c.card : ℝ) else 0 :=
      Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    rw [h2, ← sum_nthCycleLen_eq_sum_cycles σ (fun n => if n ≤ B then (n : ℝ) else 0) (by simp)]
  have htop : (∑ i ∈ Finset.range M, ranks d l σ i) =
      (∑ i ∈ Finset.range (min M (V d l)), (nthCycleLen d l σ i : ℝ)) / (V d l : ℝ) := by
    rw [Finset.sum_div]
    simp_rw [ranks_eq_nthCycleLen_div]
    by_cases hM : M ≤ V d l
    · rw [min_eq_left hM]
    · rw [min_eq_right (by omega)]
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm
      rw [← ranks_eq_nthCycleLen_div, ranks_eq_zero_of_ge_V d l σ (by simp only [Finset.mem_range] at hi; omega)]
  rw [htop, hshort, ← add_div]
  have h1V : (1 : ℝ) + ((M * B : ℕ) : ℝ) / (V d l : ℝ) = ((V d l : ℝ) + ((M * B : ℕ) : ℝ)) / (V d l : ℝ) := by
    field_simp [hVpos.ne']
  rw [h1V]
  refine div_le_div_of_nonneg_right ?_ hVpos.le
  have hsumV : (∑ i ∈ Finset.range (V d l), (nthCycleLen d l σ i : ℝ)) = (V d l : ℝ) := by
    have h := sum_ranks_range_V d l σ
    simp_rw [ranks_eq_nthCycleLen_div] at h
    rw [← Finset.sum_div, div_eq_one_iff_eq hVpos.ne'] at h
    exact h
  have hsplit : (∑ i ∈ Finset.range (min M (V d l)), (nthCycleLen d l σ i : ℝ)) +
      (∑ i ∈ Finset.range (V d l), if nthCycleLen d l σ i ≤ B then (nthCycleLen d l σ i : ℝ) else 0) =
      ∑ i ∈ Finset.range (V d l),
        ((if i < min M (V d l) then (nthCycleLen d l σ i : ℝ) else 0) +
         (if nthCycleLen d l σ i ≤ B then (nthCycleLen d l σ i : ℝ) else 0)) := by
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hsplit, ← hsumV]
  have hpt (i : ℕ) :
      (if i < min M (V d l) then (nthCycleLen d l σ i : ℝ) else 0) +
      (if nthCycleLen d l σ i ≤ B then (nthCycleLen d l σ i : ℝ) else 0) ≤
      (nthCycleLen d l σ i : ℝ) + (if i < min M (V d l) then (B : ℝ) else 0) := by
    by_cases h1 : i < min M (V d l) <;> by_cases h2 : nthCycleLen d l σ i ≤ B
    · simp only [h1, h2, ↓reduceIte]
      have : (nthCycleLen d l σ i : ℝ) ≤ (B : ℝ) := by exact_mod_cast h2
      linarith
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  calc (∑ i ∈ Finset.range (V d l),
          ((if i < min M (V d l) then (nthCycleLen d l σ i : ℝ) else 0) +
           (if nthCycleLen d l σ i ≤ B then (nthCycleLen d l σ i : ℝ) else 0)))
      ≤ ∑ i ∈ Finset.range (V d l), ((nthCycleLen d l σ i : ℝ) + (if i < min M (V d l) then (B : ℝ) else 0)) :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = (∑ i ∈ Finset.range (V d l), (nthCycleLen d l σ i : ℝ)) +
        ∑ i ∈ Finset.range (V d l), if i < min M (V d l) then (B : ℝ) else 0 := Finset.sum_add_distrib
    _ ≤ (∑ i ∈ Finset.range (V d l), (nthCycleLen d l σ i : ℝ)) + ((M * B : ℕ) : ℝ) := by
        refine add_le_add le_rfl ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hflt : (Finset.range (V d l)).filter (fun i => i < min M (V d l)) = Finset.range (min M (V d l)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hflt, Finset.card_range, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left M (V d l))) (Nat.cast_nonneg B)

/-- Elementary inequality: for `0 ≤ q ≤ 1/2`, `1 ≤ (1 - q) * exp(q + q^2)`. -/
private lemma one_le_one_sub_mul_exp_add_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    1 ≤ (1 - q) * Real.exp (q + q ^ 2) := by
  let f : ℝ → ℝ := fun x => (1 - x) * Real.exp (x + x ^ 2)
  have hf_mono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact ((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp (continuous_id.add (continuous_pow 2)))).continuousOn
    · exact (((differentiable_const 1).sub differentiable_id).mul
        (Real.differentiable_exp.comp (differentiable_id.add (differentiable_pow 2)))).differentiableOn
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt f (x * (1 - 2 * x) * Real.exp (x + x ^ 2)) x := by
        have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
          have := (hasDerivAt_id x).const_sub (1 : ℝ)
          simpa using this
        have h2 : HasDerivAt (fun y : ℝ => y + y ^ 2) (1 + 2 * x) x := by
          have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
            have := hasDerivAt_pow 2 x; simpa using this
          exact (hasDerivAt_id x).add hsq
        have h3 := h1.mul (h2.exp)
        convert h3 using 1; ring
      rw [hd.deriv]
      exact mul_nonneg (mul_nonneg hx.1.le (by linarith [hx.2])) (Real.exp_pos _).le
  have hle := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hq0, hq1⟩ hq0
  simpa [f] using hle

/-- **Half 2 test-function upper bound on `ranks d l σ`**:
`testDust K J (ranks d l σ) ≤ exp(K^2 / V) * softPinAvg d l K σ + K / (J + 1)`. -/
lemma testDust_ranks_le (d l : ℕ) {K : ℝ} (hK : 0 < K) (hq_half : K / (V d l : ℝ) ≤ 1 / 2)
    (J : ℕ) (σ : Equiv.Perm (X d l)) :
    testDust K J (ranks d l σ) ≤
      Real.exp (K ^ 2 / (V d l : ℝ)) * softPinAvg d l K σ + K / ((J + 1 : ℕ) : ℝ) := by
  have hVpos : (0 : ℝ) < (V d l : ℝ) := by exact_mod_cast V_pos d l
  set q : ℝ := K / (V d l : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hsoft_eq : softPinAvg d l K σ =
      ∑ i ∈ Finset.range (V d l), ranks d l σ i * (1 - q) ^ (nthCycleLen d l σ i) := by
    unfold softPinAvg
    rw [sum_len_eq_sum_cycles σ (fun n => (1 - q) ^ n),
      ← sum_nthCycleLen_eq_sum_cycles σ (fun n => (n : ℝ) * (1 - q) ^ n) (by simp),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ranks_eq_nthCycleLen_div, mul_div_right_comm]
  have hexp_le_pow (i : ℕ) :
      Real.exp (-K * ranks d l σ i) ≤ Real.exp (K ^ 2 / (V d l : ℝ)) * (1 - q) ^ (nthCycleLen d l σ i) := by
    have h1 := one_le_one_sub_mul_exp_add_sq hq0 hq_half
    have hpow := pow_le_pow_left₀ zero_le_one h1 (nthCycleLen d l σ i)
    rw [one_pow, mul_pow, ← Real.exp_nat_mul] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-K * ranks d l σ i)).le
    rw [mul_one, ← mul_assoc, mul_comm (Real.exp (-K * ranks d l σ i)), mul_assoc, ← Real.exp_add] at hmul
    have hlen_le_V : (nthCycleLen d l σ i : ℝ) ≤ (V d l : ℝ) := by exact_mod_cast nthCycleLen_le_V d l σ i
    have hexp_arg : -K * ranks d l σ i + (nthCycleLen d l σ i : ℝ) * (q + q ^ 2) ≤ K ^ 2 / (V d l : ℝ) := by
      rw [ranks_eq_nthCycleLen_div]
      have hsimp : -K * ((nthCycleLen d l σ i : ℝ) / (V d l : ℝ)) + (nthCycleLen d l σ i : ℝ) * (q + q ^ 2) =
          ((nthCycleLen d l σ i : ℝ) / (V d l : ℝ)) * (K ^ 2 / (V d l : ℝ)) := by
        dsimp only [q]; field_simp [hVpos.ne']; ring
      rw [hsimp]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hVpos).mpr hlen_le_V)
    have h2 : (1 - q) ^ (nthCycleLen d l σ i) * Real.exp (-K * ranks d l σ i + (nthCycleLen d l σ i : ℝ) * (q + q ^ 2)) ≤
        (1 - q) ^ (nthCycleLen d l σ i) * Real.exp (K ^ 2 / (V d l : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (pow_nonneg (by linarith) _)
    linarith [hmul, h2]
  have hsum_exp_le : (∑ i ∈ Finset.range (V d l), ranks d l σ i * Real.exp (-K * ranks d l σ i)) ≤
      Real.exp (K ^ 2 / (V d l : ℝ)) * softPinAvg d l K σ := by
    rw [hsoft_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ranks d l σ i * Real.exp (-K * ranks d l σ i)
        ≤ ranks d l σ i * (Real.exp (K ^ 2 / (V d l : ℝ)) * (1 - q) ^ (nthCycleLen d l σ i)) :=
          mul_le_mul_of_nonneg_left (hexp_le_pow i) (ranks_nonneg d l σ i)
      _ = Real.exp (K ^ 2 / (V d l : ℝ)) * (ranks d l σ i * (1 - q) ^ (nthCycleLen d l σ i)) := by ring
  -- Rewrite `1 - ∑_{i < J} ranks_i * (1 - exp(-K * ranks_i))`
  have hmax_eq (i : ℕ) : max 0 (ranks d l σ i) = ranks d l σ i := max_eq_right (ranks_nonneg d l σ i)
  have hdiff_eq :
      (1 - ∑ i ∈ Finset.range J, max 0 (ranks d l σ i) * (1 - Real.exp (-K * max 0 (ranks d l σ i)))) =
      (∑ i ∈ Finset.range (V d l), ranks d l σ i * Real.exp (-K * ranks d l σ i)) +
      (∑ i ∈ Finset.Ico J (V d l), ranks d l σ i * (1 - Real.exp (-K * ranks d l σ i))) := by
    simp_rw [hmax_eq]
    have htrim : (∑ i ∈ Finset.range J, ranks d l σ i * (1 - Real.exp (-K * ranks d l σ i))) =
        ∑ i ∈ Finset.range (min J (V d l)), ranks d l σ i * (1 - Real.exp (-K * ranks d l σ i)) := by
      by_cases hJ : J ≤ V d l
      · rw [min_eq_left hJ]
      · rw [min_eq_right (by omega)]
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm
        rw [ranks_eq_zero_of_ge_V d l σ (by simp only [Finset.mem_range] at hi; omega), zero_mul]
    have hsum1 := sum_ranks_range_V d l σ
    have hsplit : Finset.range (V d l) = Finset.range (min J (V d l)) ∪ Finset.Ico J (V d l) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (min J (V d l))) (Finset.Ico J (V d l)) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have htot : (∑ i ∈ Finset.range (V d l), ranks d l σ i * (1 - Real.exp (-K * ranks d l σ i))) =
        (∑ i ∈ Finset.range (min J (V d l)), ranks d l σ i * (1 - Real.exp (-K * ranks d l σ i))) +
        (∑ i ∈ Finset.Ico J (V d l), ranks d l σ i * (1 - Real.exp (-K * ranks d l σ i))) := by
      conv_lhs => rw [hsplit]
      exact Finset.sum_union hdisj
    have hsub_eq : (∑ i ∈ Finset.range (V d l), ranks d l σ i) -
        (∑ i ∈ Finset.range (V d l), ranks d l σ i * (1 - Real.exp (-K * ranks d l σ i))) =
        ∑ i ∈ Finset.range (V d l), ranks d l σ i * Real.exp (-K * ranks d l σ i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [htrim, hsum1, htot, hsub_eq]
  have htail_le : (∑ i ∈ Finset.Ico J (V d l), ranks d l σ i * (1 - Real.exp (-K * ranks d l σ i))) ≤
      K / ((J + 1 : ℕ) : ℝ) := by
    have hterm (i : ℕ) (hi : i ∈ Finset.Ico J (V d l)) :
        ranks d l σ i * (1 - Real.exp (-K * ranks d l σ i)) ≤ ranks d l σ i * (K / ((J + 1 : ℕ) : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (ranks_nonneg d l σ i)
      have h1 : 1 - Real.exp (-K * ranks d l σ i) ≤ K * ranks d l σ i := by
        have := Real.add_one_le_exp (-K * ranks d l σ i)
        linarith
      have h2 : ranks d l σ i ≤ 1 / ((J + 1 : ℕ) : ℝ) := by
        have hJi : J ≤ i := (Finset.mem_Ico.mp hi).1
        exact (ranks_antitone d l σ hJi).trans (ranks_le_inv_succ d l σ J)
      calc 1 - Real.exp (-K * ranks d l σ i)
          ≤ K * ranks d l σ i := h1
        _ ≤ K * (1 / ((J + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h2 hK.le
        _ = K / ((J + 1 : ℕ) : ℝ) := by ring
    calc (∑ i ∈ Finset.Ico J (V d l), ranks d l σ i * (1 - Real.exp (-K * ranks d l σ i)))
        ≤ ∑ i ∈ Finset.Ico J (V d l), ranks d l σ i * (K / ((J + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun i hi => hterm i hi
      _ = (∑ i ∈ Finset.Ico J (V d l), ranks d l σ i) * (K / ((J + 1 : ℕ) : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i ∈ Finset.range (V d l), ranks d l σ i) * (K / ((J + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
              (fun i _ _ => ranks_nonneg d l σ i)) (by positivity)
      _ = K / ((J + 1 : ℕ) : ℝ) := by rw [sum_ranks_range_V, one_mul]
  have hrhs_nn : 0 ≤ Real.exp (K ^ 2 / (V d l : ℝ)) * softPinAvg d l K σ + K / ((J + 1 : ℕ) : ℝ) := by
    have hsp_nn : 0 ≤ softPinAvg d l K σ :=
      div_nonneg (Finset.sum_nonneg fun x _ => pow_nonneg (by linarith) _) hVpos.le
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le hsp_nn) (by positivity)
  unfold testDust
  refine max_le hrhs_nn ((min_le_right _ _).trans ?_)
  rw [hdiff_eq]
  exact add_le_add hsum_exp_le htail_le

/-- Pointwise lower bound on `testDust`: for any `y ≥ 0` summable, `1 - ∑' i, y i ≤ testDust K J y`. -/
lemma dust_le_testDust {K : ℝ} (_hK : 0 ≤ K) (J : ℕ) {y : ℕ → ℝ}
    (hy_nn : ∀ i, 0 ≤ y i) (hy_sum : Summable y) :
    1 - (∑' i : ℕ, y i) ≤ testDust K J y := by
  have h1 : (∑ i ∈ Finset.range J, max 0 (y i) * (1 - Real.exp (-K * max 0 (y i)))) ≤ ∑' i : ℕ, y i := by
    calc (∑ i ∈ Finset.range J, max 0 (y i) * (1 - Real.exp (-K * max 0 (y i))))
        ≤ ∑ i ∈ Finset.range J, y i := Finset.sum_le_sum fun i _ => by
          rw [max_eq_right (hy_nn i)]
          have hle1 : 1 - Real.exp (-K * y i) ≤ 1 := by linarith [Real.exp_pos (-K * y i)]
          exact mul_le_of_le_one_right (hy_nn i) hle1
      _ ≤ ∑' i : ℕ, y i := hy_sum.sum_le_tsum (Finset.range J) (fun i _ => hy_nn i)
  have htsum_nn : 0 ≤ ∑' i : ℕ, y i := tsum_nonneg hy_nn
  unfold testDust
  refine le_max_of_le_right (le_min (by linarith) (by linarith))

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x => ∑ b ∈ s, f b x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma avg_const_val (d l : ℕ) (t c : ℝ) : avg d l t (fun _ => c) = c := by
  have h := avg_const_mul d l t c (fun _ => (1 : ℝ))
  rw [avg_const_one, mul_one] at h
  simpa using h

private lemma avg_sum_finset {ι : Type*} (d l : ℕ) (t : ℝ) (s : Finset ι)
    (f : ι → Equiv.Perm (X d l) → ℝ) :
    avg d l t (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, avg d l t (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold avg; simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [avg_add, ih]

lemma continuous_testDust (K : ℝ) (J : ℕ) : Continuous (testDust K J) := by
  unfold testDust
  refine continuous_const.max (continuous_const.min (continuous_const.sub ?_))
  refine continuous_sum_finset (Finset.range J) _ fun i _ => ?_
  have hc : Continuous (fun y : ℕ → ℝ => max 0 (y i)) := continuous_const.max (continuous_apply i)
  exact hc.mul (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul hc)))

lemma testDust_bounds (K : ℝ) (J : ℕ) (y : ℕ → ℝ) :
    0 ≤ testDust K J y ∧ testDust K J y ≤ 1 := by
  unfold testDust
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Jensen reduction for `softPinAvg`: `avg (softPinAvg^m) ≤ (1/V^m) * ∑ t, probAvoid (image t)` (NO `2^m` loss!). -/
lemma avg_softPinAvg_pow_le {d l m : ℕ} {β K : ℝ} (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hq1 : K / (V d l : ℝ) ≤ 1) :
    let q : ℝ := K / (V d l : ℝ)
    avg d l β (fun σ => (softPinAvg d l K σ) ^ m) ≤
      (1 / (V d l : ℝ) ^ m) * ∑ t : Fin m → X d l, avg d l β (fun σ =>
        ∑ ω : X d l → Bool, if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then pinMass d l q ω else 0) := by
  intro q
  have hVpos : (0 : ℝ) < (V d l : ℝ) := by exact_mod_cast V_pos d l
  have hq0 : 0 ≤ q := div_nonneg hK hVpos.le
  have hpt (σ : Equiv.Perm (X d l)) :
      (softPinAvg d l K σ) ^ m ≤
        (1 / (V d l : ℝ) ^ m) * ∑ t : Fin m → X d l, ∑ ω : X d l → Bool,
          if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then pinMass d l q ω else 0 := by
    have hrewrite : softPinAvg d l K σ =
        ∑ ω : X d l → Bool, pinMass d l q ω * (((avoidSet d l σ ω).card : ℝ) / (V d l : ℝ)) := by
      unfold softPinAvg
      have hq_def : K / (V d l : ℝ) = q := rfl
      simp_rw [hq_def, ← sum_pinMass_avoid_eq_pow d l σ q]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
        mul_div_assoc]
      congr 2
      have hflt : Finset.univ.filter (fun x : X d l => x ∈ avoidSet d l σ ω) = avoidSet d l σ ω := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hflt]
    rw [hrewrite]
    have hjensen : (∑ ω : X d l → Bool, pinMass d l q ω * (((avoidSet d l σ ω).card : ℝ) / (V d l : ℝ))) ^ m ≤
        ∑ ω : X d l → Bool, pinMass d l q ω * ((((avoidSet d l σ ω).card : ℝ) / (V d l : ℝ)) ^ m) :=
      ConvexOn.map_sum_le (convexOn_pow m) (fun ω _ => pinMass_nonneg hq0 hq1 ω)
        (sum_pinMass d l q) (fun ω _ => div_nonneg (Nat.cast_nonneg _) hVpos.le)
    refine hjensen.trans_eq ?_
    have hpow_eq (ω : X d l → Bool) :
        ((avoidSet d l σ ω).card : ℝ) ^ m =
          ∑ t : Fin m → X d l, if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then (1 : ℝ) else 0 := by
      have h1 : (∑ t : Fin m → X d l, if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun t : Fin m → X d l => ∀ i : Fin m, t i ∈ avoidSet d l σ ω).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      have hflt : (Finset.univ.filter fun t : Fin m → X d l => ∀ i : Fin m, t i ∈ avoidSet d l σ ω) =
          Fintype.piFinset (fun _ : Fin m => avoidSet d l σ ω) := by
        ext t; simp
      rw [hflt, Fintype.card_piFinset_const, Nat.cast_pow]
    calc (∑ ω : X d l → Bool, pinMass d l q ω * (((avoidSet d l σ ω).card : ℝ) / (V d l : ℝ)) ^ m)
        = (1 / (V d l : ℝ) ^ m) * ∑ ω : X d l → Bool, pinMass d l q ω * ((avoidSet d l σ ω).card : ℝ) ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by rw [div_pow]; ring
      _ = (1 / (V d l : ℝ) ^ m) * ∑ ω : X d l → Bool, ∑ t : Fin m → X d l,
            if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then pinMass d l q ω else 0 := by
          congr 1; refine Finset.sum_congr rfl fun ω _ => ?_
          rw [hpow_eq ω, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
      _ = (1 / (V d l : ℝ) ^ m) * ∑ t : Fin m → X d l, ∑ ω : X d l → Bool,
            if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then pinMass d l q ω else 0 := by
          rw [Finset.sum_comm]
  calc avg d l β (fun σ => (softPinAvg d l K σ) ^ m)
      ≤ avg d l β (fun σ => (1 / (V d l : ℝ) ^ m) * ∑ t : Fin m → X d l, ∑ ω : X d l → Bool,
            if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then pinMass d l q ω else 0) :=
        avg_mono hβ hpt
    _ = (1 / (V d l : ℝ) ^ m) * ∑ t : Fin m → X d l, avg d l β (fun σ =>
          ∑ ω : X d l → Bool, if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then pinMass d l q ω else 0) := by
        rw [avg_const_mul, avg_sum_finset]

end RanksCombinatorics

section WeakLimitTransfer

/-- Any subsequential weak limit `Y : Θ → ℕ → ℝ` of `ranks (l n) σ` satisfies
`∀ i, 0 ≤ Y θ i` and `Summable (Y θ)` and `∑' i, Y θ i ≤ 1` `ν`-a.s. -/
theorem weak_limit_nonneg_summable {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {Y : Θ → ℕ → ℝ} {l : ℕ → ℕ} (hY : Measurable Y)
    (hweak : ∀ f : (ℕ → ℝ) → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) →
      Tendsto (fun n => avg d (l n) β (fun σ => f (ranks d (l n) σ))) atTop (nhds (∫ θ, f (Y θ) ∂ν))) :
    ∀ᵐ θ ∂ν, (∀ i : ℕ, 0 ≤ Y θ i) ∧ Summable (Y θ) ∧ (∑' i : ℕ, Y θ i) ≤ 1 := by
  have hnn_i (i : ℕ) : ∀ᵐ θ ∂ν, 0 ≤ Y θ i := by
    let g : (ℕ → ℝ) → ℝ := fun y => max 0 (min 1 (-y i))
    have hg_cont : Continuous g := continuous_const.max (continuous_const.min (continuous_apply i).neg)
    have hg_bd : ∃ M, ∀ y, |g y| ≤ M := ⟨1, fun y => by
      dsimp only [g]
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)⟩
    have hg_zero (n : ℕ) (σ : Equiv.Perm (X d (l n))) : g (ranks d (l n) σ) = 0 := by
      dsimp only [g]
      exact max_eq_left ((min_le_right _ _).trans (neg_nonpos.mpr (ranks_nonneg d (l n) σ i)))
    have htend := hweak g hg_cont hg_bd
    have havg0 (n : ℕ) : avg d (l n) β (fun σ => g (ranks d (l n) σ)) = 0 := by
      simp_rw [hg_zero n]; unfold avg; simp
    simp_rw [havg0] at htend
    have hint0 : (∫ θ, g (Y θ) ∂ν) = 0 := tendsto_nhds_unique htend tendsto_const_nhds
    have hg_int : Integrable (fun θ => g (Y θ)) ν :=
      Integrable.of_bound (hg_cont.measurable.comp hY).aestronglyMeasurable 1
        (Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _))
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun θ => le_max_left _ _) hg_int).mp hint0
    filter_upwards [hae0] with θ hθ
    have hle : min 1 (-Y θ i) ≤ 0 := max_eq_left_iff.mp hθ
    rcases le_or_gt 1 (-Y θ i) with h1 | h1
    · rw [min_eq_left h1] at hle; linarith
    · rw [min_eq_right h1.le] at hle; linarith
  have hsum_M (M : ℕ) : ∀ᵐ θ ∂ν, (∑ i ∈ Finset.range M, max 0 (Y θ i)) ≤ 1 := by
    let h : (ℕ → ℝ) → ℝ := fun y => max 0 (min 1 ((∑ i ∈ Finset.range M, max 0 (y i)) - 1))
    have hh_cont : Continuous h :=
      continuous_const.max (continuous_const.min
        ((continuous_sum_finset (Finset.range M) _ fun i _ => continuous_const.max (continuous_apply i)).sub continuous_const))
    have hh_bd : ∃ C, ∀ y, |h y| ≤ C := ⟨1, fun y => by
      dsimp only [h]
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)⟩
    have hh_zero (n : ℕ) (σ : Equiv.Perm (X d (l n))) : h (ranks d (l n) σ) = 0 := by
      dsimp only [h]
      have hsum_le : (∑ i ∈ Finset.range M, max 0 (ranks d (l n) σ i)) ≤ 1 := by
        have heq : (∑ i ∈ Finset.range M, max 0 (ranks d (l n) σ i)) =
            ∑ i ∈ Finset.range M, ranks d (l n) σ i :=
          Finset.sum_congr rfl fun i _ => max_eq_right (ranks_nonneg d (l n) σ i)
        rw [heq]; exact sum_ranks_range_le_one d (l n) σ M
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    have htend := hweak h hh_cont hh_bd
    have havg0 (n : ℕ) : avg d (l n) β (fun σ => h (ranks d (l n) σ)) = 0 := by
      simp_rw [hh_zero n]; unfold avg; simp
    simp_rw [havg0] at htend
    have hint0 : (∫ θ, h (Y θ) ∂ν) = 0 := tendsto_nhds_unique htend tendsto_const_nhds
    have hh_int : Integrable (fun θ => h (Y θ)) ν :=
      Integrable.of_bound (hh_cont.measurable.comp hY).aestronglyMeasurable 1
        (Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _))
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun θ => le_max_left _ _) hh_int).mp hint0
    filter_upwards [hae0] with θ hθ
    have hle : min 1 ((∑ i ∈ Finset.range M, max 0 (Y θ i)) - 1) ≤ 0 := max_eq_left_iff.mp hθ
    rcases le_or_gt 1 ((∑ i ∈ Finset.range M, max 0 (Y θ i)) - 1) with h1 | h1
    · rw [min_eq_left h1] at hle; linarith
    · rw [min_eq_right h1.le] at hle; linarith
  have hnn_all : ∀ᵐ θ ∂ν, ∀ i : ℕ, 0 ≤ Y θ i := ae_all_iff.mpr hnn_i
  have hsum_all : ∀ᵐ θ ∂ν, ∀ M : ℕ, (∑ i ∈ Finset.range M, max 0 (Y θ i)) ≤ 1 := ae_all_iff.mpr hsum_M
  filter_upwards [hnn_all, hsum_all] with θ hnn hsum
  have hsum' (M : ℕ) : (∑ i ∈ Finset.range M, Y θ i) ≤ 1 := by
    have heq : (∑ i ∈ Finset.range M, Y θ i) = ∑ i ∈ Finset.range M, max 0 (Y θ i) :=
      Finset.sum_congr rfl fun i _ => (max_eq_right (hnn i)).symm
    rw [heq]; exact hsum M
  have hsumm : Summable (Y θ) := summable_of_sum_range_le hnn hsum'
  exact ⟨hnn, hsumm, hsumm.tsum_le_of_sum_range_le hsum'⟩

/-- Elementary `(a + b)^m` splitting without convexity lemmas:
for `a, b ≥ 0`, `η > 0`, `(a + b)^m ≤ (1 + η)^m * a^m + (1 + 1/η)^m * b^m`. -/
private lemma add_pow_le_split {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 < η) (m : ℕ) :
    (a + b) ^ m ≤ (1 + η) ^ m * a ^ m + (1 + 1 / η) ^ m * b ^ m := by
  by_cases h : b ≤ η * a
  · have h1 : a + b ≤ (1 + η) * a := by linarith
    have h2 : (a + b) ^ m ≤ ((1 + η) * a) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    rw [mul_pow] at h2
    have h3 : 0 ≤ (1 + 1 / η) ^ m * b ^ m := by positivity
    linarith
  · push Not at h
    have ha_le : a ≤ (1 / η) * b := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hη]; linarith
    have h1 : a + b ≤ (1 + 1 / η) * b := by linarith
    have h2 : (a + b) ^ m ≤ ((1 + 1 / η) * b) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    rw [mul_pow] at h2
    have h3 : 0 ≤ (1 + η) ^ m * a ^ m := by positivity
    linarith

/-- **Step 2A (Moment-to-a.s. transfer for Half 2)**:
if for all `m ≥ 1` and `δ > 0`, eventually in `K` and then `l`,
`avg d l β (fun σ => (softPinAvg d l K σ) ^ m) ≤ (u + δ) ^ m + δ`,
then `ν {θ | 1 - ∑' i, Y θ i ≤ u} = 1`. -/
theorem weak_limit_dust_le_of_softPin_moments {d : ℕ} (hd1 : 1 ≤ d) {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 < u)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {Y : Θ → ℕ → ℝ} {l : ℕ → ℕ} (hY : Measurable Y) (hl : StrictMono l)
    (hweak : ∀ f : (ℕ → ℝ) → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) →
      Tendsto (fun n => avg d (l n) β (fun σ => f (ranks d (l n) σ))) atTop (nhds (∫ θ, f (Y θ) ∂ν)))
    (hmom : ∀ (m : ℕ), 1 ≤ m → ∀ δ : ℝ, 0 < δ → ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∃ N : ℕ, ∀ l' : ℕ, N ≤ l' →
        avg d l' β (fun σ => (softPinAvg d l' K σ) ^ m) ≤ (u + δ) ^ m + δ) :
    ν {θ | 1 - ∑' i : ℕ, Y θ i ≤ u} = 1 := by
  have hae_Y := weak_limit_nonneg_summable hβ hY hweak
  -- Show `ν {θ | u + 1 / (k + 1) < 1 - ∑' i, Y θ i} = 0` for every `k : ℕ`
  have hzero_r (r : ℝ) (hr : 0 < r) : ν {θ | u + r < 1 - ∑' i : ℕ, Y θ i} = 0 := by
    suffices htoReal : (ν {θ | u + r < 1 - ∑' i : ℕ, Y θ i}).toReal = 0 by
      exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right (measure_ne_top _ _)
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    refine le_of_forall_pos_le_add fun ε₁ hε₁ => ?_
    rw [zero_add]
    set δ : ℝ := r / 4
    have hδ : 0 < δ := by positivity
    set ρ : ℝ := (u + 3 * δ) / (u + 4 * δ)
    have hρ_nn : 0 ≤ ρ := by positivity
    have hρ_lt1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hε₁ hρ_lt1
    set m : ℕ := max m₀ 1
    have hm1 : 1 ≤ m := le_max_right _ _
    have hρ_pow : ρ ^ m ≤ ε₁ :=
      (pow_le_pow_of_le_one hρ_nn hρ_lt1.le (le_max_left m₀ 1)).trans hm₀.le
    -- Choose `η > 0` so `(1 + η) * (u + δ) ≤ u + 2 * δ`
    set η : ℝ := δ / (u + δ)
    have hη : 0 < η := div_pos hδ (by linarith)
    have h1η_mul : (1 + η) * (u + δ) = u + 2 * δ := by
      dsimp only [η]; field_simp [show u + δ ≠ 0 by linarith]; ring
    -- Choose `δ_m > 0` small enough so `(1 + η)^m * (2 * ((u + δ)^m + δ_m))`? No,
    -- we want `exp(m * K^2 / V) → 1`, so pick `c_exp := (u + 5/2 * δ) / (u + 2 * δ) > 1`!
    have hgap : (u + 2 * δ) ^ m < (u + 3 * δ) ^ m :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
    set gap : ℝ := (u + 3 * δ) ^ m - (u + 2 * δ) ^ m
    have hgap_pos : 0 < gap := sub_pos.mpr hgap
    set δ_m : ℝ := min δ (gap / (4 * (1 + η) ^ m + 1))
    have hδm_pos : 0 < δ_m := lt_min hδ (div_pos hgap_pos (by positivity))
    obtain ⟨K₀, hK₀, hmomK⟩ := hmom m hm1 δ_m hδm_pos
    set K : ℝ := K₀
    have hK_pos : 0 < K := hK₀
    obtain ⟨N₁, hN₁⟩ := hmomK K le_rfl
    -- Choose `J` so `(1 + 1 / η) ^ m * (K / (J + 1)) ^ m ≤ gap / 3`
    have htermJ_lim : Tendsto (fun J : ℕ => (1 + 1 / η) ^ m * (K / ((J + 1 : ℕ) : ℝ)) ^ m) atTop (nhds 0) := by
      have h1 : Tendsto (fun J : ℕ => K / ((J + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      have h2 := (h1.pow m).const_mul ((1 + 1 / η) ^ m)
      simpa [zero_pow (by omega : m ≠ 0)] using h2
    obtain ⟨J, hJ⟩ := (htermJ_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < gap / 3))).exists
    -- Bound `∫ (testDust K J (Y θ))^m ∂ν ≤ (u + 3 * δ)^m` using weak convergence!
    have htend_f := hweak (fun y => (testDust K J y) ^ m) ((continuous_testDust K J).pow m)
      ⟨1, fun y => by
        have hb := testDust_bounds K J y
        rw [abs_of_nonneg (pow_nonneg hb.1 m)]
        exact pow_le_one₀ hb.1 hb.2⟩
    have hV_top : Tendsto (fun n : ℕ => (V d (l n) : ℝ)) atTop atTop := by
      have hl_top : Tendsto l atTop atTop := hl.tendsto_atTop
      have hbase : Tendsto (fun n : ℕ => ((l n + 3 : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp ((tendsto_add_atTop_nat 3).comp hl_top)
      refine tendsto_atTop_mono (fun n => ?_) hbase
      have hL1 : (1 : ℝ) ≤ ((l n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l n + 3)
      have hpow : ((l n + 3 : ℕ) : ℝ) ≤ ((l n + 3 : ℕ) : ℝ) ^ d := le_self_pow₀ hL1 (by omega)
      have hV_eq : (V d (l n) : ℝ) = ((l n + 3 : ℕ) : ℝ) ^ d := by unfold V; rw [Nat.cast_pow]
      rwa [hV_eq]
    -- Check `avg (testDust^m) ≤ (u + 3 * δ)^m` eventually in `n`!
    have havg_ev : ∀ᶠ n in atTop, avg d (l n) β (fun σ => (testDust K J (ranks d (l n) σ)) ^ m) ≤ (u + 3 * δ) ^ m := by
      have hev1 : ∀ᶠ n in atTop, N₁ ≤ l n := hl.tendsto_atTop.eventually (eventually_ge_atTop N₁)
      have hev2 : ∀ᶠ n in atTop, 2 * K ≤ (V d (l n) : ℝ) := hV_top.eventually (eventually_ge_atTop (2 * K))
      have hev3 : ∀ᶠ n in atTop,
          (Real.exp (K ^ 2 / (V d (l n) : ℝ))) ^ m ≤
            1 + gap / (3 * ((1 + η) ^ m * ((u + δ_m) ^ m + δ_m) + 1)) := by
        have hlim : Tendsto (fun n : ℕ => (Real.exp (K ^ 2 / (V d (l n) : ℝ))) ^ m) atTop (nhds 1) := by
          have h0 : Tendsto (fun n : ℕ => K ^ 2 / (V d (l n) : ℝ)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop hV_top
          simpa using ((Real.continuous_exp.tendsto 0).comp h0).pow m
        exact hlim.eventually (Iic_mem_nhds (by
          have : 0 < gap / (3 * ((1 + η) ^ m * ((u + δ_m) ^ m + δ_m) + 1)) := by positivity
          linarith))
      filter_upwards [hev1, hev2, hev3] with n hn1 hn2 hn3
      have hVpos : (0 : ℝ) < (V d (l n) : ℝ) := by exact_mod_cast V_pos d (l n)
      have hq_half : K / (V d (l n) : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hVpos]; linarith
      have hpt_n (σ : Equiv.Perm (X d (l n))) :
          (testDust K J (ranks d (l n) σ)) ^ m ≤
            (1 + η) ^ m * (Real.exp (K ^ 2 / (V d (l n) : ℝ))) ^ m * (softPinAvg d (l n) K σ) ^ m +
            (1 + 1 / η) ^ m * (K / ((J + 1 : ℕ) : ℝ)) ^ m := by
        have htd := testDust_ranks_le d (l n) hK_pos hq_half J σ
        have hsp_nn : 0 ≤ softPinAvg d (l n) K σ :=
          div_nonneg (Finset.sum_nonneg fun x _ => pow_nonneg (by linarith) _) hVpos.le
        have h1 : (testDust K J (ranks d (l n) σ)) ^ m ≤
            (Real.exp (K ^ 2 / (V d (l n) : ℝ)) * softPinAvg d (l n) K σ + K / ((J + 1 : ℕ) : ℝ)) ^ m :=
          pow_le_pow_left₀ (testDust_bounds K J _).1 htd m
        have h2 := add_pow_le_split
          (a := Real.exp (K ^ 2 / (V d (l n) : ℝ)) * softPinAvg d (l n) K σ)
          (b := K / ((J + 1 : ℕ) : ℝ))
          (mul_nonneg (Real.exp_pos _).le hsp_nn) (by positivity) hη m
        rw [mul_pow] at h2
        linarith [h1, h2]
      have havg_le : avg d (l n) β (fun σ => (testDust K J (ranks d (l n) σ)) ^ m) ≤
          (1 + η) ^ m * (Real.exp (K ^ 2 / (V d (l n) : ℝ))) ^ m *
            avg d (l n) β (fun σ => (softPinAvg d (l n) K σ) ^ m) +
          (1 + 1 / η) ^ m * (K / ((J + 1 : ℕ) : ℝ)) ^ m := by
        calc avg d (l n) β (fun σ => (testDust K J (ranks d (l n) σ)) ^ m)
            ≤ avg d (l n) β (fun σ =>
                (1 + η) ^ m * (Real.exp (K ^ 2 / (V d (l n) : ℝ))) ^ m * (softPinAvg d (l n) K σ) ^ m +
                (1 + 1 / η) ^ m * (K / ((J + 1 : ℕ) : ℝ)) ^ m) := avg_mono hβ hpt_n
          _ = (1 + η) ^ m * (Real.exp (K ^ 2 / (V d (l n) : ℝ))) ^ m *
                avg d (l n) β (fun σ => (softPinAvg d (l n) K σ) ^ m) +
              (1 + 1 / η) ^ m * (K / ((J + 1 : ℕ) : ℝ)) ^ m := by
              rw [avg_add, avg_const_mul, avg_const_val]
      have hmom_n := hN₁ (l n) hn1
      set A_val : ℝ := (1 + η) ^ m * ((u + δ_m) ^ m + δ_m)
      have hA_nn : 0 ≤ A_val := by positivity
      have hA_le : A_val ≤ (u + 2 * δ) ^ m + gap / 3 := by
        have h1 : (u + δ_m) ^ m ≤ (u + δ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith [min_le_left δ (gap / (4 * (1 + η) ^ m + 1))]) m
        have h2 : (1 + η) ^ m * (u + δ) ^ m = (u + 2 * δ) ^ m := by rw [← mul_pow, h1η_mul]
        have h3 : (1 + η) ^ m * δ_m ≤ gap / 3 := by
          have hdm_le : δ_m ≤ gap / (4 * (1 + η) ^ m + 1) := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_left hdm_le (by positivity : 0 ≤ (1 + η) ^ m)
          have h4 : (1 + η) ^ m * (gap / (4 * (1 + η) ^ m + 1)) ≤ gap / 3 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [pow_pos (by linarith : (0 : ℝ) < 1 + η) m]
          exact hmul.trans h4
        dsimp only [A_val]; rw [mul_add]; linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 + η) ^ m)]
      have hmain_le : (1 + η) ^ m * (Real.exp (K ^ 2 / (V d (l n) : ℝ))) ^ m * ((u + δ_m) ^ m + δ_m) ≤
          A_val + gap / 3 := by
        have h1 : (1 + η) ^ m * (Real.exp (K ^ 2 / (V d (l n) : ℝ))) ^ m * ((u + δ_m) ^ m + δ_m) =
            (Real.exp (K ^ 2 / (V d (l n) : ℝ))) ^ m * A_val := by dsimp only [A_val]; ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_right hn3 hA_nn
        have h3 : (gap / (3 * (A_val + 1))) * A_val ≤ gap / 3 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith [show (1 + gap / (3 * (A_val + 1))) * A_val = A_val + gap / (3 * (A_val + 1)) * A_val by ring]
      have hstep1 := mul_le_mul_of_nonneg_left hmom_n (by positivity : 0 ≤ (1 + η) ^ m * (Real.exp (K ^ 2 / (V d (l n) : ℝ))) ^ m)
      have hJ_lt : (1 + 1 / η) ^ m * (K / ((J + 1 : ℕ) : ℝ)) ^ m < gap / 3 := hJ
      dsimp only [gap] at hA_le hmain_le hJ_lt
      linarith
    have hint_le : (∫ θ, (testDust K J (Y θ)) ^ m ∂ν) ≤ (u + 3 * δ) ^ m :=
      le_of_tendsto htend_f havg_ev
    -- Markov inequality via the measurable set `{θ | u + r < testDust K J (Y θ)}`!
    set S : Set Θ := {θ | u + r < 1 - ∑' i : ℕ, Y θ i}
    set G_Y : Set Θ := {θ | (∀ i : ℕ, 0 ≤ Y θ i) ∧ Summable (Y θ) ∧ (∑' i : ℕ, Y θ i) ≤ 1}
    set E_td : Set Θ := {θ | u + r < testDust K J (Y θ)}
    have hE_meas : MeasurableSet E_td :=
      measurableSet_lt measurable_const ((continuous_testDust K J).measurable.comp hY)
    have hG_compl0 : ν G_Yᶜ = 0 := by rwa [ae_iff] at hae_Y
    have hsub : S ⊆ G_Yᶜ ∪ E_td := by
      intro θ hθ
      by_cases hG : θ ∈ G_Y
      · right
        exact lt_of_lt_of_le hθ (dust_le_testDust hK_pos.le J hG.1 hG.2.1)
      · left; exact hG
    have hS_le_E : (ν S).toReal ≤ (ν E_td).toReal := by
      have h1 : ν S ≤ ν (G_Yᶜ ∪ E_td) := measure_mono hsub
      have h2 : ν (G_Yᶜ ∪ E_td) ≤ ν G_Yᶜ + ν E_td := measure_union_le _ _
      rw [hG_compl0, zero_add] at h2
      exact ENNReal.toReal_mono (measure_ne_top _ _) (h1.trans h2)
    have htd_int : Integrable (fun θ => (testDust K J (Y θ)) ^ m) ν :=
      Integrable.of_bound (((continuous_testDust K J).pow m).measurable.comp hY).aestronglyMeasurable 1
        (Eventually.of_forall fun θ => by
          have hb := testDust_bounds K J (Y θ)
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hb.1 m)]
          exact pow_le_one₀ hb.1 hb.2)
    have hmarkov : (u + 4 * δ) ^ m * (ν E_td).toReal ≤ ∫ θ, (testDust K J (Y θ)) ^ m ∂ν := by
      have hr4 : u + 4 * δ = u + r := by dsimp only [δ]; ring
      rw [hr4]
      have hpt (θ : Θ) : E_td.indicator (fun _ => (u + r) ^ m) θ ≤ (testDust K J (Y θ)) ^ m := by
        by_cases hθ : θ ∈ E_td
        · rw [Set.indicator_of_mem hθ]
          exact pow_le_pow_left₀ (by linarith) hθ.le m
        · rw [Set.indicator_of_notMem hθ]
          exact pow_nonneg (testDust_bounds K J (Y θ)).1 m
      have hind_int : Integrable (E_td.indicator (fun _ => (u + r) ^ m)) ν :=
        (integrable_const ((u + r) ^ m)).indicator hE_meas
      have hmono := integral_mono hind_int htd_int hpt
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, Measure.real, mul_comm] at hmono
      exact hmono
    have hpos4 : 0 < (u + 4 * δ) ^ m := pow_pos (by linarith) m
    have hE_le : (ν E_td).toReal ≤ ρ ^ m := by
      rw [show ρ ^ m = (u + 3 * δ) ^ m / (u + 4 * δ) ^ m by dsimp only [ρ]; rw [div_pow]]
      rw [le_div_iff₀ hpos4, mul_comm]
      exact hmarkov.trans hint_le
    exact (hS_le_E.trans hE_le).trans hρ_pow
  -- Countable union over `r = 1 / (k + 1)` gives `ν {θ | u < 1 - ∑' i, Y θ i} = 0`, hence complement has measure `1`!
  have hgt_zero : ν {θ | u < 1 - ∑' i : ℕ, Y θ i} = 0 := by
    have hsub : {θ | u < 1 - ∑' i : ℕ, Y θ i} ⊆
        ⋃ k : ℕ, {θ | u + 1 / ((k + 1 : ℕ) : ℝ) < 1 - ∑' i : ℕ, Y θ i} := by
      intro θ hθ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hθ ⊢
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hθ)
      exact ⟨k, by push_cast at hk ⊢; linarith⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k => hzero_r _ (by positivity))
  refine le_antisymm prob_le_one ?_
  have huniv : (Set.univ : Set Θ) ⊆ {θ | 1 - ∑' i : ℕ, Y θ i ≤ u} ∪ {θ | u < 1 - ∑' i : ℕ, Y θ i} := by
    intro θ _; exact le_or_gt (1 - ∑' i : ℕ, Y θ i) u
  have hle := (measure_mono (μ := ν) huniv).trans (measure_union_le _ _)
  rw [measure_univ, hgt_zero, add_zero] at hle
  exact hle

end WeakLimitTransfer

end TothSubDust
