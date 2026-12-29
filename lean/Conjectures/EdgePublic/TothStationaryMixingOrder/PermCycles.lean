import Mathlib
import Conjectures.EdgePublic.TothStationaryMixingOrder.KernelL1

noncomputable section

open MeasureTheory Filter Topology RefreshPath
open scoped Classical

namespace TothMixing

/-! ### Section 2: Finite Symmetric Group `G N`, Cauchy Formula, Stick-Breaking, Swap Cycle Lengths -/

abbrev G (N : ℕ) := Equiv.Perm (Fin N)

def EN {N : ℕ} (F : G N → ℝ) : ℝ := ((N.factorial : ℝ))⁻¹ * ∑ π : G N, F π

def cyc {N : ℕ} (π : G N) (a : Fin N) : Finset (Fin N) := Finset.univ.filter fun b => π.SameCycle a b

def cycLen {N : ℕ} (π : G N) (a : Fin N) : ℕ := (cyc π a).card

def cycles {N : ℕ} (π : G N) : Finset (Finset (Fin N)) := Finset.univ.image (cyc π)

def cycMultiset {N : ℕ} (π : G N) : Multiset ℕ :=
  π.cycleType + Multiset.replicate (N - π.cycleType.sum) 1

def multisetToY (N : ℕ) (M : Multiset ℕ) : Y :=
  fun k => (((M.sort (· ≥ ·)).getD k 0 : ℕ) : ℝ) / (N : ℝ)

def PN (N : ℕ) (π : G N) : Y := multisetToY N (cycMultiset π)

lemma mem_cyc_iff {N : ℕ} (π : G N) (a b : Fin N) : b ∈ cyc π a ↔ π.SameCycle a b := by simp [cyc]
lemma mem_cyc_self {N : ℕ} (π : G N) (a : Fin N) : a ∈ cyc π a := by simp [cyc, Equiv.Perm.SameCycle.refl]
lemma cyc_nonempty {N : ℕ} (π : G N) (a : Fin N) : (cyc π a).Nonempty := ⟨a, mem_cyc_self π a⟩
lemma cycLen_pos {N : ℕ} (π : G N) (a : Fin N) : 0 < cycLen π a := Finset.card_pos.mpr (cyc_nonempty π a)

lemma cyc_eq_iff {N : ℕ} (π : G N) (a b : Fin N) : cyc π a = cyc π b ↔ π.SameCycle a b :=
  ⟨fun h => (mem_cyc_iff π a b).mp (h ▸ mem_cyc_self π b),
   fun h => Finset.ext fun c => by simp only [mem_cyc_iff]; exact ⟨h.symm.trans, h.trans⟩⟩

lemma cyc_disjoint_of_ne {N : ℕ} (π : G N) {C₁ C₂ : Finset (Fin N)}
    (h₁ : C₁ ∈ cycles π) (h₂ : C₂ ∈ cycles π) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h₂
  exact Finset.disjoint_left.mpr fun c hca hcb =>
    hne ((cyc_eq_iff π a b).mpr (((mem_cyc_iff π a c).mp hca).trans ((mem_cyc_iff π b c).mp hcb).symm))

lemma biUnion_cycles {N : ℕ} (π : G N) : (cycles π).biUnion id = Finset.univ := by
  ext a; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨cyc π a, Finset.mem_image_of_mem _ (Finset.mem_univ a), mem_cyc_self π a⟩

lemma cycMultiset_eq_cycles_map {N : ℕ} (π : G N) :
    cycMultiset π = (cycles π).val.map Finset.card := by
  let big : Finset (Finset (Fin N)) := (cycles π).filter fun C => 2 ≤ C.card
  let small : Finset (Finset (Fin N)) := (cycles π).filter fun C => C.card < 2
  have hpart : cycles π = big ∪ small := by
    ext C; simp only [big, small, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hC; by_cases h : 2 ≤ C.card
      · exact Or.inl ⟨hC, h⟩
      · exact Or.inr ⟨hC, by omega⟩
    · exact fun h => h.elim And.left And.left
  have hdisj : Disjoint big small := Finset.disjoint_left.mpr fun C h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hbig : big = π.cycleFactorsFinset.image Equiv.Perm.support := by
    ext C
    simp only [big, Finset.mem_filter, cycles, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, h2⟩
      have hne : π a ≠ a := by
        intro hfix
        have hsub : cyc π a ⊆ {a} := fun b hb => by
          obtain ⟨k, rfl⟩ := (mem_cyc_iff π a b).mp hb
          have : ∀ m : ℤ, (π ^ m) a = a := fun m => by
            induction m using Int.induction_on with
            | zero => simp
            | succ m ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
            | pred m ih =>
              rw [zpow_sub_one, Equiv.Perm.mul_apply]
              have : π⁻¹ a = a := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hfix.symm
              rw [this, ih]
          simp [this k]
        have := Finset.card_le_card hsub; simp at this; omega
      refine ⟨π.cycleOf a, (Equiv.Perm.mem_cycleFactorsFinset_iff).mpr ⟨π.isCycle_cycleOf hne,
        fun b hb => by
          rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply] at hb
          split_ifs at hb with hsc
          · rw [Equiv.Perm.cycleOf_apply, ite_eq_left hsc]
          · exact absurd rfl hb⟩, ?_⟩
      ext b; simp only [Equiv.Perm.mem_support, mem_cyc_iff, Equiv.Perm.cycleOf_apply]
      by_cases hsc : π.SameCycle a b
      · simp only [hsc, ↓reduceIte, iff_true]
        intro hfix; obtain ⟨k, rfl⟩ := hsc; apply hne
        have h1 : (π ^ (-k)) (π ((π ^ k) a)) = (π ^ (-k)) ((π ^ k) a) := congrArg (π ^ (-k)) hfix
        have h2 : (π ^ (-k)) ((π ^ k) a) = a := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
        have h3 : (π ^ (-k)) (π ((π ^ k) a)) = π a := by
          change ((π ^ (-k)) * (π ^ (1 : ℤ) * π ^ k)) a = π a
          rw [← zpow_add, ← zpow_add, show -k + (1 + k) = 1 by ring, zpow_one]
        rwa [h3, h2] at h1
      · simp [hsc]
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨hc_cyc, hc_eq⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff).mp hc
      obtain ⟨a, ha⟩ := hc_cyc.nonempty_support
      have hinv : ∀ x ∈ c.support, c⁻¹ x ∈ c.support ∧ c⁻¹ x = π⁻¹ x := fun x hx => by
        have hm : c⁻¹ x ∈ c.support := Equiv.Perm.mem_support.mpr fun h =>
          Equiv.Perm.mem_support.mp hx (by have := congrArg c h; simpa using this)
        refine ⟨hm, ?_⟩; apply π.injective; rw [← hc_eq _ hm]; simp
      have hpow : ∀ m : ℤ, (c ^ m) a = (π ^ m) a ∧ (c ^ m) a ∈ c.support := fun m => by
        induction m using Int.induction_on with
        | zero => simp [ha]
        | succ m ih =>
          rw [show (m : ℤ) + 1 = 1 + m by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
            zpow_add, zpow_one, Equiv.Perm.mul_apply, ← ih.1, ← hc_eq _ ih.2]
          exact ⟨rfl, Equiv.Perm.mem_support.mpr fun h => Equiv.Perm.mem_support.mp ih.2 (c.injective h)⟩
        | pred m ih =>
          rw [show -(m : ℤ) - 1 = (-1) + -(m : ℤ) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
            zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ← ih.1]
          exact ⟨(hinv _ ih.2).2, (hinv _ ih.2).1⟩
      have hsupp : c.support = cyc π a := by
        ext b; simp only [mem_cyc_iff]
        constructor
        · intro hb
          obtain ⟨k, hk⟩ := hc_cyc.sameCycle (Equiv.Perm.mem_support.mp ha) (Equiv.Perm.mem_support.mp hb)
          exact ⟨k, by rw [← (hpow k).1, hk]⟩
        · rintro ⟨k, rfl⟩; rw [← (hpow k).1]; exact (hpow k).2
      exact ⟨⟨a, hsupp.symm⟩, hc_cyc.two_le_card_support⟩
  have hbig_map : big.val.map Finset.card = π.cycleType := by
    rw [hbig, Equiv.Perm.cycleType_def, Finset.image_val_of_injOn (fun c₁ h₁ c₂ h₂ h => by
      obtain ⟨_, heq1⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff).mp h₁
      obtain ⟨_, heq2⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff).mp h₂
      ext x; by_cases hx : x ∈ c₁.support
      · rw [heq1 x hx, heq2 x (h ▸ hx)]
      · have hx2 : x ∉ c₂.support := h ▸ hx
        rw [Equiv.Perm.notMem_support.mp hx, Equiv.Perm.notMem_support.mp hx2]), Multiset.map_map]
  have hsmall_ones : ∀ C ∈ small, C.card = 1 := fun C hC => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hC
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    have := cycLen_pos π a; dsimp only [cycLen] at this; omega
  have hsmall_map : small.val.map Finset.card = Multiset.replicate small.card 1 :=
    Multiset.eq_replicate.mpr ⟨by simp, fun x hx => by
      obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hx; exact hsmall_ones C hC⟩
  have hsmall_card : small.card = N - π.cycleType.sum := by
    have htot := Finset.card_biUnion (s := cycles π) (t := id) fun _ h₁ _ h₂ hne => cyc_disjoint_of_ne π h₁ h₂ hne
    rw [biUnion_cycles, Finset.card_univ, Fintype.card_fin] at htot
    have hsum : ∑ C ∈ cycles π, C.card = π.cycleType.sum + small.card := by
      rw [hpart, Finset.sum_union hdisj, Finset.sum_eq_multiset_sum, hbig_map,
        Finset.sum_congr rfl hsmall_ones, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_eq : ∑ C ∈ cycles π, C.card = N := by simpa [id_eq] using htot.symm
    omega
  have hval_union : (big ∪ small).val = big.val + small.val := by
    rw [← Finset.disjUnion_eq_union _ _ hdisj]; rfl
  rw [cycMultiset, hpart, hval_union, Multiset.map_add, hbig_map, hsmall_map, hsmall_card]

lemma cycMultiset_sum {N : ℕ} (π : G N) : (cycMultiset π).sum = N := by
  have hle : π.cycleType.sum ≤ N := by
    rw [Equiv.Perm.sum_cycleType]
    calc π.support.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
      _ = N := by simp
  rw [cycMultiset, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega

lemma list_sum_range_getD (l : List ℕ) : (∑ k ∈ Finset.range l.length, l.getD k 0) = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons, add_comm, ih]

lemma multisetToY_state {N : ℕ} (hN : 0 < N) {M : Multiset ℕ} (hM : M.sum = N) :
    State (multisetToY N M) := by
  let l := M.sort (· ≥ ·)
  have hl_sum : l.sum = N := by rw [← Multiset.sum_coe, Multiset.sort_eq, hM]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨?_, fun k => by unfold multisetToY; positivity, ?_⟩
  · intro i j hij
    refine div_le_div_of_nonneg_right ?_ hNpos.le; norm_cast
    by_cases hj : j < l.length
    · have hi : i < l.length := lt_of_le_of_lt hij hj
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort M (· ≥ ·)) i j hi hj hlt
    · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; exact Nat.zero_le _
  · rw [hasSum_iff_tendsto_nat_of_nonneg fun k => by unfold multisetToY; positivity]
    refine tendsto_atTop_of_eventually_const (i₀ := l.length) fun n hn => ?_
    rw [← Finset.sum_subset (Finset.range_mono hn) fun k _ hk => by
      change (((l.getD k 0 : ℕ) : ℝ) / (N : ℝ)) = 0
      rw [List.getD_eq_default _ _ (not_lt.mp (mt Finset.mem_range.mpr hk))]; simp]
    change (∑ k ∈ Finset.range l.length, ((l.getD k 0 : ℕ) : ℝ) / (N : ℝ)) = 1
    rw [← Finset.sum_div, ← Nat.cast_sum, list_sum_range_getD, hl_sum, div_self hNpos.ne']

lemma PN_state {N : ℕ} (hN : 0 < N) (π : G N) : State (PN N π) :=
  multisetToY_state hN (cycMultiset_sum π)

lemma rank_list_eq_multisetToY {N : ℕ} (hN : 0 < N) (l : List ℕ) (hl : l.sum = N) :
    rank (fun k => ((l.getD k 0 : ℕ) : ℝ) / (N : ℝ)) = multisetToY N (l : Multiset ℕ) := by
  let x : Y := fun k => ((l.getD k 0 : ℕ) : ℝ) / (N : ℝ)
  let y : Y := multisetToY N (l : Multiset ℕ)
  have hy_st : State y := multisetToY_state hN (by simpa using hl)
  have hx0 : ∀ k, 0 ≤ x k := fun k => by unfold x; positivity
  have hxsum : Summable x := summable_of_ne_finset_zero (s := Finset.range l.length) fun k hk => by
    change (((l.getD k 0 : ℕ) : ℝ) / (N : ℝ)) = 0
    rw [List.getD_eq_default _ _ (not_lt.mp (mt Finset.mem_range.mpr hk))]; simp
  have hperm : l.Perm ((l : Multiset ℕ).sort (· ≥ ·)) :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq (r := (· ≥ ·)) (l : Multiset ℕ)).symm
  have hcount : ∀ (t : ℝ) (ht : 0 < t) (m : List ℕ),
      {k : ℕ | t < ((m.getD k 0 : ℕ) : ℝ) / (N : ℝ)}.ncard =
      m.countP (fun a : ℕ => decide (t < (a : ℝ) / (N : ℝ))) := fun t ht m => by
    have hsub : {k : ℕ | t < ((m.getD k 0 : ℕ) : ℝ) / (N : ℝ)} =
        ((Finset.range m.length).filter (fun k => t < ((m.getD k 0 : ℕ) : ℝ) / (N : ℝ)) : Set ℕ) := by
      ext k; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun hk => ⟨?_, hk⟩, fun h => h.2⟩
      by_contra h; rw [List.getD_eq_default _ _ (not_lt.mp h)] at hk
      simp only [Nat.cast_zero, zero_div] at hk; exact ht.not_gt hk
    rw [hsub, Set.ncard_coe_finset]; clear hsub
    induction m with
    | nil => simp
    | cons a tl ih =>
      rw [List.length_cons, List.countP_cons]
      have hsplit : (Finset.range (tl.length + 1)).filter
          (fun k => t < (((a :: tl).getD k 0 : ℕ) : ℝ) / (N : ℝ)) =
          (if t < (a : ℝ) / (N : ℝ) then {0} else ∅) ∪
          ((Finset.range tl.length).filter
            (fun k => t < ((tl.getD k 0 : ℕ) : ℝ) / (N : ℝ))).image Nat.succ := by
        ext k; cases k with
        | zero => by_cases ha : t < (a : ℝ) / (N : ℝ) <;> simp [ha]
        | succ k => by_cases ha : t < (a : ℝ) / (N : ℝ) <;> simp [ha]
      rw [hsplit, Finset.card_union_of_disjoint (by split_ifs <;> simp),
        Finset.card_image_of_injective _ Nat.succ_injective, ih]
      by_cases ha : t < (a : ℝ) / (N : ℝ) <;> simp [ha, add_comm]
  change rank x = y
  rw [← rank_fixed hy_st.1 hy_st.2.1 fun i => by simpa using sum_bound hy_st.2.1 hy_st.2.2 {i}]
  funext n; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let t := (rank x n + rank y n) / 2
    have ht : 0 < t := by dsimp only [t]; linarith [rank_nonneg x n, rank_nonneg y n]
    have h1 : t < rank y n := by dsimp only [t]; linarith
    have h2 : ¬(t < rank x n) := by dsimp only [t]; linarith
    rw [lt_rank_iff_lt_ncard hy_st.2.1 hy_st.2.2.summable ht n] at h1
    rw [lt_rank_iff_lt_ncard hx0 hxsum ht n] at h2
    dsimp only [x, y, multisetToY] at h1 h2
    exact h2 (by rwa [hcount t ht l, hperm.countP_eq, ← hcount t ht])
  · let t := (rank x n + rank y n) / 2
    have ht : 0 < t := by dsimp only [t]; linarith [rank_nonneg x n, rank_nonneg y n]
    have h1 : t < rank x n := by dsimp only [t]; linarith
    have h2 : ¬(t < rank y n) := by dsimp only [t]; linarith
    rw [lt_rank_iff_lt_ncard hx0 hxsum ht n] at h1
    rw [lt_rank_iff_lt_ncard hy_st.2.1 hy_st.2.2.summable ht n] at h2
    dsimp only [x, y, multisetToY] at h1 h2
    exact h2 (by rwa [hcount t ht, ← hperm.countP_eq, ← hcount t ht l])

def zWeight (M : Multiset ℕ) : ℕ :=
  M.prod * ∏ k ∈ M.toFinset, (M.count k).factorial

lemma zWeight_pos {M : Multiset ℕ} (hM : ∀ a ∈ M, 1 ≤ a) : 0 < zWeight M :=
  Nat.mul_pos (Multiset.prod_pos fun a ha => hM a ha) (Finset.prod_pos fun _ _ => Nat.factorial_pos _)

lemma zWeight_cons (ℓ : ℕ) (M : Multiset ℕ) :
    zWeight (ℓ ::ₘ M) = ℓ * (M.count ℓ + 1) * zWeight M := by
  unfold zWeight; rw [Multiset.prod_cons]
  have hprod : (∏ k ∈ (ℓ ::ₘ M).toFinset, ((ℓ ::ₘ M).count k).factorial) =
      (M.count ℓ + 1) * ∏ k ∈ M.toFinset, (M.count k).factorial := by
    by_cases hmem : ℓ ∈ M
    · have hto : (ℓ ::ₘ M).toFinset = M.toFinset := by
        ext k; simp only [Multiset.mem_toFinset, Multiset.mem_cons]; exact ⟨fun h => h.elim (· ▸ hmem) id, Or.inr⟩
      rw [hto, ← Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.mpr hmem),
        ← Finset.mul_prod_erase M.toFinset (fun k => (M.count k).factorial) (Multiset.mem_toFinset.mpr hmem),
        Multiset.count_cons_self, Nat.factorial_succ, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun k hk => by rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hk).1]
    · have hto : (ℓ ::ₘ M).toFinset = insert ℓ M.toFinset := by ext k; simp [Multiset.mem_toFinset]
      rw [hto, Finset.prod_insert (by simpa [Multiset.mem_toFinset] using hmem),
        Multiset.count_cons_self, Multiset.count_eq_zero.mpr hmem]
      simp only [zero_add, Nat.factorial_one, one_mul]
      exact Finset.prod_congr rfl fun k hk => by
        have hne : k ≠ ℓ := fun h => hmem (h ▸ Multiset.mem_toFinset.mp hk)
        rw [Multiset.count_cons_of_ne hne]
  rw [hprod]; ring

lemma card_cycMultiset_eq {N : ℕ} {M : Multiset ℕ} (hsum : M.sum = N) (hpos : ∀ a ∈ M, 1 ≤ a) :
    ((Finset.univ.filter fun π : G N => cycMultiset π = M).card : ℝ) * (zWeight M : ℝ) =
      (N.factorial : ℝ) := by
  let m : Multiset ℕ := M.filter (2 ≤ ·)
  have hM_split : M = m + Multiset.replicate (M.count 1) 1 := by
    ext k; rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hk : k = 1
    · subst hk; simp
    · by_cases h0 : k = 0
      · subst h0; simp [Multiset.count_eq_zero.mpr fun h => by have := hpos 0 h; omega]
      · have h2 : 2 ≤ k := by omega
        simp [h2, Ne.symm hk]
  have hm_sum : m.sum + M.count 1 = N := by
    have := congrArg Multiset.sum hM_split
    rw [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this; exact this.symm
  have hiff : ∀ π : G N, cycMultiset π = M ↔ π.cycleType = m := fun π => by
    constructor
    · intro h
      have h1 : ∀ a ∈ π.cycleType, 2 ≤ a := fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha
      dsimp only [m]
      rw [← h, cycMultiset, Multiset.filter_add, Multiset.filter_eq_self.mpr h1]
      have : (Multiset.replicate (N - π.cycleType.sum) 1).filter (2 ≤ ·) = 0 :=
        Multiset.filter_eq_nil.mpr fun a ha => by rw [(Multiset.mem_replicate.mp ha).2]; omega
      rw [this, add_zero]
    · intro h; rw [cycMultiset, h, show N - m.sum = M.count 1 by omega, ← hM_split]
  have hfilt : (Finset.univ.filter fun π : G N => cycMultiset π = M) =
      (Finset.univ.filter fun π : G N => π.cycleType = m) := by ext π; simp [hiff]
  rw [hfilt]
  have hcauchy := Equiv.Perm.card_of_cycleType_mul_eq (Fin N) m
  have hcond : m.sum ≤ Fintype.card (Fin N) ∧ ∀ a ∈ m, 2 ≤ a :=
    ⟨by rw [Fintype.card_fin]; omega, fun a ha => (Multiset.mem_filter.mp ha).2⟩
  rw [ite_eq_left hcond, Fintype.card_fin] at hcauchy
  have hz_eq : (N - m.sum).factorial * m.prod * ∏ n ∈ m.toFinset, (m.count n).factorial = zWeight M := by
    have hprod : M.prod = m.prod := by
      conv_lhs => rw [hM_split, Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one]
    have hfact : (M.count 1).factorial * ∏ n ∈ m.toFinset, (m.count n).factorial =
        ∏ n ∈ M.toFinset, (M.count n).factorial := by
      have hm_count : ∀ n ∈ m.toFinset, m.count n = M.count n := fun n hn => by
        rw [Multiset.count_filter, ite_eq_left (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hn)).2]
      rw [Finset.prod_congr rfl fun n hn => by rw [hm_count n hn]]
      by_cases h1 : 1 ∈ M
      · have hto : M.toFinset = insert 1 m.toFinset := by
          ext k; simp only [Multiset.mem_toFinset, Finset.mem_insert, m, Multiset.mem_filter]
          constructor
          · intro hk; have := hpos k hk
            by_cases hk1 : k = 1
            · exact Or.inl hk1
            · exact Or.inr ⟨hk, by omega⟩
          · rintro (rfl | ⟨hk, _⟩); exact h1; exact hk
        rw [hto, Finset.prod_insert (by simp [m, Multiset.mem_toFinset])]
      · have hto : M.toFinset = m.toFinset := by
          ext k; simp only [Multiset.mem_toFinset, m, Multiset.mem_filter]
          exact ⟨fun hk => ⟨hk, by have := hpos k hk; have : k ≠ 1 := fun h => h1 (h ▸ hk); omega⟩,
            fun h => h.1⟩
        rw [hto, Multiset.count_eq_zero.mpr h1, Nat.factorial_zero, one_mul]
    rw [show N - m.sum = M.count 1 by omega, zWeight, hprod, ← hfact]; ring
  rw [hz_eq] at hcauchy
  exact_mod_cast hcauchy

lemma mem_image_cycMultiset_iff {n : ℕ} (M : Multiset ℕ) :
    M ∈ (Finset.univ : Finset (G n)).image cycMultiset ↔ M.sum = n ∧ ∀ a ∈ M, 1 ≤ a := by
  constructor
  · intro hM
    obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hM
    refine ⟨cycMultiset_sum π, fun a ha => ?_⟩
    rw [cycMultiset, Multiset.mem_add] at ha
    rcases ha with ha | ha
    · exact le_trans (by norm_num) (Equiv.Perm.two_le_of_mem_cycleType ha)
    · rw [(Multiset.mem_replicate.mp ha).2]
  · rintro ⟨hsum, hpos⟩
    have hcard := card_cycMultiset_eq hsum hpos
    have hne : (Finset.univ.filter fun π : G n => cycMultiset π = M).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul] at hcard
      exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hcard.symm
    obtain ⟨π, hπ⟩ := hne
    exact Finset.mem_image.mpr ⟨π, Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩

lemma stickRec {N : ℕ} (hN : 0 < N) (Φ : Multiset ℕ → ℝ) :
    EN (fun π : G N => Φ (cycMultiset π)) =
      (N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 N,
        EN (fun π' : G (N - ℓ) => Φ (ℓ ::ₘ cycMultiset π')) := by
  have hsum_parts : ∀ n (Ψ : Multiset ℕ → ℝ),
      EN (fun π : G n => Ψ (cycMultiset π)) =
        ∑ M ∈ (Finset.univ : Finset (G n)).image cycMultiset, Ψ M / (zWeight M : ℝ) := by
    intro n Ψ
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (G n)))
      (t := (Finset.univ : Finset (G n)).image cycMultiset)
      (g := cycMultiset) (fun π _ => Finset.mem_image_of_mem _ (Finset.mem_univ π))
      (fun π => Ψ (cycMultiset π))).symm
    rw [EN, hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    obtain ⟨hsum, hpos⟩ := (mem_image_cycMultiset_iff M).mp hM
    rw [Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]),
      Finset.sum_const, nsmul_eq_mul]
    have hc := card_cycMultiset_eq hsum hpos
    have hz : (zWeight M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (zWeight_pos hpos).ne'
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hratio : ((n.factorial : ℝ))⁻¹ * ((Finset.univ.filter fun π : G n => cycMultiset π = M).card : ℝ) =
        (zWeight M : ℝ)⁻¹ := by field_simp [hf, hz]; linarith [hc]
    rw [← mul_assoc, hratio, div_eq_inv_mul]
  rw [hsum_parts N Φ]
  have hrhs0 : ∑ ℓ ∈ Finset.Icc 1 N, EN (fun π' : G (N - ℓ) => Φ (ℓ ::ₘ cycMultiset π')) =
      ∑ ℓ ∈ Finset.Icc 1 N, ∑ M' ∈ (Finset.univ : Finset (G (N - ℓ))).image cycMultiset,
        Φ (ℓ ::ₘ M') / (zWeight M' : ℝ) :=
    Finset.sum_congr rfl fun ℓ _ => hsum_parts (N - ℓ) (fun M' => Φ (ℓ ::ₘ M'))
  rw [hrhs0]
  let P := (Finset.univ : Finset (G N)).image cycMultiset
  have hrhs : ∑ ℓ ∈ Finset.Icc 1 N,
        ∑ M' ∈ (Finset.univ : Finset (G (N - ℓ))).image cycMultiset,
          Φ (ℓ ::ₘ M') / (zWeight M' : ℝ) =
      ∑ M ∈ P, ∑ ℓ ∈ M.toFinset, Φ M / (zWeight (M.erase ℓ) : ℝ) := by
    have hpair := (Finset.sum_sigma (Finset.Icc 1 N)
      (fun ℓ => (Finset.univ : Finset (G (N - ℓ))).image cycMultiset)
      (fun p => Φ (p.1 ::ₘ p.2) / (zWeight p.2 : ℝ))).symm
    have hpair2 := (Finset.sum_sigma P (fun M => M.toFinset)
      (fun q => Φ q.1 / (zWeight (q.1.erase q.2) : ℝ))).symm
    rw [hpair, hpair2]
    refine Finset.sum_bij (fun p _ => ⟨p.1 ::ₘ p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨ℓ, M'⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, mem_image_cycMultiset_iff, P,
        Multiset.mem_toFinset, Multiset.mem_cons, true_or, and_true] at hp ⊢
      refine ⟨by rw [Multiset.sum_cons]; omega, fun a ha => ?_⟩
      rcases ha with rfl | ha'; exact hp.1.1; exact hp.2.2 a ha'
    · rintro ⟨ℓ₁, M₁⟩ _ ⟨ℓ₂, M₂⟩ _ h
      have h2 : ℓ₁ = ℓ₂ := congrArg Sigma.snd h
      subst h2
      have h1 : ℓ₁ ::ₘ M₁ = ℓ₁ ::ₘ M₂ := congrArg Sigma.fst h
      exact Sigma.ext rfl (heq_of_eq ((Multiset.cons_inj_right ℓ₁).mp h1))
    · rintro ⟨M, ℓ⟩ hq
      simp only [Finset.mem_sigma, P, mem_image_cycMultiset_iff, Multiset.mem_toFinset] at hq
      obtain ⟨⟨hsum, hpos⟩, hℓM⟩ := hq
      have hℓ1 : 1 ≤ ℓ := hpos ℓ hℓM
      have hℓN : ℓ ≤ N := by
        have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) ℓ hℓM; omega
      refine ⟨⟨ℓ, M.erase ℓ⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, mem_image_cycMultiset_iff]
        refine ⟨⟨hℓ1, hℓN⟩, ?_, fun a ha => hpos a (Multiset.mem_of_mem_erase ha)⟩
        have hs := congrArg Multiset.sum (Multiset.cons_erase hℓM)
        rw [Multiset.sum_cons, hsum] at hs; omega
      · exact Sigma.ext (Multiset.cons_erase hℓM) HEq.rfl
    · rintro ⟨ℓ, M'⟩ _; dsimp only; rw [Multiset.erase_cons_head]
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  obtain ⟨hsum, hpos⟩ := (mem_image_cycMultiset_iff M).mp hM
  have hterm : ∀ ℓ ∈ M.toFinset, Φ M / (zWeight (M.erase ℓ) : ℝ) =
      ((ℓ * M.count ℓ : ℕ) : ℝ) * (Φ M / (zWeight M : ℝ)) := fun ℓ hℓ => by
    have hℓM : ℓ ∈ M := Multiset.mem_toFinset.mp hℓ
    have hzw := zWeight_cons ℓ (M.erase ℓ)
    rw [Multiset.cons_erase hℓM, Multiset.count_erase_self,
      Nat.sub_add_cancel (Multiset.count_pos.mpr hℓM)] at hzw
    have hzE : (zWeight (M.erase ℓ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (zWeight_pos fun a ha => hpos a (Multiset.mem_of_mem_erase ha)).ne'
    have hℓc : ((ℓ * M.count ℓ : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos (hpos ℓ hℓM) (Multiset.count_pos.mpr hℓM)).ne'
    have hzw' : (zWeight M : ℝ) = ((ℓ * M.count ℓ : ℕ) : ℝ) * (zWeight (M.erase ℓ) : ℝ) := by
      exact_mod_cast hzw
    rw [hzw']; field_simp [hzE, hℓc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum]
  have hmsum : ∑ ℓ ∈ M.toFinset, ℓ * M.count ℓ = N := by
    rw [← hsum]; clear hsum hpos hM hterm
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.sum_cons]
      by_cases ha : a ∈ s
      · have hto : (a ::ₘ s).toFinset = s.toFinset := by
          ext k; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
          exact ⟨fun h => h.elim (· ▸ ha) id, Or.inr⟩
        rw [hto, ← Finset.add_sum_erase _ _ (Multiset.mem_toFinset.mpr ha), Multiset.count_cons_self,
          Finset.sum_congr rfl (fun k hk => by rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hk).1]),
          ← ih, ← Finset.add_sum_erase s.toFinset (fun k => k * s.count k) (Multiset.mem_toFinset.mpr ha)]
        ring
      · have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by ext k; simp [Multiset.mem_toFinset]
        rw [hto, Finset.sum_insert (by simpa [Multiset.mem_toFinset] using ha),
          Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha,
          Finset.sum_congr rfl (fun k hk => by
            have hka : k ≠ a := fun h => ha (h ▸ Multiset.mem_toFinset.mp hk)
            rw [Multiset.count_cons_of_ne hka]), ih]
        ring
  rw [hmsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

lemma EN_sum_cycles (N : ℕ) (F : ℕ → ℝ) :
    EN (fun π : G N => ∑ C ∈ cycles π, F C.card) = ∑ ℓ ∈ Finset.Icc 1 N, F ℓ / (ℓ : ℝ) := by
  have hrew : ∀ n (π : G n), ∑ C ∈ cycles π, F C.card = ((cycMultiset π).map F).sum := fun n π => by
    rw [cycMultiset_eq_cycles_map, Multiset.map_map, ← Finset.sum_eq_multiset_sum]; rfl
  simp_rw [hrew]
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [EN, cycMultiset]
    · rw [stickRec hN (fun M => (M.map F).sum)]
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have hterm : ∀ ℓ ∈ Finset.Icc 1 N,
          EN (fun π' : G (N - ℓ) => F ℓ + ((cycMultiset π').map F).sum) =
            F ℓ + ∑ r ∈ Finset.Icc 1 (N - ℓ), F r / (r : ℝ) := fun ℓ hℓ => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hℓ
        rw [EN, Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
        exact congrArg (F ℓ + ·) (ih (N - ℓ) (by omega))
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, mul_add]
      have hswap : ∑ ℓ ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 (N - ℓ), F r / (r : ℝ) =
          ∑ r ∈ Finset.Icc 1 N, ((N - r : ℕ) : ℝ) * (F r / (r : ℝ)) := by
        have h1 : ∀ ℓ ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 (N - ℓ), F r / (r : ℝ) =
            ∑ r ∈ Finset.Icc 1 N, if ℓ ≤ N - r then F r / (r : ℝ) else 0 := fun ℓ hℓ => by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext r; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
            fun _ _ => rfl
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; norm_cast
        have hfilt : (Finset.Icc 1 N).filter (fun ℓ => ℓ ≤ N - r) = Finset.Icc 1 (N - r) := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hfilt, Nat.card_Icc]; omega
      rw [hswap, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      obtain ⟨hr1, hrN⟩ := Finset.mem_Icc.mp hr
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hrN]; field_simp [hNne, hrne]; ring

def pairSum (F : ℕ → ℕ → ℝ) (M : Multiset ℕ) : ℝ :=
  (M.map fun a => ((M.erase a).map fun b => F a b).sum).sum

lemma pairSum_cons (F : ℕ → ℕ → ℝ) (a : ℕ) (M : Multiset ℕ) :
    pairSum F (a ::ₘ M) = pairSum F M + (M.map (fun b => F a b + F b a)).sum := by
  unfold pairSum
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
  have hmap : M.map (fun x => (((a ::ₘ M).erase x).map (fun b => F x b)).sum) =
      M.map (fun x => F x a + ((M.erase x).map (fun b => F x b)).sum) := by
    refine Multiset.map_congr rfl fun x hx => ?_
    by_cases hxa : x = a
    · subst hxa; rw [Multiset.erase_cons_head, ← Multiset.cons_erase hx]
      simp [Multiset.map_cons, Multiset.sum_cons]
    · rw [Multiset.erase_cons_tail _ (Ne.symm hxa), Multiset.map_cons, Multiset.sum_cons]
  rw [hmap, Multiset.sum_map_add, Multiset.sum_map_add]; ring

lemma pairSum_cycMultiset {N : ℕ} (π : G N) (F : ℕ → ℕ → ℝ) :
    pairSum F (cycMultiset π) = ∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁, F C₁.card C₂.card := by
  rw [cycMultiset_eq_cycles_map]; generalize cycles π = S
  induction S using Finset.induction_on with
  | empty => simp [pairSum]
  | insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, pairSum_cons, ih,
      Finset.sum_insert ha, Finset.erase_insert ha, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
    have h1 : ∑ C₁ ∈ s, ∑ C₂ ∈ (insert a s).erase C₁, F C₁.card C₂.card =
        (∑ C₁ ∈ s, ∑ C₂ ∈ s.erase C₁, F C₁.card C₂.card) + ∑ C₁ ∈ s, F C₁.card a.card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
      have hne : a ≠ C₁ := fun h => ha (h ▸ hC₁)
      rw [Finset.erase_insert_of_ne hne,
        Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h)), add_comm]
    have h2 : ∑ x ∈ s, ((fun b => F a.card b + F b a.card) ∘ Finset.card) x =
        (∑ C₂ ∈ s, F a.card C₂.card) + ∑ C₁ ∈ s, F C₁.card a.card := by
      simp only [Function.comp_apply, Finset.sum_add_distrib]
    rw [h1, h2]; ring

lemma EN_sum_pair_cycles (N : ℕ) (F : ℕ → ℕ → ℝ) :
    EN (fun π : G N => ∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁, F C₁.card C₂.card) =
      ∑ ℓ ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N - ℓ), F ℓ m / ((ℓ : ℝ) * (m : ℝ)) := by
  simp_rw [← pairSum_cycMultiset]
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [EN, cycMultiset, pairSum]
    · rw [stickRec hN (pairSum F)]
      have hterm : ∀ ℓ ∈ Finset.Icc 1 N,
          EN (fun π' : G (N - ℓ) => pairSum F (ℓ ::ₘ cycMultiset π')) =
            (∑ r ∈ Finset.Icc 1 (N - ℓ), ∑ s ∈ Finset.Icc 1 (N - ℓ - r), F r s / ((r : ℝ) * (s : ℝ))) +
            ∑ m ∈ Finset.Icc 1 (N - ℓ), (F ℓ m + F m ℓ) / (m : ℝ) := fun ℓ hℓ => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hℓ
        simp_rw [pairSum_cons]; rw [EN, Finset.sum_add_distrib, mul_add]
        have hA : EN (fun π' : G (N - ℓ) => pairSum F (cycMultiset π')) =
            ∑ r ∈ Finset.Icc 1 (N - ℓ), ∑ s ∈ Finset.Icc 1 (N - ℓ - r), F r s / ((r : ℝ) * (s : ℝ)) :=
          ih (N - ℓ) (by omega)
        have hB : EN (fun π' : G (N - ℓ) => ((cycMultiset π').map (fun b => F ℓ b + F b ℓ)).sum) =
            ∑ m ∈ Finset.Icc 1 (N - ℓ), (F ℓ m + F m ℓ) / (m : ℝ) := by
          have := EN_sum_cycles (N - ℓ) (fun b => F ℓ b + F b ℓ)
          convert this using 2; funext π'
          rw [cycMultiset_eq_cycles_map, Multiset.map_map, ← Finset.sum_eq_multiset_sum]; rfl
        exact congrArg₂ (· + ·) hA hB
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hpart1 : ∑ ℓ ∈ Finset.Icc 1 N,
          ∑ r ∈ Finset.Icc 1 (N - ℓ), ∑ s ∈ Finset.Icc 1 (N - ℓ - r), F r s / ((r : ℝ) * (s : ℝ)) =
          ∑ r ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 (N - r),
            ((N - r - s : ℕ) : ℝ) * (F r s / ((r : ℝ) * (s : ℝ))) := by
        have h1 : ∀ ℓ ∈ Finset.Icc 1 N,
            ∑ r ∈ Finset.Icc 1 (N - ℓ), ∑ s ∈ Finset.Icc 1 (N - ℓ - r), F r s / ((r : ℝ) * (s : ℝ)) =
            ∑ r ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 (N - r),
              if ℓ ≤ N - r - s then F r s / ((r : ℝ) * (s : ℝ)) else 0 := fun ℓ hℓ => by
          have hsub : ∀ r ∈ Finset.Icc 1 (N - ℓ),
              ∑ s ∈ Finset.Icc 1 (N - ℓ - r), F r s / ((r : ℝ) * (s : ℝ)) =
              ∑ s ∈ Finset.Icc 1 (N - r), if ℓ ≤ N - r - s then F r s / ((r : ℝ) * (s : ℝ)) else 0 :=
            fun r _ => by
              rw [← Finset.sum_filter]
              exact Finset.sum_congr (by ext s; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
                fun _ _ => rfl
          rw [Finset.sum_congr rfl hsub]
          symm; rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le N ℓ))]
          intro r hr hr'; refine Finset.sum_eq_zero fun s hs => ?_
          simp only [Finset.mem_Icc] at hr hr' hs; rw [ite_eq_right (by omega)]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; norm_cast
        have : (Finset.Icc 1 N).filter (fun ℓ => ℓ ≤ N - r - s) = Finset.Icc 1 (N - r - s) := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [this, Nat.card_Icc]; omega
      have hpart2 : ∑ ℓ ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N - ℓ), (F ℓ m + F m ℓ) / (m : ℝ) =
          ∑ r ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 (N - r), (F r s / (s : ℝ) + F r s / (r : ℝ)) := by
        simp_rw [add_div, Finset.sum_add_distrib]; congr 1
        have h1 : ∀ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), F b a / (b : ℝ) =
            ∑ b ∈ Finset.Icc 1 N, if a + b ≤ N then F b a / (b : ℝ) else 0 := fun a _ => by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext b; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
            fun _ _ => rfl
        have h2 : ∀ b ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (N - b), F b a / (b : ℝ) =
            ∑ a ∈ Finset.Icc 1 N, if a + b ≤ N then F b a / (b : ℝ) else 0 := fun b _ => by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext a; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
            fun _ _ => rfl
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun b hb => (h2 b hb).symm
      rw [hpart1, hpart2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      obtain ⟨hr1, hrN⟩ := Finset.mem_Icc.mp hr
      obtain ⟨hs1, hsN⟩ := Finset.mem_Icc.mp hs
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_sub hrN]; field_simp [hNne, hrne, hsne]; ring

lemma EN_two_pow_cycles (k : ℕ) : EN (fun π : G k => (2 : ℝ) ^ (cycles π).card) = (k : ℝ) + 1 := by
  have hrew : ∀ n (π : G n), (2 : ℝ) ^ (cycles π).card = (2 : ℝ) ^ (cycMultiset π).card := fun n π => by
    rw [cycMultiset_eq_cycles_map]; simp
  simp_rw [hrew]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [EN, cycMultiset]
    · rw [stickRec hk (fun M => (2 : ℝ) ^ M.card)]
      have hterm : ∀ ℓ ∈ Finset.Icc 1 k,
          EN (fun π' : G (k - ℓ) => (2 : ℝ) ^ (ℓ ::ₘ cycMultiset π').card) =
            2 * (((k - ℓ : ℕ) : ℝ) + 1) := fun ℓ hℓ => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hℓ
        simp only [Multiset.card_cons, pow_succ', EN, ← Finset.mul_sum]
        rw [mul_left_comm]; exact congrArg (2 * ·) (ih (k - ℓ) (by omega))
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum : ∑ ℓ ∈ Finset.Icc 1 k, (((k - ℓ : ℕ) : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
        have hnat : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (j + 1) = m * (m + 1) := fun m => by
          induction m with | zero => simp | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm]; ring
        have hbij : ∑ ℓ ∈ Finset.Icc 1 k, (k - ℓ + 1) = ∑ j ∈ Finset.range k, (j + 1) := by
          refine Finset.sum_bij (fun ℓ _ => k - ℓ)
            (fun ℓ hℓ => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hℓ; omega))
            (fun ℓ₁ h1 ℓ₂ h2 h => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
            (fun j hj => ⟨k - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩,
              by have := Finset.mem_range.mp hj; omega⟩) (fun _ _ => rfl)
        have hcast : (2 : ℝ) * ∑ ℓ ∈ Finset.Icc 1 k, (((k - ℓ : ℕ) : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) := by
          exact_mod_cast (hbij ▸ hnat k)
        linarith
      rw [hsum]; have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      field_simp [hkne]

lemma EN_sameCycle_eq_half {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    EN (fun σ : G k => if σ.SameCycle a b then (1 : ℝ) else 0) = 1 / 2 := by
  have hsym : ∀ x y : Fin k, x ≠ y →
      EN (fun σ : G k => if σ.SameCycle x y then (1 : ℝ) else 0) =
      EN (fun σ : G k => if σ.SameCycle a b then (1 : ℝ) else 0) := by
    intro x y hxy
    let e1 : G k := Equiv.swap x a
    have hy' : e1 y ≠ a := fun h => hxy (e1.injective (h.trans (Equiv.swap_apply_left x a).symm)).symm
    let e : G k := Equiv.swap (e1 y) b * e1
    have hea : e x = a := by
      simp only [e, Equiv.Perm.mul_apply, e1, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hy'.symm hab
    have heb : e y = b := by simp [e]
    rw [EN, EN]; congr 1
    refine Fintype.sum_equiv (Equiv.mulRight e⁻¹ |>.trans (Equiv.mulLeft e)) _ _ fun σ => ?_
    change (if σ.SameCycle x y then (1 : ℝ) else 0) = if (e * (σ * e⁻¹)).SameCycle a b then 1 else 0
    have hiff : (e * (σ * e⁻¹)).SameCycle a b ↔ σ.SameCycle x y := by
      rw [← hea, ← heb, ← mul_assoc]
      exact ⟨fun h => by have := h.conj (g := e⁻¹); simpa [mul_assoc] using this, fun h => h.conj (g := e)⟩
    simp [hiff]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 a
  have htot : ∑ x : Fin k, ∑ y : Fin k, (if x = y then (0 : ℝ) else
      EN (fun σ : G k => if σ.SameCycle x y then (1 : ℝ) else 0)) =
      (k : ℝ) * ((k : ℝ) - 1) * EN (fun σ : G k => if σ.SameCycle a b then (1 : ℝ) else 0) := by
    have h1 : ∀ x : Fin k, ∑ y : Fin k, (if x = y then (0 : ℝ) else
        EN (fun σ : G k => if σ.SameCycle x y then (1 : ℝ) else 0)) =
        ((k : ℝ) - 1) * EN (fun σ : G k => if σ.SameCycle a b then (1 : ℝ) else 0) := fun x => by
      have hcon : ∀ y : Fin k, (if x = y then (0 : ℝ) else
          EN (fun σ : G k => if σ.SameCycle x y then (1 : ℝ) else 0)) =
          if y ∈ Finset.univ.erase x then EN (fun σ : G k => if σ.SameCycle a b then (1 : ℝ) else 0) else 0 :=
        fun y => by
          by_cases h : x = y
          · simp [h]
          · simp [h, Ne.symm h, hsym x y h]
      simp_rw [hcon, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk1]; simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htot2 : ∑ x : Fin k, ∑ y : Fin k, (if x = y then (0 : ℝ) else
      EN (fun σ : G k => if σ.SameCycle x y then (1 : ℝ) else 0)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hinner : ∀ σ : G k, ∑ C ∈ cycles σ, (C.card : ℝ) * ((C.card : ℝ) - 1) =
        ∑ x : Fin k, ∑ y : Fin k, if x = y then (0 : ℝ) else if σ.SameCycle x y then (1 : ℝ) else 0 := by
      intro σ
      have hpart : ∑ x : Fin k, ∑ y : Fin k,
            (if x = y then (0 : ℝ) else if σ.SameCycle x y then (1 : ℝ) else 0) =
          ∑ C ∈ cycles σ, ∑ x ∈ C, ∑ y : Fin k,
            (if x = y then (0 : ℝ) else if σ.SameCycle x y then (1 : ℝ) else 0) := by
        have h := Finset.sum_biUnion (s := cycles σ) (t := id)
          (f := fun x : Fin k => ∑ y : Fin k, if x = y then (0 : ℝ) else if σ.SameCycle x y then (1 : ℝ) else 0)
          fun _ h₁ _ h₂ hne => cyc_disjoint_of_ne σ h₁ h₂ hne
        rw [biUnion_cycles σ] at h; exact h
      rw [hpart]; refine Finset.sum_congr rfl fun C hC => ?_
      obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hC
      have hx : ∀ x ∈ cyc σ a₀,
          (∑ y : Fin k, if x = y then (0 : ℝ) else if σ.SameCycle x y then (1 : ℝ) else 0) =
          ((cyc σ a₀).card : ℝ) - 1 := fun x hx => by
        have heq : cyc σ x = cyc σ a₀ := (cyc_eq_iff σ x a₀).mpr ((mem_cyc_iff σ a₀ x).mp hx).symm
        have hrew : ∀ y : Fin k, (if x = y then (0 : ℝ) else if σ.SameCycle x y then (1 : ℝ) else 0) =
            if y ∈ (cyc σ a₀).erase x then 1 else 0 := fun y => by
          by_cases hxy : x = y
          · simp [hxy]
          · rw [ite_eq_right hxy, ← heq]; simp [mem_cyc_iff, Ne.symm hxy]
        simp_rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hx,
          Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩), Nat.cast_one]
      rw [Finset.sum_congr rfl hx, Finset.sum_const, nsmul_eq_mul]
    have hsw : ∑ x : Fin k, ∑ y : Fin k, (if x = y then (0 : ℝ) else
        EN (fun σ : G k => if σ.SameCycle x y then (1 : ℝ) else 0)) =
        EN (fun σ : G k => ∑ C ∈ cycles σ, (C.card : ℝ) * ((C.card : ℝ) - 1)) := by
      rw [EN]; simp_rw [hinner]
      conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y <;> simp [EN, hxy]
    rw [hsw, EN_sum_cycles k (fun ℓ => (ℓ : ℝ) * ((ℓ : ℝ) - 1))]
    have hsimp : ∑ ℓ ∈ Finset.Icc 1 k, (ℓ : ℝ) * ((ℓ : ℝ) - 1) / (ℓ : ℝ) =
        ∑ ℓ ∈ Finset.Icc 1 k, ((ℓ : ℝ) - 1) :=
      Finset.sum_congr rfl fun ℓ hℓ => by
        have hne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hℓ).1; omega)
        field_simp [hne]
    rw [hsimp]
    have hnat : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, j = m * (m - 1) := fun m => by
      induction m with | zero => simp | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm]; cases m with | zero => simp | succ m => simp; ring
    have hbij : ∑ ℓ ∈ Finset.Icc 1 k, (ℓ - 1) = ∑ j ∈ Finset.range k, j :=
      Finset.sum_bij (fun ℓ _ => ℓ - 1)
        (fun ℓ hℓ => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hℓ; omega))
        (fun ℓ₁ h1 ℓ₂ h2 h => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
        (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun _ _ => rfl)
    have hcast : (2 : ℝ) * ∑ ℓ ∈ Finset.Icc 1 k, ((ℓ : ℝ) - 1) = (k : ℝ) * ((k : ℝ) - 1) := by
      have h1 : ∑ ℓ ∈ Finset.Icc 1 k, ((ℓ : ℝ) - 1) = ((∑ ℓ ∈ Finset.Icc 1 k, (ℓ - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun ℓ hℓ => by
          rw [Nat.cast_sub (Finset.mem_Icc.mp hℓ).1, Nat.cast_one]
      rw [h1]; have h2 : (2 : ℕ) * ∑ ℓ ∈ Finset.Icc 1 k, (ℓ - 1) = k * (k - 1) := hbij ▸ hnat k
      have h3 : ((2 : ℕ) : ℝ) * ((∑ ℓ ∈ Finset.Icc 1 k, (ℓ - 1) : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast h2
      rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one] at h3; simpa using h3
    linarith
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
    have : 2 ≤ k := by by_contra h; exact hab (Fin.ext (by omega))
    exact_mod_cast this
  have hne : (k : ℝ) * ((k : ℝ) - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  rw [htot] at htot2; exact mul_left_cancel₀ hne (by linarith)

/-! ### Orbit enumeration and cycle-length effect of right-multiplying by a transposition -/

lemma orbit_period_props {N : ℕ} (π : G N) (a : Fin N) :
    (∀ r₁ r₂, r₁ < cycLen π a → r₂ < cycLen π a → (π ^ r₁) a = (π ^ r₂) a → r₁ = r₂) ∧
    (π ^ cycLen π a) a = a ∧
    cyc π a = (Finset.range (cycLen π a)).image (fun r => (π ^ r) a) := by
  let L := cycLen π a
  have hfix_sub : ∀ d : ℕ, 0 < d → (π ^ d) a = a →
      cyc π a ⊆ (Finset.range d).image (fun r => (π ^ r) a) := by
    intro d hd hfix x hx
    obtain ⟨k, rfl⟩ := (mem_cyc_iff π a x).mp hx
    refine Finset.mem_image.mpr ⟨(k % (d : ℤ)).toNat, Finset.mem_range.mpr ?_, ?_⟩
    · have := Int.emod_nonneg k (by omega : (d : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos k (by omega : 0 < (d : ℤ)); omega
    · have hfix_z : ∀ q : ℤ, (π ^ ((d : ℤ) * q)) a = a := fun q => by
        rw [zpow_mul, zpow_natCast]
        induction q using Int.induction_on with
        | zero => simp
        | succ q ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
        | pred q ih =>
          rw [zpow_sub_one, Equiv.Perm.mul_apply]
          have : (π ^ d)⁻¹ a = a := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hfix.symm
          rw [this, ih]
      have hmod := Int.emod_nonneg k (by omega : (d : ℤ) ≠ 0)
      have hdiv := Int.mul_ediv_add_emod k (d : ℤ)
      have hk : k = (k % (d : ℤ)).toNat + (d : ℤ) * (k / (d : ℤ)) := by omega
      conv_rhs => rw [hk, zpow_add, Equiv.Perm.mul_apply, hfix_z, zpow_natCast]
  have hmin_d : ∀ d : ℕ, 0 < d → (π ^ d) a = a → L ≤ d := fun d hd hfix => by
    have h1 := Finset.card_le_card (hfix_sub d hd hfix)
    have h2 := Finset.card_image_le (s := Finset.range d) (f := fun r => (π ^ r) a)
    rw [Finset.card_range] at h2; exact h1.trans h2
  have hinj : ∀ r₁ r₂, r₁ < L → r₂ < L → (π ^ r₁) a = (π ^ r₂) a → r₁ = r₂ := by
    intro r₁ r₂ h1 h2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfix : (π ^ (r₂ - r₁)) a = a := by
        have := congrArg (⇑((π ^ r₁)⁻¹)) heq
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply,
          ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
          show -(r₁ : ℤ) + (r₂ : ℤ) = ((r₂ - r₁ : ℕ) : ℤ) by omega, zpow_natCast] at this
        exact this.symm
      have := hmin_d (r₂ - r₁) (by omega) hfix; omega
    · have hfix : (π ^ (r₁ - r₂)) a = a := by
        have := congrArg (⇑((π ^ r₂)⁻¹)) heq.symm
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply,
          ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
          show -(r₂ : ℤ) + (r₁ : ℤ) = ((r₁ - r₂ : ℕ) : ℤ) by omega, zpow_natCast] at this
        exact this.symm
      have := hmin_d (r₁ - r₂) (by omega) hfix; omega
  have himg : cyc π a = (Finset.range L).image (fun r => (π ^ r) a) := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_cyc_iff π a _).mpr ⟨(r : ℤ), by simp⟩
    · rw [Finset.card_image_of_injOn (fun r₁ h1 r₂ h2 h =>
        hinj r₁ r₂ (Finset.mem_range.mp h1) (Finset.mem_range.mp h2) h), Finset.card_range]
      exact le_rfl
  have hper : (π ^ L) a = a := by
    have hmem : (π ^ L) a ∈ cyc π a := (mem_cyc_iff π a _).mpr ⟨(L : ℤ), by simp⟩
    rw [himg] at hmem
    obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmem
    have hrL : r < L := Finset.mem_range.mp hr
    by_cases hr0 : r = 0
    · subst hr0; simpa using hreq.symm
    · exfalso
      have hfix : (π ^ (L - r)) a = a := by
        have := congrArg (⇑((π ^ r)⁻¹)) hreq
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply,
          ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
          show -(r : ℤ) + (L : ℤ) = ((L - r : ℕ) : ℤ) by omega, zpow_natCast] at this
        exact this.symm
      have := hmin_d (L - r) (by omega) hfix; omega
  exact ⟨hinj, hper, himg⟩

lemma cyc_mul_swap_outside {N : ℕ} (π : G N) (a b x : Fin N)
    (ha : ¬π.SameCycle a x) (hb : ¬π.SameCycle b x) :
    cyc (π * Equiv.swap a b) x = cyc π x := by
  let σ := π * Equiv.swap a b
  have hstep : ∀ y ∈ cyc π x, σ y = π y ∧ σ⁻¹ y = π⁻¹ y := fun y hy => by
    have hya : y ≠ a := fun h => ha (h ▸ ((mem_cyc_iff π x y).mp hy).symm)
    have hyb : y ≠ b := fun h => hb (h ▸ ((mem_cyc_iff π x y).mp hy).symm)
    have hpya : π⁻¹ y ≠ a := fun h => ha (by
      have h1 : π.SameCycle x (π⁻¹ y) := ((mem_cyc_iff π x y).mp hy).trans ⟨-1, by simp⟩
      exact (h ▸ h1).symm)
    have hpyb : π⁻¹ y ≠ b := fun h => hb (by
      have h1 : π.SameCycle x (π⁻¹ y) := ((mem_cyc_iff π x y).mp hy).trans ⟨-1, by simp⟩
      exact (h ▸ h1).symm)
    refine ⟨by simp [σ, Equiv.swap_apply_of_ne_of_ne hya hyb], ?_⟩
    simp only [σ, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv]
    exact Equiv.swap_apply_of_ne_of_ne hpya hpyb
  have hpow : ∀ m : ℤ, (σ ^ m) x = (π ^ m) x := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show (m : ℤ) + 1 = 1 + m by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
        zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
      exact (hstep _ ((mem_cyc_iff π x _).mpr ⟨m, rfl⟩)).1
    | pred m ih =>
      rw [show -(m : ℤ) - 1 = (-1) + -(m : ℤ) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
      exact (hstep _ ((mem_cyc_iff π x _).mpr ⟨-(m : ℤ), rfl⟩)).2
  ext y; simp only [mem_cyc_iff]; exact ⟨fun ⟨m, hm⟩ => ⟨m, by rwa [← hpow m]⟩, fun ⟨m, hm⟩ => ⟨m, by rwa [hpow m]⟩⟩

lemma cycMultiset_mul_swap_ne {N : ℕ} (π : G N) (a b : Fin N) (hns : ¬π.SameCycle a b) :
    cycMultiset (π * Equiv.swap a b) =
      (cycLen π a + cycLen π b) ::ₘ ((cycMultiset π).erase (cycLen π a)).erase (cycLen π b) := by
  let σ := π * Equiv.swap a b
  let La := cycLen π a; let Lb := cycLen π b
  obtain ⟨hinjA, hperA, himgA⟩ := orbit_period_props π a
  obtain ⟨hinjB, hperB, himgB⟩ := orbit_period_props π b
  have hdisj : Disjoint (cyc π a) (cyc π b) :=
    cyc_disjoint_of_ne π (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)) (fun h => hns ((cyc_eq_iff π a b).mp h))
  have hpowB : ∀ k : ℕ, 1 ≤ k → k ≤ Lb → (σ ^ k) a = (π ^ k) b := by
    intro k hk1 hkL
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [σ]
      · rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega), pow_succ', Equiv.Perm.mul_apply]
        have hneB : (π ^ k) b ≠ b := fun h => by
          have := hinjB k 0 (by omega) (cycLen_pos π b) (by simpa using h); omega
        have hneA : (π ^ k) b ≠ a := fun h =>
          Finset.disjoint_left.mp hdisj (mem_cyc_self π a) (h ▸ (mem_cyc_iff π b _).mpr ⟨(k : ℤ), by simp⟩)
        simp [Equiv.swap_apply_of_ne_of_ne hneA hneB]
  have hpowA : ∀ k : ℕ, 1 ≤ k → k ≤ La → (σ ^ (Lb + k)) a = (π ^ k) a := by
    intro k hk1 hkL
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        rw [pow_succ', Equiv.Perm.mul_apply, hpowB Lb (cycLen_pos π b) le_rfl, hperB]
        simp [σ]
      · rw [show Lb + (k + 1) = (Lb + k) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
          ih (by omega) (by omega), pow_succ', Equiv.Perm.mul_apply]
        have hneA : (π ^ k) a ≠ a := fun h => by
          have := hinjA k 0 (by omega) (cycLen_pos π a) (by simpa using h); omega
        have hneB : (π ^ k) a ≠ b := fun h =>
          Finset.disjoint_right.mp hdisj (mem_cyc_self π b) (h ▸ (mem_cyc_iff π a _).mpr ⟨(k : ℤ), by simp⟩)
        simp [Equiv.swap_apply_of_ne_of_ne hneA hneB]
  have hcyc_ab : cyc σ a = cyc π a ∪ cyc π b := by
    have hsub : cyc π a ∪ cyc π b ⊆ cyc σ a := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxa | hxb
      · rw [himgA] at hxa; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxa
        by_cases hr0 : r = 0
        · subst hr0; simpa using mem_cyc_self σ a
        · exact (mem_cyc_iff σ a _).mpr ⟨((Lb + r : ℕ) : ℤ), by
            rw [zpow_natCast, hpowA r (by omega) (Nat.le_of_lt (Finset.mem_range.mp hr))]⟩
      · rw [himgB] at hxb; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxb
        by_cases hr0 : r = 0
        · subst hr0
          exact (mem_cyc_iff σ a _).mpr ⟨(Lb : ℤ), by rw [zpow_natCast, hpowB Lb (cycLen_pos π b) le_rfl, hperB]; rfl⟩
        · exact (mem_cyc_iff σ a _).mpr ⟨(r : ℤ), by
            rw [zpow_natCast, hpowB r (by omega) (Nat.le_of_lt (Finset.mem_range.mp hr))]⟩
    refine Finset.Subset.antisymm (fun x hx => ?_) hsub
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    have h1 := cyc_mul_swap_outside π a b x (by simpa [mem_cyc_iff] using hnot.1) (by simpa [mem_cyc_iff] using hnot.2)
    have hax : σ.SameCycle x a := ((mem_cyc_iff σ a x).mp hx).symm
    have hmem : a ∈ cyc σ x := (mem_cyc_iff σ x a).mpr hax
    rw [h1, mem_cyc_iff] at hmem
    exact hnot.1 ((mem_cyc_iff π a x).mpr hmem.symm)
  have hcycles_eq : cycles σ = insert (cyc π a ∪ cyc π b) (((cycles π).erase (cyc π a)).erase (cyc π b)) := by
    ext C; simp only [cycles, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ cyc π a ∪ cyc π b
      · left; exact (cyc_eq_iff σ x a).mpr ((mem_cyc_iff σ a x).mp (hcyc_ab.symm ▸ hx)).symm |>.trans hcyc_ab
      · right; rw [Finset.mem_union, not_or] at hx
        have h1 := cyc_mul_swap_outside π a b x (by simpa [mem_cyc_iff] using hx.1) (by simpa [mem_cyc_iff] using hx.2)
        rw [h1]
        exact ⟨fun h => hx.2 (h ▸ mem_cyc_self π x),
          fun h => hx.1 (h ▸ mem_cyc_self π x), ⟨x, rfl⟩⟩
    · rintro (rfl | ⟨hnb, hna, x, rfl⟩)
      · exact ⟨a, hcyc_ab⟩
      · refine ⟨x, cyc_mul_swap_outside π a b x ?_ ?_⟩
        · exact fun h => hna ((cyc_eq_iff π x a).mpr h.symm)
        · exact fun h => hnb ((cyc_eq_iff π x b).mpr h.symm)
  have hnotmem : cyc π a ∪ cyc π b ∉ ((cycles π).erase (cyc π a)).erase (cyc π b) := by
    intro h
    obtain ⟨hnb, hna, hmem⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp h |>.2) |>.imp (fun _ => h) id |> fun _ =>
      (Finset.mem_erase.mp h).1, (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1,
      (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    have hdj := cyc_disjoint_of_ne π hmem (Finset.mem_image_of_mem _ (Finset.mem_univ a)) hna
    exact Finset.disjoint_left.mp hdj (Finset.mem_union_left _ (mem_cyc_self π a)) (mem_cyc_self π a)
  rw [cycMultiset_eq_cycles_map, cycMultiset_eq_cycles_map, hcycles_eq,
    Finset.insert_val_of_notMem hnotmem, Multiset.map_cons, Finset.card_union_of_disjoint hdisj]
  have hmemA : cyc π a ∈ cycles π := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hmemB : cyc π b ∈ (cycles π).erase (cyc π a) :=
    Finset.mem_erase.mpr ⟨fun h => hns ((cyc_eq_iff π a b).mp h.symm), Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
  have herase : ∀ (S : Finset (Finset (Fin N))) (D : Finset (Fin N)), D ∈ S →
      (S.erase D).val.map Finset.card = (S.val.map Finset.card).erase D.card := fun S D hD => by
    have h1 : S = insert D (S.erase D) := (Finset.insert_erase hD).symm
    conv_rhs => rw [h1, Finset.insert_val_of_notMem (Finset.notMem_erase D S), Multiset.map_cons,
      Multiset.erase_cons_head]
  rw [herase _ _ hmemB, herase _ _ hmemA]; rfl

lemma cycMultiset_mul_swap_same {N : ℕ} (π : G N) (a : Fin N) (r : ℕ)
    (hr0 : 0 < r) (hrL : r < cycLen π a) :
    cycMultiset (π * Equiv.swap a ((π ^ r) a)) =
      r ::ₘ (cycLen π a - r) ::ₘ (cycMultiset π).erase (cycLen π a) := by
  let b := (π ^ r) a
  let σ := π * Equiv.swap a b
  let L := cycLen π a
  obtain ⟨hinj, hper, himg⟩ := orbit_period_props π a
  have hab : a ≠ b := fun h => by
    have := hinj 0 r (cycLen_pos π a) hrL (by simpa [b] using h); omega
  let C₁ : Finset (Fin N) := (Finset.Icc 1 r).image (fun k => (π ^ k) a)
  let C₂ : Finset (Fin N) := cyc π a \ C₁
  have hC₁_sub : C₁ ⊆ cyc π a := fun x hx => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_cyc_iff π a _).mpr ⟨(k : ℤ), by simp⟩
  have hC₁_card : C₁.card = r := by
    rw [Finset.card_image_of_injOn (fun k₁ h1 k₂ h2 h =>
      hinj k₁ k₂ (by have := (Finset.mem_Icc.mp h1).2; omega)
        (by have := (Finset.mem_Icc.mp h2).2; omega) h), Nat.card_Icc]; omega
  have hC₂_card : C₂.card = L - r := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC₁_sub, hC₁_card]; rfl
  have hpow1 : ∀ k : ℕ, 1 ≤ k → k ≤ r → (σ ^ k) b = (π ^ k) a := by
    intro k hk1 hkr
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [σ]
      · rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega), pow_succ', Equiv.Perm.mul_apply]
        have hneA : (π ^ k) a ≠ a := fun h => by
          have := hinj k 0 (by omega) (cycLen_pos π a) (by simpa using h); omega
        have hneB : (π ^ k) a ≠ b := fun h => by
          have := hinj k r (by omega) hrL h; omega
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hneA hneB]
  have hpow2 : ∀ k : ℕ, 1 ≤ k → k ≤ L - r → (σ ^ k) a = (π ^ (r + k)) a := by
    intro k hk1 hkL
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [σ, b, pow_succ', Equiv.Perm.mul_apply]
      · rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega),
          show r + (k + 1) = (r + k) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
        have hneA : (π ^ (r + k)) a ≠ a := fun h => by
          have := hinj (r + k) 0 (by omega) (cycLen_pos π a) (by simpa using h); omega
        have hneB : (π ^ (r + k)) a ≠ b := fun h => by
          have := hinj (r + k) r (by omega) hrL h; omega
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hneA hneB]
  have hC₁_inv : ∀ x ∈ C₁, σ x ∈ C₁ := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
    by_cases hkeq : k = r
    · subst hkeq
      refine Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr0⟩, ?_⟩
      change (π ^ 1) a = (π * Equiv.swap a ((π ^ k) a)) ((π ^ k) a); simp
    · have hneA : (π ^ k) a ≠ a := fun h => by
        have := hinj k 0 (by omega) (cycLen_pos π a) (by simpa using h); omega
      have hneB : (π ^ k) a ≠ b := fun h => by
        have := hinj k r (by omega) hrL h; omega
      refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp [σ, Equiv.swap_apply_of_ne_of_ne hneA hneB, pow_succ', Equiv.Perm.mul_apply]
  have hcyc1 : cyc σ b = C₁ := by
    refine Finset.Subset.antisymm ?_ fun x hx => ?_
    · have hclosed : ∀ m : ℤ, (σ ^ m) b ∈ C₁ := fun m => by
        have hfix : (σ ^ r) b = b := by rw [hpow1 r hr0 le_rfl]
        have hmod := Int.emod_nonneg m (by omega : (r : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos m (by omega : 0 < (r : ℤ))
        have hdiv := Int.mul_ediv_add_emod m (r : ℤ)
        have hfix_z : ∀ q : ℤ, (σ ^ ((r : ℤ) * q)) b = b := fun q => by
          rw [zpow_mul, zpow_natCast]
          induction q using Int.induction_on with
          | zero => simp
          | succ q ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
          | pred q ih =>
            rw [zpow_sub_one, Equiv.Perm.mul_apply]
            have : (σ ^ r)⁻¹ b = b := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hfix.symm
            rw [this, ih]
        have hm : m = (m % (r : ℤ)).toNat + (r : ℤ) * (m / (r : ℤ)) := by omega
        rw [hm, zpow_add, Equiv.Perm.mul_apply, hfix_z, zpow_natCast]
        by_cases h0 : (m % (r : ℤ)).toNat = 0
        · rw [h0]; simp only [pow_zero, Equiv.Perm.one_apply]
          exact Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr0, le_rfl⟩, rfl⟩
        · rw [hpow1 _ (by omega) (by omega)]
          exact Finset.mem_image.mpr ⟨_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
      intro x hx; obtain ⟨m, rfl⟩ := (mem_cyc_iff σ b x).mp hx; exact hclosed m
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
      exact (mem_cyc_iff σ b _).mpr ⟨(k : ℤ), by rw [zpow_natCast, hpow1 k hk1 hkr]⟩
  have hab_sc : π.SameCycle a b := ⟨(r : ℤ), by simp [b]⟩
  have hcyc2 : cyc σ a = C₂ := by
    have hsub : C₂ ⊆ cyc σ a := fun x hx => by
      obtain ⟨hxa, hxnot⟩ := Finset.mem_sdiff.mp hx
      rw [himg] at hxa; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxa
      have hkL : k < L := Finset.mem_range.mp hk
      by_cases hk0 : k = 0
      · subst hk0; simpa using mem_cyc_self σ a
      · have hkr : r < k := by
          by_contra hle
          exact hxnot (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
        exact (mem_cyc_iff σ a _).mpr ⟨((k - r : ℕ) : ℤ), by
          rw [zpow_natCast, hpow2 (k - r) (by omega) (by omega), Nat.add_sub_cancel' (by omega)]⟩
    refine Finset.Subset.antisymm (fun x hx => ?_) hsub
    refine Finset.mem_sdiff.mpr ⟨?_, fun hx1 => ?_⟩
    · by_contra hnot
      have hnb : ¬π.SameCycle b x := fun h => hnot ((mem_cyc_iff π a x).mpr (hab_sc.trans h))
      have h1 := cyc_mul_swap_outside π a b x (by simpa [mem_cyc_iff] using hnot) hnb
      have hmem : a ∈ cyc σ x := (mem_cyc_iff σ x a).mpr ((mem_cyc_iff σ a x).mp hx).symm
      rw [h1, mem_cyc_iff] at hmem; exact hnot ((mem_cyc_iff π a x).mpr hmem.symm)
    · have hsc : σ.SameCycle a b := ((mem_cyc_iff σ a x).mp hx).trans ((mem_cyc_iff σ b x).mp (hcyc1.symm ▸ hx1)).symm
      have ha1 : a ∈ C₁ := hcyc1 ▸ (mem_cyc_iff σ b a).mpr hsc.symm
      obtain ⟨k, hk, hka⟩ := Finset.mem_image.mp ha1
      have := hinj k 0 (by have := (Finset.mem_Icc.mp hk).2; omega) (cycLen_pos π a) (by simpa using hka)
      have := (Finset.mem_Icc.mp hk).1; omega
  have hcycles_eq : cycles σ = insert C₁ (insert C₂ ((cycles π).erase (cyc π a))) := by
    ext C; simp only [cycles, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ cyc π a
      · by_cases hx1 : x ∈ C₁
        · left; exact (cyc_eq_iff σ x b).mpr ((mem_cyc_iff σ b x).mp (hcyc1.symm ▸ hx1)).symm |>.trans hcyc1
        · right; left; exact (cyc_eq_iff σ x a).mpr ((mem_cyc_iff σ a x).mp (hcyc2.symm ▸ Finset.mem_sdiff.mpr ⟨hx, hx1⟩)).symm |>.trans hcyc2
      · right; right
        have hnb : ¬π.SameCycle b x := fun h => hx ((mem_cyc_iff π a x).mpr (hab_sc.trans h))
        have h1 := cyc_mul_swap_outside π a b x (by simpa [mem_cyc_iff] using hx) hnb
        rw [h1]; exact ⟨fun h => hx (h ▸ mem_cyc_self π x), ⟨x, rfl⟩⟩
    · rintro (rfl | rfl | ⟨hna, x, rfl⟩)
      · exact ⟨b, hcyc1⟩
      · exact ⟨a, hcyc2⟩
      · have hnx : ¬π.SameCycle a x := fun h => hna ((cyc_eq_iff π x a).mpr h.symm)
        have hnb : ¬π.SameCycle b x := fun h => hnx (hab_sc.trans h)
        exact ⟨x, cyc_mul_swap_outside π a b x hnx hnb⟩
  have hC₁_ne_C₂ : C₁ ≠ C₂ := fun h => by
    have hb1 : b ∈ C₁ := Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr0, le_rfl⟩, rfl⟩
    have hb2 : b ∈ C₂ := h ▸ hb1
    exact (Finset.mem_sdiff.mp hb2).2 hb1
  have hC₁_not : C₁ ∉ (cycles π).erase (cyc π a) := fun h => by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
    have hdj := cyc_disjoint_of_ne π hmem (Finset.mem_image_of_mem _ (Finset.mem_univ a)) hne
    have hb1 : b ∈ C₁ := Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr0, le_rfl⟩, rfl⟩
    exact Finset.disjoint_left.mp hdj hb1 (hC₁_sub hb1)
  have hC₂_not : C₂ ∉ (cycles π).erase (cyc π a) := fun h => by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
    have hdj := cyc_disjoint_of_ne π hmem (Finset.mem_image_of_mem _ (Finset.mem_univ a)) hne
    have ha2 : a ∈ C₂ := hcyc2 ▸ mem_cyc_self σ a
    exact Finset.disjoint_left.mp hdj ha2 (mem_cyc_self π a)
  rw [cycMultiset_eq_cycles_map, cycMultiset_eq_cycles_map, hcycles_eq,
    Finset.insert_val_of_notMem (by simp [hC₁_ne_C₂, hC₁_not]),
    Finset.insert_val_of_notMem hC₂_not, Multiset.map_cons, Multiset.map_cons, hC₁_card, hC₂_card]
  have hmemA : cyc π a ∈ cycles π := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have herase : ((cycles π).erase (cyc π a)).val.map Finset.card =
      ((cycles π).val.map Finset.card).erase (cyc π a).card := by
    have h1 : cycles π = insert (cyc π a) ((cycles π).erase (cyc π a)) := (Finset.insert_erase hmemA).symm
    conv_rhs => rw [h1, Finset.insert_val_of_notMem (Finset.notMem_erase _ _), Multiset.map_cons,
      Multiset.erase_cons_head]
  rw [herase]; rfl

end TothMixing
end
