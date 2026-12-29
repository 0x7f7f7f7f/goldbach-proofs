import Mathlib

noncomputable section

open scoped Classical

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

/-
  Wave 3 Combinatorial Core: Rough sieve identities for QP-0038 Path B
  (R4 Eq. (44)-(45) plus Referee Minor #1 and Minor #2 exact identities).
  Zero community dependencies; uses only Mathlib.
-/

/-! ### 1. Nonnegativity and expansion of the sieve weight 1 - N + C(N, 2) (R4 Eq. (44)) -/

/-- For every natural number n, 1 - n + C(n, 2) >= 0 in Z (and R). -/
theorem sieve_weight_poly_nonneg_int (n : ℕ) :
    (0 : ℤ) ≤ 1 - (n : ℤ) + (n.choose 2 : ℤ) := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  cases n with
  | zero => norm_num
  | succ m =>
    have h2' : 2 * ((m + 1).choose 2) = (m + 1) * m := by
      simpa using h2
    have h2Z : 2 * (((m + 1).choose 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by
      exact_mod_cast h2'
    push_cast at h2Z ⊢
    have hsq : (0 : ℤ) ≤ ((m : ℤ) - 1) * (m : ℤ) := by
      cases m with
      | zero => norm_num
      | succ k =>
        push_cast
        nlinarith
    linarith

theorem sieve_weight_poly_nonneg_real (n : ℕ) :
    (0 : ℝ) ≤ 1 - (n : ℝ) + (n.choose 2 : ℝ) := by
  have h := sieve_weight_poly_nonneg_int n
  exact_mod_cast h

/-- Exact value of 1 - n + C(n, 2) for n = 0, 1, 2 and n >= 1. -/
theorem sieve_weight_poly_zero : (1 : ℝ) - (0 : ℕ) + ((0 : ℕ).choose 2 : ℝ) = 1 := by norm_num
theorem sieve_weight_poly_one : (1 : ℝ) - (1 : ℕ) + ((1 : ℕ).choose 2 : ℝ) = 0 := by norm_num
theorem sieve_weight_poly_two : (1 : ℝ) - (2 : ℕ) + ((2 : ℕ).choose 2 : ℝ) = 0 := by norm_num

/-- Exact binomial expansion for N >= 3: 1 - N + C(N, 2) = C(N - 1, 2). -/
theorem sieve_weight_poly_eq_choose_pred {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) - (n : ℝ) + (n.choose 2 : ℝ) = ((n - 1).choose 2 : ℝ) := by
  cases n with
  | zero => omega
  | succ m =>
    have hrec : (m + 1).choose 2 = m.choose 2 + m.choose 1 := by
      rw [Nat.choose_succ_succ, add_comm]
    have h1 : m.choose 1 = m := Nat.choose_one_right m
    push_cast [hrec, h1]
    ring

/-- Referee Minor #2 exact ordered two-mark expansion on any finite set M of primes:
    C(|M|, 2) = sum_{p0 in M} sum_{p1 in M, p1 < p0} 1. -/
theorem choose_two_eq_sum_ordered_pairs (M : Finset ℕ) :
    M.card.choose 2 = ∑ p₀ ∈ M, (M.filter (fun p₁ => p₁ < p₀)).card := by
  have h2 : 2 * (∑ p₀ ∈ M, (M.filter (fun p₁ => p₁ < p₀)).card) = M.card * (M.card - 1) := by
    have hlt_eq : (∑ p₀ ∈ M, (M.filter (fun p₁ => p₁ < p₀)).card)
        = ((M ×ˢ M).filter (fun x => x.2 < x.1)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro p₀ _
      rw [Finset.card_filter]
    have hgt_eq : ((M ×ˢ M).filter (fun x => x.1 < x.2)).card
        = ((M ×ˢ M).filter (fun x => x.2 < x.1)).card := by
      refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hmem, hlt⟩
        rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro x₁ _ x₂ _ h
        ext
        · exact congrArg Prod.snd h
        · exact congrArg Prod.fst h
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hmem, hlt⟩
        rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
        exact ⟨(y.2, y.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
    have hne : ((M ×ˢ M).filter (fun x => x.1 ≠ x.2)).card
        = ((M ×ˢ M).filter (fun x => x.1 < x.2)).card + ((M ×ˢ M).filter (fun x => x.2 < x.1)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hm, hne'⟩
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact Or.inl ⟨hm, hlt⟩
          · exact Or.inr ⟨hm, hgt⟩
        · rintro (⟨hm, hlt⟩ | ⟨hm, hgt⟩)
          · exact ⟨hm, ne_of_lt hlt⟩
          · exact ⟨hm, ne_of_gt hgt⟩
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        omega
    have hdiag : ((M ×ˢ M).filter (fun x => x.1 = x.2)).card = M.card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
      · intro x₁ hx₁ x₂ hx₂ h
        have e1 := (Finset.mem_filter.mp hx₁).2
        have e2 := (Finset.mem_filter.mp hx₂).2
        ext
        · exact h
        · exact e1.symm.trans (h.trans e2)
      · intro a ha
        exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
    have htot : ((M ×ˢ M).filter (fun x => x.1 = x.2)).card
        + ((M ×ˢ M).filter (fun x => x.1 ≠ x.2)).card = (M ×ˢ M).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    rw [Finset.card_product, hdiag, hne, hgt_eq] at htot
    rw [hlt_eq]
    cases hcard : M.card with
    | zero =>
      rw [hcard] at htot
      omega
    | succ k =>
      rw [hcard] at htot
      have hsub : (k + 1) * k + (k + 1) = (k + 1) * (k + 1) := by ring
      have hpred : (k + 1) * (k + 1 - 1) = (k + 1) * k := rfl
      omega
  have hch : 2 * M.card.choose 2 = M.card * (M.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self M.card).two_dvd
  omega

/-- Exact identity for expanding 1 - |M| + C(|M|, 2) into 0-, 1-, and ordered 2-mark sums. -/
theorem sieve_weight_ordered_expansion (M : Finset ℕ) :
    (1 : ℝ) - (M.card : ℝ) + (M.card.choose 2 : ℝ)
      = 1 - (∑ _p₀ ∈ M, (1 : ℝ)) + ∑ p₀ ∈ M, ∑ _p₁ ∈ M.filter (fun p₁ => p₁ < p₀), (1 : ℝ) := by
  have h1 : (∑ _p₀ ∈ M, (1 : ℝ)) = (M.card : ℝ) := by simp
  have h2 : (∑ p₀ ∈ M, ∑ _p₁ ∈ M.filter (fun p₁ => p₁ < p₀), (1 : ℝ)) = (M.card.choose 2 : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hnat := choose_two_eq_sum_ordered_pairs M
    exact_mod_cast hnat.symm
  rw [h1, h2]

/-! ### 2. Descending first-crossing Mobius identity (R4 Eq. (45)) -/

/-- Product of elements of a finite set of natural numbers. -/
def setProd (T : Finset ℕ) : ℕ := ∏ p ∈ T, p

/-- Alternating Mobius sign (-1)^|T| as an integer. -/
def mobiusSign (T : Finset ℕ) : ℤ := (-1 : ℤ) ^ T.card

/-- Subset sum of (-1)^|U| over powerset(S) is 1 if S = empty and 0 otherwise. -/
theorem sum_mobiusSign_powerset (S : Finset ℕ) :
    (∑ U ∈ S.powerset, mobiusSign U) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction with
  | empty =>
    simp [mobiusSign]
  | insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    rw [if_neg hne, Finset.powerset_insert, Finset.sum_union]
    · have himg : (∑ U ∈ s.powerset.image (insert a), mobiusSign U)
          = -(∑ U ∈ s.powerset, mobiusSign U) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro U hU
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
          simp only [mobiusSign, Finset.card_insert_of_notMem haU, pow_succ]
          ring
        · intro U₁ hU₁ U₂ hU₂ heq
          have ha1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
          have ha2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [himg]
      ring
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      rcases Finset.mem_image.mp hU2 with ⟨V, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a V))

/-- Predicate: T is a descending first-crossing subset of S for threshold R >= 1,
    and every element of S is at least min(T) (i.e. P^-(k) >= P^-(d) in R4 Eq. (45)). -/
def IsFirstCrossMin (S : Finset ℕ) (R : ℕ) (T : Finset ℕ) : Prop :=
  ∃ hT : T.Nonempty, R ≤ setProd T ∧ setProd (T.erase (T.min' hT)) < R ∧ ∀ q ∈ S, T.min' hT ≤ q

/-- R4 Eq. (45): Exact descending first-crossing Mobius identity for any finite set S of
    integers >= 1 and any threshold R >= 2. -/
theorem descending_first_cross_identity (S : Finset ℕ) (R : ℕ) (hR : 2 ≤ R)
    (hpos : ∀ p ∈ S, 1 ≤ p) :
    (if S = ∅ then (1 : ℤ) else 0)
      = (∑ T ∈ S.powerset.filter (fun T => setProd T < R), mobiusSign T)
        + ∑ T ∈ S.powerset.filter (fun T => IsFirstCrossMin S R T), mobiusSign T := by
  by_cases hs : S = ∅
  · subst hs
    have hlt : setProd (∅ : Finset ℕ) < R := by
      have : setProd (∅ : Finset ℕ) = 1 := rfl
      omega
    have hfilt1 : (∅ : Finset ℕ).powerset.filter (fun T => setProd T < R) = {∅} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hlt⟩⟩
    have hfilt2 : (∅ : Finset ℕ).powerset.filter (fun T => IsFirstCrossMin ∅ R T) = ∅ := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
        Finset.notMem_empty, iff_false, not_and]
      rintro rfl ⟨hT, _, _, _⟩
      exact Finset.not_nonempty_empty hT
    rw [hfilt1, hfilt2]
    simp [mobiusSign]
  · rw [if_neg hs]
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    let m := S.min' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hm_pos : 1 ≤ m := hpos m hm_mem
    have hm_le : ∀ q ∈ S, m ≤ q := fun q hq => Finset.min'_le S q hq
    let S' := S.erase m
    have hm_notMem : m ∉ S' := Finset.notMem_erase m S
    let A : Finset (Finset ℕ) := S'.powerset.filter (fun U => setProd U < R)
    let A_lo : Finset (Finset ℕ) := A.filter (fun U => m * setProd U < R)
    let A_hi : Finset (Finset ℕ) := A.filter (fun U => R ≤ m * setProd U)
    have hsetProd_ins : ∀ U ∈ S'.powerset, setProd (insert m U) = m * setProd U := by
      intro U hU
      have hmU : m ∉ U := fun h => hm_notMem (Finset.mem_powerset.mp hU h)
      exact Finset.prod_insert hmU
    have hsign_ins : ∀ U ∈ S'.powerset, mobiusSign (insert m U) = -mobiusSign U := by
      intro U hU
      have hmU : m ∉ U := fun h => hm_notMem (Finset.mem_powerset.mp hU h)
      simp only [mobiusSign, Finset.card_insert_of_notMem hmU, pow_succ]
      ring
    have hinj_ins : Set.InjOn (insert m) (S'.powerset : Set (Finset ℕ)) := by
      intro U₁ hU₁ U₂ hU₂ heq
      have h1 : m ∉ U₁ := fun h => hm_notMem (Finset.mem_powerset.mp hU₁ h)
      have h2 : m ∉ U₂ := fun h => hm_notMem (Finset.mem_powerset.mp hU₂ h)
      have := congrArg (fun t => t.erase m) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    -- 1. Split the below-R sum into subsets without m (= A) and subsets with m (= image (insert m) A_lo).
    have hbelow_eq : S.powerset.filter (fun T => setProd T < R) = A ∪ A_lo.image (insert m) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_image, A, A_lo]
      constructor
      · rintro ⟨hTS, hlt⟩
        by_cases hmT : m ∈ T
        · right
          refine ⟨T.erase m, ?_, Finset.insert_erase hmT⟩
          have hsub' : T.erase m ⊆ S' := Finset.erase_subset_erase m hTS
          have hmU : m ∉ T.erase m := Finset.notMem_erase m T
          have hprod : setProd T = m * setProd (T.erase m) := by
            have := Finset.prod_insert (f := id) hmU
            simpa [setProd, Finset.insert_erase hmT] using this
          have hU_lt : setProd (T.erase m) < R := by
            have hle : setProd (T.erase m) ≤ m * setProd (T.erase m) := Nat.le_mul_of_pos_left _ (by omega)
            omega
          exact ⟨⟨hsub', hU_lt⟩, by omega⟩
        · left
          refine ⟨?_, hlt⟩
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun hxm => hmT (hxm ▸ hx), hTS hx⟩
      · rintro (⟨hTS', hlt⟩ | ⟨U, ⟨⟨hUS', _⟩, hmlt⟩, rfl⟩)
        · exact ⟨hTS'.trans (Finset.erase_subset m S), hlt⟩
        · refine ⟨Finset.insert_subset hm_mem (hUS'.trans (Finset.erase_subset m S)), ?_⟩
          rw [hsetProd_ins U (Finset.mem_powerset.mpr hUS')]
          exact hmlt
    have hdisj_below : Disjoint A (A_lo.image (insert m)) := by
      rw [Finset.disjoint_left]
      intro T hTA hTimg
      rcases Finset.mem_image.mp hTimg with ⟨U, _, rfl⟩
      have hsub' : insert m U ⊆ S' := Finset.mem_powerset.mp (Finset.mem_filter.mp hTA).1
      exact hm_notMem (hsub' (Finset.mem_insert_self m U))
    -- 2. Identify the first-crossing min-S set with image (insert m) A_hi.
    have hcross_eq : S.powerset.filter (fun T => IsFirstCrossMin S R T) = A_hi.image (insert m) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, A_hi, A]
      constructor
      · rintro ⟨hTS, ⟨hTne, hge, herase_lt, hmin_le⟩⟩
        have hmin_mem : T.min' hTne ∈ S := hTS (Finset.min'_mem T hTne)
        have hmin_eq : T.min' hTne = m := le_antisymm (hmin_le m hm_mem) (hm_le _ hmin_mem)
        have hmT : m ∈ T := hmin_eq ▸ Finset.min'_mem T hTne
        refine ⟨T.erase m, ?_, Finset.insert_erase hmT⟩
        have hsub' : T.erase m ⊆ S' := Finset.erase_subset_erase m hTS
        have hmU : m ∉ T.erase m := Finset.notMem_erase m T
        have hprod : setProd T = m * setProd (T.erase m) := by
          have := Finset.prod_insert (f := id) hmU
          simpa [setProd, Finset.insert_erase hmT] using this
        have herase_lt' : setProd (T.erase m) < R := by simpa [hmin_eq] using herase_lt
        exact ⟨⟨hsub', herase_lt'⟩, by omega⟩
      · rintro ⟨U, ⟨⟨hUS', hUlt⟩, hmge⟩, rfl⟩
        have hsubS : insert m U ⊆ S := Finset.insert_subset hm_mem (hUS'.trans (Finset.erase_subset m S))
        have hTne : (insert m U).Nonempty := Finset.insert_nonempty m U
        have hmin_eq : (insert m U).min' hTne = m := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (Finset.mem_insert_self m U)
          · exact hm_le _ (hsubS (Finset.min'_mem _ hTne))
        have hmU : m ∉ U := fun h => hm_notMem (hUS' h)
        refine ⟨hsubS, ⟨hTne, ?_, ?_, ?_⟩⟩
        · rw [hsetProd_ins U (Finset.mem_powerset.mpr hUS')]
          exact hmge
        · rw [hmin_eq, Finset.erase_insert hmU]
          exact hUlt
        · intro q hq
          rw [hmin_eq]
          exact hm_le q hq
    -- 3. Sum and cancel!
    have hsum_lo : ∑ T ∈ A_lo.image (insert m), mobiusSign T = -∑ U ∈ A_lo, mobiusSign U := by
      rw [Finset.sum_image (fun U₁ hU₁ U₂ hU₂ heq =>
        hinj_ins (Finset.mem_filter.mp (Finset.mem_filter.mp hU₁).1).1
                 (Finset.mem_filter.mp (Finset.mem_filter.mp hU₂).1).1 heq),
          ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun U hU => hsign_ins U (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).1)
    have hsum_hi : ∑ T ∈ A_hi.image (insert m), mobiusSign T = -∑ U ∈ A_hi, mobiusSign U := by
      rw [Finset.sum_image (fun U₁ hU₁ U₂ hU₂ heq =>
        hinj_ins (Finset.mem_filter.mp (Finset.mem_filter.mp hU₁).1).1
                 (Finset.mem_filter.mp (Finset.mem_filter.mp hU₂).1).1 heq),
          ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun U hU => hsign_ins U (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).1)
    have hpart : ∑ U ∈ A_lo, mobiusSign U + ∑ U ∈ A_hi, mobiusSign U = ∑ U ∈ A, mobiusSign U := by
      have hdisj : Disjoint A_lo A_hi := by
        rw [Finset.disjoint_left]
        intro U h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        omega
      rw [← Finset.sum_union hdisj]
      congr 1
      ext U
      simp only [Finset.mem_union, Finset.mem_filter, A_lo, A_hi]
      constructor
      · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
      · intro hA
        by_cases hlt : m * setProd U < R
        · exact Or.inl ⟨hA, hlt⟩
        · exact Or.inr ⟨hA, Nat.le_of_not_lt hlt⟩
    rw [hbelow_eq, Finset.sum_union hdisj_below, hcross_eq, hsum_lo, hsum_hi]
    linarith

/-! ### 3. Referee Minor #1: Exact prime-deletion identity on interval I = [x^A, x^C] -/

/-- For any positive integer k, finite set I of primes, and weight function W : N -> R:
    W(k) * 1_{exists p in I, p | k} = sum_{p in I, p | k} W(k) * 1_{p <= min{l | k : l in I}}. -/
theorem indicator_interval_prime_eq_min_sum (k : ℕ) (I : Finset ℕ) (W : ℕ → ℝ) :
    (if (I.filter (fun p => p ∣ k)).Nonempty then W k else 0)
      = ∑ p ∈ I.filter (fun p => p ∣ k),
          if (∀ q ∈ I.filter (fun q => q ∣ k), p ≤ q) then W k else 0 := by
  classical
  set J := I.filter (fun p => p ∣ k)
  by_cases hJ : J.Nonempty
  · rw [if_pos hJ]
    let p₀ := J.min' hJ
    have hp₀_mem : p₀ ∈ J := Finset.min'_mem J hJ
    have hp₀_min : ∀ q ∈ J, p₀ ≤ q := fun q hq => Finset.min'_le J q hq
    rw [Finset.sum_eq_single p₀]
    · rw [if_pos hp₀_min]
    · intro p hp hpne
      rw [if_neg]
      intro hle
      exact hpne (le_antisymm (hle p₀ hp₀_mem) (hp₀_min p hp))
    · intro hnot
      exact absurd hp₀_mem hnot
  · rw [if_neg hJ]
    have hJE : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    simp [hJE]

/-- Referee Minor #1 exact quotient form: if W(k) depends only on prime factors strictly below
    every element of I (in particular when all p in I satisfy p >= x^A and W only checks primes < x^A),
    then for every p in I dividing k (even if p^2 | k), W(k) = W(k / p), and the indicator equals
    sum_{p in I, p | k} W(k / p) * 1_{forall l in I, l | (k / p) -> p <= l}. -/
theorem rough_weight_delete_interval_identity {k : ℕ} (hk : 0 < k) (I : Finset ℕ)
    (hI_prime : ∀ p ∈ I, Nat.Prime p) (W : ℕ → ℝ)
    (hW_inv : ∀ p ∈ I, p ∣ k → W k = W (k / p)) :
    (if (I.filter (fun p => p ∣ k)).Nonempty then W k else 0)
      = ∑ p ∈ I.filter (fun p => p ∣ k),
          if (∀ q ∈ I.filter (fun q => q ∣ k / p), p ≤ q) then W (k / p) else 0 := by
  classical
  rw [indicator_interval_prime_eq_min_sum k I W]
  apply Finset.sum_congr rfl
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpI, hpk⟩
  have hp_prime : Nat.Prime p := hI_prime p hpI
  have hiff : (∀ q ∈ I.filter (fun q => q ∣ k), p ≤ q) ↔
      (∀ q ∈ I.filter (fun q => q ∣ k / p), p ≤ q) := by
    constructor
    · intro h q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqdiv⟩
      have hqk : q ∣ k := hqdiv.trans (Nat.div_dvd_of_dvd hpk)
      exact h q (Finset.mem_filter.mpr ⟨hqI, hqk⟩)
    · intro h q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqk⟩
      by_cases hqp : q = p
      · omega
      · have hq_prime : Nat.Prime q := hI_prime q hqI
        have hcop : Nat.Coprime q p := (Nat.coprime_primes hq_prime hp_prime).mpr hqp
        have hq_div : q ∣ k / p := by
          have hmul : q ∣ p * (k / p) := by rwa [Nat.mul_div_cancel' hpk]
          exact (hcop.dvd_of_dvd_mul_left hmul)
        exact h q (Finset.mem_filter.mpr ⟨hqI, hq_div⟩)
  simp only [hiff, hW_inv p hpI hpk]

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes
