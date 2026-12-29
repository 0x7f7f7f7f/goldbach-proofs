import Mathlib
import Conjectures.LanglandsBridges.MixedCasimirRankSeries.Poly
import Conjectures.LanglandsBridges.MixedCasimirRankSeries.Part

namespace MixedCasimirRankSeries

open scoped BigOperators Classical

-- ============================================================================
-- Inversion sign and permutation sign
-- ============================================================================

def invFin {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ π e.2 < π e.1)).card

def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)

def vanderProd {n : ℕ} (π : Equiv.Perm (Fin n)) : ℤ :=
  ∏ e ∈ orderedPairs n, ((π e.2).val - (π e.1).val : ℤ)

lemma vanderProd_one_ne_zero (n : ℕ) : vanderProd (1 : Equiv.Perm (Fin n)) ≠ 0 := by
  unfold vanderProd
  rw [Finset.prod_ne_zero_iff]
  intro e he
  have hlt : e.1.val < e.2.val := (Finset.mem_filter.mp he).2
  simp only [Equiv.Perm.coe_one, id_eq]
  omega

lemma vanderProd_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    vanderProd (π₁ * π₂) = (-1 : ℤ) ^ (invFin π₂) * vanderProd π₁ := by
  unfold vanderProd invFin
  have hmap : ∏ e ∈ orderedPairs n, ((π₁ (π₂ e.2)).val - (π₁ (π₂ e.1)).val : ℤ) =
      ∏ e ∈ orderedPairs n,
        (if π₂ e.2 < π₂ e.1 then (-1 : ℤ) else 1) *
        (if π₂ e.1 < π₂ e.2 then ((π₁ (π₂ e.2)).val - (π₁ (π₂ e.1)).val : ℤ)
         else ((π₁ (π₂ e.1)).val - (π₁ (π₂ e.2)).val : ℤ)) := by
    refine Finset.prod_congr rfl fun e he => ?_
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    have hne : π₂ e.1 ≠ π₂ e.2 := fun h => ne_of_lt hlt (π₂.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · have hnot : ¬ π₂ e.2 < π₂ e.1 := not_lt_of_gt h
      simp [h, hnot]
    · have hnot : ¬ π₂ e.1 < π₂ e.2 := not_lt_of_gt h
      simp [h, hnot]
  rw [show (∏ e ∈ orderedPairs n, (((π₁ * π₂) e.2).val - ((π₁ * π₂) e.1).val : ℤ)) =
      ∏ e ∈ orderedPairs n, ((π₁ (π₂ e.2)).val - (π₁ (π₂ e.1)).val : ℤ) from rfl]
  rw [hmap, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2
    ext e
    simp [orderedPairs]
  · refine Finset.prod_bij
      (fun e _ => if π₂ e.1 < π₂ e.2 then (π₂ e.1, π₂ e.2) else (π₂ e.2, π₂ e.1))
      ?_ ?_ ?_ ?_
    · intro e he
      have hne : π₂ e.1 ≠ π₂ e.2 := fun h => ne_of_lt (Finset.mem_filter.mp he).2 (π₂.injective h)
      rw [orderedPairs, Finset.mem_filter]
      split_ifs with h
      · exact ⟨Finset.mem_univ _, h⟩
      · exact ⟨Finset.mem_univ _, lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩
    · intro e₁ he₁ e₂ he₂ heq
      have hlt₁ : e₁.1 < e₁.2 := (Finset.mem_filter.mp he₁).2
      have hlt₂ : e₂.1 < e₂.2 := (Finset.mem_filter.mp he₂).2
      split_ifs at heq with h1 h2
      · exact Prod.ext (π₂.injective (congrArg Prod.fst heq)) (π₂.injective (congrArg Prod.snd heq))
      · have a := π₂.injective (congrArg Prod.fst heq)
        have b := π₂.injective (congrArg Prod.snd heq)
        omega
      · have a := π₂.injective (congrArg Prod.fst heq)
        have b := π₂.injective (congrArg Prod.snd heq)
        omega
      · exact Prod.ext (π₂.injective (congrArg Prod.snd heq)) (π₂.injective (congrArg Prod.fst heq))
    · intro y hy
      have hylt : y.1 < y.2 := (Finset.mem_filter.mp hy).2
      let u := π₂.symm y.1
      let v := π₂.symm y.2
      have huv : u ≠ v := fun h => ne_of_lt hylt (by simpa [u, v] using congrArg π₂ h)
      rcases lt_or_gt_of_ne huv with h | h
      · refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
        simp [u, v, hylt]
      · refine ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
        have hnot : ¬ y.2 < y.1 := not_lt_of_gt hylt
        simp [u, v, hnot]
    · intro e _
      split_ifs <;> rfl

lemma invFin_mul_neg_one {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    (-1 : ℤ) ^ (invFin (π₁ * π₂)) = (-1 : ℤ) ^ (invFin π₁) * (-1 : ℤ) ^ (invFin π₂) := by
  have h1 := vanderProd_mul (1 : Equiv.Perm (Fin n)) (π₁ * π₂)
  have h2 := vanderProd_mul π₁ π₂
  have h3 := vanderProd_mul (1 : Equiv.Perm (Fin n)) π₁
  simp only [one_mul] at h1 h3
  rw [h3] at h2
  have heq : (-1 : ℤ) ^ invFin (π₁ * π₂) * vanderProd (1 : Equiv.Perm (Fin n)) =
      ((-1 : ℤ) ^ invFin π₁ * (-1 : ℤ) ^ invFin π₂) * vanderProd (1 : Equiv.Perm (Fin n)) := by
    calc (-1 : ℤ) ^ invFin (π₁ * π₂) * vanderProd (1 : Equiv.Perm (Fin n))
        = vanderProd (π₁ * π₂) := h1.symm
      _ = (-1 : ℤ) ^ invFin π₂ * ((-1 : ℤ) ^ invFin π₁ * vanderProd (1 : Equiv.Perm (Fin n))) := h2
      _ = ((-1 : ℤ) ^ invFin π₁ * (-1 : ℤ) ^ invFin π₂) * vanderProd (1 : Equiv.Perm (Fin n)) := by ring
  exact mul_right_cancel₀ (vanderProd_one_ne_zero n) heq

lemma invFin_swap_neg_one {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (-1 : ℤ) ^ (invFin (Equiv.swap a b)) = -1 := by
  wlog hlt : a < b generalizing a b
  · rw [Equiv.swap_comm]
    exact this hab.symm (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)
  let S := Finset.univ.filter (fun e : Fin n × Fin n =>
    e.1 < e.2 ∧ Equiv.swap a b e.2 < Equiv.swap a b e.1)
  let M := Finset.univ.filter (fun k : Fin n => a < k ∧ k < b)
  let S1 := M.image (fun k => (a, k))
  let S2 := M.image (fun k => (k, b))
  have hSeq : S = insert (a, b) (S1 ∪ S2) := by
    ext ⟨i, j⟩
    simp only [S, S1, S2, M, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, hsw⟩
      by_cases hi1 : i = a
      · subst hi1
        by_cases hj1 : j = b
        · exact Or.inl ⟨rfl, hj1⟩
        · have hjb : j < b := by
            have : Equiv.swap i b j < b := by simpa [Equiv.swap_apply_left] using hsw
            have hji : j ≠ i := ne_of_gt hij
            simpa [Equiv.swap_apply_of_ne_of_ne hji hj1] using this
          exact Or.inr (Or.inl ⟨j, ⟨hij, hjb⟩, rfl, rfl⟩)
      · by_cases hi2 : i = b
        · subst hi2
          have hja : j ≠ a := ne_of_gt (lt_trans hlt hij)
          have hjb : j ≠ i := ne_of_gt hij
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hja hjb] at hsw
          exact absurd (lt_trans hlt hij) (not_lt_of_gt hsw)
        · by_cases hj1 : j = a
          · subst hj1
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi1 hi2] at hsw
            exact absurd (lt_trans hij hlt) (not_lt_of_gt hsw)
          · by_cases hj2 : j = b
            · subst hj2
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi1 hi2] at hsw
              exact Or.inr (Or.inr ⟨i, ⟨hsw, hij⟩, rfl, rfl⟩)
            · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2, Equiv.swap_apply_of_ne_of_ne hj1 hj2] at hsw
              exact absurd hij (not_lt_of_gt hsw)
    · rintro (⟨rfl, rfl⟩ | ⟨k, ⟨hak, hkb⟩, rfl, rfl⟩ | ⟨k, ⟨hak, hkb⟩, rfl, rfl⟩)
      · simp [hlt]
      · refine ⟨hak, ?_⟩
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hak) (ne_of_lt hkb)]
        exact hkb
      · refine ⟨hkb, ?_⟩
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hak) (ne_of_lt hkb)]
        exact hak
  have hnot : (a, b) ∉ S1 ∪ S2 := by
    simp only [S1, S2, M, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    rintro (⟨k, ⟨_, hkb⟩, _, rfl⟩ | ⟨k, ⟨hak, _⟩, rfl, _⟩)
    · exact lt_irrefl _ hkb
    · exact lt_irrefl _ hak
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S1, S2, M, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with ⟨k1, ⟨_, _⟩, rfl⟩
    rcases hx2 with ⟨k2, ⟨hak2, _⟩, heq⟩
    have := congrArg Prod.fst heq
    exact ne_of_gt hak2 this
  have hcard : invFin (Equiv.swap a b) = 2 * M.card + 1 := by
    change S.card = 2 * M.card + 1
    rw [hSeq, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj]
    have hc1 : S1.card = M.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    have hc2 : S2.card = M.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
    omega
  rw [hcard, pow_add, pow_mul]
  norm_num

lemma invFin_neg_one_eq_sign {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (-1 : ℤ) ^ (invFin π) = (Equiv.Perm.sign π : ℤ) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    have h0 : invFin (1 : Equiv.Perm (Fin n)) = 0 := by
      unfold invFin
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ ⟨h1, h2⟩
      exact lt_asymm h1 h2
    simp [h0]
  | swap_mul f x y hxy ih =>
    rw [invFin_mul_neg_one, invFin_swap_neg_one hxy, ih, map_mul, Equiv.Perm.sign_swap hxy]
    simp

-- ============================================================================
-- Idempotent cycle-trace & Stirling sums
-- ============================================================================

def liftPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases 0 (fun j => (τ j).succ)
  invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
  left_inv x := by refine Fin.cases ?_ ?_ x <;> simp
  right_inv x := by refine Fin.cases ?_ ?_ x <;> simp

lemma liftPerm_mul {k : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin k)) :
    liftPerm (τ₁ * τ₂) = liftPerm τ₁ * liftPerm τ₂ := by
  ext x
  refine Fin.cases ?_ ?_ x <;> simp [liftPerm]

lemma liftPerm_swap {k : ℕ} (a b : Fin k) :
    liftPerm (Equiv.swap a b) = Equiv.swap a.succ b.succ := by
  ext x
  refine Fin.cases ?_ ?_ x
  · simp [liftPerm, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
  · intro j
    simp only [liftPerm, Equiv.coe_fn_mk, Fin.cases_succ]
    by_cases h1 : j = a
    · subst h1; simp
    · by_cases h2 : j = b
      · subst h2; simp
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne h1) (Fin.succ_injective _ |>.ne h2)]

lemma sign_liftPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (liftPerm τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : liftPerm (1 : Equiv.Perm (Fin k)) = 1 := by
      ext x; refine Fin.cases ?_ ?_ x <;> simp [liftPerm]
    simp [h1]
  | swap_mul f x y hxy ih =>
    rw [liftPerm_mul, liftPerm_swap, map_mul, map_mul, ih,
        Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap (Fin.succ_injective _ |>.ne hxy)]

def decompEquiv (k : ℕ) : Fin (k + 1) × Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin (k + 1)) where
  toFun p := Equiv.swap 0 p.1 * liftPerm p.2
  invFun σ :=
    (σ 0,
     { toFun := fun j => ((Equiv.swap 0 (σ 0) * σ) j.succ).pred (by
         intro h
         have h0 : (Equiv.swap 0 (σ 0) * σ) 0 = 0 := by simp
         exact Fin.succ_ne_zero j ((Equiv.swap 0 (σ 0) * σ).injective (h.trans h0.symm)))
       invFun := fun j => ((Equiv.swap 0 (σ 0) * σ).symm j.succ).pred (by
         intro h
         have h0 : (Equiv.swap 0 (σ 0) * σ).symm 0 = 0 := by
           apply (Equiv.swap 0 (σ 0) * σ).injective; simp
         exact Fin.succ_ne_zero j ((Equiv.swap 0 (σ 0) * σ).symm.injective (h.trans h0.symm)))
       left_inv := fun j => by
         apply Fin.succ_injective
         simp only [Fin.succ_pred]
         exact (Equiv.swap 0 (σ 0) * σ).symm_apply_apply j.succ
       right_inv := fun j => by
         apply Fin.succ_injective
         simp only [Fin.succ_pred]
         exact (Equiv.swap 0 (σ 0) * σ).apply_symm_apply j.succ })
  left_inv := fun ⟨i, τ⟩ => by
    have h0 : (Equiv.swap 0 i * liftPerm τ) 0 = i := by simp [liftPerm]
    apply Prod.ext
    · exact h0
    · ext j
      have hsucc : ((Equiv.swap 0 ((Equiv.swap 0 i * liftPerm τ) 0) * (Equiv.swap 0 i * liftPerm τ)) j.succ) = (τ j).succ := by
        rw [h0]; simp [liftPerm]
      have hne : (Equiv.swap 0 ((Equiv.swap 0 i * liftPerm τ) 0) * (Equiv.swap 0 i * liftPerm τ)) j.succ ≠ 0 := by
        rw [hsucc]; exact Fin.succ_ne_zero (τ j)
      have h1 : ((Equiv.swap 0 ((Equiv.swap 0 i * liftPerm τ) 0) * (Equiv.swap 0 i * liftPerm τ)) j.succ).pred hne = τ j :=
        Fin.succ_injective _ (by rw [Fin.succ_pred]; exact hsucc)
      exact congrArg Fin.val h1
  right_inv := fun σ => by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp [liftPerm]
    · intro j
      simp [liftPerm]

lemma sum_perm_idemp_step {E : Type*} [Field E] {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) E) (hM : M * M = M)
    (i : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) :
    (∑ α : Fin (k + 1) → Fin n,
        ∏ r : Fin (k + 1), M (α ((decompEquiv k (i, τ)) r)) (α r)) =
      (if i = 0 then M.trace else 1) *
        (∑ α' : Fin k → Fin n, ∏ j : Fin k, M (α' (τ j)) (α' j)) := by
  have hcons : ∀ (σ : Equiv.Perm (Fin (k + 1))),
      (∑ α : Fin (k + 1) → Fin n, ∏ r : Fin (k + 1), M (α (σ r)) (α r)) =
      ∑ α' : Fin k → Fin n, ∑ v : Fin n,
        ∏ r : Fin (k + 1), M (Fin.cases v α' (σ r)) (Fin.cases v α' r) := by
    intro σ
    rw [Finset.sum_comm]
    let e : (Fin (k + 1) → Fin n) ≃ Fin n × (Fin k → Fin n) :=
      { toFun := fun α => (α 0, fun j => α j.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun α => by funext r; refine Fin.cases ?_ ?_ r <;> simp
        right_inv := fun ⟨v, α'⟩ => by ext <;> simp }
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ (fun α => by
      have heq : (fun r => Fin.cases (α 0) (fun j => α j.succ) r) = α := by
        funext r; refine Fin.cases ?_ ?_ r <;> simp
      simp [e, heq])
  rw [hcons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α' _ => ?_
  refine Fin.cases ?_ ?_ i
  · simp only [↓reduceIte]
    have hσ0 : decompEquiv k (0, τ) 0 = 0 := by simp [decompEquiv, liftPerm]
    have hσs : ∀ j : Fin k, decompEquiv k (0, τ) j.succ = (τ j).succ := fun j => by
      simp [decompEquiv, liftPerm]
    have hprod : ∀ v : Fin n,
        (∏ r : Fin (k + 1), M (Fin.cases v α' (decompEquiv k (0, τ) r)) (Fin.cases v α' r)) =
        M v v * ∏ j : Fin k, M (α' (τ j)) (α' j) := by
      intro v
      rw [Fin.prod_univ_succ]
      simp [hσ0, hσs]
    simp_rw [hprod, ← Finset.sum_mul]
    rfl
  · intro j₀
    simp only [Fin.succ_ne_zero, ↓reduceIte, one_mul]
    let j₁ : Fin k := τ.symm j₀
    have hσ0 : decompEquiv k (j₀.succ, τ) 0 = j₀.succ := by simp [decompEquiv, liftPerm]
    have hσj1 : decompEquiv k (j₀.succ, τ) j₁.succ = 0 := by simp [decompEquiv, liftPerm, j₁]
    have hσother : ∀ j : Fin k, j ≠ j₁ → decompEquiv k (j₀.succ, τ) j.succ = (τ j).succ := by
      intro j hj
      have hne : τ j ≠ j₀ := fun h => hj (by simp [j₁, ← h])
      have hne' : (τ j).succ ≠ j₀.succ := fun h => hne (Fin.succ_injective _ h)
      change Equiv.swap 0 j₀.succ (liftPerm τ j.succ) = (τ j).succ
      simp only [liftPerm, Equiv.coe_fn_mk, Fin.cases_succ]
      exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero (τ j)) hne'
    have hprod : ∀ v : Fin n,
        (∏ r : Fin (k + 1), M (Fin.cases v α' (decompEquiv k (j₀.succ, τ) r)) (Fin.cases v α' r)) =
        (M (α' j₀) v * M v (α' j₁)) *
          ∏ j ∈ Finset.univ.erase j₁, M (α' (τ j)) (α' j) := by
      intro v
      rw [Fin.prod_univ_succ, hσ0]
      simp only [Fin.cases_zero, Fin.cases_succ]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin k => M (Fin.cases v α' (decompEquiv k (j₀.succ, τ) j.succ)) (α' j))
        (Finset.mem_univ j₁)]
      rw [hσj1]
      simp only [Fin.cases_zero]
      rw [← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [hσother j (Finset.ne_of_mem_erase hj)]
      simp
    simp_rw [hprod, ← Finset.sum_mul]
    have hMM : (∑ v : Fin n, M (α' j₀) v * M v (α' j₁)) = M (α' (τ j₁)) (α' j₁) := by
      have h1 : (M * M) (α' j₀) (α' j₁) = ∑ v : Fin n, M (α' j₀) v * M v (α' j₁) := by
        simp [Matrix.mul_apply]
      rw [← h1, hM]
      simp [j₁]
    rw [hMM, Finset.mul_prod_erase Finset.univ (fun j : Fin k => M (α' (τ j)) (α' j)) (Finset.mem_univ j₁)]

lemma sum_perm_idemp_trace {E : Type*} [Field E] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E) (hM : M * M = M) (k : ℕ) :
    (∑ σ : Equiv.Perm (Fin k), ∑ α : Fin k → Fin n, ∏ r : Fin k, M (α (σ r)) (α r)) =
      ∏ r ∈ Finset.range k, (M.trace + (r : E)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Fintype.sum_equiv (decompEquiv k) _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [sum_perm_idemp_step M hM, ← Finset.mul_sum, ← Finset.sum_mul, ih]
    rw [Finset.prod_range_succ, mul_comm]
    congr 1
    rw [Fin.sum_univ_succ]
    simp

lemma sum_perm_sign_idemp_trace {E : Type*} [Field E] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E) (hM : M * M = M) (k : ℕ) :
    (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : E) *
        ∑ α : Fin k → Fin n, ∏ r : Fin k, M (α (σ r)) (α r)) =
      ∏ r ∈ Finset.range k, (M.trace - (r : E)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Fintype.sum_equiv (decompEquiv k) _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ (i : Fin (k + 1)) (τ : Equiv.Perm (Fin k)),
        (Equiv.Perm.sign (decompEquiv k (i, τ)) : E) *
          (∑ α : Fin (k + 1) → Fin n, ∏ r : Fin (k + 1), M (α ((decompEquiv k (i, τ)) r)) (α r)) =
        ((if i = 0 then M.trace else (-1 : E)) *
          ((Equiv.Perm.sign τ : E) * (∑ α' : Fin k → Fin n, ∏ j : Fin k, M (α' (τ j)) (α' j)))) := by
      intro i τ
      rw [sum_perm_idemp_step M hM i τ]
      have hsgn : (Equiv.Perm.sign (decompEquiv k (i, τ)) : E) =
          (if i = 0 then (1 : E) else -1) * (Equiv.Perm.sign τ : E) := by
        have hmul : Equiv.Perm.sign (decompEquiv k (i, τ)) =
            Equiv.Perm.sign (Equiv.swap (0 : Fin (k + 1)) i) * Equiv.Perm.sign (liftPerm τ) :=
          map_mul Equiv.Perm.sign (Equiv.swap (0 : Fin (k + 1)) i) (liftPerm τ)
        rw [hmul, sign_liftPerm]
        by_cases hi : i = 0
        · subst hi; simp
        · rw [Equiv.Perm.sign_swap (Ne.symm hi)]
          simp [hi]
      rw [hsgn]
      split_ifs <;> ring
    simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul, ih]
    rw [Finset.prod_range_succ, mul_comm]
    congr 1
    rw [Fin.sum_univ_succ]
    simp [sub_eq_add_neg]

-- ============================================================================
-- Reynolds projection
-- ============================================================================

noncomputable def reynoldsLM {E : Type*} [Field E] [CharZero E] {d : ℕ → ℕ → ℕ}
    (ρ : ∀ i j : ℕ, (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) →*
      Module.End E (Fin (d i j) → E)) (i j : ℕ) : Module.End E (Fin (d i j) → E) :=
  ((fac i j : E)⁻¹) • ∑ g : Equiv.Perm (Fin i) × Equiv.Perm (Fin j), ρ i j g

lemma fac_cast_eq_card {E : Type*} [Field E] [CharZero E] (i j : ℕ) :
    (fac i j : E) = (Fintype.card (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) : E) := by
  unfold fac
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rfl

lemma fac_cast_ne_zero {E : Type*} [Field E] [CharZero E] (i j : ℕ) :
    (fac i j : E) ≠ 0 := by
  exact_mod_cast fac_ne_zero i j

lemma reynoldsLM_comp_right {E : Type*} [Field E] [CharZero E] {d : ℕ → ℕ → ℕ}
    (ρ : ∀ i j : ℕ, (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) →*
      Module.End E (Fin (d i j) → E)) (i j : ℕ)
    (u : Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) :
    ρ i j u ∘ₗ reynoldsLM ρ i j = reynoldsLM ρ i j := by
  apply LinearMap.ext
  intro x
  unfold reynoldsLM
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum]
  congr 1
  have h1 : ∀ g : Equiv.Perm (Fin i) × Equiv.Perm (Fin j),
      ρ i j u (ρ i j g x) = ρ i j (u * g) x := fun g => by
    have hm : ρ i j (u * g) = ρ i j u * ρ i j g := map_mul (ρ i j) u g
    rw [hm]; rfl
  simp_rw [h1]
  exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun _ => rfl)

lemma reynoldsLM_idemp {E : Type*} [Field E] [CharZero E] {d : ℕ → ℕ → ℕ}
    (ρ : ∀ i j : ℕ, (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) →*
      Module.End E (Fin (d i j) → E)) (i j : ℕ) :
    reynoldsLM ρ i j ∘ₗ reynoldsLM ρ i j = reynoldsLM ρ i j := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply]
  conv_lhs =>
    arg 1
    unfold reynoldsLM
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  have h1 : ∀ g : Equiv.Perm (Fin i) × Equiv.Perm (Fin j),
      ρ i j g (reynoldsLM ρ i j x) = reynoldsLM ρ i j x := fun g =>
    LinearMap.congr_fun (reynoldsLM_comp_right ρ i j g) x
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul E, smul_smul, ← fac_cast_eq_card,
      inv_mul_cancel₀ (fac_cast_ne_zero i j), one_smul]

lemma reynoldsLM_range {E : Type*} [Field E] [CharZero E] {d : ℕ → ℕ → ℕ}
    (ρ : ∀ i j : ℕ, (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) →*
      Module.End E (Fin (d i j) → E)) (i j : ℕ) :
    LinearMap.range (reynoldsLM ρ i j) =
      (⨅ g, LinearMap.ker (ρ i j g - 1) : Submodule E (Fin (d i j) → E)) := by
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    one_apply_eq_self, sub_eq_zero]
  constructor
  · rintro ⟨x, rfl⟩ g
    have h := LinearMap.congr_fun (reynoldsLM_comp_right ρ i j g) x
    simpa using h
  · intro hy
    refine ⟨y, ?_⟩
    unfold reynoldsLM
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, hy]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul E, smul_smul, ← fac_cast_eq_card,
        inv_mul_cancel₀ (fac_cast_ne_zero i j), one_smul]

lemma idemp_trace_eq_finrank_range {E : Type*} [Field E] {n : ℕ}
    (L : Module.End E (Fin n → E)) (hL : L ∘ₗ L = L) :
    LinearMap.trace E (Fin n → E) L = (Module.finrank E (LinearMap.range L) : E) := by
  let e : (Fin n → E) ≃ₗ[E] (LinearMap.range L × LinearMap.ker L) :=
    { toFun := fun x =>
        (⟨L x, ⟨x, rfl⟩⟩, ⟨x - L x, by
          rw [LinearMap.mem_ker, map_sub]
          have h := LinearMap.congr_fun hL x
          simp only [LinearMap.comp_apply] at h
          rw [h, sub_self]⟩)
      invFun := fun p => p.1.val + p.2.val
      map_add' := fun x y => by ext <;> simp [sub_add_sub_comm]
      map_smul' := fun a x => by ext <;> simp [smul_sub]
      left_inv := fun x => by simp
      right_inv := fun ⟨⟨y, ⟨x, hx⟩⟩, ⟨z, hz⟩⟩ => by
        rw [LinearMap.mem_ker] at hz
        have hLy : L y = y := by rw [← hx]; exact LinearMap.congr_fun hL x
        ext
        · simp [hLy, hz]
        · simp [hLy, hz] }
  have hconj : e.conj L = LinearMap.prodMap LinearMap.id (0 : Module.End E (LinearMap.ker L)) := by
    apply LinearMap.ext
    rintro ⟨⟨y, ⟨x, hx⟩⟩, ⟨z, hz⟩⟩
    rw [LinearMap.mem_ker] at hz
    have hLy : L y = y := by rw [← hx]; exact LinearMap.congr_fun hL x
    apply Prod.ext
    · apply Subtype.ext; simp [LinearEquiv.conj_apply, e, hLy, hz]
    · apply Subtype.ext; simp [LinearEquiv.conj_apply, e, hLy, hz]
  have htr : LinearMap.trace E (Fin n → E) L =
      LinearMap.trace E (LinearMap.range L × LinearMap.ker L) (e.conj L) :=
    (LinearMap.trace_conj' L e).symm
  rw [htr, hconj]
  have hpm := LinearMap.congr_fun (LinearMap.trace_prodMap E (LinearMap.range L) (LinearMap.ker L))
    (LinearMap.id, (0 : Module.End E (LinearMap.ker L)))
  simp only [LinearMap.comp_apply, LinearMap.prodMapLinear_apply, LinearMap.prodMap_apply,
    LinearMap.coprod_apply, LinearMap.id_apply, map_zero, add_zero] at hpm
  rw [hpm, LinearMap.trace_id]

noncomputable def reynoldsMat {E : Type*} [Field E] [CharZero E] {d : ℕ → ℕ → ℕ}
    (ρ : ∀ i j : ℕ, (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) →*
      Module.End E (Fin (d i j) → E)) (i j : ℕ) : Matrix (Fin (d i j)) (Fin (d i j)) E :=
  LinearMap.toMatrix (Pi.basisFun E (Fin (d i j))) (Pi.basisFun E (Fin (d i j))) (reynoldsLM ρ i j)

lemma reynoldsMat_mul {E : Type*} [Field E] [CharZero E] {d : ℕ → ℕ → ℕ}
    (ρ : ∀ i j : ℕ, (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) →*
      Module.End E (Fin (d i j) → E)) (i j : ℕ) :
    reynoldsMat ρ i j * reynoldsMat ρ i j = reynoldsMat ρ i j := by
  unfold reynoldsMat
  rw [← LinearMap.toMatrix_comp, reynoldsLM_idemp]

lemma reynoldsMat_trace {E : Type*} [Field E] [CharZero E] {d : ℕ → ℕ → ℕ}
    (ρ : ∀ i j : ℕ, (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) →*
      Module.End E (Fin (d i j) → E)) (i j : ℕ) :
    (reynoldsMat ρ i j).trace =
      (Module.finrank E (⨅ g, LinearMap.ker (ρ i j g - 1) : Submodule E (Fin (d i j) → E)) : E) := by
  unfold reynoldsMat
  rw [← LinearMap.trace_eq_matrix_trace E (Pi.basisFun E (Fin (d i j))),
      idemp_trace_eq_finrank_range _ (reynoldsLM_idemp ρ i j), reynoldsLM_range]

lemma reynoldsMat_entry {E : Type*} [Field E] [CharZero E] {d : ℕ → ℕ → ℕ}
    (ρ : ∀ i j : ℕ, (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) →*
      Module.End E (Fin (d i j) → E)) (i j : ℕ) (a b : Fin (d i j)) :
    (∑ u : Equiv.Perm (Fin i) × Equiv.Perm (Fin j), ρ i j u (Pi.single b 1) a) =
      (fac i j : E) * reynoldsMat ρ i j a b := by
  unfold reynoldsMat reynoldsLM
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, LinearMap.sum_apply, Finset.sum_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (fac_cast_ne_zero i j), one_mul]

-- ============================================================================
-- moved and buildPerm bijection
-- ============================================================================

def moved (n : ℕ) (S T : Finset (Fin n)) (g : Equiv.Perm (Fin n))
    (a : Equiv.Perm (Fin S.card)) : Prop :=
  S.map g.toEmbedding = T ∧
  ∀ i ∈ S, ∀ k : Fin S.card, k.val = (S.filter (· < i)).card →
    (a k).val = (T.filter (· < g i)).card

lemma rank_orderIsoOfFin {n : ℕ} (S : Finset (Fin n)) (k : Fin S.card) :
    (S.filter (· < (S.orderIsoOfFin rfl k).val)).card = k.val := by
  have hbij : (S.filter (· < (S.orderIsoOfFin rfl k).val)).card =
      (Finset.univ.filter (fun j : Fin S.card => j < k)).card := by
    symm
    refine Finset.card_bij (fun j _ => (S.orderIsoOfFin rfl j).val) ?_ ?_ ?_
    · intro j hj
      have hlt : j < k := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨(S.orderIsoOfFin rfl j).property, ?_⟩
      exact (S.orderIsoOfFin rfl).strictMono hlt
    · intro j₁ _ j₂ _ heq
      exact (S.orderIsoOfFin rfl).injective (Subtype.ext heq)
    · intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hxlt : x < (S.orderIsoOfFin rfl k).val := (Finset.mem_filter.mp hx).2
      let j := (S.orderIsoOfFin rfl).symm ⟨x, hxS⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hsub : S.orderIsoOfFin rfl j < S.orderIsoOfFin rfl k := by
          change (S.orderIsoOfFin rfl j).val < (S.orderIsoOfFin rfl k).val
          have hval : (S.orderIsoOfFin rfl j).val = x := by simp [j]
          rw [hval]; exact hxlt
        exact (S.orderIsoOfFin rfl).lt_iff_lt.mp hsub
      · simp [j]
  rw [hbij]
  have heq : Finset.univ.filter (fun j : Fin S.card => j < k) = Finset.Iio k := by
    ext j; simp
  rw [heq, Fin.card_Iio]

lemma moved_iff {n : ℕ} (S T : Finset (Fin n)) (g : Equiv.Perm (Fin n))
    (a : Equiv.Perm (Fin S.card)) :
    moved n S T g a ↔
      ∃ hcard : S.card = T.card, ∀ k : Fin S.card,
        g (S.orderIsoOfFin rfl k).val = (T.orderIsoOfFin hcard.symm (a k)).val := by
  constructor
  · rintro ⟨hmap, hrank⟩
    have hcard : S.card = T.card := by
      rw [← hmap, Finset.card_map]
    refine ⟨hcard, fun k => ?_⟩
    let i := (S.orderIsoOfFin rfl k).val
    have hiS : i ∈ S := (S.orderIsoOfFin rfl k).property
    have hgiT : g i ∈ T := by
      rw [← hmap]
      exact Finset.mem_map.mpr ⟨i, hiS, rfl⟩
    have hk : k.val = (S.filter (· < i)).card := (rank_orderIsoOfFin S k).symm
    have ha := hrank i hiS k hk
    let k' : Fin T.card := (T.orderIsoOfFin rfl).symm ⟨g i, hgiT⟩
    have hk'val : k'.val = (T.filter (· < g i)).card := by
      have h1 := rank_orderIsoOfFin T k'
      have h2 : (T.orderIsoOfFin rfl k').val = g i := by simp [k']
      rw [h2] at h1
      exact h1.symm
    have hval_eq : (a k).val = k'.val := ha.trans hk'val.symm
    have hgi : (T.orderIsoOfFin rfl k').val = g i := by simp [k']
    rw [← hgi]
    have hcast : ∀ (m : ℕ) (hm : T.card = m) (x : Fin m) (y : Fin T.card),
        x.val = y.val → (T.orderIsoOfFin hm x).val = (T.orderIsoOfFin rfl y).val := by
      rintro m rfl x y hxy
      have : x = y := Fin.ext hxy
      subst this; rfl
    exact (hcast S.card hcard.symm (a k) k' hval_eq).symm
  · rintro ⟨hcard, hval⟩
    refine ⟨?_, ?_⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hy
        let k := (S.orderIsoOfFin rfl).symm ⟨x, hxS⟩
        have hxk : (S.orderIsoOfFin rfl k).val = x := by simp [k]
        simp only [Equiv.toEmbedding_apply]
        rw [← hxk, hval k]
        exact (T.orderIsoOfFin hcard.symm (a k)).property
      · rw [Finset.card_map, hcard]
    · intro i hiS k hk
      let k₀ := (S.orderIsoOfFin rfl).symm ⟨i, hiS⟩
      have hk₀ : k₀.val = (S.filter (· < i)).card := by
        have h1 := rank_orderIsoOfFin S k₀
        have h2 : (S.orderIsoOfFin rfl k₀).val = i := by simp [k₀]
        rw [h2] at h1
        exact h1.symm
      have hkeq : k = k₀ := Fin.ext (hk.trans hk₀.symm)
      subst hkeq
      have hgi : g i = (T.orderIsoOfFin hcard.symm (a k₀)).val := by
        have h2 : g i = g (S.orderIsoOfFin rfl k₀).val := by simp [k₀]
        rw [h2]
        exact hval k₀
      rw [hgi]
      have hcast : ∀ (m : ℕ) (hm : T.card = m) (x : Fin m),
          (T.filter (· < (T.orderIsoOfFin hm x).val)).card = x.val := by
        rintro m rfl x
        exact rank_orderIsoOfFin T x
      exact (hcast S.card hcard.symm (a k₀)).symm

def AutType {m l : ℕ} (P : PartAll m l) : Type :=
  {τ : Equiv.Perm ↥P.val // ∀ B : ↥P.val, (τ B).val.1.card = B.val.1.card ∧ (τ B).val.2.card = B.val.2.card}

noncomputable instance {m l : ℕ} (P : PartAll m l) : Fintype (AutType P) := by
  unfold AutType; infer_instance

noncomputable def buildPerm1 {m l : ℕ} (P : PartAll m l)
    (τ : AutType P) (a : ∀ B : ↥P.val, Equiv.Perm (Fin B.val.1.card)) : Equiv.Perm (Fin m) :=
  let toF : Fin m → Fin m := fun i =>
    let B := (P.property.2.1 i).choose
    let hi : i ∈ B.val.1 := (P.property.2.1 i).choose_spec.1
    let k := (B.val.1.orderIsoOfFin rfl).symm ⟨i, hi⟩
    ((τ.val B).val.1.orderIsoOfFin (τ.property B).1 (a B k)).val
  let invF : Fin m → Fin m := fun j =>
    let C := (P.property.2.1 j).choose
    let hj : j ∈ C.val.1 := (P.property.2.1 j).choose_spec.1
    let B := τ.val.symm C
    have hBC : C.val.1.card = B.val.1.card := by
      have := (τ.property B).1
      simpa [B] using this
    let k' := (C.val.1.orderIsoOfFin hBC).symm ⟨j, hj⟩
    (B.val.1.orderIsoOfFin rfl ((a B).symm k')).val
  { toFun := toF
    invFun := invF
    left_inv := fun i => by
      dsimp only [toF, invF]
      let B := (P.property.2.1 i).choose
      let hi : i ∈ B.val.1 := (P.property.2.1 i).choose_spec.1
      let k := (B.val.1.orderIsoOfFin rfl).symm ⟨i, hi⟩
      let j := ((τ.val B).val.1.orderIsoOfFin (τ.property B).1 (a B k)).val
      have hj : j ∈ (τ.val B).val.1 := ((τ.val B).val.1.orderIsoOfFin (τ.property B).1 (a B k)).property
      have hC : (P.property.2.1 j).choose = τ.val B :=
        ((P.property.2.1 j).choose_spec.2 (τ.val B) hj).symm
      have hcast : ∀ (C B0 : ↥P.val) (hCeq : C = τ.val B) (hB0 : B0 = B) (hjC : j ∈ C.val.1)
          (hBC : C.val.1.card = B0.val.1.card),
          (B0.val.1.orderIsoOfFin rfl
            ((a B0).symm ((C.val.1.orderIsoOfFin hBC).symm ⟨j, hjC⟩))).val = i := by
        intro C B0 hCeq hB0 hjC hBC
        subst C; subst B0
        have heq : ((τ.val B).val.1.orderIsoOfFin hBC).symm ⟨j, hjC⟩ = a B k := by
          apply ((τ.val B).val.1.orderIsoOfFin hBC).injective
          apply Subtype.ext
          rw [OrderIso.apply_symm_apply]
        rw [heq, (a B).symm_apply_apply]
        exact congrArg Subtype.val ((B.val.1.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
      exact hcast (P.property.2.1 j).choose (τ.val.symm (P.property.2.1 j).choose) hC
        (by rw [hC]; exact τ.val.symm_apply_apply B) (P.property.2.1 j).choose_spec.1 _
    right_inv := fun j => by
      dsimp only [toF, invF]
      let C := (P.property.2.1 j).choose
      let hj : j ∈ C.val.1 := (P.property.2.1 j).choose_spec.1
      let B := τ.val.symm C
      have hBC : C.val.1.card = B.val.1.card := by
        have := (τ.property B).1; simpa [B] using this
      let k' := (C.val.1.orderIsoOfFin hBC).symm ⟨j, hj⟩
      let i := (B.val.1.orderIsoOfFin rfl ((a B).symm k')).val
      have hi : i ∈ B.val.1 := (B.val.1.orderIsoOfFin rfl ((a B).symm k')).property
      have hBeq : (P.property.2.1 i).choose = B := ((P.property.2.1 i).choose_spec.2 B hi).symm
      have hcast : ∀ (B' : ↥P.val) (hB' : B' = B) (hi' : i ∈ B'.val.1),
          ((τ.val B').val.1.orderIsoOfFin (τ.property B').1
            (a B' ((B'.val.1.orderIsoOfFin rfl).symm ⟨i, hi'⟩))).val = j := by
        intro B' hB' hi'
        subst hB'
        have hk : (B.val.1.orderIsoOfFin rfl).symm ⟨i, hi'⟩ = (a B).symm k' := by
          apply (B.val.1.orderIsoOfFin rfl).injective
          apply Subtype.ext
          simp [i]
        rw [hk, (a B).apply_symm_apply]
        have hτB : τ.val B = C := by simp [B]
        have hfin : ∀ (D : ↥P.val) (hD : D = C) (hd : D.val.1.card = B.val.1.card),
            (D.val.1.orderIsoOfFin hd k').val = j := by
          rintro D rfl hd
          simp [k']
        exact hfin (τ.val B) hτB (τ.property B).1
      exact hcast (P.property.2.1 i).choose hBeq (P.property.2.1 i).choose_spec.1 }

lemma buildPerm1_moved {m l : ℕ} (P : PartAll m l)
    (τ : AutType P) (a : ∀ B : ↥P.val, Equiv.Perm (Fin B.val.1.card)) (B : ↥P.val) :
    moved m B.val.1 (τ.val B).val.1 (buildPerm1 P τ a) (a B) := by
  rw [moved_iff]
  refine ⟨(τ.property B).1.symm, fun k => ?_⟩
  let i := (B.val.1.orderIsoOfFin rfl k).val
  have hi : i ∈ B.val.1 := (B.val.1.orderIsoOfFin rfl k).property
  have hBeq : (P.property.2.1 i).choose = B := ((P.property.2.1 i).choose_spec.2 B hi).symm
  dsimp only [buildPerm1, Equiv.coe_fn_mk]
  have hcast : ∀ (B' : ↥P.val) (hB' : B' = B) (hi' : i ∈ B'.val.1),
      ((τ.val B').val.1.orderIsoOfFin (τ.property B').1
        (a B' ((B'.val.1.orderIsoOfFin rfl).symm ⟨i, hi'⟩))).val =
      ((τ.val B).val.1.orderIsoOfFin (τ.property B).1 (a B k)).val := by
    intro B' hB' hi'
    subst B'
    have hk : (B.val.1.orderIsoOfFin rfl).symm ⟨i, hi'⟩ = k := by
      apply (B.val.1.orderIsoOfFin rfl).injective
      apply Subtype.ext
      exact congrArg Subtype.val ((B.val.1.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi'⟩)
    rw [hk]
  exact hcast (P.property.2.1 i).choose hBeq (P.property.2.1 i).choose_spec.1

noncomputable def buildPerm2 {m l : ℕ} (P : PartAll m l)
    (τ : AutType P) (b : ∀ B : ↥P.val, Equiv.Perm (Fin B.val.2.card)) : Equiv.Perm (Fin l) :=
  let toF : Fin l → Fin l := fun i =>
    let B := (P.property.2.2 i).choose
    let hi : i ∈ B.val.2 := (P.property.2.2 i).choose_spec.1
    let k := (B.val.2.orderIsoOfFin rfl).symm ⟨i, hi⟩
    ((τ.val B).val.2.orderIsoOfFin (τ.property B).2 (b B k)).val
  let invF : Fin l → Fin l := fun j =>
    let C := (P.property.2.2 j).choose
    let hj : j ∈ C.val.2 := (P.property.2.2 j).choose_spec.1
    let B := τ.val.symm C
    have hBC : C.val.2.card = B.val.2.card := by
      have := (τ.property B).2
      simpa [B] using this
    let k' := (C.val.2.orderIsoOfFin hBC).symm ⟨j, hj⟩
    (B.val.2.orderIsoOfFin rfl ((b B).symm k')).val
  { toFun := toF
    invFun := invF
    left_inv := fun i => by
      dsimp only [toF, invF]
      let B := (P.property.2.2 i).choose
      let hi : i ∈ B.val.2 := (P.property.2.2 i).choose_spec.1
      let k := (B.val.2.orderIsoOfFin rfl).symm ⟨i, hi⟩
      let j := ((τ.val B).val.2.orderIsoOfFin (τ.property B).2 (b B k)).val
      have hj : j ∈ (τ.val B).val.2 := ((τ.val B).val.2.orderIsoOfFin (τ.property B).2 (b B k)).property
      have hC : (P.property.2.2 j).choose = τ.val B :=
        ((P.property.2.2 j).choose_spec.2 (τ.val B) hj).symm
      have hcast : ∀ (C B0 : ↥P.val) (hCeq : C = τ.val B) (hB0 : B0 = B) (hjC : j ∈ C.val.2)
          (hBC : C.val.2.card = B0.val.2.card),
          (B0.val.2.orderIsoOfFin rfl
            ((b B0).symm ((C.val.2.orderIsoOfFin hBC).symm ⟨j, hjC⟩))).val = i := by
        intro C B0 hCeq hB0 hjC hBC
        subst C; subst B0
        have heq : ((τ.val B).val.2.orderIsoOfFin hBC).symm ⟨j, hjC⟩ = b B k := by
          apply ((τ.val B).val.2.orderIsoOfFin hBC).injective
          apply Subtype.ext
          rw [OrderIso.apply_symm_apply]
        rw [heq, (b B).symm_apply_apply]
        exact congrArg Subtype.val ((B.val.2.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
      exact hcast (P.property.2.2 j).choose (τ.val.symm (P.property.2.2 j).choose) hC
        (by rw [hC]; exact τ.val.symm_apply_apply B) (P.property.2.2 j).choose_spec.1 _
    right_inv := fun j => by
      dsimp only [toF, invF]
      let C := (P.property.2.2 j).choose
      let hj : j ∈ C.val.2 := (P.property.2.2 j).choose_spec.1
      let B := τ.val.symm C
      have hBC : C.val.2.card = B.val.2.card := by
        have := (τ.property B).2; simpa [B] using this
      let k' := (C.val.2.orderIsoOfFin hBC).symm ⟨j, hj⟩
      let i := (B.val.2.orderIsoOfFin rfl ((b B).symm k')).val
      have hi : i ∈ B.val.2 := (B.val.2.orderIsoOfFin rfl ((b B).symm k')).property
      have hBeq : (P.property.2.2 i).choose = B := ((P.property.2.2 i).choose_spec.2 B hi).symm
      have hcast : ∀ (B' : ↥P.val) (hB' : B' = B) (hi' : i ∈ B'.val.2),
          ((τ.val B').val.2.orderIsoOfFin (τ.property B').2
            (b B' ((B'.val.2.orderIsoOfFin rfl).symm ⟨i, hi'⟩))).val = j := by
        intro B' hB' hi'
        subst hB'
        have hk : (B.val.2.orderIsoOfFin rfl).symm ⟨i, hi'⟩ = (b B).symm k' := by
          apply (B.val.2.orderIsoOfFin rfl).injective
          apply Subtype.ext
          simp [i]
        rw [hk, (b B).apply_symm_apply]
        have hτB : τ.val B = C := by simp [B]
        have hfin : ∀ (D : ↥P.val) (hD : D = C) (hd : D.val.2.card = B.val.2.card),
            (D.val.2.orderIsoOfFin hd k').val = j := by
          rintro D rfl hd
          simp [k']
        exact hfin (τ.val B) hτB (τ.property B).2
      exact hcast (P.property.2.2 i).choose hBeq (P.property.2.2 i).choose_spec.1 }

lemma buildPerm2_moved {m l : ℕ} (P : PartAll m l)
    (τ : AutType P) (b : ∀ B : ↥P.val, Equiv.Perm (Fin B.val.2.card)) (B : ↥P.val) :
    moved l B.val.2 (τ.val B).val.2 (buildPerm2 P τ b) (b B) := by
  rw [moved_iff]
  refine ⟨(τ.property B).2.symm, fun k => ?_⟩
  let i := (B.val.2.orderIsoOfFin rfl k).val
  have hi : i ∈ B.val.2 := (B.val.2.orderIsoOfFin rfl k).property
  have hBeq : (P.property.2.2 i).choose = B := ((P.property.2.2 i).choose_spec.2 B hi).symm
  dsimp only [buildPerm2, Equiv.coe_fn_mk]
  have hcast : ∀ (B' : ↥P.val) (hB' : B' = B) (hi' : i ∈ B'.val.2),
      ((τ.val B').val.2.orderIsoOfFin (τ.property B').2
        (b B' ((B'.val.2.orderIsoOfFin rfl).symm ⟨i, hi'⟩))).val =
      ((τ.val B).val.2.orderIsoOfFin (τ.property B).2 (b B k)).val := by
    intro B' hB' hi'
    subst B'
    have hk : (B.val.2.orderIsoOfFin rfl).symm ⟨i, hi'⟩ = k := by
      apply (B.val.2.orderIsoOfFin rfl).injective
      apply Subtype.ext
      exact congrArg Subtype.val ((B.val.2.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi'⟩)
    rw [hk]
  exact hcast (P.property.2.2 i).choose hBeq (P.property.2.2 i).choose_spec.1

lemma all_moved_iff {m l : ℕ} (P : PartAll m l) (τ : Equiv.Perm ↥P.val)
    (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l))
    (a : ∀ B : ↥P.val, Equiv.Perm (Fin B.val.1.card))
    (b : ∀ B : ↥P.val, Equiv.Perm (Fin B.val.2.card)) :
    (∀ B : ↥P.val, moved m B.val.1 (τ B).val.1 g.1 (a B) ∧ moved l B.val.2 (τ B).val.2 g.2 (b B)) ↔
      ∃ hτ : ∀ B : ↥P.val, (τ B).val.1.card = B.val.1.card ∧ (τ B).val.2.card = B.val.2.card,
        g = (buildPerm1 P ⟨τ, hτ⟩ a, buildPerm2 P ⟨τ, hτ⟩ b) := by
  constructor
  · intro hall
    have hτ : ∀ B : ↥P.val, (τ B).val.1.card = B.val.1.card ∧ (τ B).val.2.card = B.val.2.card :=
      fun B => ⟨((moved_iff _ _ _ _).mp (hall B).1).choose.symm,
                ((moved_iff _ _ _ _).mp (hall B).2).choose.symm⟩
    refine ⟨hτ, Prod.ext ?_ ?_⟩
    · ext i
      let B := (P.property.2.1 i).choose
      have hi : i ∈ B.val.1 := (P.property.2.1 i).choose_spec.1
      let k := (B.val.1.orderIsoOfFin rfl).symm ⟨i, hi⟩
      have hik : (B.val.1.orderIsoOfFin rfl k).val = i := by simp [k]
      have h1 := ((moved_iff _ _ _ _).mp (hall B).1).choose_spec k
      have h2 := ((moved_iff _ _ _ _).mp (buildPerm1_moved P ⟨τ, hτ⟩ a B)).choose_spec k
      rw [hik] at h1 h2
      have hfin : g.1 i = buildPerm1 P ⟨τ, hτ⟩ a i := h1.trans h2.symm
      exact congrArg Fin.val hfin
    · ext i
      let B := (P.property.2.2 i).choose
      have hi : i ∈ B.val.2 := (P.property.2.2 i).choose_spec.1
      let k := (B.val.2.orderIsoOfFin rfl).symm ⟨i, hi⟩
      have hik : (B.val.2.orderIsoOfFin rfl k).val = i := by simp [k]
      have h1 := ((moved_iff _ _ _ _).mp (hall B).2).choose_spec k
      have h2 := ((moved_iff _ _ _ _).mp (buildPerm2_moved P ⟨τ, hτ⟩ b B)).choose_spec k
      rw [hik] at h1 h2
      have hfin : g.2 i = buildPerm2 P ⟨τ, hτ⟩ b i := h1.trans h2.symm
      exact congrArg Fin.val hfin
  · rintro ⟨hτ, rfl⟩ B
    exact ⟨buildPerm1_moved P ⟨τ, hτ⟩ a B, buildPerm2_moved P ⟨τ, hτ⟩ b B⟩

-- ============================================================================
-- Sign factorization on even blocks of a partition P
-- ============================================================================

lemma inv_even_eq_prod_sign {E : Type*} [Field E] {m l : ℕ} (P : PartAll m l)
    (τ : AutType P) (r : ↥P.val ≃ Fin (Fintype.card ↥P.val)) :
    (-1 : E) ^ (Finset.univ.filter (fun e : ↥P.val × ↥P.val =>
        r e.1 < r e.2 ∧ r (τ.val e.2) < r (τ.val e.1) ∧
        Even (e.1.val.1.card + e.1.val.2.card) ∧ Even (e.2.val.1.card + e.2.val.2.card))).card =
      ∏ z ∈ rectPos m l,
        if (z.1 + z.2) % 2 = 0 then
          (Equiv.Perm.sign
            ({ toFun := fun ⟨B, hB⟩ => ⟨τ.val B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h := (Finset.mem_filter.mp hB).2
                rw [(τ.property B).1, (τ.property B).2]; exact h⟩⟩
               invFun := fun ⟨B, hB⟩ => ⟨τ.val.symm B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h := (Finset.mem_filter.mp hB).2
                have h1 := (τ.property (τ.val.symm B)).1
                have h2 := (τ.property (τ.val.symm B)).2
                simp only [Equiv.apply_symm_apply] at h1 h2
                rw [← h1, ← h2]; exact h⟩⟩
               left_inv := fun ⟨B, _⟩ => Subtype.ext (τ.val.symm_apply_apply B)
               right_inv := fun ⟨B, _⟩ => Subtype.ext (τ.val.apply_symm_apply B) } :
              Equiv.Perm ↥(blkFiber P z)) : E)
        else 1 := by
  let EvenB := {B : ↥P.val // Even (B.val.1.card + B.val.2.card)}
  let τEv : Equiv.Perm EvenB :=
    { toFun := fun ⟨B, hB⟩ => ⟨τ.val B, by rw [(τ.property B).1, (τ.property B).2]; exact hB⟩
      invFun := fun ⟨B, hB⟩ => ⟨τ.val.symm B, by
        have h1 := (τ.property (τ.val.symm B)).1
        have h2 := (τ.property (τ.val.symm B)).2
        simp only [Equiv.apply_symm_apply] at h1 h2
        rw [← h1, ← h2]; exact hB⟩
      left_inv := fun ⟨B, _⟩ => Subtype.ext (τ.val.symm_apply_apply B)
      right_inv := fun ⟨B, _⟩ => Subtype.ext (τ.val.apply_symm_apply B) }
  have hτEv_sz : ∀ B : EvenB, ((τEv B).val.val.1.card, (τEv B).val.val.2.card) =
      (B.val.val.1.card, B.val.val.2.card) := fun B =>
    Prod.ext (τ.property B.val).1 (τ.property B.val).2
  have hτEv_symm_sz : ∀ B : EvenB, ((τEv.symm B).val.val.1.card, (τEv.symm B).val.val.2.card) =
      (B.val.val.1.card, B.val.val.2.card) := fun B => by
    have := hτEv_sz (τEv.symm B)
    simpa using this.symm
  -- Step 1: (-1)^inv = sign(τEv)
  let imgEv : Finset (Fin (Fintype.card ↥P.val)) := Finset.univ.image (fun B : EvenB => r B.val)
  have himgCard : imgEv.card = Fintype.card EvenB := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (r.injective h)), Finset.card_univ]
  let ordEv : Fin (Fintype.card EvenB) ≃o ↥imgEv := imgEv.orderIsoOfFin himgCard
  have hfind : ∀ k : Fin (Fintype.card EvenB), ∃ B : EvenB, r B.val = (ordEv k).val := fun k => by
    obtain ⟨B, _, hB⟩ := Finset.mem_image.mp (ordEv k).property
    exact ⟨B, hB⟩
  let rEv : EvenB ≃ Fin (Fintype.card EvenB) :=
    { toFun := fun B => ordEv.symm ⟨r B.val, Finset.mem_image_of_mem _ (Finset.mem_univ B)⟩
      invFun := fun k => (hfind k).choose
      left_inv := fun B => by
        let k := ordEv.symm ⟨r B.val, Finset.mem_image_of_mem _ (Finset.mem_univ B)⟩
        have h1 : r ((hfind k).choose).val = (ordEv k).val := (hfind k).choose_spec
        have h2 : (ordEv k).val = r B.val := by simp [k]
        exact Subtype.ext (r.injective (h1.trans h2))
      right_inv := fun k => by
        dsimp only
        have h1 : r ((hfind k).choose).val = (ordEv k).val := (hfind k).choose_spec
        have heq : (⟨r ((hfind k).choose).val, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : ↥imgEv) = ordEv k :=
          Subtype.ext h1
        rw [heq]; exact ordEv.symm_apply_apply k }
  have hrEv_lt : ∀ x y : EvenB, rEv x < rEv y ↔ r x.val < r y.val := by
    intro x y
    change ordEv.symm ⟨r x.val, _⟩ < ordEv.symm ⟨r y.val, _⟩ ↔ _
    rw [← ordEv.lt_iff_lt, ordEv.apply_symm_apply, ordEv.apply_symm_apply]
    rfl
  let πEv : Equiv.Perm (Fin (Fintype.card EvenB)) := (rEv.symm.trans τEv).trans rEv
  have hinvEq : (Finset.univ.filter (fun e : ↥P.val × ↥P.val =>
        r e.1 < r e.2 ∧ r (τ.val e.2) < r (τ.val e.1) ∧
        Even (e.1.val.1.card + e.1.val.2.card) ∧ Even (e.2.val.1.card + e.2.val.2.card))).card =
      invFin πEv := by
    unfold invFin
    refine Finset.card_bij
      (fun e he =>
        let h := (Finset.mem_filter.mp he).2
        (rEv ⟨e.1, h.2.2.1⟩, rEv ⟨e.2, h.2.2.2⟩))
      ?_ ?_ ?_
    · intro e he
      have h := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (hrEv_lt ⟨e.1, h.2.2.1⟩ ⟨e.2, h.2.2.2⟩).mpr h.1
      · simp only [πEv, Equiv.trans_apply, Equiv.symm_apply_apply]
        exact (hrEv_lt (τEv ⟨e.2, h.2.2.2⟩) (τEv ⟨e.1, h.2.2.1⟩)).mpr h.2.1
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := congrArg (fun p => (rEv.symm p.1).val) heq
      have h2 := congrArg (fun p => (rEv.symm p.2).val) heq
      simp only [Equiv.symm_apply_apply] at h1 h2
      exact Prod.ext h1 h2
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      let x := rEv.symm p.1
      let y := rEv.symm p.2
      refine ⟨(x.val, y.val), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, x.property, y.property⟩, ?_⟩
      · exact (hrEv_lt x y).mp (by simpa [x, y] using h.1)
      · exact (hrEv_lt (τEv y) (τEv x)).mp (by simpa [πEv, x, y] using h.2)
      · simp [x, y]
  have hstep1 : (-1 : E) ^ (Finset.univ.filter (fun e : ↥P.val × ↥P.val =>
        r e.1 < r e.2 ∧ r (τ.val e.2) < r (τ.val e.1) ∧
        Even (e.1.val.1.card + e.1.val.2.card) ∧ Even (e.2.val.1.card + e.2.val.2.card))).card =
      (Equiv.Perm.sign τEv : E) := by
    rw [hinvEq]
    have hz := invFin_neg_one_eq_sign πEv
    have hzE : (-1 : E) ^ invFin πEv = ((Equiv.Perm.sign πEv : ℤ) : E) := by
      have h1 := congrArg (Int.cast : ℤ → E) hz
      simpa using h1
    have hconj : Equiv.Perm.sign πEv = Equiv.Perm.sign τEv := by
      have hpeq : πEv = Equiv.permCongr rEv τEv := by ext k; rfl
      rw [hpeq, Equiv.Perm.sign_permCongr]
    rw [hconj] at hzE
    exact hzE
  rw [hstep1]
  -- Step 2: Factor sign(τEv) across even bidegrees z ∈ Iev
  let Iev := (rectPos m l).filter (fun z => (z.1 + z.2) % 2 = 0)
  let fibPerm : ∀ z : ℕ × ℕ, Equiv.Perm ↥(blkFiber P z) := fun z =>
    { toFun := fun ⟨B, hB⟩ => ⟨τ.val B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp hB).2
        rw [(τ.property B).1, (τ.property B).2]; exact h⟩⟩
      invFun := fun ⟨B, hB⟩ => ⟨τ.val.symm B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp hB).2
        have h1 := (τ.property (τ.val.symm B)).1
        have h2 := (τ.property (τ.val.symm B)).2
        simp only [Equiv.apply_symm_apply] at h1 h2
        rw [← h1, ← h2]; exact h⟩⟩
      left_inv := fun ⟨B, _⟩ => Subtype.ext (τ.val.symm_apply_apply B)
      right_inv := fun ⟨B, _⟩ => Subtype.ext (τ.val.apply_symm_apply B) }
  have hprod_filt : (∏ z ∈ rectPos m l, if (z.1 + z.2) % 2 = 0 then (Equiv.Perm.sign (fibPerm z) : E) else 1) =
      ∏ z ∈ Iev, (Equiv.Perm.sign (fibPerm z) : E) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  rw [hprod_filt]
  have hmemEv : ∀ (z : ℕ × ℕ) (hz : z ∈ Iev) (B : ↥(blkFiber P z)), Even (B.val.val.1.card + B.val.val.2.card) := by
    intro z hz B
    have hsz := (Finset.mem_filter.mp B.property).2
    have h1 := congrArg Prod.fst hsz
    have h2 := congrArg Prod.snd hsz
    dsimp only at h1 h2
    rw [h1, h2]
    exact Nat.even_iff.mpr (Finset.mem_filter.mp hz).2
  let embPerm : ∀ z ∈ Iev, Equiv.Perm EvenB := fun z _ =>
    { toFun := fun B =>
        if (B.val.val.1.card, B.val.val.2.card) = z then τEv B else B
      invFun := fun B =>
        if (B.val.val.1.card, B.val.val.2.card) = z then τEv.symm B else B
      left_inv := fun B => by
        by_cases h : (B.val.val.1.card, B.val.val.2.card) = z
        · have h' : ((τEv B).val.val.1.card, (τEv B).val.val.2.card) = z := (hτEv_sz B).trans h
          simp [h, h']
        · simp [h]
      right_inv := fun B => by
        by_cases h : (B.val.val.1.card, B.val.val.2.card) = z
        · have h' : ((τEv.symm B).val.val.1.card, (τEv.symm B).val.val.2.card) = z := (hτEv_symm_sz B).trans h
          simp [h, h']
        · simp [h] }
  let liftFib : ∀ (z : ℕ × ℕ) (hz : z ∈ Iev), Equiv.Perm ↥(blkFiber P z) → Equiv.Perm EvenB :=
    fun z hz π =>
      { toFun := fun B =>
          if h : B.val ∈ blkFiber P z then
            ⟨(π ⟨B.val, h⟩).val, hmemEv z hz (π ⟨B.val, h⟩)⟩
          else B
        invFun := fun B =>
          if h : B.val ∈ blkFiber P z then
            ⟨(π.symm ⟨B.val, h⟩).val, hmemEv z hz (π.symm ⟨B.val, h⟩)⟩
          else B
        left_inv := fun B => by
          by_cases h : B.val ∈ blkFiber P z
          · have h' : (π ⟨B.val, h⟩).val ∈ blkFiber P z := (π ⟨B.val, h⟩).property
            simp [h, h']
          · simp [h]
        right_inv := fun B => by
          by_cases h : B.val ∈ blkFiber P z
          · have h' : (π.symm ⟨B.val, h⟩).val ∈ blkFiber P z := (π.symm ⟨B.val, h⟩).property
            simp [h, h']
          · simp [h] }
  have hlift_mul : ∀ z (hz : z ∈ Iev) (π₁ π₂ : Equiv.Perm ↥(blkFiber P z)),
      liftFib z hz (π₁ * π₂) = liftFib z hz π₁ * liftFib z hz π₂ := by
    intro z hz π₁ π₂
    apply Equiv.ext; intro B
    by_cases h : B.val ∈ blkFiber P z
    · have h' : (π₂ ⟨B.val, h⟩).val ∈ blkFiber P z := (π₂ ⟨B.val, h⟩).property
      apply Subtype.ext; simp [liftFib, h, h']
    · apply Subtype.ext; simp [liftFib, h]
  have hlift_one : ∀ z (hz : z ∈ Iev), liftFib z hz 1 = 1 := by
    intro z hz; apply Equiv.ext; intro B; apply Subtype.ext; simp [liftFib]
  have hlift_swap : ∀ z (hz : z ∈ Iev) (a b : ↥(blkFiber P z)),
      liftFib z hz (Equiv.swap a b) =
        Equiv.swap (⟨a.val, hmemEv z hz a⟩ : EvenB) (⟨b.val, hmemEv z hz b⟩ : EvenB) := by
    intro z hz a b
    apply Equiv.ext; intro B
    let aE : EvenB := ⟨a.val, hmemEv z hz a⟩
    let bE : EvenB := ⟨b.val, hmemEv z hz b⟩
    change liftFib z hz (Equiv.swap a b) B = Equiv.swap aE bE B
    by_cases h : B.val ∈ blkFiber P z
    · by_cases h1 : (⟨B.val, h⟩ : ↥(blkFiber P z)) = a
      · have hval : B.val = a.val := congrArg (Subtype.val : ↥(blkFiber P z) → ↥P.val) h1
        have hBe : B = aE := Subtype.ext hval
        apply Subtype.ext
        simp only [liftFib, Equiv.coe_fn_mk, h, ↓reduceDIte, h1, Equiv.swap_apply_left]
        rw [hBe, Equiv.swap_apply_left]
      · by_cases h2 : (⟨B.val, h⟩ : ↥(blkFiber P z)) = b
        · have hval : B.val = b.val := congrArg (Subtype.val : ↥(blkFiber P z) → ↥P.val) h2
          have hBe : B = bE := Subtype.ext hval
          apply Subtype.ext
          simp only [liftFib, Equiv.coe_fn_mk, h, ↓reduceDIte, h2, Equiv.swap_apply_right]
          rw [hBe, Equiv.swap_apply_right]
        · have hne1 : B ≠ aE := fun he => h1 (Subtype.ext (congrArg (Subtype.val : EvenB → ↥P.val) he))
          have hne2 : B ≠ bE := fun he => h2 (Subtype.ext (congrArg (Subtype.val : EvenB → ↥P.val) he))
          apply Subtype.ext
          simp only [liftFib, Equiv.coe_fn_mk, h, ↓reduceDIte,
            Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · have hne1 : B ≠ aE := fun he => h (by rw [congrArg (Subtype.val : EvenB → ↥P.val) he]; exact a.property)
      have hne2 : B ≠ bE := fun he => h (by rw [congrArg (Subtype.val : EvenB → ↥P.val) he]; exact b.property)
      apply Subtype.ext
      simp only [liftFib, Equiv.coe_fn_mk, h, ↓reduceDIte, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hsign_lift : ∀ z (hz : z ∈ Iev) (π : Equiv.Perm ↥(blkFiber P z)),
      Equiv.Perm.sign (liftFib z hz π) = Equiv.Perm.sign π := by
    intro z hz π
    induction π using Equiv.Perm.swap_induction_on with
    | one => rw [hlift_one z hz, map_one, map_one]
    | swap_mul f a b hab ih =>
      have habE : (⟨a.val, hmemEv z hz a⟩ : EvenB) ≠ ⟨b.val, hmemEv z hz b⟩ :=
        fun he => hab (Subtype.ext (congrArg (Subtype.val : EvenB → ↥P.val) he))
      rw [hlift_mul z hz, hlift_swap z hz, map_mul, map_mul, ih,
          Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap habE]
  have hlift_eq_emb : ∀ z (hz : z ∈ Iev), liftFib z hz (fibPerm z) = embPerm z hz := by
    intro z hz
    apply Equiv.ext; rintro ⟨B, hB⟩
    have hiff : B ∈ blkFiber P z ↔ (B.val.1.card, B.val.2.card) = z := by
      simp [blkFiber]
    apply Subtype.ext
    by_cases h : B ∈ blkFiber P z
    · simp only [liftFib, embPerm, fibPerm, τEv, Equiv.coe_fn_mk, h, ↓reduceDIte, hiff.mp h, ↓reduceIte]
    · simp only [liftFib, embPerm, Equiv.coe_fn_mk, h, ↓reduceDIte, mt hiff.mpr h, ↓reduceIte]
  have hsign_emb : ∀ z (hz : z ∈ Iev), Equiv.Perm.sign (embPerm z hz) = Equiv.Perm.sign (fibPerm z) := by
    intro z hz
    rw [← hlift_eq_emb z hz, hsign_lift z hz]
  let restPerm : Finset (ℕ × ℕ) → Equiv.Perm EvenB := fun S =>
    { toFun := fun B =>
        if (B.val.val.1.card, B.val.val.2.card) ∈ S then τEv B else B
      invFun := fun B =>
        if (B.val.val.1.card, B.val.val.2.card) ∈ S then τEv.symm B else B
      left_inv := fun B => by
        by_cases h : (B.val.val.1.card, B.val.val.2.card) ∈ S
        · have h' : ((τEv B).val.val.1.card, (τEv B).val.val.2.card) ∈ S := by rw [hτEv_sz B]; exact h
          simp [h, h']
        · simp [h]
      right_inv := fun B => by
        by_cases h : (B.val.val.1.card, B.val.val.2.card) ∈ S
        · have h' : ((τEv.symm B).val.val.1.card, (τEv.symm B).val.val.2.card) ∈ S := by
            rw [hτEv_symm_sz B]; exact h
          simp [h, h']
        · simp [h] }
  have hrest_sign : ∀ S : Finset (ℕ × ℕ), S ⊆ Iev →
      (Equiv.Perm.sign (restPerm S) : E) = ∏ z ∈ S, (Equiv.Perm.sign (fibPerm z) : E) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      have h1 : restPerm ∅ = 1 := by apply Equiv.ext; intro B; simp [restPerm]
      simp [h1]
    | insert a S ha ih =>
      intro hsub
      have haI : a ∈ Iev := hsub (Finset.mem_insert_self a S)
      have hSsub : S ⊆ Iev := Finset.Subset.trans (Finset.subset_insert a S) hsub
      have hmul : restPerm (insert a S) = embPerm a haI * restPerm S := by
        apply Equiv.ext; intro B
        by_cases hBa : (B.val.val.1.card, B.val.val.2.card) = a
        · simp only [restPerm, embPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk,
            Finset.mem_insert, hBa, true_or, ha, ↓reduceIte]
        · by_cases hBS : (B.val.val.1.card, B.val.val.2.card) ∈ S
          · have h' : ((τEv B).val.val.1.card, (τEv B).val.val.2.card) ≠ a := by
              rw [hτEv_sz B]; exact hBa
            simp only [restPerm, embPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk,
              Finset.mem_insert, hBa, hBS, or_true, ↓reduceIte, h']
          · simp only [restPerm, embPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk,
              Finset.mem_insert, hBa, hBS, or_self, ↓reduceIte]
      rw [hmul, map_mul, Units.val_mul, Int.cast_mul, hsign_emb a haI, ih hSsub,
          Finset.prod_insert ha]
  have hfull : restPerm Iev = τEv := by
    apply Equiv.ext; intro B
    have hmem : (B.val.val.1.card, B.val.val.2.card) ∈ Iev := by
      rw [Finset.mem_filter]
      exact ⟨partAll_blk_mem_rectPos P B.val, Nat.even_iff.mp B.property⟩
    simp only [restPerm, Equiv.coe_fn_mk, hmem, ↓reduceIte]
  rw [← hfull]
  exact hrest_sign Iev (Finset.Subset.refl _)

end MixedCasimirRankSeries
