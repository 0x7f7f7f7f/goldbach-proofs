import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeGaps
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeArcs

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeTails

open Finset BigOperators Equiv
open scoped Classical
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeGaps
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeArcs

private lemma prob_subset_disjoint {k m : ℕ} (hmk : m ≤ k) (A : Finset (Fin k)) :
    (((subsetsK k m).filter (fun S => Disjoint S A)).card : ℝ) / (k.choose m : ℝ) ≤
      Real.exp (-(m : ℝ) * (A.card : ℝ) / (k : ℝ)) := by
  have hc : ((subsetsK k m).filter (fun S => Disjoint S A)).card = (k - A.card).choose m := by
    have heq : (subsetsK k m).filter (fun S => Disjoint S A) = Finset.powersetCard m (Finset.univ \ A) := by
      ext S; simp only [subsetsK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_sdiff, Finset.subset_univ, true_and, and_comm]
    rw [heq, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin]
  rw [hc]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hm0 : m = 0 := by omega
    subst hm0; simp [Finset.eq_empty_of_isEmpty A]
  · have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
    by_cases hlt : k - A.card < m
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]; exact Real.exp_nonneg _
    · have hle : m ≤ k - A.card := Nat.le_of_not_lt hlt
      have hprod : ((k - A.card).choose m : ℝ) / (k.choose m : ℝ) ≤
          (1 - (A.card : ℝ) / (k : ℝ)) ^ m := by
        -- Induction on m: C(k - d, m) / C(k, m) ≤ (1 - d/k)^m
        have hind : ∀ r : ℕ, r ≤ k - A.card →
            ((k - A.card).choose r : ℝ) ≤ (1 - (A.card : ℝ) / (k : ℝ)) ^ r * (k.choose r : ℝ) := by
          intro r; induction r with
          | zero => intro _; simp
          | succ r ih =>
            intro hr
            have h1 := Nat.choose_succ_right_eq (k - A.card) r
            have h2 := Nat.choose_succ_right_eq k r
            have h1r : ((k - A.card).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
                ((k - A.card).choose r : ℝ) * ((k - A.card - r : ℕ) : ℝ) := by exact_mod_cast h1
            have h2r : (k.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
                (k.choose r : ℝ) * ((k - r : ℕ) : ℝ) := by exact_mod_cast h2
            have hfac : ((k - A.card - r : ℕ) : ℝ) ≤
                (1 - (A.card : ℝ) / (k : ℝ)) * ((k - r : ℕ) : ℝ) := by
              have hA_le : A.card ≤ k := (Finset.card_le_univ A).trans (le_of_eq (Fintype.card_fin k))
              have hkr_le : (k - r : ℕ) ≤ k := Nat.sub_le k r
              have hsub : ((k - r : ℕ) : ℝ) - ((k - A.card - r : ℕ) : ℝ) = (A.card : ℝ) := by
                have : (k - A.card - r) + A.card = k - r := by omega
                have : ((k - A.card - r : ℕ) : ℝ) + (A.card : ℝ) = ((k - r : ℕ) : ℝ) := by
                  exact_mod_cast this
                linarith
              have hrat : (A.card : ℝ) / (k : ℝ) * ((k - r : ℕ) : ℝ) ≤ (A.card : ℝ) := by
                rw [div_mul_eq_mul_div, div_le_iff₀ hk_r]
                exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkr_le) (Nat.cast_nonneg _)
              linarith
            have h1nn : 0 ≤ 1 - (A.card : ℝ) / (k : ℝ) := by
              rw [sub_nonneg, div_le_one hk_r]
              exact Nat.cast_le.mpr ((Finset.card_le_univ A).trans (le_of_eq (Fintype.card_fin k)))
            have hrpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hstep : ((k - A.card).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) ≤
                (1 - (A.card : ℝ) / (k : ℝ)) ^ (r + 1) * ((k.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
              rw [h1r, h2r, pow_succ]
              calc ((k - A.card).choose r : ℝ) * ((k - A.card - r : ℕ) : ℝ)
                  ≤ ((1 - (A.card : ℝ) / (k : ℝ)) ^ r * (k.choose r : ℝ)) *
                    ((1 - (A.card : ℝ) / (k : ℝ)) * ((k - r : ℕ) : ℝ)) :=
                    mul_le_mul (ih (by omega)) hfac (Nat.cast_nonneg _) (by positivity)
                _ = _ := by ring
            exact le_of_mul_le_mul_right (by linarith) hrpos
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hmk))]
        exact hind m hle
      have h1nn : 0 ≤ 1 - (A.card : ℝ) / (k : ℝ) := by
        rw [sub_nonneg, div_le_one hk_r]
        exact Nat.cast_le.mpr ((Finset.card_le_univ A).trans (le_of_eq (Fintype.card_fin k)))
      have hexp : 1 - (A.card : ℝ) / (k : ℝ) ≤ Real.exp (-((A.card : ℝ) / (k : ℝ))) := by
        linarith [Real.add_one_le_exp (-((A.card : ℝ) / (k : ℝ)))]
      calc ((k - A.card).choose m : ℝ) / (k.choose m : ℝ)
          ≤ (1 - (A.card : ℝ) / (k : ℝ)) ^ m := hprod
        _ ≤ (Real.exp (-((A.card : ℝ) / (k : ℝ)))) ^ m := pow_le_pow_left₀ h1nn hexp m
        _ = Real.exp ((m : ℝ) * (-((A.card : ℝ) / (k : ℝ)))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(m : ℝ) * (A.card : ℝ) / (k : ℝ)) := by congr 1; ring

private lemma prob_subset_mem_disjoint {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (x : Fin k) (A : Finset (Fin k)) (hxA : x ∉ A) :
    (((subsetsK k m).filter (fun S => x ∈ S ∧ Disjoint S A)).card : ℝ) / (k.choose m : ℝ) ≤
      ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * (A.card : ℝ) / (k : ℝ)) := by
  have hkpos : 0 < k := by omega
  have hcard_eq : ((subsetsK k m).filter (fun S => x ∈ S ∧ Disjoint S A)).card =
      (k - 1 - A.card).choose (m - 1) := by
    let rest : Finset (Fin k) := (Finset.univ.erase x) \ A
    have hrest : rest.card = k - 1 - A.card := by
      have hsub : A ⊆ Finset.univ.erase x := fun y hy =>
        Finset.mem_erase.mpr ⟨fun h => hxA (h ▸ hy), Finset.mem_univ y⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]
    rw [← hrest, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun S _ => S.erase x) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSk, hxS, hdisj⟩
      refine Finset.mem_powersetCard.mpr ⟨fun y hy => ?_, by
        rw [Finset.card_erase_of_mem hxS, (Finset.mem_filter.mp hSk).2]⟩
      rcases Finset.mem_erase.mp hy with ⟨hyx, hyS⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩,
        Finset.disjoint_left.mp hdisj hyS⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2.1,
        ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2.1, heq]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hxT : x ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hTsub h)).1).1 rfl
      refine ⟨insert x T, Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self x T, ?_⟩,
        Finset.erase_insert hxT⟩
      · simp only [subsetsK, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.card_insert_of_notMem hxT, hTcard]; omega
      · rw [Finset.disjoint_insert_left]
        exact ⟨hxA, Finset.disjoint_left.mpr fun y hy => (Finset.mem_sdiff.mp (hTsub hy)).2⟩
  rw [hcard_eq]
  have hchoose : m * k.choose m = k * (k - 1).choose (m - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (k - 1) (m - 1)
    rw [Nat.sub_add_cancel hkpos, Nat.sub_add_cancel hm] at h1; linarith
  have hch_r : (k.choose m : ℝ) = ((k : ℝ) / (m : ℝ)) * ((k - 1).choose (m - 1) : ℝ) := by
    have h1 : (m : ℝ) * (k.choose m : ℝ) = (k : ℝ) * ((k - 1).choose (m - 1) : ℝ) := by
      exact_mod_cast hchoose
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0]; linarith
  rw [hch_r]
  have hrew : ((k - 1 - A.card).choose (m - 1) : ℝ) /
      (((k : ℝ) / (m : ℝ)) * ((k - 1).choose (m - 1) : ℝ)) =
      ((m : ℝ) / (k : ℝ)) * (((k - 1 - A.card).choose (m - 1) : ℝ) /
        ((k - 1).choose (m - 1) : ℝ)) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0, hk0]
  rw [hrew]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- Apply prob_subset_disjoint on k - 1 (or handle k = 1)
  rcases Nat.eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
  · have hm1 : m = 1 := by omega
    subst hm1
    have hA0 : A.card = 0 := by
      have : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
        hxA (by have : y = x := Fin.ext (by omega); exact this ▸ hy)
      simp [this]
    simp [hA0]
  · have hA_le : A.card ≤ k - 1 := by
      have hsub : A ⊆ Finset.univ.erase x := fun y hy =>
        Finset.mem_erase.mpr ⟨fun h => hxA (h ▸ hy), Finset.mem_univ y⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at this
      exact this
    let A' : Finset (Fin (k - 1)) := (Finset.range A.card).attach.image
      (fun r => ⟨r.1, by have := Finset.mem_range.mp r.2; omega⟩)
    have hA'card : A'.card = A.card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hdisj := prob_subset_disjoint (k := k - 1) (m := m - 1) (by omega) A'
    have hcnt : ((subsetsK (k - 1) (m - 1)).filter (fun S => Disjoint S A')).card =
        (k - 1 - A.card).choose (m - 1) := by
      have heq : (subsetsK (k - 1) (m - 1)).filter (fun S => Disjoint S A') =
          Finset.powersetCard (m - 1) (Finset.univ \ A') := by
        ext S; simp only [subsetsK, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powersetCard, Finset.subset_sdiff, Finset.subset_univ, true_and, and_comm]
      rw [heq, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A'),
        Finset.card_univ, Fintype.card_fin, hA'card]
    rw [hcnt, hA'card] at hdisj
    refine hdisj.trans (Real.exp_le_exp.mpr ?_)
    have h1 : (A.card : ℝ) / (k : ℝ) ≤ (A.card : ℝ) / ((k - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (by omega))
        (Nat.cast_le.mpr (Nat.sub_le k 1))
    have h2 : ((m - 1 : ℕ) : ℝ) * ((A.card : ℝ) / (k : ℝ)) ≤
        ((m - 1 : ℕ) : ℝ) * ((A.card : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    calc -((m - 1 : ℕ) : ℝ) * (A.card : ℝ) / ((k - 1 : ℕ) : ℝ)
        = -(((m - 1 : ℕ) : ℝ) * ((A.card : ℝ) / ((k - 1 : ℕ) : ℝ))) := by ring
      _ ≤ -(((m - 1 : ℕ) : ℝ) * ((A.card : ℝ) / (k : ℝ))) := by linarith
      _ = -((m - 1 : ℕ) : ℝ) * (A.card : ℝ) / (k : ℝ) := by ring

private lemma one_sub_exp_neg_ge_half {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    α / 2 ≤ 1 - Real.exp (-α) := by
  have hexp : Real.exp α ≥ 1 + α := by linarith [Real.add_one_le_exp α]
  have hmul : (1 - α / 2) * Real.exp α ≥ 1 := by
    have h2 : 1 + α + α ^ 2 / 2 ≤ Real.exp α := by
      have hs := Real.sum_le_exp_of_nonneg h0 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
        pow_one, Nat.cast_one, div_one, zero_add] at hs
      linarith
    have h3 : 1 ≤ (1 - α / 2) * (1 + α + α ^ 2 / 2) := by nlinarith
    exact h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hle : Real.exp (-α) ≤ 1 - α / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos α)]; linarith
  linarith

lemma geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos, Finset.sum_mul]
  have htele : ∑ j ∈ Finset.range N, r ^ j * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [htele]; linarith [pow_nonneg hr0 N]

private lemma weighted_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * r ^ j ≤ 2 / (1 - r) ^ 2 := by
  have hpos : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
  rw [le_div_iff₀ hpos]
  have hstep1 : (∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * r ^ j) * (1 - r) ≤
      1 + 2 * ∑ j ∈ Finset.range N, r ^ (j + 1) := by
    rcases N with _ | N
    · simp
    · have htele : (∑ j ∈ Finset.range (N + 1), (2 * (j : ℝ) + 1) * r ^ j) * (1 - r) =
          1 + 2 * ∑ j ∈ Finset.range N, r ^ (j + 1) - (2 * (N : ℝ) + 1) * r ^ (N + 1) := by
        induction N with
        | zero => simp
        | succ n ih2 =>
          rw [Finset.sum_range_succ, add_mul, ih2, Finset.sum_range_succ]
          push_cast; rw [pow_succ, pow_succ]; ring
      rw [htele, Finset.sum_range_succ]
      have : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
      have : 0 ≤ (2 * (N : ℝ) + 1) * r ^ (N + 1) := by positivity
      linarith
  have hstep2 : ∑ j ∈ Finset.range N, r ^ (j + 1) ≤ r / (1 - r) := by
    have : ∑ j ∈ Finset.range N, r ^ (j + 1) = r * ∑ j ∈ Finset.range N, r ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    rw [this]
    calc r * ∑ j ∈ Finset.range N, r ^ j ≤ r * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left (geom_sum_le hr0 hr1 N) hr0
      _ = r / (1 - r) := by ring
  have h1r : 0 < 1 - r := by linarith
  have hmul := mul_le_mul_of_nonneg_right hstep1 (le_of_lt h1r)
  have h2 : (1 + 2 * (r / (1 - r))) * (1 - r) = 1 + r := by field_simp [ne_of_gt h1r]; ring
  have h3 : (1 + 2 * ∑ j ∈ Finset.range N, r ^ (j + 1)) * (1 - r) ≤ 1 + r := by
    rw [← h2]; exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt h1r)
  calc (∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * r ^ j) * (1 - r) ^ 2
      = ((∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * r ^ j) * (1 - r)) * (1 - r) := by ring
    _ ≤ (1 + 2 * ∑ j ∈ Finset.range N, r ^ (j + 1)) * (1 - r) := hmul
    _ ≤ 1 + r := h3
    _ ≤ 2 := by linarith

lemma exp_uncut_sq_le {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, (uncutMass π S) ^ 2) ≤
      12 / (m : ℝ) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hα_le1 : (m : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (Nat.cast_le.mpr hmk)
  set r := Real.exp (-((m : ℝ) / (k : ℝ)))
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have h1mr : (m : ℝ) / (2 * (k : ℝ)) ≤ 1 - r := by
    have hdiv : (m : ℝ) / (2 * (k : ℝ)) = ((m : ℝ) / (k : ℝ)) / 2 := by ring
    have := one_sub_exp_neg_ge_half (by positivity) hα_le1; linarith
  have hr_pow : ∀ d : ℕ, Real.exp (-(m : ℝ) * (d : ℝ) / (k : ℝ)) = r ^ d := fun d => by
    rw [show r ^ d = Real.exp ((d : ℝ) * (-((m : ℝ) / (k : ℝ)))) from (Real.exp_nat_mul _ d).symm]
    congr 1; ring
  have hfixed : ∀ π : Perm (Fin k),
      (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, (uncutMass π S) ^ 2 ≤
        ∑ ℓ ∈ Icc 1 k, (((cyclesOf π).filter (fun C => C.card = ℓ)).card : ℝ) *
          (((ℓ : ℝ) / (k : ℝ)) ^ 2 * r ^ ℓ) +
        ∑ ℓ₁ ∈ Icc 1 k, ∑ ℓ₂ ∈ Icc 1 k,
          (∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
            if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) *
          (((ℓ₁ : ℝ) / (k : ℝ)) * ((ℓ₂ : ℝ) / (k : ℝ)) * r ^ (ℓ₁ + ℓ₂)) := by
    intro π
    have hu : ∀ S : Finset (Fin k), uncutMass π S =
        ∑ C ∈ cyclesOf π, (if Disjoint S C then (1 : ℝ) else 0) * ((C.card : ℝ) / (k : ℝ)) := by
      intro S; unfold uncutMass
      have hflt : cyclesOf π \ hitCycles π S = (cyclesOf π).filter (fun C => Disjoint S C) := by
        ext C; simp only [mem_sdiff, hitCycles, mem_filter, Finset.disjoint_iff_inter_eq_empty,
          Finset.inter_comm S C]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Finset.not_nonempty_iff_eq_empty.mp fun hne => h2 ⟨h1, hne⟩⟩,
               fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, hne⟩ => Finset.not_nonempty_iff_eq_empty.mpr h2 hne⟩⟩
      rw [hflt, sum_filter]; refine sum_congr rfl fun C _ => by split_ifs <;> ring
    have hexp : ∀ S : Finset (Fin k), (uncutMass π S) ^ 2 =
        ∑ C ∈ cyclesOf π, (if Disjoint S C then (1 : ℝ) else 0) * ((C.card : ℝ) / (k : ℝ)) ^ 2 +
        ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
          (if Disjoint S (C₁ ∪ C₂) then (1 : ℝ) else 0) *
            (((C₁.card : ℝ) / (k : ℝ)) * ((C₂.card : ℝ) / (k : ℝ))) := by
      intro S
      rw [hu S, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun C₁ hC₁ => ?_
      rw [← add_sum_erase _ _ hC₁]
      congr 1
      · split_ifs <;> ring
      · refine sum_congr rfl fun C₂ _ => ?_
        simp only [Finset.disjoint_union_right]
        split_ifs <;> first | (exfalso; tauto) | ring
    simp_rw [hexp, sum_add_distrib, mul_add]
    refine add_le_add ?_ ?_
    · rw [sum_comm, mul_sum]
      have h1 : ∑ C ∈ cyclesOf π, (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
          (if Disjoint S C then (1 : ℝ) else 0) * ((C.card : ℝ) / (k : ℝ)) ^ 2 ≤
          ∑ C ∈ cyclesOf π, ((C.card : ℝ) / (k : ℝ)) ^ 2 * r ^ C.card := by
        refine sum_le_sum fun C _ => ?_
        rw [← Finset.sum_mul, sum_boole]
        have hrew : (1 / (k.choose m : ℝ)) * ((((subsetsK k m).filter (fun S => Disjoint S C)).card : ℝ) *
            ((C.card : ℝ) / (k : ℝ)) ^ 2) =
            ((C.card : ℝ) / (k : ℝ)) ^ 2 *
              ((((subsetsK k m).filter (fun S => Disjoint S C)).card : ℝ) / (k.choose m : ℝ)) := by ring
        rw [hrew]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [← hr_pow]; exact prob_subset_disjoint hmk C
      refine h1.trans (le_of_eq ?_)
      rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 k) (fun C hC => by
        rcases mem_image.mp hC with ⟨x, _, rfl⟩
        exact mem_Icc.mpr ⟨by rw [card_orbitOf]; exact lenK_pos k π x,
          by rw [card_orbitOf]; exact lenK_le k π x⟩)]
      refine sum_congr rfl fun ℓ _ => ?_
      rw [sum_congr rfl (fun C hC => by rw [(mem_filter.mp hC).2]), sum_const, nsmul_eq_mul]
    · have hswap : (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
          ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
            (if Disjoint S (C₁ ∪ C₂) then (1 : ℝ) else 0) *
              (((C₁.card : ℝ) / (k : ℝ)) * ((C₂.card : ℝ) / (k : ℝ))) =
          ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
            (((subsetsK k m).filter (fun S => Disjoint S (C₁ ∪ C₂))).card : ℝ) / (k.choose m : ℝ) *
              (((C₁.card : ℝ) / (k : ℝ)) * ((C₂.card : ℝ) / (k : ℝ))) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun C₁ _ => ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun C₂ _ => ?_
        rw [← Finset.sum_mul, sum_boole]; ring
      rw [hswap]
      have h1 : ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
          (((subsetsK k m).filter (fun S => Disjoint S (C₁ ∪ C₂))).card : ℝ) / (k.choose m : ℝ) *
            (((C₁.card : ℝ) / (k : ℝ)) * ((C₂.card : ℝ) / (k : ℝ))) ≤
          ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
            (((C₁.card : ℝ) / (k : ℝ)) * ((C₂.card : ℝ) / (k : ℝ)) * r ^ (C₁.card + C₂.card)) := by
        refine sum_le_sum fun C₁ hC₁ => sum_le_sum fun C₂ hC₂ => ?_
        have hdisj := orbitOf_disjoint_of_ne hC₁ (mem_of_mem_erase hC₂) (ne_of_mem_erase hC₂).symm
        have hc : (C₁ ∪ C₂).card = C₁.card + C₂.card := card_union_of_disjoint hdisj
        have hp := prob_subset_disjoint hmk (C₁ ∪ C₂)
        rw [hc, hr_pow] at hp
        rw [mul_comm _ (r ^ _)]
        exact mul_le_mul_of_nonneg_right hp (by positivity)
      refine h1.trans (le_of_eq ?_)
      have hpart : ∀ C₁ ∈ cyclesOf π, ∀ C₂ ∈ (cyclesOf π).erase C₁,
          (((C₁.card : ℝ) / (k : ℝ)) * ((C₂.card : ℝ) / (k : ℝ)) * r ^ (C₁.card + C₂.card)) =
          ∑ ℓ₁ ∈ Icc 1 k, ∑ ℓ₂ ∈ Icc 1 k,
            (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) *
              (((ℓ₁ : ℝ) / (k : ℝ)) * ((ℓ₂ : ℝ) / (k : ℝ)) * r ^ (ℓ₁ + ℓ₂)) := by
        intro C₁ hC₁ C₂ hC₂
        have h1m : C₁.card ∈ Icc 1 k := by
          rcases mem_image.mp hC₁ with ⟨x, _, rfl⟩
          exact mem_Icc.mpr ⟨by rw [card_orbitOf]; exact lenK_pos k π x,
            by rw [card_orbitOf]; exact lenK_le k π x⟩
        have h2m : C₂.card ∈ Icc 1 k := by
          rcases mem_image.mp (mem_of_mem_erase hC₂) with ⟨x, _, rfl⟩
          exact mem_Icc.mpr ⟨by rw [card_orbitOf]; exact lenK_pos k π x,
            by rw [card_orbitOf]; exact lenK_le k π x⟩
        have hrew : ∀ ℓ₁ ℓ₂ : ℕ, (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) *
            (((ℓ₁ : ℝ) / (k : ℝ)) * ((ℓ₂ : ℝ) / (k : ℝ)) * r ^ (ℓ₁ + ℓ₂)) =
            if C₁.card = ℓ₁ then (if C₂.card = ℓ₂ then
              (((ℓ₁ : ℝ) / (k : ℝ)) * ((ℓ₂ : ℝ) / (k : ℝ)) * r ^ (ℓ₁ + ℓ₂)) else 0) else 0 :=
          fun _ _ => by split_ifs <;> first | (exfalso; tauto) | ring
        simp_rw [hrew, Finset.sum_ite_irrel, Finset.sum_const_zero, sum_ite_eq]
        simp only [h2m, h1m, ↓reduceIte]
      rw [sum_congr rfl fun C₁ hC₁ => sum_congr rfl fun C₂ hC₂ => hpart C₁ hC₁ C₂ hC₂]
      calc ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁, ∑ ℓ₁ ∈ Icc 1 k, ∑ ℓ₂ ∈ Icc 1 k,
            (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) *
              (((ℓ₁ : ℝ) / (k : ℝ)) * ((ℓ₂ : ℝ) / (k : ℝ)) * r ^ (ℓ₁ + ℓ₂))
          = ∑ C₁ ∈ cyclesOf π, ∑ ℓ₁ ∈ Icc 1 k, ∑ C₂ ∈ (cyclesOf π).erase C₁, ∑ ℓ₂ ∈ Icc 1 k,
            (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) *
              (((ℓ₁ : ℝ) / (k : ℝ)) * ((ℓ₂ : ℝ) / (k : ℝ)) * r ^ (ℓ₁ + ℓ₂)) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ ℓ₁ ∈ Icc 1 k, ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁, ∑ ℓ₂ ∈ Icc 1 k,
            (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) *
              (((ℓ₁ : ℝ) / (k : ℝ)) * ((ℓ₂ : ℝ) / (k : ℝ)) * r ^ (ℓ₁ + ℓ₂)) := sum_comm
        _ = ∑ ℓ₁ ∈ Icc 1 k, ∑ C₁ ∈ cyclesOf π, ∑ ℓ₂ ∈ Icc 1 k, ∑ C₂ ∈ (cyclesOf π).erase C₁,
            (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) *
              (((ℓ₁ : ℝ) / (k : ℝ)) * ((ℓ₂ : ℝ) / (k : ℝ)) * r ^ (ℓ₁ + ℓ₂)) :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
        _ = ∑ ℓ₁ ∈ Icc 1 k, ∑ ℓ₂ ∈ Icc 1 k, ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
            (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) *
              (((ℓ₁ : ℝ) / (k : ℝ)) * ((ℓ₂ : ℝ) / (k : ℝ)) * r ^ (ℓ₁ + ℓ₂)) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = _ := by
            refine sum_congr rfl fun ℓ₁ _ => sum_congr rfl fun ℓ₂ _ => ?_
            simp_rw [← Finset.sum_mul]
  have hexp_le := unifK_mono hfixed
  rw [unifK_add, unifK_sum, unifK_sum] at hexp_le
  simp_rw [unifK_sum] at hexp_le
  have hdiag : ∑ ℓ ∈ Icc 1 k, unifK k (fun π =>
      (((cyclesOf π).filter (fun C => C.card = ℓ)).card : ℝ) * (((ℓ : ℝ) / (k : ℝ)) ^ 2 * r ^ ℓ)) ≤
      8 / (m : ℝ) ^ 2 := by
    have hterm : ∀ ℓ ∈ Icc 1 k, unifK k (fun π =>
        (((cyclesOf π).filter (fun C => C.card = ℓ)).card : ℝ) * (((ℓ : ℝ) / (k : ℝ)) ^ 2 * r ^ ℓ)) =
        (1 / ((k : ℝ) ^ 2)) * ((ℓ : ℝ) * r ^ ℓ) := by
      intro ℓ hℓ
      have hm1 := (mem_Icc.mp hℓ).1; have hm2 := (mem_Icc.mp hℓ).2
      have hrw : (fun π : Perm (Fin k) => (((cyclesOf π).filter (fun C => C.card = ℓ)).card : ℝ) *
          (((ℓ : ℝ) / (k : ℝ)) ^ 2 * r ^ ℓ)) = fun π =>
          (((ℓ : ℝ) / (k : ℝ)) ^ 2 * r ^ ℓ) * (((cyclesOf π).filter (fun C => C.card = ℓ)).card : ℝ) := by
        ext π; ring
      rw [hrw, unifK_smul, exp_count_cycles_of_len k hm1 hm2]
      have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hℓ0, ne_of_gt hkpos]
    rw [sum_congr rfl hterm, ← mul_sum]
    have hsum : ∑ ℓ ∈ Icc 1 k, (ℓ : ℝ) * r ^ ℓ ≤ 2 / (1 - r) ^ 2 := by
      have heq : ∑ ℓ ∈ Icc 1 k, (ℓ : ℝ) * r ^ ℓ = ∑ j ∈ range k, ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) := by
        refine sum_bij (fun ℓ _ => ℓ - 1) (fun ℓ hℓ => mem_range.mpr (by
          have := mem_Icc.mp hℓ; omega)) (fun a ha b hb h => by
          have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
          (fun j hj => ⟨j + 1, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩)
          (fun ℓ hℓ => by have := (mem_Icc.mp hℓ).1; rw [Nat.sub_add_cancel this])
      rw [heq]
      have hle : ∑ j ∈ range k, ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) ≤
          ∑ j ∈ range k, (2 * (j : ℝ) + 1) * r ^ j :=
        sum_le_sum fun j _ => by
          rw [pow_succ]; push_cast
          have h1 : (j : ℝ) + 1 ≤ 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
          have h2 : r ^ j * r ≤ r ^ j := mul_le_of_le_one_right (pow_nonneg hr0 j) (le_of_lt hr1)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      exact hle.trans (weighted_geom_sum_le hr0 hr1 k)
    calc (1 / (k : ℝ) ^ 2) * ∑ ℓ ∈ Icc 1 k, (ℓ : ℝ) * r ^ ℓ
        ≤ (1 / (k : ℝ) ^ 2) * (2 / (1 - r) ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (1 / (k : ℝ) ^ 2) * (2 / ((m : ℝ) / (2 * (k : ℝ))) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_left₀ (by positivity) h1mr 2)
      _ = 8 / (m : ℝ) ^ 2 := by field_simp [ne_of_gt hkpos, ne_of_gt hmpos]; ring
  have hoff : ∑ ℓ₁ ∈ Icc 1 k, ∑ ℓ₂ ∈ Icc 1 k, unifK k (fun π =>
      (∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
        if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) *
      (((ℓ₁ : ℝ) / (k : ℝ)) * ((ℓ₂ : ℝ) / (k : ℝ)) * r ^ (ℓ₁ + ℓ₂))) ≤ 4 / (m : ℝ) ^ 2 := by
    have hterm : ∀ ℓ₁ ∈ Icc 1 k, ∀ ℓ₂ ∈ Icc 1 k,
        unifK k (fun π => (∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
          if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) *
          (((ℓ₁ : ℝ) / (k : ℝ)) * ((ℓ₂ : ℝ) / (k : ℝ)) * r ^ (ℓ₁ + ℓ₂))) ≤
        (1 / (k : ℝ) ^ 2) * (r ^ ℓ₁ * r ^ ℓ₂) := by
      intro ℓ₁ h1 ℓ₂ h2
      have hm1 := (mem_Icc.mp h1).1; have hm2 := (mem_Icc.mp h2).1
      have hrw : (fun π : Perm (Fin k) => (∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
          if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) *
          (((ℓ₁ : ℝ) / (k : ℝ)) * ((ℓ₂ : ℝ) / (k : ℝ)) * r ^ (ℓ₁ + ℓ₂))) = fun π =>
          (((ℓ₁ : ℝ) / (k : ℝ)) * ((ℓ₂ : ℝ) / (k : ℝ)) * r ^ (ℓ₁ + ℓ₂)) *
          (∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
            if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) := by ext π; ring
      rw [hrw, unifK_smul, exp_count_distinct_cycle_pairs k hm1 hm2, pow_add]
      split_ifs
      · apply le_of_eq
        have h10 : (ℓ₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h20 : (ℓ₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [h10, h20, ne_of_gt hkpos]
      · rw [mul_zero]; positivity
    have hsum1 : ∑ ℓ ∈ Icc 1 k, r ^ ℓ ≤ 1 / (1 - r) := by
      have heq : ∑ ℓ ∈ Icc 1 k, r ^ ℓ = ∑ j ∈ range k, r ^ (j + 1) := by
        refine sum_bij (fun ℓ _ => ℓ - 1) (fun ℓ hℓ => mem_range.mpr (by
          have := mem_Icc.mp hℓ; omega)) (fun a ha b hb h => by
          have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
          (fun j hj => ⟨j + 1, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩)
          (fun ℓ hℓ => by have := (mem_Icc.mp hℓ).1; rw [Nat.sub_add_cancel this])
      rw [heq]
      exact (sum_le_sum fun j _ => by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0 j) (le_of_lt hr1)).trans
        (geom_sum_le hr0 hr1 k)
    calc ∑ ℓ₁ ∈ Icc 1 k, ∑ ℓ₂ ∈ Icc 1 k, _
        ≤ ∑ ℓ₁ ∈ Icc 1 k, ∑ ℓ₂ ∈ Icc 1 k, (1 / (k : ℝ) ^ 2) * (r ^ ℓ₁ * r ^ ℓ₂) :=
          sum_le_sum fun ℓ₁ h1 => sum_le_sum fun ℓ₂ h2 => hterm ℓ₁ h1 ℓ₂ h2
      _ = (1 / (k : ℝ) ^ 2) * (∑ ℓ ∈ Icc 1 k, r ^ ℓ) ^ 2 := by
          simp_rw [← mul_sum, ← Finset.sum_mul, sq]
      _ ≤ (1 / (k : ℝ) ^ 2) * (1 / (1 - r)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hr0 _) hsum1 2)
            (by positivity)
      _ ≤ (1 / (k : ℝ) ^ 2) * (1 / ((m : ℝ) / (2 * (k : ℝ)))) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) h1mr) 2
      _ = 4 / (m : ℝ) ^ 2 := by field_simp [ne_of_gt hkpos, ne_of_gt hmpos]; ring
  have hsum12 : 8 / (m : ℝ) ^ 2 + 4 / (m : ℝ) ^ 2 = 12 / (m : ℝ) ^ 2 := by ring
  linarith

private lemma harmonic_tail_le {t₀ k : ℕ} (ht₀ : 1 ≤ t₀) (hk : t₀ ≤ k) :
    ∑ ℓ ∈ Icc (t₀ + 1) k, (1 / (ℓ : ℝ)) ≤ Real.log ((k : ℝ) / (t₀ : ℝ)) := by
  have hstep : ∀ ℓ : ℕ, 2 ≤ ℓ → 1 / (ℓ : ℝ) ≤ Real.log (ℓ : ℝ) - Real.log ((ℓ - 1 : ℕ) : ℝ) := by
    intro ℓ hℓ
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hℓ1pos : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hℓ1pos hℓpos)
    rw [Real.log_div (ne_of_gt hℓ1pos) (ne_of_gt hℓpos)] at hlog
    have hsub : ((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ) - 1 = -(1 / (ℓ : ℝ)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [ne_of_gt hℓpos]; ring
    linarith
  have htele : ∀ n : ℕ, t₀ ≤ n →
      ∑ ℓ ∈ Icc (t₀ + 1) n, (Real.log (ℓ : ℝ) - Real.log ((ℓ - 1 : ℕ) : ℝ)) =
      Real.log (n : ℝ) - Real.log (t₀ : ℝ) := by
    intro n; induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hn
      rcases eq_or_lt_of_le hn with rfl | hlt
      · have hempty : Icc (n + 1 + 1) (n + 1) = ∅ := by ext x; simp
        rw [hempty, sum_empty, sub_self]
      · have hle : t₀ ≤ n := by omega
        have hsplit : Icc (t₀ + 1) (n + 1) = insert (n + 1) (Icc (t₀ + 1) n) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnm : n + 1 ∉ Icc (t₀ + 1) n := by simp
        rw [hsplit, sum_insert hnm, ih hle, show n + 1 - 1 = n by omega]; ring
  calc ∑ ℓ ∈ Icc (t₀ + 1) k, (1 / (ℓ : ℝ))
      ≤ ∑ ℓ ∈ Icc (t₀ + 1) k, (Real.log (ℓ : ℝ) - Real.log ((ℓ - 1 : ℕ) : ℝ)) :=
        sum_le_sum fun ℓ hℓ => hstep ℓ (by have := (mem_Icc.mp hℓ).1; omega)
    _ = Real.log (k : ℝ) - Real.log (t₀ : ℝ) := htele k hk
    _ = Real.log ((k : ℝ) / (t₀ : ℝ)) :=
        (Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))).symm

private lemma exp_firstPt_sum_tail_le {k m : ℕ} (hm : 256 ≤ m) (hkm : m ^ 5 ≤ k)
    (F : Perm (Fin k) → Finset (Fin k) → ℕ → ℝ)
    (hF_bd : ∀ (π : Perm (Fin k)) (t : ℕ),
      (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, F π S t ≤
        ∑ C ∈ cyclesOf (blockRep π), ∑ u ∈ range C.card,
          ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * ((max u t : ℕ) : ℝ) / (k : ℝ))) :
    let t₀ := Nat.floor (R_cut m * (k : ℝ) / (m : ℝ))
    unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
      ((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) * F π S (t₀ + j)) ≤
      128 * Real.exp 1 * 201 ^ 2 := by
  intro t₀
  have hm_r : (256 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hk_ge_m : m ≤ k := le_trans (le_self_pow₀ (by omega) (by norm_num)) hkm
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm_r : (m : ℝ) ^ 5 ≤ (k : ℝ) := by exact_mod_cast hkm
  have hlogm_ge4 : (4 : ℝ) ≤ Real.log (m : ℝ) := by
    have h256 : (2 : ℝ) ^ (8 : ℕ) ≤ (m : ℝ) := by norm_num; linarith
    have h1 := Real.log_le_log (by positivity) h256
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
  have hR_lo : 1 / 12 ≤ R_cut m := by unfold R_cut; linarith
  have hR_le_log : R_cut m ≤ Real.log (m : ℝ) := by unfold R_cut; linarith
  have hR_le_m : R_cut m ≤ (m : ℝ) := by
    have := Real.log_le_sub_one_of_pos hmpos; unfold R_cut; linarith
  have hRkm_ge2 : (2 : ℝ) ≤ R_cut m * (k : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hmpos]
    have hnat : 24 * m ≤ m ^ 5 := by
      calc 24 * m ≤ 256 ^ 4 * m := by omega
        _ ≤ m ^ 4 * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_left hm 4)
        _ = m ^ 5 := by ring
    have h1 : (24 : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 5 := by exact_mod_cast hnat
    nlinarith
  have ht0_ge1 : 1 ≤ t₀ := by
    have h1 : (1 : ℝ) ≤ R_cut m * (k : ℝ) / (m : ℝ) := by linarith
    exact Nat.le_floor h1
  have ht0_lek : t₀ ≤ k := by
    have h1 : R_cut m * (k : ℝ) / (m : ℝ) ≤ (k : ℝ) := by
      rw [div_le_iff₀ hmpos]; nlinarith
    exact Nat.floor_le_of_le h1
  have hlog_kt0 : Real.log ((k : ℝ) / (t₀ : ℝ)) ≤ Real.log (m : ℝ) + 4 := by
    have ht0_gt : R_cut m * (k : ℝ) / (2 * (m : ℝ)) ≤ (t₀ : ℝ) := by
      have hhalf : R_cut m * (k : ℝ) / (2 * (m : ℝ)) = (R_cut m * (k : ℝ) / (m : ℝ)) / 2 := by ring
      linarith [Nat.lt_floor_add_one (R_cut m * (k : ℝ) / (m : ℝ))]
    have hrat : (k : ℝ) / (t₀ : ℝ) ≤ 24 * (m : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr ht0_ge1)]
      have h1 : (k : ℝ) / (24 * (m : ℝ)) ≤ (t₀ : ℝ) := by
        have h2 : (k : ℝ) / (24 * (m : ℝ)) ≤ R_cut m * (k : ℝ) / (2 * (m : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc (k : ℝ) * (2 * (m : ℝ)) = 2 * ((k : ℝ) * (m : ℝ)) := by ring
            _ ≤ (24 * R_cut m) * ((k : ℝ) * (m : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = R_cut m * (k : ℝ) * (24 * (m : ℝ)) := by ring
        exact h2.trans ht0_gt
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 24 * (m : ℝ))).mp h1
      linarith
    have h24 : Real.log 24 ≤ 4 := by
      have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        simp only [sum_range_succ, sum_range_zero, Nat.factorial, pow_zero, pow_one,
          Nat.cast_one, div_one, zero_add] at hs; linarith
      have hexp4 : (24 : ℝ) ≤ Real.exp 4 := by
        calc (24 : ℝ) ≤ (5 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hexp1 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have := Real.log_le_log (by norm_num) hexp4; rwa [Real.log_exp] at this
    calc Real.log ((k : ℝ) / (t₀ : ℝ)) ≤ Real.log (24 * (m : ℝ)) :=
          Real.log_le_log (div_pos hkpos (Nat.cast_pos.mpr ht0_ge1)) hrat
      _ = Real.log 24 + Real.log (m : ℝ) := Real.log_mul (by norm_num) (ne_of_gt hmpos)
      _ ≤ Real.log (m : ℝ) + 4 := by linarith
  -- Bound E_{π, S}[F π S t] for any t ≥ t₀
  have hFt : ∀ t : ℕ, t₀ ≤ t →
      unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, F π S t) ≤
        (Real.log (m : ℝ) + 5) * (((m : ℝ) / (k : ℝ)) * ((t + 1 : ℕ) : ℝ) + 4) *
          Real.exp (-((m - 1 : ℕ) : ℝ) * (t : ℝ) / (k : ℝ)) := by
    intro t ht
    set r₁ := Real.exp (-(((m - 1 : ℕ) : ℝ) / (k : ℝ)))
    have hr1_0 : 0 ≤ r₁ := Real.exp_nonneg _
    have hr1_lt : r₁ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by
      have : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity))
    have h1mr1 : ((m - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) ≤ 1 - r₁ := by
      have hα : ((m - 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 :=
        (div_le_one hkpos).mpr (Nat.cast_le.mpr (by omega))
      have hdiv : ((m - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) = (((m - 1 : ℕ) : ℝ) / (k : ℝ)) / 2 := by ring
      have := one_sub_exp_neg_ge_half (by positivity) hα; linarith
    have husum : ∀ ℓ : ℕ, ∑ u ∈ range ℓ,
        ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * ((max u t : ℕ) : ℝ) / (k : ℝ)) ≤
        (((min ℓ (t + 1) : ℕ) : ℝ) * ((m : ℝ) / (k : ℝ)) + if t < ℓ then (4 : ℝ) else 0) *
          Real.exp (-((m - 1 : ℕ) : ℝ) * (t : ℝ) / (k : ℝ)) := by
      intro ℓ
      rw [← sum_filter_add_sum_filter_not (range ℓ) (fun u => u ≤ t)]
      have hpart1 : ∑ u ∈ (range ℓ).filter (fun u => u ≤ t),
          ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * ((max u t : ℕ) : ℝ) / (k : ℝ)) =
          ((min ℓ (t + 1) : ℕ) : ℝ) * ((m : ℝ) / (k : ℝ)) *
            Real.exp (-((m - 1 : ℕ) : ℝ) * (t : ℝ) / (k : ℝ)) := by
        have hflt : (range ℓ).filter (fun u => u ≤ t) = range (min ℓ (t + 1)) := by
          ext u; simp only [mem_filter, mem_range, lt_min_iff]; omega
        rw [hflt]
        have hc : ∀ u ∈ range (min ℓ (t + 1)), max u t = t := fun u hu => by
          rw [mem_range, lt_min_iff] at hu; omega
        rw [sum_congr rfl fun u hu => by rw [hc u hu], sum_const, card_range, nsmul_eq_mul]; ring
      have hpart2 : ∑ u ∈ (range ℓ).filter (fun u => ¬ u ≤ t),
          ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * ((max u t : ℕ) : ℝ) / (k : ℝ)) ≤
          (if t < ℓ then (4 : ℝ) else 0) * Real.exp (-((m - 1 : ℕ) : ℝ) * (t : ℝ) / (k : ℝ)) := by
        by_cases htℓ : t < ℓ
        · simp only [htℓ, ↓reduceIte]
          have hbij : ∑ u ∈ (range ℓ).filter (fun u => ¬ u ≤ t),
              ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * ((max u t : ℕ) : ℝ) / (k : ℝ)) ≤
              ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * (t : ℝ) / (k : ℝ)) *
                ∑ d ∈ range (ℓ - (t + 1)), r₁ ^ d := by
            have heq : ∑ u ∈ (range ℓ).filter (fun u => ¬ u ≤ t),
                ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * ((max u t : ℕ) : ℝ) / (k : ℝ)) =
                ∑ d ∈ range (ℓ - (t + 1)),
                  ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * ((t + 1 + d : ℕ) : ℝ) / (k : ℝ)) := by
              refine sum_bij (fun u _ => u - (t + 1)) (fun u hu => by
                simp only [mem_filter, mem_range] at hu ⊢; omega)
                (fun a ha b hb h => by simp only [mem_filter, mem_range] at ha hb; omega)
                (fun d hd => ⟨t + 1 + d, mem_filter.mpr ⟨mem_range.mpr (by
                  have := mem_range.mp hd; omega), by omega⟩, by omega⟩)
                (fun u hu => by
                  simp only [mem_filter, mem_range] at hu
                  have h1 : max u t = t + 1 + (u - (t + 1)) := by omega
                  rw [h1])
            rw [heq, mul_sum]
            refine sum_le_sum fun d _ => ?_
            have hpow : Real.exp (-((m - 1 : ℕ) : ℝ) * ((t + 1 + d : ℕ) : ℝ) / (k : ℝ)) =
                Real.exp (-((m - 1 : ℕ) : ℝ) * (t : ℝ) / (k : ℝ)) * r₁ * r₁ ^ d := by
              rw [show r₁ ^ d = Real.exp ((d : ℝ) * (-(((m - 1 : ℕ) : ℝ) / (k : ℝ)))) from
                (Real.exp_nat_mul _ d).symm, ← Real.exp_add, ← Real.exp_add]
              congr 1; push_cast; ring
            rw [hpow]
            have hle : r₁ * r₁ ^ d ≤ r₁ ^ d := mul_le_of_le_one_left (pow_nonneg hr1_0 d) (le_of_lt hr1_lt)
            calc ((m : ℝ) / (k : ℝ)) * (Real.exp (-((m - 1 : ℕ) : ℝ) * (t : ℝ) / (k : ℝ)) * r₁ * r₁ ^ d)
                = ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * (t : ℝ) / (k : ℝ)) * (r₁ * r₁ ^ d) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
          refine hbij.trans ?_
          have hg := geom_sum_le hr1_0 hr1_lt (ℓ - (t + 1))
          have hcoef : ((m : ℝ) / (k : ℝ)) * (1 / (1 - r₁)) ≤ 4 := by
            have h1 : 1 / (1 - r₁) ≤ 2 * (k : ℝ) / ((m - 1 : ℕ) : ℝ) := by
              rw [div_le_div_iff₀ (by linarith) (Nat.cast_pos.mpr (by omega))]
              have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp h1mr1; linarith
            calc ((m : ℝ) / (k : ℝ)) * (1 / (1 - r₁))
                ≤ ((m : ℝ) / (k : ℝ)) * (2 * (k : ℝ) / ((m - 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = 2 * (m : ℝ) / ((m - 1 : ℕ) : ℝ) := by field_simp [ne_of_gt hkpos]
              _ ≤ 4 := by
                  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
                  have : m ≤ 2 * (m - 1) := by omega
                  have : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast this
                  linarith
          calc ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * (t : ℝ) / (k : ℝ)) *
                ∑ d ∈ range (ℓ - (t + 1)), r₁ ^ d
              ≤ ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * (t : ℝ) / (k : ℝ)) * (1 / (1 - r₁)) :=
                mul_le_mul_of_nonneg_left hg (by positivity)
            _ = (((m : ℝ) / (k : ℝ)) * (1 / (1 - r₁))) *
                  Real.exp (-((m - 1 : ℕ) : ℝ) * (t : ℝ) / (k : ℝ)) := by ring
            _ ≤ 4 * Real.exp (-((m - 1 : ℕ) : ℝ) * (t : ℝ) / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
        · simp only [htℓ, ↓reduceIte, zero_mul]
          have hempty : (range ℓ).filter (fun u => ¬ u ≤ t) = ∅ := by
            ext u; simp only [mem_filter, mem_range, notMem_empty, iff_false]; omega
          rw [hempty, sum_empty]
      linarith
    have hpt : ∀ π : Perm (Fin k),
        (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, F π S t ≤
          (∑ ℓ ∈ Icc 1 k, (((cyclesOf π).filter (fun C => C.card = ℓ)).card : ℝ) *
            (((min ℓ (t + 1) : ℕ) : ℝ) * ((m : ℝ) / (k : ℝ)) + if t < ℓ then (4 : ℝ) else 0)) *
            Real.exp (-((m - 1 : ℕ) : ℝ) * (t : ℝ) / (k : ℝ)) := by
      intro π
      refine (hF_bd π t).trans ((sum_le_sum fun C _ => husum C.card).trans (le_of_eq ?_))
      rw [← Finset.sum_mul]; congr 1
      rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 k) (fun C hC => by
        rcases mem_image.mp hC with ⟨x, _, rfl⟩
        exact mem_Icc.mpr ⟨by rw [card_orbitOf]; exact lenK_pos k _ x,
          by rw [card_orbitOf]; exact lenK_le k _ x⟩)]
      refine sum_congr rfl fun ℓ _ => ?_
      rw [sum_congr rfl (fun C hC => by rw [(mem_filter.mp hC).2]), sum_const, nsmul_eq_mul,
        card_cyclesOf_blockRep_filter]
    have havg := unifK_mono hpt
    have hsmul_r : ∀ (f : Perm (Fin k) → ℝ) (c : ℝ), unifK k (fun π => f π * c) = unifK k f * c :=
      fun f c => by rw [show (fun π => f π * c) = fun π => c * f π from by ext π; ring, unifK_smul, mul_comm]
    rw [hsmul_r, unifK_sum] at havg
    have hE_eq : ∑ ℓ ∈ Icc 1 k, unifK k (fun π =>
        (((cyclesOf π).filter (fun C => C.card = ℓ)).card : ℝ) *
          (((min ℓ (t + 1) : ℕ) : ℝ) * ((m : ℝ) / (k : ℝ)) + if t < ℓ then (4 : ℝ) else 0)) =
        ∑ ℓ ∈ Icc 1 k, (1 / (ℓ : ℝ)) *
          (((min ℓ (t + 1) : ℕ) : ℝ) * ((m : ℝ) / (k : ℝ)) + if t < ℓ then (4 : ℝ) else 0) := by
      refine sum_congr rfl fun ℓ hℓ => ?_
      rw [hsmul_r, exp_count_cycles_of_len k (mem_Icc.mp hℓ).1 (mem_Icc.mp hℓ).2]
    rw [hE_eq] at havg
    refine havg.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    have htail : ∑ ℓ ∈ Icc (t + 1) k, (1 / (ℓ : ℝ)) ≤ Real.log (m : ℝ) + 4 := by
      have hsub : Icc (t + 1) k ⊆ Icc (t₀ + 1) k := fun ℓ hℓ =>
        mem_Icc.mpr ⟨by have := (mem_Icc.mp hℓ).1; omega, (mem_Icc.mp hℓ).2⟩
      exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        ((harmonic_tail_le ht0_ge1 ht0_lek).trans hlog_kt0)
    have hsumA : ∑ ℓ ∈ Icc 1 k, (1 / (ℓ : ℝ)) * ((min ℓ (t + 1) : ℕ) : ℝ) ≤
        ((t + 1 : ℕ) : ℝ) * (Real.log (m : ℝ) + 5) := by
      rw [← sum_filter_add_sum_filter_not (Icc 1 k) (fun ℓ => ℓ ≤ t + 1)]
      have hA1 : ∑ ℓ ∈ (Icc 1 k).filter (fun ℓ => ℓ ≤ t + 1), (1 / (ℓ : ℝ)) * ((min ℓ (t + 1) : ℕ) : ℝ) ≤
          ((t + 1 : ℕ) : ℝ) := by
        have hterm : ∀ ℓ ∈ (Icc 1 k).filter (fun ℓ => ℓ ≤ t + 1),
            (1 / (ℓ : ℝ)) * ((min ℓ (t + 1) : ℕ) : ℝ) = 1 := fun ℓ hℓ => by
          have h1 := (mem_Icc.mp (mem_filter.mp hℓ).1).1
          have h2 := (mem_filter.mp hℓ).2
          rw [min_eq_left h2, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))]
        rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one]
        have hsub : (Icc 1 k).filter (fun ℓ => ℓ ≤ t + 1) ⊆ Icc 1 (t + 1) := fun ℓ hℓ =>
          mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hℓ).1).1, (mem_filter.mp hℓ).2⟩
        have hc := card_le_card hsub; rw [Nat.card_Icc] at hc; exact_mod_cast (show _ ≤ t + 1 by omega)
      have hA2 : ∑ ℓ ∈ (Icc 1 k).filter (fun ℓ => ¬ ℓ ≤ t + 1),
          (1 / (ℓ : ℝ)) * ((min ℓ (t + 1) : ℕ) : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * (Real.log (m : ℝ) + 4) := by
        have hterm : ∀ ℓ ∈ (Icc 1 k).filter (fun ℓ => ¬ ℓ ≤ t + 1),
            (1 / (ℓ : ℝ)) * ((min ℓ (t + 1) : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) * (1 / (ℓ : ℝ)) := fun ℓ hℓ => by
          have h2 := (mem_filter.mp hℓ).2; rw [min_eq_right (by omega)]; ring
        rw [sum_congr rfl hterm, ← mul_sum]
        have hsub : (Icc 1 k).filter (fun ℓ => ¬ ℓ ≤ t + 1) ⊆ Icc (t + 1) k := fun ℓ hℓ =>
          mem_Icc.mpr ⟨by have := (mem_filter.mp hℓ).2; omega, (mem_Icc.mp (mem_filter.mp hℓ).1).2⟩
        exact mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans htail)
          (Nat.cast_nonneg _)
      linarith
    have hsumB : ∑ ℓ ∈ Icc 1 k, (1 / (ℓ : ℝ)) * (if t < ℓ then (4 : ℝ) else 0) ≤
        4 * (Real.log (m : ℝ) + 4) := by
      have hflt : ∑ ℓ ∈ Icc 1 k, (1 / (ℓ : ℝ)) * (if t < ℓ then (4 : ℝ) else 0) =
          4 * ∑ ℓ ∈ Icc (t + 1) k, (1 / (ℓ : ℝ)) := by
        rw [mul_sum]
        have hsub : Icc (t + 1) k ⊆ Icc 1 k := fun ℓ hℓ =>
          mem_Icc.mpr ⟨by have := (mem_Icc.mp hℓ).1; omega, (mem_Icc.mp hℓ).2⟩
        rw [← sum_subset hsub fun ℓ hℓ hnot => by
          have hle : ¬ t < ℓ := fun h => hnot (mem_Icc.mpr ⟨by omega, (mem_Icc.mp hℓ).2⟩)
          simp [hle]]
        refine sum_congr rfl fun ℓ hℓ => by
          have hlt : t < ℓ := by have := (mem_Icc.mp hℓ).1; omega
          simp [hlt]; ring
      rw [hflt]; linarith
    have hsplit : ∑ ℓ ∈ Icc 1 k, (1 / (ℓ : ℝ)) *
        (((min ℓ (t + 1) : ℕ) : ℝ) * ((m : ℝ) / (k : ℝ)) + if t < ℓ then (4 : ℝ) else 0) =
        ((m : ℝ) / (k : ℝ)) * (∑ ℓ ∈ Icc 1 k, (1 / (ℓ : ℝ)) * ((min ℓ (t + 1) : ℕ) : ℝ)) +
        ∑ ℓ ∈ Icc 1 k, (1 / (ℓ : ℝ)) * (if t < ℓ then (4 : ℝ) else 0) := by
      rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun ℓ _ => by ring
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left hsumA (by positivity : 0 ≤ (m : ℝ) / (k : ℝ))
    linarith
  -- Swap sums over j and apply hFt + weighted_geom_sum_le
  have hswap_j : unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
      ((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) * F π S (t₀ + j)) =
      ((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) *
        unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, F π S (t₀ + j)) := by
    have hpt : ∀ π : Perm (Fin k),
        (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
          ((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) * F π S (t₀ + j) =
        ((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) *
          ((1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, F π S (t₀ + j)) := by
      intro π
      rw [← mul_sum, mul_left_comm (1 / (k.choose m : ℝ)), sum_comm]
      congr 1; rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum]; ring
    simp_rw [hpt]
    rw [unifK_smul, unifK_sum]
    congr 1
    exact sum_congr rfl fun j _ => unifK_smul k _ _
  rw [hswap_j]
  set r_h := Real.exp (-(((m - 1 : ℕ) : ℝ) / (2 * (k : ℝ))))
  have hrh0 : 0 ≤ r_h := Real.exp_nonneg _
  have hrh1 : r_h < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by
    have : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity))
  have h1mrh : (m : ℝ) / (8 * (k : ℝ)) ≤ 1 - r_h := by
    have hα : ((m - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by
        have hnat : ((m - 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at hnat; exact hnat)
    have h1 := one_sub_exp_neg_ge_half (by positivity) hα
    have h2 : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
    have h3 : (m : ℝ) / (8 * (k : ℝ)) ≤ (((m - 1 : ℕ) : ℝ) / (2 * (k : ℝ))) / 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hexp_t0 : Real.exp (-((m - 1 : ℕ) : ℝ) * (t₀ : ℝ) / (k : ℝ)) ≤
      Real.exp 1 * Real.exp (-(R_cut m / 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have ht0_gt : R_cut m * (k : ℝ) / (m : ℝ) - 1 ≤ (t₀ : ℝ) := by
      linarith [Nat.lt_floor_add_one (R_cut m * (k : ℝ) / (m : ℝ))]
    have hm_ratio : (1 / 2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hmpos]
      have hnat : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
      linarith
    have hmk_le1 : ((m - 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 :=
      (div_le_one hkpos).mpr (Nat.cast_le.mpr (by omega))
    have h1 : ((m - 1 : ℕ) : ℝ) * (R_cut m * (k : ℝ) / (m : ℝ)) / (k : ℝ) =
        (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * R_cut m := by field_simp [ne_of_gt hkpos, ne_of_gt hmpos]
    have h2 : R_cut m / 2 ≤ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * R_cut m := by nlinarith
    have h3 : ((m - 1 : ℕ) : ℝ) * (t₀ : ℝ) / (k : ℝ) ≥
        ((m - 1 : ℕ) : ℝ) * (R_cut m * (k : ℝ) / (m : ℝ) - 1) / (k : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht0_gt (Nat.cast_nonneg _)) (le_of_lt hkpos)
    have h4 : ((m - 1 : ℕ) : ℝ) * (R_cut m * (k : ℝ) / (m : ℝ) - 1) / (k : ℝ) =
        ((m - 1 : ℕ) : ℝ) * (R_cut m * (k : ℝ) / (m : ℝ)) / (k : ℝ) - ((m - 1 : ℕ) : ℝ) / (k : ℝ) := by ring
    have hneg : -((m - 1 : ℕ) : ℝ) * (t₀ : ℝ) / (k : ℝ) =
        -(((m - 1 : ℕ) : ℝ) * (t₀ : ℝ) / (k : ℝ)) := by ring
    linarith
  have hjterm : ∀ j ∈ range k,
      unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, F π S (t₀ + j)) ≤
        (Real.log (m : ℝ) + 5) * (R_cut m + 9) * Real.exp 1 * Real.exp (-(R_cut m / 2)) * r_h ^ j := by
    intro j _
    refine (hFt (t₀ + j) (Nat.le_add_right t₀ j)).trans ?_
    have hexp_split : Real.exp (-((m - 1 : ℕ) : ℝ) * ((t₀ + j : ℕ) : ℝ) / (k : ℝ)) =
        Real.exp (-((m - 1 : ℕ) : ℝ) * (t₀ : ℝ) / (k : ℝ)) *
          Real.exp (-((m - 1 : ℕ) : ℝ) * (j : ℝ) / (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp_split]
    have hlin : ((m : ℝ) / (k : ℝ)) * (((t₀ + j + 1 : ℕ) : ℝ)) + 4 ≤
        R_cut m + 5 + ((m : ℝ) / (k : ℝ)) * (j : ℝ) := by
      have ht0_le : (t₀ : ℝ) ≤ R_cut m * (k : ℝ) / (m : ℝ) := Nat.floor_le (by positivity)
      have h1 : ((m : ℝ) / (k : ℝ)) * (t₀ : ℝ) ≤ R_cut m := by
        calc ((m : ℝ) / (k : ℝ)) * (t₀ : ℝ) ≤ ((m : ℝ) / (k : ℝ)) * (R_cut m * (k : ℝ) / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left ht0_le (by positivity)
          _ = R_cut m := by field_simp [ne_of_gt hkpos, ne_of_gt hmpos]
      have h2 : (m : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (Nat.cast_le.mpr hk_ge_m)
      push_cast; linarith
    have hj_abs : (R_cut m + 5 + ((m : ℝ) / (k : ℝ)) * (j : ℝ)) *
        Real.exp (-((m - 1 : ℕ) : ℝ) * (j : ℝ) / (k : ℝ)) ≤ (R_cut m + 9) * r_h ^ j := by
      set u := ((m - 1 : ℕ) : ℝ) * (j : ℝ) / (2 * (k : ℝ))
      have hu_nn : 0 ≤ u := by positivity
      have h1u : 1 ≤ Real.exp u := Real.one_le_exp hu_nn
      have hmj : ((m : ℝ) / (k : ℝ)) * (j : ℝ) ≤ 4 * Real.exp u := by
        have hu_le : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have hm2 : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
        have h4u : ((m : ℝ) / (k : ℝ)) * (j : ℝ) ≤ 4 * u := by
          dsimp [u]; rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ hkpos (by positivity)]
          calc (m : ℝ) * (j : ℝ) * (2 * (k : ℝ)) = (2 * (m : ℝ)) * ((j : ℝ) * (k : ℝ)) := by ring
            _ ≤ (4 * ((m - 1 : ℕ) : ℝ)) * ((j : ℝ) * (k : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 4 * (((m - 1 : ℕ) : ℝ) * (j : ℝ)) * (k : ℝ) := by ring
        linarith
      have hprod : Real.exp u * Real.exp (-((m - 1 : ℕ) : ℝ) * (j : ℝ) / (k : ℝ)) = r_h ^ j := by
        rw [show r_h ^ j = Real.exp ((j : ℝ) * (-(((m - 1 : ℕ) : ℝ) / (2 * (k : ℝ))))) from
          (Real.exp_nat_mul _ j).symm, ← Real.exp_add]
        congr 1; dsimp [u]; ring
      calc (R_cut m + 5 + ((m : ℝ) / (k : ℝ)) * (j : ℝ)) *
            Real.exp (-((m - 1 : ℕ) : ℝ) * (j : ℝ) / (k : ℝ))
          ≤ ((R_cut m + 5) * Real.exp u + 4 * Real.exp u) *
            Real.exp (-((m - 1 : ℕ) : ℝ) * (j : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_nonneg _)
        _ = (R_cut m + 9) * (Real.exp u * Real.exp (-((m - 1 : ℕ) : ℝ) * (j : ℝ) / (k : ℝ))) := by ring
        _ = (R_cut m + 9) * r_h ^ j := by rw [hprod]
    calc (Real.log (m : ℝ) + 5) * (((m : ℝ) / (k : ℝ)) * ((t₀ + j + 1 : ℕ) : ℝ) + 4) *
          (Real.exp (-((m - 1 : ℕ) : ℝ) * (t₀ : ℝ) / (k : ℝ)) *
            Real.exp (-((m - 1 : ℕ) : ℝ) * (j : ℝ) / (k : ℝ)))
        = (Real.log (m : ℝ) + 5) * Real.exp (-((m - 1 : ℕ) : ℝ) * (t₀ : ℝ) / (k : ℝ)) *
            ((((m : ℝ) / (k : ℝ)) * ((t₀ + j + 1 : ℕ) : ℝ) + 4) *
              Real.exp (-((m - 1 : ℕ) : ℝ) * (j : ℝ) / (k : ℝ))) := by ring
      _ ≤ (Real.log (m : ℝ) + 5) * (Real.exp 1 * Real.exp (-(R_cut m / 2))) *
            ((R_cut m + 9) * r_h ^ j) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hexp_t0 (by linarith)
          · exact (mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)).trans hj_abs
          · positivity
          · positivity
      _ = _ := by ring
  have hlog_pow : (Real.log (m : ℝ) + 5) * (R_cut m + 9) * Real.exp (-(R_cut m / 2)) ≤ 201 ^ 2 := by
    have hexp_eq : Real.exp (-(R_cut m / 2)) = ((m : ℝ) ^ (-(1 / 192 : ℝ))) ^ 2 := by
      rw [Real.rpow_def_of_pos hmpos, ← Real.exp_nat_mul]; congr 1; unfold R_cut; ring
    have hlog_bd : Real.log (m : ℝ) ≤ 192 * (m : ℝ) ^ (1 / 192 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hmpos (1 / 192 : ℝ))
      rw [Real.log_rpow hmpos] at h1; linarith
    have hm192 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 192 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hprod_inv : (m : ℝ) ^ (1 / 192 : ℝ) * (m : ℝ) ^ (-(1 / 192 : ℝ)) = 1 := by
      rw [← Real.rpow_add hmpos]; norm_num
    have hbase : (Real.log (m : ℝ) + 9) * (m : ℝ) ^ (-(1 / 192 : ℝ)) ≤ 201 := by
      calc (Real.log (m : ℝ) + 9) * (m : ℝ) ^ (-(1 / 192 : ℝ))
          ≤ (201 * (m : ℝ) ^ (1 / 192 : ℝ)) * (m : ℝ) ^ (-(1 / 192 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (le_of_lt hmpos) _)
        _ = 201 * ((m : ℝ) ^ (1 / 192 : ℝ) * (m : ℝ) ^ (-(1 / 192 : ℝ))) := by ring
        _ = 201 := by rw [hprod_inv, mul_one]
    rw [hexp_eq]
    calc (Real.log (m : ℝ) + 5) * (R_cut m + 9) * ((m : ℝ) ^ (-(1 / 192 : ℝ))) ^ 2
        ≤ (Real.log (m : ℝ) + 9) * (Real.log (m : ℝ) + 9) * ((m : ℝ) ^ (-(1 / 192 : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
            (sq_nonneg _)
      _ = ((Real.log (m : ℝ) + 9) * (m : ℝ) ^ (-(1 / 192 : ℝ))) ^ 2 := by ring
      _ ≤ 201 ^ 2 := pow_le_pow_left₀ (by positivity) hbase 2
  have hwgeom : ((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) * r_h ^ j ≤ 128 := by
    calc ((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) * r_h ^ j
        ≤ ((m : ℝ) / (k : ℝ)) ^ 2 * (2 / (1 - r_h) ^ 2) :=
          mul_le_mul_of_nonneg_left (weighted_geom_sum_le hrh0 hrh1 k) (sq_nonneg _)
      _ ≤ ((m : ℝ) / (k : ℝ)) ^ 2 * (2 / ((m : ℝ) / (8 * (k : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_left₀ (by positivity) h1mrh 2)) (sq_nonneg _)
      _ = 128 := by field_simp [ne_of_gt hkpos, ne_of_gt hmpos]; ring
  calc ((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) *
        unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, F π S (t₀ + j))
      ≤ ((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) *
          ((Real.log (m : ℝ) + 5) * (R_cut m + 9) * Real.exp 1 * Real.exp (-(R_cut m / 2)) * r_h ^ j) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hjterm j hj) (by positivity)) (sq_nonneg _)
    _ = ((Real.log (m : ℝ) + 5) * (R_cut m + 9) * Real.exp (-(R_cut m / 2))) * Real.exp 1 *
          (((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) * r_h ^ j) := by
        have hpull : ∑ j ∈ range k, (2 * (j : ℝ) + 1) *
            ((Real.log (m : ℝ) + 5) * (R_cut m + 9) * Real.exp 1 * Real.exp (-(R_cut m / 2)) * r_h ^ j) =
            ((Real.log (m : ℝ) + 5) * (R_cut m + 9) * Real.exp 1 * Real.exp (-(R_cut m / 2))) *
              ∑ j ∈ range k, (2 * (j : ℝ) + 1) * r_h ^ j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        rw [hpull]; ring
    _ ≤ 201 ^ 2 * Real.exp 1 * 128 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hlog_pow (Real.exp_nonneg _)) hwgeom
          (by positivity) (by positivity)
    _ = 128 * Real.exp 1 * 201 ^ 2 := by ring

private lemma layer_cake_sq {k m N : ℕ} {R : ℝ} (hNk : N ≤ k) (hR : 0 ≤ R) (hk : 1 ≤ k) :
    let t₀ := Nat.floor (R * (k : ℝ) / (m : ℝ))
    (max 0 ((m : ℝ) * (N : ℝ) / (k : ℝ) - R)) ^ 2 ≤
      ((m : ℝ) / (k : ℝ)) ^ 2 *
        ∑ j ∈ range k, (2 * (j : ℝ) + 1) * (if t₀ + j < N then (1 : ℝ) else 0) := by
  intro t₀
  have hsum_odd : ∀ d : ℕ, ∑ j ∈ range d, (2 * (j : ℝ) + 1) = (d : ℝ) ^ 2 := by
    intro d; induction d with
    | zero => simp
    | succ d ih => rw [sum_range_succ, ih]; push_cast; ring
  by_cases hle : N ≤ t₀
  · have hzero : max 0 ((m : ℝ) * (N : ℝ) / (k : ℝ) - R) = 0 := by
      apply max_eq_left
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp; linarith
      · have h1 : (N : ℝ) ≤ R * (k : ℝ) / (m : ℝ) :=
          (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
        have h2 := (le_div_iff₀ (Nat.cast_pos.mpr hmpos)).mp h1
        have h3 : (m : ℝ) * (N : ℝ) / (k : ℝ) ≤ R := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hk)]; linarith
        linarith
    rw [hzero, zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by split_ifs <;> positivity)
  · push Not at hle
    set d := N - t₀
    have hdk : d ≤ k := by omega
    have hsum_eq : ∑ j ∈ range k, (2 * (j : ℝ) + 1) * (if t₀ + j < N then (1 : ℝ) else 0) = (d : ℝ) ^ 2 := by
      calc ∑ j ∈ range k, (2 * (j : ℝ) + 1) * (if t₀ + j < N then (1 : ℝ) else 0)
          = ∑ j ∈ range d, (2 * (j : ℝ) + 1) * (if t₀ + j < N then (1 : ℝ) else 0) := by
            symm
            refine sum_subset (range_mono hdk) fun j hj hnot => ?_
            rw [mem_range] at hj hnot
            have : ¬ t₀ + j < N := by dsimp [d] at hnot; omega
            simp [this]
        _ = ∑ j ∈ range d, (2 * (j : ℝ) + 1) := by
            refine sum_congr rfl fun j hj => ?_
            rw [mem_range] at hj
            have : t₀ + j < N := by dsimp [d] at hj; omega
            simp [this]
        _ = (d : ℝ) ^ 2 := hsum_odd d
    rw [hsum_eq]
    have hdiff_le : (m : ℝ) * (N : ℝ) / (k : ℝ) - R ≤ ((m : ℝ) / (k : ℝ)) * (d : ℝ) := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp; linarith
      · have h1 : R * (k : ℝ) / (m : ℝ) < (t₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (t₀ : ℝ) ≤ R * (k : ℝ) / (m : ℝ) := Nat.floor_le (by positivity)
        have hd_eq : (d : ℝ) = (N : ℝ) - (t₀ : ℝ) := Nat.cast_sub (le_of_lt hle)
        rw [hd_eq]
        have h3 : (m : ℝ) * (t₀ : ℝ) / (k : ℝ) ≤ R := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hk)]
          have := (le_div_iff₀ (Nat.cast_pos.mpr hmpos)).mp h2; linarith
        have h4 : ((m : ℝ) / (k : ℝ)) * ((N : ℝ) - (t₀ : ℝ)) =
            (m : ℝ) * (N : ℝ) / (k : ℝ) - (m : ℝ) * (t₀ : ℝ) / (k : ℝ) := by ring
        linarith
    have hmax_le : max 0 ((m : ℝ) * (N : ℝ) / (k : ℝ) - R) ≤ ((m : ℝ) / (k : ℝ)) * (d : ℝ) :=
      max_le (by positivity) hdiff_le
    calc (max 0 ((m : ℝ) * (N : ℝ) / (k : ℝ) - R)) ^ 2
        ≤ (((m : ℝ) / (k : ℝ)) * (d : ℝ)) ^ 2 := pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
      _ = ((m : ℝ) / (k : ℝ)) ^ 2 * (d : ℝ) ^ 2 := by ring

private lemma bigGapInt_free_backward {k m : ℕ} (hk : 0 < k) (S : Finset (Fin k))
    (hS : S.card = m) (q : Fin m) {r : ℕ} (hr1 : 1 ≤ r) (hrlt : r < bigGapInt S hS q) :
    shiftFin k (k - r) ((S.orderEmbOfFin hS) q) ∉ S := by
  set s := S.orderEmbOfFin hS
  have hrange : ∀ x, x ∈ S ↔ ∃ q' : Fin m, s q' = x := fun x => by
    have := Finset.range_orderEmbOfFin S hS; rw [← Finset.mem_coe, ← this, Set.mem_range]
  intro hmem
  obtain ⟨q', hq'⟩ := (hrange _).mp hmem
  have hrk : r < k := lt_of_lt_of_le hrlt (bigGapInt_le S hS q)
  have hval : (s q').val = ((s q).val + (k - r)) % k := by rw [hq', shiftFin_apply hk]
  unfold bigGapInt at hrlt; dsimp only at hrlt
  split_ifs at hrlt with hq0
  · let q1 : Fin m := ⟨q.val - 1, by omega⟩
    change r < (s q).val - (s q1).val at hrlt
    have hq1_lt : (s q1).val < (s q).val := s.strictMono (show q1.val < q.val by dsimp [q1]; omega)
    have hge : r ≤ (s q).val := by omega
    have hmod : ((s q).val + (k - r)) % k = (s q).val - r := by
      have h1 : (s q).val + (k - r) = k + ((s q).val - r) := by have := (s q).isLt; omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := (s q).isLt; omega)]
    rw [hmod] at hval
    have hgt1 : q1.val < q'.val := by
      by_contra hle; push Not at hle; have := s.monotone hle; change (s q').val ≤ (s q1).val at this
      change (s q).val - (s q1).val > r at hrlt; omega
    have hlt2 : q'.val < q.val := by
      by_contra hge'; push Not at hge'; have := s.monotone hge'; change (s q).val ≤ (s q').val at this
      omega
    have hq1v : q1.val = q.val - 1 := rfl; omega
  · have hq_eq : q = ⟨0, by have := q.isLt; omega⟩ := Fin.ext (by dsimp; omega)
    let qlast : Fin m := ⟨m - 1, by have := q.isLt; omega⟩
    have hle_last : (s q').val ≤ (s qlast).val := s.monotone (Nat.le_sub_one_of_lt q'.isLt)
    have hge_first : (s q).val ≤ (s q').val := s.monotone (by rw [hq_eq]; exact Nat.zero_le _)
    by_cases hle : r ≤ (s q).val
    · have hmod : ((s q).val + (k - r)) % k = (s q).val - r := by
        have h1 : (s q).val + (k - r) = k + ((s q).val - r) := by have := (s q).isLt; omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := (s q).isLt; omega)]
      rw [hmod] at hval; omega
    · have hmod : ((s q).val + (k - r)) % k = (s q).val + (k - r) :=
        Nat.mod_eq_of_lt (by have := (s q).isLt; omega)
      rw [hmod] at hval
      change r < (s q).val + (k - (s qlast).val) at hrlt
      have := (s qlast).isLt; omega

lemma exp_firstPt_tails_le {k m : ℕ} (hm : 256 ≤ m) (hkm : m ^ 5 ≤ k) :
    unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
      if hS : S.card = m then
        ∑ q ∈ Finset.univ.filter (isFirstPt (blockRep π) S hS),
          ((max 0 ((m : ℝ) * (inArc (blockRep π) S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ) - R_cut m)) ^ 2 +
           (max 0 (bVec S hS q - R_cut m)) ^ 2)
      else 0) ≤ 256 * Real.exp 1 * 201 ^ 2 := by
  have hkpos : 0 < k := by have : 1 ≤ m ^ 5 := Nat.one_le_pow 5 m (by omega); omega
  have hmk : m ≤ k := le_trans (le_self_pow₀ (by omega) (by norm_num)) hkm
  have hR_nn : 0 ≤ R_cut m := by
    unfold R_cut
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    exact div_nonneg (Real.log_nonneg this) (by norm_num)
  let t₀ := Nat.floor (R_cut m * (k : ℝ) / (m : ℝ))
  let Fin_cnt : Perm (Fin k) → Finset (Fin k) → ℕ → ℝ := fun π S t =>
    if hS : S.card = m then
      ((Finset.univ.filter (fun q : Fin m =>
        isFirstPt (blockRep π) S hS q ∧ t < inArc (blockRep π) S ((S.orderEmbOfFin hS) q))).card : ℝ)
    else 0
  let Fbig_cnt : Perm (Fin k) → Finset (Fin k) → ℕ → ℝ := fun π S t =>
    if hS : S.card = m then
      ((Finset.univ.filter (fun q : Fin m =>
        isFirstPt (blockRep π) S hS q ∧ t < bigGapInt S hS q)).card : ℝ)
    else 0
  -- Pointwise layer-cake bound
  have hlc : ∀ π S,
      (if hS : S.card = m then
        ∑ q ∈ Finset.univ.filter (isFirstPt (blockRep π) S hS),
          ((max 0 ((m : ℝ) * (inArc (blockRep π) S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ) - R_cut m)) ^ 2 +
           (max 0 (bVec S hS q - R_cut m)) ^ 2)
      else 0) ≤
      ((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) * Fin_cnt π S (t₀ + j) +
      ((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) * Fbig_cnt π S (t₀ + j) := by
    intro π S
    split_ifs with hS
    · rw [sum_add_distrib]
      refine add_le_add ?_ ?_
      · have h1 := sum_le_sum fun q (hq : q ∈ Finset.univ.filter (isFirstPt (blockRep π) S hS)) =>
          layer_cake_sq (k := k) (m := m) (R := R_cut m)
            ((inArc_spec (blockRep π) S (by
              have hr := Finset.range_orderEmbOfFin S hS
              rw [← Finset.mem_coe, ← hr]; exact ⟨q, rfl⟩)).2.1.trans (lenK_le k _ _)) hR_nn hkpos
        refine h1.trans (le_of_eq ?_)
        rw [← mul_sum, sum_comm]; congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_sum]; congr 1
        simp only [Fin_cnt, hS, ↓reduceDIte, sum_boole, filter_filter]; rfl
      · have h1 := sum_le_sum fun q (_ : q ∈ Finset.univ.filter (isFirstPt (blockRep π) S hS)) =>
          layer_cake_sq (k := k) (m := m) (R := R_cut m) (bigGapInt_le S hS q) hR_nn hkpos
        refine h1.trans (le_of_eq ?_)
        rw [← mul_sum, sum_comm]; congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_sum]; congr 1
        simp only [Fbig_cnt, hS, ↓reduceDIte, sum_boole, filter_filter]; rfl
    · simp only [Fin_cnt, Fbig_cnt, hS, ↓reduceDIte, mul_zero, sum_const_zero, add_zero, le_rfl]
  -- Helper: block start L_C for each cycle C of blockRep π
  have hFin_bd : ∀ (π : Perm (Fin k)) (t : ℕ),
      (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, Fin_cnt π S t ≤
        ∑ C ∈ cyclesOf (blockRep π), ∑ u ∈ range C.card,
          ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * ((max u t : ℕ) : ℝ) / (k : ℝ)) := by
    intro π t
    set τ := blockRep π
    have hbc := blockRep_isBlockCyclic π
    let L_of : Finset (Fin k) → ℕ := fun C =>
      if hC : C ∈ cyclesOf τ then Classical.choose (hbc C hC) else 0
    have hL_spec : ∀ C (hC : C ∈ cyclesOf τ), L_of C + C.card ≤ k ∧
        (∀ x : Fin k, x ∈ C ↔ L_of C ≤ x.val ∧ x.val < L_of C + C.card) ∧
        (∀ r : ℕ, (hr : r < C.card) →
          τ ⟨L_of C + r, by
            have hL_eq : L_of C = Classical.choose (hbc C hC) := by simp [L_of, hC]
            obtain ⟨h1, _, _⟩ := Classical.choose_spec (hbc C hC); omega⟩ =
            ⟨L_of C + (r + 1) % C.card, by
              have hL_eq : L_of C = Classical.choose (hbc C hC) := by simp [L_of, hC]
              obtain ⟨h1, _, _⟩ := Classical.choose_spec (hbc C hC)
              have := Nat.mod_lt (r + 1) (by omega : 0 < C.card); omega⟩) := fun C hC => by
      simp only [L_of, hC, ↓reduceDIte]
      obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hbc C hC)
      exact ⟨h1, h2, h3⟩
    let ptOf : (C : Finset (Fin k)) → ℕ → Fin k := fun C u =>
      if h : L_of C + u < k then ⟨L_of C + u, h⟩ else ⟨0, hkpos⟩
    let forbidIn : Finset (Fin k) → ℕ → Finset (Fin k) := fun C u =>
      (Icc 1 (max u t)).image (fun r => ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[r] (ptOf C u))
    have hpt_le : ∀ S ∈ subsetsK k m, Fin_cnt π S t ≤
        ∑ C ∈ cyclesOf τ, ∑ u ∈ range C.card,
          if t < C.card ∧ ptOf C u ∈ S ∧ Disjoint S (forbidIn C u) then (1 : ℝ) else 0 := by
      intro S hSk
      have hS : S.card = m := (mem_filter.mp hSk).2
      simp only [Fin_cnt, hS, ↓reduceDIte]
      set s := S.orderEmbOfFin hS
      have hrange : ∀ x, x ∈ S ↔ ∃ q : Fin m, s q = x := fun x => by
        have := Finset.range_orderEmbOfFin S hS; rw [← Finset.mem_coe, ← this, Set.mem_range]
      let dom := Finset.univ.filter (fun q : Fin m => isFirstPt τ S hS q ∧ t < inArc τ S (s q))
      let tgt := ((cyclesOf τ).sigma fun C => range C.card).filter
        (fun p => t < p.1.card ∧ ptOf p.1 p.2 ∈ S ∧ Disjoint S (forbidIn p.1 p.2))
      have hcard_le : dom.card ≤ tgt.card := by
        refine card_le_card_of_injOn (fun q => ⟨orbitOf τ (s q), (s q).val - L_of (orbitOf τ (s q))⟩) ?_ ?_
        · intro q hq
          rcases (mem_filter.mp hq).2 with ⟨hfp, ht_lt⟩
          set C := orbitOf τ (s q)
          have hC : C ∈ cyclesOf τ := mem_image_of_mem _ (mem_univ _)
          obtain ⟨hLk, hCmem, hCstep⟩ := hL_spec C hC
          have hsqC := (hCmem (s q)).mp (self_mem_orbitOf τ (s q))
          set u := (s q).val - L_of C
          have hu_lt : u < C.card := by omega
          have hpt_eq : ptOf C u = s q := by
            simp only [ptOf, show L_of C + u < k by omega, ↓reduceDIte]
            ext; dsimp only; omega
          have hin := inArc_spec τ S ((hrange _).mpr ⟨q, rfl⟩)
          have htC : t < C.card := lt_of_lt_of_le ht_lt (by rw [card_orbitOf]; exact hin.2.1)
          have hback : ∀ d : ℕ, d ≤ u →
              ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[d] (s q) = ⟨L_of C + (u - d), by omega⟩ := by
            intro d hd; induction d with
            | zero => ext; simp; omega
            | succ d ih =>
              rw [Function.iterate_succ_apply', ih (by omega), Perm.inv_def, Equiv.symm_apply_eq]
              have hst := hCstep (u - (d + 1)) (by omega)
              have hm : (u - (d + 1) + 1) % C.card = u - d := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              convert hst.symm using 1
              · ext; dsimp only; rw [hm]
          refine mem_filter.mpr ⟨mem_sigma.mpr ⟨hC, mem_range.mpr hu_lt⟩, htC,
            hpt_eq ▸ (hrange _).mpr ⟨q, rfl⟩, ?_⟩
          rw [Finset.disjoint_right]
          intro z hz hzS
          rcases mem_image.mp hz with ⟨r, hr, rfl⟩
          rw [mem_Icc] at hr; change 1 ≤ r ∧ r ≤ max u t at hr; rw [hpt_eq] at hzS
          by_cases hri : r < inArc τ S (s q)
          · exact hin.2.2.2 r hr.1 hri hzS
          · have hru : r ≤ u := by omega
            rw [hback r hru] at hzS
            obtain ⟨q', hq'⟩ := (hrange _).mp hzS
            have hsc : τ.SameCycle (s q) (s q') :=
              mem_orbitOf.mp ((hCmem (s q')).mpr (by rw [hq']; dsimp only; omega))
            have hle := hfp q' hsc
            have hmono : (s q).val ≤ (s q').val := s.monotone hle
            rw [hq'] at hmono; dsimp only at hmono; omega
        · intro q₁ hq₁ q₂ hq₂ heq
          have hC1 : orbitOf τ (s q₁) ∈ cyclesOf τ := mem_image_of_mem _ (mem_univ _)
          have hC2 : orbitOf τ (s q₂) ∈ cyclesOf τ := mem_image_of_mem _ (mem_univ _)
          have h1 : orbitOf τ (s q₁) = orbitOf τ (s q₂) := congrArg Sigma.fst heq
          have h2 : (s q₁).val - L_of (orbitOf τ (s q₁)) = (s q₂).val - L_of (orbitOf τ (s q₂)) :=
            eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          have hm1 := ((hL_spec _ hC1).2.1 (s q₁)).mp (self_mem_orbitOf τ (s q₁))
          have hm2 := ((hL_spec _ hC2).2.1 (s q₂)).mp (self_mem_orbitOf τ (s q₂))
          rw [h1] at h2 hm1
          exact s.injective (Fin.ext (by omega))
      have htgt_eq : (tgt.card : ℝ) = ∑ C ∈ cyclesOf τ, ∑ u ∈ range C.card,
          if t < C.card ∧ ptOf C u ∈ S ∧ Disjoint S (forbidIn C u) then (1 : ℝ) else 0 := by
        dsimp only [tgt]; rw [← sum_boole, sum_sigma]
      rw [← htgt_eq]; exact_mod_cast hcard_le
    calc (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, Fin_cnt π S t
        ≤ (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, ∑ C ∈ cyclesOf τ, ∑ u ∈ range C.card,
            if t < C.card ∧ ptOf C u ∈ S ∧ Disjoint S (forbidIn C u) then (1 : ℝ) else 0 :=
          mul_le_mul_of_nonneg_left (sum_le_sum hpt_le) (by positivity)
      _ = ∑ C ∈ cyclesOf τ, ∑ u ∈ range C.card,
            (((subsetsK k m).filter (fun S =>
              t < C.card ∧ ptOf C u ∈ S ∧ Disjoint S (forbidIn C u))).card : ℝ) / (k.choose m : ℝ) := by
          rw [sum_comm, mul_sum]; refine sum_congr rfl fun C _ => ?_
          rw [sum_comm, mul_sum]; refine sum_congr rfl fun u _ => ?_
          rw [sum_boole]; ring
      _ ≤ ∑ C ∈ cyclesOf τ, ∑ u ∈ range C.card,
            ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * ((max u t : ℕ) : ℝ) / (k : ℝ)) := by
          refine sum_le_sum fun C hC => sum_le_sum fun u hu => ?_
          by_cases htC : t < C.card
          · rw [mem_range] at hu
            obtain ⟨hLk, hCmem, _⟩ := hL_spec C hC
            have hpt_in : ptOf C u ∈ C := (hCmem _).mpr (by
              simp only [ptOf, show L_of C + u < k by omega, ↓reduceDIte]; omega)
            have hlen : lenK k τ⁻¹ (ptOf C u) = C.card := by
              rw [lenK_inv, ← card_orbitOf]
              rcases mem_image.mp hC with ⟨w, _, rfl⟩
              rw [orbitOf_eq_of_sameCycle (mem_orbitOf.mp hpt_in)]
            have hnot_mem : ptOf C u ∉ forbidIn C u := by
              intro hm'; rcases mem_image.mp hm' with ⟨r, hr, hreq⟩
              rw [mem_Icc] at hr
              have := lenK_minimal k τ⁻¹ (ptOf C u) (by omega) hreq; omega
            have hcard_forb : (forbidIn C u).card = max u t := by
              unfold forbidIn
              rw [card_image_of_injOn, Nat.card_Icc]; omega
              intro a ha b hb hab
              simp only [mem_coe, mem_Icc] at ha hb
              by_contra hne; rcases lt_or_gt_of_ne hne with h | h
              · have hper : ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[b - a] (ptOf C u) = ptOf C u := by
                  apply τ⁻¹.injective.iterate a
                  rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]; exact hab.symm
                have := lenK_minimal k τ⁻¹ (ptOf C u) (by omega) hper; omega
              · have hper : ((τ⁻¹ : Perm (Fin k)) : Fin k → Fin k)^[a - b] (ptOf C u) = ptOf C u := by
                  apply τ⁻¹.injective.iterate b
                  rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]; exact hab
                have := lenK_minimal k τ⁻¹ (ptOf C u) (by omega) hper; omega
            have hflt : (subsetsK k m).filter (fun S => t < C.card ∧ ptOf C u ∈ S ∧ Disjoint S (forbidIn C u)) =
                (subsetsK k m).filter (fun S => ptOf C u ∈ S ∧ Disjoint S (forbidIn C u)) := by
              ext S; simp [htC]
            rw [hflt]
            have hp := prob_subset_mem_disjoint (by omega) hmk (ptOf C u) (forbidIn C u) hnot_mem
            rwa [hcard_forb] at hp
          · have hempty : (subsetsK k m).filter (fun S =>
                t < C.card ∧ ptOf C u ∈ S ∧ Disjoint S (forbidIn C u)) = ∅ := by
              ext S; simp [htC]
            rw [hempty, card_empty, Nat.cast_zero, zero_div]; positivity
  have hFbig_bd : ∀ (π : Perm (Fin k)) (t : ℕ),
      (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, Fbig_cnt π S t ≤
        ∑ C ∈ cyclesOf (blockRep π), ∑ u ∈ range C.card,
          ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * ((max u t : ℕ) : ℝ) / (k : ℝ)) := by
    intro π t
    by_cases htk : t < k
    · set τ := blockRep π
      have hbc := blockRep_isBlockCyclic π
      let L_of : Finset (Fin k) → ℕ := fun C =>
        if hC : C ∈ cyclesOf τ then Classical.choose (hbc C hC) else 0
      have hL_spec : ∀ C (hC : C ∈ cyclesOf τ), L_of C + C.card ≤ k ∧
          (∀ x : Fin k, x ∈ C ↔ L_of C ≤ x.val ∧ x.val < L_of C + C.card) := fun C hC => by
        simp only [L_of, hC, ↓reduceDIte]
        obtain ⟨h1, h2, _⟩ := Classical.choose_spec (hbc C hC)
        exact ⟨h1, h2⟩
      let ptOf : (C : Finset (Fin k)) → ℕ → Fin k := fun C u =>
        if h : L_of C + u < k then ⟨L_of C + u, h⟩ else ⟨0, hkpos⟩
      let forbidBig : Finset (Fin k) → ℕ → Finset (Fin k) := fun C u =>
        (Icc 1 (max u t)).image (fun r => shiftFin k (k - r) (ptOf C u))
      have hpt_le : ∀ S ∈ subsetsK k m, Fbig_cnt π S t ≤
          ∑ C ∈ cyclesOf τ, ∑ u ∈ range C.card,
            if ptOf C u ∈ S ∧ Disjoint S (forbidBig C u) then (1 : ℝ) else 0 := by
        intro S hSk
        have hS : S.card = m := (mem_filter.mp hSk).2
        simp only [Fbig_cnt, hS, ↓reduceDIte]
        set s := S.orderEmbOfFin hS
        have hrange : ∀ x, x ∈ S ↔ ∃ q : Fin m, s q = x := fun x => by
          have := Finset.range_orderEmbOfFin S hS; rw [← Finset.mem_coe, ← this, Set.mem_range]
        let dom := Finset.univ.filter (fun q : Fin m => isFirstPt τ S hS q ∧ t < bigGapInt S hS q)
        let tgt := ((cyclesOf τ).sigma fun C => range C.card).filter
          (fun p => ptOf p.1 p.2 ∈ S ∧ Disjoint S (forbidBig p.1 p.2))
        have hcard_le : dom.card ≤ tgt.card := by
          refine card_le_card_of_injOn (fun q => ⟨orbitOf τ (s q), (s q).val - L_of (orbitOf τ (s q))⟩) ?_ ?_
          · intro q hq
            rcases (mem_filter.mp hq).2 with ⟨hfp, ht_lt⟩
            set C := orbitOf τ (s q)
            have hC : C ∈ cyclesOf τ := mem_image_of_mem _ (mem_univ _)
            obtain ⟨hLk, hCmem⟩ := hL_spec C hC
            have hsqC := (hCmem (s q)).mp (self_mem_orbitOf τ (s q))
            set u := (s q).val - L_of C
            have hu_lt : u < C.card := by omega
            have hpt_eq : ptOf C u = s q := by
              simp only [ptOf, show L_of C + u < k by omega, ↓reduceDIte]
              ext; dsimp only; omega
            refine mem_filter.mpr ⟨mem_sigma.mpr ⟨hC, mem_range.mpr hu_lt⟩,
              hpt_eq ▸ (hrange _).mpr ⟨q, rfl⟩, ?_⟩
            rw [Finset.disjoint_right]
            intro z hz hzS
            rcases mem_image.mp hz with ⟨r, hr, rfl⟩
            rw [mem_Icc] at hr; change 1 ≤ r ∧ r ≤ max u t at hr; rw [hpt_eq] at hzS
            by_cases hrt : r ≤ t
            · exact bigGapInt_free_backward hkpos S hS q hr.1 (lt_of_le_of_lt hrt ht_lt) hzS
            · have hru : r ≤ u := by omega
              have hval : (shiftFin k (k - r) (s q)).val = L_of C + (u - r) := by
                rw [shiftFin_apply hkpos]
                have h1 : (s q).val + (k - r) = k + (L_of C + (u - r)) := by omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              obtain ⟨q', hq'⟩ := (hrange _).mp hzS
              have hsc : τ.SameCycle (s q) (s q') :=
                mem_orbitOf.mp ((hCmem (s q')).mpr (by rw [hq', hval]; omega))
              have hmono : (s q).val ≤ (s q').val := s.monotone (hfp q' hsc)
              rw [hq', hval] at hmono; omega
          · intro q₁ _ q₂ _ heq
            have hC1 : orbitOf τ (s q₁) ∈ cyclesOf τ := mem_image_of_mem _ (mem_univ _)
            have hC2 : orbitOf τ (s q₂) ∈ cyclesOf τ := mem_image_of_mem _ (mem_univ _)
            have h1 : orbitOf τ (s q₁) = orbitOf τ (s q₂) := congrArg Sigma.fst heq
            have h2 : (s q₁).val - L_of (orbitOf τ (s q₁)) = (s q₂).val - L_of (orbitOf τ (s q₂)) :=
              eq_of_heq (Sigma.mk.inj_iff.mp heq).2
            have hm1 := ((hL_spec _ hC1).2 (s q₁)).mp (self_mem_orbitOf τ (s q₁))
            have hm2 := ((hL_spec _ hC2).2 (s q₂)).mp (self_mem_orbitOf τ (s q₂))
            rw [h1] at h2 hm1
            exact s.injective (Fin.ext (by omega))
        have htgt_eq : (tgt.card : ℝ) = ∑ C ∈ cyclesOf τ, ∑ u ∈ range C.card,
            if ptOf C u ∈ S ∧ Disjoint S (forbidBig C u) then (1 : ℝ) else 0 := by
          dsimp only [tgt]; rw [← sum_boole, sum_sigma]
        rw [← htgt_eq]; exact_mod_cast hcard_le
      calc (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, Fbig_cnt π S t
          ≤ (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, ∑ C ∈ cyclesOf τ, ∑ u ∈ range C.card,
              if ptOf C u ∈ S ∧ Disjoint S (forbidBig C u) then (1 : ℝ) else 0 :=
            mul_le_mul_of_nonneg_left (sum_le_sum hpt_le) (by positivity)
        _ = ∑ C ∈ cyclesOf τ, ∑ u ∈ range C.card,
              (((subsetsK k m).filter (fun S =>
                ptOf C u ∈ S ∧ Disjoint S (forbidBig C u))).card : ℝ) / (k.choose m : ℝ) := by
            rw [sum_comm, mul_sum]; refine sum_congr rfl fun C _ => ?_
            rw [sum_comm, mul_sum]; refine sum_congr rfl fun u _ => ?_
            rw [sum_boole]; ring
        _ ≤ ∑ C ∈ cyclesOf τ, ∑ u ∈ range C.card,
              ((m : ℝ) / (k : ℝ)) * Real.exp (-((m - 1 : ℕ) : ℝ) * ((max u t : ℕ) : ℝ) / (k : ℝ)) := by
            refine sum_le_sum fun C hC => sum_le_sum fun u hu => ?_
            rw [mem_range] at hu
            obtain ⟨hLk, _⟩ := hL_spec C hC
            have hmax_lt : max u t < k := by omega
            have hnot_mem : ptOf C u ∉ forbidBig C u := by
              intro hm'; rcases mem_image.mp hm' with ⟨r, hr, hreq⟩
              rw [mem_Icc] at hr
              have hv := congrArg Fin.val hreq
              rw [shiftFin_apply hkpos] at hv
              have hlt_x := (ptOf C u).isLt
              by_cases hle : r ≤ (ptOf C u).val
              · have h1 : (ptOf C u).val + (k - r) = k + ((ptOf C u).val - r) := by omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
            have hcard_forb : (forbidBig C u).card = max u t := by
              unfold forbidBig
              rw [card_image_of_injOn, Nat.card_Icc]; omega
              intro a ha b hb hab
              simp only [mem_coe, mem_Icc] at ha hb
              have hsh : shiftFin k (k - a) (ptOf C u) = shiftFin k (k - b) (ptOf C u) := hab
              have hv := congrArg Fin.val hsh
              rw [shiftFin_apply hkpos, shiftFin_apply hkpos] at hv
              have h1 := congrArg (fun z => (z + (k - (ptOf C u).val)) % k) hv
              have hsimp : ∀ r : ℕ, 1 ≤ r → r < k →
                  (((ptOf C u).val + (k - r)) % k + (k - (ptOf C u).val)) % k = k - r := fun r hr1 hrk => by
                rw [Nat.mod_add_mod]
                have heq : (ptOf C u).val + (k - r) + (k - (ptOf C u).val) = k + (k - r) := by
                  have := (ptOf C u).isLt; omega
                rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hsimp a ha.1 (by omega), hsimp b hb.1 (by omega)] at h1
              omega
            have hp := prob_subset_mem_disjoint (by omega) hmk (ptOf C u) (forbidBig C u) hnot_mem
            rwa [hcard_forb] at hp
    · have hz : ∀ S ∈ subsetsK k m, Fbig_cnt π S t = 0 := fun S hSk => by
        have hS : S.card = m := (mem_filter.mp hSk).2
        simp only [Fbig_cnt, hS, ↓reduceDIte]
        have hempty : Finset.univ.filter (fun q : Fin m =>
            isFirstPt (blockRep π) S hS q ∧ t < bigGapInt S hS q) = ∅ := by
          ext q; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨_, hlt⟩; have := bigGapInt_le S hS q; omega
        rw [hempty]; simp
      rw [sum_eq_zero hz, mul_zero]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hcomb : unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
      if hS : S.card = m then
        ∑ q ∈ Finset.univ.filter (isFirstPt (blockRep π) S hS),
          ((max 0 ((m : ℝ) * (inArc (blockRep π) S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ) - R_cut m)) ^ 2 +
           (max 0 (bVec S hS q - R_cut m)) ^ 2)
      else 0) ≤
      unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
        ((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) * Fin_cnt π S (t₀ + j)) +
      unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
        ((m : ℝ) / (k : ℝ)) ^ 2 * ∑ j ∈ range k, (2 * (j : ℝ) + 1) * Fbig_cnt π S (t₀ + j)) := by
    rw [← unifK_add]
    exact unifK_mono fun π => by
      rw [← mul_add, ← sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => hlc π S) (by positivity)
  have h1 := exp_firstPt_sum_tail_le hm hkm Fin_cnt hFin_bd
  have h2 := exp_firstPt_sum_tail_le hm hkm Fbig_cnt hFbig_bd
  linarith

lemma prob_hitCycles_gt_le :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ (k m : ℕ), 256 ≤ m → m ^ 5 ≤ k →
        unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
          if (m : ℝ) ^ (1 / 16 : ℝ) < ((hitCycles (blockRep π) S).card : ℝ) then (1 : ℝ) else 0) ≤
          C_M / (m : ℝ) ^ 4 := by
  let c1 : ℝ := 160
  let c2 : ℝ := c1 ^ (4 : ℕ)
  let c3 : ℝ := c2 ^ (4 : ℕ)
  let C0 : ℝ := c3 ^ (5 : ℕ)
  have hc1_pos : 0 < c1 := by norm_num [c1]
  have hc2_pos : 0 < c2 := pow_pos hc1_pos 4
  have hc3_pos : 0 < c3 := pow_pos hc2_pos 4
  have hC0_pos : 0 < C0 := pow_pos hc3_pos 5
  refine ⟨2 * C0, by linarith, ?_⟩
  intro k m hm hkm
  have hm_r : (256 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hmk : m ≤ k := le_trans (le_self_pow₀ (by omega) (by norm_num)) hkm
  have hE2 : unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
      (2 : ℝ) ^ (hitCycles (blockRep π) S).card) = (m : ℝ) + 1 := by
    have hinv : ∀ π : Perm (Fin k),
        ∑ S ∈ subsetsK k m, (2 : ℝ) ^ (hitCycles (blockRep π) S).card =
        ∑ S ∈ subsetsK k m, (2 : ℝ) ^ (hitCycles π S).card := by
      intro π
      set φ := Classical.choose (exists_conj_isBlockCyclic π)
      refine sum_bij (fun S _ => S.image φ)
        (fun S hS => mem_filter.mpr ⟨mem_univ _, by
          rw [card_image_of_injective _ φ.injective]; exact (mem_filter.mp hS).2⟩)
        (fun _ _ _ _ h => image_injective φ.injective h)
        (fun T hT => ⟨T.image (⇑φ⁻¹), mem_filter.mpr ⟨mem_univ _, by
          rw [card_image_of_injective _ φ⁻¹.injective]; exact (mem_filter.mp hT).2⟩, by
          ext x; simp only [mem_image]; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [Perm.inv_def] using hz,
            fun hx => ⟨φ⁻¹ x, ⟨x, hx, rfl⟩, by simp [Perm.inv_def]⟩⟩⟩)
        (fun S _ => by rw [card_hitCycles_blockRep π S])
    simp_rw [hinv]
    rw [unifK_smul, unifK_sum]
    have hterm : ∀ S ∈ subsetsK k m, unifK k (fun π => (2 : ℝ) ^ (hitCycles π S).card) = (m : ℝ) + 1 :=
      fun S hS => by rw [exp_two_pow_hitCycles, (mem_filter.mp hS).2]
    rw [sum_congr rfl hterm, sum_const, card_subsetsK, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hmk))), one_mul]
  have hmarkov : ∀ (π : Perm (Fin k)) (S : Finset (Fin k)),
      (if (m : ℝ) ^ (1 / 16 : ℝ) < ((hitCycles (blockRep π) S).card : ℝ)
      then (1 : ℝ) else 0) ≤
      Real.exp (-(1 / 2 : ℝ) * (m : ℝ) ^ (1 / 16 : ℝ)) * (2 : ℝ) ^ (hitCycles (blockRep π) S).card := by
    intro π S
    split_ifs with hgt
    · have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2pow : Real.exp ((1 / 2 : ℝ) * (m : ℝ) ^ (1 / 16 : ℝ)) ≤
          (2 : ℝ) ^ (hitCycles (blockRep π) S).card := by
        rw [show (2 : ℝ) ^ (hitCycles (blockRep π) S).card =
            Real.exp (((hitCycles (blockRep π) S).card : ℝ) * Real.log 2) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
        apply Real.exp_le_exp.mpr
        have : (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 16 : ℝ) ≤ (1 / 2 : ℝ) * ((hitCycles (blockRep π) S).card : ℝ) := by
          linarith
        have : (1 / 2 : ℝ) * ((hitCycles (blockRep π) S).card : ℝ) ≤
            ((hitCycles (blockRep π) S).card : ℝ) * Real.log 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (hitCycles (blockRep π) S).card]
        linarith
      calc (1 : ℝ) = Real.exp (-(1 / 2 : ℝ) * (m : ℝ) ^ (1 / 16 : ℝ)) *
            Real.exp ((1 / 2 : ℝ) * (m : ℝ) ^ (1 / 16 : ℝ)) := by
            rw [← Real.exp_add]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h2pow (Real.exp_nonneg _)
    · positivity
  have h1 : unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
        if (m : ℝ) ^ (1 / 16 : ℝ) < ((hitCycles (blockRep π) S).card : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (-(1 / 2 : ℝ) * (m : ℝ) ^ (1 / 16 : ℝ)) * ((m : ℝ) + 1) := by
    rw [← hE2, ← unifK_smul]
    exact unifK_mono fun π => by
      rw [mul_left_comm (Real.exp _)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_sum]
      exact sum_le_sum fun S _ => hmarkov π S
  refine h1.trans ?_
  set y : ℝ := (m : ℝ) ^ (1 / 16 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hmpos _
  have hs1 : y / c1 ≤ Real.exp (y / c1) := by linarith [Real.add_one_le_exp (y / c1)]
  have hs2 : y ^ (4 : ℕ) / c2 ≤ Real.exp (y / 40) := by
    have hpow := pow_le_pow_left₀ (div_nonneg (le_of_lt hy_pos) (le_of_lt hc1_pos)) hs1 4
    rw [div_pow, ← Real.exp_nat_mul] at hpow
    have harg : ((4 : ℕ) : ℝ) * (y / c1) = y / 40 := by dsimp [c1]; ring
    rwa [harg] at hpow
  have hy16 : (y ^ (4 : ℕ)) ^ (4 : ℕ) = (m : ℝ) := by
    dsimp [y]
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hmpos)]
    norm_num
  have hs3 : (m : ℝ) / c3 ≤ Real.exp (y / 10) := by
    have hpow := pow_le_pow_left₀ (div_nonneg (pow_nonneg (le_of_lt hy_pos) 4) (le_of_lt hc2_pos)) hs2 4
    rw [div_pow, hy16, ← Real.exp_nat_mul] at hpow
    have harg : ((4 : ℕ) : ℝ) * (y / 40) = y / 10 := by ring
    rwa [harg] at hpow
  have hs4 : (m : ℝ) ^ (5 : ℕ) / C0 ≤ Real.exp ((1 / 2 : ℝ) * y) := by
    have hpow := pow_le_pow_left₀ (div_nonneg (le_of_lt hmpos) (le_of_lt hc3_pos)) hs3 5
    rw [div_pow, ← Real.exp_nat_mul] at hpow
    have harg : ((5 : ℕ) : ℝ) * (y / 10) = (1 / 2 : ℝ) * y := by ring
    rwa [harg] at hpow
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * y) ≤ C0 / (m : ℝ) ^ (5 : ℕ) := by
    rw [show -(1 / 2 : ℝ) * y = -((1 / 2 : ℝ) * y) by ring,
      Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hmpos 5)]
    have hmul := (div_le_iff₀ hC0_pos).mp hs4
    linarith
  calc Real.exp (-(1 / 2 : ℝ) * y) * ((m : ℝ) + 1)
      ≤ (C0 / (m : ℝ) ^ (5 : ℕ)) * (2 * (m : ℝ)) :=
        mul_le_mul hexp_le (by linarith) (by positivity) (by positivity)
    _ = (2 * C0) / (m : ℝ) ^ (4 : ℕ) := by field_simp [ne_of_gt hmpos]

/-! ## Section 5: `H_m` `L^2` Bound, Spectral Projection, Shell Sum, and `covK_upper_bound` -/


end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeTails
