import Mathlib
import Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
import Conjectures.EdgePublic.TothIntermediateArcExclusion.TreeSparsity
import Conjectures.EdgePublic.TothIntermediateArcExclusion.LatticeNash
import Conjectures.EdgePublic.TothIntermediateArcExclusion.LatticeNashFlows
import Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposureBase
import Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposure
import Conjectures.EdgePublic.TothIntermediateArcExclusion.PhysTrajBwd
import Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVariancePrep
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseGeometry
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDetours
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseCapacity
import Conjectures.EdgePublic.TothIntermediateArcExclusion.DetourFlowEnergy
import Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrapBase
import Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
import Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceAssign
import Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceAvg
import Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5

namespace Conjectures.EdgePublic.TothIntermediateArcExclusion.PointwiseHitPrep

open Finset
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.LatticeNashFlows
open Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposureBase
open Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposure
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PhysTrajBwd
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVariancePrep
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseGeometry
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDetours
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseCapacity
open Conjectures.EdgePublic.TothIntermediateArcExclusion.DetourFlowEnergy
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceAssign
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceAvg
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5

/-!
# Pointwise Hitting-Weight Bound (Q5 Pointwise, Section 15.4)

Pure Mathlib (finite sums + `TorusModel.avg_le_of_eventually_discAvg_le`):
Proves that for `d ≥ 3`, `β ≥ β₀_Q5 d`, `l + 3 ≥ L₀_Q5 d β`, `q ∈ [B_boot * k_boot / V, 1/4]`,
and any two vertices `i, x : X d l`:
  `avg d l β (fun σ => hitWeightTo σ {x} (1 - q) i) ≤ C_pt d β * ((log (2 + R_fine))^(A_pt d) / (1 + R_fine) + (q * V)^(-1/2))`
where `R_fine = torusDist d (l + 3) i x` and `A_pt d = 1 / γ_7 d + 1 / ξ_8 d + 1`.
-/

section ElementaryPointwiseBounds

private lemma zmodDist_eq_min_sub_pt {m : ℕ} [NeZero m] (a₁ a₂ : ZMod m) (hle : a₁.val ≤ a₂.val) :
    zmodDist m (a₂ - a₁) = min (a₂.val - a₁.val) (m - (a₂.val - a₁.val)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt2 := ZMod.val_lt a₂
  have hsub : ((a₂.val - a₁.val : ℕ) : ZMod m) = a₂ - a₁ := by
    rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hv1 : (a₂ - a₁).val = a₂.val - a₁.val := by rw [← hsub, ZMod.val_natCast_of_lt (by omega)]
  unfold zmodDist
  by_cases heq : a₁.val = a₂.val
  · have : a₂ - a₁ = 0 := by rw [ZMod.val_injective m heq, sub_self]
    simp [this, heq]
  · have hneg : ((m - (a₂.val - a₁.val) : ℕ) : ZMod m) = -(a₂ - a₁) :=
      eq_neg_of_add_eq_zero_left (by rw [← hsub, ← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self])
    rw [hv1, ← hneg, ZMod.val_natCast_of_lt (by omega)]

private lemma fine_zmodDist_le_coarse {L b : ℕ} [NeZero L] (hb : 1 ≤ b) (hL : b ≤ L)
    (a₁ a₂ : ZMod L) :
    zmodDist L (a₁ - a₂) ≤ (zmodDist (L / b) (coarseCoord L b a₁ - coarseCoord L b a₂) + 3) * b := by
  have hm : 1 ≤ L / b := Nat.div_pos hL hb
  haveI : NeZero (L / b) := ⟨by omega⟩
  have hL_lt : L < (L / b + 1) * b := by
    have := Nat.lt_div_mul_add (a := L) (b := b) hb
    have heq : (L / b + 1) * b = L / b * b + b := by ring
    omega
  have hord : ∀ u v : ZMod L, u.val ≤ v.val →
      zmodDist L (v - u) ≤ (zmodDist (L / b) (coarseCoord L b v - coarseCoord L b u) + 3) * b := by
    intro u v huv
    have hu_b := coarseCoordNat_bounds hb hL (ZMod.val_lt u)
    have hv_b := coarseCoordNat_bounds hb hL (ZMod.val_lt v)
    have hcu : (coarseCoord L b u).val = coarseCoordNat L b u.val := coarseCoord_val hb hL u
    have hcv : (coarseCoord L b v).val = coarseCoordNat L b v.val := coarseCoord_val hb hL v
    have hc_le : (coarseCoord L b u).val ≤ (coarseCoord L b v).val := by
      rw [hcu, hcv]; unfold coarseCoordNat
      exact min_le_min (Nat.div_le_div_right huv) le_rfl
    rw [zmodDist_eq_min_sub_pt u v huv, zmodDist_eq_min_sub_pt (coarseCoord L b u) (coarseCoord L b v) hc_le]
    rw [hcu, hcv]
    set ku := coarseCoordNat L b u.val
    set kv := coarseCoordNat L b v.val
    have hku_le : ku ≤ kv := by rw [← hcu, ← hcv]; exact hc_le
    have hkv_lt : kv < L / b := by rw [← hcv]; exact ZMod.val_lt _
    have h1 : v.val - u.val ≤ (kv - ku + 3) * b := by
      have h1a : (kv + 2) * b = kv * b + 2 * b := by ring
      have h1b : (kv - ku + 3) * b = (kv - ku) * b + 3 * b := by ring
      have h1c : ku * b + (kv - ku) * b = kv * b := by rw [← Nat.add_mul, Nat.add_sub_of_le hku_le]
      omega
    have h2 : L - (v.val - u.val) ≤ (L / b - (kv - ku) + 3) * b := by
      have h2a : (L / b + 1) * b = (L / b) * b + b := by ring
      have h2b : (ku + 2) * b = ku * b + 2 * b := by ring
      have h2c : (L / b - (kv - ku) + 3) * b = (L / b - (kv - ku)) * b + 3 * b := by ring
      have h2d : (L / b - (kv - ku)) * b + (kv - ku) * b = (L / b) * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2e : ku * b + (kv - ku) * b = kv * b := by rw [← Nat.add_mul, Nat.add_sub_of_le hku_le]
      omega
    rcases le_total (kv - ku) (L / b - (kv - ku)) with hmin | hmin
    · rw [min_eq_left hmin]; exact (min_le_left _ _).trans h1
    · rw [min_eq_right hmin]; exact (min_le_right _ _).trans h2
  rcases le_total a₁.val a₂.val with hle | hle
  · rw [← zmodDist_neg, neg_sub]
    have hc : zmodDist (L / b) (coarseCoord L b a₁ - coarseCoord L b a₂) =
        zmodDist (L / b) (coarseCoord L b a₂ - coarseCoord L b a₁) := by
      rw [← zmodDist_neg, neg_sub]
    rw [hc]; exact hord a₁ a₂ hle
  · exact hord a₂ a₁ hle

theorem fine_dist_le_coarse_dist {d l b : ℕ} (hb : 1 ≤ b) (hL : b ≤ l + 3) (i x : X d l) :
    torusDist d (l + 3) i x ≤
      (torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x) + 3) * b := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have hm : 1 ≤ (l + 3) / b := Nat.div_pos hL hb
  haveI : NeZero ((l + 3) / b) := ⟨by omega⟩
  unfold torusDist
  rw [Finset.sup_le_iff]; intro j _
  have h1 := fine_zmodDist_le_coarse hb hL (i j) (x j)
  have h2 : zmodDist ((l + 3) / b) (blockOf d l b i j - blockOf d l b x j) ≤
      univ.sup (fun k => zmodDist ((l + 3) / b) (blockOf d l b i k - blockOf d l b x k)) :=
    le_sup (f := fun k => zmodDist ((l + 3) / b) (blockOf d l b i k - blockOf d l b x k)) (mem_univ j)
  exact h1.trans (Nat.mul_le_mul_right b (Nat.add_le_add_right h2 3))

lemma discrete_ivt_dist {a : ℕ → ℕ} {n r : ℕ}
    (h0 : a 0 = 0) (hn : r ≤ a n) (hstep : ∀ k < n, a (k + 1) ≤ a k + 1) :
    ∃ k ≤ n, a k = r := by
  induction n generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    exact ⟨0, le_rfl, by rw [h0, hr0]⟩
  | succ n' ih =>
    by_cases hle : r ≤ a n'
    · obtain ⟨k, hkn, hka⟩ := ih hle (fun k hk => hstep k (by omega))
      exact ⟨k, by omega, hka⟩
    · have hst := hstep n' (Nat.lt_succ_self n')
      have heq : a (n' + 1) = r := by omega
      exact ⟨n' + 1, le_rfl, heq⟩

lemma harmonic_sum_le_log (K : ℕ) :
    ∑ r ∈ Finset.Icc 1 K, ((1 : ℝ) + (r : ℝ))⁻¹ ≤ Real.log (1 + (K : ℝ)) := by
  induction K with
  | zero => simp
  | succ K' ih =>
    have hIcc : Finset.Icc 1 (K' + 1) = insert (K' + 1) (Finset.Icc 1 K') := by
      ext r; simp only [mem_Icc, mem_insert]; omega
    have hnot : K' + 1 ∉ Finset.Icc 1 K' := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : ((1 : ℝ) + ((K' + 1 : ℕ) : ℝ))⁻¹ ≤
        Real.log (1 + ((K' + 1 : ℕ) : ℝ)) - Real.log (1 + (K' : ℝ)) := by
      have ha : (0 : ℝ) < 1 + (K' : ℝ) := by positivity
      have hb : (0 : ℝ) < 1 + ((K' + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div ha.ne' hb.ne'] at hlog
      have hdiff : (1 + (K' : ℝ)) / (1 + ((K' + 1 : ℕ) : ℝ)) - 1 =
          -((1 : ℝ) + ((K' + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast; field_simp [hb.ne']; ring
      rw [hdiff] at hlog
      linarith
    linarith

/-- Energy of `multiSourceTorusFlow d m S` when `S` is radially 1-separated (`O(k * log (1 + K))`)! -/
theorem multiSourceTorusFlow_l2_radially_separated {d m K : ℕ} (hd : 3 ≤ d) [NeZero m]
    (I : Finset ℕ) (hI : I ⊆ range (K + 1)) (f : ℕ → TPt d m)
    (hsep : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (if a ≤ b then b - a else a - b) ≤ torusDist d m (f a) (f b)) :
    ∑ e : TPt d m × Fin d, (multiSourceTorusFlow d m (I.image f) e) ^ 2 ≤
      (C_tflow d) ^ 2 * (d : ℝ) * C_conv d * ((I.image f).card : ℝ) *
        (1 + 2 * Real.log (1 + (K : ℝ))) := by
  set S := I.image f
  have hinj : Set.InjOn f (I : Set ℕ) := by
    intro a ha b hb hfab
    by_contra hne
    have hdist := hsep a ha b hb hne
    rw [hfab, torusDist_self] at hdist
    split_ifs at hdist <;> omega
  have hcardS : S.card = I.card := card_image_of_injOn hinj
  have hpoint : ∀ e : TPt d m × Fin d, (multiSourceTorusFlow d m S e) ^ 2 ≤
      (C_tflow d) ^ 2 * ∑ u ∈ S, ∑ w ∈ S,
        (1 + (torusDist d m e.1 u : ℝ)) ^ (1 - (d : ℝ)) *
        (1 + (torusDist d m e.1 w : ℝ)) ^ (1 - (d : ℝ)) := by
    intro e
    have habs : |multiSourceTorusFlow d m S e| ≤
        C_tflow d * ∑ z ∈ S, (1 + (torusDist d m e.1 z : ℝ)) ^ (1 - (d : ℝ)) := by
      unfold multiSourceTorusFlow
      calc |∑ z ∈ S, torusUnitFlow d m z e|
          ≤ ∑ z ∈ S, |torusUnitFlow d m z e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z ∈ S, C_tflow d * (1 + (torusDist d m e.1 z : ℝ)) ^ (1 - (d : ℝ)) :=
            Finset.sum_le_sum fun z _ => abs_torusUnitFlow_le hd z e
        _ = _ := (Finset.mul_sum _ _ _).symm
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, mul_pow, sq (∑ z ∈ S, (1 + (torusDist d m e.1 z : ℝ)) ^ (1 - (d : ℝ))), Finset.sum_mul] at hsq
    refine hsq.trans (le_of_eq ?_)
    congr 1; apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]
  have hsum_e : ∑ e : TPt d m × Fin d, (multiSourceTorusFlow d m S e) ^ 2 ≤
      (C_tflow d) ^ 2 * (d : ℝ) * C_conv d *
        ∑ u ∈ S, ∑ w ∈ S, (1 + (torusDist d m u w : ℝ)) ^ (2 - (d : ℝ)) := by
    calc ∑ e : TPt d m × Fin d, (multiSourceTorusFlow d m S e) ^ 2
        ≤ ∑ e : TPt d m × Fin d, (C_tflow d) ^ 2 * ∑ u ∈ S, ∑ w ∈ S,
            (1 + (torusDist d m e.1 u : ℝ)) ^ (1 - (d : ℝ)) *
            (1 + (torusDist d m e.1 w : ℝ)) ^ (1 - (d : ℝ)) := Finset.sum_le_sum fun e _ => hpoint e
      _ = (C_tflow d) ^ 2 * (d : ℝ) * ∑ u ∈ S, ∑ w ∈ S, ∑ v : TPt d m,
            (1 + (torusDist d m v u : ℝ)) ^ (1 - (d : ℝ)) *
            (1 + (torusDist d m v w : ℝ)) ^ (1 - (d : ℝ)) := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type_right]
          simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_assoc ((C_tflow d) ^ 2)]
          congr 2
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          exact Finset.sum_comm
      _ ≤ (C_tflow d) ^ 2 * (d : ℝ) * ∑ u ∈ S, ∑ w ∈ S,
            (C_conv d * (1 + (torusDist d m u w : ℝ)) ^ (2 - (d : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => riesz_conv_torus hd u w
      _ = _ := by
          simp_rw [← Finset.mul_sum]; ring
  -- Bound `∑ u ∈ S, ∑ w ∈ S, (1 + dist u w)^(2 - d)` by `S.card * (1 + 2 * log (1 + K))`!
  have h2d_le : (2 : ℝ) - (d : ℝ) ≤ -1 := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hinner : ∀ a ∈ I, ∑ b ∈ I, (1 + (torusDist d m (f a) (f b) : ℝ)) ^ (2 - (d : ℝ)) ≤
      1 + 2 * Real.log (1 + (K : ℝ)) := by
    intro a ha
    have haK : a ≤ K := Nat.lt_succ_iff.mp (mem_range.mp (hI ha))
    let I_gt := I.filter (fun b => a < b)
    let I_lt := I.filter (fun b => b < a)
    have hsplit : ∑ b ∈ I, (1 + (torusDist d m (f a) (f b) : ℝ)) ^ (2 - (d : ℝ)) =
        1 + (∑ b ∈ I_gt, (1 + (torusDist d m (f a) (f b) : ℝ)) ^ (2 - (d : ℝ))) +
            (∑ b ∈ I_lt, (1 + (torusDist d m (f a) (f b) : ℝ)) ^ (2 - (d : ℝ))) := by
      have hunion : I = insert a (I_gt ∪ I_lt) := by
        ext b; simp only [mem_insert, mem_union, mem_filter, I_gt, I_lt]
        constructor
        · intro hb; rcases lt_trichotomy b a with h | rfl | h
          · exact Or.inr (Or.inr ⟨hb, h⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hb, h⟩)
        · rintro (rfl | ⟨hb, _⟩ | ⟨hb, _⟩) <;> assumption
      have hdisj1 : a ∉ I_gt ∪ I_lt := by simp [I_gt, I_lt]
      have hdisj2 : Disjoint I_gt I_lt := by
        rw [Finset.disjoint_left]; intro b h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      conv_lhs => rw [hunion]
      rw [Finset.sum_insert hdisj1, Finset.sum_union hdisj2, torusDist_self]
      norm_num; ring
    have hgt_le : ∑ b ∈ I_gt, (1 + (torusDist d m (f a) (f b) : ℝ)) ^ (2 - (d : ℝ)) ≤
        Real.log (1 + (K : ℝ)) := by
      calc ∑ b ∈ I_gt, (1 + (torusDist d m (f a) (f b) : ℝ)) ^ (2 - (d : ℝ))
          ≤ ∑ b ∈ I_gt, ((1 : ℝ) + ((b - a : ℕ) : ℝ))⁻¹ := by
            apply Finset.sum_le_sum; intro b hb
            have hbI : b ∈ I := (mem_filter.mp hb).1
            have hab : a < b := (mem_filter.mp hb).2
            have hsep' := hsep a ha b hbI (by omega)
            rw [if_pos (le_of_lt hab)] at hsep'
            have hle1 : 1 + ((b - a : ℕ) : ℝ) ≤ 1 + (torusDist d m (f a) (f b) : ℝ) := by
              have : ((b - a : ℕ) : ℝ) ≤ (torusDist d m (f a) (f b) : ℝ) := by exact_mod_cast hsep'
              linarith
            calc (1 + (torusDist d m (f a) (f b) : ℝ)) ^ (2 - (d : ℝ))
                ≤ (1 + (torusDist d m (f a) (f b) : ℝ)) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) (torusDist d m (f a) (f b))]) h2d_le
              _ = (1 + (torusDist d m (f a) (f b) : ℝ))⁻¹ := Real.rpow_neg_one _
              _ ≤ ((1 : ℝ) + ((b - a : ℕ) : ℝ))⁻¹ := inv_anti₀ (by positivity) hle1
        _ = ∑ r ∈ I_gt.image (fun b => b - a), ((1 : ℝ) + (r : ℝ))⁻¹ := by
            rw [Finset.sum_image]
            intro b₁ hb₁ b₂ hb₂ heq
            dsimp only at heq
            have h1 := (mem_filter.mp hb₁).2; have h2 := (mem_filter.mp hb₂).2; omega
        _ ≤ ∑ r ∈ Finset.Icc 1 K, ((1 : ℝ) + (r : ℝ))⁻¹ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro r hr
              rcases mem_image.mp hr with ⟨b, hb, rfl⟩
              have hbK : b ≤ K := Nat.lt_succ_iff.mp (mem_range.mp (hI (mem_filter.mp hb).1))
              have hab : a < b := (mem_filter.mp hb).2
              exact mem_Icc.mpr ⟨by omega, by omega⟩
            · intro _ _ _; positivity
        _ ≤ Real.log (1 + (K : ℝ)) := harmonic_sum_le_log K
    have hlt_le : ∑ b ∈ I_lt, (1 + (torusDist d m (f a) (f b) : ℝ)) ^ (2 - (d : ℝ)) ≤
        Real.log (1 + (K : ℝ)) := by
      calc ∑ b ∈ I_lt, (1 + (torusDist d m (f a) (f b) : ℝ)) ^ (2 - (d : ℝ))
          ≤ ∑ b ∈ I_lt, ((1 : ℝ) + ((a - b : ℕ) : ℝ))⁻¹ := by
            apply Finset.sum_le_sum; intro b hb
            have hbI : b ∈ I := (mem_filter.mp hb).1
            have hba : b < a := (mem_filter.mp hb).2
            have hsep' := hsep a ha b hbI (by omega)
            rw [if_neg (by omega)] at hsep'
            have hle1 : 1 + ((a - b : ℕ) : ℝ) ≤ 1 + (torusDist d m (f a) (f b) : ℝ) := by
              have : ((a - b : ℕ) : ℝ) ≤ (torusDist d m (f a) (f b) : ℝ) := by exact_mod_cast hsep'
              linarith
            calc (1 + (torusDist d m (f a) (f b) : ℝ)) ^ (2 - (d : ℝ))
                ≤ (1 + (torusDist d m (f a) (f b) : ℝ)) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) (torusDist d m (f a) (f b))]) h2d_le
              _ = (1 + (torusDist d m (f a) (f b) : ℝ))⁻¹ := Real.rpow_neg_one _
              _ ≤ ((1 : ℝ) + ((a - b : ℕ) : ℝ))⁻¹ := inv_anti₀ (by positivity) hle1
        _ = ∑ r ∈ I_lt.image (fun b => a - b), ((1 : ℝ) + (r : ℝ))⁻¹ := by
            rw [Finset.sum_image]
            intro b₁ hb₁ b₂ hb₂ heq
            dsimp only at heq
            have h1 := (mem_filter.mp hb₁).2; have h2 := (mem_filter.mp hb₂).2; omega
        _ ≤ ∑ r ∈ Finset.Icc 1 K, ((1 : ℝ) + (r : ℝ))⁻¹ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro r hr
              rcases mem_image.mp hr with ⟨b, hb, rfl⟩
              have hba : b < a := (mem_filter.mp hb).2
              exact mem_Icc.mpr ⟨by omega, by omega⟩
            · intro _ _ _; positivity
        _ ≤ Real.log (1 + (K : ℝ)) := harmonic_sum_le_log K
    linarith
  have hdouble : ∑ u ∈ S, ∑ w ∈ S, (1 + (torusDist d m u w : ℝ)) ^ (2 - (d : ℝ)) ≤
      (S.card : ℝ) * (1 + 2 * Real.log (1 + (K : ℝ))) := by
    rw [Finset.sum_image hinj]
    calc ∑ a ∈ I, ∑ w ∈ S, (1 + (torusDist d m (f a) w : ℝ)) ^ (2 - (d : ℝ))
        = ∑ a ∈ I, ∑ b ∈ I, (1 + (torusDist d m (f a) (f b) : ℝ)) ^ (2 - (d : ℝ)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_image hinj
      _ ≤ ∑ _a ∈ I, (1 + 2 * Real.log (1 + (K : ℝ))) := Finset.sum_le_sum hinner
      _ = (I.card : ℝ) * (1 + 2 * Real.log (1 + (K : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (S.card : ℝ) * (1 + 2 * Real.log (1 + (K : ℝ))) := by rw [hcardS]
  have hCconv_nn : 0 ≤ C_conv d := by unfold C_conv; positivity
  calc ∑ e : TPt d m × Fin d, (multiSourceTorusFlow d m S e) ^ 2
      ≤ (C_tflow d) ^ 2 * (d : ℝ) * C_conv d *
          ∑ u ∈ S, ∑ w ∈ S, (1 + (torusDist d m u w : ℝ)) ^ (2 - (d : ℝ)) := hsum_e
    _ ≤ (C_tflow d) ^ 2 * (d : ℝ) * C_conv d * ((S.card : ℝ) * (1 + 2 * Real.log (1 + (K : ℝ)))) :=
        mul_le_mul_of_nonneg_left hdouble (by positivity)
    _ = _ := by ring

noncomputable def C_shell_sum (α : ℝ) : ℝ :=
  8 * polyExpConst (Real.log 2 / 2) 1 (Nat.ceil α)

lemma C_shell_sum_pos (α : ℝ) : 0 < C_shell_sum α :=
  mul_pos (by norm_num) (polyExpConst_pos _ _ _)

lemma rpow_shell_geom_sum_le {α : ℝ} (hα : 0 ≤ α) (M : ℕ) :
    ∑ s ∈ range M, (1 + (s : ℝ)) ^ α * (2 : ℝ) ^ (-(s : ℝ)) ≤ C_shell_sum α := by
  let k : ℕ := Nat.ceil α
  have hc_pos : 0 < Real.log 2 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hsqrt2_ge : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (4 / 3 : ℝ) = Real.sqrt ((4 / 3 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_le : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
    rw [inv_le_comm₀ hsqrt2_pos (by norm_num)]; linarith
  have hexp_half : Real.exp (-(Real.log 2 / 2)) = (Real.sqrt 2)⁻¹ := by
    rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hterm : ∀ s : ℕ, (1 + (s : ℝ)) ^ α * (2 : ℝ) ^ (-(s : ℝ)) ≤
      2 * polyExpConst (Real.log 2 / 2) 1 k * (3 / 4 : ℝ) ^ s := by
    intro s
    have h1s_ge1 : (1 : ℝ) ≤ 1 + (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have hpow_le : (1 + (s : ℝ)) ^ α ≤ (1 + (s : ℝ)) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1s_ge1 (Nat.le_ceil α)
    have h2split : (2 : ℝ) ^ (-(s : ℝ)) =
        Real.sqrt 2 * Real.exp (-(Real.log 2 / 2) * (1 + (s : ℝ))) * ((Real.sqrt 2)⁻¹) ^ s := by
      have hexp1 : Real.exp (-(Real.log 2 / 2) * (1 + (s : ℝ))) =
          (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹) ^ s := by
        rw [show -(Real.log 2 / 2) * (1 + (s : ℝ)) = -(Real.log 2 / 2) + (s : ℕ) * (-(Real.log 2 / 2)) by ring,
          Real.exp_add, Real.exp_nat_mul, hexp_half]
      rw [hexp1, ← mul_assoc, mul_inv_cancel₀ hsqrt2_pos.ne', one_mul, ← mul_pow,
        ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
    have hpe := rpow_mul_exp_neg_le hc_pos zero_lt_one (by positivity : (0 : ℝ) ≤ 1 + (s : ℝ)) k
    rw [Real.rpow_one] at hpe
    have hinv_pow : ((Real.sqrt 2)⁻¹) ^ s ≤ (3 / 4 : ℝ) ^ s :=
      pow_le_pow_left₀ (by positivity) hinv_le s
    calc (1 + (s : ℝ)) ^ α * (2 : ℝ) ^ (-(s : ℝ))
        ≤ (1 + (s : ℝ)) ^ k * (2 : ℝ) ^ (-(s : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (by norm_num) _)
      _ = Real.sqrt 2 * ((1 + (s : ℝ)) ^ k * Real.exp (-(Real.log 2 / 2) * (1 + (s : ℝ)))) *
            ((Real.sqrt 2)⁻¹) ^ s := by rw [h2split]; ring
      _ ≤ 2 * polyExpConst (Real.log 2 / 2) 1 k * (3 / 4 : ℝ) ^ s := by
          have h1 : Real.sqrt 2 * ((1 + (s : ℝ)) ^ k * Real.exp (-(Real.log 2 / 2) * (1 + (s : ℝ)))) ≤
              2 * polyExpConst (Real.log 2 / 2) 1 k :=
            mul_le_mul hsqrt2_le hpe (by positivity) (by norm_num)
          exact mul_le_mul h1 hinv_pow (by positivity) (mul_nonneg (by norm_num) (polyExpConst_pos _ _ _).le)
  have hgeom : ∑ s ∈ range M, (3 / 4 : ℝ) ^ s ≤ 4 := by
    rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ M := by positivity
    have hrew : ((3 / 4 : ℝ) ^ M - 1) / (3 / 4 - 1) = 4 - 4 * (3 / 4 : ℝ) ^ M := by ring
    linarith
  calc ∑ s ∈ range M, (1 + (s : ℝ)) ^ α * (2 : ℝ) ^ (-(s : ℝ))
      ≤ ∑ s ∈ range M, (2 * polyExpConst (Real.log 2 / 2) 1 k * (3 / 4 : ℝ) ^ s) :=
        Finset.sum_le_sum fun s _ => hterm s
    _ = 2 * polyExpConst (Real.log 2 / 2) 1 k * ∑ s ∈ range M, (3 / 4 : ℝ) ^ s :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * polyExpConst (Real.log 2 / 2) 1 k * 4 :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg (by norm_num) (polyExpConst_pos _ _ _).le)
    _ = C_shell_sum α := by unfold C_shell_sum; ring

lemma geom_half_sum_le_two (M : ℕ) :
    ∑ s ∈ range M, (2 : ℝ) ^ (-(s : ℝ)) ≤ 2 := by
  have hrew : ∀ s : ℕ, (2 : ℝ) ^ (-(s : ℝ)) = (1 / 2 : ℝ) ^ s := fun s => by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
  simp_rw [hrew]
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
  have heq : ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M := by ring
  linarith

end ElementaryPointwiseBounds

section SuffixHighPotentialMarks

open Classical in
/-- Suffix generalization of `BoxVarianceAssign.highPotential_assignment_Q15_2`:
for `i ∈ expHoles ex 0` with `i ≠ x` and `2 * h < singlePinF i`, there is an exceptional mark set
`E_marks` of size `≤ C_exc d b β / h` and a high-potential path `L` from `(0, i)` to `(last, x)`
whose coarse blocks move by at most 1 per step and EVERY vertex along `L` has a mark in
`S_hi ∪ E_marks` within its coarse radius `rad`! -/
theorem highPotential_path_marks {d l N b : ℕ} [NeZero ((l + 3) / b)] {β q h : ℝ}
    (hd : 3 ≤ d) (hβ : 1 ≤ β) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (hN : 1 ≤ N) (hp_le : β / (N : ℝ) ≤ 1 / 2)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 4) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4)
    (x : X d l) (u : Fin N)
    (G : (SwitchCfg d l N × SoftCfg d l) → Prop)
    (cfg : SwitchCfg d l N × SoftCfg d l)
    (hgood : goodGeom d l N b Prod.fst (uDirty hN u)
      (fun c => expBlocked (extractExposure d l N {x} c.1 c.2) (u.val * K_edge d l)) G cfg)
    (hforced : numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N)
    (hdir : holeDirichlet (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)
      (fun y => min (singlePinV x (extractExposure d l N {x} cfg.1 cfg.2)
        (extractExposure_valid d l N {x} cfg.1 cfg.2) (β / (N : ℝ)) q (u.val * K_edge d l) y) h) ≤
      20 * h / β)
    {i : X d l} (hi : i ∈ expHoles (extractExposure d l N {x} cfg.1 cfg.2) 0) (hix : i ≠ x)
    (hfi : 2 * h < singlePinF x (extractExposure d l N {x} cfg.1 cfg.2)
      (extractExposure_valid d l N {x} cfg.1 cfg.2) (β / (N : ℝ)) q ⟨i, hi⟩) :
    let m := (l + 3) / b
    let p := β / (N : ℝ)
    let B_fn := fun c : SwitchCfg d l N × SoftCfg d l =>
      expBlocked (extractExposure d l N {x} c.1 c.2) (u.val * K_edge d l)
    let rad := radiusR d l N b Prod.fst (uDirty hN u) B_fn G cfg
    let W' := coarseExt d l N b (by omega) Prod.fst (uDirty hN u) B_fn G (scaledTruncV x p q h u) cfg
    let S_hi : Finset (TPt d m) := univ.filter (fun z : TPt d m => (h / 10) / 4 ≤ W' z)
    ∃ E_marks : Finset (TPt d m),
      (E_marks.card : ℝ) ≤ C_exc d b β / h ∧
      ∃ L : List (Fin (M_steps d l N + 1) × X d l),
        ∃ hLlen : 0 < L.length,
          (L[0]'hLlen).2 = i ∧
          (L[L.length - 1]'(by omega)).2 = x ∧
          (∀ (k : ℕ) (hk : k + 1 < L.length),
            torusDist d m (blockOf d l b (L[k]'(by omega)).2) (blockOf d l b (L[k + 1]'hk).2) ≤ 1) ∧
          (∀ (k : ℕ) (hk : k < L.length),
            ∃ z_m ∈ S_hi ∪ E_marks,
              torusDist d m (blockOf d l b (L[k]'hk).2) z_m ≤ rad (blockOf d l b (L[k]'hk).2)) := by
  intro m p B_fn rad W' S_hi
  set ex := extractExposure d l N {x} cfg.1 cfg.2
  set hval := extractExposure_valid d l N {x} cfg.1 cfg.2
  have hb1 : 1 ≤ b := by unfold LatticeNash.M_star at hbM; omega
  have hLb : b ≤ l + 3 := by omega
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le hb1).mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp0 : 0 < p := div_pos (by linarith) hNpos
  have hNp : (N : ℝ) * p = β := mul_div_cancel₀ β hNpos.ne'
  set B_u : Finset (X d l) := B_fn cfg
  set D : Finset (TPt d m) := dirtySet d l N b cfg.1 (uDirty hN u) B_u
  set U : Finset (TPt d m) := U_thick d m D
  set w_u : X d l → ℝ := fun y => min (singlePinV x ex hval p q (u.val * K_edge d l) y) h
  have hrad_eq : ∀ z : TPt d m, rad z = coarseRadius d m D z := fun z => by
    dsimp only [rad, radiusR]; rw [if_pos hgood]
  let excLines : Finset (H0 ex) := univ.filter (fun z0 : H0 ex =>
    z0.1 = x ∨ (gFinal ex hval z0).1 = x ∨
    (singlePinV x ex hval p q (u.val * K_edge d l) (forcedLinePos ex z0 (u.val * K_edge d l)) < (2 * h) / 4 ∧
     ∃ s ≤ M_steps d l N, 2 * h ≤ singlePinV x ex hval p q s (cyclicLinePos ex hval u z0 s)))
  let S_exc : Finset (TPt d m) :=
    excLines.image (fun z0 => blockOf d l b (forcedLinePos ex z0 (u.val * K_edge d l)))
  let S_osc : Finset (TPt d m) :=
    univ.filter (fun z : TPt d m =>
      ¬ isDirtyType1 d l b B_u z ∧ h ^ 2 / 16 ≤ C_blk d b * fineHoleDirichletLocal d l b z B_u w_u)
  let E_marks : Finset (TPt d m) := insert (blockOf d l b x) (S_exc ∪ S_osc)
  have hcard_exc : (S_exc.card : ℝ) ≤ 256 * (d : ℝ) * β / h + 2 := by
    have h1 := card_exceptionalLines_le x ex hval hp0.le hp_le hq0 hq1 (by linarith : 0 < 2 * h)
      (by linarith : 2 * h ≤ 1 / 2) hforced u
    have h2 : (S_exc.card : ℝ) ≤ (excLines.card : ℝ) := by exact_mod_cast card_image_le
    have h3 : 512 * (d : ℝ) * ((N : ℝ) * p) / (2 * h) + 2 = 256 * (d : ℝ) * β / h + 2 := by
      rw [hNp]; ring
    linarith
  have hcard_osc : (S_osc.card : ℝ) ≤ 320 * (5 : ℝ) ^ d * C_blk d b / (β * h) := by
    have hsum_loc := sum_fineHoleDirichletLocal_le hd hbM hL B_u w_u
    have hdir_fine : CoarseDetours.fineHoleDirichlet d l B_u w_u ≤ 20 * h / β := by
      rw [← holeDirichlet_eq_fineHoleDirichlet]; exact hdir
    have hCpos : 0 < C_blk d b := C_blk_pos (by omega) b
    have hmarkov : (S_osc.card : ℝ) * (h ^ 2 / 16) ≤ C_blk d b * ((5 : ℝ) ^ d * (20 * h / β)) := by
      calc (S_osc.card : ℝ) * (h ^ 2 / 16)
          = ∑ _z ∈ S_osc, (h ^ 2 / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ S_osc, C_blk d b * fineHoleDirichletLocal d l b z B_u w_u :=
            Finset.sum_le_sum fun z hz => (mem_filter.mp hz).2.2
        _ = C_blk d b * ∑ z ∈ S_osc, fineHoleDirichletLocal d l b z B_u w_u := (Finset.mul_sum _ _ _).symm
        _ ≤ C_blk d b * ∑ z : TPt d m, fineHoleDirichletLocal d l b z B_u w_u := by
            apply mul_le_mul_of_nonneg_left _ hCpos.le
            exact Finset.sum_le_univ_sum_of_nonneg fun z => by
              unfold fineHoleDirichletLocal
              exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        _ ≤ C_blk d b * ((5 : ℝ) ^ d * CoarseDetours.fineHoleDirichlet d l B_u w_u) :=
            mul_le_mul_of_nonneg_left hsum_loc hCpos.le
        _ ≤ C_blk d b * ((5 : ℝ) ^ d * (20 * h / β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdir_fine (by positivity)) hCpos.le
    rw [le_div_iff₀ (by positivity : 0 < β * h)]
    have hβpos : 0 < β := by linarith
    have hsimp : C_blk d b * ((5 : ℝ) ^ d * (20 * h / β)) * (16 * β) =
        320 * (5 : ℝ) ^ d * C_blk d b * h := by
      field_simp [hβpos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_right hmarkov (by positivity : (0 : ℝ) ≤ 16 * β)
    rw [hsimp] at hmul
    have hL_eq : (S_osc.card : ℝ) * (h ^ 2 / 16) * (16 * β) = ((S_osc.card : ℝ) * (β * h)) * h := by ring
    rw [hL_eq] at hmul
    exact le_of_mul_le_mul_right hmul hh0
  have hE_card : (E_marks.card : ℝ) ≤ C_exc d b β / h := by
    have hnat : E_marks.card ≤ 1 + S_exc.card + S_osc.card := by
      have h1 : E_marks.card ≤ (S_exc ∪ S_osc).card + 1 := card_insert_le _ _
      have h2 : (S_exc ∪ S_osc).card ≤ S_exc.card + S_osc.card := card_union_le _ _
      omega
    have hcast : (E_marks.card : ℝ) ≤ 1 + (S_exc.card : ℝ) + (S_osc.card : ℝ) := by exact_mod_cast hnat
    have h3_le : (3 : ℝ) ≤ 3 / h := by rw [le_div_iff₀ hh0]; linarith
    have hdiv_eq : 320 * (5 : ℝ) ^ d * C_blk d b / (β * h) = (320 * (5 : ℝ) ^ d * C_blk d b / β) / h := by
      rw [div_div]
    unfold C_exc
    rw [add_div, add_div, ← hdiv_eq]
    linarith
  have hreach := exists_highPotential_path x ex hval hp0.le (by linarith) hq0 (by linarith)
    (by linarith : 0 < 2 * h) hi hix hfi
  obtain ⟨L, hLhead, hLlast, hLall, hLstep⟩ := highReach_to_list hreach
  have hLlen : 0 < L.length := by cases L with | nil => simp at hLhead | cons _ _ => simp
  have hL0 : L[0]'hLlen = (0, i) := by
    cases L with | nil => simp at hLhead | cons a as => simpa using hLhead
  have hLend : L[L.length - 1]'(by omega) = (Fin.last (M_steps d l N), x) := by
    have hgl : L.getLast? = L[L.length - 1]? := List.getLast?_eq_getElem?
    rw [hLlast, List.getElem?_eq_getElem (by omega)] at hgl
    exact Option.some.inj hgl.symm
  have hstep_blk : ∀ k (hk : k + 1 < L.length),
      torusDist d m (blockOf d l b (L[k]'(by omega)).2) (blockOf d l b (L[k + 1]'hk).2) ≤ 1 := by
    intro k hk
    have hst := hLstep k hk
    have hadj_or_eq : (L[k + 1]'hk).2 = (L[k]'(by omega)).2 ∨
        ∃ j : Fin d, (L[k + 1]'hk).2 = (L[k]'(by omega)).2 + eVecT d (l + 3) j ∨
                     (L[k]'(by omega)).2 = (L[k + 1]'hk).2 + eVecT d (l + 3) j := by
      have hedg : ∀ mf : Fin (M_steps d l N),
          ∃ j : Fin d, (stepEdges d l N mf).2 = (stepEdges d l N mf).1 + eVecT d (l + 3) j := by
        intro mf
        let e := edgeEnum d l ((revProdEquiv N (K_edge d l)).symm mf).2
        refine ⟨e.2, ?_⟩
        funext r; simp [stepEdges, edgePair, eVecT, e]
      rcases hst.2.2 with ⟨hm, _, ⟨_, hfor⟩ | ⟨_, heq | ⟨ha, hb⟩ | ⟨ha, hb⟩⟩⟩ | ⟨_, _, _, heq⟩
      · cases hr : ex.revealed ⟨(L[k]'(by omega)).1.val, hm⟩ with
        | none => left; simp [forcedStep, hr] at hfor; exact hfor
        | some flag =>
          cases flag with
          | false => left; simp [forcedStep, hr] at hfor; exact hfor
          | true =>
            simp only [forcedStep, hr] at hfor
            set mf : Fin (M_steps d l N) := ⟨(L[k]'(by omega)).1.val, hm⟩
            by_cases h1 : (L[k]'(by omega)).2 = (stepEdges d l N mf).1
            · rw [h1, Equiv.swap_apply_left] at hfor
              obtain ⟨j, hj⟩ := hedg mf
              right; exact ⟨j, Or.inl (by rw [hfor, h1, hj])⟩
            · by_cases h2 : (L[k]'(by omega)).2 = (stepEdges d l N mf).2
              · rw [h2, Equiv.swap_apply_right] at hfor
                obtain ⟨j, hj⟩ := hedg mf
                right; exact ⟨j, Or.inr (by rw [hfor, h2, hj])⟩
              · left; rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hfor; exact hfor
      · left; exact heq
      · obtain ⟨j, hj⟩ := hedg ⟨(L[k]'(by omega)).1.val, hm⟩
        right; exact ⟨j, Or.inl (by rw [hb, ha, hj])⟩
      · obtain ⟨j, hj⟩ := hedg ⟨(L[k]'(by omega)).1.val, hm⟩
        right; exact ⟨j, Or.inr (by rw [ha, hb, hj])⟩
      · left; exact heq
    rcases hadj_or_eq with heq | ⟨j, h1 | h2⟩
    · rw [heq, torusDist_self]; omega
    · rw [h1]; exact blockOf_adj_le_one hb1 hLb _ j
    · rw [h2, torusDist_comm]; exact blockOf_adj_le_one hb1 hLb _ j
  -- Suffix `torusStepRel 1 U` helper from `k_st` to `k_en`:
  have hrel_U_seg : ∀ (k_st len_s : ℕ) (hk : k_st + len_s < L.length),
      (∀ (r : ℕ) (hr : r ≤ len_s), blockOf d l b (L[k_st + r]'(by omega)).2 ∈ U) →
      torusStepRel d m 1 U (blockOf d l b (L[k_st]'(by omega)).2)
        (blockOf d l b (L[k_st + len_s]'hk).2) := by
    intro k_st len_s
    induction len_s with
    | zero => intro hk _; exact Relation.EqvGen.refl _
    | succ s' ih =>
      intro hk hall
      have hprev := ih (by omega) (fun r hr => hall r (by omega))
      exact Relation.EqvGen.trans _ _ _ hprev
        (Relation.EqvGen.rel _ _ ⟨hall s' (by omega), hall (s' + 1) le_rfl,
          by simpa [Nat.add_assoc] using hstep_blk (k_st + s') (by omega)⟩)
  refine ⟨E_marks, hE_card, L, hLlen, by rw [hL0], by rw [hLend], hstep_blk, ?_⟩
  intro k_st hk_st
  set y_st : TPt d m := blockOf d l b (L[k_st]'hk_st).2
  by_cases hexit : ∃ k : ℕ, ∃ hk : k < L.length, k_st ≤ k ∧ blockOf d l b (L[k]'hk).2 ∉ U
  · let k₀ := Nat.find hexit
    obtain ⟨hk₀_lt, hk_le, hk₀_notU⟩ := Nat.find_spec hexit
    have hprev_inU : ∀ r, k_st ≤ r → r < k₀ → ∀ hr : r < L.length, blockOf d l b (L[r]'hr).2 ∈ U := by
      intro r hr1 hr2 hr_lt
      by_contra hnot
      exact Nat.find_min hexit hr2 ⟨hr_lt, hr1, hnot⟩
    let s₀ := L[k₀]'hk₀_lt
    have hs₀_mem : s₀ ∈ L := List.getElem_mem hk₀_lt
    have hs₀_hole : s₀.2 ∈ expHoles ex s₀.1.val := (hLall s₀ hs₀_mem).1
    have hs₀_val : 2 * h ≤ singlePinV x ex hval p q s₀.1.val s₀.2 := (hLall s₀ hs₀_mem).2
    let z_exit : TPt d m := blockOf d l b s₀.2
    have hz_exit_notD : z_exit ∉ D := by
      intro hmemD
      obtain ⟨H, hH, hzH⟩ := mem_coarseMaxFilled_of_mem_D hm200 hmemD
      exact hk₀_notU (mem_U_thick_iff.mpr ⟨H, hH, z_exit, hzH, by rw [torusDist_self]; omega⟩)
    have hz_not2 : ¬ isDirtyType2 d l N b cfg.1 (uDirty hN u) z_exit := fun h2 =>
      hz_exit_notD (mem_dirtySet_iff.mpr (Or.inr h2))
    let base_z : H0 ex := ⟨(cumForced ex s₀.1.val)⁻¹ s₀.2,
      (cumForced_mem_expHoles_iff ex s₀.1.val _).mp (by simpa using hs₀_hole)⟩
    let z_line : H0 ex :=
      if u.val * K_edge d l ≤ s₀.1.val then base_z else (gFinal ex hval)⁻¹ base_z
    have hcyc_eq : cyclicLinePos ex hval u z_line s₀.1.val = s₀.2 := by
      unfold cyclicLinePos
      by_cases hum : u.val * K_edge d l ≤ s₀.1.val <;> simp [z_line, hum, base_z]
    let y_u : X d l := forcedLinePos ex z_line (u.val * K_edge d l)
    let z_m : TPt d m := blockOf d l b y_u
    have hdist_exit := cyclicLinePos_dist_lt_b_of_not_dirtyType2 hb1 hN hLb x cfg.1 cfg.2 u z_line
      s₀.1.val (Nat.lt_succ_iff.mp s₀.1.isLt) (by rw [hcyc_eq]; exact hz_not2)
    dsimp only at hdist_exit
    rw [hcyc_eq] at hdist_exit
    have hz_dist2 : torusDist d m z_exit z_m ≤ 2 := hdist_exit.2
    have hzm_notH : ∀ H ∈ coarseMaxFilled d m D, z_m ∉ H := by
      intro H hH hzmH
      exact hk₀_notU (mem_U_thick_iff.mpr ⟨H, hH, z_m, hzmH, by
        change torusDist d m z_m z_exit ≤ 3; rw [torusDist_comm]; omega⟩)
    have hzm_notD : z_m ∉ D := by
      intro hmemD
      obtain ⟨H, hH, hzH⟩ := mem_coarseMaxFilled_of_mem_D hm200 hmemD
      exact hzm_notH H hH hzH
    have hzm_clean1 : ¬ isDirtyType1 d l b B_u z_m := fun h1 =>
      hzm_notD (mem_dirtySet_iff.mpr (Or.inl h1))
    have hzm_mem : z_m ∈ S_hi ∪ E_marks := by
      by_cases hexc : z_line ∈ excLines
      · exact mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hexc)))
      · have hv_ge : h / 2 ≤ singlePinV x ex hval p q (u.val * K_edge d l) y_u := by
          by_contra hlt; push Not at hlt
          apply hexc
          refine mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨by linarith, s₀.1.val,
            Nat.lt_succ_iff.mp s₀.1.isLt, by rw [hcyc_eq]; exact hs₀_val⟩)⟩
        have hwu_ge : h / 2 ≤ w_u y_u := le_min hv_ge (by linarith)
        have hW_eq : W' z_m = (1 / 10 : ℝ) * w_u (cleanBlockRep d l b B_u z_m) := by
          dsimp only [W', coarseExt]
          rw [if_pos hgood, coarseReroute_eq_self (by omega) D hzm_notH]; rfl
        by_cases hhi : (h / 10) / 4 ≤ W' z_m
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hhi⟩)
        · push Not at hhi
          rw [hW_eq] at hhi
          have hrep := cleanBlockRep_spec hd hbM hL hzm_clean1
          have hyu_hole : y_u ∉ B_u := by
            rw [← mem_expHoles_iff]
            exact (cumForced_mem_expHoles_iff ex (u.val * K_edge d l) z_line.1).mpr z_line.2
          have hdiff := same_block_hole_diff_le hd hbM hL hzm_clean1
            (by simp [fineBlock, z_m]) hrep.1 hyu_hole hrep.2 w_u
          have hsq : h ^ 2 / 16 ≤ (w_u y_u - w_u (cleanBlockRep d l b B_u z_m)) ^ 2 := by nlinarith
          have hosc : z_m ∈ S_osc := mem_filter.mpr ⟨mem_univ _, hzm_clean1, le_trans hsq hdiff⟩
          exact mem_union_right _ (mem_insert_of_mem (mem_union_right _ hosc))
    refine ⟨z_m, hzm_mem, ?_⟩
    rw [hrad_eq]
    by_cases hk_eq : k₀ = k_st
    · have hyst : y_st = z_exit := by dsimp only [y_st, z_exit, s₀]; simp [hk_eq]
      rw [hyst]
      have hr1 : 10 ≤ coarseRadius d m D z_exit := by unfold coarseRadius; dsimp only; omega
      omega
    · have hk_gt : k_st < k₀ := by omega
      have hk1_lt : k₀ - 1 < L.length := by omega
      let z_prev : TPt d m := blockOf d l b (L[k₀ - 1]'hk1_lt).2
      have hzp_U : z_prev ∈ U := hprev_inU (k₀ - 1) (by omega) (by omega) hk1_lt
      have hyst_U : y_st ∈ U := hprev_inU k_st le_rfl hk_gt hk_st
      have hrel : torusStepRel d m 1 U y_st z_prev := by
        have h := hrel_U_seg k_st (k₀ - 1 - k_st) (by omega) (fun r hr => hprev_inU (k_st + r) (by omega) (by omega) (by omega))
        have hidx : k_st + (k₀ - 1 - k_st) = k₀ - 1 := by omega
        simpa [y_st, z_prev, hidx] using h
      have hzp_comp : z_prev ∈ torusStepComp d m 1 U y_st := mem_torusStepComp_iff.mpr ⟨hzp_U, hrel⟩
      have hzp_exit : torusDist d m z_prev z_exit ≤ 1 := by
        have h := hstep_blk (k₀ - 1) (by omega)
        have hadd : k₀ - 1 + 1 = k₀ := by omega
        simpa [z_prev, z_exit, s₀, hadd] using h
      have hzp_zm : torusDist d m z_prev z_m ≤ 3 := by
        have htri := torusDist_triangle d m z_prev z_exit z_m
        omega
      have hyst_zp : torusDist d m y_st z_prev ≤ diamTorus d m (torusStepComp d m 1 U y_st) :=
        torusDist_le_diamTorus (mem_torusStepComp_self hyst_U) hzp_comp
      have hyst_zm : torusDist d m y_st z_m ≤ diamTorus d m (torusStepComp d m 1 U y_st) + 3 := by
        have htri := torusDist_triangle d m y_st z_prev z_m
        omega
      have hrad_st : diamTorus d m (torusStepComp d m 1 U y_st) + 10 ≤ coarseRadius d m D y_st := by
        unfold coarseRadius; dsimp only
        have hmem : y_st ∈ U.filter (fun y => torusDist d m y_st y ≤ 5) :=
          mem_filter.mpr ⟨hyst_U, by rw [torusDist_self]; omega⟩
        have hle := le_sup (f := fun y => diamTorus d m (torusStepComp d m 1 U y)) hmem
        dsimp only [U] at hle ⊢
        omega
      omega
  · push Not at hexit
    refine ⟨blockOf d l b x, mem_union_right _ (mem_insert_self _ _), ?_⟩
    rw [hrad_eq]
    have hyst_U : y_st ∈ U := hexit k_st hk_st le_rfl
    have hbx_U : blockOf d l b x ∈ U := by
      have := hexit (L.length - 1) (by omega) (by omega); rwa [hLend] at this
    have hrel : torusStepRel d m 1 U y_st (blockOf d l b x) := by
      have h := hrel_U_seg k_st (L.length - 1 - k_st) (by omega) (fun r hr => hexit (k_st + r) (by omega) (by omega))
      have hidx : k_st + (L.length - 1 - k_st) = L.length - 1 := by omega
      have hget : L[k_st + (L.length - 1 - k_st)]'(by omega) = (Fin.last (M_steps d l N), x) := by
        simpa [hidx] using hLend
      simpa [y_st, hget] using h
    have hbx_comp : blockOf d l b x ∈ torusStepComp d m 1 U y_st := mem_torusStepComp_iff.mpr ⟨hbx_U, hrel⟩
    have hdist_le : torusDist d m y_st (blockOf d l b x) ≤ diamTorus d m (torusStepComp d m 1 U y_st) :=
      torusDist_le_diamTorus (mem_torusStepComp_self hyst_U) hbx_comp
    have hrad_st : diamTorus d m (torusStepComp d m 1 U y_st) + 10 ≤ coarseRadius d m D y_st := by
      unfold coarseRadius; dsimp only
      have hmem : y_st ∈ U.filter (fun y => torusDist d m y_st y ≤ 5) :=
        mem_filter.mpr ⟨hyst_U, by rw [torusDist_self]; omega⟩
      have hle := le_sup (f := fun y => diamTorus d m (torusStepComp d m 1 U y)) hmem
      dsimp only [U] at hle ⊢
      omega
    omega

end SuffixHighPotentialMarks

section DeterministicContradiction

noncomputable def D_star (d R : ℕ) : ℕ :=
  max 10 (Nat.ceil ((((d : ℝ) + 1) / c_7 d * Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d)))

noncomputable def L_star (d b R : ℕ) : ℝ :=
  max 1 ((((d : ℝ) + 1) / c_8 d b * Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d))

noncomputable def L_shell (d b R s : ℕ) : ℝ :=
  max 1 ((((d : ℝ) + 1) / c_8 d b * Real.log (2 + (2 : ℝ) ^ s * (R : ℝ))) ^ (1 / ξ_8 d))

lemma D_star_ge_10 (d R : ℕ) : 10 ≤ D_star d R := le_max_left _ _
lemma L_star_ge_1 (d b R : ℕ) : 1 ≤ L_star d b R := le_max_left _ _
lemma L_shell_ge_1 (d b R s : ℕ) : 1 ≤ L_shell d b R s := le_max_left _ _

lemma L_shell_le_L_star_mul {d b R s : ℕ} (hd : 3 ≤ d) (hb : 1 ≤ b) :
    L_shell d b R s ≤ L_star d b R * (1 + (s : ℝ)) ^ (1 / ξ_8 d) := by
  have hξ : 0 < ξ_8 d := ξ_8_pos (by omega)
  have h1s : (1 : ℝ) ≤ 1 + (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have h1s_pow : (1 : ℝ) ≤ (1 + (s : ℝ)) ^ (1 / ξ_8 d) := Real.one_le_rpow h1s (by positivity)
  have hc8 : 0 < c_8 d b := c_8_pos (by omega) hb
  have hlog_le : Real.log (2 + (2 : ℝ) ^ s * (R : ℝ)) ≤ (1 + (s : ℝ)) * Real.log (2 + (R : ℝ)) := by
    have h2R : (2 : ℝ) ≤ 2 + (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
    have hpow : (2 : ℝ) ^ s ≤ (2 + (R : ℝ)) ^ s := pow_le_pow_left₀ (by norm_num) h2R s
    have hineq : 2 + (2 : ℝ) ^ s * (R : ℝ) ≤ (2 + (R : ℝ)) ^ (s + 1) := by
      rw [pow_succ']
      have h1 : (2 + (R : ℝ)) * (2 : ℝ) ^ s ≤ (2 + (R : ℝ)) * (2 + (R : ℝ)) ^ s :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      linarith
    have hlg := Real.log_le_log (by positivity) hineq
    rw [Real.log_pow] at hlg
    push_cast at hlg
    linarith
  unfold L_shell
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le (L_star_ge_1 d b R) h1s_pow
  · have harg : ((d : ℝ) + 1) / c_8 d b * Real.log (2 + (2 : ℝ) ^ s * (R : ℝ)) ≤
        (((d : ℝ) + 1) / c_8 d b * Real.log (2 + (R : ℝ))) * (1 + (s : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ ((d : ℝ) + 1) / c_8 d b)
      linarith
    have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R])
    calc (((d : ℝ) + 1) / c_8 d b * Real.log (2 + (2 : ℝ) ^ s * (R : ℝ))) ^ (1 / ξ_8 d)
        ≤ ((((d : ℝ) + 1) / c_8 d b * Real.log (2 + (R : ℝ))) * (1 + (s : ℝ))) ^ (1 / ξ_8 d) :=
          Real.rpow_le_rpow (mul_nonneg (by positivity) (Real.log_nonneg (by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ s * (R : ℝ) := by positivity
            linarith))) harg (by positivity)
      _ = (((d : ℝ) + 1) / c_8 d b * Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d) * (1 + (s : ℝ)) ^ (1 / ξ_8 d) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ L_star d b R * (1 + (s : ℝ)) ^ (1 / ξ_8 d) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

noncomputable def C_near_pt (d : ℕ) : ℝ :=
  (C_tflow d) ^ 2 * (d : ℝ) * C_conv d

noncomputable def C_far_pt (d : ℕ) : ℝ :=
  (C_tflow d) ^ 2 * (d : ℝ) * (9 : ℝ) ^ d * C_shell_sum (1 / ξ_8 d)

lemma C_near_pt_pos {d : ℕ} (hd : 3 ≤ d) : 0 < C_near_pt d := by
  unfold C_near_pt C_conv
  have := C_tflow_pos d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

lemma C_far_pt_pos {d : ℕ} (hd : 3 ≤ d) : 0 < C_far_pt d := by
  unfold C_far_pt
  have := C_tflow_pos d
  have := C_shell_sum_pos (1 / ξ_8 d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Deterministic weighted energy bound for a radially separated source set `S ⊆ Ball(y_i, R)`. -/
lemma weighted_energy_separated_le {d m R K : ℕ} (hd : 3 ≤ d) [NeZero m]
    (hR1 : 1 ≤ R) (hRm : R ≤ m) (y_i : TPt d m)
    (I : Finset ℕ) (hI : I ⊆ range (K + 1)) (f : ℕ → TPt d m)
    (hball : ∀ a ∈ I, torusDist d m y_i (f a) ≤ R)
    (hsep : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (if a ≤ b then b - a else a - b) ≤ torusDist d m (f a) (f b))
    (cL : TPt d m × Fin d → ℝ) (hcL_nn : ∀ e, 0 ≤ cL e)
    (L_lo : ℝ) (hL_lo_nn : 0 ≤ L_lo)
    (hnear : ∀ e ∈ nearEdges d m y_i R, cL e ≤ L_lo)
    (hfar : ∀ s ∈ range (Nat.log 2 m + 1), ∀ e ∈ shellEdges d m y_i R s,
      cL e ≤ L_lo * (1 + (s : ℝ)) ^ (1 / ξ_8 d)) :
    let S := I.image f
    let J := multiSourceTorusFlow d m S
    ∑ e : TPt d m × Fin d, cL e * (J e) ^ 2 ≤
      L_lo * (C_near_pt d * (S.card : ℝ) * (1 + 2 * Real.log (1 + (K : ℝ))) +
              C_far_pt d * (S.card : ℝ) ^ 2 / (R : ℝ)) := by
  intro S J
  have hcover : (univ : Finset (TPt d m × Fin d)) ⊆
      nearEdges d m y_i R ∪ (range (Nat.log 2 m + 1)).biUnion (shellEdges d m y_i R) := by
    intro e _
    set dist_e := torusDist d m e.1 y_i
    by_cases hlt : dist_e < 2 * R
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hlt⟩)
    · push Not at hlt
      apply mem_union_right
      have hdist_le_m : dist_e ≤ m := by
        unfold dist_e torusDist; rw [Finset.sup_le_iff]; intro j _
        exact (min_le_left _ _).trans (ZMod.val_lt _).le
      have hq_pos : 2 ≤ dist_e / R := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hq_le_m : dist_e / R ≤ m := (Nat.div_le_self _ _).trans hdist_le_m
      let s := Nat.log 2 (dist_e / R) - 1
      have hlog_ge1 : 1 ≤ Nat.log 2 (dist_e / R) := Nat.le_log_of_pow_le (by norm_num) (by simpa using hq_pos)
      have hs_lt : s < Nat.log 2 m + 1 := by
        have hmono := Nat.log_mono_right (b := 2) hq_le_m
        omega
      refine mem_biUnion.mpr ⟨s, mem_range.mpr hs_lt, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
      · have hs1 : s + 1 = Nat.log 2 (dist_e / R) := by omega
        rw [hs1]
        have hpow_le : 2 ^ Nat.log 2 (dist_e / R) ≤ dist_e / R := Nat.pow_log_le_self 2 (by omega)
        calc 2 ^ Nat.log 2 (dist_e / R) * R ≤ (dist_e / R) * R := Nat.mul_le_mul_right R hpow_le
          _ ≤ dist_e := Nat.div_mul_le_self dist_e R
      · have hs2 : s + 2 = Nat.log 2 (dist_e / R) + 1 := by omega
        rw [hs2]
        have hpow_gt : dist_e / R < 2 ^ (Nat.log 2 (dist_e / R) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have hdiv := Nat.lt_div_mul_add (a := dist_e) (b := R) (by omega)
        have hle : dist_e / R + 1 ≤ 2 ^ (Nat.log 2 (dist_e / R) + 1) := Nat.succ_le_of_lt hpow_gt
        have hmul := Nat.mul_le_mul_right R hle
        nlinarith
  have hsum_split : ∑ e : TPt d m × Fin d, cL e * (J e) ^ 2 ≤
      (∑ e ∈ nearEdges d m y_i R, cL e * (J e) ^ 2) +
      ∑ s ∈ range (Nat.log 2 m + 1), ∑ e ∈ shellEdges d m y_i R s, cL e * (J e) ^ 2 := by
    have hnn : ∀ e : TPt d m × Fin d, 0 ≤ cL e * (J e) ^ 2 := fun e => mul_nonneg (hcL_nn e) (sq_nonneg _)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcover (fun e _ _ => hnn e)
    have h2 : ∑ e ∈ nearEdges d m y_i R ∪ (range (Nat.log 2 m + 1)).biUnion (shellEdges d m y_i R),
        cL e * (J e) ^ 2 ≤
        (∑ e ∈ nearEdges d m y_i R, cL e * (J e) ^ 2) +
        ∑ e ∈ (range (Nat.log 2 m + 1)).biUnion (shellEdges d m y_i R), cL e * (J e) ^ 2 := by
      have hu := Finset.sum_union_inter (s₁ := nearEdges d m y_i R)
        (s₂ := (range (Nat.log 2 m + 1)).biUnion (shellEdges d m y_i R)) (f := fun e => cL e * (J e) ^ 2)
      linarith [Finset.sum_nonneg (s := nearEdges d m y_i R ∩ (range (Nat.log 2 m + 1)).biUnion (shellEdges d m y_i R))
        (fun e _ => hnn e)]
    have h3 : ∑ e ∈ (range (Nat.log 2 m + 1)).biUnion (shellEdges d m y_i R), cL e * (J e) ^ 2 ≤
        ∑ s ∈ range (Nat.log 2 m + 1), ∑ e ∈ shellEdges d m y_i R s, cL e * (J e) ^ 2 := by
      induction (range (Nat.log 2 m + 1)) using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := shellEdges d m y_i R a)
          (s₂ := t.biUnion (shellEdges d m y_i R)) (f := fun e => cL e * (J e) ^ 2)
        have hnn_int := Finset.sum_nonneg (s := shellEdges d m y_i R a ∩ t.biUnion (shellEdges d m y_i R))
          (fun e _ => hnn e)
        linarith
    linarith
  -- Near part:
  have hnear_bd : ∑ e ∈ nearEdges d m y_i R, cL e * (J e) ^ 2 ≤
      L_lo * (C_near_pt d * (S.card : ℝ) * (1 + 2 * Real.log (1 + (K : ℝ)))) := by
    calc ∑ e ∈ nearEdges d m y_i R, cL e * (J e) ^ 2
        ≤ ∑ e ∈ nearEdges d m y_i R, L_lo * (J e) ^ 2 :=
          Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hnear e he) (sq_nonneg _)
      _ = L_lo * ∑ e ∈ nearEdges d m y_i R, (J e) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ L_lo * ∑ e : TPt d m × Fin d, (J e) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) hL_lo_nn
      _ ≤ L_lo * (C_near_pt d * (S.card : ℝ) * (1 + 2 * Real.log (1 + (K : ℝ)))) := by
          unfold C_near_pt
          exact mul_le_mul_of_nonneg_left (multiSourceTorusFlow_l2_radially_separated hd I hI f hsep) hL_lo_nn
  -- Far part:
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hfar_shell : ∀ s ∈ range (Nat.log 2 m + 1),
      ∑ e ∈ shellEdges d m y_i R s, cL e * (J e) ^ 2 ≤
        L_lo * ((C_tflow d) ^ 2 * (d : ℝ) * (9 : ℝ) ^ d * (S.card : ℝ) ^ 2 / (R : ℝ)) *
          ((1 + (s : ℝ)) ^ (1 / ξ_8 d) * (2 : ℝ) ^ (-(s : ℝ))) := by
    intro s hs
    have hJe_sq : ∀ e ∈ shellEdges d m y_i R s,
        (J e) ^ 2 ≤ (C_tflow d) ^ 2 * (S.card : ℝ) ^ 2 * ((2 : ℝ) ^ s * (R : ℝ)) ^ (2 - 2 * (d : ℝ)) := by
      intro e he
      have he_lo : 2 ^ (s + 1) * R ≤ torusDist d m e.1 y_i := (mem_filter.mp he).2.1
      have habs : |J e| ≤ C_tflow d * (S.card : ℝ) * ((2 : ℝ) ^ s * (R : ℝ)) ^ (1 - (d : ℝ)) := by
        unfold J multiSourceTorusFlow
        calc |∑ z ∈ S, torusUnitFlow d m z e|
            ≤ ∑ z ∈ S, |torusUnitFlow d m z e| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ z ∈ S, C_tflow d * ((2 : ℝ) ^ s * (R : ℝ)) ^ (1 - (d : ℝ)) := by
              apply Finset.sum_le_sum; intro z hz
              rcases mem_image.mp hz with ⟨a, haI, rfl⟩
              have htri := torusDist_triangle d m e.1 (f a) y_i
              have hzy := hball a haI
              rw [torusDist_comm d m (f a) y_i] at htri
              have hdist_ge : 2 ^ s * R ≤ torusDist d m e.1 (f a) := by
                have h2s : 2 ^ (s + 1) * R = 2 * (2 ^ s * R) := by rw [pow_succ]; ring
                have h1 : R ≤ 2 ^ s * R := Nat.le_mul_of_pos_left R (Nat.two_pow_pos s)
                omega
              have hdist_R : (2 : ℝ) ^ s * (R : ℝ) ≤ 1 + (torusDist d m e.1 (f a) : ℝ) := by
                have hcast : ((2 ^ s * R : ℕ) : ℝ) ≤ (torusDist d m e.1 (f a) : ℝ) := by exact_mod_cast hdist_ge
                push_cast at hcast; linarith
              have h1d : (1 : ℝ) - (d : ℝ) ≤ 0 := by
                have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                linarith
              exact (abs_torusUnitFlow_le hd (f a) e).trans
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hdist_R h1d)
                  (C_tflow_pos d).le)
          _ = C_tflow d * (S.card : ℝ) * ((2 : ℝ) ^ s * (R : ℝ)) ^ (1 - (d : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, mul_pow,
        ← Real.rpow_natCast (((2 : ℝ) ^ s * (R : ℝ)) ^ (1 - (d : ℝ))) 2,
        ← Real.rpow_mul (by positivity)] at hsq
      refine hsq.trans (le_of_eq ?_)
      congr 2; push_cast; ring
    have hcard_sh : ((shellEdges d m y_i R s).card : ℝ) ≤ (d : ℝ) * (9 : ℝ) ^ d * ((2 : ℝ) ^ s * (R : ℝ)) ^ d := by
      have hsub : shellEdges d m y_i R s ⊆
          (univ.filter (fun v : TPt d m => torusDist d m v y_i ≤ 2 ^ (s + 2) * R)) ×ˢ (univ : Finset (Fin d)) := by
        intro e he
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, le_of_lt (mem_filter.mp he).2.2⟩, mem_univ _⟩
      have h1 : (shellEdges d m y_i R s).card ≤ (2 * (2 ^ (s + 2) * R) + 1) ^ d * d := by
        calc (shellEdges d m y_i R s).card
            ≤ ((univ.filter (fun v : TPt d m => torusDist d m v y_i ≤ 2 ^ (s + 2) * R)) ×ˢ (univ : Finset (Fin d))).card :=
              card_le_card hsub
          _ = (univ.filter (fun v : TPt d m => torusDist d m v y_i ≤ 2 ^ (s + 2) * R)).card * d := by
              rw [card_product, card_univ, Fintype.card_fin]
          _ ≤ (2 * (2 ^ (s + 2) * R) + 1) ^ d * d := Nat.mul_le_mul_right d (card_torusBall_le d m y_i _)
      have h2 : 2 * (2 ^ (s + 2) * R) + 1 ≤ 9 * (2 ^ s * R) := by
        have h2p : 2 ^ (s + 2) * R = 4 * (2 ^ s * R) := by rw [pow_add]; ring
        have hpos : 1 ≤ 2 ^ s * R := Nat.mul_pos (Nat.two_pow_pos s) hR1
        rw [h2p]; omega
      have h3 : (shellEdges d m y_i R s).card ≤ d * (9 * (2 ^ s * R)) ^ d := by
        calc (shellEdges d m y_i R s).card
            ≤ (2 * (2 ^ (s + 2) * R) + 1) ^ d * d := h1
          _ ≤ (9 * (2 ^ s * R)) ^ d * d := Nat.mul_le_mul_right d (Nat.pow_le_pow_left h2 d)
          _ = d * (9 * (2 ^ s * R)) ^ d := by ring
      have hcast : ((shellEdges d m y_i R s).card : ℝ) ≤ ((d * (9 * (2 ^ s * R)) ^ d : ℕ) : ℝ) := by exact_mod_cast h3
      refine hcast.trans (le_of_eq ?_)
      push_cast; rw [mul_pow]; ring
    have hpow_comb : ((2 : ℝ) ^ s * (R : ℝ)) ^ d * ((2 : ℝ) ^ s * (R : ℝ)) ^ (2 - 2 * (d : ℝ)) ≤
        (2 : ℝ) ^ (-(s : ℝ)) / (R : ℝ) := by
      have hpos : 0 < (2 : ℝ) ^ s * (R : ℝ) := by positivity
      have hge1 : 1 ≤ (2 : ℝ) ^ s * (R : ℝ) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR_ge1
      rw [← Real.rpow_natCast _ d, ← Real.rpow_add hpos,
        show (d : ℝ) + (2 - 2 * (d : ℝ)) = 2 - (d : ℝ) by ring]
      have h2d : (2 : ℝ) - (d : ℝ) ≤ -1 := by
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      calc ((2 : ℝ) ^ s * (R : ℝ)) ^ (2 - (d : ℝ))
          ≤ ((2 : ℝ) ^ s * (R : ℝ)) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 h2d
        _ = ((2 : ℝ) ^ s * (R : ℝ))⁻¹ := Real.rpow_neg_one _
        _ = (2 : ℝ) ^ (-(s : ℝ)) / (R : ℝ) := by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, mul_inv, div_eq_mul_inv]
    calc ∑ e ∈ shellEdges d m y_i R s, cL e * (J e) ^ 2
        ≤ ∑ _e ∈ shellEdges d m y_i R s,
            (L_lo * (1 + (s : ℝ)) ^ (1 / ξ_8 d)) *
              ((C_tflow d) ^ 2 * (S.card : ℝ) ^ 2 * ((2 : ℝ) ^ s * (R : ℝ)) ^ (2 - 2 * (d : ℝ))) :=
          Finset.sum_le_sum fun e he => mul_le_mul (hfar s hs e he) (hJe_sq e he) (sq_nonneg _)
            (mul_nonneg hL_lo_nn (by positivity))
      _ = ((shellEdges d m y_i R s).card : ℝ) *
            ((L_lo * (1 + (s : ℝ)) ^ (1 / ξ_8 d)) *
              ((C_tflow d) ^ 2 * (S.card : ℝ) ^ 2 * ((2 : ℝ) ^ s * (R : ℝ)) ^ (2 - 2 * (d : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d : ℝ) * (9 : ℝ) ^ d * ((2 : ℝ) ^ s * (R : ℝ)) ^ d) *
            ((L_lo * (1 + (s : ℝ)) ^ (1 / ξ_8 d)) *
              ((C_tflow d) ^ 2 * (S.card : ℝ) ^ 2 * ((2 : ℝ) ^ s * (R : ℝ)) ^ (2 - 2 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard_sh (by positivity)
      _ = L_lo * ((C_tflow d) ^ 2 * (d : ℝ) * (9 : ℝ) ^ d * (S.card : ℝ) ^ 2) *
            (1 + (s : ℝ)) ^ (1 / ξ_8 d) *
            (((2 : ℝ) ^ s * (R : ℝ)) ^ d * ((2 : ℝ) ^ s * (R : ℝ)) ^ (2 - 2 * (d : ℝ))) := by ring
      _ ≤ L_lo * ((C_tflow d) ^ 2 * (d : ℝ) * (9 : ℝ) ^ d * (S.card : ℝ) ^ 2) *
            (1 + (s : ℝ)) ^ (1 / ξ_8 d) * ((2 : ℝ) ^ (-(s : ℝ)) / (R : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_comb (by positivity)
      _ = _ := by ring
  have hfar_bd : ∑ s ∈ range (Nat.log 2 m + 1), ∑ e ∈ shellEdges d m y_i R s, cL e * (J e) ^ 2 ≤
      L_lo * (C_far_pt d * (S.card : ℝ) ^ 2 / (R : ℝ)) := by
    calc _ ≤ ∑ s ∈ range (Nat.log 2 m + 1),
            L_lo * ((C_tflow d) ^ 2 * (d : ℝ) * (9 : ℝ) ^ d * (S.card : ℝ) ^ 2 / (R : ℝ)) *
              ((1 + (s : ℝ)) ^ (1 / ξ_8 d) * (2 : ℝ) ^ (-(s : ℝ))) :=
          Finset.sum_le_sum hfar_shell
      _ = L_lo * ((C_tflow d) ^ 2 * (d : ℝ) * (9 : ℝ) ^ d * (S.card : ℝ) ^ 2 / (R : ℝ)) *
            ∑ s ∈ range (Nat.log 2 m + 1), (1 + (s : ℝ)) ^ (1 / ξ_8 d) * (2 : ℝ) ^ (-(s : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ L_lo * ((C_tflow d) ^ 2 * (d : ℝ) * (9 : ℝ) ^ d * (S.card : ℝ) ^ 2 / (R : ℝ)) *
            C_shell_sum (1 / ξ_8 d) :=
          mul_le_mul_of_nonneg_left (rpow_shell_geom_sum_le (by have := ξ_8_pos (d := d) (by omega); positivity) _)
            (by positivity)
      _ = L_lo * (C_far_pt d * (S.card : ℝ) ^ 2 / (R : ℝ)) := by unfold C_far_pt; ring
  linarith

/-- Critical threshold `h_crit` above which `G_pt(u)` and `2 * h < singlePinVal i` are contradictory! -/
noncomputable def h_crit_pt (d b R : ℕ) (β : ℝ) : ℝ :=
  let D := D_star d R
  let L := L_star d b R
  max ((2560 / β) * L * (96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) / (R : ℝ))
      (64 * C_exc d b β * (D : ℝ) / (R : ℝ))

lemma h_crit_pt_pos {d b R : ℕ} {β : ℝ} (hd : 3 ≤ d) (hβ : 1 ≤ β) (hR : 1 ≤ R) :
    0 < h_crit_pt d b R β := by
  unfold h_crit_pt
  have h1 := C_exc_pos (d := d) (b := b) (by omega) (by linarith)
  have hD : (0 : ℝ) < (D_star d R : ℝ) := Nat.cast_pos.mpr (by have := D_star_ge_10 d R; omega)
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

open Classical in
/-- Abstract extraction of radially separated high-potential marks along a coarse unit-step path. -/
private lemma exists_separated_high_marks {d m R D : ℕ} [NeZero m]
    (hD10 : 10 ≤ D) (hR_ge : 32 * D ≤ R) (y_i y_x : TPt d m) (hR_eq : torusDist d m y_i y_x = R)
    (S_hi E_marks : Finset (TPt d m))
    (hE_le : (E_marks.card : ℝ) ≤ (R : ℝ) / (32 * (D : ℝ)))
    (L : List (TPt d m)) (hLlen : 0 < L.length) (hL0 : L[0]'hLlen = y_i)
    (hLend : L[L.length - 1]'(by omega) = y_x)
    (hstep_blk : ∀ (k : ℕ) (hk : k + 1 < L.length), torusDist d m (L[k]'(by omega)) (L[k + 1]'hk) ≤ 1)
    (hmark : ∀ (k : ℕ) (hk : k < L.length), torusDist d m y_i (L[k]'hk) ≤ 2 * R →
      ∃ z_m ∈ S_hi ∪ E_marks, torusDist d m (L[k]'hk) z_m ≤ D) :
    let k_tot := R / (8 * D)
    ∃ (I : Finset ℕ) (f : ℕ → TPt d m),
      I ⊆ range (k_tot + 1) ∧
      I.image f ⊆ S_hi ∧
      (∀ a ∈ I, torusDist d m y_i (f a) ≤ R) ∧
      (∀ a ∈ I, ∀ b ∈ I, a ≠ b → (if a ≤ b then b - a else a - b) ≤ torusDist d m (f a) (f b)) ∧
      (R : ℝ) / (32 * (D : ℝ)) ≤ ((I.image f).card : ℝ) := by
  intro k_tot
  have hR1 : 1 ≤ R := by omega
  have hk_tot_ge : 4 ≤ k_tot := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hk_tot_R : (R : ℝ) / (16 * (D : ℝ)) ≤ (k_tot : ℝ) := by
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ (by positivity)]
    have hlt := Nat.lt_div_mul_add (a := R) (b := 8 * D) (by omega)
    change R < k_tot * (8 * D) + 8 * D at hlt
    have h1 : R ≤ k_tot * (16 * D) := by
      have : k_tot * (8 * D) + 8 * D ≤ k_tot * (16 * D) := by nlinarith
      omega
    have h1R : (R : ℝ) ≤ ((k_tot * (16 * D) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1R; linarith
  let distL : ℕ → ℕ := fun k => if hk : k < L.length then torusDist d m y_i (L[k]'hk) else R
  have hdL0 : distL 0 = 0 := by simp [distL, hLlen, hL0, torusDist_self]
  have hdLend : distL (L.length - 1) = R := by
    have hlt : L.length - 1 < L.length := by omega
    simp [distL, hlt, hLend, hR_eq]
  have hdLstep : ∀ k < L.length - 1, distL (k + 1) ≤ distL k + 1 := by
    intro k hk
    have hk1 : k < L.length := by omega
    have hk2 : k + 1 < L.length := by omega
    simp only [distL, dif_pos hk1, dif_pos hk2]
    have htri := torusDist_triangle d m y_i (L[k]'hk1) (L[k + 1]'hk2)
    have hst := hstep_blk k hk2
    omega
  have hex_j : ∀ j : ℕ, 1 ≤ j → j ≤ k_tot →
      ∃ z_m ∈ S_hi ∪ E_marks,
        4 * j * D - D ≤ torusDist d m y_i z_m ∧ torusDist d m y_i z_m ≤ 4 * j * D + D := by
    intro j hj1 hjk
    have htarget_le : 4 * j * D ≤ R := by
      have hmul : k_tot * (8 * D) ≤ R := Nat.div_mul_le_self R (8 * D)
      nlinarith
    obtain ⟨idx, hidx_le, hidx_eq⟩ := discrete_ivt_dist (a := distL) (n := L.length - 1)
      (r := 4 * j * D) hdL0 (by rw [hdLend]; exact htarget_le) hdLstep
    have hidx_lt : idx < L.length := by omega
    have hdist_eq : torusDist d m y_i (L[idx]'hidx_lt) = 4 * j * D := by
      simpa [distL, dif_pos hidx_lt] using hidx_eq
    obtain ⟨z_m, hzm_mem, hzm_d⟩ := hmark idx hidx_lt (by rw [hdist_eq]; omega)
    have htri1 := torusDist_triangle d m y_i (L[idx]'hidx_lt) z_m
    have htri2 := torusDist_triangle d m y_i z_m (L[idx]'hidx_lt)
    rw [torusDist_comm d m z_m] at htri2
    refine ⟨z_m, hzm_mem, by omega, by omega⟩
  let f : ℕ → TPt d m := fun j =>
    if hj : 1 ≤ j ∧ j ≤ k_tot then Classical.choose (hex_j j hj.1 hj.2) else y_i
  have hf_spec : ∀ j ∈ Finset.Ico 1 (k_tot + 1),
      f j ∈ S_hi ∪ E_marks ∧
      4 * j * D - D ≤ torusDist d m y_i (f j) ∧ torusDist d m y_i (f j) ≤ 4 * j * D + D := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjk : j ≤ k_tot := Nat.lt_succ_iff.mp (mem_Ico.mp hj).2
    simpa [f, dif_pos (And.intro hj1 hjk)] using Classical.choose_spec (hex_j j hj1 hjk)
  have hf_sep : ∀ a ∈ Finset.Ico 1 (k_tot + 1), ∀ b ∈ Finset.Ico 1 (k_tot + 1), a ≠ b →
      (if a ≤ b then b - a else a - b) ≤ torusDist d m (f a) (f b) := by
    intro a ha b hb hab
    have hsa := (hf_spec a ha).2
    have hsb := (hf_spec b hb).2
    have ha1 : 1 ≤ a := (mem_Ico.mp ha).1
    have hb1 : 1 ≤ b := (mem_Ico.mp hb).1
    have htri1 := torusDist_triangle d m y_i (f a) (f b)
    have htri2 := torusDist_triangle d m y_i (f b) (f a)
    rw [torusDist_comm d m (f b) (f a)] at htri2
    split_ifs with hle
    · have hba : 1 ≤ b - a := by omega
      have hgap : (4 * a * D + D) + (b - a) + D ≤ 4 * b * D := by
        have h1 : 4 * (b - a) * D = 4 * b * D - 4 * a * D := by
          have : 4 * a * D + 4 * (b - a) * D = 4 * b * D := by
            calc 4 * a * D + 4 * (b - a) * D = 4 * (a + (b - a)) * D := by ring
              _ = 4 * b * D := by rw [Nat.add_sub_of_le hle]
          omega
        have h2 : (b - a) + 2 * D ≤ 4 * (b - a) * D := by nlinarith
        have h3 : 4 * a * D ≤ 4 * b * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 hle)
        omega
      have hD_le_4b : D ≤ 4 * b * D := by nlinarith
      omega
    · have hab' : 1 ≤ a - b := by omega
      have hba_le : b ≤ a := by omega
      have hgap : (4 * b * D + D) + (a - b) + D ≤ 4 * a * D := by
        have h1 : 4 * (a - b) * D = 4 * a * D - 4 * b * D := by
          have : 4 * b * D + 4 * (a - b) * D = 4 * a * D := by
            calc 4 * b * D + 4 * (a - b) * D = 4 * (b + (a - b)) * D := by ring
              _ = 4 * a * D := by rw [Nat.add_sub_of_le hba_le]
          omega
        have h2 : (a - b) + 2 * D ≤ 4 * (a - b) * D := by nlinarith
        have h3 : 4 * b * D ≤ 4 * a * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 hba_le)
        omega
      have hD_le_4a : D ≤ 4 * a * D := by nlinarith
      omega
  have hf_inj : Set.InjOn f (Finset.Ico 1 (k_tot + 1) : Set ℕ) := by
    intro a ha b hb hfab
    by_contra hne
    have hsep' := hf_sep a ha b hb hne
    rw [hfab, torusDist_self] at hsep'
    split_ifs at hsep' <;> omega
  let I := (Finset.Ico 1 (k_tot + 1)).filter (fun j => f j ∉ E_marks)
  let S := I.image f
  have hI_sub : I ⊆ range (k_tot + 1) := fun j hj => mem_range.mpr (mem_Ico.mp (mem_filter.mp hj).1).2
  have hS_sub_Shi : S ⊆ S_hi := by
    intro z hz
    rcases mem_image.mp hz with ⟨j, hjI, rfl⟩
    rcases mem_union.mp (hf_spec j (mem_filter.mp hjI).1).1 with h1 | h2
    · exact h1
    · exact absurd h2 (mem_filter.mp hjI).2
  have hS_ball : ∀ a ∈ I, torusDist d m y_i (f a) ≤ R := by
    intro a haI
    have ha := (mem_filter.mp haI).1
    have hle := (hf_spec a ha).2.2
    have ha_le : a ≤ k_tot := Nat.lt_succ_iff.mp (mem_Ico.mp ha).2
    have hmul : k_tot * (8 * D) ≤ R := Nat.div_mul_le_self R (8 * D)
    nlinarith
  have hS_card_ge : (R : ℝ) / (32 * (D : ℝ)) ≤ (S.card : ℝ) := by
    have hcardS : S.card = I.card := card_image_of_injOn (hf_inj.mono (filter_subset _ _))
    have hnotI_le : ((Finset.Ico 1 (k_tot + 1)).filter (fun j => f j ∈ E_marks)).card ≤ E_marks.card := by
      have h1 : (((Finset.Ico 1 (k_tot + 1)).filter (fun j => f j ∈ E_marks)).image f).card ≤ E_marks.card :=
        card_le_card fun z hz => by
          rcases mem_image.mp hz with ⟨j, hj, rfl⟩; exact (mem_filter.mp hj).2
      rwa [card_image_of_injOn (hf_inj.mono (filter_subset _ _))] at h1
    have hsum_card : I.card + ((Finset.Ico 1 (k_tot + 1)).filter (fun j => f j ∈ E_marks)).card = k_tot := by
      have hunion : I ∪ (Finset.Ico 1 (k_tot + 1)).filter (fun j => f j ∈ E_marks) = Finset.Ico 1 (k_tot + 1) := by
        ext j; simp only [I, mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => by by_cases hm : f j ∈ E_marks; exact Or.inr ⟨h, hm⟩; exact Or.inl ⟨h, hm⟩⟩
      have hdisj : Disjoint I ((Finset.Ico 1 (k_tot + 1)).filter (fun j => f j ∈ E_marks)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2; exact (mem_filter.mp hj1).2 (mem_filter.mp hj2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Ico, Nat.add_sub_cancel]
    have hI_cast : (k_tot : ℝ) ≤ (S.card : ℝ) + (E_marks.card : ℝ) := by
      have h1 : k_tot ≤ S.card + E_marks.card := by omega
      exact_mod_cast h1
    have h16 : (R : ℝ) / (16 * (D : ℝ)) = 2 * ((R : ℝ) / (32 * (D : ℝ))) := by ring
    linarith
  exact ⟨I, f, hI_sub, hS_sub_Shi, hS_ball,
    fun a ha b hb hne => hf_sep a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne, hS_card_ge⟩

open Classical in
/-- Deterministic contradiction on the pointwise good event `G_pt(u)` at scale `R`! -/
theorem not_highPotential_on_goodPt {d l N b : ℕ} [NeZero ((l + 3) / b)] {β q h : ℝ}
    (hd : 3 ≤ d) (hβ : 1 ≤ β) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (hN : 1 ≤ N) (hp_le : β / (N : ℝ) ≤ 1 / 2)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 4) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4)
    (x i : X d l) (u : Fin N)
    (G : (SwitchCfg d l N × SoftCfg d l) → Prop)
    (cfg : SwitchCfg d l N × SoftCfg d l)
    (hR_ge : 32 * D_star d (torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x)) ≤
             torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x))
    (hh_ge : h_crit_pt d b (torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x)) β ≤ h)
    (hgood : goodGeom d l N b Prod.fst (uDirty hN u)
      (fun c => expBlocked (extractExposure d l N {x} c.1 c.2) (u.val * K_edge d l)) G cfg)
    (hforced : numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N)
    (hdir : holeDirichlet (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)
      (fun y => min (singlePinV x (extractExposure d l N {x} cfg.1 cfg.2)
        (extractExposure_valid d l N {x} cfg.1 cfg.2) (β / (N : ℝ)) q (u.val * K_edge d l) y) h) ≤
      20 * h / β)
    (hmean : coarseMean d ((l + 3) / b)
      (coarseExt d l N b (by omega) Prod.fst (uDirty hN u)
        (fun c => expBlocked (extractExposure d l N {x} c.1 c.2) (u.val * K_edge d l)) G
        (scaledTruncV x (β / (N : ℝ)) q h u) cfg) ≤ (h / 10) / 8)
    (hrad : ∀ z : TPt d ((l + 3) / b),
      torusDist d ((l + 3) / b) (blockOf d l b i) z ≤
        2 * torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x) →
      radiusR d l N b Prod.fst (uDirty hN u)
        (fun c => expBlocked (extractExposure d l N {x} c.1 c.2) (u.val * K_edge d l)) G cfg z ≤
      D_star d (torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x)))
    (hnear : ∀ e ∈ nearEdges d ((l + 3) / b) (blockOf d l b i)
        (torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x)),
      (coarseLoad d l N b hd hbM hL Prod.fst (uDirty hN u)
        (fun c => expBlocked (extractExposure d l N {x} c.1 c.2) (u.val * K_edge d l)) G cfg e : ℝ) ≤
      L_star d b (torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x)))
    (hfar : ∀ s ∈ range (Nat.log 2 ((l + 3) / b) + 1),
      ∀ e ∈ shellEdges d ((l + 3) / b) (blockOf d l b i)
        (torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x)) s,
      (coarseLoad d l N b hd hbM hL Prod.fst (uDirty hN u)
        (fun c => expBlocked (extractExposure d l N {x} c.1 c.2) (u.val * K_edge d l)) G cfg e : ℝ) ≤
      L_shell d b (torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x)) s) :
    ¬ (2 * h < singlePinVal x (β / (N : ℝ)) q cfg i) := by
  intro hgt
  set m := (l + 3) / b
  set y_i := blockOf d l b i
  set y_x := blockOf d l b x
  set R := torusDist d m y_i y_x
  set D := D_star d R
  set L_lo := L_star d b R
  have hb1 : 1 ≤ b := by unfold LatticeNash.M_star at hbM; omega
  have hD10 : 10 ≤ D := D_star_ge_10 d R
  have hR_pos_nat : 320 ≤ R := by omega
  have hR1 : 1 ≤ R := by omega
  have hRm : R ≤ m := by
    unfold R torusDist; rw [Finset.sup_le_iff]; intro j _
    exact (min_le_left _ _).trans (ZMod.val_lt _).le
  have hix : i ≠ x := by
    intro heq
    have hR0 : R = 0 := by dsimp only [R, y_i, y_x]; rw [heq, torusDist_self]
    omega
  have hiH : i ∈ expHoles (extractExposure d l N {x} cfg.1 cfg.2) 0 := by
    by_contra hnot
    have hv0 : singlePinVal x (β / (N : ℝ)) q cfg i = 0 := by unfold singlePinVal; rw [dif_neg hnot]
    linarith
  have hfi : 2 * h < singlePinF x (extractExposure d l N {x} cfg.1 cfg.2)
      (extractExposure_valid d l N {x} cfg.1 cfg.2) (β / (N : ℝ)) q ⟨i, hiH⟩ := by
    unfold singlePinVal at hgt; rw [dif_pos hiH] at hgt; exact hgt
  have hpm := highPotential_path_marks hd hβ hbM hL hN hp_le hq0 hq1 hh0 hh1 x u G cfg
    hgood hforced hdir hiH hix hfi
  dsimp only at hpm
  obtain ⟨E_marks, hE_card, L, hLlen, hL0, hLend, hstep_blk, hmark_all⟩ := hpm
  set B_fn := fun c : SwitchCfg d l N × SoftCfg d l =>
    expBlocked (extractExposure d l N {x} c.1 c.2) (u.val * K_edge d l)
  set rad := radiusR d l N b Prod.fst (uDirty hN u) B_fn G cfg
  set W' := coarseExt d l N b (by omega) Prod.fst (uDirty hN u) B_fn G (scaledTruncV x (β / (N : ℝ)) q h u) cfg
  set S_hi : Finset (TPt d m) := univ.filter (fun z : TPt d m => (h / 10) / 4 ≤ W' z)
  have hE_le_half : (E_marks.card : ℝ) ≤ (R : ℝ) / (32 * (D : ℝ)) := by
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    have hh_exc : 64 * C_exc d b β * (D : ℝ) / (R : ℝ) ≤ h := (le_max_right _ _).trans hh_ge
    have hC_pos := C_exc_pos (d := d) (b := b) (β := β) (by omega) (by linarith)
    have hE1 : C_exc d b β / h ≤ (R : ℝ) / (64 * (D : ℝ)) := by
      rw [div_le_div_iff₀ hh0 (by positivity)]
      have hmul := (div_le_iff₀ hRpos).mp hh_exc
      have h1 : C_exc d b β * (64 * (D : ℝ)) = 64 * C_exc d b β * (D : ℝ) := by ring
      have h2 : (R : ℝ) * h = h * (R : ℝ) := by ring
      linarith
    have hR_half : (R : ℝ) / (64 * (D : ℝ)) ≤ (R : ℝ) / (32 * (D : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h32 : (32 : ℝ) * (D : ℝ) ≤ 64 * (D : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_left h32 hRpos.le
    exact hE_card.trans (hE1.trans hR_half)
  let Lc : List (TPt d m) := L.map (fun s => blockOf d l b s.2)
  have hLc_len : 0 < Lc.length := by simp [Lc, hLlen]
  have hLc0 : Lc[0]'hLc_len = y_i := by simp [Lc, hL0, y_i]
  have hLcend : Lc[Lc.length - 1]'(by omega) = y_x := by
    simp only [Lc, List.length_map, List.getElem_map, hLend, y_x]
  have hLc_step : ∀ (k : ℕ) (hk : k + 1 < Lc.length),
      torusDist d m (Lc[k]'(by omega)) (Lc[k + 1]'hk) ≤ 1 := by
    intro k hk; simp only [Lc, List.length_map] at hk ⊢
    simp only [List.getElem_map]; exact hstep_blk k hk
  have hLc_mark : ∀ (k : ℕ) (hk : k < Lc.length), torusDist d m y_i (Lc[k]'hk) ≤ 2 * R →
      ∃ z_m ∈ S_hi ∪ E_marks, torusDist d m (Lc[k]'hk) z_m ≤ D := by
    intro k hk hdist
    simp only [Lc, List.length_map] at hk
    simp only [Lc, List.getElem_map] at hdist ⊢
    obtain ⟨z_m, hzm_mem, hzm_rad⟩ := hmark_all k hk
    exact ⟨z_m, hzm_mem, hzm_rad.trans (hrad _ hdist)⟩
  obtain ⟨I, f, hI_sub, hS_sub_Shi, hS_ball, hf_sep_I, hS_card_ge⟩ :=
    exists_separated_high_marks hD10 hR_ge y_i y_x rfl S_hi E_marks hE_le_half
      Lc hLc_len hLc0 hLcend hLc_step hLc_mark
  let k_tot : ℕ := R / (8 * D)
  have hk_tot_le_R : k_tot ≤ R := Nat.div_le_self R (8 * D)
  let S := I.image f
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hS_card_ge
  -- Lower bound `∑ z, divTorus J z * W' z ≥ |S| * h / 80`:
  let J := multiSourceTorusFlow d m S
  have hdiv_ge : (S.card : ℝ) * (h / 80) ≤ ∑ z : TPt d m, divTorus d m J z * W' z := by
    have hrew : ∑ z : TPt d m, divTorus d m J z * W' z =
        (∑ z ∈ S, W' z) - (S.card : ℝ) * coarseMean d m W' := by
      simp_rw [J, divTorus_multiSourceTorusFlow, sub_mul]
      rw [Finset.sum_sub_distrib]
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, show univ.filter (fun z : TPt d m => z ∈ S) = S by ext z; simp]
      congr 1
      unfold coarseMean
      rw [← Finset.mul_sum]; ring
    rw [hrew]
    have hS_ge : (S.card : ℝ) * ((h / 10) / 4) ≤ ∑ z ∈ S, W' z := by
      calc (S.card : ℝ) * ((h / 10) / 4) = ∑ _z ∈ S, ((h / 10) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ S, W' z := Finset.sum_le_sum fun z hz => (mem_filter.mp (hS_sub_Shi hz)).2
    have hmean_le : (S.card : ℝ) * coarseMean d m W' ≤ (S.card : ℝ) * ((h / 10) / 8) :=
      mul_le_mul_of_nonneg_left hmean hS_pos.le
    linarith
  have hQ9 := coarse_flow_energy_Q9 hd hbM hL Prod.fst (uDirty hN u) B_fn G
    (scaledTruncV x (β / (N : ℝ)) q h u) hgood J
  dsimp only at hQ9
  have hdir_sc := fineHoleDirichlet_scaledTruncV_le x u cfg hdir
  have hwe := weighted_energy_separated_le hd hR1 hRm y_i I hI_sub f hS_ball hf_sep_I
    (fun e => (coarseLoad d l N b hd hbM hL Prod.fst (uDirty hN u) B_fn G cfg e : ℝ))
    (fun _ => Nat.cast_nonneg _) L_lo (by linarith [L_star_ge_1 d b R])
    hnear (fun s hs e he => (hfar s hs e he).trans (L_shell_le_L_star_mul hd hb1))
  dsimp only at hwe
  have hlog_le : 1 + 2 * Real.log (1 + (k_tot : ℝ)) ≤ 3 * Real.log (2 + (R : ℝ)) := by
    have hlog1 : 1 ≤ Real.log (2 + (R : ℝ)) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have hR320 : (320 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos_nat
      linarith [Real.exp_one_lt_d9]
    have hlog_mono : Real.log (1 + (k_tot : ℝ)) ≤ Real.log (2 + (R : ℝ)) := by
      apply Real.log_le_log (by positivity)
      have hkr : (k_tot : ℝ) ≤ (R : ℝ) := by exact_mod_cast hk_tot_le_R
      linarith
    linarith
  have hE_bound : ((S.card : ℝ) * (h / 80)) ^ 2 ≤
      (2 * (h / 10) / β) * (L_lo * (C_near_pt d * (S.card : ℝ) * (3 * Real.log (2 + (R : ℝ))) +
        C_far_pt d * (S.card : ℝ) ^ 2 / (R : ℝ))) := by
    have h1 : ((S.card : ℝ) * (h / 80)) ^ 2 ≤ (∑ z : TPt d m, divTorus d m J z * W' z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv_ge 2
    have h2 : ∑ e : TPt d m × Fin d,
        (coarseLoad d l N b hd hbM hL Prod.fst (uDirty hN u) B_fn G cfg e : ℝ) * (J e) ^ 2 ≤
        L_lo * (C_near_pt d * (S.card : ℝ) * (3 * Real.log (2 + (R : ℝ))) +
          C_far_pt d * (S.card : ℝ) ^ 2 / (R : ℝ)) :=
      hwe.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (C_near_pt_pos hd).le hS_pos.le)) le_rfl)
        (by linarith [L_star_ge_1 d b R]))
    exact h1.trans (hQ9.trans (mul_le_mul hdir_sc h2
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by positivity)))
  -- Divide out `(S.card)^2 * h > 0` to contradict `h_crit_pt ≤ h`!
  have hS_inv : 1 / (S.card : ℝ) ≤ 32 * (D : ℝ) / (R : ℝ) := by
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    rw [div_le_div_iff₀ hS_pos hRpos, one_mul]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * (D : ℝ))).mp hS_card_ge
    linarith
  have hS_eq : C_near_pt d * (S.card : ℝ) * (3 * Real.log (2 + (R : ℝ))) ≤
      (S.card : ℝ) ^ 2 * (96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) / (R : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R])
    calc C_near_pt d * (S.card : ℝ) * (3 * Real.log (2 + (R : ℝ)))
        = (S.card : ℝ) ^ 2 * (3 * C_near_pt d * Real.log (2 + (R : ℝ)) * (1 / (S.card : ℝ))) := by
          field_simp [hS_pos.ne']
      _ ≤ (S.card : ℝ) ^ 2 * (3 * C_near_pt d * Real.log (2 + (R : ℝ)) * (32 * (D : ℝ) / (R : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_inv
            (mul_nonneg (mul_nonneg (by norm_num) (C_near_pt_pos hd).le) hlog_nn)) (sq_nonneg _)
      _ = _ := by ring
  have hE_simp : ((S.card : ℝ) ^ 2 * h) * (h / 6400) ≤
      ((S.card : ℝ) ^ 2 * h) *
        ((1 / (5 * β)) * L_lo * (96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) / (R : ℝ)) := by
    have hL_nn : 0 ≤ L_lo := by linarith [L_star_ge_1 d b R]
    have hβ_pos : 0 < β := by linarith
    have hcomb : C_near_pt d * (S.card : ℝ) * (3 * Real.log (2 + (R : ℝ))) +
        C_far_pt d * (S.card : ℝ) ^ 2 / (R : ℝ) ≤
        (S.card : ℝ) ^ 2 * ((96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) / (R : ℝ)) := by
      have hrew : (S.card : ℝ) ^ 2 * ((96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) / (R : ℝ)) =
          (S.card : ℝ) ^ 2 * (96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) / (R : ℝ)) +
          C_far_pt d * (S.card : ℝ) ^ 2 / (R : ℝ) := by ring
      linarith
    have hstep := hE_bound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hL_nn) (by positivity))
    calc ((S.card : ℝ) ^ 2 * h) * (h / 6400)
        = ((S.card : ℝ) * (h / 80)) ^ 2 := by ring
      _ ≤ (2 * (h / 10) / β) * (L_lo * ((S.card : ℝ) ^ 2 *
            ((96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) / (R : ℝ)))) := hstep
      _ = _ := by ring
  have hle_half : h ≤ (1280 / β) * L_lo *
      (96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) / (R : ℝ) := by
    have hdiv := le_of_mul_le_mul_left hE_simp (mul_pos (sq_pos_of_pos hS_pos) hh0)
    have hβ_pos : 0 < β := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 6400)
    have hL1 : 6400 * (h / 6400) = h := by ring
    have hR1' : 6400 * ((1 / (5 * β)) * L_lo *
        (96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) / (R : ℝ)) =
        (1280 / β) * L_lo * (96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) / (R : ℝ) := by
      field_simp [hβ_pos.ne']; ring
    linarith
  have hcrit_ge : (2560 / β) * L_lo *
      (96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) / (R : ℝ) ≤ h :=
    (le_max_left _ _).trans hh_ge
  have hpos_term : 0 < (1280 / β) * L_lo *
      (96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) / (R : ℝ) := by
    have hL1 : 0 < L_lo := lt_of_lt_of_le zero_lt_one (L_star_ge_1 d b R)
    have hCn := C_near_pt_pos hd
    have hCf := C_far_pt_pos hd
    have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R])
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    have hnum : 0 < 96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d := by positivity
    positivity
  have h2x : (2560 / β) * L_lo *
      (96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) / (R : ℝ) =
      2 * ((1280 / β) * L_lo *
        (96 * C_near_pt d * (D : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) / (R : ℝ)) := by ring
  linarith

end DeterministicContradiction

end Conjectures.EdgePublic.TothIntermediateArcExclusion.PointwiseHitPrep
