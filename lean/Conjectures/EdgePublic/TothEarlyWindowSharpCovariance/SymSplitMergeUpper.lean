import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeGaps
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeArcs
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeTails

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeUpper

open Finset BigOperators Equiv
open scoped Classical
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeGaps
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeArcs
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeTails

private lemma H_m_L2_good_sq {k m : ℕ} (hm256 : 256 ≤ m) (hkm : m ^ 5 ≤ k)
    (g : (ℕ → ℝ) → ℝ) (hg : bl g) (π : Perm (Fin k)) (S : Finset (Fin k)) (hS : S.card = m)
    (hbad1 : AllBoxesHit k m S hS)
    (hbad2 : ((hitCycles (blockRep π) S).card : ℝ) ≤ (m : ℝ) ^ (1 / 16 : ℝ)) :
    let τ := blockRep π
    let wa : Fin m → ℝ := fun q => (inArc τ S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ)
    let wb : Fin m → ℝ := fun q => (bigGapInt S hS q : ℝ) / (k : ℝ)
    (unifK m (fun ρ =>
      g (descRank (((cyclesOf ρ).val.map (fun D => ∑ i ∈ D, sortAsc wa i)) +
        ((cyclesOf τ \ hitCycles τ S).val.map (fun C => (C.card : ℝ) / (k : ℝ))))) -
      g (descRank ((cyclesOf ρ).val.map (fun D => ∑ i ∈ D, sortAsc wb i))))) ^ 2 ≤
    3 * (uncutMass τ S) ^ 2 + 18 / (m : ℝ) ^ 2 +
      (4 / (m : ℝ) ^ 2) * ∑ q ∈ Finset.univ.filter (isFirstPt τ S hS),
        ((max 0 ((m : ℝ) * (inArc τ S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ) - R_cut m)) ^ 2 +
         (max 0 (bVec S hS q - R_cut m)) ^ 2) := by
  intro τ wa wb
  have hm1 : 1 ≤ m := by omega
  have hmk : m ≤ k := le_trans (le_self_pow₀ (by omega) (by norm_num)) hkm
  have hk1 : 1 ≤ k := le_trans hm1 hmk
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  set umax := uncutMass τ S
  have humax_nn : 0 ≤ umax := sum_nonneg fun _ _ => by positivity
  set val := unifK m (fun ρ =>
    g (descRank (((cyclesOf ρ).val.map (fun D => ∑ i ∈ D, sortAsc wa i)) +
      ((cyclesOf τ \ hitCycles τ S).val.map (fun C => (C.card : ℝ) / (k : ℝ))))) -
    g (descRank ((cyclesOf ρ).val.map (fun D => ∑ i ∈ D, sortAsc wb i))))
  let eps : Perm (Fin m) → ℝ := fun ρ =>
    Real.sqrt (∑ D ∈ cyclesOf ρ, (∑ i ∈ D, (sortAsc wa i - sortAsc wb i)) ^ 2)
  have hlip : ∀ ρ : Perm (Fin m),
      |g (descRank (((cyclesOf ρ).val.map (fun D => ∑ i ∈ D, sortAsc wa i)) +
        ((cyclesOf τ \ hitCycles τ S).val.map (fun C => (C.card : ℝ) / (k : ℝ))))) -
       g (descRank ((cyclesOf ρ).val.map (fun D => ∑ i ∈ D, sortAsc wb i)))| ≤
      umax + eps ρ := by
    intro ρ
    apply hg.2
    intro i
    have hA_nn : ∀ x ∈ (cyclesOf ρ).val.map (fun D => ∑ j ∈ D, sortAsc wa j), 0 ≤ x := by
      intro x hx; rcases Multiset.mem_map.mp hx with ⟨D, _, rfl⟩
      exact sum_nonneg fun _ _ => by dsimp [sortAsc, wa]; positivity
    have hU_nn : ∀ x ∈ (cyclesOf τ \ hitCycles τ S).val.map (fun C => (C.card : ℝ) / (k : ℝ)), 0 ≤ x := by
      intro x hx; rcases Multiset.mem_map.mp hx with ⟨C, _, rfl⟩; positivity
    have hU_le : ∀ x ∈ (cyclesOf τ \ hitCycles τ S).val.map (fun C => (C.card : ℝ) / (k : ℝ)), x ≤ umax := by
      intro x hx; rcases Multiset.mem_map.mp hx with ⟨C, hC, rfl⟩
      exact Finset.single_le_sum (f := fun C : Finset (Fin k) => (C.card : ℝ) / (k : ℝ))
        (fun _ _ => by positivity) hC
    have hstep1 := descRank_add_bounded hA_nn hU_nn humax_nn hU_le i
    have hstep2 := descRank_abs_sub_le (cyclesOf ρ)
      (v := fun D => ∑ j ∈ D, sortAsc wa j) (w := fun D => ∑ j ∈ D, sortAsc wb j)
      (fun D _ => sum_nonneg fun _ _ => by dsimp [sortAsc, wa]; positivity)
      (fun D _ => sum_nonneg fun _ _ => by dsimp [sortAsc, wb]; positivity)
      (Real.sqrt_nonneg _)
      (fun D hD => by
        rw [← sum_sub_distrib]
        have hsq_le : (∑ j ∈ D, (sortAsc wa j - sortAsc wb j)) ^ 2 ≤
            ∑ D' ∈ cyclesOf ρ, (∑ j ∈ D', (sortAsc wa j - sortAsc wb j)) ^ 2 :=
          Finset.single_le_sum
            (f := fun D' : Finset (Fin m) => (∑ j ∈ D', (sortAsc wa j - sortAsc wb j)) ^ 2)
            (fun _ _ => sq_nonneg _) hD
        calc |∑ j ∈ D, (sortAsc wa j - sortAsc wb j)|
            = Real.sqrt ((∑ j ∈ D, (sortAsc wa j - sortAsc wb j)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ eps ρ := Real.sqrt_le_sqrt hsq_le) i
    rw [abs_le] at hstep2 ⊢
    constructor <;> linarith [hstep1.1, hstep1.2]
  have hval_bd : |val| ≤ umax + unifK m eps := by
    rw [abs_le]
    constructor
    · have := unifK_mono (k := m) (fun ρ => (abs_le.mp (hlip ρ)).1)
      have hrew : unifK m (fun ρ => -(umax + eps ρ)) = -(umax + unifK m eps) := by
        have h1 : (fun ρ => -(umax + eps ρ)) = fun ρ => (-1 : ℝ) * (umax + eps ρ) := by ext ρ; ring
        rw [h1, unifK_smul, unifK_add, unifK_const]; ring
      linarith
    · have := unifK_mono (k := m) (fun ρ => (abs_le.mp (hlip ρ)).2)
      rw [unifK_add, unifK_const] at this; exact this
  have hE_eps_sq : (unifK m eps) ^ 2 ≤
      unifK m (fun ρ => ∑ D ∈ cyclesOf ρ, (∑ i ∈ D, (sortAsc wa i - sortAsc wb i)) ^ 2) := by
    unfold unifK
    rw [mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Perm (Fin m)))) (f := eps)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin] at hcs
    have hsq : ∀ ρ, (eps ρ) ^ 2 = ∑ D ∈ cyclesOf ρ, (∑ i ∈ D, (sortAsc wa i - sortAsc wb i)) ^ 2 :=
      fun ρ => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hsq] at hcs
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    calc (1 / (m.factorial : ℝ)) ^ 2 * (∑ ρ : Perm (Fin m), eps ρ) ^ 2
        ≤ (1 / (m.factorial : ℝ)) ^ 2 * ((m.factorial : ℝ) *
            ∑ ρ : Perm (Fin m), ∑ D ∈ cyclesOf ρ, (∑ i ∈ D, (sortAsc wa i - sortAsc wb i)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by field_simp [hm0]
  have hsum_diff : ∑ i : Fin m, (sortAsc wa i - sortAsc wb i) = -umax := by
    rw [sum_sub_distrib]
    have h1 : ∑ i : Fin m, sortAsc wa i = ∑ q : Fin m, wa q :=
      Fintype.sum_equiv (Tuple.sort wa) _ _ fun _ => rfl
    have h2 : ∑ i : Fin m, sortAsc wb i = ∑ q : Fin m, wb q :=
      Fintype.sum_equiv (Tuple.sort wb) _ _ fun _ => rfl
    rw [h1, h2]
    have hwa_sum : ∑ q : Fin m, wa q = 1 - umax := by
      dsimp only [wa]; rw [← sum_div, ← Nat.cast_sum]
      have hbij : ∑ q : Fin m, inArc τ S ((S.orderEmbOfFin hS) q) = ∑ x ∈ S, inArc τ S x := by
        refine sum_bij (fun q _ => (S.orderEmbOfFin hS) q)
          (fun q _ => by rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hS]; exact ⟨q, rfl⟩)
          (fun _ _ _ _ h => (S.orderEmbOfFin hS).injective h)
          (fun x hx => by
            rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hS] at hx
            rcases hx with ⟨q, rfl⟩; exact ⟨q, mem_univ q, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij]
      have htot := sum_inArc_eq_sub_uncut τ S
      have htot_r : ((∑ x ∈ S, inArc τ S x : ℕ) : ℝ) +
          ((∑ C ∈ cyclesOf τ \ hitCycles τ S, C.card : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast htot
      have hu_eq : umax = ((∑ C ∈ cyclesOf τ \ hitCycles τ S, C.card : ℕ) : ℝ) / (k : ℝ) := by
        dsimp [umax, uncutMass]; rw [← sum_div, Nat.cast_sum]
      rw [hu_eq]; field_simp [ne_of_gt hkpos]; linarith
    have hwb_sum : ∑ q : Fin m, wb q = 1 := by
      dsimp only [wb]; rw [← sum_div, ← Nat.cast_sum, sum_bigGapInt hm1 S hS,
        div_self (ne_of_gt hkpos)]
    linarith
  have hval_sq1 : val ^ 2 ≤ 3 * umax ^ 2 + ∑ i : Fin m, (sortAsc wa i - sortAsc wb i) ^ 2 := by
    have hE := exp_cycle_sum_sq m (fun i => sortAsc wa i - sortAsc wb i)
    rw [hsum_diff, neg_sq] at hE
    have h1 : val ^ 2 ≤ (umax + unifK m eps) ^ 2 := by
      rw [← sq_abs val]
      exact pow_le_pow_left₀ (abs_nonneg _) hval_bd 2
    have h2 : (umax + unifK m eps) ^ 2 ≤ 2 * umax ^ 2 + 2 * (unifK m eps) ^ 2 := by
      nlinarith [sq_nonneg (umax - unifK m eps)]
    linarith
  let a : Fin m → ℝ := fun q => (m : ℝ) * wa q
  let b : Fin m → ℝ := fun q => (m : ℝ) * wb q
  have hb_eq : b = bVec S hS := by ext q; dsimp [b, wb, bVec]; ring
  let a' : Fin m → ℝ := fun q => min (a q) (R_cut m)
  let b' : Fin m → ℝ := fun q => min (b q) (R_cut m)
  let ap : Fin m → ℝ := fun q => max 0 (a q - R_cut m)
  let bp : Fin m → ℝ := fun q => max 0 (b q - R_cut m)
  have hscale_a : sortAsc wa = fun i => (1 / (m : ℝ)) * sortAsc a i := by
    have h1 : wa = (fun x => (1 / (m : ℝ)) * x) ∘ a := by
      ext q; dsimp [a]; field_simp [ne_of_gt hmpos]
    rw [h1, sortAsc_comp_monotone a (fun _ _ h => mul_le_mul_of_nonneg_left h (by positivity))]
    rfl
  have hscale_b : sortAsc wb = fun i => (1 / (m : ℝ)) * sortAsc b i := by
    have h1 : wb = (fun x => (1 / (m : ℝ)) * x) ∘ b := by
      ext q; dsimp [b]; field_simp [ne_of_gt hmpos]
    rw [h1, sortAsc_comp_monotone b (fun _ _ h => mul_le_mul_of_nonneg_left h (by positivity))]
    rfl
  have hsplit_sort : ∀ (v : Fin m → ℝ),
      ∀ i, sortAsc v i = sortAsc (fun q => min (v q) (R_cut m)) i +
        sortAsc (fun q => max 0 (v q - R_cut m)) i := fun v i => by
    have h1 := sortAsc_comp_monotone v (φ := fun x => min x (R_cut m))
      (fun _ _ h => min_le_min_right _ h)
    have h2 := sortAsc_comp_monotone v (φ := fun x => max 0 (x - R_cut m))
      (fun _ _ h => max_le_max_left 0 (by linarith))
    change sortAsc v i = ((fun x => min x (R_cut m)) ∘ v |> sortAsc) i +
      ((fun x => max 0 (x - R_cut m)) ∘ v |> sortAsc) i
    rw [h1, h2]; dsimp only [Function.comp_apply]
    rcases le_total (sortAsc v i) (R_cut m) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have hsum_w : ∑ i : Fin m, (sortAsc wa i - sortAsc wb i) ^ 2 ≤
      (2 / (m : ℝ) ^ 2) * ∑ i : Fin m, (sortAsc a' i - sortAsc b' i) ^ 2 +
      (2 / (m : ℝ) ^ 2) * ∑ i : Fin m, (sortAsc ap i - sortAsc bp i) ^ 2 := by
    rw [hscale_a, hscale_b, ← mul_add, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have ha_i := hsplit_sort a i; have hb_i := hsplit_sort b i
    change ((1 / (m : ℝ)) * sortAsc a i - (1 / (m : ℝ)) * sortAsc b i) ^ 2 ≤
      (2 / (m : ℝ) ^ 2) * ((sortAsc a' i - sortAsc b' i) ^ 2 + (sortAsc ap i - sortAsc bp i) ^ 2)
    rw [ha_i, hb_i]
    have hsq : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => by nlinarith [sq_nonneg (x - y)]
    have hrew : ((1 / (m : ℝ)) * (sortAsc a' i + sortAsc ap i) -
        (1 / (m : ℝ)) * (sortAsc b' i + sortAsc bp i)) ^ 2 =
        (1 / (m : ℝ) ^ 2) * ((sortAsc a' i - sortAsc b' i) + (sortAsc ap i - sortAsc bp i)) ^ 2 := by ring
    rw [hrew]
    calc (1 / (m : ℝ) ^ 2) * ((sortAsc a' i - sortAsc b' i) + (sortAsc ap i - sortAsc bp i)) ^ 2
        ≤ (1 / (m : ℝ) ^ 2) * (2 * ((sortAsc a' i - sortAsc b' i) ^ 2 + (sortAsc ap i - sortAsc bp i) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsq _ _) (by positivity)
      _ = _ := by ring
  have htrunc_bd : ∑ i : Fin m, (sortAsc a' i - sortAsc b' i) ^ 2 ≤ 9 := by
    have hR_pos : 0 < R_cut m := by
      unfold R_cut
      have h256 : (2 : ℝ) ^ (8 : ℕ) ≤ (m : ℝ) := by norm_num; exact_mod_cast hm256
      have h1 := Real.log_le_log (by positivity) h256
      rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
    have hN_ge1 : 1 ≤ N_box m := by
      unfold N_box
      have hm_r : (256 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm256
      have hlogm : (4 : ℝ) ≤ Real.log (m : ℝ) := by
        have h256 : (2 : ℝ) ^ (8 : ℕ) ≤ (m : ℝ) := by norm_num; linarith
        have h1 := Real.log_le_log (by positivity) h256
        rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
      have hRlo : 1 / 12 ≤ R_cut m := by unfold R_cut; linarith
      have hm58 : (32 : ℝ) ≤ (m : ℝ) ^ (5 / 8 : ℝ) := by
        have h256 : (32 : ℝ) = (256 : ℝ) ^ (5 / 8 : ℝ) := by
          have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [h256]; exact Real.rpow_le_rpow (by norm_num) hm_r (by norm_num)
      have h1 : (1 : ℝ) ≤ R_cut m * (m : ℝ) ^ (5 / 8 : ℝ) := by nlinarith
      exact_mod_cast h1.trans (Nat.le_ceil _)
    have hdiff_M : (Finset.univ.filter (fun q : Fin m => a q ≠ b q)).card ≤
        (hitCycles τ S).card := by
      rw [← card_firstPt_eq_hitCycles τ S hS]
      exact card_le_card fun q hq => by
        simp only [mem_filter, mem_univ, true_and] at hq ⊢
        by_contra hnf
        apply hq; dsimp [a, b, wa, wb]
        rw [inArc_eq_bigGapInt_of_not_firstPt (blockRep_isBlockCyclic π) S hS hnf]
    have hts := sum_sq_trunc_sortAsc_le hm1 hN_ge1 hR_pos
      (fun q => by dsimp [a, wa]; positivity) (fun q => by dsimp [b, wb]; positivity)
      hdiff_M (by rw [hb_eq]; exact hbad1)
    refine hts.trans ?_
    have hδ_le : R_cut m / (N_box m : ℝ) ≤ (m : ℝ) ^ (-(5 / 8 : ℝ)) := by
      unfold N_box
      have hNpos : (0 : ℝ) < (Nat.ceil (R_cut m * (m : ℝ) ^ (5 / 8 : ℝ)) : ℝ) :=
        Nat.cast_pos.mpr hN_ge1
      rw [div_le_iff₀ hNpos]
      have h1 := Nat.le_ceil (R_cut m * (m : ℝ) ^ (5 / 8 : ℝ))
      have hpow : (m : ℝ) ^ (-(5 / 8 : ℝ)) * (m : ℝ) ^ (5 / 8 : ℝ) = 1 := by
        rw [← Real.rpow_add hmpos]; norm_num
      calc R_cut m = (m : ℝ) ^ (-(5 / 8 : ℝ)) * (R_cut m * (m : ℝ) ^ (5 / 8 : ℝ)) := by
            rw [mul_left_comm, hpow, mul_one]
        _ ≤ (m : ℝ) ^ (-(5 / 8 : ℝ)) * (Nat.ceil (R_cut m * (m : ℝ) ^ (5 / 8 : ℝ)) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt hmpos) _)
    have hM1 : 2 * ((hitCycles τ S).card : ℝ) + 1 ≤ 3 * (m : ℝ) ^ (1 / 16 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 16 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ m by omega)) (by norm_num)
      linarith
    have hprod : (2 * ((hitCycles τ S).card : ℝ) + 1) * (R_cut m / (N_box m : ℝ)) ≤
        3 * (m : ℝ) ^ (-(9 / 16 : ℝ)) := by
      have hpow : (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ (-(5 / 8 : ℝ)) = (m : ℝ) ^ (-(9 / 16 : ℝ)) := by
        rw [← Real.rpow_add hmpos]; congr 1; norm_num
      calc (2 * ((hitCycles τ S).card : ℝ) + 1) * (R_cut m / (N_box m : ℝ))
          ≤ (3 * (m : ℝ) ^ (1 / 16 : ℝ)) * (m : ℝ) ^ (-(5 / 8 : ℝ)) :=
            mul_le_mul hM1 hδ_le (div_nonneg (le_of_lt hR_pos) (Nat.cast_nonneg _)) (by positivity)
        _ = 3 * (m : ℝ) ^ (-(9 / 16 : ℝ)) := by rw [mul_assoc, hpow]
    have hm_pow : (m : ℝ) * (3 * (m : ℝ) ^ (-(9 / 16 : ℝ))) ^ 2 = 9 * (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hmpos)]
      have h1 : (m : ℝ) * (m : ℝ) ^ (-(9 / 16 : ℝ) * (2 : ℕ)) = (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_add hmpos]; congr 1; norm_num
      calc (m : ℝ) * ((3 : ℝ) ^ 2 * (m : ℝ) ^ (-(9 / 16 : ℝ) * (2 : ℕ)))
          = 9 * ((m : ℝ) * (m : ℝ) ^ (-(9 / 16 : ℝ) * (2 : ℕ))) := by ring
        _ = 9 * (m : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [h1]
    have hm18 : (m : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ m by omega)) (by norm_num)
    calc (m : ℝ) * ((2 * ((hitCycles τ S).card : ℝ) + 1) * (R_cut m / (N_box m : ℝ))) ^ 2
        ≤ (m : ℝ) * (3 * (m : ℝ) ^ (-(9 / 16 : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (hitCycles τ S).card])
              (div_nonneg (le_of_lt hR_pos) (Nat.cast_nonneg _)))
            hprod 2) (le_of_lt hmpos)
      _ = 9 * (m : ℝ) ^ (-(1 / 8 : ℝ)) := hm_pow
      _ ≤ 9 := by linarith
  have htail_bd : ∑ i : Fin m, (sortAsc ap i - sortAsc bp i) ^ 2 ≤
      2 * ∑ q ∈ Finset.univ.filter (isFirstPt τ S hS), ((ap q) ^ 2 + (bp q) ^ 2) := by
    refine (sortAsc_sum_sq_sub_le ap bp).trans ?_
    have hsub_zero : ∑ q : Fin m, (ap q - bp q) ^ 2 =
        ∑ q ∈ Finset.univ.filter (isFirstPt τ S hS), (ap q - bp q) ^ 2 := by
      symm
      refine sum_subset (filter_subset _ _) fun q _ hnot => ?_
      have hnf : ¬ isFirstPt τ S hS q := fun h => hnot (mem_filter.mpr ⟨mem_univ q, h⟩)
      have heq : a q = b q := by
        dsimp [a, b, wa, wb]
        rw [inArc_eq_bigGapInt_of_not_firstPt (blockRep_isBlockCyclic π) S hS hnf]
      have hap_bp : ap q = bp q := by dsimp [ap, bp]; rw [heq]
      rw [hap_bp, sub_self, zero_pow (by norm_num)]
    rw [hsub_zero, mul_sum]
    exact sum_le_sum fun q _ => by nlinarith [sq_nonneg (ap q + bp q)]
  have hap_eq : ∀ q, ap q = max 0 ((m : ℝ) * (inArc τ S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ) - R_cut m) :=
    fun q => by dsimp [ap, a, wa]; congr 1; ring
  have hbp_eq : ∀ q, bp q = max 0 (bVec S hS q - R_cut m) :=
    fun q => by rw [show bp q = max 0 (b q - R_cut m) from rfl, hb_eq]
  have hcomb1 : (2 / (m : ℝ) ^ 2) * ∑ i : Fin m, (sortAsc a' i - sortAsc b' i) ^ 2 ≤ 18 / (m : ℝ) ^ 2 := by
    calc (2 / (m : ℝ) ^ 2) * ∑ i : Fin m, (sortAsc a' i - sortAsc b' i) ^ 2
        ≤ (2 / (m : ℝ) ^ 2) * 9 := mul_le_mul_of_nonneg_left htrunc_bd (by positivity)
      _ = 18 / (m : ℝ) ^ 2 := by ring
  have hcomb2 : (2 / (m : ℝ) ^ 2) * ∑ i : Fin m, (sortAsc ap i - sortAsc bp i) ^ 2 ≤
      (4 / (m : ℝ) ^ 2) * ∑ q ∈ Finset.univ.filter (isFirstPt τ S hS),
        ((max 0 ((m : ℝ) * (inArc τ S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ) - R_cut m)) ^ 2 +
         (max 0 (bVec S hS q - R_cut m)) ^ 2) := by
    calc (2 / (m : ℝ) ^ 2) * ∑ i : Fin m, (sortAsc ap i - sortAsc bp i) ^ 2
        ≤ (2 / (m : ℝ) ^ 2) * (2 * ∑ q ∈ Finset.univ.filter (isFirstPt τ S hS),
            ((ap q) ^ 2 + (bp q) ^ 2)) := mul_le_mul_of_nonneg_left htail_bd (by positivity)
      _ = _ := by simp_rw [hap_eq, hbp_eq]; ring
  linarith

private lemma H_m_L2_bound :
    ∃ C_H : ℝ, 0 < C_H ∧
      ∀ (k m : ℕ), 1 ≤ m → m ^ 5 ≤ k →
        ∀ g : (ℕ → ℝ) → ℝ, bl g →
          let f : Perm (Fin k) → ℝ := fun π => g (ranksK k π) - unifK k (fun τ => g (ranksK k τ))
          unifK k (fun π => (H_m k m f π) ^ 2) ≤ C_H / (m : ℝ) ^ 2 := by
  obtain ⟨C_gap, hCgap_pos, hgap_bd⟩ := prob_not_allBoxesHit_le
  obtain ⟨C_M, hCM_pos, hM_bd⟩ := prob_hitCycles_gt_le
  let C_big : ℝ := max (4 * 256 ^ 2) (54 + 4 * (256 * Real.exp 1 * 201 ^ 2) + 4 * (C_gap + C_M))
  refine ⟨C_big, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro k m hm1 hkm g hg f
  have hmk : m ≤ k := le_trans (le_self_pow₀ (by omega) (by norm_num)) hkm
  have hk1 : 1 ≤ k := le_trans hm1 hmk
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  by_cases hm256 : m < 256
  · have hf_bd : ∀ π, |f π| ≤ 2 := fun π => by
      have h1 := hg.1 (ranksK k π)
      have h2 : |unifK k (fun τ => g (ranksK k τ))| ≤ 1 := by
        rw [abs_le]
        exact ⟨by have := unifK_mono (k := k) (fun τ => (abs_le.mp (hg.1 (ranksK k τ))).1)
                  rwa [unifK_const] at this,
               by have := unifK_mono (k := k) (fun τ => (abs_le.mp (hg.1 (ranksK k τ))).2)
                  rwa [unifK_const] at this⟩
      rw [abs_le] at h1 h2 ⊢; dsimp [f]; constructor <;> linarith
    have hH_bd : ∀ π, (H_m k m f π) ^ 2 ≤ 4 := fun π => by
      have hle : |H_m k m f π| ≤ 2 := by
        rw [abs_le]; unfold H_m
        have hsum_lo : ∑ ι : Fin m ↪ Fin k, ∑ ρ : Perm (Fin m), (-2 : ℝ) ≤
            ∑ ι : Fin m ↪ Fin k, ∑ ρ : Perm (Fin m), f (π * embedPerm ι ρ) :=
          sum_le_sum fun _ _ => sum_le_sum fun _ _ => (abs_le.mp (hf_bd _)).1
        have hsum_hi : ∑ ι : Fin m ↪ Fin k, ∑ ρ : Perm (Fin m), f (π * embedPerm ι ρ) ≤
            ∑ ι : Fin m ↪ Fin k, ∑ ρ : Perm (Fin m), (2 : ℝ) :=
          sum_le_sum fun _ _ => sum_le_sum fun _ _ => (abs_le.mp (hf_bd _)).2
        simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum_lo hsum_hi
        have h1 : (Fintype.card (Fin m ↪ Fin k) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (ne_of_gt (card_fin_embedding_pos hmk))
        have h2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        constructor
        · have := mul_le_mul_of_nonneg_left hsum_lo (by positivity : 0 ≤ 1 / ((Fintype.card (Fin m ↪ Fin k) : ℝ) * (m.factorial : ℝ)))
          have heq : (1 / ((Fintype.card (Fin m ↪ Fin k) : ℝ) * (m.factorial : ℝ))) *
              ((Fintype.card (Fin m ↪ Fin k) : ℝ) * ((m.factorial : ℝ) * (-2))) = -2 := by field_simp [h1, h2]
          linarith
        · have := mul_le_mul_of_nonneg_left hsum_hi (by positivity : 0 ≤ 1 / ((Fintype.card (Fin m ↪ Fin k) : ℝ) * (m.factorial : ℝ)))
          have heq : (1 / ((Fintype.card (Fin m ↪ Fin k) : ℝ) * (m.factorial : ℝ))) *
              ((Fintype.card (Fin m ↪ Fin k) : ℝ) * ((m.factorial : ℝ) * 2)) = 2 := by field_simp [h1, h2]
          linarith
      calc (H_m k m f π) ^ 2 = |H_m k m f π| ^ 2 := (sq_abs _).symm
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = 4 := by norm_num
    calc unifK k (fun π => (H_m k m f π) ^ 2) ≤ unifK k (fun _ => (4 : ℝ)) := unifK_mono hH_bd
      _ = 4 := unifK_const k 4
      _ ≤ (4 * 256 ^ 2) / (m : ℝ) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hmpos)]
          have hmle : (m : ℝ) ≤ 256 := by exact_mod_cast le_of_lt hm256
          nlinarith
      _ ≤ C_big / (m : ℝ) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · push Not at hm256
    let g₀ : Perm (Fin k) → ℝ := fun π => g (ranksK k π)
    let c : ℝ := (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
      if hS : S.card = m then
        let wb : Fin m → ℝ := fun q => (bigGapInt S hS q : ℝ) / (k : ℝ)
        unifK m (fun ρ => g (descRank ((cyclesOf ρ).val.map (fun D => ∑ i ∈ D, sortAsc wb i))))
      else 0
    -- Centering reduces L^2(H_m f) to L^2(H_m g₀ - c)
    have hcenter : unifK k (fun π => (H_m k m f π) ^ 2) ≤ unifK k (fun π => (H_m k m g₀ π - c) ^ 2) := by
      have hf_H : ∀ π, H_m k m f π = H_m k m g₀ π - unifK k (H_m k m g₀) := fun π => by
        have h1 : H_m k m f = fun τ => H_m k m g₀ τ - H_m k m (fun _ => unifK k g₀) τ :=
          H_m_sub k m g₀ (fun _ => unifK k g₀)
        rw [h1, H_m_const hmk, unifK_H_m hmk]
      simp_rw [hf_H]
      set μ := unifK k (H_m k m g₀)
      have hsq : ∀ π, (H_m k m g₀ π - c) ^ 2 = (H_m k m g₀ π - μ) ^ 2 +
          2 * (μ - c) * (H_m k m g₀ π - μ) + (μ - c) ^ 2 := fun _ => by ring
      have hE : unifK k (fun π => (H_m k m g₀ π - c) ^ 2) =
          unifK k (fun π => (H_m k m g₀ π - μ) ^ 2) + (μ - c) ^ 2 := by
        simp_rw [hsq, unifK_add, unifK_smul, unifK_sub, unifK_const]
        ring
      linarith [sq_nonneg (μ - c)]
    -- Pointwise comparison on each (π, S)
    let Δ : Perm (Fin k) → Finset (Fin k) → ℝ := fun π S =>
      if hS : S.card = m then
        let wa : Fin m → ℝ := fun q => (inArc (blockRep π) S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ)
        let wb : Fin m → ℝ := fun q => (bigGapInt S hS q : ℝ) / (k : ℝ)
        unifK m (fun ρ =>
          g (descRank (((cyclesOf ρ).val.map (fun D => ∑ i ∈ D, sortAsc wa i)) +
            ((cyclesOf (blockRep π) \ hitCycles (blockRep π) S).val.map (fun C => (C.card : ℝ) / (k : ℝ))))) -
          g (descRank ((cyclesOf ρ).val.map (fun D => ∑ i ∈ D, sortAsc wb i))))
      else 0
    have hdiff_eq : ∀ π, H_m k m g₀ π - c = (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, Δ π S := by
      intro π
      rw [← H_m_blockRep_eq g π, H_m_eq_avg_subset_descRank hk1 hmk g (blockRep π)]
      dsimp only [c, Δ]
      rw [← mul_sub, ← sum_sub_distrib]; congr 1
      refine sum_congr rfl fun S _ => ?_
      split_ifs with hS
      · rw [← unifK_sub]
      · ring
    have hcs_S : ∀ π, (H_m k m g₀ π - c) ^ 2 ≤
        (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, (Δ π S) ^ 2 := by
      intro π; rw [hdiff_eq π, mul_pow]
      have hcs := sq_sum_le_card_mul_sum_sq (s := subsetsK k m) (f := Δ π)
      rw [card_subsetsK] at hcs
      have hc0 : (k.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hmk))
      calc (1 / (k.choose m : ℝ)) ^ 2 * (∑ S ∈ subsetsK k m, Δ π S) ^ 2
          ≤ (1 / (k.choose m : ℝ)) ^ 2 * ((k.choose m : ℝ) * ∑ S ∈ subsetsK k m, (Δ π S) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = _ := by field_simp [hc0]
    -- Bound (Δ π S)^2 on every (π, S)
    have hΔ_sq : ∀ π S, S ∈ subsetsK k m → (Δ π S) ^ 2 ≤
        (if ∃ hS : S.card = m, ¬ AllBoxesHit k m S hS then (4 : ℝ) else 0) +
        (if (m : ℝ) ^ (1 / 16 : ℝ) < ((hitCycles (blockRep π) S).card : ℝ) then (4 : ℝ) else 0) +
        3 * (uncutMass (blockRep π) S) ^ 2 +
        18 / (m : ℝ) ^ 2 +
        (4 / (m : ℝ) ^ 2) * (if hS : S.card = m then
          ∑ q ∈ Finset.univ.filter (isFirstPt (blockRep π) S hS),
            ((max 0 ((m : ℝ) * (inArc (blockRep π) S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ) - R_cut m)) ^ 2 +
             (max 0 (bVec S hS q - R_cut m)) ^ 2)
        else 0) := by
      intro π S hSk
      have hS : S.card = m := (mem_filter.mp hSk).2
      have htriv : (Δ π S) ^ 2 ≤ 4 := by
        have hle : |Δ π S| ≤ 2 := by
          simp only [Δ, hS, ↓reduceDIte]
          have hpt : ∀ x y : ℕ → ℝ, |g x - g y| ≤ 2 := fun x y => by
            have h1 := abs_le.mp (hg.1 x); have h2 := abs_le.mp (hg.1 y)
            rw [abs_le]; constructor <;> linarith
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · calc (-2 : ℝ) = unifK m (fun _ => (-2 : ℝ)) := (unifK_const m _).symm
              _ ≤ _ := unifK_mono fun _ => (abs_le.mp (hpt _ _)).1
          · calc _ ≤ unifK m (fun _ => (2 : ℝ)) := unifK_mono fun _ => (abs_le.mp (hpt _ _)).2
              _ = 2 := unifK_const m 2
        calc (Δ π S) ^ 2 = |Δ π S| ^ 2 := (sq_abs _).symm
          _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
          _ = 4 := by norm_num
      have hnn_rest : 0 ≤ 3 * (uncutMass (blockRep π) S) ^ 2 + 18 / (m : ℝ) ^ 2 +
          (4 / (m : ℝ) ^ 2) * (if hS : S.card = m then
            ∑ q ∈ Finset.univ.filter (isFirstPt (blockRep π) S hS),
              ((max 0 ((m : ℝ) * (inArc (blockRep π) S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ) - R_cut m)) ^ 2 +
               (max 0 (bVec S hS q - R_cut m)) ^ 2)
          else 0) := by
        have hsum_nn : 0 ≤ if hS : S.card = m then
            ∑ q ∈ Finset.univ.filter (isFirstPt (blockRep π) S hS),
              ((max 0 ((m : ℝ) * (inArc (blockRep π) S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ) - R_cut m)) ^ 2 +
               (max 0 (bVec S hS q - R_cut m)) ^ 2)
          else 0 := by
          simp only [hS, ↓reduceDIte]
          exact sum_nonneg fun _ _ => by positivity
        positivity
      by_cases hbad1 : ¬ AllBoxesHit k m S hS
      · have h1 : ∃ hS' : S.card = m, ¬ AllBoxesHit k m S hS' := ⟨hS, hbad1⟩
        simp only [h1, ↓reduceIte]
        have : 0 ≤ if (m : ℝ) ^ (1 / 16 : ℝ) < ((hitCycles (blockRep π) S).card : ℝ) then (4 : ℝ) else 0 := by
          split_ifs <;> norm_num
        linarith
      · by_cases hbad2 : (m : ℝ) ^ (1 / 16 : ℝ) < ((hitCycles (blockRep π) S).card : ℝ)
        · simp only [hbad2, ↓reduceIte]
          have : 0 ≤ if ∃ hS : S.card = m, ¬ AllBoxesHit k m S hS then (4 : ℝ) else 0 := by
            split_ifs <;> norm_num
          linarith
        · push Not at hbad1 hbad2
          have hgood := H_m_L2_good_sq hm256 hkm g hg π S hS hbad1 hbad2
          have hΔ_good : (Δ π S) ^ 2 ≤ 3 * (uncutMass (blockRep π) S) ^ 2 + 18 / (m : ℝ) ^ 2 +
              (4 / (m : ℝ) ^ 2) * (if hS : S.card = m then
                ∑ q ∈ Finset.univ.filter (isFirstPt (blockRep π) S hS),
                  ((max 0 ((m : ℝ) * (inArc (blockRep π) S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ) - R_cut m)) ^ 2 +
                   (max 0 (bVec S hS q - R_cut m)) ^ 2)
              else 0) := by
            simp only [Δ, hS, ↓reduceDIte]; exact hgood
          have hbad1_nn : 0 ≤ if ∃ hS : S.card = m, ¬ AllBoxesHit k m S hS then (4 : ℝ) else 0 := by
            split_ifs <;> norm_num
          have hbad2_nn : 0 ≤ if (m : ℝ) ^ (1 / 16 : ℝ) < ((hitCycles (blockRep π) S).card : ℝ) then (4 : ℝ) else 0 := by
            split_ifs <;> norm_num
          linarith
    -- Average hΔ_sq over S ∈ subsetsK k m and π ∈ Sym(k)
    have havg_π : ∀ π, (H_m k m g₀ π - c) ^ 2 ≤
        4 * ((((subsetsK k m).filter (fun S => ∃ hS : S.card = m, ¬ AllBoxesHit k m S hS)).card : ℝ) / (k.choose m : ℝ)) +
        4 * ((1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
          if (m : ℝ) ^ (1 / 16 : ℝ) < ((hitCycles (blockRep π) S).card : ℝ) then (1 : ℝ) else 0) +
        3 * ((1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m, (uncutMass (blockRep π) S) ^ 2) +
        18 / (m : ℝ) ^ 2 +
        (4 / (m : ℝ) ^ 2) * ((1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
          if hS : S.card = m then
            ∑ q ∈ Finset.univ.filter (isFirstPt (blockRep π) S hS),
              ((max 0 ((m : ℝ) * (inArc (blockRep π) S ((S.orderEmbOfFin hS) q) : ℝ) / (k : ℝ) - R_cut m)) ^ 2 +
               (max 0 (bVec S hS q - R_cut m)) ^ 2)
          else 0) := by
      intro π
      refine (hcs_S π).trans ((mul_le_mul_of_nonneg_left (sum_le_sum fun S hS => hΔ_sq π S hS) (by positivity)).trans (le_of_eq ?_))
      have hc0 : (k.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hmk))
      simp_rw [sum_add_distrib, ← mul_sum, sum_const, card_subsetsK, nsmul_eq_mul]
      have h4_1 : ∑ S ∈ subsetsK k m, (if ∃ hS : S.card = m, ¬ AllBoxesHit k m S hS then (4 : ℝ) else 0) =
          4 * (((subsetsK k m).filter (fun S => ∃ hS : S.card = m, ¬ AllBoxesHit k m S hS)).card : ℝ) := by
        have : ∀ S, (if ∃ hS : S.card = m, ¬ AllBoxesHit k m S hS then (4 : ℝ) else 0) =
            4 * (if ∃ hS : S.card = m, ¬ AllBoxesHit k m S hS then (1 : ℝ) else 0) :=
          fun _ => by split_ifs <;> norm_num
        simp_rw [this, ← mul_sum, sum_boole]
      have h4_2 : ∑ S ∈ subsetsK k m,
          (if (m : ℝ) ^ (1 / 16 : ℝ) < ((hitCycles (blockRep π) S).card : ℝ) then (4 : ℝ) else 0) =
          4 * ∑ S ∈ subsetsK k m,
            (if (m : ℝ) ^ (1 / 16 : ℝ) < ((hitCycles (blockRep π) S).card : ℝ) then (1 : ℝ) else 0) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by split_ifs <;> norm_num
      rw [h4_1, h4_2]
      field_simp [hc0]
    have huncut_br : unifK k (fun π => (1 / (k.choose m : ℝ)) * ∑ S ∈ subsetsK k m,
        (uncutMass (blockRep π) S) ^ 2) ≤ 12 / (m : ℝ) ^ 2 := by
      have hinv : ∀ π, ∑ S ∈ subsetsK k m, (uncutMass (blockRep π) S) ^ 2 =
          ∑ S ∈ subsetsK k m, (uncutMass π S) ^ 2 := fun π => by
        set φ := Classical.choose (exists_conj_isBlockCyclic π)
        refine sum_bij (fun S _ => S.image φ)
          (fun S hS => mem_filter.mpr ⟨mem_univ _, by
            rw [card_image_of_injective _ φ.injective]; exact (mem_filter.mp hS).2⟩)
          (fun _ _ _ _ h => image_injective φ.injective h)
          (fun T hT => ⟨T.image (⇑φ⁻¹), mem_filter.mpr ⟨mem_univ _, by
            rw [card_image_of_injective _ φ⁻¹.injective]; exact (mem_filter.mp hT).2⟩, by
            ext x; simp only [mem_image]
            exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [Perm.inv_def] using hz,
              fun hx => ⟨φ⁻¹ x, ⟨x, hx, rfl⟩, by simp [Perm.inv_def]⟩⟩⟩)
          (fun S _ => by rw [uncutMass_blockRep π S])
      simp_rw [hinv]; exact exp_uncut_sq_le hm1 hmk
    have hm4_le_m2 : (1 : ℝ) / (m : ℝ) ^ 4 ≤ 1 / (m : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hmpos)
        (by have hm_r1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
            calc (m : ℝ) ^ 2 = (m : ℝ) ^ 2 * 1 := by ring
              _ ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
              _ = (m : ℝ) ^ 4 := by ring)
    have hE_all := unifK_mono havg_π
    rw [unifK_add, unifK_add, unifK_add, unifK_add,
      unifK_const, unifK_smul k 4, unifK_smul k 3, unifK_const, unifK_smul k (4 / (m : ℝ) ^ 2)] at hE_all
    have hb1 := hgap_bd k m hm256 hkm
    have hb2 := hM_bd k m hm256 hkm
    have hb3 := exp_firstPt_tails_le hm256 hkm
    have hgap2 : C_gap / (m : ℝ) ^ 4 ≤ C_gap / (m : ℝ) ^ 2 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hm4_le_m2 (le_of_lt hCgap_pos)
    have hM2 : C_M / (m : ℝ) ^ 4 ≤ C_M / (m : ℝ) ^ 2 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hm4_le_m2 (le_of_lt hCM_pos)
    have hfin : unifK k (fun π => (H_m k m f π) ^ 2) ≤
        (54 + 4 * (256 * Real.exp 1 * 201 ^ 2) + 4 * (C_gap + C_M)) / (m : ℝ) ^ 2 := by
      have hsub1 : (4 / (m : ℝ) ^ 2) * (256 * Real.exp 1 * 201 ^ 2) =
          (4 * (256 * Real.exp 1 * 201 ^ 2)) / (m : ℝ) ^ 2 := by ring
      have hsub2 : 4 * (C_gap / (m : ℝ) ^ 2) + 4 * (C_M / (m : ℝ) ^ 2) + 3 * (12 / (m : ℝ) ^ 2) +
          18 / (m : ℝ) ^ 2 + (4 * (256 * Real.exp 1 * 201 ^ 2)) / (m : ℝ) ^ 2 =
          (54 + 4 * (256 * Real.exp 1 * 201 ^ 2) + 4 * (C_gap + C_M)) / (m : ℝ) ^ 2 := by ring
      have htail_m := mul_le_mul_of_nonneg_left hb3 (by positivity : 0 ≤ 4 / (m : ℝ) ^ 2)
      linarith
    exact hfin.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-! ### Spectral Projection `projLe` and Shell Sum -/

private noncomputable def projLe (k : ℕ) (θ : ℝ) (f : Perm (Fin k) → ℝ) (π : Perm (Fin k)) : ℝ :=
  Real.sqrt (k.factorial : ℝ) *
    ∑ i : Perm (Fin k), if eigVal k i ≤ θ then specCoeff k f i * (eigBasis k i).ofLp π else 0

private lemma specCoeff_projLe (k : ℕ) (θ : ℝ) (f : Perm (Fin k) → ℝ) (j : Perm (Fin k)) :
    specCoeff k (projLe k θ f) j = if eigVal k j ≤ θ then specCoeff k f j else 0 := by
  conv_lhs => unfold specCoeff
  have hvec : WithLp.toLp 2 (projLe k θ f) =
      Real.sqrt (k.factorial : ℝ) • ∑ i : Perm (Fin k),
        (if eigVal k i ≤ θ then specCoeff k f i else 0) • eigBasis k i := by
    ext π
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, projLe]
    congr 1; exact sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [hvec, real_inner_smul_right, inner_sum]
  simp_rw [real_inner_smul_right, orthonormal_iff_ite.mp (eigBasis k).orthonormal j]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  have hsq : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
  field_simp [hsq]

private lemma specCoeff_H_m_eigBasis_eq_zero {k m : ℕ} {i j : Perm (Fin k)}
    (hne : eigVal k i ≠ eigVal k j) :
    specCoeff k (H_m k m (eigBasis k i).ofLp) j = 0 := by
  have h1 : unifK k (fun π => (eigBasis k j).ofLp π * K_op k (H_m k m (eigBasis k i).ofLp) π) =
      (1 - eigVal k i) * unifK k (fun π => (eigBasis k j).ofLp π * H_m k m (eigBasis k i).ofLp π) := by
    rw [← H_m_comm_K_op, K_op_eigBasis, H_m_smul]
    have hrw : (fun π => (eigBasis k j).ofLp π * ((1 - eigVal k i) * H_m k m (eigBasis k i).ofLp π)) =
        fun π => (1 - eigVal k i) * ((eigBasis k j).ofLp π * H_m k m (eigBasis k i).ofLp π) := by
      ext π; ring
    rw [hrw, unifK_smul]
  have h2 : unifK k (fun π => (eigBasis k j).ofLp π * K_op k (H_m k m (eigBasis k i).ofLp) π) =
      (1 - eigVal k j) * unifK k (fun π => (eigBasis k j).ofLp π * H_m k m (eigBasis k i).ofLp π) := by
    rw [K_op_self_adjoint, K_op_eigBasis]
    have hrw : (fun π => ((1 - eigVal k j) * (eigBasis k j).ofLp π) * H_m k m (eigBasis k i).ofLp π) =
        fun π => (1 - eigVal k j) * ((eigBasis k j).ofLp π * H_m k m (eigBasis k i).ofLp π) := by
      ext π; ring
    rw [hrw, unifK_smul]
  have hz : unifK k (fun π => (eigBasis k j).ofLp π * H_m k m (eigBasis k i).ofLp π) = 0 := by
    have hdiff : (eigVal k j - eigVal k i) *
        unifK k (fun π => (eigBasis k j).ofLp π * H_m k m (eigBasis k i).ofLp π) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne.symm)
  rw [inner_unifK_eq] at hz
  have hpos : (1 / (k.factorial : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hin : inner ℝ (eigBasis k j) (WithLp.toLp 2 (H_m k m (eigBasis k i).ofLp)) = 0 :=
    (mul_eq_zero.mp hz).resolve_left hpos
  unfold specCoeff; rw [hin, mul_zero]

private lemma specCoeff_H_m_expand (k m : ℕ) (h : Perm (Fin k) → ℝ) (j : Perm (Fin k)) :
    specCoeff k (H_m k m h) j =
      Real.sqrt (k.factorial : ℝ) * ∑ i : Perm (Fin k),
        specCoeff k h i * specCoeff k (H_m k m (eigBasis k i).ofLp) j := by
  have hdecomp : h = fun π => Real.sqrt (k.factorial : ℝ) *
      ∑ i : Perm (Fin k), specCoeff k h i * (eigBasis k i).ofLp π := by
    ext π
    have hrepr := (eigBasis k).sum_repr' (WithLp.toLp 2 h)
    have hπ := congrFun (congrArg WithLp.ofLp hrepr.symm) π
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hπ
    rw [hπ, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold specCoeff
    have hsq : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
    field_simp [hsq]
  have hH_sum : ∀ (s : Finset (Perm (Fin k))) (F : Perm (Fin k) → Perm (Fin k) → ℝ),
      H_m k m (fun π => ∑ i ∈ s, F i π) = fun π => ∑ i ∈ s, H_m k m (F i) π := by
    intro s F; ext π; unfold H_m
    rw [← mul_sum]; congr 1
    calc ∑ ι : Fin m ↪ Fin k, ∑ ρ : Perm (Fin m), ∑ i ∈ s, F i (π * embedPerm ι ρ)
        = ∑ ι : Fin m ↪ Fin k, ∑ i ∈ s, ∑ ρ : Perm (Fin m), F i (π * embedPerm ι ρ) :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ i ∈ s, ∑ ι : Fin m ↪ Fin k, ∑ ρ : Perm (Fin m), F i (π * embedPerm ι ρ) :=
          sum_comm
  have hH_eq : H_m k m h = fun π => Real.sqrt (k.factorial : ℝ) *
      ∑ i : Perm (Fin k), specCoeff k h i * H_m k m (eigBasis k i).ofLp π := by
    conv_lhs => rw [hdecomp, H_m_smul, hH_sum]
    ext π; congr 1; exact sum_congr rfl fun i _ => congrFun (H_m_smul k m _ _) π
  have hvec : WithLp.toLp 2 (H_m k m h) =
      Real.sqrt (k.factorial : ℝ) • ∑ i : Perm (Fin k),
        specCoeff k h i • WithLp.toLp 2 (H_m k m (eigBasis k i).ofLp) := by
    ext π
    rw [hH_eq]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
  conv_lhs => unfold specCoeff
  rw [hvec, real_inner_smul_right, inner_sum]
  simp_rw [real_inner_smul_right]
  have hsq : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
  rw [← mul_assoc, one_div_mul_cancel hsq, one_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change specCoeff k h i * inner ℝ (eigBasis k j) (WithLp.toLp 2 (H_m k m (eigBasis k i).ofLp)) =
    Real.sqrt (k.factorial : ℝ) * (specCoeff k h i *
      ((1 / Real.sqrt (k.factorial : ℝ)) *
        inner ℝ (eigBasis k j) (WithLp.toLp 2 (H_m k m (eigBasis k i).ofLp))))
  field_simp [hsq]

private lemma fun_eq_of_unifK_sq_zero {k : ℕ} {u v : Perm (Fin k) → ℝ}
    (h : unifK k (fun π => (u π - v π) ^ 2) = 0) : u = v := by
  ext π; by_contra hne
  have hpos : 0 < (1 / (k.factorial : ℝ)) * (u π - v π) ^ 2 :=
    mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hle : (1 / (k.factorial : ℝ)) * (u π - v π) ^ 2 ≤
      unifK k (fun τ => (u τ - v τ) ^ 2) := by
    unfold unifK
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun τ : Perm (Fin k) => (u τ - v τ) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ π)) (by positivity)
  linarith

private lemma projLe_comm_H_m (k m : ℕ) (θ : ℝ) (f : Perm (Fin k) → ℝ) :
    H_m k m (projLe k θ f) = projLe k θ (H_m k m f) := by
  have hcoeff : ∀ j : Perm (Fin k),
      specCoeff k (H_m k m (projLe k θ f)) j = specCoeff k (projLe k θ (H_m k m f)) j := by
    intro j
    rw [specCoeff_projLe, specCoeff_H_m_expand k m (projLe k θ f) j, specCoeff_H_m_expand k m f j]
    simp_rw [specCoeff_projLe]
    split_ifs with hj
    · congr 1; refine sum_congr rfl fun i _ => ?_
      by_cases hi : eigVal k i ≤ θ
      · simp [hi]
      · simp only [hi, ↓reduceIte, zero_mul]
        rw [specCoeff_H_m_eigBasis_eq_zero (ne_of_gt (lt_of_le_of_lt hj (lt_of_not_ge hi))), mul_zero]
    · have hz : ∀ i : Perm (Fin k),
          (if eigVal k i ≤ θ then specCoeff k f i else 0) *
            specCoeff k (H_m k m (eigBasis k i).ofLp) j = 0 := fun i => by
        split_ifs with hi
        · rw [specCoeff_H_m_eigBasis_eq_zero (ne_of_lt (lt_of_le_of_lt hi (lt_of_not_ge hj))), mul_zero]
        · ring
      simp [hz]
  have hdiff_zero : unifK k (fun π => (H_m k m (projLe k θ f) π - projLe k θ (H_m k m f) π) ^ 2) = 0 := by
    rw [unifK_sq_eq_sum_specCoeff_sq]
    refine sum_eq_zero fun j _ => ?_
    have hsc : specCoeff k (fun π => H_m k m (projLe k θ f) π - projLe k θ (H_m k m f) π) j =
        specCoeff k (H_m k m (projLe k θ f)) j - specCoeff k (projLe k θ (H_m k m f)) j := by
      unfold specCoeff
      have : WithLp.toLp 2 (fun π => H_m k m (projLe k θ f) π - projLe k θ (H_m k m f) π) =
          WithLp.toLp 2 (H_m k m (projLe k θ f)) - WithLp.toLp 2 (projLe k θ (H_m k m f)) := rfl
      rw [this, inner_sub_right]; ring
    rw [hsc, hcoeff j, sub_self, zero_pow (by norm_num)]
  exact fun_eq_of_unifK_sq_zero hdiff_zero

private lemma eigVal_le_two {k : ℕ} (hk : 1 ≤ k) (i : Perm (Fin k)) : eigVal k i ≤ 2 := by
  have hdir := unifK_dirichlet_eq_sum_specCoeff_sq k (eigBasis k i).ofLp
  have hcoeff : ∀ j : Perm (Fin k),
      specCoeff k (eigBasis k i).ofLp j =
        if j = i then 1 / Real.sqrt (k.factorial : ℝ) else 0 := fun j => by
    unfold specCoeff
    change (1 / Real.sqrt (k.factorial : ℝ)) * inner ℝ (eigBasis k j) (eigBasis k i) = _
    rw [orthonormal_iff_ite.mp (eigBasis k).orthonormal j i]
    split_ifs <;> simp
  simp_rw [hcoeff] at hdir
  simp only [ite_pow, zero_pow (by norm_num : 2 ≠ 0), ite_mul, zero_mul,
    Finset.sum_ite_eq', mem_univ, ite_true] at hdir
  have hsq_eq : unifK k (fun π => ((eigBasis k i).ofLp π) ^ 2) =
      (1 / Real.sqrt (k.factorial : ℝ)) ^ 2 := by
    rw [unifK_sq_eq_sum_specCoeff_sq]
    simp_rw [hcoeff]
    simp only [ite_pow, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_ite_eq', mem_univ, ite_true]
  have hle : unifK k (fun π => (eigBasis k i).ofLp π *
      ((eigBasis k i).ofLp π - K_op k (eigBasis k i).ofLp π)) ≤
      2 * unifK k (fun π => ((eigBasis k i).ofLp π) ^ 2) := by
    rw [dirichlet_eq_half_sq_avg hk]
    have hpt : ∀ π, (1 / (k : ℝ) ^ 2) * ∑ a : Fin k, ∑ b : Fin k,
        ((eigBasis k i).ofLp π - (eigBasis k i).ofLp (π * swap a b)) ^ 2 ≤
        (2 / (k : ℝ) ^ 2) * ∑ a : Fin k, ∑ b : Fin k,
          (((eigBasis k i).ofLp π) ^ 2 + ((eigBasis k i).ofLp (π * swap a b)) ^ 2) := fun π => by
      have : (2 / (k : ℝ) ^ 2) * ∑ a : Fin k, ∑ b : Fin k,
          (((eigBasis k i).ofLp π) ^ 2 + ((eigBasis k i).ofLp (π * swap a b)) ^ 2) =
          (1 / (k : ℝ) ^ 2) * ∑ a : Fin k, ∑ b : Fin k,
            2 * (((eigBasis k i).ofLp π) ^ 2 + ((eigBasis k i).ofLp (π * swap a b)) ^ 2) := by
        simp_rw [← mul_sum]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ => by
        nlinarith [sq_nonneg ((eigBasis k i).ofLp π + (eigBasis k i).ofLp (π * swap a b))]) (by positivity)
    have hE := unifK_mono hpt
    have hrhs : unifK k (fun π => (2 / (k : ℝ) ^ 2) * ∑ a : Fin k, ∑ b : Fin k,
        (((eigBasis k i).ofLp π) ^ 2 + ((eigBasis k i).ofLp (π * swap a b)) ^ 2)) =
        4 * unifK k (fun π => ((eigBasis k i).ofLp π) ^ 2) := by
      rw [unifK_smul, unifK_sum]
      have hinner : ∀ a : Fin k, unifK k (fun π => ∑ b : Fin k,
          (((eigBasis k i).ofLp π) ^ 2 + ((eigBasis k i).ofLp (π * swap a b)) ^ 2)) =
          (k : ℝ) * (2 * unifK k (fun π => ((eigBasis k i).ofLp π) ^ 2)) := fun a => by
        rw [unifK_sum]
        have hterm : ∀ b : Fin k, unifK k (fun π =>
            ((eigBasis k i).ofLp π) ^ 2 + ((eigBasis k i).ofLp (π * swap a b)) ^ 2) =
            2 * unifK k (fun π => ((eigBasis k i).ofLp π) ^ 2) := fun b => by
          rw [unifK_add]
          have hsw := unifK_mul_right k (swap a b) (fun π => ((eigBasis k i).ofLp π) ^ 2)
          dsimp only at hsw; rw [hsw]; ring
        rw [sum_congr rfl fun b _ => hterm b, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [sum_congr rfl fun a _ => hinner a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk0]; ring
    linarith
  rw [hdir, hsq_eq] at hle
  have hpos : 0 < (1 / Real.sqrt (k.factorial : ℝ)) ^ 2 := by
    have : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k); positivity
  nlinarith

private lemma spectral_mass_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (k : ℕ), 100000 ≤ k →
        ∀ g : (ℕ → ℝ) → ℝ, bl g →
          let f : Perm (Fin k) → ℝ := fun π => g (ranksK k π) - unifK k (fun τ => g (ranksK k τ))
          let M_max := Nat.floor ((k : ℝ) ^ (1 / 5 : ℝ))
          ∀ θ : ℝ, 1 / (8 * (M_max : ℝ)) ≤ θ →
            ∑ i : Perm (Fin k), (if eigVal k i ≤ θ then (specCoeff k f i) ^ 2 else 0) ≤ C₁ * θ ^ 2 := by
  obtain ⟨C_H, hCH_pos, hH_bd⟩ := H_m_L2_bound
  refine ⟨max (1024 * C_H) 256, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro k hk g hg f M_max θ hθ
  have hk2 : 2 ≤ k := by omega
  have hM_ge10 : 10 ≤ M_max := by
    have h1 : (10 : ℝ) ≤ (k : ℝ) ^ (1 / 5 : ℝ) := by
      have hk_r : (10 : ℝ) ^ (5 : ℕ) ≤ (k : ℝ) := by
        have : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith [show (10 : ℝ) ^ (5 : ℕ) = 100000 by norm_num]
      calc (10 : ℝ) = ((10 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (k : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hk_r (by positivity)
    exact Nat.le_floor h1
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by
    have : (0 : ℝ) < (M_max : ℝ) := Nat.cast_pos.mpr (by omega); positivity) hθ
  by_cases hθ_big : 1 / 8 < θ
  · have hsum_le : ∑ i : Perm (Fin k), (if eigVal k i ≤ θ then (specCoeff k f i) ^ 2 else 0) ≤
        unifK k (fun π => (f π) ^ 2) := by
      rw [unifK_sq_eq_sum_specCoeff_sq]
      exact sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact sq_nonneg _
    have hf4 : unifK k (fun π => (f π) ^ 2) ≤ 4 := by
      have hpt : ∀ π, (f π) ^ 2 ≤ 4 := fun π => by
        have h1 := abs_le.mp (hg.1 (ranksK k π))
        have h2 : |unifK k (fun τ => g (ranksK k τ))| ≤ 1 := by
          rw [abs_le]
          exact ⟨by have := unifK_mono (k := k) (fun τ => (abs_le.mp (hg.1 (ranksK k τ))).1); rwa [unifK_const] at this,
                 by have := unifK_mono (k := k) (fun τ => (abs_le.mp (hg.1 (ranksK k τ))).2); rwa [unifK_const] at this⟩
        rw [abs_le] at h2; dsimp [f]; nlinarith
      exact (unifK_mono hpt).trans (le_of_eq (unifK_const k 4))
    have h4 : (4 : ℝ) ≤ 256 * θ ^ 2 := by nlinarith
    exact hsum_le.trans (hf4.trans (h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg θ))))
  · push Not at hθ_big
    let m := Nat.floor (1 / (8 * θ))
    have hm1 : 1 ≤ m := Nat.le_floor (by push_cast; rw [le_div_iff₀ (by positivity)]; linarith)
    have hm_le_M : m ≤ M_max := Nat.floor_le_of_le (by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ (by
        have : (0 : ℝ) < (M_max : ℝ) := Nat.cast_pos.mpr (by omega); positivity)).mp hθ
      linarith)
    have hm5 : m ^ 5 ≤ k := by
      have h1 : (m : ℝ) ≤ (k : ℝ) ^ (1 / 5 : ℝ) :=
        (Nat.cast_le.mpr hm_le_M).trans (Nat.floor_le (by positivity))
      have h2 : (m : ℝ) ^ 5 ≤ (k : ℝ) := by
        calc (m : ℝ) ^ 5 = (m : ℝ) ^ (5 : ℝ) := (Real.rpow_natCast _ 5).symm
          _ ≤ ((k : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
          _ = (k : ℝ) := by rw [← Real.rpow_mul (Nat.cast_nonneg k)]; norm_num
      exact_mod_cast h2
    have hmk : m ≤ k := le_trans (le_self_pow₀ (by omega) (by norm_num)) hm5
    have hm_le : (m : ℝ) ≤ 1 / (8 * θ) := Nat.floor_le (by positivity)
    have hm_ge : 1 / (16 * θ) ≤ (m : ℝ) := by
      have hlt := Nat.lt_floor_add_one (1 / (8 * θ))
      have h1 : (1 : ℝ) ≤ 1 / (8 * θ) := by rw [le_div_iff₀ (by positivity)]; linarith
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm1
      have h2 : 1 / (8 * θ) ≤ 2 * (m : ℝ) := by linarith
      have h3 : 1 / (16 * θ) = (1 / (8 * θ)) / 2 := by ring
      linarith
    set u := projLe k θ f
    have hu_sq : unifK k (fun π => (u π) ^ 2) =
        ∑ i : Perm (Fin k), (if eigVal k i ≤ θ then (specCoeff k f i) ^ 2 else 0) := by
      rw [unifK_sq_eq_sum_specCoeff_sq]
      exact sum_congr rfl fun i _ => by rw [specCoeff_projLe]; split_ifs <;> simp
    have hdir_u : unifK k (fun π => u π * (u π - K_op k u π)) ≤ θ * unifK k (fun π => (u π) ^ 2) := by
      rw [unifK_dirichlet_eq_sum_specCoeff_sq, hu_sq, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [specCoeff_projLe]
      split_ifs with hi
      · rw [mul_comm θ]; exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
      · simp
    have hQ36 := (H_m_dirichlet_le hk2 hm1 hmk u).2
    have hHu_le : unifK k (fun π => (H_m k m u π) ^ 2) ≤ unifK k (fun π => (H_m k m f π) ^ 2) := by
      rw [projLe_comm_H_m, unifK_sq_eq_sum_specCoeff_sq, unifK_sq_eq_sum_specCoeff_sq]
      exact sum_le_sum fun i _ => by
        rw [specCoeff_projLe]; split_ifs
        · exact le_rfl
        · rw [zero_pow (by norm_num)]; exact sq_nonneg _
    have hdirect : (3 / 4 : ℝ) * unifK k (fun π => (u π) ^ 2) ≤
        unifK k (fun π => u π * (u π - H_m k m u π)) + unifK k (fun π => (H_m k m u π) ^ 2) := by
      have hpt : ∀ π, (3 / 4 : ℝ) * (u π) ^ 2 ≤ u π * (u π - H_m k m u π) + (H_m k m u π) ^ 2 :=
        fun π => by nlinarith [sq_nonneg ((1 / 2 : ℝ) * u π - H_m k m u π)]
      have h := unifK_mono hpt
      rwa [unifK_smul, unifK_add] at h
    have h2mθ : 2 * (m : ℝ) * θ ≤ 1 / 4 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * θ)).mp hm_le; linarith
    have hu_nn : 0 ≤ unifK k (fun π => (u π) ^ 2) := unifK_nonneg fun _ => sq_nonneg _
    have hQ36_u : unifK k (fun π => u π * (u π - H_m k m u π)) ≤ (1 / 4 : ℝ) * unifK k (fun π => (u π) ^ 2) := by
      calc unifK k (fun π => u π * (u π - H_m k m u π))
          ≤ 2 * (m : ℝ) * unifK k (fun π => u π * (u π - K_op k u π)) := hQ36
        _ ≤ 2 * (m : ℝ) * (θ * unifK k (fun π => (u π) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdir_u (by positivity)
        _ = (2 * (m : ℝ) * θ) * unifK k (fun π => (u π) ^ 2) := by ring
        _ ≤ (1 / 4 : ℝ) * unifK k (fun π => (u π) ^ 2) := mul_le_mul_of_nonneg_right h2mθ hu_nn
    have hHf_bd := hH_bd k m hm1 hm5 g hg
    have hu_le : unifK k (fun π => (u π) ^ 2) ≤ 2 * C_H / (m : ℝ) ^ 2 := by
      have hhalf : (1 / 2 : ℝ) * unifK k (fun π => (u π) ^ 2) ≤ C_H / (m : ℝ) ^ 2 := by linarith
      have h2 : 2 * (C_H / (m : ℝ) ^ 2) = 2 * C_H / (m : ℝ) ^ 2 := by ring
      linarith
    rw [← hu_sq]
    calc unifK k (fun π => (u π) ^ 2) ≤ 2 * C_H / (m : ℝ) ^ 2 := hu_le
      _ ≤ 2 * C_H / (1 / (16 * θ)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) hm_ge 2)
      _ = 512 * C_H * θ ^ 2 := by field_simp [ne_of_gt hθ_pos]; ring
      _ ≤ 1024 * C_H * θ ^ 2 := by nlinarith [sq_nonneg θ]
      _ ≤ max (1024 * C_H) 256 * θ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg θ)

theorem covK_upper_bound :
    ∃ C_hi : ℝ, ∃ K₀ : ℕ, 0 < C_hi ∧ 16 ≤ K₀ ∧
      ∀ (k : ℕ) (s η : ℝ), K₀ ≤ k → 0 ≤ s → s ≤ (k : ℝ) ^ (1 / 5 : ℝ) →
        (1 / 4 : ℝ) ≤ η → η ≤ 1 →
        ∀ g, bl g → covK k s η g ≤ C_hi / (1 + s) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hspec⟩ := spectral_mass_le
  refine ⟨max (45 * C₁) 36, 100000, lt_of_lt_of_le (by norm_num) (le_max_right _ _), by norm_num, ?_⟩
  intro k s η hk hs0 hs_le hη_lo hη_hi g hg
  -- Reduce η ∈ [1/4, 1] to η = 1 via g_η(x) = g(η • x)
  let gη : (ℕ → ℝ) → ℝ := fun x => g (fun i => η * x i)
  have hgη : bl gη := by
    refine ⟨fun x => hg.1 _, fun x y a hxy => hg.2 _ _ a fun i => ?_⟩
    have h1 : η * x i - η * y i = η * (x i - y i) := by ring
    rw [h1, abs_mul, abs_of_nonneg (by linarith)]
    calc η * |x i - y i| ≤ 1 * a := mul_le_mul hη_hi (hxy i) (abs_nonneg _) (by norm_num)
      _ = a := one_mul a
  have hcov_eq : covK k s η g = covK k s 1 gη := by
    unfold covK; simp [gη]
  rw [hcov_eq]
  have hk1 : 1 ≤ k := by omega
  rw [covK_eq_inner_centered hk1, unifK_P_t_inner_eq_sum_specCoeff_sq]
  let f : Perm (Fin k) → ℝ := fun π => gη (ranksK k π) - unifK k (fun τ => gη (ranksK k τ))
  have hf_eq : (fun π => gη (fun i => 1 * ranksK k π i) - unifK k (fun τ => gη (fun i => 1 * ranksK k τ i))) = f := by
    ext π; simp [f]
  rw [hf_eq]
  by_cases hs2 : s ≤ 2
  · have hle : ∑ i : Perm (Fin k), (specCoeff k f i) ^ 2 * Real.exp (-s * eigVal k i) ≤
        unifK k (fun π => (f π) ^ 2) := by
      rw [unifK_sq_eq_sum_specCoeff_sq]
      refine sum_le_sum fun i _ => ?_
      have hexp : Real.exp (-s * eigVal k i) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [eigVal_nonneg k i])
      exact mul_le_of_le_one_right (sq_nonneg _) hexp
    have hf4 : unifK k (fun π => (f π) ^ 2) ≤ 4 := by
      have hpt : ∀ π, (f π) ^ 2 ≤ 4 := fun π => by
        have h1 := abs_le.mp (hgη.1 (ranksK k π))
        have h2 : |unifK k (fun τ => gη (ranksK k τ))| ≤ 1 := by
          rw [abs_le]
          exact ⟨by have := unifK_mono (k := k) (fun τ => (abs_le.mp (hgη.1 (ranksK k τ))).1); rwa [unifK_const] at this,
                 by have := unifK_mono (k := k) (fun τ => (abs_le.mp (hgη.1 (ranksK k τ))).2); rwa [unifK_const] at this⟩
        rw [abs_le] at h2; dsimp [f]; nlinarith
      exact (unifK_mono hpt).trans (le_of_eq (unifK_const k 4))
    have h4 : (4 : ℝ) ≤ 36 / (1 + s) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    exact hle.trans (hf4.trans (h4.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))))
  · push Not at hs2
    have hspos : 0 < s := by linarith
    let M_max := Nat.floor ((k : ℝ) ^ (1 / 5 : ℝ))
    have hM_ge10 : 10 ≤ M_max := by
      have h1 : (10 : ℝ) ≤ (k : ℝ) ^ (1 / 5 : ℝ) := by
        have hk_r : (10 : ℝ) ^ (5 : ℕ) ≤ (k : ℝ) := by
          have : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith [show (10 : ℝ) ^ (5 : ℕ) = 100000 by norm_num]
        calc (10 : ℝ) = ((10 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (k : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hk_r (by positivity)
      exact Nat.le_floor h1
    have hs_le_2M : s ≤ 2 * (M_max : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((k : ℝ) ^ (1 / 5 : ℝ))
      have hM1 : (1 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast (show 1 ≤ M_max by omega)
      linarith
    let N_max := Nat.ceil (2 * s)
    have hshell : ∑ i : Perm (Fin k), (specCoeff k f i) ^ 2 * Real.exp (-s * eigVal k i) ≤
        ∑ n ∈ range (N_max + 1), Real.exp (-(n : ℝ)) *
          ∑ i : Perm (Fin k), (if eigVal k i ≤ ((n + 1 : ℕ) : ℝ) / s then (specCoeff k f i) ^ 2 else 0) := by
      rw [← sum_fiberwise_of_maps_to
        (g := fun i : Perm (Fin k) => Nat.floor (s * eigVal k i))
        (t := range (N_max + 1)) (fun i _ => by
          rw [mem_range]
          have h1 : s * eigVal k i ≤ 2 * s := by nlinarith [eigVal_le_two hk1 i]
          have h2 : Nat.floor (s * eigVal k i) ≤ N_max :=
            Nat.floor_le_of_le (h1.trans (Nat.le_ceil _))
          omega)]
      refine sum_le_sum fun n _ => ?_
      rw [mul_sum]
      have hsub : Finset.univ.filter (fun i : Perm (Fin k) => Nat.floor (s * eigVal k i) = n) ⊆
          Finset.univ := filter_subset _ _
      refine (sum_le_sum fun i hi => ?_).trans
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity)
      have hfl : Nat.floor (s * eigVal k i) = n := (mem_filter.mp hi).2
      have hge : (n : ℝ) ≤ s * eigVal k i := hfl ▸ Nat.floor_le (mul_nonneg hs0 (eigVal_nonneg k i))
      have hlt : eigVal k i ≤ ((n + 1 : ℕ) : ℝ) / s := by
        rw [le_div_iff₀ hspos, mul_comm]
        have := hfl ▸ Nat.lt_floor_add_one (s * eigVal k i); push_cast; linarith
      simp only [hlt, ↓reduceIte]
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
    have hpoly_exp : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(n : ℝ)) ≤ 4 * (4 / 5 : ℝ) ^ n := by
      intro n
      have hsq2 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
        have hnat : (n + 1) ^ 2 ≤ 4 * 2 ^ n := by
          induction n with
          | zero => norm_num
          | succ n ih =>
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · norm_num
            · rcases eq_or_lt_of_le (Nat.one_le_of_lt hn) with rfl | hn2
              · norm_num
              · have h1 : (n + 2) ^ 2 ≤ 2 * (n + 1) ^ 2 := by nlinarith
                calc (n + 1 + 1) ^ 2 = (n + 2) ^ 2 := by ring
                  _ ≤ 2 * (n + 1) ^ 2 := h1
                  _ ≤ 2 * (4 * 2 ^ n) := Nat.mul_le_mul_left 2 ih
                  _ = 4 * 2 ^ (n + 1) := by rw [pow_succ]; ring
        exact_mod_cast hnat
      have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        simp only [sum_range_succ, sum_range_zero, Nat.factorial, pow_zero, pow_one,
          Nat.cast_one, div_one, zero_add] at hs; linarith
      have hexp_n : Real.exp (-(n : ℝ)) ≤ (2 / 5 : ℝ) ^ n := by
        have hinv : Real.exp (-1) ≤ 2 / 5 := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith
        calc Real.exp (-(n : ℝ)) = Real.exp ((n : ℝ) * (-1)) := by congr 1; ring
          _ = (Real.exp (-1)) ^ n := Real.exp_nat_mul (-1) n
          _ ≤ (2 / 5 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_nonneg _) hinv n
      calc ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(n : ℝ))
          ≤ (4 * (2 : ℝ) ^ n) * (2 / 5 : ℝ) ^ n := mul_le_mul hsq2 hexp_n (Real.exp_nonneg _) (by positivity)
        _ = 4 * ((2 : ℝ) * (2 / 5 : ℝ)) ^ n := by rw [mul_pow]; ring
        _ = 4 * (4 / 5 : ℝ) ^ n := by norm_num
    have hsum_bd : ∑ n ∈ range (N_max + 1), Real.exp (-(n : ℝ)) *
        ∑ i : Perm (Fin k), (if eigVal k i ≤ ((n + 1 : ℕ) : ℝ) / s then (specCoeff k f i) ^ 2 else 0) ≤
        20 * C₁ / s ^ 2 := by
      have hterm : ∀ n ∈ range (N_max + 1), Real.exp (-(n : ℝ)) *
          ∑ i : Perm (Fin k), (if eigVal k i ≤ ((n + 1 : ℕ) : ℝ) / s then (specCoeff k f i) ^ 2 else 0) ≤
          (C₁ / s ^ 2) * (4 * (4 / 5 : ℝ) ^ n) := by
        intro n _
        have hθ : 1 / (8 * (M_max : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) / s := by
          have hMpos : (0 : ℝ) < (M_max : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ (by positivity) hspos]
          have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith
        have hsp := hspec k hk gη hgη (((n + 1 : ℕ) : ℝ) / s) hθ
        calc Real.exp (-(n : ℝ)) * ∑ i : Perm (Fin k),
              (if eigVal k i ≤ ((n + 1 : ℕ) : ℝ) / s then (specCoeff k f i) ^ 2 else 0)
            ≤ Real.exp (-(n : ℝ)) * (C₁ * (((n + 1 : ℕ) : ℝ) / s) ^ 2) :=
              mul_le_mul_of_nonneg_left hsp (Real.exp_nonneg _)
          _ = (C₁ / s ^ 2) * (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(n : ℝ))) := by ring
          _ ≤ (C₁ / s ^ 2) * (4 * (4 / 5 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left (hpoly_exp n) (by positivity)
      calc ∑ n ∈ range (N_max + 1), Real.exp (-(n : ℝ)) * _
          ≤ ∑ n ∈ range (N_max + 1), (C₁ / s ^ 2) * (4 * (4 / 5 : ℝ) ^ n) := sum_le_sum hterm
        _ = (C₁ / s ^ 2) * (4 * ∑ n ∈ range (N_max + 1), (4 / 5 : ℝ) ^ n) := by
            simp_rw [← mul_sum]
        _ ≤ (C₁ / s ^ 2) * (4 * (1 / (1 - (4 / 5 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (geom_sum_le (by norm_num) (by norm_num) (N_max + 1)) (by norm_num)) (by positivity)
        _ = 20 * C₁ / s ^ 2 := by ring
    have hs_inv : 20 * C₁ / s ^ 2 ≤ 45 * C₁ / (1 + s) ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hspos) (by positivity)]
      have h1 : (1 + s) ^ 2 ≤ (9 / 4 : ℝ) * s ^ 2 := by nlinarith
      nlinarith
    exact hshell.trans (hsum_bd.trans (hs_inv.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))))


end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeUpper
