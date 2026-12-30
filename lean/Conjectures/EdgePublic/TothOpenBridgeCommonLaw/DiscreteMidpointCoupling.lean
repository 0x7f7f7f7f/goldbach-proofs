import Mathlib
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscreteTwoSidedDelayed

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset Matrix

section DiscreteMidpointCoupling

private lemma ite_not_and2_le {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (P0 P1 : α → Prop) [DecidablePred P0] [DecidablePred P1] :
    (∑ x, if ¬ (P0 x ∧ P1 x) then w x else 0) ≤
      (∑ x, if ¬ P0 x then w x else 0) + (∑ x, if ¬ P1 x then w x else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h0 : P0 x <;> by_cases h1 : P1 x <;> simp [h0, h1, hw x]

private lemma ite_not_and5_le {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (P0 P1 P2 P3 P4 : α → Prop) [DecidablePred P0] [DecidablePred P1]
    [DecidablePred P2] [DecidablePred P3] [DecidablePred P4] :
    (∑ x, if ¬ (P0 x ∧ P1 x ∧ P2 x ∧ P3 x ∧ P4 x) then w x else 0) ≤
      (∑ x, if ¬ P0 x then w x else 0) + (∑ x, if ¬ P1 x then w x else 0) +
      (∑ x, if ¬ P2 x then w x else 0) + (∑ x, if ¬ P3 x then w x else 0) +
      (∑ x, if ¬ P4 x then w x else 0) := by
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h0 : P0 x
  · by_cases h1 : P1 x
    · by_cases h2 : P2 x
      · by_cases h3 : P3 x
        · by_cases h4 : P4 x <;> simp [h0, h1, h2, h3, h4]
        · simp [h0, h1, h2, h3]; split_ifs <;> linarith [hw x]
      · simp [h0, h1, h2]; split_ifs <;> linarith [hw x]
    · simp [h0, h1]; split_ifs <;> linarith [hw x]
  · simp [h0]; split_ifs <;> linarith [hw x]

lemma prob_not_good_single_slice {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d) (hd : 0 < d)
    (P : DiscreteCoreParams d hd3) {β pE q p p_near : ℝ}
    (T : Finset (Tor d L)) (x₀ : Lat d) (A_cur : ℕ)
    (hA_min : max P.A_nash P.A_flow_min ≤ (A_cur : ℝ))
    (hL_A : 100 * ((A_cur : ℝ) + 1) ≤ (L : ℝ))
    (hKpos : 0 < K)
    (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (hp_ub : pE ≤ β / (K : ℝ))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp_nn : 0 ≤ p) (hp_le : p ≤ P.p₀_sp) (hpnear_nn : 0 ≤ p_near)
    (hSparse : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, hKpos⟩
        then cfgMass d L K pE q ω else 0) ≤ p ^ F_T.card)
    (hNear2d : ∀ F_T : Finset (Tor d L), F_T.card = 2 * d →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, hKpos⟩
        then cfgMass d L K pE q ω else 0) ≤ p_near ^ (2 * d))
    (s_idx : ℕ) (hs_lt : s_idx < K) :
    let isGood : Cfg d L K → Prop := fun ω =>
      ∃ hs : s_idx < K, isBellFreeSlice d L K hd ω s_idx ∧
        ∀ z : Lat d, rho z x₀ ≤ 11 * (A_cur : ℝ) →
          ((liftBlocked d L x₀ (blockedSlice d L K hd T ω ⟨s_idx, hs⟩)).filter
            (fun w => rho w z ≤ (P.M_nash : ℝ))).card < 2 * d
    (∑ ω : Cfg d L K, if ¬ isGood ω then cfgMass d L K pE q ω else 0) ≤
      (nE d L : ℝ) * (β / (K : ℝ)) +
        (P.C_sp * (A_cur : ℝ) ^ d * p_near ^ (2 * d) +
          P.C_sp * Real.exp (-P.c_sp * (A_cur : ℝ) ^ P.ξ_sp)) := by
  intro isGood
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1' hq0 hq1
  have hbf_bd := (prob_not_bellFreeSlice_le d L K hd hp0 hp1' hq0 hq1 ⟨s_idx, hs_lt⟩).trans
    (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _))
  have hir_bd := (P.hSliceDual L K 1 (pE := pE) (q := q) (p := p) (p_near := p_near)
    (A := (A_cur : ℝ)) (s := 1) T (fun _ => x₀) ⟨s_idx, hs_lt⟩ hKpos
    hp0 hp1' hq0 hq1 hp_nn hp_le hpnear_nn ((le_max_right _ _).trans hA_min)
    le_rfl (P.hAnash.trans ((le_max_left _ _).trans hA_min)) hL_A
    (fun i j _ => Subsingleton.elim i j) hSparse hNear2d).1 0
  have heq : (∑ ω : Cfg d L K, if ¬ isGood ω then cfgMass d L K pE q ω else 0) =
      ∑ ω : Cfg d L K, if ¬ (isBellFreeSlice d L K hd ω s_idx ∧
          ∀ z : Lat d, rho z x₀ ≤ 11 * (A_cur : ℝ) →
            ((liftBlocked d L x₀ (blockedSlice d L K hd T ω ⟨s_idx, hs_lt⟩)).filter
              (fun w => rho w z ≤ (P.M_nash : ℝ))).card < 2 * d)
        then cfgMass d L K pE q ω else 0 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1; exact propext ⟨fun h ⟨h1, h2⟩ => h ⟨hs_lt, h1, h2⟩, fun h ⟨_, h1, h2⟩ => h ⟨h1, h2⟩⟩
  rw [heq]
  exact (ite_not_and2_le (cfgMass d L K pE q) hcfg_nn _ _).trans (add_le_add hbf_bd hir_bd)

private lemma cycleMat_one_sub_ordWalkMat_pt {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d) (hd : 0 < d)
    (P : DiscreteCoreParams d hd3) {β pE C_ord : ℝ}
    (T : Finset (Tor d L)) (x₀ y₀ : Lat d) (hxT : red L x₀ ∈ T)
    (A₁ : ℕ) (hβ1 : 1 ≤ β) (hL2 : 2 ≤ L)
    (hA_min : max P.A_nash P.A_flow_min ≤ (A₁ : ℝ))
    (hL_A : 100 * ((A₁ : ℝ) + 1) ≤ (L : ℝ))
    (hK300 : 300 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100) (hp1' : pE ≤ 1)
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hord_bd : ∀ z : Tor d L,
      ordWalkMat d L hd pE ((K / 2) * nE d L) (nS d L K) (red L y₀) z ≤ C_ord)
    (ω : Cfg d L K) :
    let mk := (K / 2) * nE d L
    let S₁ : Finset (Tor d L) := ballT d L (red L x₀) (A₁ : ℝ)
    let isGood : ℕ → Prop := fun s_idx =>
      ∃ hs : s_idx < K, isBellFreeSlice d L K hd ω s_idx ∧
        ∀ z : Lat d, rho z x₀ ≤ 11 * (A₁ : ℝ) →
          ((liftBlocked d L x₀ (blockedSlice d L K hd T ω ⟨s_idx, hs⟩)).filter
            (fun w => rho w z ≤ (P.M_nash : ℝ))).card < 2 * d
    let goodMid : Prop :=
      isBellFreeSlice d L K hd ω (K / 2) ∧
      (K / 16 : ℕ) ≤ ((Finset.Ico 0 (K / 8)).filter isGood).card ∧
      (K / 16 : ℕ) ≤ ((Finset.Ico (K / 8) (K / 4)).filter isGood).card ∧
      (K / 16 : ℕ) ≤ ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter isGood).card ∧
      (K / 16 : ℕ) ≤ ((Finset.Ico (7 * K / 8) K).filter isGood).card
    cycleMat d L K hd pE T ω (red L y₀) (red L x₀) -
      ordWalkMat d L hd pE 0 (nS d L K) (red L y₀) (red L x₀) ≤
    P.C_dec * β ^ (-(d : ℝ) / 2) *
      (∑ z : Tor d L, |(((matRange d L K hd pE T ω mk (nS d L K)).transpose -
        (ordWalkMat d L hd pE mk (nS d L K)).transpose).mulVec (deltaT d L (red L y₀))) z|) +
    C_ord *
      (∑ z : Tor d L, |((matRange d L K hd pE T ω 0 mk -
        ordWalkMat d L hd pE 0 mk).mulVec (deltaT d L (red L x₀))) z|) +
    (1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω S₁ 0 mk (deltaT d L (red L x₀)) z) +
    (if ¬ goodMid then (1 : ℝ) else 0) := by
  intro mk S₁ isGood goodMid
  have hβ_pos : 0 < β := by linarith
  have hmk_le : mk ≤ nS d L K := Nat.mul_le_mul_right _ (Nat.div_le_self K 2)
  have hK_mul : cycleMat d L K hd pE T ω =
      matRange d L K hd pE T ω mk (nS d L K) * matRange d L K hd pE T ω 0 mk :=
    (matRange_mul d L K hd pE T ω (Nat.zero_le _) hmk_le le_rfl).symm
  have hP_mul : ordWalkMat d L hd pE 0 (nS d L K) =
      ordWalkMat d L hd pE mk (nS d L K) * ordWalkMat d L hd pE 0 mk :=
    (ordWalkMat_add d L hd pE (Nat.zero_le _) hmk_le).symm
  have htele : cycleMat d L K hd pE T ω (red L y₀) (red L x₀) -
        ordWalkMat d L hd pE 0 (nS d L K) (red L y₀) (red L x₀) =
      (∑ z : Tor d L, (matRange d L K hd pE T ω mk (nS d L K) (red L y₀) z -
          ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z) *
          matRange d L K hd pE T ω 0 mk z (red L x₀)) +
      (∑ z : Tor d L, ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z *
          (matRange d L K hd pE T ω 0 mk z (red L x₀) -
          ordWalkMat d L hd pE 0 mk z (red L x₀))) := by
    rw [hK_mul, hP_mul, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hdiff_bwd : ∀ z : Tor d L,
      (((matRange d L K hd pE T ω mk (nS d L K)).transpose -
        (ordWalkMat d L hd pE mk (nS d L K)).transpose).mulVec (deltaT d L (red L y₀))) z =
      matRange d L K hd pE T ω mk (nS d L K) (red L y₀) z -
        ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z := fun z => by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply, deltaT,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdiff_fwd : ∀ z : Tor d L,
      ((matRange d L K hd pE T ω 0 mk - ordWalkMat d L hd pE 0 mk).mulVec (deltaT d L (red L x₀))) z =
      matRange d L K hd pE T ω 0 mk z (red L x₀) - ordWalkMat d L hd pE 0 mk z (red L x₀) := fun z => by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, deltaT,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hterm2 : (∑ z : Tor d L, ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z *
        (matRange d L K hd pE T ω 0 mk z (red L x₀) - ordWalkMat d L hd pE 0 mk z (red L x₀))) ≤
      C_ord * ∑ z : Tor d L, |((matRange d L K hd pE T ω 0 mk - ordWalkMat d L hd pE 0 mk).mulVec
          (deltaT d L (red L x₀))) z| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [hdiff_fwd z]
    calc ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z * _
        ≤ ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z * |_| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (ordWalkMat_nonneg d L hd hp0 hp1' hmk_le (red L y₀) z)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hord_bd z) (abs_nonneg _)
  have hdiff_le1 : ∀ z : Tor d L,
      |matRange d L K hd pE T ω mk (nS d L K) (red L y₀) z -
        ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z| ≤ 1 := fun z => by
    have ha0 := matRange_nonneg d L K hd hp0 hp1' T ω hmk_le le_rfl (red L y₀) z
    have ha1 : matRange d L K hd pE T ω mk (nS d L K) (red L y₀) z ≤ 1 :=
      (Finset.single_le_sum (fun w _ => matRange_nonneg d L K hd hp0 hp1' T ω hmk_le le_rfl (red L y₀) w)
        (Finset.mem_univ z)).trans_eq (matRange_row_sum d L K hd pE T ω hmk_le le_rfl (red L y₀))
    have hb0 := ordWalkMat_nonneg d L hd hp0 hp1' hmk_le (red L y₀) z
    have hb1 : ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z ≤ 1 :=
      (Finset.single_le_sum (fun w _ => ordWalkMat_nonneg d L hd hp0 hp1' hmk_le (red L y₀) w)
        (Finset.mem_univ z)).trans_eq (ordWalkMat_row_sum d L hd pE hmk_le (red L y₀))
    rw [abs_le]; constructor <;> linarith
  have hk_le : ∀ z : Tor d L,
      killedFwd d L K hd pE T ω S₁ 0 mk (deltaT d L (red L x₀)) z ≤
        matRange d L K hd pE T ω 0 mk z (red L x₀) := fun z => by
    have h1 := killedFwd_le_matRange d L K hd hp0 hp1' T ω S₁ (Nat.zero_le _) hmk_le
      (v := deltaT d L (red L x₀)) (fun w => by unfold deltaT; split_ifs <;> norm_num) z
    simpa only [Matrix.mulVec, dotProduct, deltaT, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h1
  have hcol1 := matRange_col_sum d L K hd pE T ω (Nat.zero_le _) hmk_le (red L x₀)
  have hterm1 : (∑ z : Tor d L, (matRange d L K hd pE T ω mk (nS d L K) (red L y₀) z -
          ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z) *
          matRange d L K hd pE T ω 0 mk z (red L x₀)) ≤
      P.C_dec * β ^ (-(d : ℝ) / 2) *
        (∑ z : Tor d L, |(((matRange d L K hd pE T ω mk (nS d L K)).transpose -
          (ordWalkMat d L hd pE mk (nS d L K)).transpose).mulVec (deltaT d L (red L y₀))) z|) +
      (1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω S₁ 0 mk (deltaT d L (red L x₀)) z) +
      (if ¬ goodMid then (1 : ℝ) else 0) := by
    by_cases hg : goodMid
    · simp only [eq_true hg, not_true_eq_false, ite_false, add_zero]
      have hkf_pt : ∀ z : Tor d L,
          killedFwd d L K hd pE T ω S₁ 0 mk (deltaT d L (red L x₀)) z ≤
            P.C_dec * β ^ (-(d : ℝ) / 2) := fun z => by
        by_cases hzS : z ∈ S₁
        · by_cases hzB : z ∈ blockedSlice d L K hd T ω ⟨K / 2, by omega⟩
          · have hxB : red L x₀ ∉ blockedAt d L K hd T ω 0 :=
              Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd T ω) hxT
            rw [killedFwd_zero_on_blocked d L K hd hL2 pE T ω S₁ (Nat.zero_le _) hmk_le
              (fun w hw => by unfold deltaT; split_ifs with h; exact absurd (h ▸ hw) hxB; rfl) z hzB]
            exact mul_nonneg (by linarith [P.hCdec]) (Real.rpow_nonneg hβ_pos.le _)
          · have hxS : red L x₀ ∈ S₁ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [rhoT_self]; exact Nat.cast_nonneg _⟩
            have hxB : red L x₀ ∉ blockedAt d L K hd T ω 0 :=
              Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd T ω) hxT
            exact (P.hMidPtwise L K T ω x₀ (A₁ : ℝ) hβ1 ((le_max_left _ _).trans hA_min) hL_A hK300
              hp0 hp1 hp_small hp_lb hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
              ⟨K / 2, by omega⟩ (by dsimp; omega) (by dsimp; omega) hg.1 (red L x₀) z hxS hzS hxB hzB).1
        · rw [killedFwd_support d L K hd pE T ω S₁ (Nat.zero_le _) hmk_le _ hzS]
          exact mul_nonneg (by linarith [P.hCdec]) (Real.rpow_nonneg hβ_pos.le _)
      have hsplit1 : (∑ z : Tor d L, (matRange d L K hd pE T ω mk (nS d L K) (red L y₀) z -
            ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z) *
            matRange d L K hd pE T ω 0 mk z (red L x₀)) ≤
          (∑ z : Tor d L, |matRange d L K hd pE T ω mk (nS d L K) (red L y₀) z -
            ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z| *
            killedFwd d L K hd pE T ω S₁ 0 mk (deltaT d L (red L x₀)) z) +
          ∑ z : Tor d L, (matRange d L K hd pE T ω 0 mk z (red L x₀) -
            killedFwd d L K hd pE T ω S₁ 0 mk (deltaT d L (red L x₀)) z) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        have hnn_k := killedFwd_nonneg d L K hd hp0 hp1' T ω S₁ (Nat.zero_le _) hmk_le
          (v := deltaT d L (red L x₀)) (fun w => by unfold deltaT; split_ifs <;> norm_num) z
        have hnn_e : 0 ≤ matRange d L K hd pE T ω 0 mk z (red L x₀) -
            killedFwd d L K hd pE T ω S₁ 0 mk (deltaT d L (red L x₀)) z := sub_nonneg.mpr (hk_le z)
        have h1 := mul_le_mul_of_nonneg_right
          (le_abs_self (matRange d L K hd pE T ω mk (nS d L K) (red L y₀) z -
            ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z)) hnn_k
        have h2 := mul_le_mul_of_nonneg_right
          ((le_abs_self (matRange d L K hd pE T ω mk (nS d L K) (red L y₀) z -
            ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z)).trans (hdiff_le1 z)) hnn_e
        nlinarith only [h1, h2]
      have hb1 : (∑ z : Tor d L, |matRange d L K hd pE T ω mk (nS d L K) (red L y₀) z -
            ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z| *
            killedFwd d L K hd pE T ω S₁ 0 mk (deltaT d L (red L x₀)) z) ≤
          P.C_dec * β ^ (-(d : ℝ) / 2) *
            ∑ z : Tor d L, |(((matRange d L K hd pE T ω mk (nS d L K)).transpose -
              (ordWalkMat d L hd pE mk (nS d L K)).transpose).mulVec (deltaT d L (red L y₀))) z| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [hdiff_bwd z]
        exact (mul_le_mul_of_nonneg_left (hkf_pt z) (abs_nonneg _)).trans_eq (mul_comm _ _)
      rw [Finset.sum_sub_distrib, hcol1] at hsplit1
      linarith
    · simp only [eq_false hg, not_false_eq_true, ite_true]
      have hsum_le1 : (∑ z : Tor d L, (matRange d L K hd pE T ω mk (nS d L K) (red L y₀) z -
            ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z) *
            matRange d L K hd pE T ω 0 mk z (red L x₀)) ≤ 1 := by
        calc _ ≤ ∑ z : Tor d L, 1 * matRange d L K hd pE T ω 0 mk z (red L x₀) :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
                ((le_abs_self _).trans (hdiff_le1 z))
                (matRange_nonneg d L K hd hp0 hp1' T ω (Nat.zero_le _) hmk_le z (red L x₀))
          _ = 1 := by simp [hcol1]
      have hrem_nn : 0 ≤ 1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω S₁ 0 mk (deltaT d L (red L x₀)) z := by
        have := killedFwd_sum_le d L K hd hp0 hp1' T ω S₁ (Nat.zero_le _) hmk_le
          (v := deltaT d L (red L x₀)) (fun w => by unfold deltaT; split_ifs <;> norm_num)
        have h1 : (∑ w : Tor d L, deltaT d L (red L x₀) w) = 1 := by unfold deltaT; simp
        linarith
      have ht_nn : 0 ≤ P.C_dec * β ^ (-(d : ℝ) / 2) *
          ∑ z : Tor d L, |(((matRange d L K hd pE T ω mk (nS d L K)).transpose -
            (ordWalkMat d L hd pE mk (nS d L K)).transpose).mulVec (deltaT d L (red L y₀))) z| :=
        mul_nonneg (mul_nonneg (by linarith [P.hCdec]) (Real.rpow_nonneg hβ_pos.le _))
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      linarith
  linarith

lemma expected_cycleMat_one_sub_ordWalkMat_le {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d) (hd : 0 < d)
    (P : DiscreteCoreParams d hd3) {β pE q p p_near R : ℝ}
    (T : Finset (Tor d L)) (x₀ y₀ : Lat d) (hxT : red L x₀ ∈ T)
    (A₁ : ℕ) (hβ : 4 ≤ β) (hL2 : 2 ≤ L)
    (hA₁ : P.C_kp * β ≤ (A₁ : ℝ))
    (hA_min : max P.A_nash P.A_flow_min ≤ (A₁ : ℝ))
    (hL_A : 100 * ((A₁ : ℝ) + 1) ≤ (L : ℝ))
    (hK300 : 300 ≤ K) (hK2A : 2 * A₁ ^ 2 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100) (hp1' : pE ≤ 1) (hp_ub : pE ≤ β / (K : ℝ))
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_eq : pE = 1 - Real.exp (-β / (K : ℝ)))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp_nn : 0 ≤ p) (hp_le : p ≤ P.p₀_sp) (hpnear_nn : 0 ≤ p_near)
    (hR1 : ∀ z : Tor d L, returnRate d L K hd pE q {z} ≤ R)
    (hR2 : ∀ e : TorEdge d L, returnRate d L K hd pE q {e.1, torTip e} ≤ R)
    (hSparse : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, by omega⟩
        then cfgMass d L K pE q ω else 0) ≤ p ^ F_T.card)
    (hNear2d : ∀ F_T : Finset (Tor d L), F_T.card = 2 * d →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, by omega⟩
        then cfgMass d L K pE q ω else 0) ≤ p_near ^ (2 * d))
    {M_laps : ℕ} (hM : 1 ≤ M_laps)
    (hL_heat : 4 * Real.pi * ((M_laps : ℝ) * β) * ((M_laps : ℝ) * β) ^ ((1 : ℝ) / 2) ≤ (L : ℝ))
    (hK_frob : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
        ((M_laps * K : ℕ) : ℝ) *
          (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
          (β / (K : ℝ)) ^ 2 ≤ ((M_laps : ℝ) * β) ^ (-(d : ℝ) / 2)) :
    let P_irreg : ℝ := P.C_sp * (A₁ : ℝ) ^ d * p_near ^ (2 * d) +
      P.C_sp * Real.exp (-P.c_sp * (A₁ : ℝ) ^ P.ξ_sp)
    let L1_bd : ℝ := 4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
      (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE)
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (cycleMat d L K hd pE T ω (red L y₀) (red L x₀))) -
      ordWalkMat d L hd pE 0 (nS d L K) (red L y₀) (red L x₀) ≤
      (P.C_dec + ((2 : ℝ) ^ d + 1) * (4 : ℝ) ^ ((d : ℝ) / 2)) * β ^ (-(d : ℝ) / 2) * L1_bd +
      2 * Real.exp (-P.c_kp * β) + 21 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := by
  intro P_irreg L1_bd
  have hKpos : 0 < K := by omega
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hp12 : pE ≤ 1 / 2 := by linarith
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1' hq0 hq1
  have hcfg_sum : (∑ ω : Cfg d L K, cfgMass d L K pE q ω) = 1 := sum_cfgMass d L K pE q
  have hPirreg_nn : 0 ≤ P_irreg := add_nonneg (by have := P.hCsp; positivity)
    (mul_nonneg P.hCsp.le (Real.exp_pos _).le)
  set mk := (K / 2) * nE d L
  have hmk_le : mk ≤ nS d L K := Nat.mul_le_mul_right _ (Nat.div_le_self K 2)
  set C_ord : ℝ := ((2 : ℝ) ^ d + 1) * (4 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)
  have hord_bd : ∀ z : Tor d L, ordWalkMat d L hd pE mk (nS d L K) (red L y₀) z ≤ C_ord := fun z => by
    rw [hp_eq]
    have hM_le : ((M_laps : ℝ) * β) ^ (-(d : ℝ) / 2) ≤ (β / 4) ^ (-(d : ℝ) / 2) := by
      have h1 : β / 4 ≤ (M_laps : ℝ) * β := by
        have hM1 : (1 : ℝ) ≤ (M_laps : ℝ) := by exact_mod_cast hM
        nlinarith only [hM1, hβ]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hnE_pos : 0 < nE d L := nE_pos d L hd
    have hdiv_eq : nS d L K / nE d L - mk / nE d L = K - K / 2 := by
      dsimp only [mk]; unfold nS
      rw [Nat.mul_div_cancel _ hnE_pos, Nat.mul_div_cancel _ hnE_pos]
    have hβK1 : β / (K : ℝ) ≤ 1 := by linarith [hp_lb.trans hp1]
    have h1 := ordWalkMat_entry_le_of_gap d L K hd hβ (by omega) hβK1 hM hL_heat
      (hK_frob.trans hM_le) hmk_le
      (by rw [hdiv_eq]; exact le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_left K hM))
      (by rw [hdiv_eq]; omega) (red L y₀) z
    have hpow4 : (β / 4) ^ (-(d : ℝ) / 2) = (4 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
      rw [Real.div_rpow hβ_pos.le (by norm_num : (0 : ℝ) ≤ 4),
        show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
    rw [hpow4] at h1; dsimp only [C_ord]; linarith
  let isGood : Cfg d L K → ℕ → Prop := fun ω s_idx =>
    ∃ hs : s_idx < K, isBellFreeSlice d L K hd ω s_idx ∧
      ∀ z : Lat d, rho z x₀ ≤ 11 * (A₁ : ℝ) →
        ((liftBlocked d L x₀ (blockedSlice d L K hd T ω ⟨s_idx, hs⟩)).filter
          (fun w => rho w z ≤ (P.M_nash : ℝ))).card < 2 * d
  let goodMid : Cfg d L K → Prop := fun ω =>
    isBellFreeSlice d L K hd ω (K / 2) ∧
    (K / 16 : ℕ) ≤ ((Finset.Ico 0 (K / 8)).filter (isGood ω)).card ∧
    (K / 16 : ℕ) ≤ ((Finset.Ico (K / 8) (K / 4)).filter (isGood ω)).card ∧
    (K / 16 : ℕ) ≤ ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (isGood ω)).card ∧
    (K / 16 : ℕ) ≤ ((Finset.Ico (7 * K / 8) K).filter (isGood ω)).card
  have hbad_int : ∀ a b : ℕ, b ≤ K → K / 16 < b - a → b - a ≤ 5 * (b - a - K / 16) →
      (∑ ω : Cfg d L K, if ¬ (K / 16 ≤ ((Finset.Ico a b).filter (isGood ω)).card)
        then cfgMass d L K pE q ω else 0) ≤
        5 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := fun a b hb hlt hrat => by
    have hm := prob_not_good_window_le hp0 hp1' hq0 hq1 (Finset.Ico a b) (K / 16)
      (by rw [Nat.card_Ico]; exact hlt) isGood
      (fun k hk => prob_not_good_single_slice hd3 hd P T x₀ A₁ hA_min hL_A hKpos
        hp0 hp1' hp_ub hq0 hq1 hp_nn hp_le hpnear_nn hSparse hNear2d k
        (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hb))
    have hdiv : ((Finset.Ico a b).card : ℝ) / (((Finset.Ico a b).card - K / 16 : ℕ) : ℝ) ≤ 5 := by
      rw [Nat.card_Ico, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast hrat
    exact hm.trans (mul_le_mul_of_nonneg_right hdiv (add_nonneg (by positivity) hPirreg_nn))
  have hbad_mid : (∑ ω : Cfg d L K, if ¬ goodMid ω then cfgMass d L K pE q ω else 0) ≤
      21 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := by
    have hbf0 := (prob_not_bellFreeSlice_le d L K hd hp0 hp1' hq0 hq1 ⟨K / 2, by omega⟩).trans
      (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _))
    have h1 := hbad_int 0 (K / 8) (by omega) (by omega) (by omega)
    have h2 := hbad_int (K / 8) (K / 4) (by omega) (by omega) (by omega)
    have h3 := hbad_int (3 * K / 4) (7 * K / 8) (by omega) (by omega) (by omega)
    have h4 := hbad_int (7 * K / 8) K le_rfl (by omega) (by omega)
    have hsum_u : (∑ ω : Cfg d L K, if ¬ goodMid ω then cfgMass d L K pE q ω else 0) ≤
        (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω (K / 2) then cfgMass d L K pE q ω else 0) +
        (∑ ω : Cfg d L K, if ¬ ((K / 16 : ℕ) ≤ ((Finset.Ico 0 (K / 8)).filter (isGood ω)).card) then cfgMass d L K pE q ω else 0) +
        (∑ ω : Cfg d L K, if ¬ ((K / 16 : ℕ) ≤ ((Finset.Ico (K / 8) (K / 4)).filter (isGood ω)).card) then cfgMass d L K pE q ω else 0) +
        (∑ ω : Cfg d L K, if ¬ ((K / 16 : ℕ) ≤ ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (isGood ω)).card) then cfgMass d L K pE q ω else 0) +
        (∑ ω : Cfg d L K, if ¬ ((K / 16 : ℕ) ≤ ((Finset.Ico (7 * K / 8) K).filter (isGood ω)).card) then cfgMass d L K pE q ω else 0) := by
      have hraw := ite_not_and5_le (cfgMass d L K pE q) hcfg_nn
        (fun ω => isBellFreeSlice d L K hd ω (K / 2))
        (fun ω => (K / 16 : ℕ) ≤ ((Finset.Ico 0 (K / 8)).filter (isGood ω)).card)
        (fun ω => (K / 16 : ℕ) ≤ ((Finset.Ico (K / 8) (K / 4)).filter (isGood ω)).card)
        (fun ω => (K / 16 : ℕ) ≤ ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (isGood ω)).card)
        (fun ω => (K / 16 : ℕ) ≤ ((Finset.Ico (7 * K / 8) K).filter (isGood ω)).card)
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl)) (hraw.trans (le_of_eq ?_))
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl)
        (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl))
        (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl))
        (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl))
        (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl)
    have hbf0' : (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω (K / 2)
          then cfgMass d L K pE q ω else 0) ≤ (nE d L : ℝ) * (β / (K : ℝ)) :=
      (le_of_eq (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl)).trans hbf0
    have hsum_all := add_le_add (add_le_add (add_le_add (add_le_add hbf0' h1) h2) h3) h4
    exact hsum_u.trans (hsum_all.trans (by linarith [hPirreg_nn]))
  have hexp_lhs : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (cycleMat d L K hd pE T ω (red L y₀) (red L x₀))) -
        ordWalkMat d L hd pE 0 (nS d L K) (red L y₀) (red L x₀) =
      ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        (cycleMat d L K hd pE T ω (red L y₀) (red L x₀) -
          ordWalkMat d L hd pE 0 (nS d L K) (red L y₀) (red L x₀)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hcfg_sum, one_mul]
  rw [hexp_lhs]
  have hsum_pt := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left
      (cycleMat_one_sub_ordWalkMat_pt hd3 hd P T x₀ y₀ hxT A₁ hβ1 hL2 hA_min hL_A hK300
        hp0 hp1 hp1' hp_lb hp_small hord_bd ω)
      (hcfg_nn ω)
  have h1 := expected_matRange_bwd_half_l1_le d L K hd hL2 hKpos hp0 hp12 hq0 hq1 T hR1 hR2 (red L y₀)
  have h2 := expected_multilap_half_l1_le d L K hd hL2 hKpos hp0 hp12 hq0 hq1 T hR1 hR2 (red L x₀) 1 le_rfl
  simp only [Nat.sub_self, pow_zero, Matrix.mul_one, Nat.zero_mul, Nat.zero_add, Nat.cast_one, one_mul] at h2
  have h3 := (P.hEscBounds L K A₁ T (red L x₀) hL2 hβ1 hA₁ hK2A hp0 hp_ub hq0 hq1 (Nat.zero_le _) hmk_le).1
  simp only [mul_add, Finset.sum_add_distrib] at hsum_pt
  have hpull1 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        (P.C_dec * β ^ (-(d : ℝ) / 2) *
          ∑ z : Tor d L, |(((matRange d L K hd pE T ω mk (nS d L K)).transpose -
            (ordWalkMat d L hd pE mk (nS d L K)).transpose).mulVec (deltaT d L (red L y₀))) z|)) ≤
      P.C_dec * β ^ (-(d : ℝ) / 2) * L1_bd := by
    simp_rw [mul_left_comm (cfgMass d L K pE q _)]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith [P.hCdec]) (Real.rpow_nonneg hβ_pos.le _))
  have hpull2 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        (C_ord *
          ∑ z : Tor d L, |((matRange d L K hd pE T ω 0 mk -
            ordWalkMat d L hd pE 0 mk).mulVec (deltaT d L (red L x₀))) z|)) ≤
      C_ord * L1_bd := by
    simp_rw [mul_left_comm (cfgMass d L K pE q _)]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h2 (by dsimp only [C_ord]; positivity)
  have hpull4 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * if ¬ goodMid ω then (1 : ℝ) else 0) ≤
      21 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := by
    have heq : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * if ¬ goodMid ω then (1 : ℝ) else 0) =
        ∑ ω : Cfg d L K, if ¬ goodMid ω then cfgMass d L K pE q ω else 0 :=
      Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [heq]; exact hbad_mid
  have hcomb : (P.C_dec + ((2 : ℝ) ^ d + 1) * (4 : ℝ) ^ ((d : ℝ) / 2)) * β ^ (-(d : ℝ) / 2) * L1_bd =
      P.C_dec * β ^ (-(d : ℝ) / 2) * L1_bd + C_ord * L1_bd := by dsimp only [C_ord]; ring
  rw [hcomb]
  have hpull4' : (∑ x : Cfg d L K, cfgMass d L K pE q x * if ¬ goodMid x then (1 : ℝ) else 0) ≤
      21 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) :=
    (le_of_eq (Finset.sum_congr rfl fun _ _ => congr_arg _ (if_congr Iff.rfl rfl rfl))).trans hpull4
  exact hsum_pt.trans (add_le_add (add_le_add (add_le_add hpull1 hpull2) h3) hpull4')

private lemma cycleMat_ge_two_sub_ordWalkMat_pt {d L K : ℕ} [NeZero L] (hd : 0 < d)
    {pE C_kf C_ord : ℝ} (hCkf : 0 ≤ C_kf)
    (T : Finset (Tor d L)) (x₀ y₀ : Lat d)
    (S_j : Finset (Tor d L)) (j j₁ j₂ : ℕ) (hj_sum : j₁ + j₂ = j)
    (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1)
    (hord_bd : ∀ z : Tor d L, ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z ≤ C_ord)
    (goodJ : Prop) (ω : Cfg d L K)
    (hkf_pt : goodJ → ∀ z : Tor d L,
      (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z ≤ C_kf) :
    (cycleMat d L K hd pE T ω ^ j) (red L y₀) (red L x₀) -
      ordWalkMat d L hd pE 0 (j * nS d L K) (red L y₀) (red L x₀) ≤
    C_kf *
      (∑ z : Tor d L, |(((cycleMat d L K hd pE T ω ^ j₁).transpose -
        (ordWalkMat d L hd pE 0 (j₁ * nS d L K)).transpose).mulVec (deltaT d L (red L y₀))) z|) +
    C_ord *
      (∑ z : Tor d L, |((cycleMat d L K hd pE T ω ^ j₂ -
        ordWalkMat d L hd pE 0 (j₂ * nS d L K)).mulVec (deltaT d L (red L x₀))) z|) +
    (1 - ∑ z : Tor d L, (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z) +
    (if ¬ goodJ then (1 : ℝ) else 0) := by
  have hK_mul : cycleMat d L K hd pE T ω ^ j =
      cycleMat d L K hd pE T ω ^ j₁ * cycleMat d L K hd pE T ω ^ j₂ := by rw [← hj_sum, pow_add]
  have hP_mul : ordWalkMat d L hd pE 0 (j * nS d L K) =
      ordWalkMat d L hd pE 0 (j₁ * nS d L K) * ordWalkMat d L hd pE 0 (j₂ * nS d L K) := by
    have h1 : j * nS d L K = (j * K) * nE d L := by unfold nS; ring
    have h2 : j₁ * nS d L K = (j₁ * K) * nE d L := by unfold nS; ring
    have h3 : j₂ * nS d L K = (j₂ * K) * nE d L := by unfold nS; ring
    rw [h1, h2, h3]
    have e1 := ordWalkMat_mul_nE d L hd pE 0 (j * K)
    have e2 := ordWalkMat_mul_nE d L hd pE 0 (j₁ * K)
    have e3 := ordWalkMat_mul_nE d L hd pE 0 (j₂ * K)
    simp only [Nat.zero_mul, Nat.zero_add] at e1 e2 e3
    rw [e1, e2, e3, ← hj_sum, add_mul, pow_add]
  have htele : (cycleMat d L K hd pE T ω ^ j) (red L y₀) (red L x₀) -
        ordWalkMat d L hd pE 0 (j * nS d L K) (red L y₀) (red L x₀) =
      (∑ z : Tor d L, ((cycleMat d L K hd pE T ω ^ j₁) (red L y₀) z -
          ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z) *
          (cycleMat d L K hd pE T ω ^ j₂) z (red L x₀)) +
      (∑ z : Tor d L, ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z *
          ((cycleMat d L K hd pE T ω ^ j₂) z (red L x₀) -
          ordWalkMat d L hd pE 0 (j₂ * nS d L K) z (red L x₀))) := by
    rw [hK_mul, hP_mul, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hdiff_bwd : ∀ z : Tor d L,
      (((cycleMat d L K hd pE T ω ^ j₁).transpose -
        (ordWalkMat d L hd pE 0 (j₁ * nS d L K)).transpose).mulVec (deltaT d L (red L y₀))) z =
      (cycleMat d L K hd pE T ω ^ j₁) (red L y₀) z -
        ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z := fun z => by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply, deltaT,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdiff_fwd : ∀ z : Tor d L,
      ((cycleMat d L K hd pE T ω ^ j₂ - ordWalkMat d L hd pE 0 (j₂ * nS d L K)).mulVec (deltaT d L (red L x₀))) z =
      (cycleMat d L K hd pE T ω ^ j₂) z (red L x₀) -
        ordWalkMat d L hd pE 0 (j₂ * nS d L K) z (red L x₀) := fun z => by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, deltaT,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hterm2 : (∑ z : Tor d L, ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z *
        ((cycleMat d L K hd pE T ω ^ j₂) z (red L x₀) -
          ordWalkMat d L hd pE 0 (j₂ * nS d L K) z (red L x₀))) ≤
      C_ord * ∑ z : Tor d L, |((cycleMat d L K hd pE T ω ^ j₂ -
          ordWalkMat d L hd pE 0 (j₂ * nS d L K)).mulVec (deltaT d L (red L x₀))) z| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [hdiff_fwd z]
    calc ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z * _
        ≤ ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z * |_| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (ordWalkMat_nonneg d L hd hp0 hp1' (Nat.zero_le _) (red L y₀) z)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hord_bd z) (abs_nonneg _)
  have hdiff_le1 : ∀ z : Tor d L,
      |(cycleMat d L K hd pE T ω ^ j₁) (red L y₀) z -
        ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z| ≤ 1 := fun z => by
    have ha0 := cycleMat_pow_nonneg hd hp0 hp1' T ω j₁ (red L y₀) z
    have ha1 : (cycleMat d L K hd pE T ω ^ j₁) (red L y₀) z ≤ 1 :=
      (Finset.single_le_sum (fun w _ => cycleMat_pow_nonneg hd hp0 hp1' T ω j₁ (red L y₀) w)
        (Finset.mem_univ z)).trans_eq (cycleMat_pow_row_sum hd pE T ω j₁ (red L y₀))
    have hb0 := ordWalkMat_nonneg d L hd hp0 hp1' (Nat.zero_le (j₁ * nS d L K)) (red L y₀) z
    have hb1 : ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z ≤ 1 :=
      (Finset.single_le_sum (fun w _ => ordWalkMat_nonneg d L hd hp0 hp1' (Nat.zero_le (j₁ * nS d L K)) (red L y₀) w)
        (Finset.mem_univ z)).trans_eq (ordWalkMat_row_sum d L hd pE (Nat.zero_le (j₁ * nS d L K)) (red L y₀))
    rw [abs_le]; constructor <;> linarith
  have hk_le : ∀ z : Tor d L,
      (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z ≤
        (cycleMat d L K hd pE T ω ^ j₂) z (red L x₀) := fun z => by
    have h1 := killedFwd_multilap_le_cycleMat_pow hd hp0 hp1' T ω S_j j₂ (red L x₀) z
    simpa only [Matrix.mulVec, dotProduct, deltaT, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h1
  have hcol1 := cycleMat_pow_col_sum hd pE T ω j₂ (red L x₀)
  have hterm1 : (∑ z : Tor d L, ((cycleMat d L K hd pE T ω ^ j₁) (red L y₀) z -
          ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z) *
          (cycleMat d L K hd pE T ω ^ j₂) z (red L x₀)) ≤
      C_kf *
        (∑ z : Tor d L, |(((cycleMat d L K hd pE T ω ^ j₁).transpose -
          (ordWalkMat d L hd pE 0 (j₁ * nS d L K)).transpose).mulVec (deltaT d L (red L y₀))) z|) +
      (1 - ∑ z : Tor d L, (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z) +
      (if ¬ goodJ then (1 : ℝ) else 0) := by
    by_cases hg : goodJ
    · simp only [eq_true hg, not_true_eq_false, ite_false, add_zero]
      have hsplit1 : (∑ z : Tor d L, ((cycleMat d L K hd pE T ω ^ j₁) (red L y₀) z -
            ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z) *
            (cycleMat d L K hd pE T ω ^ j₂) z (red L x₀)) ≤
          (∑ z : Tor d L, |(cycleMat d L K hd pE T ω ^ j₁) (red L y₀) z -
            ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z| *
            (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z) +
          ∑ z : Tor d L, ((cycleMat d L K hd pE T ω ^ j₂) z (red L x₀) -
            (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        have hnn_k := killedFwd_multilap_nonneg hd hp0 hp1' T ω S_j j₂ (red L x₀) z
        have hnn_e : 0 ≤ (cycleMat d L K hd pE T ω ^ j₂) z (red L x₀) -
            (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z :=
          sub_nonneg.mpr (hk_le z)
        have h1 := mul_le_mul_of_nonneg_right
          (le_abs_self ((cycleMat d L K hd pE T ω ^ j₁) (red L y₀) z -
            ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z)) hnn_k
        have h2 := mul_le_mul_of_nonneg_right
          ((le_abs_self ((cycleMat d L K hd pE T ω ^ j₁) (red L y₀) z -
            ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z)).trans (hdiff_le1 z)) hnn_e
        nlinarith only [h1, h2]
      have hb1 : (∑ z : Tor d L, |(cycleMat d L K hd pE T ω ^ j₁) (red L y₀) z -
            ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z| *
            (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z) ≤
          C_kf *
            ∑ z : Tor d L, |(((cycleMat d L K hd pE T ω ^ j₁).transpose -
              (ordWalkMat d L hd pE 0 (j₁ * nS d L K)).transpose).mulVec (deltaT d L (red L y₀))) z| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [hdiff_bwd z]
        exact (mul_le_mul_of_nonneg_left (hkf_pt hg z) (abs_nonneg _)).trans_eq (mul_comm _ _)
      rw [Finset.sum_sub_distrib, hcol1] at hsplit1
      linarith
    · simp only [eq_false hg, not_false_eq_true, ite_true]
      have hsum_le1 : (∑ z : Tor d L, ((cycleMat d L K hd pE T ω ^ j₁) (red L y₀) z -
            ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z) *
            (cycleMat d L K hd pE T ω ^ j₂) z (red L x₀)) ≤ 1 := by
        calc _ ≤ ∑ z : Tor d L, 1 * (cycleMat d L K hd pE T ω ^ j₂) z (red L x₀) :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
                ((le_abs_self _).trans (hdiff_le1 z))
                (cycleMat_pow_nonneg hd hp0 hp1' T ω j₂ z (red L x₀))
          _ = 1 := by simp [hcol1]
      have hrem_nn : 0 ≤ 1 - ∑ z : Tor d L,
          (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z := by
        linarith [killedFwd_multilap_sum_le hd hp0 hp1' T ω S_j j₂ (red L x₀)]
      have ht_nn : 0 ≤ C_kf *
          ∑ z : Tor d L, |(((cycleMat d L K hd pE T ω ^ j₁).transpose -
            (ordWalkMat d L hd pE 0 (j₁ * nS d L K)).transpose).mulVec (deltaT d L (red L y₀))) z| :=
        mul_nonneg hCkf (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      linarith
  linarith

private abbrev isGoodJSlice {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d) (hd : 0 < d)
    (P : DiscreteCoreParams d hd3) (T : Finset (Tor d L)) (x₀ : Lat d) (A_j : ℕ)
    (ω : Cfg d L K) (s_idx : ℕ) : Prop :=
  ∃ hs : s_idx < K, isBellFreeSlice d L K hd ω s_idx ∧
    ∀ z : Lat d, rho z x₀ ≤ 11 * (A_j : ℝ) →
      ((liftBlocked d L x₀ (blockedSlice d L K hd T ω ⟨s_idx, hs⟩)).filter
        (fun w => rho w z ≤ (P.M_nash : ℝ))).card < 2 * d

private def goodJLaps {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d) (hd : 0 < d)
    (P : DiscreteCoreParams d hd3) (T : Finset (Tor d L)) (x₀ : Lat d) (j A_j : ℕ)
    (ω : Cfg d L K) : Prop :=
  if j = 2 then
    (K / 10 : ℕ) ≤ ((Finset.range (K / 2)).filter (isGoodJSlice hd3 hd P T x₀ A_j ω)).card ∧
    (K / 10 : ℕ) ≤ ((Finset.Ico (K / 2) K).filter (isGoodJSlice hd3 hd P T x₀ A_j ω)).card
  else
    (K / 2 : ℕ) ≤ ((Finset.range K).filter (isGoodJSlice hd3 hd P T x₀ A_j ω)).card

private lemma prob_not_goodJLaps_le {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d) (hd : 0 < d)
    (P : DiscreteCoreParams d hd3) {β pE q p p_near : ℝ}
    (T : Finset (Tor d L)) (x₀ : Lat d) (j A_j : ℕ)
    (hA_min : max P.A_nash P.A_flow_min ≤ (A_j : ℝ))
    (hL_A : 100 * ((A_j : ℝ) + 1) ≤ (L : ℝ))
    (hK100 : 100 ≤ K)
    (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (hp_ub : pE ≤ β / (K : ℝ))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp_nn : 0 ≤ p) (hp_le : p ≤ P.p₀_sp) (hpnear_nn : 0 ≤ p_near)
    (hSparse : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, by omega⟩
        then cfgMass d L K pE q ω else 0) ≤ p ^ F_T.card)
    (hNear2d : ∀ F_T : Finset (Tor d L), F_T.card = 2 * d →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, by omega⟩
        then cfgMass d L K pE q ω else 0) ≤ p_near ^ (2 * d)) :
    let P_irreg : ℝ := P.C_sp * (A_j : ℝ) ^ d * p_near ^ (2 * d) +
      P.C_sp * Real.exp (-P.c_sp * (A_j : ℝ) ^ P.ξ_sp)
    (∑ ω : Cfg d L K, if ¬ goodJLaps hd3 hd P T x₀ j A_j ω then cfgMass d L K pE q ω else 0) ≤
      4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := by
  intro P_irreg
  have hKpos : 0 < K := by omega
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1' hq0 hq1
  have hPirreg_nn : 0 ≤ P_irreg := add_nonneg (by have := P.hCsp; positivity)
    (mul_nonneg P.hCsp.le (Real.exp_pos _).le)
  have hβ_nn : 0 ≤ β / (K : ℝ) := hp0.trans hp_ub
  have hbad_slice : ∀ s_idx < K,
      (∑ ω : Cfg d L K, if ¬ isGoodJSlice hd3 hd P T x₀ A_j ω s_idx then cfgMass d L K pE q ω else 0) ≤
        (nE d L : ℝ) * (β / (K : ℝ)) + P_irreg := fun s_idx hs_lt =>
    prob_not_good_single_slice hd3 hd P T x₀ A_j hA_min hL_A hKpos
      hp0 hp1' hp_ub hq0 hq1 hp_nn hp_le hpnear_nn hSparse hNear2d s_idx hs_lt
  by_cases hj_eq2 : j = 2
  · have hm1 := prob_not_good_window_le hp0 hp1' hq0 hq1 (Finset.range (K / 2)) (K / 10)
      (by rw [Finset.card_range]; omega) (isGoodJSlice hd3 hd P T x₀ A_j)
      (fun k hk => hbad_slice k (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.div_le_self K 2)))
    have hm2 := prob_not_good_window_le hp0 hp1' hq0 hq1 (Finset.Ico (K / 2) K) (K / 10)
      (by rw [Nat.card_Ico]; omega) (isGoodJSlice hd3 hd P T x₀ A_j)
      (fun k hk => hbad_slice k (Finset.mem_Ico.mp hk).2)
    have hr1 : ((Finset.range (K / 2)).card : ℝ) / (((Finset.range (K / 2)).card - K / 10 : ℕ) : ℝ) ≤ 2 := by
      rw [Finset.card_range, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast (show K / 2 ≤ 2 * (K / 2 - K / 10) by omega)
    have hr2 : ((Finset.Ico (K / 2) K).card : ℝ) / (((Finset.Ico (K / 2) K).card - K / 10 : ℕ) : ℝ) ≤ 2 := by
      rw [Nat.card_Ico, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast (show K - K / 2 ≤ 2 * (K - K / 2 - K / 10) by omega)
    have hb1 := hm1.trans (mul_le_mul_of_nonneg_right hr1 (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hβ_nn) hPirreg_nn))
    have hb2 := hm2.trans (mul_le_mul_of_nonneg_right hr2 (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hβ_nn) hPirreg_nn))
    have heq : (∑ ω : Cfg d L K, if ¬ goodJLaps hd3 hd P T x₀ j A_j ω then cfgMass d L K pE q ω else 0) =
        ∑ ω : Cfg d L K, if ¬ ((K / 10 : ℕ) ≤ ((Finset.range (K / 2)).filter (isGoodJSlice hd3 hd P T x₀ A_j ω)).card ∧
            (K / 10 : ℕ) ≤ ((Finset.Ico (K / 2) K).filter (isGoodJSlice hd3 hd P T x₀ A_j ω)).card)
          then cfgMass d L K pE q ω else 0 :=
      Finset.sum_congr rfl fun ω _ => if_congr (by simp only [goodJLaps, hj_eq2, ↓reduceIte]) rfl rfl
    rw [heq]
    have hraw := ite_not_and2_le (cfgMass d L K pE q) hcfg_nn
      (fun ω => (K / 10 : ℕ) ≤ ((Finset.range (K / 2)).filter (isGoodJSlice hd3 hd P T x₀ A_j ω)).card)
      (fun ω => (K / 10 : ℕ) ≤ ((Finset.Ico (K / 2) K).filter (isGoodJSlice hd3 hd P T x₀ A_j ω)).card)
    have hsplit2 := le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl))
      (hraw.trans (le_of_eq (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl)
        (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl))))
    exact hsplit2.trans ((add_le_add hb1 hb2).trans (by linarith [hPirreg_nn]))
  · have hm := prob_not_good_window_le hp0 hp1' hq0 hq1 (Finset.range K) (K / 2)
      (by rw [Finset.card_range]; omega) (isGoodJSlice hd3 hd P T x₀ A_j)
      (fun k hk => hbad_slice k (Finset.mem_range.mp hk))
    have hrat : ((Finset.range K).card : ℝ) / (((Finset.range K).card - K / 2 : ℕ) : ℝ) ≤ 4 := by
      rw [Finset.card_range, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast (show K ≤ 4 * (K - K / 2) by omega)
    have heq : (∑ ω : Cfg d L K, if ¬ goodJLaps hd3 hd P T x₀ j A_j ω then cfgMass d L K pE q ω else 0) =
        ∑ ω : Cfg d L K, if ¬ (K / 2 ≤ ((Finset.range K).filter (isGoodJSlice hd3 hd P T x₀ A_j ω)).card)
          then cfgMass d L K pE q ω else 0 :=
      Finset.sum_congr rfl fun ω _ => if_congr (by simp only [goodJLaps, hj_eq2, ↓reduceIte]) rfl rfl
    rw [heq]; exact hm.trans (mul_le_mul_of_nonneg_right hrat (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hβ_nn) hPirreg_nn))

private lemma killedFwd_goodJLaps_pt {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d) (hd : 0 < d)
    (P : DiscreteCoreParams d hd3) {β pE : ℝ}
    (T : Finset (Tor d L)) (x₀ : Lat d) (hxT : red L x₀ ∈ T) (j A_j : ℕ) (hj2 : 2 ≤ j)
    (hβ : 1 ≤ β) (hL2 : 2 ≤ L)
    (hA_min : max P.A_nash P.A_flow_min ≤ (A_j : ℝ))
    (hL_A : 100 * ((A_j : ℝ) + 1) ≤ (L : ℝ))
    (hK100 : 100 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (ω : Cfg d L K) (hg : goodJLaps hd3 hd P T x₀ j A_j ω) (z : Tor d L) :
    let j₂ : ℕ := if j = 2 then 1 else 2 * (j / 3)
    (killedFwd d L K hd pE T ω (ballT d L (red L x₀) (A_j : ℝ)) 0 (nS d L K))^[j₂]
        (deltaT d L (red L x₀)) z ≤
      (5 : ℝ) ^ ((d : ℝ) / 2) * P.C_dec * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) := by
  intro j₂
  have hβ_pos : 0 < β := by linarith
  set S_j : Finset (Tor d L) := ballT d L (red L x₀) (A_j : ℝ)
  set C_kf : ℝ := (5 : ℝ) ^ ((d : ℝ) / 2) * P.C_dec * ((j : ℝ) * β) ^ (-(d : ℝ) / 2)
  have hCkf_nn : 0 ≤ C_kf := by dsimp only [C_kf]; have := P.hCdec; positivity
  have hxB : red L x₀ ∉ blockedAt d L K hd T ω 0 :=
    Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd T ω) hxT
  have hxS : red L x₀ ∈ S_j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [rhoT_self]; exact Nat.cast_nonneg _⟩
  by_cases hzS : z ∈ S_j
  · by_cases hj_eq2 : j = 2
    · have hj₂_eq1 : j₂ = 1 := by dsimp only [j₂]; simp only [hj_eq2, ↓reduceIte]
      rw [hj₂_eq1, Function.iterate_one]
      by_cases hzB : z ∈ blockedAt d L K hd T ω 0
      · have hz_last : z ∈ blockedAt d L K hd T ω ⟨nS d L K, Nat.lt_succ_self _⟩ := by
          have : (⟨nS d L K, Nat.lt_succ_self _⟩ : Fin (nS d L K + 1)) = Fin.last (nS d L K) := rfl
          rw [this, blockedAt_last_eq_zero d L K hd hL2 T ω]; exact hzB
        rw [killedFwd_zero_on_blocked d L K hd hL2 pE T ω S_j (Nat.zero_le _) le_rfl
          (fun w hw => by unfold deltaT; split_ifs with h; exact absurd (h ▸ hw) hxB; rfl) z hz_last]
        exact hCkf_nn
      · unfold goodJLaps at hg; simp only [hj_eq2, ↓reduceIte] at hg
        have hpt1 := P.hPtwise L K T ω x₀ (A_j : ℝ) hβ ((le_max_left _ _).trans hA_min) hL_A hK100
          hp0 hp1 hp_small hp_lb hg.1 hg.2 (red L x₀) z hxS hzS hxB hzB
        have hpow2 : β ^ (-(d : ℝ) / 2) ≤ (5 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) := by
          rw [hj_eq2]; push_cast
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hβ_pos.le,
            show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          have h25 : (1 : ℝ) ≤ (5 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
            rw [← div_eq_mul_inv, one_le_div (by positivity)]
            exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
          nlinarith only [h25, Real.rpow_nonneg hβ_pos.le (-((d : ℝ) / 2))]
        calc killedFwd d L K hd pE T ω S_j 0 (nS d L K) (deltaT d L (red L x₀)) z
            ≤ P.C_dec * β ^ (-(d : ℝ) / 2) := hpt1
          _ ≤ P.C_dec * ((5 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hpow2 (by linarith [P.hCdec])
          _ = C_kf := by dsimp only [C_kf]; ring
    · set r_j := j / 3
      have hr_j : 1 ≤ r_j := by dsimp only [r_j]; omega
      have hj₂_eq : j₂ = 2 * r_j := by dsimp only [j₂, r_j]; simp only [hj_eq2, ↓reduceIte]
      have hj_le5 : j ≤ 5 * r_j := by dsimp only [r_j]; omega
      unfold goodJLaps at hg; simp only [hj_eq2, ↓reduceIte] at hg
      have hmp := (P.hMultiPtwise L K T ω x₀ (A_j : ℝ) r_j hβ hr_j ((le_max_left _ _).trans hA_min)
        hL_A hK100 hp0 hp1 hp_small hp_lb hg 0 (Nat.zero_le _) (red L x₀) z hxS hzS hxB).1
      rw [killedFwd_self, killProj] at hmp
      have hzS' : z ∈ ballT d L (red L x₀) (A_j : ℝ) := hzS
      simp only [eq_true hzS', ite_true, ← hj₂_eq] at hmp
      have hpow5 : ((r_j : ℝ) * β) ^ (-(d : ℝ) / 2) ≤
          (5 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) := by
        have hle : (j : ℝ) * β ≤ 5 * ((r_j : ℝ) * β) := by
          have h5 : (j : ℝ) ≤ 5 * (r_j : ℝ) := by exact_mod_cast hj_le5
          nlinarith only [h5, hβ_pos]
        have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (j : ℝ) * β) hle
          (by linarith [Nat.cast_nonneg (α := ℝ) d] : -(d : ℝ) / 2 ≤ 0)
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (by positivity : (0 : ℝ) ≤ (r_j : ℝ) * β),
          show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)] at h2
        have h5p : (0 : ℝ) < (5 : ℝ) ^ ((d : ℝ) / 2) := by positivity
        rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring]
        calc ((r_j : ℝ) * β) ^ (-((d : ℝ) / 2))
            = (5 : ℝ) ^ ((d : ℝ) / 2) * (((5 : ℝ) ^ ((d : ℝ) / 2))⁻¹ * ((r_j : ℝ) * β) ^ (-((d : ℝ) / 2))) := by
              field_simp [h5p.ne']
          _ ≤ (5 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-((d : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left h2 h5p.le
      calc (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z
          ≤ P.C_dec * ((r_j : ℝ) * β) ^ (-(d : ℝ) / 2) := hmp
        _ ≤ P.C_dec * ((5 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hpow5 (by linarith [P.hCdec])
        _ = C_kf := by dsimp only [C_kf]; ring
  · have hj₂_pos : 1 ≤ j₂ := by dsimp only [j₂]; split_ifs <;> omega
    obtain ⟨m, hm⟩ : ∃ m, j₂ = m + 1 := ⟨j₂ - 1, by omega⟩
    rw [hm, Function.iterate_succ_apply', killedFwd_support d L K hd pE T ω S_j (Nat.zero_le _) le_rfl _ hzS]
    exact hCkf_nn

private lemma killedFwd_multilap_sum_mono_set {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE : ℝ}
    (T : Finset (Tor d L)) (x₀ : Tor d L) (S₁ S₂ : Finset (Tor d L)) (hS : S₁ ⊆ S₂)
    (j₂ : ℕ) (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (ω : Cfg d L K) :
    (∑ z : Tor d L, killedFwd d L K hd pE T ω S₁ 0 0
      ((killedFwd d L K hd pE T ω S₁ 0 (nS d L K))^[j₂] (deltaT d L x₀)) z) ≤
    ∑ z : Tor d L, (killedFwd d L K hd pE T ω S₂ 0 (nS d L K))^[j₂] (deltaT d L x₀) z := by
  have hiter_mono : ∀ r : ℕ, ∀ z : Tor d L,
      (killedFwd d L K hd pE T ω S₁ 0 (nS d L K))^[r] (deltaT d L x₀) z ≤
      (killedFwd d L K hd pE T ω S₂ 0 (nS d L K))^[r] (deltaT d L x₀) z := fun r => by
    induction r with
    | zero => intro z; exact le_rfl
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact killedFwd_mono_set_vec hd hp0 hp1' T ω hS (Nat.zero_le _) le_rfl
        (killedFwd_multilap_nonneg hd hp0 hp1' T ω S₁ m x₀) ih z
  refine Finset.sum_le_sum fun z _ => ?_
  have h0 : killedFwd d L K hd pE T ω S₁ 0 0
        ((killedFwd d L K hd pE T ω S₁ 0 (nS d L K))^[j₂] (deltaT d L x₀)) z ≤
      (killedFwd d L K hd pE T ω S₁ 0 (nS d L K))^[j₂] (deltaT d L x₀) z := by
    rw [killedFwd_self, killProj]; split_ifs
    · exact le_rfl
    · exact killedFwd_multilap_nonneg hd hp0 hp1' T ω S₁ j₂ x₀ z
  exact h0.trans (hiter_mono j₂ z)

private lemma expected_cycleMat_ge_two_escape {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d) (hd : 0 < d)
    (P : DiscreteCoreParams d hd3) {β pE q : ℝ}
    (T : Finset (Tor d L)) (x₀ : Lat d) (j j₂ A₁ : ℕ) (hj₂_le_j : j₂ ≤ j)
    (hβ : 1 ≤ β) (hL2 : 2 ≤ L) (hA₁ : P.C_kp * β ≤ (A₁ : ℝ)) (hK2A : 2 * A₁ ^ 2 ≤ K)
    (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (hp_ub : pE ≤ β / (K : ℝ)) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let A_j : ℕ := (j + 1) * A₁
    let S_j : Finset (Tor d L) := ballT d L (red L x₀) (A_j : ℝ)
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        (1 - ∑ z : Tor d L, (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z)) ≤
      ((j + 1 : ℕ) : ℝ) * ((2 * A_j + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := by
  intro A_j S_j
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1' hq0 hq1
  have hesc := (killed_multilap_escape_le hd3 P T (red L x₀) j₂ A₁ 0 (Nat.zero_le _)
    hL2 hβ hA₁ hK2A hp0 hp1' hp_ub hq0 hq1).1
  set S_small : Finset (Tor d L) := ballT d L (red L x₀) (((j₂ + 1) * A₁ : ℕ) : ℝ)
  have hS_sub : S_small ⊆ S_j := fun u hu => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.trans ?_⟩
    exact_mod_cast Nat.mul_le_mul_right A₁ (Nat.succ_le_succ hj₂_le_j)
  have hstep1 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        (1 - ∑ z : Tor d L, (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z)) ≤
      ((j₂ + 1 : ℕ) : ℝ) * ((2 * ((j₂ + 1) * A₁) + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) :=
    (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (sub_le_sub_left (killedFwd_multilap_sum_mono_set hd T (red L x₀) S_small S_j hS_sub j₂ hp0 hp1' ω) 1)
      (hcfg_nn ω)).trans hesc
  refine hstep1.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul (by exact_mod_cast Nat.succ_le_succ hj₂_le_j)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show 2 * ((j₂ + 1) * A₁) + 1 ≤ 2 * A_j + 1 by
      dsimp only [A_j]; nlinarith only [hj₂_le_j])) d)
    (by positivity) (by positivity)

private lemma expected_cycleMat_ge_two_core {d L K : ℕ} [NeZero L] (hd : 0 < d)
    {pE q R C_kf C_ord B_esc B_bad : ℝ}
    (T : Finset (Tor d L)) (x₀ y₀ : Lat d)
    (S_j : Finset (Tor d L)) (j j₁ j₂ : ℕ) (hj_sum : j₁ + j₂ = j)
    (hL2 : 2 ≤ L) (hKpos : 0 < K)
    (hp0 : 0 ≤ pE) (hp12 : pE ≤ 1 / 2) (hp1' : pE ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hCkf : 0 ≤ C_kf) (hCord : 0 ≤ C_ord)
    (hR1 : ∀ z : Tor d L, returnRate d L K hd pE q {z} ≤ R)
    (hR2 : ∀ e : TorEdge d L, returnRate d L K hd pE q {e.1, torTip e} ≤ R)
    (hord_bd : ∀ z : Tor d L, ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z ≤ C_ord)
    (goodJ : Cfg d L K → Prop)
    (hkf_pt : ∀ ω : Cfg d L K, goodJ ω → ∀ z : Tor d L,
      (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z ≤ C_kf)
    (h3 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        (1 - ∑ z : Tor d L, (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z)) ≤ B_esc)
    (hbad_J : (∑ ω : Cfg d L K, if ¬ goodJ ω then cfgMass d L K pE q ω else 0) ≤ B_bad) :
    let L1_bd : ℝ := 4 * ((j : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
      (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE)
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω * ((cycleMat d L K hd pE T ω ^ j) (red L y₀) (red L x₀))) -
      ordWalkMat d L hd pE 0 (j * nS d L K) (red L y₀) (red L x₀) ≤
      (C_kf + C_ord) * L1_bd + B_esc + B_bad := by
  intro L1_bd
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1' hq0 hq1
  have hcfg_sum : (∑ ω : Cfg d L K, cfgMass d L K pE q ω) = 1 := sum_cfgMass d L K pE q
  have hexp_lhs : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * ((cycleMat d L K hd pE T ω ^ j) (red L y₀) (red L x₀))) -
        ordWalkMat d L hd pE 0 (j * nS d L K) (red L y₀) (red L x₀) =
      ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ((cycleMat d L K hd pE T ω ^ j) (red L y₀) (red L x₀) -
          ordWalkMat d L hd pE 0 (j * nS d L K) (red L y₀) (red L x₀)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hcfg_sum, one_mul]
  rw [hexp_lhs]
  have hsum_pt := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left
      (cycleMat_ge_two_sub_ordWalkMat_pt hd hCkf T x₀ y₀ S_j j j₁ j₂ hj_sum hp0 hp1'
        hord_bd (goodJ ω) ω (hkf_pt ω))
      (hcfg_nn ω)
  have hRnn : 0 ≤ R := (returnRate_nonneg d L K hd hp0 hp1' hq0 hq1 {0}).trans (hR1 0)
  have h1 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ∑ z : Tor d L, |(((cycleMat d L K hd pE T ω ^ j₁).transpose -
          (ordWalkMat d L hd pE 0 (j₁ * nS d L K)).transpose).mulVec (deltaT d L (red L y₀))) z|) ≤ L1_bd :=
    (expected_multilap_bwd_l1_le d L K hd hL2 hKpos hp0 hp12 hq0 hq1 T hR1 hR2 (red L y₀) j₁).trans (by
      have hj1_le : (j₁ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show j₁ ≤ j by omega)
      dsimp only [L1_bd]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hj1_le (Nat.cast_nonneg K)) hp0) (by norm_num))
        (by positivity)) (by positivity))
  have h2 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ∑ z : Tor d L, |((cycleMat d L K hd pE T ω ^ j₂ -
          ordWalkMat d L hd pE 0 (j₂ * nS d L K)).mulVec (deltaT d L (red L x₀))) z|) ≤ L1_bd :=
    (expected_multilap_fwd_l1_le d L K hd hL2 hKpos hp0 hp12 hq0 hq1 T hR1 hR2 (red L x₀) j₂).trans (by
      have hj2_le : (j₂ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show j₂ ≤ j by omega)
      dsimp only [L1_bd]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hj2_le (Nat.cast_nonneg K)) hp0) (by norm_num))
        (by positivity)) (by positivity))
  simp only [mul_add, Finset.sum_add_distrib] at hsum_pt
  have hpull1 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (C_kf *
        ∑ z : Tor d L, |(((cycleMat d L K hd pE T ω ^ j₁).transpose -
          (ordWalkMat d L hd pE 0 (j₁ * nS d L K)).transpose).mulVec (deltaT d L (red L y₀))) z|)) ≤ C_kf * L1_bd := by
    simp_rw [mul_left_comm (cfgMass d L K pE q _)]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h1 hCkf
  have hpull2 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (C_ord *
        ∑ z : Tor d L, |((cycleMat d L K hd pE T ω ^ j₂ -
          ordWalkMat d L hd pE 0 (j₂ * nS d L K)).mulVec (deltaT d L (red L x₀))) z|)) ≤ C_ord * L1_bd := by
    simp_rw [mul_left_comm (cfgMass d L K pE q _)]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h2 hCord
  have hpull4 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * if ¬ goodJ ω then (1 : ℝ) else 0) ≤ B_bad := by
    have heq : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * if ¬ goodJ ω then (1 : ℝ) else 0) =
        ∑ ω : Cfg d L K, if ¬ goodJ ω then cfgMass d L K pE q ω else 0 :=
      Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [heq]; exact hbad_J
  rw [add_mul]
  exact hsum_pt.trans (add_le_add (add_le_add (add_le_add hpull1 hpull2) h3)
    ((le_of_eq (Finset.sum_congr rfl fun _ _ => congr_arg _ (if_congr Iff.rfl rfl rfl))).trans hpull4))

lemma expected_cycleMat_ge_two_sub_ordWalkMat_le {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d) (hd : 0 < d)
    (P : DiscreteCoreParams d hd3) {β pE q p p_near R : ℝ}
    (T : Finset (Tor d L)) (x₀ y₀ : Lat d) (hxT : red L x₀ ∈ T)
    (j A₁ M_laps : ℕ) (hj2 : 2 ≤ j) (hjM : j ≤ M_laps)
    (hβ : 1 ≤ β) (hL2 : 2 ≤ L)
    (hA₁ : P.C_kp * β ≤ (A₁ : ℝ))
    (hA_min : max P.A_nash P.A_flow_min ≤ (((j + 1) * A₁ : ℕ) : ℝ))
    (hL_A : 100 * ((((j + 1) * A₁ : ℕ) : ℝ) + 1) ≤ (L : ℝ))
    (hK100 : 100 ≤ K) (hK2A : 2 * A₁ ^ 2 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100) (hp1' : pE ≤ 1) (hp_ub : pE ≤ β / (K : ℝ))
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_eq : pE = 1 - Real.exp (-β / (K : ℝ)))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp_nn : 0 ≤ p) (hp_le : p ≤ P.p₀_sp) (hpnear_nn : 0 ≤ p_near)
    (hR1 : ∀ z : Tor d L, returnRate d L K hd pE q {z} ≤ R)
    (hR2 : ∀ e : TorEdge d L, returnRate d L K hd pE q {e.1, torTip e} ≤ R)
    (hSparse : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, by omega⟩
        then cfgMass d L K pE q ω else 0) ≤ p ^ F_T.card)
    (hNear2d : ∀ F_T : Finset (Tor d L), F_T.card = 2 * d →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, by omega⟩
        then cfgMass d L K pE q ω else 0) ≤ p_near ^ (2 * d))
    (hL_heat : 4 * Real.pi * ((M_laps : ℝ) * β) * ((M_laps : ℝ) * β) ^ ((1 : ℝ) / 2) ≤ (L : ℝ))
    (hK_frob : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
        ((M_laps * K : ℕ) : ℝ) *
          (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
          (β / (K : ℝ)) ^ 2 ≤ ((M_laps : ℝ) * β) ^ (-(d : ℝ) / 2)) :
    let A_j : ℕ := (j + 1) * A₁
    let P_irreg : ℝ := P.C_sp * (A_j : ℝ) ^ d * p_near ^ (2 * d) +
      P.C_sp * Real.exp (-P.c_sp * (A_j : ℝ) ^ P.ξ_sp)
    let L1_bd : ℝ := 4 * ((j : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
      (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE)
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω * ((cycleMat d L K hd pE T ω ^ j) (red L y₀) (red L x₀))) -
      ordWalkMat d L hd pE 0 (j * nS d L K) (red L y₀) (red L x₀) ≤
      ((5 : ℝ) ^ ((d : ℝ) / 2) * P.C_dec + (3 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d + 1)) *
        ((j : ℝ) * β) ^ (-(d : ℝ) / 2) * L1_bd +
      ((j + 1 : ℕ) : ℝ) * ((2 * A_j + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) +
      4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := by
  intro A_j P_irreg L1_bd
  have hKpos : 0 < K := by omega
  have hβ_pos : 0 < β := by linarith
  have hp12 : pE ≤ 1 / 2 := by linarith
  set j₂ : ℕ := if j = 2 then 1 else 2 * (j / 3)
  set j₁ : ℕ := j - j₂
  have hj_sum : j₁ + j₂ = j := by dsimp only [j₁, j₂]; split_ifs <;> omega
  have hj₁_pos : 1 ≤ j₁ := by dsimp only [j₁, j₂]; split_ifs <;> omega
  have hj₁_leM : j₁ ≤ M_laps := by omega
  have hj_le_3j1 : j ≤ 3 * j₁ := by dsimp only [j₁, j₂]; split_ifs <;> omega
  have hj₂_le_j : j₂ ≤ j := by omega
  set C_ord : ℝ := (3 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d + 1) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2)
  set C_kf : ℝ := (5 : ℝ) ^ ((d : ℝ) / 2) * P.C_dec * ((j : ℝ) * β) ^ (-(d : ℝ) / 2)
  have hCkf_nn : 0 ≤ C_kf := by dsimp only [C_kf]; have := P.hCdec; positivity
  have hCord_nn : 0 ≤ C_ord := by dsimp only [C_ord]; positivity
  have hord_bd : ∀ z : Tor d L, ordWalkMat d L hd pE 0 (j₁ * nS d L K) (red L y₀) z ≤ C_ord := fun z => by
    rw [hp_eq]
    have hnE_pos : 0 < nE d L := nE_pos d L hd
    have hdiv_eq : (j₁ * nS d L K) / nE d L - 0 / nE d L = j₁ * K := by
      rw [Nat.zero_div, Nat.sub_zero, nS, ← Nat.mul_assoc, Nat.mul_div_cancel _ hnE_pos]
    have hβK1 : β / (K : ℝ) ≤ 1 := by linarith [hp_lb.trans hp1]
    have h1 := ordWalkMat_entry_le_of_laps d L K hd hβ (by omega) hβK1 hj₁_pos hj₁_leM hL_heat hK_frob
      (Nat.zero_le _) (by rw [hdiv_eq]; exact Nat.mul_le_mul_right K hj₁_leM) (by rw [hdiv_eq]) (red L y₀) z
    have hpow : ((j₁ : ℝ) * β) ^ (-(d : ℝ) / 2) ≤ (3 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) := by
      have hle : (j : ℝ) * β ≤ 3 * ((j₁ : ℝ) * β) := by
        have h3 : (j : ℝ) ≤ 3 * (j₁ : ℝ) := by exact_mod_cast hj_le_3j1
        nlinarith only [h3, hβ_pos]
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (j : ℝ) * β) hle
        (by linarith [Nat.cast_nonneg (α := ℝ) d] : -(d : ℝ) / 2 ≤ 0)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity : (0 : ℝ) ≤ (j₁ : ℝ) * β),
        show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)] at h2
      have h3p : (0 : ℝ) < (3 : ℝ) ^ ((d : ℝ) / 2) := by positivity
      rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring]
      calc ((j₁ : ℝ) * β) ^ (-((d : ℝ) / 2))
          = (3 : ℝ) ^ ((d : ℝ) / 2) * (((3 : ℝ) ^ ((d : ℝ) / 2))⁻¹ * ((j₁ : ℝ) * β) ^ (-((d : ℝ) / 2))) := by
            field_simp [h3p.ne']
        _ ≤ (3 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-((d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left h2 h3p.le
    calc ordWalkMat d L hd (1 - Real.exp (-β / (K : ℝ))) 0 (j₁ * nS d L K) (red L y₀) z
        ≤ ((2 : ℝ) ^ d + 1) * ((j₁ : ℝ) * β) ^ (-(d : ℝ) / 2) := h1
      _ ≤ ((2 : ℝ) ^ d + 1) * ((3 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C_ord := by dsimp only [C_ord]; ring
  set S_j : Finset (Tor d L) := ballT d L (red L x₀) (A_j : ℝ)
  have hbad_J := prob_not_goodJLaps_le hd3 hd P T x₀ j A_j hA_min hL_A hK100
    hp0 hp1' hp_ub hq0 hq1 hp_nn hp_le hpnear_nn hSparse hNear2d
  have hkf_pt : ∀ ω : Cfg d L K, goodJLaps hd3 hd P T x₀ j A_j ω → ∀ z : Tor d L,
      (killedFwd d L K hd pE T ω S_j 0 (nS d L K))^[j₂] (deltaT d L (red L x₀)) z ≤ C_kf :=
    fun ω hg z => killedFwd_goodJLaps_pt hd3 hd P T x₀ hxT j A_j hj2 hβ hL2 hA_min hL_A hK100
      hp0 hp1 hp_lb hp_small ω hg z
  have h3 := expected_cycleMat_ge_two_escape hd3 hd P T x₀ j j₂ A₁ hj₂_le_j
    hβ hL2 hA₁ hK2A hp0 hp1' hp_ub hq0 hq1
  have hcore := expected_cycleMat_ge_two_core hd T x₀ y₀ S_j j j₁ j₂ hj_sum hL2 hKpos
    hp0 hp12 hp1' hq0 hq1 hCkf_nn hCord_nn hR1 hR2 hord_bd
    (goodJLaps hd3 hd P T x₀ j A_j) hkf_pt h3 hbad_J
  have hcomb : (C_kf + C_ord) * L1_bd =
      ((5 : ℝ) ^ ((d : ℝ) / 2) * P.C_dec + (3 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d + 1)) *
        ((j : ℝ) * β) ^ (-(d : ℝ) / 2) * L1_bd := by
    dsimp only [C_kf, C_ord]; ring
  dsimp only [L1_bd] at hcomb
  dsimp only at hcore
  rw [hcomb] at hcore
  exact hcore

end DiscreteMidpointCoupling

end TothCapstone

end
