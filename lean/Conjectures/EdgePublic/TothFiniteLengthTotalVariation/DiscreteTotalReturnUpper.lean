import Mathlib
import Conjectures.EdgePublic.TothFiniteLengthTotalVariation.DiscreteWalkCoupling

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical Real
open Finset Matrix

section DiscreteTotalReturnUpper

variable (d L K : ℕ) [NeZero L]

/-! ## Section 1: 4-Interval Good-Time Probability & Fixed-Lap Diagonal Bound -/

private lemma prob_bad_interval_le_tr {pE q P_bad : ℝ}
    (hK300 : 300 ≤ K) (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hP_nn : 0 ≤ P_bad)
    (I : Finset ℕ) (hI_lo : K / 16 + K / 19 ≤ I.card) (hI_hi : I.card ≤ K / 7)
    (P : Cfg d L K → ℕ → Prop) [∀ ω, DecidablePred (P ω)]
    (hP_bd : ∀ k ∈ I, (∑ ω : Cfg d L K, if ¬ P ω k then cfgMass d L K pE q ω else 0) ≤ P_bad) :
    (∑ ω : Cfg d L K, if (I.filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) ≤ 4 * P_bad := by
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1' hq0 hq1
  have hK19_pos : (0 : ℝ) < ((K / 19 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K / 19 by omega)
  have hcard_le : (I.card : ℝ) ≤ 4 * ((K / 19 : ℕ) : ℝ) := by
    exact_mod_cast (show I.card ≤ 4 * (K / 19) by omega)
  have hmarkov : ((K / 19 : ℕ) : ℝ) *
      (∑ ω : Cfg d L K, if (I.filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) ≤
      (I.card : ℝ) * P_bad := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              ∑ k ∈ I, if ¬ P ω k then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun ω _ => ?_
            by_cases hlt : (I.filter (P ω)).card < K / 16
            · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
              have hcomp : (I.filter (P ω)).card + (I.filter (fun k => ¬ P ω k)).card = I.card := by
                rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
                have hun : I.filter (P ω) ∪ I.filter (fun k => ¬ P ω k) = I := by
                  ext k; simp only [Finset.mem_union, Finset.mem_filter]; tauto
                rw [hun]
              have hge : ((K / 19 : ℕ) : ℝ) ≤ ((I.filter (fun k => ¬ P ω k)).card : ℝ) := by
                exact_mod_cast (show K / 19 ≤ (I.filter (fun k => ¬ P ω k)).card by omega)
              rw [Finset.sum_boole, mul_comm]
              exact mul_le_mul_of_nonneg_left hge (hcfg_nn ω)
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), mul_zero]
              exact mul_nonneg (hcfg_nn ω) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      _ = ∑ k ∈ I, ∑ ω : Cfg d L K, if ¬ P ω k then cfgMass d L K pE q ω else 0 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      _ ≤ ∑ _k ∈ I, P_bad := Finset.sum_le_sum hP_bd
      _ = (I.card : ℝ) * P_bad := by rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : ((K / 19 : ℕ) : ℝ) *
      (∑ ω : Cfg d L K, if (I.filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) ≤
      ((K / 19 : ℕ) : ℝ) * (4 * P_bad) :=
    hmarkov.trans ((mul_le_mul_of_nonneg_right hcard_le hP_nn).trans_eq (by ring))
  exact le_of_mul_le_mul_left h1 hK19_pos

private def isGood4Slice {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d) (P : DiscreteCoreParams d hd3)
    (A₁ : ℕ) (ω : Cfg d L K) (s : ℕ) : Prop :=
  ∃ hs : s < K, isBellFreeSlice d L K (by omega) ω s ∧
    ∀ z : Lat d, rho z 0 ≤ 11 * (A₁ : ℝ) →
      ((liftBlocked d L 0 (blockedSlice d L K (by omega) {0} ω ⟨s, hs⟩)).filter
        (fun y => rho y z ≤ (P.M_nash : ℝ))).card < 2 * d

private def isGood4Event {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d) (P : DiscreteCoreParams d hd3)
    (A₁ : ℕ) (ω : Cfg d L K) : Prop :=
  isBellFreeSlice d L K (by omega) ω (K / 2) ∧
  (K / 16 : ℕ) ≤ ((Finset.Ico 0 (K / 8)).filter (isGood4Slice hd3 P A₁ ω)).card ∧
  (K / 16 : ℕ) ≤ ((Finset.Ico (K / 8) (K / 4)).filter (isGood4Slice hd3 P A₁ ω)).card ∧
  (K / 16 : ℕ) ≤ ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (isGood4Slice hd3 P A₁ ω)).card ∧
  (K / 16 : ℕ) ≤ ((Finset.Ico (7 * K / 8) K).filter (isGood4Slice hd3 P A₁ ω)).card

private lemma prob_not_isGood4Event_le {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d)
    (P : DiscreteCoreParams d hd3) {β pE q : ℝ} (A₁ : ℕ)
    (hK300 : 300 ≤ K) (hβ1 : 1 ≤ β)
    (hA₁_nash : P.A_nash ≤ (A₁ : ℝ)) (hA₁_flow : P.A_flow_min ≤ (A₁ : ℝ))
    (hL_A₁ : 100 * ((A₁ : ℝ) + 1) ≤ (L : ℝ))
    (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (hp_ub : pE ≤ β / (K : ℝ))
    (hq0 : 0 < q) (hq1 : q < 1) (hp_le_p0 : β ^ (-(9 : ℝ) / 10) ≤ P.p₀_sp)
    (hSparse : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, by omega⟩
        then cfgMass d L K pE q ω else 0) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F_T.card) :
    let P_irreg : ℝ := P.C_sp * (A₁ : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
      P.C_sp * Real.exp (-P.c_sp * (A₁ : ℝ) ^ P.ξ_sp)
    (∑ ω : Cfg d L K, if ¬ isGood4Event hd3 P A₁ ω then cfgMass d L K pE q ω else 0) ≤
      17 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := by
  have hd : 0 < d := by omega
  have hKpos : 0 < K := by omega
  have hβ_pos : 0 < β := by linarith
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω :=
    cfgMass_nonneg d L K hp0 hp1' hq0.le hq1.le
  set P_irreg : ℝ := P.C_sp * (A₁ : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
    P.C_sp * Real.exp (-P.c_sp * (A₁ : ℝ) ^ P.ξ_sp)
  have hPirreg_nn : 0 ≤ P_irreg := add_nonneg (by have := P.hCsp; positivity)
    (mul_nonneg P.hCsp.le (Real.exp_pos _).le)
  have hPnn : 0 ≤ (nE d L : ℝ) * (β / (K : ℝ)) + P_irreg := add_nonneg (by positivity) hPirreg_nn
  have hbad_slice : ∀ s : ℕ, s < K →
      (∑ ω : Cfg d L K, if ¬ isGood4Slice hd3 P A₁ ω s then cfgMass d L K pE q ω else 0) ≤
        (nE d L : ℝ) * (β / (K : ℝ)) + P_irreg := fun s hs => by
    let x0 : Fin 1 → Lat d := fun _ => 0
    have hx0_inj : Function.Injective (fun i : Fin 1 => red L (x0 i)) := fun a b _ => Subsingleton.elim a b
    have hbf := (prob_not_bellFreeSlice_le d L K hd hp0 hp1' hq0.le hq1.le ⟨s, hs⟩).trans
      (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _))
    have hA1_ge1 : 1 ≤ (A₁ : ℝ) := P.hAnash.trans hA₁_nash
    have hirr := (P.hSliceDual L K 1 (pE := pE) (q := q) (p := β ^ (-(9 : ℝ) / 10))
      (A := (A₁ : ℝ)) (s := 1) {0} x0 ⟨s, hs⟩ hKpos hp0 hp1' hq0.le hq1.le
      (Real.rpow_nonneg hβ_pos.le _) hp_le_p0 hA₁_flow le_rfl hA1_ge1 hL_A₁ hx0_inj hSparse).1 ⟨0, by omega⟩
    have hunion : (∑ ω : Cfg d L K, if ¬ isGood4Slice hd3 P A₁ ω s then cfgMass d L K pE q ω else 0) ≤
        (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω s then cfgMass d L K pE q ω else 0) +
        (∑ ω : Cfg d L K, if ¬ (∀ z : Lat d, rho z 0 ≤ 11 * (A₁ : ℝ) →
            ((liftBlocked d L 0 (blockedSlice d L K hd {0} ω ⟨s, hs⟩)).filter
              (fun y => rho y z ≤ (P.M_nash : ℝ))).card < 2 * d)
          then cfgMass d L K pE q ω else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => by
        split_ifs with hg h1 h2 <;> first | linarith [hcfg_nn ω] | exact absurd ⟨hs, by tauto, by tauto⟩ hg
    have hbf' : (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω s then cfgMass d L K pE q ω else 0) ≤
        (nE d L : ℝ) * (β / (K : ℝ)) := hbf
    have hirr' : (∑ ω : Cfg d L K, if ¬ (∀ z : Lat d, rho z 0 ≤ 11 * (A₁ : ℝ) →
            ((liftBlocked d L 0 (blockedSlice d L K hd {0} ω ⟨s, hs⟩)).filter
              (fun y => rho y z ≤ (P.M_nash : ℝ))).card < 2 * d)
          then cfgMass d L K pE q ω else 0) ≤ P_irreg := by dsimp only [P_irreg]; exact hirr
    exact hunion.trans (add_le_add hbf' hirr')
  let kf : Fin K := ⟨K / 2, by omega⟩
  have hb0 := (prob_not_bellFreeSlice_le d L K hd hp0 hp1' hq0.le hq1.le kf).trans
    (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _))
  have hb1 := prob_bad_interval_le_tr d L K hK300 hp0 hp1' hq0.le hq1.le hPnn (Finset.Ico 0 (K / 8))
    (by rw [Nat.card_Ico]; omega) (by rw [Nat.card_Ico]; omega) (isGood4Slice hd3 P A₁)
    (fun s hs => hbad_slice s (by have := (Finset.mem_Ico.mp hs).2; omega))
  have hb2 := prob_bad_interval_le_tr d L K hK300 hp0 hp1' hq0.le hq1.le hPnn (Finset.Ico (K / 8) (K / 4))
    (by rw [Nat.card_Ico]; omega) (by rw [Nat.card_Ico]; omega) (isGood4Slice hd3 P A₁)
    (fun s hs => hbad_slice s (by have := (Finset.mem_Ico.mp hs).2; omega))
  have hb3 := prob_bad_interval_le_tr d L K hK300 hp0 hp1' hq0.le hq1.le hPnn (Finset.Ico (3 * K / 4) (7 * K / 8))
    (by rw [Nat.card_Ico]; omega) (by rw [Nat.card_Ico]; omega) (isGood4Slice hd3 P A₁)
    (fun s hs => hbad_slice s (by have := (Finset.mem_Ico.mp hs).2; omega))
  have hb4 := prob_bad_interval_le_tr d L K hK300 hp0 hp1' hq0.le hq1.le hPnn (Finset.Ico (7 * K / 8) K)
    (by rw [Nat.card_Ico]; omega) (by rw [Nat.card_Ico]; omega) (isGood4Slice hd3 P A₁)
    (fun s hs => hbad_slice s (Finset.mem_Ico.mp hs).2)
  have hu : (∑ ω : Cfg d L K, if ¬ isGood4Event hd3 P A₁ ω then cfgMass d L K pE q ω else 0) ≤
      (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω (K / 2) then cfgMass d L K pE q ω else 0) +
      (∑ ω : Cfg d L K, if ((Finset.Ico 0 (K / 8)).filter (isGood4Slice hd3 P A₁ ω)).card < K / 16 then cfgMass d L K pE q ω else 0) +
      (∑ ω : Cfg d L K, if ((Finset.Ico (K / 8) (K / 4)).filter (isGood4Slice hd3 P A₁ ω)).card < K / 16 then cfgMass d L K pE q ω else 0) +
      (∑ ω : Cfg d L K, if ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (isGood4Slice hd3 P A₁ ω)).card < K / 16 then cfgMass d L K pE q ω else 0) +
      (∑ ω : Cfg d L K, if ((Finset.Ico (7 * K / 8) K).filter (isGood4Slice hd3 P A₁ ω)).card < K / 16 then cfgMass d L K pE q ω else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hnn := hcfg_nn ω
    have h0n : 0 ≤ if ¬ isBellFreeSlice d L K hd ω (K / 2) then cfgMass d L K pE q ω else 0 := by split_ifs <;> linarith
    have h1n : 0 ≤ if ((Finset.Ico 0 (K / 8)).filter (isGood4Slice hd3 P A₁ ω)).card < K / 16 then cfgMass d L K pE q ω else 0 := by split_ifs <;> linarith
    have h2n : 0 ≤ if ((Finset.Ico (K / 8) (K / 4)).filter (isGood4Slice hd3 P A₁ ω)).card < K / 16 then cfgMass d L K pE q ω else 0 := by split_ifs <;> linarith
    have h3n : 0 ≤ if ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (isGood4Slice hd3 P A₁ ω)).card < K / 16 then cfgMass d L K pE q ω else 0 := by split_ifs <;> linarith
    have h4n : 0 ≤ if ((Finset.Ico (7 * K / 8) K).filter (isGood4Slice hd3 P A₁ ω)).card < K / 16 then cfgMass d L K pE q ω else 0 := by split_ifs <;> linarith
    by_cases hg : isGood4Event hd3 P A₁ ω
    · rw [ite_eq_right_iff.mpr (fun h => absurd hg h)]; linarith
    · rw [ite_eq_left_iff.mpr (fun h => absurd hg h)]
      by_cases h0 : ¬ isBellFreeSlice d L K hd ω (K / 2)
      · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]; linarith
      · by_cases h1 : ((Finset.Ico 0 (K / 8)).filter (isGood4Slice hd3 P A₁ ω)).card < K / 16
        · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h)]; linarith
        · by_cases h2 : ((Finset.Ico (K / 8) (K / 4)).filter (isGood4Slice hd3 P A₁ ω)).card < K / 16
          · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)]; linarith
          · by_cases h3 : ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (isGood4Slice hd3 P A₁ ω)).card < K / 16
            · rw [ite_eq_left_iff.mpr (fun h => absurd h3 h)]; linarith
            · have h4 : ((Finset.Ico (7 * K / 8) K).filter (isGood4Slice hd3 P A₁ ω)).card < K / 16 := by
                by_contra h4'; exact hg ⟨not_not.mp h0, not_lt.mp h1, not_lt.mp h2, not_lt.mp h3, not_lt.mp h4'⟩
              rw [ite_eq_left_iff.mpr (fun h => absurd h4 h)]; linarith
  have hb0' : (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω (K / 2) then cfgMass d L K pE q ω else 0) ≤
      (nE d L : ℝ) * (β / (K : ℝ)) := hb0
  linarith [hu, hb0', hb1, hb2, hb3, hb4, hPirreg_nn]

private lemma killedBwd_mid_pointwise_of_good4 {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d)
    (P : DiscreteCoreParams d hd3) {β pE : ℝ} (A₁ : ℕ) (ω : Cfg d L K)
    (hL2 : 2 ≤ L) (hK300 : 300 ≤ K) (hβ1 : 1 ≤ β)
    (hA₁_nash : P.A_nash ≤ (A₁ : ℝ)) (hL_A₁ : 100 * ((A₁ : ℝ) + 1) ≤ (L : ℝ))
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hg : isGood4Event hd3 P A₁ ω) (z : Tor d L) :
    killedBwd d L K (by omega) pE {0} ω (ballT d L 0 (A₁ : ℝ)) ((K / 2) * nE d L) (nS d L K) (deltaT d L 0) z ≤
      P.C_dec * β ^ (-(d : ℝ) / 2) := by
  have hd : 0 < d := by omega
  have hβ_pos : 0 < β := by linarith
  set mk := (K / 2) * nE d L
  have hmk_le : mk ≤ nS d L K := Nat.mul_le_mul_right _ (Nat.div_le_self K 2)
  set S₁ : Finset (Tor d L) := ballT d L 0 (A₁ : ℝ)
  let kf : Fin K := ⟨K / 2, by omega⟩
  by_cases hzS : z ∈ S₁
  · by_cases hzB : z ∈ blockedSlice d L K hd {0} ω kf
    · have h0B : (0 : Tor d L) ∉ blockedAt d L K hd {0} ω 0 :=
        Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd {0} ω) (Finset.mem_singleton_self 0)
      have hlast : (⟨nS d L K, Nat.lt_succ_of_le le_rfl⟩ : Fin (nS d L K + 1)) = Fin.last (nS d L K) :=
        Fin.ext rfl
      have hzB' : z ∈ blockedAt d L K hd {0} ω ⟨mk, by omega⟩ := hzB
      have hzero : killedBwd d L K hd pE {0} ω S₁ mk (nS d L K) (deltaT d L 0) z = 0 :=
        killedBwd_zero_on_blocked d L K hd hL2 pE {0} ω S₁ hmk_le le_rfl (v := deltaT d L 0)
          (fun w hw => by
            rw [hlast, blockedAt_last_eq_zero d L K hd hL2 {0} ω] at hw
            unfold deltaT; split_ifs with h
            · subst h; exact absurd hw h0B
            · rfl) z hzB'
      rw [hzero]; have := P.hCdec; positivity
    · have hred0 : red L (0 : Lat d) = 0 := by funext i; simp [red]
      have h0S : (0 : Tor d L) ∈ ballT d L (red L (0 : Lat d)) (A₁ : ℝ) := by
        rw [hred0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rhoT_self]⟩
      have h0B : (0 : Tor d L) ∉ blockedAt d L K hd {0} ω 0 :=
        Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd {0} ω) (Finset.mem_singleton_self 0)
      have hfilt : ∀ I : Finset ℕ, (I.filter (isGood4Slice hd3 P A₁ ω)).card =
          (I.filter (fun k => ∃ hk : k < K, isBellFreeSlice d L K hd ω k ∧
            ∀ z : Lat d, rho z 0 ≤ 11 * (A₁ : ℝ) →
              ((liftBlocked d L 0 (blockedSlice d L K hd {0} ω ⟨k, hk⟩)).filter
                (fun y => rho y z ≤ (P.M_nash : ℝ))).card < 2 * d)).card := fun I =>
        congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
      have hmp := (P.hMidPtwise L K {0} ω 0 (A₁ : ℝ) hβ1 hA₁_nash hL_A₁ hK300
        hp0 hp1 hp_small hp_lb
        (hfilt _ ▸ hg.2.1) (hfilt _ ▸ hg.2.2.1) (hfilt _ ▸ hg.2.2.2.1) (hfilt _ ▸ hg.2.2.2.2)
        kf (by dsimp only [kf]; omega) (by dsimp only [kf]; omega) hg.1 0 z
        h0S (by rwa [hred0]) h0B hzB).2
      rw [hred0] at hmp; exact hmp
  · rw [killedBwd_support d L K hd pE {0} ω S₁ hmk_le le_rfl _ hzS]
    have := P.hCdec; positivity

/-- Pointwise-in-parameters diagonal comparison `E[(cycleMat ^ j) 0 0] ≤ (ordWalkMat 0 (j*nS)) 0 0 + err`
for any `j ≥ 1`, using the half-lap split at `mk = (K / 2) * nE`. -/
private lemma expected_cycleMat_pow_diag_sub_ord_le {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d)
    (P : DiscreteCoreParams d hd3) {β pE q R M_ord : ℝ} (A₁ j : ℕ)
    (hL2 : 2 ≤ L) (hK300 : 300 ≤ K) (hβ1 : 1 ≤ β) (hj : 1 ≤ j)
    (hA₁_ge : P.C_kp * β ≤ (A₁ : ℝ)) (hA₁_nash : P.A_nash ≤ (A₁ : ℝ))
    (hA₁_flow : P.A_flow_min ≤ (A₁ : ℝ)) (hL_A₁ : 100 * ((A₁ : ℝ) + 1) ≤ (L : ℝ))
    (hK2A₁ : 2 * A₁ ^ 2 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100) (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_ub : pE ≤ β / (K : ℝ)) (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hp_le_p0 : β ^ (-(9 : ℝ) / 10) ≤ P.p₀_sp)
    (hSparse : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, by omega⟩
        then cfgMass d L K pE q ω else 0) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F_T.card)
    (hR1 : ∀ x : Tor d L, returnRate d L K (by omega) pE q {x} ≤ R)
    (hR2 : ∀ e : TorEdge d L, returnRate d L K (by omega) pE q {e.1, torTip e} ≤ R)
    (hM_nn : 0 ≤ M_ord)
    (hOrd_pt : ∀ z : Tor d L, ordWalkMat d L (by omega) pE 0 ((j - 1) * nS d L K + (K / 2) * nE d L) z 0 ≤ M_ord) :
    let hd : 0 < d := by omega
    let P_irreg : ℝ := P.C_sp * (A₁ : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
      P.C_sp * Real.exp (-P.c_sp * (A₁ : ℝ) ^ P.ξ_sp)
    let L1_err : ℝ := 4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
      (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE)
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (cycleMat d L K hd pE {0} ω ^ j) 0 0) ≤
      ordWalkMat d L hd pE 0 (j * nS d L K) 0 0 +
      4 * Real.exp (-P.c_kp * β) +
      34 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) +
      (P.C_dec * β ^ (-(d : ℝ) / 2) * (j : ℝ) + M_ord) * L1_err := by
  have hd : 0 < d := by omega
  have hKpos : 0 < K := by omega
  have hβ_pos : 0 < β := by linarith
  have hp12 : pE ≤ 1 / 2 := by linarith
  have hp1' : pE ≤ 1 := by linarith
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω :=
    cfgMass_nonneg d L K hp0 hp1' hq0.le hq1.le
  set mk := (K / 2) * nE d L
  have hmk_le : mk ≤ nS d L K := Nat.mul_le_mul_right _ (Nat.div_le_self K 2)
  set S₁ : Finset (Tor d L) := ballT d L 0 (A₁ : ℝ)
  set P_irreg : ℝ := P.C_sp * (A₁ : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
    P.C_sp * Real.exp (-P.c_sp * (A₁ : ℝ) ^ P.ξ_sp)
  set L1_err : ℝ := 4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
    (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE)
  have hbad_good4 := prob_not_isGood4Event_le hd3 P A₁ hK300 hβ1 hA₁_nash hA₁_flow hL_A₁
    hp0 hp1' hp_ub hq0 hq1 hp_le_p0 hSparse
  have hord_fac : ordWalkMat d L hd pE 0 (j * nS d L K) =
      ordWalkMat d L hd pE mk (nS d L K) * ordWalkMat d L hd pE 0 ((j - 1) * nS d L K + mk) := by
    have h1 : j * nS d L K = (j * K) * nE d L := by unfold nS; ring
    have h2 : (j - 1) * nS d L K + mk = ((j - 1) * K + K / 2) * nE d L := by dsimp only [mk]; unfold nS; ring
    have h3 : nS d L K = (K / 2 + (K - K / 2)) * nE d L := by
      unfold nS; rw [Nat.add_sub_of_le (Nat.div_le_self K 2)]
    rw [h1, h2]
    have heq1 := ordWalkMat_mul_nE d L hd pE 0 (j * K)
    have heq2 := ordWalkMat_mul_nE d L hd pE (K / 2) (K - K / 2)
    have heq3 := ordWalkMat_mul_nE d L hd pE 0 ((j - 1) * K + K / 2)
    simp only [Nat.zero_mul, Nat.zero_add] at heq1 heq3
    rw [show mk = (K / 2) * nE d L from rfl, h3, heq1, heq2, heq3, ← pow_add]
    congr 1
    have hK2 : K / 2 ≤ K := Nat.div_le_self K 2
    have hjm : (j - 1) * K + K = j * K := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hj]
    omega
  let K₁ : Cfg d L K → Matrix (Tor d L) (Tor d L) ℝ := fun ω =>
    matRange d L K hd pE {0} ω 0 mk * cycleMat d L K hd pE {0} ω ^ (j - 1)
  let K₂ : Cfg d L K → Matrix (Tor d L) (Tor d L) ℝ := fun ω =>
    matRange d L K hd pE {0} ω mk (nS d L K)
  let P₁ : Matrix (Tor d L) (Tor d L) ℝ := ordWalkMat d L hd pE 0 ((j - 1) * nS d L K + mk)
  let P₂ : Matrix (Tor d L) (Tor d L) ℝ := ordWalkMat d L hd pE mk (nS d L K)
  let v_kill : Cfg d L K → Tor d L → ℝ := fun ω =>
    killedBwd d L K hd pE {0} ω S₁ mk (nS d L K) (deltaT d L 0)
  have hpt_ω : ∀ ω : Cfg d L K,
      (cycleMat d L K hd pE {0} ω ^ j) 0 0 - ordWalkMat d L hd pE 0 (j * nS d L K) 0 0 ≤
        2 * (1 - ∑ z : Tor d L, v_kill ω z) +
        (if ¬ isGood4Event hd3 P A₁ ω then (2 : ℝ) else 0) +
        P.C_dec * β ^ (-(d : ℝ) / 2) * ∑ z : Tor d L, |((K₁ ω - P₁).mulVec (deltaT d L 0)) z| +
        M_ord * ∑ z : Tor d L, |(((K₂ ω).transpose - P₂.transpose).mulVec (deltaT d L 0)) z| := fun ω => by
    have hcy_fac : cycleMat d L K hd pE {0} ω ^ j = K₂ ω * K₁ ω := by
      have hj1 : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
      conv_lhs => rw [hj1, pow_succ']
      have hsplit : cycleMat d L K hd pE {0} ω = K₂ ω * matRange d L K hd pE {0} ω 0 mk :=
        (matRange_mul d L K hd pE {0} ω (Nat.zero_le _) hmk_le le_rfl).symm
      dsimp only [K₁]
      conv_lhs => arg 1; rw [hsplit]
      rw [Matrix.mul_assoc]
    have hdiff_ip : (cycleMat d L K hd pE {0} ω ^ j) 0 0 - ordWalkMat d L hd pE 0 (j * nS d L K) 0 0 =
        ipT d L ((K₂ ω).transpose.mulVec (deltaT d L 0)) (((K₁ ω - P₁).mulVec (deltaT d L 0))) +
        ipT d L (((K₂ ω).transpose - P₂.transpose).mulVec (deltaT d L 0)) (P₁.mulVec (deltaT d L 0)) := by
      rw [hcy_fac, hord_fac]
      have hent : ∀ M₁ M₂ : Matrix (Tor d L) (Tor d L) ℝ,
          (M₂ * M₁) 0 0 = ipT d L (M₂.transpose.mulVec (deltaT d L 0)) (M₁.mulVec (deltaT d L 0)) := fun M₁ M₂ => by
        unfold ipT; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, deltaT]
        simp
      rw [hent (K₁ ω) (K₂ ω), hent P₁ P₂]
      unfold ipT; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Matrix.sub_mulVec, Pi.sub_apply]; ring
    rw [hdiff_ip]
    have ht2 : ipT d L (((K₂ ω).transpose - P₂.transpose).mulVec (deltaT d L 0)) (P₁.mulVec (deltaT d L 0)) ≤
        M_ord * ∑ z : Tor d L, |(((K₂ ω).transpose - P₂.transpose).mulVec (deltaT d L 0)) z| := by
      unfold ipT; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have hPz : P₁.mulVec (deltaT d L 0) z = ordWalkMat d L hd pE 0 ((j - 1) * nS d L K + mk) z 0 := by
        simp [P₁, Matrix.mulVec, dotProduct, deltaT]
      have hP_nn : 0 ≤ P₁.mulVec (deltaT d L 0) z := by
        rw [hPz]; exact ordWalkMat_nonneg d L hd hp0 hp1' (Nat.zero_le _) z 0
      have hP_le : P₁.mulVec (deltaT d L 0) z ≤ M_ord := hPz ▸ hOrd_pt z
      calc (((K₂ ω).transpose - P₂.transpose).mulVec (deltaT d L 0)) z * (P₁.mulVec (deltaT d L 0)) z
          ≤ |(((K₂ ω).transpose - P₂.transpose).mulVec (deltaT d L 0)) z| * (P₁.mulVec (deltaT d L 0)) z :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hP_nn
        _ ≤ |(((K₂ ω).transpose - P₂.transpose).mulVec (deltaT d L 0)) z| * M_ord :=
            mul_le_mul_of_nonneg_left hP_le (abs_nonneg _)
        _ = M_ord * |(((K₂ ω).transpose - P₂.transpose).mulVec (deltaT d L 0)) z| := mul_comm _ _
    have hK1P1_bd : ∀ z : Tor d L, |((K₁ ω - P₁).mulVec (deltaT d L 0)) z| ≤ 2 := fun z => by
      have hK1_nn : 0 ≤ ((K₁ ω).mulVec (deltaT d L 0)) z := by
        dsimp only [K₁]; rw [← Matrix.mulVec_mulVec]
        refine Finset.sum_nonneg fun w _ => mul_nonneg (matRange_nonneg d L K hd hp0 hp1' {0} ω (Nat.zero_le _) hmk_le z w) ?_
        simpa [Matrix.mulVec, dotProduct, deltaT] using cycleMat_pow_nonneg hd hp0 hp1' {0} ω (j - 1) w 0
      have hK1_le1 : ((K₁ ω).mulVec (deltaT d L 0)) z ≤ 1 := by
        have hsum : ∑ w : Tor d L, ((K₁ ω).mulVec (deltaT d L 0)) w = 1 := by
          dsimp only [K₁]; rw [← Matrix.mulVec_mulVec]
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, matRange_col_sum d L K hd pE {0} ω (Nat.zero_le _) hmk_le, one_mul]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, cycleMat_pow_col_sum hd pE {0} ω (j - 1), one_mul]
          simp [deltaT]
        have hnn : ∀ w : Tor d L, 0 ≤ ((K₁ ω).mulVec (deltaT d L 0)) w := fun w => by
          dsimp only [K₁]; rw [← Matrix.mulVec_mulVec]
          refine Finset.sum_nonneg fun u _ => mul_nonneg (matRange_nonneg d L K hd hp0 hp1' {0} ω (Nat.zero_le _) hmk_le w u) ?_
          simpa [Matrix.mulVec, dotProduct, deltaT] using cycleMat_pow_nonneg hd hp0 hp1' {0} ω (j - 1) u 0
        exact (Finset.single_le_sum (fun w _ => hnn w) (Finset.mem_univ z)).trans_eq hsum
      have hP1_nn : 0 ≤ (P₁.mulVec (deltaT d L 0)) z := by
        simpa [P₁, Matrix.mulVec, dotProduct, deltaT] using ordWalkMat_nonneg d L hd hp0 hp1' (Nat.zero_le _) z 0
      have hP1_le1 : (P₁.mulVec (deltaT d L 0)) z ≤ 1 := by
        have hsum : ∑ w : Tor d L, (P₁.mulVec (deltaT d L 0)) w = 1 := by
          simp only [P₁, Matrix.mulVec, dotProduct, deltaT, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact ordWalkMat_col_sum d L hd pE (Nat.zero_le _) 0
        have hnn : ∀ w : Tor d L, 0 ≤ (P₁.mulVec (deltaT d L 0)) w := fun w => by
          simpa [P₁, Matrix.mulVec, dotProduct, deltaT] using ordWalkMat_nonneg d L hd hp0 hp1' (Nat.zero_le _) w 0
        exact (Finset.single_le_sum (fun w _ => hnn w) (Finset.mem_univ z)).trans_eq hsum
      simp only [Matrix.sub_mulVec, Pi.sub_apply]
      rw [abs_le]; constructor <;> linarith
    have hv_le : ∀ z : Tor d L, v_kill ω z ≤ ((K₂ ω).transpose.mulVec (deltaT d L 0)) z := fun z =>
      killedBwd_le_matRange_transpose d L K hd hp0 hp1' {0} ω S₁ hmk_le le_rfl
        (fun w => by unfold deltaT; split_ifs <;> norm_num) z
    have hK2_sum : (∑ z : Tor d L, ((K₂ ω).transpose.mulVec (deltaT d L 0)) z) = 1 := by
      simp only [K₂, Matrix.mulVec, dotProduct, Matrix.transpose_apply, deltaT, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact matRange_row_sum d L K hd pE {0} ω hmk_le le_rfl 0
    have htail : ipT d L ((K₂ ω).transpose.mulVec (deltaT d L 0)) ((K₁ ω - P₁).mulVec (deltaT d L 0)) -
        ipT d L (v_kill ω) ((K₁ ω - P₁).mulVec (deltaT d L 0)) ≤ 2 * (1 - ∑ z : Tor d L, v_kill ω z) := by
      unfold ipT; rw [← Finset.sum_sub_distrib, ← hK2_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have hsub_nn : 0 ≤ ((K₂ ω).transpose.mulVec (deltaT d L 0)) z - v_kill ω z := by linarith [hv_le z]
      have hfac : ((K₂ ω).transpose.mulVec (deltaT d L 0)) z * ((K₁ ω - P₁).mulVec (deltaT d L 0)) z -
          v_kill ω z * ((K₁ ω - P₁).mulVec (deltaT d L 0)) z =
          (((K₂ ω).transpose.mulVec (deltaT d L 0)) z - v_kill ω z) * ((K₁ ω - P₁).mulVec (deltaT d L 0)) z := by ring
      rw [hfac]
      calc _ ≤ (((K₂ ω).transpose.mulVec (deltaT d L 0)) z - v_kill ω z) * 2 :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hK1P1_bd z)) hsub_nn
        _ = 2 * (((K₂ ω).transpose.mulVec (deltaT d L 0)) z - v_kill ω z) := mul_comm _ _
    have hv_nn : ∀ z : Tor d L, 0 ≤ v_kill ω z := fun z =>
      killedBwd_nonneg d L K hd hp0 hp1' {0} ω S₁ hmk_le le_rfl
        (fun w => by unfold deltaT; split_ifs <;> norm_num) z
    have hv_sum : (∑ z : Tor d L, v_kill ω z) ≤ 1 := by
      have h := killedBwd_sum_le d L K hd hp0 hp1' {0} ω S₁ hmk_le le_rfl (v := deltaT d L 0)
        (fun w => by unfold deltaT; split_ifs <;> norm_num)
      simpa [deltaT] using h
    have hmain : ipT d L (v_kill ω) ((K₁ ω - P₁).mulVec (deltaT d L 0)) ≤
        (if ¬ isGood4Event hd3 P A₁ ω then (2 : ℝ) else 0) +
        P.C_dec * β ^ (-(d : ℝ) / 2) * ∑ z : Tor d L, |((K₁ ω - P₁).mulVec (deltaT d L 0)) z| := by
      by_cases hg : isGood4Event hd3 P A₁ ω
      · rw [ite_eq_right_iff.mpr (fun h => absurd hg h), zero_add]
        unfold ipT; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        have hv_pt := killedBwd_mid_pointwise_of_good4 hd3 P A₁ ω hL2 hK300 hβ1
          hA₁_nash hL_A₁ hp0 hp1 hp_small hp_lb hg z
        calc v_kill ω z * ((K₁ ω - P₁).mulVec (deltaT d L 0)) z
            ≤ v_kill ω z * |((K₁ ω - P₁).mulVec (deltaT d L 0)) z| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (hv_nn z)
          _ ≤ (P.C_dec * β ^ (-(d : ℝ) / 2)) * |((K₁ ω - P₁).mulVec (deltaT d L 0)) z| :=
              mul_le_mul_of_nonneg_right hv_pt (abs_nonneg _)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hg h)]
        have hnn : 0 ≤ P.C_dec * β ^ (-(d : ℝ) / 2) * ∑ z : Tor d L, |((K₁ ω - P₁).mulVec (deltaT d L 0)) z| :=
          mul_nonneg (by have := P.hCdec; positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        have hle2 : ipT d L (v_kill ω) ((K₁ ω - P₁).mulVec (deltaT d L 0)) ≤ 2 := by
          unfold ipT
          calc (∑ z : Tor d L, v_kill ω z * ((K₁ ω - P₁).mulVec (deltaT d L 0)) z)
              ≤ ∑ z : Tor d L, v_kill ω z * 2 := Finset.sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hK1P1_bd z)) (hv_nn z)
            _ = (∑ z : Tor d L, v_kill ω z) * 2 := (Finset.sum_mul _ _ _).symm
            _ ≤ 1 * 2 := mul_le_mul_of_nonneg_right hv_sum (by norm_num)
            _ = 2 := one_mul 2
        linarith
    linarith
  have hEsc := (P.hEscBounds L K A₁ {0} 0 hL2 hβ1 hA₁_ge hK2A₁ hp0 hp_ub hq0.le hq1.le hmk_le le_rfl).2
  have hL1_fwd := expected_multilap_half_l1_le d L K hd hL2 hKpos hp0 hp12 hq0.le hq1.le {0} hR1 hR2 j hj
  have hL1_bwd := expected_matRange_bwd_half_l1_le d L K hd hL2 hKpos hp0 hp12 hq0.le hq1.le {0} hR1 hR2
  have hL1_fwd' : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ∑ z : Tor d L, |((K₁ ω - P₁).mulVec (deltaT d L 0)) z|) ≤ (j : ℝ) * L1_err :=
    hL1_fwd.trans_eq (by dsimp only [L1_err]; ring)
  have hsum_all : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ((cycleMat d L K hd pE {0} ω ^ j) 0 0 - ordWalkMat d L hd pE 0 (j * nS d L K) 0 0)) ≤
      2 * (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (1 - ∑ z : Tor d L, v_kill ω z)) +
      2 * (∑ ω : Cfg d L K, if ¬ isGood4Event hd3 P A₁ ω then cfgMass d L K pE q ω else 0) +
      P.C_dec * β ^ (-(d : ℝ) / 2) * (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ∑ z : Tor d L, |((K₁ ω - P₁).mulVec (deltaT d L 0)) z|) +
      M_ord * (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ∑ z : Tor d L, |(((K₂ ω).transpose - P₂.transpose).mulVec (deltaT d L 0)) z|) := by
    let F0 : Cfg d L K → ℝ := fun ω =>
      (cycleMat d L K hd pE {0} ω ^ j) 0 0 - ordWalkMat d L hd pE 0 (j * nS d L K) 0 0
    let F1 : Cfg d L K → ℝ := fun ω => 1 - ∑ z : Tor d L, v_kill ω z
    let F2 : Cfg d L K → ℝ := fun ω => if ¬ isGood4Event hd3 P A₁ ω then (1 : ℝ) else 0
    let F3 : Cfg d L K → ℝ := fun ω => ∑ z : Tor d L, |((K₁ ω - P₁).mulVec (deltaT d L 0)) z|
    let F4 : Cfg d L K → ℝ := fun ω => ∑ z : Tor d L, |(((K₂ ω).transpose - P₂.transpose).mulVec (deltaT d L 0)) z|
    have hptF : ∀ ω : Cfg d L K,
        cfgMass d L K pE q ω * F0 ω ≤
          2 * (cfgMass d L K pE q ω * F1 ω) +
          2 * (cfgMass d L K pE q ω * F2 ω) +
          P.C_dec * β ^ (-(d : ℝ) / 2) * (cfgMass d L K pE q ω * F3 ω) +
          M_ord * (cfgMass d L K pE q ω * F4 ω) := fun ω => by
      have h := mul_le_mul_of_nonneg_left (hpt_ω ω) (hcfg_nn ω)
      have hF2 : cfgMass d L K pE q ω * (if ¬ isGood4Event hd3 P A₁ ω then (2 : ℝ) else 0) =
          2 * (cfgMass d L K pE q ω * F2 ω) := by dsimp only [F2]; split_ifs <;> ring
      linarith
    have hstep := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hptF ω
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
    have hF2_sum : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * F2 ω) =
        ∑ ω : Cfg d L K, if ¬ isGood4Event hd3 P A₁ ω then cfgMass d L K pE q ω else 0 :=
      Finset.sum_congr rfl fun ω _ => by dsimp only [F2]; split_ifs <;> ring
    rw [hF2_sum] at hstep
    exact hstep
  have hlhs_split : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ((cycleMat d L K hd pE {0} ω ^ j) 0 0 - ordWalkMat d L hd pE 0 (j * nS d L K) 0 0)) =
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (cycleMat d L K hd pE {0} ω ^ j) 0 0) -
      ordWalkMat d L hd pE 0 (j * nS d L K) 0 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_cfgMass, one_mul]
  rw [hlhs_split] at hsum_all
  have hm1 := mul_le_mul_of_nonneg_left hEsc (by norm_num : (0 : ℝ) ≤ 2)
  have hm2 := mul_le_mul_of_nonneg_left hbad_good4 (by norm_num : (0 : ℝ) ≤ 2)
  have hm3 := mul_le_mul_of_nonneg_left hL1_fwd' (by have := P.hCdec; positivity : (0 : ℝ) ≤ P.C_dec * β ^ (-(d : ℝ) / 2))
  have hL1_bwd' : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      ∑ z : Tor d L, |(((K₂ ω).transpose - P₂.transpose).mulVec (deltaT d L 0)) z|) ≤ L1_err := hL1_bwd
  have hm4 := mul_le_mul_of_nonneg_left hL1_bwd' hM_nn
  have hfinal : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (cycleMat d L K hd pE {0} ω ^ j) 0 0) ≤
      ordWalkMat d L hd pE 0 (j * nS d L K) 0 0 +
      4 * Real.exp (-P.c_kp * β) +
      34 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) +
      (P.C_dec * β ^ (-(d : ℝ) / 2) * (j : ℝ) + M_ord) * L1_err := by
    have hbad' : 2 * (∑ ω : Cfg d L K, if ¬ isGood4Event hd3 P A₁ ω then cfgMass d L K pE q ω else 0) ≤
        34 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := by dsimp only [P_irreg]; linarith [hm2]
    linarith [hsum_all, hm1, hbad', hm3, hm4]
  exact hfinal

/-- Per-lap diagonal bound inside `discrete_total_return_upper` (extracted to keep checking fast). -/
private lemma each_j_diag_bound {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d)
    (P : DiscreteCoreParams d hd3) {C_ret β q δ_j M_frob L_heat L_diag C_ord C_coup : ℝ}
    (A₁ N j : ℕ)
    (hL2 : 2 ≤ L) (hK300 : 300 ≤ K) (hβ4 : 4 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hCret : 0 < C_ret) (hδj_pos : 0 < δ_j) (hj1 : 1 ≤ j) (hjN : j ≤ N)
    (hA₁_ge : P.C_kp * β ≤ (A₁ : ℝ)) (hA₁_nash : P.A_nash ≤ (A₁ : ℝ))
    (hA₁_flow : P.A_flow_min ≤ (A₁ : ℝ)) (hL_A₁ : 100 * ((A₁ : ℝ) + 1) ≤ (L : ℝ))
    (hK2A₁ : 2 * A₁ ^ 2 ≤ K) (hβK_100 : β / (K : ℝ) ≤ 1 / 100)
    (hp0 : 0 ≤ 1 - Real.exp (-β / (K : ℝ)))
    (hp1 : 1 - Real.exp (-β / (K : ℝ)) ≤ 1 / 100)
    (hp_ub : 1 - Real.exp (-β / (K : ℝ)) ≤ β / (K : ℝ))
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ 1 - Real.exp (-β / (K : ℝ)))
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * (1 - Real.exp (-β / (K : ℝ))) ^ 2 ≤ 1 / 100)
    (hnEpE_4 : 4 * (nE d L : ℝ) ^ 2 * (1 - Real.exp (-β / (K : ℝ))) ≤ 1)
    (hnEpE_R : (nE d L : ℝ) * (1 - Real.exp (-β / (K : ℝ))) ≤ C_ret * β ^ (-(d : ℝ) / 2))
    (hp_le_p0 : β ^ (-(9 : ℝ) / 10) ≤ P.p₀_sp)
    (hSparse : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, by omega⟩
        then cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q ω else 0) ≤
        (β ^ (-(9 : ℝ) / 10)) ^ F_T.card)
    (h1pt : ∀ x₀ : Tor d L,
      returnRate d L K (by omega) (1 - Real.exp (-β / (K : ℝ))) q {x₀} ≤ C_ret * β ^ (-(d : ℝ) / 2))
    (h2pt : ∀ e : TorEdge d L,
      returnRate d L K (by omega) (1 - Real.exp (-β / (K : ℝ))) q {e.1, torTip e} ≤
        C_ret * β ^ (-(d : ℝ) / 2))
    (hCord_def : C_ord = ((2 : ℝ) ^ d + 1) * (4 : ℝ) ^ ((d : ℝ) / 2))
    (hCcoup_def : C_coup = (P.C_dec * (N : ℝ) + C_ord) * (16 * C_ret * (2 * (d : ℝ) + 1)) + 11 * (d : ℝ))
    (hLheat_def : L_heat = 4 * Real.pi * ((N : ℝ) * β) * ((N : ℝ) * β) ^ ((1 : ℝ) / 2))
    (hLdiag_def : L_diag = (d : ℝ) * (2 : ℝ) ^ d * (4 * Real.pi * ((N : ℝ) * β)) * (6 * β ^ ((d : ℝ) / 2) / δ_j))
    (hMfrob_def : M_frob = 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * β +
      (N : ℝ) * (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) * β ^ 2)
    (hL_heat_le : L_heat ≤ (L : ℝ))
    (hL_4pit : 4 * Real.pi * ((N : ℝ) * β) ≤ (L : ℝ))
    (hL_diag_le : L_diag ≤ (L : ℝ))
    (hMfrob_K1 : M_frob / (K : ℝ) ≤ (β / 4) ^ (-(d : ℝ) / 2))
    (hMfrob_K2 : M_frob / (K : ℝ) ≤ δ_j / (6 * β ^ ((d : ℝ) / 2)))
    (hExp_err : 4 * Real.exp (-P.c_kp * β) ≤ (δ_j / 6) * β ^ (-(d : ℝ) / 2))
    (hK_bf34 : 34 * ((nE d L : ℝ) * (β / (K : ℝ))) ≤ (δ_j / 6) * β ^ (-(d : ℝ) / 2))
    (hPirreg_err : 34 * (P.C_sp * (A₁ : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
      P.C_sp * Real.exp (-P.c_sp * (A₁ : ℝ) ^ P.ξ_sp)) ≤ (2 * δ_j / 6) * β ^ (-(d : ℝ) / 2))
    (hCoup_err : C_coup * β ^ (-(1 : ℝ) / 2) ≤ δ_j / 6) :
    let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (cycleMat d L K (by omega) pE {0} ω ^ j) 0 0) ≤
      (4 * Real.pi * (j : ℝ) * β) ^ (-(d : ℝ) / 2) + (7 / 6 * δ_j) * β ^ (-(d : ℝ) / 2) := by
  intro pE
  have hd : 0 < d := by omega
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hβ1 : 1 ≤ β := by linarith only [hβ4]
  have hβ_pos : 0 < β := by linarith only [hβ4]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCord_pos : 0 < C_ord := by rw [hCord_def]; positivity
  have hjR_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
  have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  set tN : ℝ := (N : ℝ) * β
  set tj : ℝ := (j : ℝ) * β
  have htj1 : 1 ≤ tj := by dsimp only [tj]; exact one_le_mul_of_one_le_of_one_le hj1R hβ1
  have htj_le : tj ≤ tN := mul_le_mul_of_nonneg_right hjR_le hβ_pos.le
  have hC_ord_eq : ((2 : ℝ) ^ d + 1) * (β / 4) ^ (-(d : ℝ) / 2) = C_ord * β ^ (-(d : ℝ) / 2) := by
    have hdiv : β / 4 = β * (4 : ℝ)⁻¹ := div_eq_mul_inv β 4
    have h4 : ((4 : ℝ)⁻¹) ^ (-(d : ℝ) / 2) = (4 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_inv]
    rw [hdiv, Real.mul_rpow hβ_pos.le (by positivity), h4, hCord_def]; ring
  have hL_heat_j : 4 * Real.pi * tj * tj ^ ((1 : ℝ) / 2) ≤ (L : ℝ) := by
    have h1 : 4 * Real.pi * tj * tj ^ ((1 : ℝ) / 2) ≤ L_heat := by
      rw [hLheat_def]
      exact mul_le_mul (mul_le_mul_of_nonneg_left htj_le (by positivity))
        (Real.rpow_le_rpow (by positivity) htj_le (by norm_num)) (by positivity) (by positivity)
    exact h1.trans hL_heat_le
  have hFrob_j : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
      ((j * K : ℕ) : ℝ) *
        (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
        (β / (K : ℝ)) ^ 2 ≤ M_frob / (K : ℝ) := by
    have hrew : M_frob / (K : ℝ) = 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
        ((N * K : ℕ) : ℝ) *
          (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
          (β / (K : ℝ)) ^ 2 := by
      push_cast; rw [hMfrob_def]; field_simp [hKpos.ne']
    rw [hrew]
    have hjK : ((j * K : ℕ) : ℝ) ≤ ((N * K : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right K hjN
    gcongr
  have hOrd_pt : ∀ z : Tor d L,
      ordWalkMat d L hd pE 0 ((j - 1) * nS d L K + (K / 2) * nE d L) z 0 ≤ C_ord * β ^ (-(d : ℝ) / 2) := fun z => by
    have hnE : 0 < nE d L := nE_pos d L hd
    have hdiv : ((j - 1) * nS d L K + (K / 2) * nE d L) / nE d L = (j - 1) * K + K / 2 := by
      unfold nS; rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_div_cancel _ hnE]
    have h := ordWalkMat_entry_le_of_gap d L K hd hβ4 (by omega) (hβK_100.trans (by norm_num)) hj1 hL_heat_j
      (hFrob_j.trans hMfrob_K1)
      (Nat.zero_le ((j - 1) * nS d L K + (K / 2) * nE d L))
      (by rw [Nat.zero_div, Nat.sub_zero, hdiv]
          have : (j - 1) * K + K = j * K := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hj1]
          omega)
      (by rw [Nat.zero_div, Nat.sub_zero, hdiv]; omega) z 0
    rwa [hC_ord_eq] at h
  have hdiag_coup := expected_cycleMat_pow_diag_sub_ord_le hd3 P A₁ j hL2 hK300 hβ1 hj1
    hA₁_ge hA₁_nash hA₁_flow hL_A₁ hK2A₁ hp0 hp1 hp_small hp_ub hp_lb hq0 hq1 hp_le_p0
    hSparse h1pt h2pt (by positivity) hOrd_pt
  have hL1_ub : 4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * (C_ret * β ^ (-(d : ℝ) / 2))) *
        (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) ≤
      (16 * C_ret * (2 * (d : ℝ) + 1)) * β ^ ((1 : ℝ) - (d : ℝ) / 2) := by
    have hKpE : (K : ℝ) * pE ≤ β := by
      calc (K : ℝ) * pE ≤ (K : ℝ) * (β / (K : ℝ)) := mul_le_mul_of_nonneg_left hp_ub hKpos.le
        _ = β := by field_simp [hKpos.ne']
    have hmul_β : β * β ^ (-(d : ℝ) / 2) = β ^ ((1 : ℝ) - (d : ℝ) / 2) := by
      nth_rw 1 [← Real.rpow_one β]; rw [← Real.rpow_add hβ_pos]; congr 1; ring
    calc 4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * (C_ret * β ^ (-(d : ℝ) / 2))) *
          (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE)
        ≤ 4 * β * (4 * (C_ret * β ^ (-(d : ℝ) / 2))) * (2 * (d : ℝ) + 1) := by
          have h1 : (nE d L : ℝ) * pE + 3 * (C_ret * β ^ (-(d : ℝ) / 2)) ≤ 4 * (C_ret * β ^ (-(d : ℝ) / 2)) := by
            linarith only [hnEpE_R]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hKpE (by norm_num)) h1
            (by positivity) (by positivity)) (by linarith only [hnEpE_4]) (by positivity) (by positivity)
      _ = (16 * C_ret * (2 * (d : ℝ) + 1)) * (β * β ^ (-(d : ℝ) / 2)) := by ring
      _ = (16 * C_ret * (2 * (d : ℝ) + 1)) * β ^ ((1 : ℝ) - (d : ℝ) / 2) := by rw [hmul_β]
  have hL1_term : (P.C_dec * β ^ (-(d : ℝ) / 2) * (j : ℝ) + C_ord * β ^ (-(d : ℝ) / 2)) *
        (4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * (C_ret * β ^ (-(d : ℝ) / 2))) *
          (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE)) ≤
      (P.C_dec * (N : ℝ) + C_ord) * (16 * C_ret * (2 * (d : ℝ) + 1)) * β ^ (-(1 : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
    have hfac : P.C_dec * β ^ (-(d : ℝ) / 2) * (j : ℝ) + C_ord * β ^ (-(d : ℝ) / 2) ≤
        (P.C_dec * (N : ℝ) + C_ord) * β ^ (-(d : ℝ) / 2) := by
      have h1 : P.C_dec * (j : ℝ) ≤ P.C_dec * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hjR_le (by linarith only [P.hCdec])
      have h2 := mul_le_mul_of_nonneg_right (add_le_add h1 (le_refl C_ord)) (Real.rpow_nonneg hβ_pos.le (-(d : ℝ) / 2))
      linarith only [h2]
    have hpow_le : β ^ ((1 : ℝ) - (d : ℝ) / 2) ≤ β ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hd3R])
    calc _ ≤ ((P.C_dec * (N : ℝ) + C_ord) * β ^ (-(d : ℝ) / 2)) *
            ((16 * C_ret * (2 * (d : ℝ) + 1)) * β ^ ((1 : ℝ) - (d : ℝ) / 2)) :=
          mul_le_mul hfac hL1_ub (by positivity) (by have := P.hCdec; positivity)
      _ ≤ ((P.C_dec * (N : ℝ) + C_ord) * β ^ (-(d : ℝ) / 2)) *
            ((16 * C_ret * (2 * (d : ℝ) + 1)) * β ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by have := P.hCdec; positivity)
      _ = (P.C_dec * (N : ℝ) + C_ord) * (16 * C_ret * (2 * (d : ℝ) + 1)) * β ^ (-(1 : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by ring
  have hdiag_ord := ordWalkMat_diag_sub_kernel_le d L K hd hβ1 (by omega) (hβK_100.trans (by norm_num)) j hj1
  have hL_err_j : (d : ℝ) * (1 + 4 * Real.pi * tj / (L : ℝ)) ^ d * (4 * Real.pi * tj / (L : ℝ)) ≤
      (δ_j / 6) * β ^ (-(d : ℝ) / 2) := by
    have h12 : 1 + 4 * Real.pi * tj / (L : ℝ) ≤ 2 := by
      have h1 : 4 * Real.pi * tj ≤ (L : ℝ) :=
        (mul_le_mul_of_nonneg_left htj_le (by positivity)).trans hL_4pit
      have h2 : 4 * Real.pi * tj / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr h1
      linarith only [h2]
    have hpow : (1 + 4 * Real.pi * tj / (L : ℝ)) ^ d ≤ (2 : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) h12 d
    have hdiv : L_diag / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr hL_diag_le
    have hrew : (d : ℝ) * (2 : ℝ) ^ d * (4 * Real.pi * tN / (L : ℝ)) =
        (L_diag / (L : ℝ)) * ((δ_j / 6) * β ^ (-(d : ℝ) / 2)) := by
      have hcancel : β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hβ_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      have h6 : (6 * β ^ ((d : ℝ) / 2) / δ_j) * ((δ_j / 6) * β ^ (-(d : ℝ) / 2)) = 1 := by
        calc (6 * β ^ ((d : ℝ) / 2) / δ_j) * ((δ_j / 6) * β ^ (-(d : ℝ) / 2))
            = (δ_j / δ_j) * (β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by ring
          _ = 1 * 1 := by rw [div_self hδj_pos.ne', hcancel]
          _ = 1 := one_mul 1
      calc (d : ℝ) * (2 : ℝ) ^ d * (4 * Real.pi * tN / (L : ℝ))
          = ((d : ℝ) * (2 : ℝ) ^ d * (4 * Real.pi * tN) / (L : ℝ)) * 1 := by ring
        _ = ((d : ℝ) * (2 : ℝ) ^ d * (4 * Real.pi * tN) / (L : ℝ)) *
              ((6 * β ^ ((d : ℝ) / 2) / δ_j) * ((δ_j / 6) * β ^ (-(d : ℝ) / 2))) := by rw [h6]
        _ = (L_diag / (L : ℝ)) * ((δ_j / 6) * β ^ (-(d : ℝ) / 2)) := by rw [hLdiag_def]; ring
    calc (d : ℝ) * (1 + 4 * Real.pi * tj / (L : ℝ)) ^ d * (4 * Real.pi * tj / (L : ℝ))
        ≤ (d : ℝ) * (2 : ℝ) ^ d * (4 * Real.pi * tN / (L : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg d))
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htj_le (by positivity)) hL_pos.le)
            (by positivity) (by positivity)
      _ = (L_diag / (L : ℝ)) * ((δ_j / 6) * β ^ (-(d : ℝ) / 2)) := hrew
      _ ≤ 1 * ((δ_j / 6) * β ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (δ_j / 6) * β ^ (-(d : ℝ) / 2) := one_mul _
  have hK_err_j : M_frob / (K : ℝ) ≤ (δ_j / 6) * β ^ (-(d : ℝ) / 2) := by
    have hrew : δ_j / (6 * β ^ ((d : ℝ) / 2)) = (δ_j / 6) * β ^ (-(d : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg hβ_pos.le]; ring
    rwa [hrew] at hMfrob_K2
  have hkern := TothGreen.approx htj1 (0 : Lat d)
  have hrad0 : TothGreen.radius (0 : Lat d) = 0 := by unfold TothGreen.radius; simp
  rw [hrad0, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at hkern
  have hkern_err : 11 * (d : ℝ) * tj ^ (-(d : ℝ) / 2 - 1) ≤
      11 * (d : ℝ) * β ^ (-(1 : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
    have htj_ge : β ≤ tj := by dsimp only [tj]; exact le_mul_of_one_le_left hβ_pos.le hj1R
    have hpow1 : tj ^ (-(d : ℝ) / 2 - 1) ≤ β ^ (-(d : ℝ) / 2 - 1) :=
      Real.rpow_le_rpow_of_nonpos hβ_pos htj_ge (by linarith only [hd3R])
    have hsplit : β ^ (-(d : ℝ) / 2 - 1) = β ^ (-1 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_add hβ_pos]; congr 1; ring
    have hinv : β ^ (-1 : ℝ) ≤ β ^ (-(1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
    calc 11 * (d : ℝ) * tj ^ (-(d : ℝ) / 2 - 1)
        ≤ 11 * (d : ℝ) * (β ^ (-1 : ℝ) * β ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hpow1.trans_eq hsplit) (by positivity)
      _ ≤ 11 * (d : ℝ) * (β ^ (-(1 : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (by positivity)) (by positivity)
      _ = 11 * (d : ℝ) * β ^ (-(1 : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by ring
  have hord_ub : ordWalkMat d L hd pE 0 (j * nS d L K) 0 0 ≤
      (4 * Real.pi * (j : ℝ) * β) ^ (-(d : ℝ) / 2) +
      11 * (d : ℝ) * β ^ (-(1 : ℝ) / 2) * β ^ (-(d : ℝ) / 2) +
      (2 * δ_j / 6) * β ^ (-(d : ℝ) / 2) := by
    have h1 := (abs_le.mp hdiag_ord).2
    have h2 := (abs_le.mp hkern).2
    have hrew : 4 * Real.pi * tj = 4 * Real.pi * (j : ℝ) * β := by dsimp only [tj]; ring
    rw [hrew] at h2
    linarith only [h1, h2, hFrob_j, hL_err_j, hK_err_j, hkern_err]
  have htot_coup : (P.C_dec * (N : ℝ) + C_ord) * (16 * C_ret * (2 * (d : ℝ) + 1)) * β ^ (-(1 : ℝ) / 2) * β ^ (-(d : ℝ) / 2) +
      11 * (d : ℝ) * β ^ (-(1 : ℝ) / 2) * β ^ (-(d : ℝ) / 2) ≤ (δ_j / 6) * β ^ (-(d : ℝ) / 2) := by
    have hsum : (P.C_dec * (N : ℝ) + C_ord) * (16 * C_ret * (2 * (d : ℝ) + 1)) * β ^ (-(1 : ℝ) / 2) * β ^ (-(d : ℝ) / 2) +
        11 * (d : ℝ) * β ^ (-(1 : ℝ) / 2) * β ^ (-(d : ℝ) / 2) =
        (C_coup * β ^ (-(1 : ℝ) / 2)) * β ^ (-(d : ℝ) / 2) := by rw [hCcoup_def]; ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_right hCoup_err (by positivity)
  dsimp only at hdiag_coup
  linarith only [hdiag_coup, hExp_err, hK_bf34, hPirreg_err, hL1_term, hord_ub, htot_coup]

/-! ## Section 2: Combined Discrete Total Return Upper Bound (§7.1 + §7.2) -/

/-- **Complete §7 Discrete Total Return Upper Bound**:
There exists `C_del > 0` (depending only on `d`) such that for every `r ≥ 1` and `δ > 0`,
for sufficiently large `β ≥ 4`, any `q ∈ (0, 1)`, sufficiently large `L > 10`, and sufficiently
large `K ≥ 300`:
`returnRate {0} ≤ ∑_{j=1}^{2r+1} (4π j β)^(-d/2) + (C_del * r^((2-d)/4) + δ) * β^(-d/2)`. -/
theorem discrete_total_return_upper {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ C_del : ℝ, 0 < C_del ∧
      ∀ (r : ℕ), 1 ≤ r → ∀ (δ : ℝ), 0 < δ →
        ∃ b₀ : ℝ, 4 ≤ b₀ ∧
          ∀ β : ℝ, b₀ ≤ β →
            ∀ (q : ℝ), 0 < q → q < 1 →
              ∃ L₀ : ℕ, 10 < L₀ ∧
                ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
                  ∃ K₀ : ℕ, 300 ≤ K₀ ∧
                    ∀ K : ℕ, K₀ ≤ K →
                      let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
                      returnRate d L K (by omega) pE q {0} ≤
                        (∑ j ∈ Finset.Icc 1 (2 * r + 1),
                          (4 * Real.pi * (j : ℝ) * β) ^ (-(d : ℝ) / 2)) +
                        (C_del * (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + δ) * β ^ (-(d : ℝ) / 2) := by
  have hd : 0 < d := by omega
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  obtain ⟨P⟩ := discrete_core_params d hd3
  obtain ⟨C_ret, b_ret, hCret, hb_ret, hEq18⟩ := discrete_eq18_all_bounds hd3 P
  let C_del : ℝ := Real.sqrt (6 * P.C_flow * C_ret)
  have hCdel_pos : 0 < C_del := Real.sqrt_pos.mpr (by have := P.hCflow; positivity)
  refine ⟨C_del, hCdel_pos, fun r hr δ hδ => ?_⟩
  set N : ℕ := 2 * r + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ2 : 0 < δ / 2 := by linarith
  set δ_j : ℝ := δ / (3 * (N : ℝ))
  have hδj_pos : 0 < δ_j := by positivity
  obtain ⟨b_del, hb_del, hDel⟩ := discrete_delayed_return_bound hd3 P hCret r hr (δ / 2) hδ2
  let C_ord : ℝ := ((2 : ℝ) ^ d + 1) * (4 : ℝ) ^ ((d : ℝ) / 2)
  have hCord_pos : 0 < C_ord := by positivity
  let C_coup : ℝ := (P.C_dec * (N : ℝ) + C_ord) * (16 * C_ret * (2 * (d : ℝ) + 1)) + 11 * (d : ℝ)
  have hCcoup_pos : 0 < C_coup := by have := P.hCdec; positivity
  obtain ⟨B_e1, hBe1, hExp1⟩ := exists_exp_le_rpow
    (a := (6 / δ_j) * 4) (c := P.c_kp) (ξ := 1) (r := (d : ℝ) / 2)
    (by positivity) P.hckp zero_lt_one (by positivity)
  obtain ⟨B_e2, hBe2, hExp2⟩ := exists_exp_le_rpow
    (a := (6 / δ_j) * (34 * P.C_sp))
    (c := P.c_sp * P.C_kp ^ P.ξ_sp) (ξ := P.ξ_sp) (r := (d : ℝ) / 2)
    (by have := P.hCsp; positivity)
    (mul_pos P.hcsp (Real.rpow_pos_of_pos (by linarith [P.hCkp]) P.ξ_sp))
    P.hξsp (by positivity)
  let B_irr : ℝ := max 1 (((6 / δ_j) * (34 * P.C_sp * (P.C_kp + 1) ^ d)) ^ ((10 : ℝ) / 9))
  let B_coup : ℝ := max 1 ((6 * C_coup / δ_j) ^ 2 + 1)
  let B_p0 : ℝ := max 1 (P.p₀_sp ^ (-(10 : ℝ) / 9) + 1)
  let b₀ : ℝ := max 4 (max (max b_ret b_del) (max (max P.A_nash P.A_flow_min)
    (max (max B_e1 B_e2) (max B_irr (max B_coup B_p0)))))
  refine ⟨b₀, le_max_left _ _, fun β hβ q hq0 hq1 => ?_⟩
  have hβ4 : 4 ≤ β := (le_max_left _ _).trans hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_ret : b_ret ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ
  have hβ_del : b_del ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ
  have hβ_Amin : max P.A_nash P.A_flow_min ≤ β :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ
  have hβ_e1 : B_e1 ≤ β :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hβ
  have hβ_e2 : B_e2 ≤ β :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hβ
  have hβ_irr : B_irr ≤ β :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hβ
  have hβ_coup : B_coup ≤ β :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hβ
  have hβ_p0 : B_p0 ≤ β :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hβ
  have hp_le_p0 : β ^ (-(9 : ℝ) / 10) ≤ P.p₀_sp := by
    have h1 : P.p₀_sp ^ (-(10 : ℝ) / 9) ≤ β := by linarith [(le_max_right 1 _).trans hβ_p0]
    have h2 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos P.hp0_pos _) h1 (by norm_num : -(9 : ℝ) / 10 ≤ 0)
    rwa [← Real.rpow_mul P.hp0_pos.le, show -(10 : ℝ) / 9 * (-(9 : ℝ) / 10) = 1 by norm_num, Real.rpow_one] at h2
  set A₁ : ℕ := Nat.ceil (P.C_kp * β)
  have hA₁_ge : P.C_kp * β ≤ (A₁ : ℝ) := Nat.le_ceil _
  have hA₁_le : (A₁ : ℝ) ≤ (P.C_kp + 1) * β := by
    have h1 : (A₁ : ℝ) < P.C_kp * β + 1 := Nat.ceil_lt_add_one (by have := P.hCkp; positivity)
    linarith
  have hA₁_ge_β : β ≤ (A₁ : ℝ) := (le_mul_of_one_le_left hβ_pos.le P.hCkp).trans hA₁_ge
  have hA₁_nash : P.A_nash ≤ (A₁ : ℝ) := ((le_max_left _ _).trans hβ_Amin).trans hA₁_ge_β
  have hA₁_flow : P.A_flow_min ≤ (A₁ : ℝ) := ((le_max_right _ _).trans hβ_Amin).trans hA₁_ge_β
  obtain ⟨L_ret, hLret_gt, hEq18_L⟩ := (hEq18 β hβ_ret).2 q hq0 hq1
  obtain ⟨L_del, hLdel_gt, hDel_L⟩ := hDel β hβ_del hp_le_p0 q hq0 hq1
  set tN := (N : ℝ) * β
  have htN_pos : 0 < tN := by positivity
  let L_heat : ℝ := 4 * Real.pi * tN * tN ^ ((1 : ℝ) / 2)
  let L_diag : ℝ := (d : ℝ) * (2 : ℝ) ^ d * (4 * Real.pi * tN) * (6 * β ^ ((d : ℝ) / 2) / δ_j)
  let L₀ : ℕ := max (max L_ret L_del) (max (Nat.ceil (100 * ((A₁ : ℝ) + 1)) + 1)
    (max (Nat.ceil L_heat + 1) (max (Nat.ceil (4 * Real.pi * tN) + 1) (Nat.ceil L_diag + 1))))
  refine ⟨L₀, lt_of_lt_of_le hLret_gt ((le_max_left _ _).trans (le_max_left _ _)), fun L _ hL => ?_⟩
  have hL_ret : L_ret ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_del : L_del ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL2 : 2 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_A₁ : 100 * ((A₁ : ℝ) + 1) ≤ (L : ℝ) := by
    have hceil : Nat.ceil (100 * ((A₁ : ℝ) + 1)) ≤ L := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hL; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hL_heat_le : L_heat ≤ (L : ℝ) := by
    have hceil : Nat.ceil L_heat ≤ L := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hL_4pit : 4 * Real.pi * tN ≤ (L : ℝ) := by
    have hceil : Nat.ceil (4 * Real.pi * tN) ≤ L := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hL_diag_le : L_diag ≤ (L : ℝ) := by
    have hceil : Nat.ceil L_diag ≤ L := by
      have := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  obtain ⟨K_ret, hKret_ge, hEq18_K⟩ := hEq18_L L hL_ret
  obtain ⟨K_del, hKdel_ge, hDel_K⟩ := hDel_L L hL_del
  let M_frob : ℝ := 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * β +
    (N : ℝ) * (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) * β ^ 2
  have hMfrob_nn : 0 ≤ M_frob := by positivity
  let target_K : ℝ := min ((β / 4) ^ (-(d : ℝ) / 2)) (δ_j / (6 * β ^ ((d : ℝ) / 2)))
  have htarget_pos : 0 < target_K := lt_min (by positivity) (by positivity)
  let K₀ : ℕ := max (max K_ret K_del)
    (max (max (2 * A₁ ^ 2) (Nat.ceil (100 * β) + 1))
      (max (max (Nat.ceil (202 * (nE d L : ℝ) * β) + 1) (Nat.ceil (4 * (nE d L : ℝ) ^ 2 * β) + 1))
        (max (Nat.ceil ((nE d L : ℝ) * β / (C_ret * β ^ (-(d : ℝ) / 2))) + 1)
          (max (Nat.ceil (34 * (nE d L : ℝ) * β / ((δ_j / 6) * β ^ (-(d : ℝ) / 2))) + 1)
            (Nat.ceil (M_frob / target_K) + 1)))))
  refine ⟨K₀, hKdel_ge.trans ((le_max_right _ _).trans (le_max_left _ _)), fun K hK => ?_⟩
  intro pE
  have hK_ret : K_ret ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK_del : K_del ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK300 : 300 ≤ K := hKdel_ge.trans hK_del
  have hKpos_nat : 0 < K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos_nat
  have hK2A₁ : 2 * A₁ ^ 2 ≤ K :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hK
  have hβK_100 : β / (K : ℝ) ≤ 1 / 100 := by
    have hceil : Nat.ceil (100 * β) ≤ K := by
      have := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hK; omega
    have h1 : 100 * β ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [div_le_iff₀ hKpos]; linarith
  have hexp_pE := exp_prob_bounds (div_nonneg hβ_pos.le hKpos.le) hβK_100
  have hp0 : 0 ≤ pE := by simpa only [pE, neg_div] using hexp_pE.1
  have hp1 : pE ≤ 1 / 100 := by simpa only [pE, neg_div] using hexp_pE.2.1
  have hp_ub : pE ≤ β / (K : ℝ) := by simpa only [pE, neg_div] using hexp_pE.2.2.1
  have hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE := by simpa only [pE, neg_div] using hexp_pE.2.2.2
  have hp1' : pE ≤ 1 := by linarith
  have hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 := by
    have hceil : Nat.ceil (202 * (nE d L : ℝ) * β) ≤ K := by
      have := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK; omega
    have h1 : 202 * (nE d L : ℝ) * β ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h2 : (nE d L : ℝ) * pE ≤ 1 / 202 := by
      calc (nE d L : ℝ) * pE ≤ (nE d L : ℝ) * (β / (K : ℝ)) := mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _)
        _ = (nE d L : ℝ) * β / (K : ℝ) := by ring
        _ ≤ 1 / 202 := by rw [div_le_iff₀ hKpos]; linarith
    have hnn : 0 ≤ (nE d L : ℝ) * pE := mul_nonneg (Nat.cast_nonneg _) hp0
    have hsq : ((nE d L : ℝ) * pE) ^ 2 ≤ (1 / 202 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn h2 2
    calc 404 * (nE d L : ℝ) ^ 2 * pE ^ 2
        = 404 * ((nE d L : ℝ) * pE) ^ 2 := by ring
      _ ≤ 404 * (1 / 202 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hnEpE_4 : 4 * (nE d L : ℝ) ^ 2 * pE ≤ 1 := by
    have hceil : Nat.ceil (4 * (nE d L : ℝ) ^ 2 * β) ≤ K := by
      have := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK; omega
    have h1 : 4 * (nE d L : ℝ) ^ 2 * β ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    calc 4 * (nE d L : ℝ) ^ 2 * pE ≤ 4 * (nE d L : ℝ) ^ 2 * (β / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hp_ub (by positivity)
      _ = (4 * (nE d L : ℝ) ^ 2 * β) / (K : ℝ) := by ring
      _ ≤ 1 := (div_le_one hKpos).mpr h1
  have hnEpE_R : (nE d L : ℝ) * pE ≤ C_ret * β ^ (-(d : ℝ) / 2) := by
    have hceil : Nat.ceil ((nE d L : ℝ) * β / (C_ret * β ^ (-(d : ℝ) / 2))) ≤ K := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK; omega
    have h1 : (nE d L : ℝ) * β / (C_ret * β ^ (-(d : ℝ) / 2)) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [div_le_iff₀ (by positivity)] at h1
    calc (nE d L : ℝ) * pE ≤ (nE d L : ℝ) * (β / (K : ℝ)) := mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _)
      _ = (nE d L : ℝ) * β / (K : ℝ) := by ring
      _ ≤ C_ret * β ^ (-(d : ℝ) / 2) := by rw [div_le_iff₀ hKpos]; linarith
  have hK_bf34 : 34 * ((nE d L : ℝ) * (β / (K : ℝ))) ≤ (δ_j / 6) * β ^ (-(d : ℝ) / 2) := by
    have hceil : Nat.ceil (34 * (nE d L : ℝ) * β / ((δ_j / 6) * β ^ (-(d : ℝ) / 2))) ≤ K := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hK; omega
    have h1 : 34 * (nE d L : ℝ) * β / ((δ_j / 6) * β ^ (-(d : ℝ) / 2)) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [div_le_iff₀ (by positivity)] at h1
    rw [show 34 * ((nE d L : ℝ) * (β / (K : ℝ))) = (34 * (nE d L : ℝ) * β) / (K : ℝ) by ring,
      div_le_iff₀ hKpos]
    linarith
  have hMfrob_K : M_frob / (K : ℝ) ≤ target_K := by
    have hceil : Nat.ceil (M_frob / target_K) ≤ K := by
      have := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hK; omega
    have h1 : M_frob / target_K ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [div_le_iff₀ hKpos]; rw [div_le_iff₀ htarget_pos] at h1; linarith
  obtain ⟨hSparse, h1pt, hDissip, h2pt⟩ := hEq18_K K hKpos_nat hK_ret
  have hDel_val := hDel_K K hKpos_nat hK_del hSparse hDissip hp0 hp1'
  have hdecomp := returnRate_zero_le_sum_pow_add_delayed hd hL2 hKpos_nat hp0 hp1' hq0 hq1 N (by omega)
  have hExp_err : 4 * Real.exp (-P.c_kp * β) ≤ (δ_j / 6) * β ^ (-(d : ℝ) / 2) := by
    have he1 := hExp1 β hβ_e1
    have h1 := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ δ_j / 6 by positivity)
    rw [show (δ_j / 6) * ((6 / δ_j) * 4 * Real.exp (-P.c_kp * β ^ (1 : ℝ))) =
        4 * Real.exp (-P.c_kp * β) by rw [Real.rpow_one]; field_simp [hδj_pos.ne'],
      show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring] at h1
    exact h1
  set P_irreg : ℝ := P.C_sp * (A₁ : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
    P.C_sp * Real.exp (-P.c_sp * (A₁ : ℝ) ^ P.ξ_sp)
  have hPirreg_err : 34 * P_irreg ≤ (2 * δ_j / 6) * β ^ (-(d : ℝ) / 2) := by
    have hp1 : 34 * (P.C_sp * (A₁ : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) ≤
        (δ_j / 6) * β ^ (-(d : ℝ) / 2) := by
      have hA_pow : (A₁ : ℝ) ^ d ≤ (P.C_kp + 1) ^ d * β ^ d := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hA₁_le d
      have hpow_comb : β ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) = β ^ (-(4 : ℝ) / 5 * (d : ℝ)) := by
        rw [← Real.rpow_natCast β d, ← Real.rpow_natCast (β ^ _) (2 * d),
          ← Real.rpow_mul hβ_pos.le, ← Real.rpow_add hβ_pos]
        congr 1; push_cast; ring
      have hpow_split : β ^ (-(4 : ℝ) / 5 * (d : ℝ)) = β ^ (-(3 : ℝ) / 10 * (d : ℝ)) * β ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_add hβ_pos]; congr 1; ring
      have h310_le : β ^ (-(3 : ℝ) / 10 * (d : ℝ)) ≤ β ^ (-(9 : ℝ) / 10) :=
        Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
      have hβ910 : ((6 / δ_j) * (34 * P.C_sp * (P.C_kp + 1) ^ d)) * β ^ (-(9 : ℝ) / 10) ≤ 1 := by
        have h1 : ((6 / δ_j) * (34 * P.C_sp * (P.C_kp + 1) ^ d)) ^ ((10 : ℝ) / 9) ≤ β :=
          (le_max_right 1 _).trans hβ_irr
        have h2 := Real.rpow_le_rpow (by have := P.hCsp; have := P.hCkp; positivity) h1 (by norm_num : (0 : ℝ) ≤ 9 / 10)
        rw [← Real.rpow_mul (by have := P.hCsp; have := P.hCkp; positivity),
          show (10 : ℝ) / 9 * (9 / 10) = 1 by norm_num, Real.rpow_one] at h2
        rw [neg_div, Real.rpow_neg hβ_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hβ_pos _)]
        exact h2
      have hcoeff : 34 * P.C_sp * (P.C_kp + 1) ^ d * β ^ (-(9 : ℝ) / 10) ≤ δ_j / 6 := by
        have h1 := mul_le_mul_of_nonneg_left hβ910 (show (0 : ℝ) ≤ δ_j / 6 by positivity)
        rw [mul_one] at h1
        have hl : (δ_j / 6) * ((6 / δ_j) * (34 * P.C_sp * (P.C_kp + 1) ^ d) * β ^ (-(9 : ℝ) / 10)) =
            34 * P.C_sp * (P.C_kp + 1) ^ d * β ^ (-(9 : ℝ) / 10) := by field_simp [hδj_pos.ne']
        linarith
      calc 34 * (P.C_sp * (A₁ : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d))
          ≤ 34 * (P.C_sp * ((P.C_kp + 1) ^ d * β ^ d) * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) := by
            have := P.hCsp; gcongr
        _ = 34 * P.C_sp * (P.C_kp + 1) ^ d * (β ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) := by ring
        _ = (34 * P.C_sp * (P.C_kp + 1) ^ d * β ^ (-(3 : ℝ) / 10 * (d : ℝ))) * β ^ (-(d : ℝ) / 2) := by
            rw [hpow_comb, hpow_split]; ring
        _ ≤ (34 * P.C_sp * (P.C_kp + 1) ^ d * β ^ (-(9 : ℝ) / 10)) * β ^ (-(d : ℝ) / 2) := by
            have := P.hCsp; have := P.hCkp; gcongr
        _ ≤ (δ_j / 6) * β ^ (-(d : ℝ) / 2) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hp2 : 34 * (P.C_sp * Real.exp (-P.c_sp * (A₁ : ℝ) ^ P.ξ_sp)) ≤
        (δ_j / 6) * β ^ (-(d : ℝ) / 2) := by
      have hA_rpow : (P.C_kp * β) ^ P.ξ_sp ≤ (A₁ : ℝ) ^ P.ξ_sp :=
        Real.rpow_le_rpow (by have := P.hCkp; positivity) hA₁_ge P.hξsp.le
      rw [Real.mul_rpow (by linarith [P.hCkp]) hβ_pos.le] at hA_rpow
      have hexp_mono : Real.exp (-P.c_sp * (A₁ : ℝ) ^ P.ξ_sp) ≤
          Real.exp (-(P.c_sp * P.C_kp ^ P.ξ_sp) * β ^ P.ξ_sp) := by
        apply Real.exp_le_exp.mpr
        have hmul_c := mul_le_mul_of_nonneg_left hA_rpow P.hcsp.le
        linarith only [hmul_c]
      have he2 := hExp2 β hβ_e2
      have h1 := mul_le_mul_of_nonneg_left he2 (show (0 : ℝ) ≤ δ_j / 6 by positivity)
      rw [show (δ_j / 6) * ((6 / δ_j) * (34 * P.C_sp) * Real.exp (-(P.c_sp * P.C_kp ^ P.ξ_sp) * β ^ P.ξ_sp)) =
          34 * P.C_sp * Real.exp (-(P.c_sp * P.C_kp ^ P.ξ_sp) * β ^ P.ξ_sp) by field_simp [hδj_pos.ne'],
        show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring] at h1
      have h2 := mul_le_mul_of_nonneg_left hexp_mono (by have := P.hCsp; positivity : (0 : ℝ) ≤ 34 * P.C_sp)
      linarith
    dsimp only [P_irreg]; linarith
  have hCoup_err : C_coup * β ^ (-(1 : ℝ) / 2) ≤ δ_j / 6 := by
    have h1 : (6 * C_coup / δ_j) ^ 2 ≤ β := by linarith [(le_max_right 1 _).trans hβ_coup]
    have h2 : 6 * C_coup / δ_j ≤ Real.sqrt β := Real.le_sqrt_of_sq_le h1
    rw [Real.sqrt_eq_rpow] at h2
    have h3 : 6 * C_coup ≤ δ_j * β ^ ((1 : ℝ) / 2) := by linarith [(div_le_iff₀ hδj_pos).mp h2]
    rw [neg_div, Real.rpow_neg hβ_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hβ_pos _)]
    linarith
  have heach_j : ∀ j ∈ Finset.Icc 1 N,
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (cycleMat d L K hd pE {0} ω ^ j) 0 0) ≤
        (4 * Real.pi * (j : ℝ) * β) ^ (-(d : ℝ) / 2) + (7 / 6 * δ_j) * β ^ (-(d : ℝ) / 2) := fun j hj_mem => by
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj_mem
    exact each_j_diag_bound hd3 P A₁ N j hL2 hK300 hβ4 hq0 hq1 hCret hδj_pos hj1 hjN
      hA₁_ge hA₁_nash hA₁_flow hL_A₁ hK2A₁ hβK_100 hp0 hp1 hp_ub hp_lb hp_small hnEpE_4 hnEpE_R
      hp_le_p0 hSparse h1pt h2pt rfl rfl rfl rfl rfl hL_heat_le hL_4pit hL_diag_le
      (hMfrob_K.trans (min_le_left _ _)) (hMfrob_K.trans (min_le_right _ _))
      hExp_err hK_bf34 hPirreg_err hCoup_err
  have hsum_j : (∑ j ∈ Finset.Icc 1 N, ∑ ω : Cfg d L K, cfgMass d L K pE q ω * (cycleMat d L K hd pE {0} ω ^ j) 0 0) ≤
      (∑ j ∈ Finset.Icc 1 N, (4 * Real.pi * (j : ℝ) * β) ^ (-(d : ℝ) / 2)) +
      (δ / 2) * β ^ (-(d : ℝ) / 2) := by
    have hcoeff : ((N : ℝ) * (7 / 6 * δ_j)) ≤ δ / 2 := by
      have heq : (N : ℝ) * (7 / 6 * δ_j) = (7 / 18) * δ := by
        dsimp only [δ_j]; field_simp [hN_pos.ne']; ring
      linarith only [heq, hδ]
    calc _ ≤ ∑ j ∈ Finset.Icc 1 N, ((4 * Real.pi * (j : ℝ) * β) ^ (-(d : ℝ) / 2) + (7 / 6 * δ_j) * β ^ (-(d : ℝ) / 2)) :=
          Finset.sum_le_sum heach_j
      _ = (∑ j ∈ Finset.Icc 1 N, (4 * Real.pi * (j : ℝ) * β) ^ (-(d : ℝ) / 2)) +
          ((N : ℝ) * (7 / 6 * δ_j)) * β ^ (-(d : ℝ) / 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            show N + 1 - 1 = N by omega, nsmul_eq_mul]; ring
      _ ≤ (∑ j ∈ Finset.Icc 1 N, (4 * Real.pi * (j : ℝ) * β) ^ (-(d : ℝ) / 2)) +
          (δ / 2) * β ^ (-(d : ℝ) / 2) := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hβ_pos.le _))
  calc returnRate d L K hd pE q {0}
      ≤ (∑ j ∈ Finset.Icc 1 N, ∑ ω : Cfg d L K, cfgMass d L K pE q ω * (cycleMat d L K hd pE {0} ω ^ j) 0 0) +
          (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ipT d L ((cycleMat d L K hd pE {0} ω ^ N).mulVec (deltaT d L 0))
              (gExp d L K hd hp0 hp1' hq0 hq1 {0} (Finset.singleton_nonempty 0) ω)) := hdecomp
    _ ≤ ((∑ j ∈ Finset.Icc 1 N, (4 * Real.pi * (j : ℝ) * β) ^ (-(d : ℝ) / 2)) +
          (δ / 2) * β ^ (-(d : ℝ) / 2)) +
        (C_del * (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + δ / 2) * β ^ (-(d : ℝ) / 2) := by
        exact add_le_add hsum_j hDel_val
    _ = (∑ j ∈ Finset.Icc 1 (2 * r + 1), (4 * Real.pi * (j : ℝ) * β) ^ (-(d : ℝ) / 2)) +
        (C_del * (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + δ) * β ^ (-(d : ℝ) / 2) := by
        dsimp only [N]; ring

end DiscreteTotalReturnUpper

end TothCapstone

end
