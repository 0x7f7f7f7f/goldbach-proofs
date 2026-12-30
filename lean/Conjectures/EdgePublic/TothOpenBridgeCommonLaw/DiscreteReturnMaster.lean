import Mathlib
import Conjectures.EdgePublic.TothReturnEnergyAbsorption
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscreteFlows

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset Matrix MeasureTheory

section DiscreteReturnMaster

variable (d L K : ℕ) [NeZero L]

/-! ## Section 1: Elementary Doubly-Stochastic Bounds on `Y_fwd`, `Y_bwd`, and `matRange` -/

private lemma matRange_mulVec_mem_Icc (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω : Cfg d L K) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    {v : Tor d L → ℝ} (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1) (z : Tor d L) :
    0 ≤ (matRange d L K hd pE T ω a b).mulVec v z ∧
      (matRange d L K hd pE T ω a b).mulVec v z ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun w _ =>
      mul_nonneg (matRange_nonneg d L K hd hp0 hp1 T ω hab hb z w) (hv w).1
  · calc (matRange d L K hd pE T ω a b).mulVec v z
        = ∑ w : Tor d L, matRange d L K hd pE T ω a b z w * v w := rfl
      _ ≤ ∑ w : Tor d L, matRange d L K hd pE T ω a b z w * 1 :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hv w).2 (matRange_nonneg d L K hd hp0 hp1 T ω hab hb z w)
      _ = 1 := by simp [matRange_row_sum d L K hd pE T ω hab hb z]

private lemma matRange_transpose_mulVec_mem_Icc (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω : Cfg d L K) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    {v : Tor d L → ℝ} (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1) (z : Tor d L) :
    0 ≤ (matRange d L K hd pE T ω a b).transpose.mulVec v z ∧
      (matRange d L K hd pE T ω a b).transpose.mulVec v z ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun w _ =>
      mul_nonneg (matRange_nonneg d L K hd hp0 hp1 T ω hab hb w z) (hv w).1
  · calc (matRange d L K hd pE T ω a b).transpose.mulVec v z
        = ∑ w : Tor d L, matRange d L K hd pE T ω a b w z * v w := rfl
      _ ≤ ∑ w : Tor d L, matRange d L K hd pE T ω a b w z * 1 :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hv w).2 (matRange_nonneg d L K hd hp0 hp1 T ω hab hb w z)
      _ = 1 := by simp [matRange_col_sum d L K hd pE T ω hab hb z]

private lemma matRange_mulVec_deltaT_sum (hd : 0 < d) (pE : ℝ)
    (T : Finset (Tor d L)) (ω : Cfg d L K) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    (x : Tor d L) :
    ∑ y : Tor d L, (matRange d L K hd pE T ω a b).mulVec (deltaT d L x) y = 1 := by
  have hpt : ∀ y : Tor d L,
      (matRange d L K hd pE T ω a b).mulVec (deltaT d L x) y =
      matRange d L K hd pE T ω a b y x := fun y => by
    change ∑ w : Tor d L, matRange d L K hd pE T ω a b y w * deltaT d L x w = _
    rw [Finset.sum_eq_single x]
    · simp [deltaT]
    · intro w _ hne; simp [deltaT, hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [hpt]
  exact matRange_col_sum d L K hd pE T ω hab hb x

private lemma matRange_transpose_mulVec_deltaT_sum (hd : 0 < d) (pE : ℝ)
    (T : Finset (Tor d L)) (ω : Cfg d L K) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    (x : Tor d L) :
    ∑ y : Tor d L, (matRange d L K hd pE T ω a b).transpose.mulVec (deltaT d L x) y = 1 := by
  have hpt : ∀ y : Tor d L,
      (matRange d L K hd pE T ω a b).transpose.mulVec (deltaT d L x) y =
      matRange d L K hd pE T ω a b x y := fun y => by
    change ∑ w : Tor d L, matRange d L K hd pE T ω a b w y * deltaT d L x w = _
    rw [Finset.sum_eq_single x]
    · simp [deltaT]
    · intro w _ hne; simp [deltaT, hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [hpt]
  exact matRange_row_sum d L K hd pE T ω hab hb x

private lemma ipT_mulVec_adjoint (M : Matrix (Tor d L) (Tor d L) ℝ) (u v : Tor d L → ℝ) :
    ipT d L (M.mulVec u) v = ipT d L u (M.transpose.mulVec v) := by
  unfold ipT
  change (∑ y : Tor d L, (∑ x : Tor d L, M y x * u x) * v y) =
    ∑ x : Tor d L, u x * (∑ y : Tor d L, M y x * v y)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

omit [NeZero L] in
private lemma etaT_eq_sum_deltaT {m : ℕ} (x : Fin m → Lat d)
    (hinj : Function.Injective (fun i : Fin m => red L (x i)))
    (T : Finset (Tor d L)) (hT_eq : T = Finset.univ.image (fun i : Fin m => red L (x i))) :
    etaT d L T = fun y => ∑ i : Fin m, deltaT d L (red L (x i)) y := by
  funext y
  unfold etaT deltaT
  by_cases hy : y ∈ T
  · simp only [eq_true hy, ite_true]
    rw [hT_eq] at hy
    rcases Finset.mem_image.mp hy with ⟨i0, _, hi0⟩
    rw [Finset.sum_eq_single i0]
    · simp [hi0]
    · intro i _ hne
      have hne' : y ≠ red L (x i) := fun hh => hne (hinj (hh.symm.trans hi0.symm))
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ i0) h
  · simp only [eq_false hy, ite_false]
    symm; refine Finset.sum_eq_zero fun i _ => ?_
    have hne : y ≠ red L (x i) := fun hh => hy (hT_eq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hh.symm⟩)
    simp [hne]

/-! ## Section 2: Direct-Term Bound and Single-Slice Cross-Term Bound -/

/-- Direct-term bound `E[⟨U η, η⟩] ≤ C_dec * m * (δ + b * β^(-d/2))`. -/
private lemma direct_term_bound (hd3 : 3 ≤ d) {M_nash : ℕ} {A_nash C_dec : ℝ}
    (hCdec : 1 ≤ C_dec)
    (hPtwise : ∀ (L K : ℕ) [NeZero L] {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K)
      (x₀ : Lat d) (A : ℝ),
      1 ≤ β → A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) → 100 ≤ K →
      0 ≤ pE → pE ≤ 1 / 100 →
      404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 →
      (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE →
      let isGoodSlice : ℕ → Prop := fun k =>
        ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
          ∀ z : Lat d, rho z x₀ ≤ 11 * A →
            ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
              (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
      (K / 10 : ℕ) ≤ ((Finset.range (K / 2)).filter isGoodSlice).card →
      (K / 10 : ℕ) ≤ ((Finset.Ico (K / 2) K).filter isGoodSlice).card →
      ∀ x y : Tor d L,
        x ∈ ballT d L (red L x₀) A → y ∈ ballT d L (red L x₀) A →
        x ∉ blockedAt d L K (by omega) T ω 0 → y ∉ blockedAt d L K (by omega) T ω 0 →
        killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (nS d L K) (deltaT d L x) y ≤
          C_dec * β ^ (-(d : ℝ) / 2))
    {m : ℕ} {β pE q b P_irreg P_esc : ℝ} (A_nat : ℕ)
    (T : Finset (Tor d L)) (x : Fin m → Lat d)
    (hβ : 1 ≤ β) (hA_nash : A_nash ≤ (A_nat : ℝ)) (hL_ge : 100 * ((A_nat : ℝ) + 1) ≤ (L : ℝ))
    (hK : 100 ≤ K) (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100) (hp_ub : pE ≤ β / (K : ℝ))
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hq0 : 0 < q) (hq1 : q < 1) (hb : 0 ≤ b)
    (hinj : Function.Injective (fun i : Fin m => red L (x i)))
    (hT_eq : T = Finset.univ.image (fun i : Fin m => red L (x i)))
    (hBallCard : ∀ i : Fin m, ((T.filter (fun y => rhoT y (red L (x i)) ≤ (A_nat : ℝ))).card : ℝ) ≤ b)
    (hEsc : ∀ i : Fin m,
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        (1 - ∑ y : Tor d L, killedFwd d L K (by omega) pE T ω
          (ballT d L (red L (x i)) (A_nat : ℝ)) 0 (nS d L K) (deltaT d L (red L (x i))) y)) ≤ P_esc)
    (hIrreg : ∀ (k : Fin K) (i : Fin m),
      (∑ ω : Cfg d L K,
        if ¬ (∀ z : Lat d, rho z (x i) ≤ 11 * (A_nat : ℝ) →
          ((liftBlocked d L (x i) (blockedSlice d L K (by omega) T ω k)).filter
            (fun w => rho w z ≤ (M_nash : ℝ))).card < 2 * d)
        then cfgMass d L K pE q ω else 0) ≤ P_irreg) :
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      ipT d L ((Umat d L K (by omega) pE q T ω).mulVec (etaT d L T)) (etaT d L T)) ≤
      C_dec * (m : ℝ) * ((P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) +
        b * β ^ (-(d : ℝ) / 2)) := by
  have hd : 0 < d := by omega
  have hp1' : pE ≤ 1 := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1' hq0.le hq1.le
  -- Bound `ipT (Umat *ᵥ etaT) etaT` by summing over `i : Fin m`:
  have hstep1 : ∀ ω : Cfg d L K,
      ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T)) (etaT d L T) ≤
      ∑ i : Fin m, ∑ y ∈ T,
        (cycleMat d L K hd pE T ω).mulVec (deltaT d L (red L (x i))) y := fun ω => by
    unfold Umat
    rw [Matrix.smul_mulVec]
    have hpull : ipT d L ((1 - q) • (cycleMat d L K hd pE T ω).mulVec (etaT d L T)) (etaT d L T) =
        (1 - q) * ipT d L ((cycleMat d L K hd pE T ω).mulVec (etaT d L T)) (etaT d L T) := by
      unfold ipT; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hrew : ipT d L ((cycleMat d L K hd pE T ω).mulVec (etaT d L T)) (etaT d L T) =
        ∑ i : Fin m, ∑ y ∈ T,
          (cycleMat d L K hd pE T ω).mulVec (deltaT d L (red L (x i))) y := by
      unfold ipT
      have heta_sum := etaT_eq_sum_deltaT d L x hinj T hT_eq
      have hmul : ∀ y : Tor d L,
          (cycleMat d L K hd pE T ω).mulVec (etaT d L T) y =
          ∑ i : Fin m, (cycleMat d L K hd pE T ω).mulVec (deltaT d L (red L (x i))) y := fun y => by
        change ∑ w : Tor d L, cycleMat d L K hd pE T ω y w * etaT d L T w = _
        rw [heta_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; rfl
      simp_rw [hmul]
      have hT_ind : ∀ y : Tor d L,
          (∑ i : Fin m, (cycleMat d L K hd pE T ω).mulVec (deltaT d L (red L (x i))) y) * etaT d L T y =
          if y ∈ T then ∑ i : Fin m, (cycleMat d L K hd pE T ω).mulVec (deltaT d L (red L (x i))) y else 0 := fun y => by
        unfold etaT; split_ifs <;> ring
      simp_rw [hT_ind, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_comm
    have hnn : 0 ≤ ∑ i : Fin m, ∑ y ∈ T,
        (cycleMat d L K hd pE T ω).mulVec (deltaT d L (red L (x i))) y :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ =>
        (matRange_mulVec_mem_Icc d L K hd hp0 hp1' T ω (Nat.zero_le _) le_rfl
          (fun w => by unfold deltaT; split_ifs <;> norm_num) y).1
    rw [hpull, hrew]; nlinarith
  -- Now bound each `i : Fin m` separately!
  have hper_i : ∀ i : Fin m,
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ∑ y ∈ T, (cycleMat d L K hd pE T ω).mulVec (deltaT d L (red L (x i))) y) ≤
      P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) +
        C_dec * b * β ^ (-(d : ℝ) / 2) := by
    intro i
    set xi := red L (x i)
    set Si := ballT d L xi (A_nat : ℝ)
    let isGood : Cfg d L K → ℕ → Prop := fun ω k =>
      ∃ hk : k < K, isBellFreeSlice d L K hd ω k ∧
        ∀ z : Lat d, rho z (x i) ≤ 11 * (A_nat : ℝ) →
          ((liftBlocked d L (x i) (blockedSlice d L K hd T ω ⟨k, hk⟩)).filter
            (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
    let goodCfg : Cfg d L K → Prop := fun ω =>
      (K / 10 : ℕ) ≤ ((Finset.range (K / 2)).filter (isGood ω)).card ∧
      (K / 10 : ℕ) ≤ ((Finset.Ico (K / 2) K).filter (isGood ω)).card
    -- Pointwise bound in `ω`:
    have hpt_ω : ∀ ω : Cfg d L K,
        (∑ y ∈ T, (cycleMat d L K hd pE T ω).mulVec (deltaT d L xi) y) ≤
        (1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) z) +
        (if ¬ goodCfg ω then (1 : ℝ) else 0) +
        C_dec * b * β ^ (-(d : ℝ) / 2) := fun ω => by
      have hdiff_nn : ∀ z : Tor d L,
          0 ≤ (cycleMat d L K hd pE T ω).mulVec (deltaT d L xi) z -
            killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) z := fun z => by
        have := killedFwd_le_matRange d L K hd hp0 hp1' T ω Si (Nat.zero_le _) le_rfl
          (v := deltaT d L xi) (fun w => by unfold deltaT; split_ifs <;> norm_num) z
        unfold cycleMat; linarith
      have hsplit : (∑ y ∈ T, (cycleMat d L K hd pE T ω).mulVec (deltaT d L xi) y) =
          (∑ y ∈ T, ((cycleMat d L K hd pE T ω).mulVec (deltaT d L xi) y -
            killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) y)) +
          (∑ y ∈ T, killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) y) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
      have htail : (∑ y ∈ T, ((cycleMat d L K hd pE T ω).mulVec (deltaT d L xi) y -
            killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) y)) ≤
          1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) z := by
        calc (∑ y ∈ T, ((cycleMat d L K hd pE T ω).mulVec (deltaT d L xi) y -
              killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) y))
            ≤ ∑ z : Tor d L, ((cycleMat d L K hd pE T ω).mulVec (deltaT d L xi) z -
                killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) z) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hdiff_nn z
          _ = 1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) z := by
              rw [Finset.sum_sub_distrib]
              unfold cycleMat
              rw [matRange_mulVec_deltaT_sum d L K hd pE T ω (Nat.zero_le _) le_rfl xi]
      have hkill : (∑ y ∈ T, killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) y) ≤
          (if ¬ goodCfg ω then (1 : ℝ) else 0) + C_dec * b * β ^ (-(d : ℝ) / 2) := by
        by_cases hg : goodCfg ω
        · simp only [eq_true hg, not_true_eq_false, ite_false, zero_add]
          have hfilt : (∑ y ∈ T, killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) y) =
              ∑ y ∈ T.filter (fun y => rhoT y xi ≤ (A_nat : ℝ)),
                killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) y := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun y hyT hnot => ?_
            have hyNotS : y ∉ Si := fun hmem => hnot (Finset.mem_filter.mpr ⟨hyT, (Finset.mem_filter.mp hmem).2⟩)
            exact killedFwd_support d L K hd pE T ω Si (Nat.zero_le _) le_rfl _ hyNotS
          rw [hfilt]
          have hxiT : xi ∈ T := hT_eq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          have hxiS : xi ∈ Si := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [rhoT_self]; exact Nat.cast_nonneg _⟩
          have hxiB : xi ∉ blockedAt d L K hd T ω 0 :=
            Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd T ω) hxiT
          calc (∑ y ∈ T.filter (fun y => rhoT y xi ≤ (A_nat : ℝ)),
                killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) y)
              ≤ ∑ _y ∈ T.filter (fun y => rhoT y xi ≤ (A_nat : ℝ)), (C_dec * β ^ (-(d : ℝ) / 2)) := by
                refine Finset.sum_le_sum fun y hy => ?_
                have hyT : y ∈ T := (Finset.mem_filter.mp hy).1
                have hyS : y ∈ Si := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
                have hyB : y ∉ blockedAt d L K hd T ω 0 :=
                  Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd T ω) hyT
                exact hPtwise L K T ω (x i) (A_nat : ℝ) hβ hA_nash hL_ge hK hp0 hp1 hp_small hp_lb
                  hg.1 hg.2 xi y hxiS hyS hxiB hyB
            _ = ((T.filter (fun y => rhoT y xi ≤ (A_nat : ℝ))).card : ℝ) * (C_dec * β ^ (-(d : ℝ) / 2)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ b * (C_dec * β ^ (-(d : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right (hBallCard i) (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
            _ = C_dec * b * β ^ (-(d : ℝ) / 2) := by ring
        · simp only [eq_false hg, not_false_eq_true, ite_true]
          have hsum1 : (∑ y ∈ T, killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) y) ≤ 1 := by
            calc (∑ y ∈ T, killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) y)
                ≤ ∑ z : Tor d L, killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) z :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ =>
                    killedFwd_nonneg d L K hd hp0 hp1' T ω Si (Nat.zero_le _) le_rfl
                      (fun w => by unfold deltaT; split_ifs <;> norm_num) z
              _ ≤ ∑ w : Tor d L, deltaT d L xi w :=
                  killedFwd_sum_le d L K hd hp0 hp1' T ω Si (Nat.zero_le _) le_rfl
                    (fun w => by unfold deltaT; split_ifs <;> norm_num)
              _ = 1 := by unfold deltaT; simp
          have hnn2 : 0 ≤ C_dec * b * β ^ (-(d : ℝ) / 2) :=
            mul_nonneg (mul_nonneg (by linarith) hb) (Real.rpow_nonneg (by linarith) _)
          linarith
      linarith
    -- Markov bound on `P(¬ goodCfg ω)`:
    have hbad_prob : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (if ¬ goodCfg ω then (1 : ℝ) else 0)) ≤
        4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := by
      have hbad_cnt : ∀ ω : Cfg d L K, ¬ goodCfg ω →
          (K : ℝ) / 4 ≤ (((Finset.univ : Finset (Fin K)).filter (fun k => ¬ isGood ω k.val)).card : ℝ) := by
        intro ω hng
        have hnat_str : K ≤ 4 * ((Finset.univ : Finset (Fin K)).filter (fun k => ¬ isGood ω k.val)).card := by
          have hadd_card : ∀ S : Finset ℕ,
              (S.filter (isGood ω)).card + (S.filter (fun k => ¬ isGood ω k)).card = S.card := fun S => by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
              Finset.filter_union_filter_not_eq]
          have h1 : ∀ S : Finset ℕ, (∀ k ∈ S, k < K) →
              (S.filter (fun k => ¬ isGood ω k)).card ≤
              ((Finset.univ : Finset (Fin K)).filter (fun k => ¬ isGood ω k.val)).card := by
            intro S hS
            refine Finset.card_le_card_of_injOn (fun k => if h : k < K then ⟨k, h⟩ else ⟨0, by omega⟩) ?_ ?_
            · intro k hk
              have hk1 := Finset.mem_filter.mp hk
              have hklt : k < K := hS k hk1.1
              simp only [eq_true hklt, dite_true]
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1.2⟩)
            · intro k1 hk1 k2 hk2 hEq
              have h1' : k1 < K := hS k1 (Finset.mem_filter.mp hk1).1
              have h2' : k2 < K := hS k2 (Finset.mem_filter.mp hk2).1
              simp only [eq_true h1', eq_true h2', dite_true] at hEq
              exact congr_arg Fin.val hEq
          by_cases hL1 : (K / 10 : ℕ) ≤ ((Finset.range (K / 2)).filter (isGood ω)).card
          · have hR1 : ((Finset.Ico (K / 2) K).filter (isGood ω)).card < K / 10 :=
              lt_of_not_ge fun hr => hng ⟨hL1, hr⟩
            have hadd := hadd_card (Finset.Ico (K / 2) K)
            rw [Nat.card_Ico] at hadd
            have hle := h1 (Finset.Ico (K / 2) K) (fun k hk => (Finset.mem_Ico.mp hk).2)
            omega
          · have hL1' : ((Finset.range (K / 2)).filter (isGood ω)).card < K / 10 := lt_of_not_ge hL1
            have hadd := hadd_card (Finset.range (K / 2))
            rw [Finset.card_range] at hadd
            have hle := h1 (Finset.range (K / 2)) (fun k hk => lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.div_le_self K 2))
            omega
        have hreal : (K : ℝ) ≤ 4 * (((Finset.univ : Finset (Fin K)).filter (fun k => ¬ isGood ω k.val)).card : ℝ) := by
          exact_mod_cast hnat_str
        linarith
      have hmarkov : ((K : ℝ) / 4) *
            (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (if ¬ goodCfg ω then (1 : ℝ) else 0)) ≤
          ∑ k : Fin K, ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := by
        calc ((K : ℝ) / 4) * (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (if ¬ goodCfg ω then (1 : ℝ) else 0))
            = ∑ ω : Cfg d L K, cfgMass d L K pE q ω * (if ¬ goodCfg ω then (K : ℝ) / 4 else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          _ ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                (((Finset.univ : Finset (Fin K)).filter (fun k => ¬ isGood ω k.val)).card : ℝ) := by
              refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hcfg_nn ω)
              by_cases hng : ¬ goodCfg ω
              · simp only [eq_true hng, ite_true]; exact hbad_cnt ω hng
              · simp only [eq_false hng, ite_false]; exact Nat.cast_nonneg _
          _ = ∑ k : Fin K, ∑ ω : Cfg d L K,
                if ¬ isGood ω k.val then cfgMass d L K pE q ω else 0 := by
              have hcard_sum : ∀ ω : Cfg d L K,
                  (((Finset.univ : Finset (Fin K)).filter (fun k => ¬ isGood ω k.val)).card : ℝ) =
                  ∑ k : Fin K, if ¬ isGood ω k.val then (1 : ℝ) else 0 := fun ω => by
                rw [Finset.sum_boole]
              simp_rw [hcard_sum, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          _ ≤ ∑ k : Fin K, ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hunion_k : (∑ ω : Cfg d L K, if ¬ isGood ω k.val then cfgMass d L K pE q ω else 0) ≤
                  (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω k.val then cfgMass d L K pE q ω else 0) +
                  (∑ ω : Cfg d L K, if ¬ (∀ z : Lat d, rho z (x i) ≤ 11 * (A_nat : ℝ) →
                    ((liftBlocked d L (x i) (blockedSlice d L K hd T ω k)).filter
                      (fun w => rho w z ≤ (M_nash : ℝ))).card < 2 * d)
                    then cfgMass d L K pE q ω else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun ω _ => ?_
                by_cases hbf : isBellFreeSlice d L K hd ω k.val
                · by_cases hreg : ∀ z : Lat d, rho z (x i) ≤ 11 * (A_nat : ℝ) →
                      ((liftBlocked d L (x i) (blockedSlice d L K hd T ω k)).filter
                        (fun w => rho w z ≤ (M_nash : ℝ))).card < 2 * d
                  · have hg : isGood ω k.val := ⟨k.isLt, hbf, hreg⟩
                    simp only [eq_true hg, not_true_eq_false, ite_false]
                    split_ifs
                    linarith [hcfg_nn ω]
                  · simp only [eq_true hbf, not_true_eq_false, eq_false hreg, not_false_eq_true,
                      ite_false, ite_true, zero_add]
                    split_ifs <;> linarith [hcfg_nn ω]
                · simp only [eq_false hbf, not_false_eq_true, ite_true]
                  split_ifs <;> linarith [hcfg_nn ω]
              have hbf_le : (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω k.val
                    then cfgMass d L K pE q ω else 0) ≤ (nE d L : ℝ) * (β / (K : ℝ)) :=
                (prob_not_bellFreeSlice_le d L K hd hp0 hp1' hq0.le hq1.le k).trans
                  (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _))
              linarith [hIrreg k i]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmarkov
      have hpos : (0 : ℝ) < (K : ℝ) / 4 := by linarith
      nlinarith
    calc (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ∑ y ∈ T, (cycleMat d L K hd pE T ω).mulVec (deltaT d L xi) y)
        ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ((1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) z) +
              (if ¬ goodCfg ω then (1 : ℝ) else 0) + C_dec * b * β ^ (-(d : ℝ) / 2)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt_ω ω) (hcfg_nn ω)
      _ = (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              (1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω Si 0 (nS d L K) (deltaT d L xi) z)) +
          (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (if ¬ goodCfg ω then (1 : ℝ) else 0)) +
          (∑ ω : Cfg d L K, cfgMass d L K pE q ω) * (C_dec * b * β ^ (-(d : ℝ) / 2)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) +
            C_dec * b * β ^ (-(d : ℝ) / 2) := by
          rw [sum_cfgMass, one_mul]; linarith [hEsc i, hbad_prob]
  -- Sum over `i : Fin m`:
  have hsum_m : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T)) (etaT d L T)) ≤
      (m : ℝ) * ((P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) +
        C_dec * b * β ^ (-(d : ℝ) / 2)) := by
    calc (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T)) (etaT d L T))
        ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ∑ i : Fin m, ∑ y ∈ T, (cycleMat d L K hd pE T ω).mulVec (deltaT d L (red L (x i))) y :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hstep1 ω) (hcfg_nn ω)
      _ = ∑ i : Fin m, ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ∑ y ∈ T, (cycleMat d L K hd pE T ω).mulVec (deltaT d L (red L (x i))) y := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ _i : Fin m, ((P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) +
            C_dec * b * β ^ (-(d : ℝ) / 2)) := Finset.sum_le_sum fun i _ => hper_i i
      _ = (m : ℝ) * ((P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) +
            C_dec * b * β ^ (-(d : ℝ) / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hm0 : m = 0
  · subst hm0; simp at hsum_m ⊢; exact hsum_m
  · have hP_nn : 0 ≤ P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := by
      have i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
      have h1 : 0 ≤ P_esc := by
        have hle := hEsc i0
        have hnn : 0 ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            (1 - ∑ y : Tor d L, killedFwd d L K hd pE T ω
              (ballT d L (red L (x i0)) (A_nat : ℝ)) 0 (nS d L K) (deltaT d L (red L (x i0))) y) :=
          Finset.sum_nonneg fun ω _ => mul_nonneg (hcfg_nn ω) (by
            have h2 := killedFwd_sum_le d L K hd hp0 hp1' T ω
              (ballT d L (red L (x i0)) (A_nat : ℝ)) (Nat.zero_le _) le_rfl (v := deltaT d L (red L (x i0)))
              (fun w => by unfold deltaT; split_ifs <;> norm_num)
            have h3 : ∑ w : Tor d L, deltaT d L (red L (x i0)) w = 1 := by unfold deltaT; simp
            linarith)
        linarith
      have h2 : 0 ≤ P_irreg := by
        have hle := hIrreg ⟨0, by omega⟩ i0
        have hnn : 0 ≤ ∑ ω : Cfg d L K, if ¬ (∀ z : Lat d, rho z (x i0) ≤ 11 * (A_nat : ℝ) →
            ((liftBlocked d L (x i0) (blockedSlice d L K hd T ω ⟨0, by omega⟩)).filter
              (fun w => rho w z ≤ (M_nash : ℝ))).card < 2 * d) then cfgMass d L K pE q ω else 0 :=
          Finset.sum_nonneg fun ω _ => by split_ifs <;> linarith [hcfg_nn ω]
        linarith
      have h3 : 0 ≤ (nE d L : ℝ) * (β / (K : ℝ)) := by positivity
      linarith
    calc (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T)) (etaT d L T))
        ≤ (m : ℝ) * ((P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) +
            C_dec * b * β ^ (-(d : ℝ) / 2)) := hsum_m
      _ ≤ (m : ℝ) * (C_dec * (P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) +
            C_dec * b * β ^ (-(d : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg m)
          nlinarith
      _ = C_dec * (m : ℝ) * ((P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) +
            b * β ^ (-(d : ℝ) / 2)) := by ring

/-! ## Section 3: Master Discrete Return-Rate Bound (via `TothReturnEnergyAbsorption`) -/

private lemma cross_term_pointwise_bound {L K m : ℕ} [NeZero L] {pE q : ℝ}
    (hd : 0 < d) (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (hTne : T.Nonempty) (x : Fin m → Lat d)
    (hinj : Function.Injective (fun i : Fin m => red L (x i)))
    (hT_eq : T = Finset.univ.image (fun i : Fin m => red L (x i)))
    (A_nat : ℕ) (k : Fin K) (back : Bool) (ω : Cfg d L K) :
    let mk := k.val * nE d L
    let g := gExp d L K hd hp0 hp1' hq0 hq1 T hTne ω
    let v_src : Fin m → Tor d L → ℝ := fun i =>
      if back then
        killedBwd d L K hd pE T ω (ballT d L (red L (x i)) (A_nat : ℝ)) mk (nS d L K) (deltaT d L (red L (x i)))
      else
        killedFwd d L K hd pE T ω (ballT d L (red L (x i)) (A_nat : ℝ)) 0 mk (deltaT d L (red L (x i)))
    let Y_dir : Tor d L → ℝ :=
      if back then Y_fwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val
      else Y_bwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val
    (if back then ipT d L ((Umat d L K hd pE q T ω).transpose.mulVec (etaT d L T)) g
     else ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T)) g) ≤
    (if isBellFreeSlice d L K hd ω k.val then ∑ i : Fin m, ipT d L (v_src i) Y_dir else 0) +
    (∑ i : Fin m, (1 - ∑ z : Tor d L, v_src i z)) +
    (if ¬ isBellFreeSlice d L K hd ω k.val then (m : ℝ) else 0) := by
  intro mk g v_src Y_dir
  have hmk_le : mk ≤ nS d L K := by
    unfold nS; exact Nat.mul_le_mul_right _ (le_of_lt k.isLt)
  have hg_Icc : ∀ z, 0 ≤ g z ∧ g z ≤ 1 := fun z =>
    (fExp_spec d L K hd hp0 hp1' hq0 hq1 T hTne ω).2.2.2.2.1 z
  have hY_Icc : ∀ z, 0 ≤ Y_dir z ∧ Y_dir z ≤ 1 := fun z => by
    cases back
    · exact matRange_transpose_mulVec_mem_Icc d L K hd hp0 hp1' T ω hmk_le le_rfl hg_Icc z
    · exact matRange_mulVec_mem_Icc d L K hd hp0 hp1' T ω (Nat.zero_le _) hmk_le hg_Icc z
  have hv_sum : ∀ i, (∑ z : Tor d L, v_src i z) ≤ 1 := fun i => by
    have h1 : (∑ w : Tor d L, deltaT d L (red L (x i)) w) = 1 := by unfold deltaT; simp
    cases back
    · exact (killedFwd_sum_le d L K hd hp0 hp1' T ω _ (Nat.zero_le _) hmk_le
        (fun w => by unfold deltaT; split_ifs <;> norm_num)).trans h1.le
    · exact (killedBwd_sum_le d L K hd hp0 hp1' T ω _ hmk_le le_rfl
        (fun w => by unfold deltaT; split_ifs <;> norm_num)).trans h1.le
  have hfactor : (if back then ipT d L ((Umat d L K hd pE q T ω).transpose.mulVec (etaT d L T)) g
        else ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T)) g) ≤
      ∑ i : Fin m, ipT d L
        (if back then (matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (deltaT d L (red L (x i)))
         else (matRange d L K hd pE T ω 0 mk).mulVec (deltaT d L (red L (x i))))
        Y_dir := by
    have hcy : cycleMat d L K hd pE T ω =
        matRange d L K hd pE T ω mk (nS d L K) * matRange d L K hd pE T ω 0 mk :=
      (matRange_mul d L K hd pE T ω (Nat.zero_le _) hmk_le le_rfl).symm
    have heta_sum := etaT_eq_sum_deltaT d L x hinj T hT_eq
    cases back
    · simp only [Bool.false_eq_true, ↓reduceIte, Y_dir]
      have h1 : ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T)) g =
          (1 - q) * ipT d L ((matRange d L K hd pE T ω 0 mk).mulVec (etaT d L T))
            (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val) := by
        unfold Umat Y_bwd
        rw [hcy, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
        have hpull : ipT d L ((1 - q) • (matRange d L K hd pE T ω mk (nS d L K)).mulVec
              ((matRange d L K hd pE T ω 0 mk).mulVec (etaT d L T))) g =
            (1 - q) * ipT d L ((matRange d L K hd pE T ω mk (nS d L K)).mulVec
              ((matRange d L K hd pE T ω 0 mk).mulVec (etaT d L T))) g := by
          unfold ipT; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
        rw [hpull, ipT_mulVec_adjoint]
      have h2 : ipT d L ((matRange d L K hd pE T ω 0 mk).mulVec (etaT d L T))
            (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val) =
          ∑ i : Fin m, ipT d L ((matRange d L K hd pE T ω 0 mk).mulVec (deltaT d L (red L (x i))))
            (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val) := by
        unfold ipT
        have hm : ∀ z, (matRange d L K hd pE T ω 0 mk).mulVec (etaT d L T) z =
            ∑ i : Fin m, (matRange d L K hd pE T ω 0 mk).mulVec (deltaT d L (red L (x i))) z := fun z => by
          change ∑ w, matRange d L K hd pE T ω 0 mk z w * etaT d L T w = _
          rw [heta_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; rfl
        simp_rw [hm, Finset.sum_mul]; exact Finset.sum_comm
      have hnn : 0 ≤ ∑ i : Fin m, ipT d L ((matRange d L K hd pE T ω 0 mk).mulVec (deltaT d L (red L (x i))))
          (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ => mul_nonneg
          (matRange_mulVec_mem_Icc d L K hd hp0 hp1' T ω (Nat.zero_le _) hmk_le
            (fun w => by unfold deltaT; split_ifs <;> norm_num) z).1
          (hY_Icc z).1
      rw [h1, h2]; nlinarith
    · simp only [↓reduceIte, Y_dir]
      have h1 : ipT d L ((Umat d L K hd pE q T ω).transpose.mulVec (etaT d L T)) g =
          (1 - q) * ipT d L ((matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (etaT d L T))
            (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val) := by
        unfold Umat Y_fwd
        rw [hcy, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
        have hpull : ipT d L ((1 - q) • (matRange d L K hd pE T ω 0 mk).transpose.mulVec
              ((matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (etaT d L T))) g =
            (1 - q) * ipT d L ((matRange d L K hd pE T ω 0 mk).transpose.mulVec
              ((matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (etaT d L T))) g := by
          unfold ipT; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
        rw [hpull, ipT_mulVec_adjoint, Matrix.transpose_transpose]
      have h2 : ipT d L ((matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (etaT d L T))
            (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val) =
          ∑ i : Fin m, ipT d L ((matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (deltaT d L (red L (x i))))
            (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val) := by
        unfold ipT
        have hm : ∀ z, (matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (etaT d L T) z =
            ∑ i : Fin m, (matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (deltaT d L (red L (x i))) z := fun z => by
          change ∑ w, matRange d L K hd pE T ω mk (nS d L K) w z * etaT d L T w = _
          rw [heta_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; rfl
        simp_rw [hm, Finset.sum_mul]; exact Finset.sum_comm
      have hnn : 0 ≤ ∑ i : Fin m, ipT d L
          ((matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (deltaT d L (red L (x i))))
          (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ => mul_nonneg
          (matRange_transpose_mulVec_mem_Icc d L K hd hp0 hp1' T ω hmk_le le_rfl
            (fun w => by unfold deltaT; split_ifs <;> norm_num) z).1
          (hY_Icc z).1
      rw [h1, h2]; nlinarith
  refine hfactor.trans ?_
  by_cases hbf : isBellFreeSlice d L K hd ω k.val
  · simp only [eq_true hbf, ite_true, not_true_eq_false, ite_false, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiff_le : ipT d L
          (if back then (matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (deltaT d L (red L (x i)))
           else (matRange d L K hd pE T ω 0 mk).mulVec (deltaT d L (red L (x i))))
          Y_dir - ipT d L (v_src i) Y_dir ≤ 1 - ∑ z : Tor d L, v_src i z := by
      unfold ipT; rw [← Finset.sum_sub_distrib]
      have hsum1 : (∑ z : Tor d L,
          (if back then (matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (deltaT d L (red L (x i)))
           else (matRange d L K hd pE T ω 0 mk).mulVec (deltaT d L (red L (x i)))) z) = 1 := by
        cases back
        · exact matRange_mulVec_deltaT_sum d L K hd pE T ω (Nat.zero_le _) hmk_le (red L (x i))
        · exact matRange_transpose_mulVec_deltaT_sum d L K hd pE T ω hmk_le le_rfl (red L (x i))
      rw [← hsum1, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      have hge : v_src i z ≤
          (if back then (matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (deltaT d L (red L (x i)))
           else (matRange d L K hd pE T ω 0 mk).mulVec (deltaT d L (red L (x i)))) z := by
        cases back
        · exact killedFwd_le_matRange d L K hd hp0 hp1' T ω _ (Nat.zero_le _) hmk_le
            (fun w => by unfold deltaT; split_ifs <;> norm_num) z
        · exact killedBwd_le_matRange_transpose d L K hd hp0 hp1' T ω _ hmk_le le_rfl
            (fun w => by unfold deltaT; split_ifs <;> norm_num) z
      nlinarith [(hY_Icc z).2]
    linarith
  · simp only [eq_false hbf, ite_false, not_false_eq_true, ite_true, zero_add]
    have h1 : (∑ i : Fin m, ipT d L
          (if back then (matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (deltaT d L (red L (x i)))
           else (matRange d L K hd pE T ω 0 mk).mulVec (deltaT d L (red L (x i))))
          Y_dir) ≤ (m : ℝ) := by
      calc (∑ i : Fin m, ipT d L
            (if back then (matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (deltaT d L (red L (x i)))
             else (matRange d L K hd pE T ω 0 mk).mulVec (deltaT d L (red L (x i))))
            Y_dir)
          ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            unfold ipT
            calc (∑ z : Tor d L,
                  (if back then (matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (deltaT d L (red L (x i)))
                   else (matRange d L K hd pE T ω 0 mk).mulVec (deltaT d L (red L (x i)))) z * Y_dir z)
                ≤ ∑ z : Tor d L,
                  (if back then (matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec (deltaT d L (red L (x i)))
                   else (matRange d L K hd pE T ω 0 mk).mulVec (deltaT d L (red L (x i)))) z * 1 :=
                  Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hY_Icc z).2 (by
                    cases back
                    · exact (matRange_mulVec_mem_Icc d L K hd hp0 hp1' T ω (Nat.zero_le _) hmk_le
                        (fun w => by unfold deltaT; split_ifs <;> norm_num) z).1
                    · exact (matRange_transpose_mulVec_mem_Icc d L K hd hp0 hp1' T ω hmk_le le_rfl
                        (fun w => by unfold deltaT; split_ifs <;> norm_num) z).1)
              _ = 1 := by
                  simp only [mul_one]
                  cases back
                  · exact matRange_mulVec_deltaT_sum d L K hd pE T ω (Nat.zero_le _) hmk_le (red L (x i))
                  · exact matRange_transpose_mulVec_deltaT_sum d L K hd pE T ω hmk_le le_rfl (red L (x i))
        _ = (m : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2 : 0 ≤ ∑ i : Fin m, (1 - ∑ z : Tor d L, v_src i z) :=
      Finset.sum_nonneg fun i _ => by linarith [hv_sum i]
    linarith

private lemma prob_bad_interval_le {pE q P_bad : ℝ}
    (hK300 : 300 ≤ K) (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hP_nn : 0 ≤ P_bad)
    (I : Finset ℕ) (hI_lo : K / 16 + K / 19 ≤ I.card) (hI_hi : I.card ≤ K / 7)
    (P : Cfg d L K → ℕ → Prop)
    (hP_bd : ∀ k ∈ I, (∑ ω : Cfg d L K, if ¬ P ω k then cfgMass d L K pE q ω else 0) ≤ P_bad) :
    (∑ ω : Cfg d L K, if (I.filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) ≤ 4 * P_bad := by
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1' hq0 hq1
  have hK19_pos : (0 : ℝ) < ((K / 19 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K / 19 by omega)
  have hcard_le : (I.card : ℝ) ≤ 4 * ((K / 19 : ℕ) : ℝ) := by exact_mod_cast (show I.card ≤ 4 * (K / 19) by omega)
  have hmarkov : ((K / 19 : ℕ) : ℝ) *
      (∑ ω : Cfg d L K, if (I.filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) ≤
      ∑ ω : Cfg d L K, cfgMass d L K pE q ω * ((I.filter (fun k => ¬ P ω k)).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with hlt
    · have hadd : (I.filter (P ω)).card + (I.filter (fun k => ¬ P ω k)).card = I.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
          Finset.filter_union_filter_not_eq]
      have hge : ((K / 19 : ℕ) : ℝ) ≤ ((I.filter (fun k => ¬ P ω k)).card : ℝ) := by
        exact_mod_cast (show K / 19 ≤ (I.filter (fun k => ¬ P ω k)).card by omega)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hge (hcfg_nn ω)
    · rw [mul_zero]; exact mul_nonneg (hcfg_nn ω) (Nat.cast_nonneg _)
  have hsum_eq : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * ((I.filter (fun k => ¬ P ω k)).card : ℝ)) =
      ∑ k ∈ I, ∑ ω : Cfg d L K, if ¬ P ω k then cfgMass d L K pE q ω else 0 := by
    have hcnt : ∀ ω : Cfg d L K,
        cfgMass d L K pE q ω * ((I.filter (fun k => ¬ P ω k)).card : ℝ) =
        ∑ k ∈ I, if ¬ P ω k then cfgMass d L K pE q ω else 0 := fun ω => by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    simp_rw [hcnt]; exact Finset.sum_comm
  have hsum_le : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * ((I.filter (fun k => ¬ P ω k)).card : ℝ)) ≤
      (I.card : ℝ) * P_bad := by
    rw [hsum_eq]
    calc (∑ k ∈ I, ∑ ω : Cfg d L K, if ¬ P ω k then cfgMass d L K pE q ω else 0)
        ≤ ∑ _k ∈ I, P_bad := Finset.sum_le_sum fun k hk => hP_bd k hk
      _ = (I.card : ℝ) * P_bad := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcomb : ((K / 19 : ℕ) : ℝ) *
      (∑ ω : Cfg d L K, if (I.filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) ≤
      (4 * ((K / 19 : ℕ) : ℝ)) * P_bad :=
    hmarkov.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le hP_nn))
  nlinarith

private lemma prob_not_goodTime4_le {pE q P_bad : ℝ}
    (hK300 : 300 ≤ K) (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hP_nn : 0 ≤ P_bad)
    (P : Cfg d L K → ℕ → Prop)
    (hP_bd : ∀ s_idx < K, (∑ ω : Cfg d L K, if ¬ P ω s_idx then cfgMass d L K pE q ω else 0) ≤ P_bad) :
    let good4 : Cfg d L K → Prop := fun ω =>
      (K / 16 : ℕ) ≤ ((Finset.Ico 0 (K / 8)).filter (P ω)).card ∧
      (K / 16 : ℕ) ≤ ((Finset.Ico (K / 8) (K / 4)).filter (P ω)).card ∧
      (K / 16 : ℕ) ≤ ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (P ω)).card ∧
      (K / 16 : ℕ) ≤ ((Finset.Ico (7 * K / 8) K).filter (P ω)).card
    (∑ ω : Cfg d L K, if ¬ good4 ω then cfgMass d L K pE q ω else 0) ≤ 16 * P_bad := by
  intro good4
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1' hq0 hq1
  have hb1 := prob_bad_interval_le d L K hK300 hp0 hp1' hq0 hq1 hP_nn
    (Finset.Ico 0 (K / 8)) (by simp only [Nat.card_Ico]; omega) (by simp only [Nat.card_Ico]; omega)
    P (fun s hs => hP_bd s (by have := (Finset.mem_Ico.mp hs).2; omega))
  have hb2 := prob_bad_interval_le d L K hK300 hp0 hp1' hq0 hq1 hP_nn
    (Finset.Ico (K / 8) (K / 4)) (by simp only [Nat.card_Ico]; omega) (by simp only [Nat.card_Ico]; omega)
    P (fun s hs => hP_bd s (by have := (Finset.mem_Ico.mp hs).2; omega))
  have hb3 := prob_bad_interval_le d L K hK300 hp0 hp1' hq0 hq1 hP_nn
    (Finset.Ico (3 * K / 4) (7 * K / 8)) (by simp only [Nat.card_Ico]; omega) (by simp only [Nat.card_Ico]; omega)
    P (fun s hs => hP_bd s (by have := (Finset.mem_Ico.mp hs).2; omega))
  have hb4 := prob_bad_interval_le d L K hK300 hp0 hp1' hq0 hq1 hP_nn
    (Finset.Ico (7 * K / 8) K) (by simp only [Nat.card_Ico]; omega) (by simp only [Nat.card_Ico]; omega)
    P (fun s hs => hP_bd s (Finset.mem_Ico.mp hs).2)
  have hpt_u : ∀ ω : Cfg d L K,
      (if ¬ good4 ω then cfgMass d L K pE q ω else 0) ≤
      (if ((Finset.Ico 0 (K / 8)).filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) +
      (if ((Finset.Ico (K / 8) (K / 4)).filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) +
      (if ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) +
      (if ((Finset.Ico (7 * K / 8) K).filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) := by
    intro ω
    by_cases hg : good4 ω
    · simp only [eq_true hg, not_true_eq_false, ite_false]
      have hnn := hcfg_nn ω; split_ifs <;> linarith
    · simp only [eq_false hg, not_false_eq_true, ite_true]
      have hnot : ((Finset.Ico 0 (K / 8)).filter (P ω)).card < K / 16 ∨
          ((Finset.Ico (K / 8) (K / 4)).filter (P ω)).card < K / 16 ∨
          ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (P ω)).card < K / 16 ∨
          ((Finset.Ico (7 * K / 8) K).filter (P ω)).card < K / 16 := by
        by_contra hall; push Not at hall; exact hg ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2⟩
      have hnn := hcfg_nn ω
      rcases hnot with h1 | h2 | h3 | h4
      · simp only [eq_true h1, ite_true]; split_ifs <;> linarith
      · simp only [eq_true h2, ite_true]; split_ifs <;> linarith
      · simp only [eq_true h3, ite_true]; split_ifs <;> linarith
      · simp only [eq_true h4, ite_true]; split_ifs <;> linarith
  have hsum_u : (∑ ω : Cfg d L K, if ¬ good4 ω then cfgMass d L K pE q ω else 0) ≤
      (∑ ω : Cfg d L K, if ((Finset.Ico 0 (K / 8)).filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) +
      (∑ ω : Cfg d L K, if ((Finset.Ico (K / 8) (K / 4)).filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) +
      (∑ ω : Cfg d L K, if ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) +
      (∑ ω : Cfg d L K, if ((Finset.Ico (7 * K / 8) K).filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) := by
    calc (∑ ω : Cfg d L K, if ¬ good4 ω then cfgMass d L K pE q ω else 0)
        ≤ ∑ ω : Cfg d L K,
            ((if ((Finset.Ico 0 (K / 8)).filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) +
            (if ((Finset.Ico (K / 8) (K / 4)).filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) +
            (if ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0) +
            (if ((Finset.Ico (7 * K / 8) K).filter (P ω)).card < K / 16 then cfgMass d L K pE q ω else 0)) :=
          Finset.sum_le_sum fun ω _ => hpt_u ω
      _ = _ := by simp only [Finset.sum_add_distrib]
  linarith

private lemma lift_dual_of_trunc {m : ℕ} {pE q P_tr : ℝ}
    (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (isBF : Cfg d L K → Prop) (good4 : Cfg d L K → Fin m → Prop)
    [∀ ω i, Decidable (good4 ω i)]
    (v_src v_trunc : Cfg d L K → Fin m → Tor d L → ℝ) (Y_dir : Cfg d L K → Tor d L → ℝ)
    (hv_nn : ∀ ω i z, 0 ≤ v_src ω i z) (hv_sum : ∀ ω i, (∑ z : Tor d L, v_src ω i z) ≤ 1)
    (hvt_pos : ∀ ω i z, good4 ω i → v_trunc ω i z = v_src ω i z)
    (hvt_neg : ∀ ω i z, ¬ good4 ω i → v_trunc ω i z = 0)
    (hY_Icc : ∀ ω z, 0 ≤ Y_dir ω z ∧ Y_dir ω z ≤ 1)
    (hbad : ∀ i : Fin m, (∑ ω : Cfg d L K, if ¬ good4 ω i then cfgMass d L K pE q ω else 0) ≤ P_tr) :
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      if isBF ω then ∑ i : Fin m, ipT d L (v_src ω i) (Y_dir ω) else 0) ≤
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      if isBF ω then ∑ i : Fin m, ipT d L (v_trunc ω i) (Y_dir ω) else 0) +
    (m : ℝ) * P_tr := by
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1' hq0 hq1
  have hdiff : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBF ω then ∑ i : Fin m, ipT d L (v_src ω i) (Y_dir ω) else 0) ≤
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBF ω then ∑ i : Fin m, ipT d L (v_trunc ω i) (Y_dir ω) else 0) +
      (∑ i : Fin m, ∑ ω : Cfg d L K, if ¬ good4 ω i then cfgMass d L K pE q ω else 0) := by
    have hswap : (∑ i : Fin m, ∑ ω : Cfg d L K, if ¬ good4 ω i then cfgMass d L K pE q ω else 0) =
        ∑ ω : Cfg d L K, cfgMass d L K pE q ω * ∑ i : Fin m, if ¬ good4 ω i then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hcfg_nn ω)
    by_cases hbf : isBF ω
    · simp only [eq_true hbf, ite_true, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hg : good4 ω i
      · have heq : v_trunc ω i = v_src ω i := funext fun z => hvt_pos ω i z hg
        simp [hg, heq]
      · simp only [eq_false hg, not_false_eq_true, ite_true]
        have h0 : ipT d L (v_trunc ω i) (Y_dir ω) = 0 := by
          unfold ipT; simp [hvt_neg ω i _ hg]
        rw [h0, zero_add]
        calc ipT d L (v_src ω i) (Y_dir ω)
            ≤ ∑ z : Tor d L, v_src ω i z * 1 := Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (hY_Icc ω z).2 (hv_nn ω i z)
          _ ≤ 1 := by simpa using hv_sum ω i
    · simp only [eq_false hbf, ite_false, zero_add]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hbad_sum : (∑ i : Fin m, ∑ ω : Cfg d L K, if ¬ good4 ω i then cfgMass d L K pE q ω else 0) ≤
      (m : ℝ) * P_tr :=
    (Finset.sum_le_sum fun i _ => hbad i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  linarith

private lemma sqrt_branch_dual_bound {m : ℕ}
    {β pE q C_dec C_flow P_irreg E_val : ℝ}
    (hd : 0 < d) (hK300 : 300 ≤ K) (hβ : 1 ≤ β)
    (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hCdec : 1 ≤ C_dec) (hPirreg_nn : 0 ≤ P_irreg)
    (A_nat : ℕ) (T : Finset (Tor d L)) (x : Fin m → Lat d) (k : Fin K)
    (isGood : Fin m → Cfg d L K → ℕ → Prop)
    (v_src : Cfg d L K → Fin m → Tor d L → ℝ) (Y_dir : Cfg d L K → Tor d L → ℝ)
    (hv_nn : ∀ ω i z, 0 ≤ v_src ω i z) (hv_sum : ∀ ω i, (∑ z : Tor d L, v_src ω i z) ≤ 1)
    (hv_B : ∀ ω i z, z ∈ blockedSlice d L K hd T ω k → v_src ω i z = 0)
    (hv_out : ∀ ω i z, (A_nat : ℝ) < rhoT z (red L (x i)) → v_src ω i z = 0)
    (hY_Icc : ∀ ω z, 0 ≤ Y_dir ω z ∧ Y_dir ω z ≤ 1)
    (hMid_v : ∀ ω i z, isBellFreeSlice d L K hd ω k.val →
      ((K / 16 : ℕ) ≤ ((Finset.Ico 0 (K / 8)).filter (isGood i ω)).card ∧
       (K / 16 : ℕ) ≤ ((Finset.Ico (K / 8) (K / 4)).filter (isGood i ω)).card ∧
       (K / 16 : ℕ) ≤ ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (isGood i ω)).card ∧
       (K / 16 : ℕ) ≤ ((Finset.Ico (7 * K / 8) K).filter (isGood i ω)).card) →
      v_src ω i z ≤ C_dec * β ^ (-(d : ℝ) / 2))
    (hbad_slice : ∀ (i : Fin m) (s_idx : ℕ), s_idx < K →
      (∑ ω : Cfg d L K, if ¬ isGood i ω s_idx then cfgMass d L K pE q ω else 0) ≤
        (nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)
    (hDual_from_trunc : ∀ v_trunc : Cfg d L K → Fin m → Tor d L → ℝ,
      (∀ ω i z, 0 ≤ v_trunc ω i z) →
      (∀ ω i, (∑ z : Tor d L, v_trunc ω i z) ≤ 1) →
      (∀ ω i z, isBellFreeSlice d L K hd ω k.val →
        v_trunc ω i z ≤ C_dec * (Real.sqrt β) ^ (-(d : ℝ))) →
      (∀ ω i z, z ∈ blockedSlice d L K hd T ω k → v_trunc ω i z = 0) →
      (∀ ω i z, (A_nat : ℝ) < rhoT z (red L (x i)) → v_trunc ω i z = 0) →
      ∃ J_tot : ℝ,
        J_tot ≤ C_flow * (m : ℝ) ^ 2 * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) ∧
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFreeSlice d L K hd ω k.val then ∑ i : Fin m, ipT d L (v_trunc ω i) (Y_dir ω) else 0) ≤
        (m : ℝ) * P_irreg + Real.sqrt (J_tot * E_val) +
        C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
          Real.sqrt (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            if isBellFreeSlice d L K hd ω k.val then ipT d L (Y_dir ω) (Y_dir ω) else 0)) :
    ∃ J_tot : ℝ,
      J_tot ≤ C_flow * (m : ℝ) ^ 2 * β ^ ((1 : ℝ) - (d : ℝ) / 2) ∧
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBellFreeSlice d L K hd ω k.val then ∑ i : Fin m, ipT d L (v_src ω i) (Y_dir ω) else 0) ≤
      (m : ℝ) * (P_irreg + 16 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) +
      Real.sqrt (J_tot * E_val) +
      C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
        Real.sqrt (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFreeSlice d L K hd ω k.val then ipT d L (Y_dir ω) (Y_dir ω) else 0) := by
  have hnE_nn : 0 ≤ (nE d L : ℝ) * (β / (K : ℝ)) := by positivity
  have hpow_neg : (Real.sqrt β) ^ (-(d : ℝ)) = β ^ (-(d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith only [hβ])]; congr 1; ring
  have hpow_en : (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) = β ^ ((1 : ℝ) - (d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith only [hβ])]; congr 1; ring
  let goodTime4 : Cfg d L K → Fin m → Prop := fun ω i =>
    (K / 16 : ℕ) ≤ ((Finset.Ico 0 (K / 8)).filter (isGood i ω)).card ∧
    (K / 16 : ℕ) ≤ ((Finset.Ico (K / 8) (K / 4)).filter (isGood i ω)).card ∧
    (K / 16 : ℕ) ≤ ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (isGood i ω)).card ∧
    (K / 16 : ℕ) ≤ ((Finset.Ico (7 * K / 8) K).filter (isGood i ω)).card
  let v_trunc : Cfg d L K → Fin m → Tor d L → ℝ := fun ω i z =>
    if goodTime4 ω i then v_src ω i z else 0
  have hvt_nn : ∀ ω i z, 0 ≤ v_trunc ω i z := fun ω i z => by
    dsimp only [v_trunc]; split_ifs; exact hv_nn ω i z; exact le_rfl
  have hvt_sum : ∀ ω i, (∑ z : Tor d L, v_trunc ω i z) ≤ 1 := fun ω i => by
    dsimp only [v_trunc]; split_ifs; exact hv_sum ω i; simp
  have hvt_B : ∀ ω i z, z ∈ blockedSlice d L K hd T ω k → v_trunc ω i z = 0 := fun ω i z hz => by
    dsimp only [v_trunc]; split_ifs; exact hv_B ω i z hz; rfl
  have hvt_out : ∀ ω i z, (A_nat : ℝ) < rhoT z (red L (x i)) → v_trunc ω i z = 0 := fun ω i z hz => by
    dsimp only [v_trunc]; split_ifs; exact hv_out ω i z hz; rfl
  have hvt_pt : ∀ ω i z, isBellFreeSlice d L K hd ω k.val →
      v_trunc ω i z ≤ C_dec * (Real.sqrt β) ^ (-(d : ℝ)) := fun ω i z hbf => by
    rw [hpow_neg]; dsimp only [v_trunc]; split_ifs with hg
    · exact hMid_v ω i z hbf hg
    · exact mul_nonneg (by linarith only [hCdec]) (Real.rpow_nonneg (by linarith only [hβ]) _)
  obtain ⟨J_tot, hJ_sq_k, hDual_tr⟩ := hDual_from_trunc v_trunc hvt_nn hvt_sum hvt_pt hvt_B hvt_out
  have hbad_gt4 : ∀ i : Fin m,
      (∑ ω : Cfg d L K, if ¬ goodTime4 ω i then cfgMass d L K pE q ω else 0) ≤
        16 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := fun i =>
    prob_not_goodTime4_le d L K hK300 hp0 hp1' hq0 hq1 (add_nonneg hnE_nn hPirreg_nn)
      (isGood i) (hbad_slice i)
  have hlift := lift_dual_of_trunc d L K hp0 hp1' hq0 hq1
    (fun ω => isBellFreeSlice d L K hd ω k.val) goodTime4 v_src v_trunc Y_dir
    hv_nn hv_sum
    (fun ω i z hg => by simp [v_trunc, hg])
    (fun ω i z hg => by simp [v_trunc, hg])
    hY_Icc hbad_gt4
  refine ⟨J_tot, hpow_en ▸ hJ_sq_k, ?_⟩
  have h1 := hlift.trans (add_le_add hDual_tr le_rfl)
  exact h1.trans_eq (by ring)

private lemma master_cross_combine {L K m : ℕ} [NeZero L]
    {β pE q c_kp C_flow C_ret J_tot J_ub N_val E_val F_val P_extra δ : ℝ}
    (hd : 0 < d) (hL2 : 2 ≤ L) (hLpos : 0 < (L : ℝ))
    (_hβ : 1 ≤ β) (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (hp_ub : pE ≤ β / (K : ℝ))
    (hq0 : 0 < q) (hq1 : q < 1)
    (hCret : 1 ≤ C_ret) (hCflow_le : C_flow ≤ C_ret)
    (hJtot_le : J_tot ≤ J_ub) (hE_nn : 0 ≤ E_val) (hδ_nn : 0 ≤ δ)
    (A_nat : ℕ) (T : Finset (Tor d L)) (hTne : T.Nonempty) (x : Fin m → Lat d)
    (hinj : Function.Injective (fun i : Fin m => red L (x i)))
    (hT_eq : T = Finset.univ.image (fun i : Fin m => red L (x i)))
    (k : Fin K) (back : Bool)
    (hδ_le : P_extra + 2 * Real.exp (-c_kp * β) + (nE d L : ℝ) * (β / (K : ℝ)) ≤ δ)
    (hN_eq : N_val = ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      ipT d L (gExp d L K hd hp0 hp1' hq0 hq1 T hTne ω) (gExp d L K hd hp0 hp1' hq0 hq1 T hTne ω))
    (hF_eq : F_val = ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      (if back then ipT d L ((Umat d L K hd pE q T ω).transpose.mulVec (etaT d L T))
          (gExp d L K hd hp0 hp1' hq0 hq1 T hTne ω)
       else ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T))
          (gExp d L K hd hp0 hp1' hq0 hq1 T hTne ω)))
    (hDual_k :
      let mk := k.val * nE d L
      let v_src : Cfg d L K → Fin m → Tor d L → ℝ := fun ω i =>
        if back then
          killedBwd d L K hd pE T ω (ballT d L (red L (x i)) (A_nat : ℝ)) mk (nS d L K) (deltaT d L (red L (x i)))
        else
          killedFwd d L K hd pE T ω (ballT d L (red L (x i)) (A_nat : ℝ)) 0 mk (deltaT d L (red L (x i)))
      let Y_dir : Cfg d L K → Tor d L → ℝ := fun ω =>
        if back then Y_fwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val
        else Y_bwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBellFreeSlice d L K hd ω k.val then ∑ i : Fin m, ipT d L (v_src ω i) (Y_dir ω) else 0) ≤
      (m : ℝ) * P_extra +
      Real.sqrt (J_tot * E_val) +
      C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
        Real.sqrt (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFreeSlice d L K hd ω k.val then ipT d L (Y_dir ω) (Y_dir ω) else 0))
    (hEsc_i : ∀ i : Fin m,
      let mk := k.val * nE d L
      let v_src : Cfg d L K → Tor d L → ℝ := fun ω =>
        if back then
          killedBwd d L K hd pE T ω (ballT d L (red L (x i)) (A_nat : ℝ)) mk (nS d L K) (deltaT d L (red L (x i)))
        else
          killedFwd d L K hd pE T ω (ballT d L (red L (x i)) (A_nat : ℝ)) 0 mk (deltaT d L (red L (x i)))
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (1 - ∑ z : Tor d L, v_src ω z)) ≤
        2 * Real.exp (-c_kp * β)) :
    F_val ≤ C_ret * (m : ℝ) * δ + Real.sqrt (J_ub * E_val) +
      C_ret * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_val := by
  let mk := k.val * nE d L
  have hmk_le : mk ≤ nS d L K := by
    unfold nS; exact Nat.mul_le_mul_right _ (le_of_lt k.isLt)
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω :=
    cfgMass_nonneg d L K hp0 hp1' hq0.le hq1.le
  let g : Cfg d L K → Tor d L → ℝ := fun ω => gExp d L K hd hp0 hp1' hq0 hq1 T hTne ω
  let v_src : Cfg d L K → Fin m → Tor d L → ℝ := fun ω i =>
    if back then
      killedBwd d L K hd pE T ω (ballT d L (red L (x i)) (A_nat : ℝ)) mk (nS d L K) (deltaT d L (red L (x i)))
    else
      killedFwd d L K hd pE T ω (ballT d L (red L (x i)) (A_nat : ℝ)) 0 mk (deltaT d L (red L (x i)))
  let Y_dir : Cfg d L K → Tor d L → ℝ := fun ω =>
    if back then Y_fwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val
    else Y_bwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k.val
  have hExp_cross : F_val ≤
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBellFreeSlice d L K hd ω k.val then ∑ i : Fin m, ipT d L (v_src ω i) (Y_dir ω) else 0) +
      (∑ i : Fin m, ∑ ω : Cfg d L K, cfgMass d L K pE q ω * (1 - ∑ z : Tor d L, v_src ω i z)) +
      (m : ℝ) * (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω k.val then cfgMass d L K pE q ω else 0) := by
    rw [hF_eq]
    calc (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            (if back then ipT d L ((Umat d L K hd pE q T ω).transpose.mulVec (etaT d L T)) (g ω)
             else ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T)) (g ω)))
        ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ((if isBellFreeSlice d L K hd ω k.val then ∑ i : Fin m, ipT d L (v_src ω i) (Y_dir ω) else 0) +
             (∑ i : Fin m, (1 - ∑ z : Tor d L, v_src ω i z)) +
             (if ¬ isBellFreeSlice d L K hd ω k.val then (m : ℝ) else 0)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (cross_term_pointwise_bound d hd hp0 hp1' hq0 hq1 T hTne x hinj hT_eq A_nat k back ω)
            (hcfg_nn ω)
      _ = (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              if isBellFreeSlice d L K hd ω k.val then ∑ i : Fin m, ipT d L (v_src ω i) (Y_dir ω) else 0) +
          (∑ i : Fin m, ∑ ω : Cfg d L K, cfgMass d L K pE q ω * (1 - ∑ z : Tor d L, v_src ω i z)) +
          (m : ℝ) * (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω k.val then cfgMass d L K pE q ω else 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  have hEsc_sum : (∑ i : Fin m, ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        (1 - ∑ z : Tor d L, v_src ω i z)) ≤ (m : ℝ) * (2 * Real.exp (-c_kp * β)) := by
    calc (∑ i : Fin m, ∑ ω : Cfg d L K, cfgMass d L K pE q ω * (1 - ∑ z : Tor d L, v_src ω i z))
        ≤ ∑ _i : Fin m, (2 * Real.exp (-c_kp * β)) := Finset.sum_le_sum fun i _ => hEsc_i i
      _ = (m : ℝ) * (2 * Real.exp (-c_kp * β)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBF_bd : (m : ℝ) * (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω k.val
        then cfgMass d L K pE q ω else 0) ≤ (m : ℝ) * ((nE d L : ℝ) * (β / (K : ℝ))) :=
    mul_le_mul_of_nonneg_left
      ((prob_not_bellFreeSlice_le d L K hd hp0 hp1' hq0.le hq1.le k).trans
        (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _)))
      (Nat.cast_nonneg m)
  have hNY_le : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBellFreeSlice d L K hd ω k.val then ipT d L (Y_dir ω) (Y_dir ω) else 0) ≤ N_val := by
    rw [hN_eq]
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hcfg_nn ω)
    split_ifs
    · cases back
      · exact matRange_transpose_ip_le d L K hd hL2 hp0 hp1' T ω hmk_le le_rfl (g ω)
      · exact matRange_ip_le d L K hd hL2 hp0 hp1' T ω (Nat.zero_le _) hmk_le (g ω)
    · exact Finset.sum_nonneg fun z _ => mul_self_nonneg _
  have hsqrt_E : Real.sqrt (J_tot * E_val) ≤ Real.sqrt (J_ub * E_val) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hJtot_le hE_nn)
  have hsqrt_N : C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
        Real.sqrt (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFreeSlice d L K hd ω k.val then ipT d L (Y_dir ω) (Y_dir ω) else 0) ≤
      C_ret * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_val := by
    have hfac1 : C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) ≤ C_ret * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCflow_le (Nat.cast_nonneg m))
        (Real.rpow_nonneg hLpos.le _)
    exact mul_le_mul hfac1 (Real.sqrt_le_sqrt hNY_le) (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg m)) (Real.rpow_nonneg hLpos.le _))
  have hδ_dom : (m : ℝ) * P_extra +
      (m : ℝ) * (2 * Real.exp (-c_kp * β)) + (m : ℝ) * ((nE d L : ℝ) * (β / (K : ℝ))) ≤
      C_ret * (m : ℝ) * δ := by
    have hmul_le : (m : ℝ) * (P_extra + 2 * Real.exp (-c_kp * β) + (nE d L : ℝ) * (β / (K : ℝ))) ≤
        C_ret * (m : ℝ) * δ := by
      calc (m : ℝ) * (P_extra + 2 * Real.exp (-c_kp * β) + (nE d L : ℝ) * (β / (K : ℝ)))
          ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg m)
        _ ≤ C_ret * ((m : ℝ) * δ) := by nlinarith [mul_nonneg (Nat.cast_nonneg m) hδ_nn]
        _ = C_ret * (m : ℝ) * δ := by ring
    linarith
  have hcomb := hExp_cross.trans (add_le_add (add_le_add hDual_k hEsc_sum) hBF_bd)
  have hfinal : ∀ {x a b c d e a' b' f : ℝ},
      x ≤ (c + a + b) + d + e → a ≤ a' → b ≤ b' → c + d + e ≤ f → x ≤ f + a' + b' := by
    intros; linarith
  exact hfinal hcomb hsqrt_E hsqrt_N hδ_dom

/-- Bundled core analytic parameters and bounds shared across §1–6 (Nash decay,
multi-lap Nash decay, exponential escape, slice flow-duality, and the master return-rate &
dissipation bound) so that `DiscreteReturnBound` and `DiscreteDelayedAndCoupling` share the
exact same `M_nash, M_sp, C_dec, C_kp, c_kp, C_sp, c_sp, ξ_sp, p₀_sp, C_flow, K_ret`. -/
structure DiscreteCoreParams (d : ℕ) (hd3 : 3 ≤ d) where
  M_nash : ℕ
  A_nash : ℝ
  C_dec : ℝ
  C_kp : ℝ
  c_kp : ℝ
  M_sp : ℕ
  A_flow_min : ℝ
  C_sp : ℝ
  c_sp : ℝ
  ξ_sp : ℝ
  p₀_sp : ℝ
  C_flow : ℝ
  K_ret : ℝ
  hMnash : 20 * d + 20 < M_nash
  hAnash : 1 ≤ A_nash
  hCdec : 1 ≤ C_dec
  hCkp : 1 ≤ C_kp
  hckp : 0 < c_kp
  hMmin : 1 ≤ M_sp
  hM2d : 2 * d ≤ M_sp
  hAflow_min : 1 ≤ A_flow_min
  hCsp : 0 < C_sp
  hcsp : 0 < c_sp
  hξsp : 0 < ξ_sp
  hp0_pos : 0 < p₀_sp
  hp0_lt : p₀_sp < 1
  hCflow : 1 ≤ C_flow
  hKret : 0 < K_ret
  hPtwise : ∀ (L K : ℕ) [NeZero L] {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K)
      (x₀ : Lat d) (A : ℝ),
      1 ≤ β → A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) → 100 ≤ K →
      0 ≤ pE → pE ≤ 1 / 100 →
      404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 →
      (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE →
      let isGoodSlice : ℕ → Prop := fun k =>
        ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
          ∀ z : Lat d, rho z x₀ ≤ 11 * A →
            ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
              (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
      (K / 10 : ℕ) ≤ ((Finset.range (K / 2)).filter isGoodSlice).card →
      (K / 10 : ℕ) ≤ ((Finset.Ico (K / 2) K).filter isGoodSlice).card →
      ∀ x y : Tor d L,
        x ∈ ballT d L (red L x₀) A → y ∈ ballT d L (red L x₀) A →
        x ∉ blockedAt d L K (by omega) T ω 0 → y ∉ blockedAt d L K (by omega) T ω 0 →
        killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (nS d L K) (deltaT d L x) y ≤
          C_dec * β ^ (-(d : ℝ) / 2)
  hMidPtwise : ∀ (L K : ℕ) [NeZero L] {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K)
      (x₀ : Lat d) (A : ℝ),
      1 ≤ β → A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) → 300 ≤ K →
      0 ≤ pE → pE ≤ 1 / 100 →
      404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 →
      (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE →
      let isGoodSlice : ℕ → Prop := fun k =>
        ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
          ∀ z : Lat d, rho z x₀ ≤ 11 * A →
            ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
              (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
      (K / 16 : ℕ) ≤ ((Finset.Ico 0 (K / 8)).filter isGoodSlice).card →
      (K / 16 : ℕ) ≤ ((Finset.Ico (K / 8) (K / 4)).filter isGoodSlice).card →
      (K / 16 : ℕ) ≤ ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter isGoodSlice).card →
      (K / 16 : ℕ) ≤ ((Finset.Ico (7 * K / 8) K).filter isGoodSlice).card →
      ∀ (k : Fin K), K / 4 ≤ k.val → k.val < 3 * K / 4 →
      isBellFreeSlice d L K (by omega) ω k.val →
      ∀ x y : Tor d L,
        x ∈ ballT d L (red L x₀) A → y ∈ ballT d L (red L x₀) A →
        x ∉ blockedAt d L K (by omega) T ω 0 →
        y ∉ blockedSlice d L K (by omega) T ω k →
        killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (k.val * nE d L) (deltaT d L x) y ≤
          C_dec * β ^ (-(d : ℝ) / 2) ∧
        killedBwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) (k.val * nE d L) (nS d L K) (deltaT d L x) y ≤
          C_dec * β ^ (-(d : ℝ) / 2)
  hMultiPtwise : ∀ (L K : ℕ) [NeZero L] {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K)
      (x₀ : Lat d) (A : ℝ) (r : ℕ),
      1 ≤ β → 1 ≤ r → A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) → 100 ≤ K →
      0 ≤ pE → pE ≤ 1 / 100 →
      404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 →
      (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE →
      let isGoodSlice : ℕ → Prop := fun k =>
        ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
          ∀ z : Lat d, rho z x₀ ≤ 11 * A →
            ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
              (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
      (K / 2 : ℕ) ≤ ((Finset.range K).filter isGoodSlice).card →
      ∀ (m_s : ℕ), m_s ≤ nS d L K →
      ∀ x y : Tor d L,
        x ∈ ballT d L (red L x₀) A → y ∈ ballT d L (red L x₀) A →
        x ∉ blockedAt d L K (by omega) T ω 0 →
        killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 m_s
          ((killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (nS d L K))^[2 * r]
            (deltaT d L x)) y ≤
          C_dec * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) ∧
        killedBwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) m_s (nS d L K)
          ((killedBwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (nS d L K))^[2 * r]
            (deltaT d L x)) y ≤
          C_dec * ((r : ℝ) * β) ^ (-(d : ℝ) / 2)
  hEscBounds : ∀ (L K A : ℕ) [NeZero L] {β pE q : ℝ} (T : Finset (Tor d L)) (x : Tor d L)
      {a b_end : ℕ},
      2 ≤ L → 1 ≤ β → C_kp * β ≤ (A : ℝ) → 2 * A ^ 2 ≤ K →
      0 ≤ pE → pE ≤ β / (K : ℝ) → 0 ≤ q → q ≤ 1 →
      a ≤ b_end → b_end ≤ nS d L K →
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        (1 - ∑ y : Tor d L,
          killedFwd d L K (by omega) pE T ω (ballT d L x (A : ℝ)) a b_end (deltaT d L x) y)) ≤
        2 * Real.exp (-c_kp * β) ∧
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        (1 - ∑ y : Tor d L,
          killedBwd d L K (by omega) pE T ω (ballT d L x (A : ℝ)) a b_end (deltaT d L x) y)) ≤
        2 * Real.exp (-c_kp * β)
  hSliceDual : ∀ (L K m : ℕ) [NeZero L] {pE q p p_near A s : ℝ}
      (T : Finset (Tor d L)) (x : Fin m → Lat d) (k : Fin K) (hK : 0 < K),
      0 ≤ pE → pE ≤ 1 → 0 ≤ q → q ≤ 1 → 0 ≤ p → p ≤ p₀_sp → 0 ≤ p_near →
      A_flow_min ≤ A → 1 ≤ s → s ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
      Function.Injective (fun i : Fin m => red L (x i)) →
      (∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (M_sp : ℝ)) F_T →
        (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, hK⟩
          then cfgMass d L K pE q ω else 0) ≤ p ^ F_T.card) →
      (∀ F_T : Finset (Tor d L), F_T.card = 2 * d →
        (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, hK⟩
          then cfgMass d L K pE q ω else 0) ≤ p_near ^ (2 * d)) →
      (∀ i : Fin m,
        (∑ ω : Cfg d L K,
          if ¬ (∀ z : Lat d, rho z (x i) ≤ 11 * A →
            ((liftBlocked d L (x i) (blockedSlice d L K (by omega) T ω k)).filter
              (fun w => rho w z ≤ (M_nash : ℝ))).card < 2 * d)
          then cfgMass d L K pE q ω else 0) ≤
          C_sp * A ^ d * p_near ^ (2 * d) + C_sp * Real.exp (-c_sp * A ^ ξ_sp)) ∧
      ∀ (v_src : Cfg d L K → Fin m → Tor d L → ℝ)
        (isBellFree : Cfg d L K → Prop),
        (∀ ω i z, 0 ≤ v_src ω i z) →
        (∀ ω i, (∑ z : Tor d L, v_src ω i z) ≤ 1) →
        (∀ ω i z, isBellFree ω → v_src ω i z ≤ C_dec * s ^ (-(d : ℝ))) →
        (∀ ω i z, z ∈ blockedSlice d L K (by omega) T ω k → v_src ω i z = 0) →
        (∀ ω i z, A < rhoT z (red L (x i)) → v_src ω i z = 0) →
        ∀ (Y : Cfg d L K → Tor d L → ℝ),
          (∀ ω z, 0 ≤ Y ω z ∧ Y ω z ≤ 1) →
          ∃ J_tot : ℝ, 0 ≤ J_tot ∧
            (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              (if isBellFree ω then ∑ i : Fin m, ipT d L (v_src ω i) (Y ω) else 0)) ≤
              (m : ℝ) * (C_sp * A ^ d * p_near ^ (2 * d) + C_sp * Real.exp (-c_sp * A ^ ξ_sp)) +
              Real.sqrt (J_tot * (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                if isBellFree ω then dirForm d L (blockedSlice d L K (by omega) T ω k) (Y ω) else 0)) +
              C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
                Real.sqrt (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                  if isBellFree ω then ipT d L (Y ω) (Y ω) else 0) ∧
            ((∀ i j : Fin m, i ≠ j → 12 * A < rhoT (red L (x i)) (red L (x j))) →
              J_tot ≤ C_flow * ((m : ℝ) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
                ((rhoT (red L (x i)) (red L (x j))) ^ ((2 : ℝ) - (d : ℝ)) +
                  A ^ ((d : ℝ) / 2) * (rhoT (red L (x i)) (red L (x j))) ^ ((1 : ℝ) - (d : ℝ))))) ∧
            ((∀ z : Tor d L, ∀ r : ℝ, 0 ≤ r →
                ((Finset.univ.filter (fun i : Fin m => rhoT (red L (x i)) z ≤ r)).card : ℝ) ≤
                  (4 * (M_sp : ℝ)) * (1 + r) ^ ((1 : ℝ) / 100)) →
              J_tot ≤ C_flow * (4 * (M_sp : ℝ)) * (m : ℝ) * A ^ ((1 : ℝ) / 100)) ∧
            J_tot ≤ C_flow * (m : ℝ) ^ 2 * s ^ ((2 : ℝ) - (d : ℝ))
  hMaster : ∀ (L K m : ℕ) [NeZero L] {β pE q p : ℝ} (A_nat : ℕ)
      (T : Finset (Tor d L)) (x : Fin m → Lat d),
      1 ≤ β → 1 ≤ m → max A_nash A_flow_min ≤ (A_nat : ℝ) → C_kp * β ≤ (A_nat : ℝ) →
      100 * ((A_nat : ℝ) + 1) ≤ (L : ℝ) →
      (hK : max 100 (2 * A_nat ^ 2) ≤ K) →
      0 ≤ pE → pE ≤ 1 / 100 →
      pE ≤ β / (K : ℝ) →
      (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE →
      404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 →
      0 < q → q < 1 → 0 ≤ p → p ≤ p₀_sp →
      Function.Injective (fun i : Fin m => red L (x i)) →
      T = Finset.univ.image (fun i : Fin m => red L (x i)) →
      (∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (M_sp : ℝ)) F_T →
        (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω
            ⟨0, lt_of_lt_of_le (by norm_num) ((le_max_left 100 _).trans hK)⟩
          then cfgMass d L K pE q ω else 0) ≤ p ^ F_T.card) →
      ∀ (b J_ub : ℝ), 0 ≤ b → 0 ≤ J_ub →
        (∀ i : Fin m, ((T.filter (fun y => rhoT y (red L (x i)) ≤ (A_nat : ℝ))).card : ℝ) ≤ b) →
        (((∀ i j : Fin m, i ≠ j → 12 * (A_nat : ℝ) < rhoT (red L (x i)) (red L (x j))) ∧
          C_flow * ((m : ℝ) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
            ((rhoT (red L (x i)) (red L (x j))) ^ ((2 : ℝ) - (d : ℝ)) +
              (A_nat : ℝ) ^ ((d : ℝ) / 2) * (rhoT (red L (x i)) (red L (x j))) ^ ((1 : ℝ) - (d : ℝ)))) ≤ J_ub) ∨
         ((∀ z : Tor d L, ∀ r : ℝ, 0 ≤ r →
            ((Finset.univ.filter (fun i : Fin m => rhoT (red L (x i)) z ≤ r)).card : ℝ) ≤
              (4 * (M_sp : ℝ)) * (1 + r) ^ ((1 : ℝ) / 100)) ∧
          C_flow * (4 * (M_sp : ℝ)) * (m : ℝ) * (A_nat : ℝ) ^ ((1 : ℝ) / 100) ≤ J_ub) ∨
         (300 ≤ K ∧ C_flow * (m : ℝ) ^ 2 * β ^ ((1 : ℝ) - (d : ℝ) / 2) ≤ J_ub)) →
        let δ : ℝ := 2 * Real.exp (-c_kp * β) +
          20 * ((nE d L : ℝ) * (β / (K : ℝ)) +
            C_sp * (A_nat : ℝ) ^ d * p ^ (2 * d) +
            C_sp * Real.exp (-c_sp * (A_nat : ℝ) ^ ξ_sp))
        returnRate d L K (by omega) pE q T ≤
          K_ret * (δ + b * β ^ (-(d : ℝ) / 2) + J_ub / ((m : ℝ) * β) +
            (m : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q) ∧
        (∀ (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hTne : T.Nonempty),
          (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            dissipT d L K (by omega) pE q T ω
              (gExp d L K (by omega) hp0 hp1' hq0 hq1 T hTne ω)) ≤
          2 * (m : ℝ) * (K_ret * (δ + b * β ^ (-(d : ℝ) / 2) + J_ub / ((m : ℝ) * β) +
            (m : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q)))

/-- **Bundled Core Discrete Parameters and Master Bound**:
Constructs one `DiscreteCoreParams d hd3` sharing `M_nash, M_sp, C_dec, C_kp, c_kp, C_flow, K_ret`
across all Nash, escape, slice flow-duality, and master return-rate/dissipation estimates. -/
theorem discrete_core_params (hd3 : 3 ≤ d) : Nonempty (DiscreteCoreParams d hd3) := by
  have hd : 0 < d := by omega
  obtain ⟨M_nash, A_nash, C_dec, hMnash, hAnash, hCdec, hPtwise, hMidPtwise, hMultiPtwise⟩ :=
    killedFwd_and_mid_pointwise_le d hd3
  obtain ⟨C_kp, c_kp, hCkp, hckp, hEscBounds⟩ := escape_prob_bounds d hd3
  obtain ⟨M_sp, A_flow_min, C_sp, c_sp, ξ_sp, p₀_sp, C_flow,
      hMmin, hM2d, hAflow_min, hCsp, hcsp, hξsp, hp0_pos, hp0_lt, hCflow, hSliceDual⟩ :=
    discrete_slice_duality_params d hd3 M_nash hMnash C_dec hCdec
  let C_ret : ℝ := max C_dec C_flow
  have hCret : 1 ≤ C_ret := le_trans hCdec (le_max_left _ _)
  obtain ⟨K_ret, hKret, hAbsorb⟩ := Conjectures.EdgePublic.TothReturnEnergyAbsorption C_ret hCret
  let A_min : ℝ := max A_nash A_flow_min
  refine ⟨⟨M_nash, A_nash, C_dec, C_kp, c_kp, M_sp, A_flow_min, C_sp, c_sp, ξ_sp, p₀_sp, C_flow, K_ret,
    hMnash, hAnash, hCdec, hCkp, hckp, hMmin, hM2d, hAflow_min, hCsp, hcsp, hξsp, hp0_pos, hp0_lt,
    hCflow, hKret, hPtwise, hMidPtwise, hMultiPtwise, hEscBounds, hSliceDual, ?_⟩⟩
  intro L K m _ β pE q p A_nat T x hβ hm hA_min hA_kp hL_ge hK_max
    hp0 hp1 hp_ub hp_lb hp_small hq0 hq1 hp_nn hp_le hinj hT_eq hSparseTor
    b J_ub hb hJ_ub hBallCard hCase δ
  have hK100 : 100 ≤ K := (le_max_left _ _).trans hK_max
  have hK2A : 2 * A_nat ^ 2 ≤ K := (le_max_right _ _).trans hK_max
  have hKpos : 0 < K := by omega
  have hp1' : pE ≤ 1 := by linarith
  have hA_nash : A_nash ≤ (A_nat : ℝ) := (le_max_left _ _).trans hA_min
  have hA_flow : A_flow_min ≤ (A_nat : ℝ) := (le_max_right _ _).trans hA_min
  have hL2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ (L : ℝ) := by linarith [le_trans hAnash hA_nash]
    exact_mod_cast this
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hTne : T.Nonempty := by
    rw [hT_eq]; exact ⟨red L (x ⟨0, hm⟩), Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
  have hTcard : T.card = m := by
    rw [hT_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1' hq0.le hq1.le
  -- Abbreviations for the quantities in `TothReturnEnergyAbsorption`:
  set g := fun ω => gExp d L K hd hp0 hp1' hq0 hq1 T hTne ω
  set r_val := returnRate d L K hd pE q T
  set D_val := ∑ ω : Cfg d L K, cfgMass d L K pE q ω * dissipT d L K hd pE q T ω (g ω)
  set N_val := ∑ ω : Cfg d L K, cfgMass d L K pE q ω * ipT d L (g ω) (g ω)
  set direct := ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
    ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T)) (etaT d L T)
  set crossFwd := ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
    ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T)) (g ω)
  set crossBwd := ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
    ipT d L ((Umat d L K hd pE q T ω).transpose.mulVec (etaT d L T)) (g ω)
  have hDecomp := returnRate_decomposition d L K hd hL2 hKpos hp0 hp1' hq0 hq1 T hTne
  have hN_nn : 0 ≤ N_val := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (hcfg_nn ω) (Finset.sum_nonneg fun z _ => mul_self_nonneg _)
  have hqN_le_D : q * N_val ≤ D_val := hDecomp.2
  have hD_nn : 0 ≤ D_val := le_trans (mul_nonneg hq0.le hN_nn) hqN_le_D
  have hδ_nn : 0 ≤ δ := by
    dsimp only [δ]
    have h1 : 0 ≤ Real.exp (-c_kp * β) := (Real.exp_pos _).le
    have h2 : 0 ≤ (nE d L : ℝ) * (β / (K : ℝ)) := by positivity
    have h3 : 0 ≤ C_sp * (A_nat : ℝ) ^ d * p ^ (2 * d) := by positivity
    have h4 : 0 ≤ C_sp * Real.exp (-c_sp * (A_nat : ℝ) ^ ξ_sp) := mul_nonneg hCsp.le (Real.exp_pos _).le
    linarith
  have hNearTor_of_sparse : ∀ F_T : Finset (Tor d L), F_T.card = 2 * d →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K hd ω ⟨0, hKpos⟩
        then cfgMass d L K pE q ω else 0) ≤ p ^ (2 * d) := by
    intro F_T hcard
    have hne : F_T.Nonempty := Finset.card_pos.mp (by omega)
    have hsp : TorSparse (4 * (M_sp : ℝ)) F_T := fun z r hr => by
      have hle : ((F_T.filter (fun w => rhoT w z ≤ r)).card : ℝ) ≤ (2 * d : ℕ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans hcard.le
      have hMle : ((2 * d : ℕ) : ℝ) ≤ 4 * (M_sp : ℝ) := by
        have : (2 * d : ℝ) ≤ (M_sp : ℝ) := by exact_mod_cast hM2d
        push_cast; linarith
      exact (hle.trans hMle).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) (by norm_num)))
    simpa only [hcard] using hSparseTor F_T hne hsp
  -- Direct bound:
  have hDir : direct ≤ C_ret * (m : ℝ) * (δ + b * β ^ (-(d : ℝ) / 2)) := by
    have hD0 := direct_term_bound d L K hd3 hCdec hPtwise A_nat T x
      (P_esc := 2 * Real.exp (-c_kp * β))
      (P_irreg := C_sp * (A_nat : ℝ) ^ d * p ^ (2 * d) + C_sp * Real.exp (-c_sp * (A_nat : ℝ) ^ ξ_sp))
      hβ hA_nash hL_ge hK100 hp0 hp1 hp_ub hp_lb hp_small hq0 hq1 hb hinj hT_eq hBallCard
      (fun i => (hEscBounds L K A_nat T (red L (x i)) hL2 hβ hA_kp hK2A hp0 hp_ub hq0.le hq1.le
        (Nat.zero_le _) le_rfl).1)
      (fun k i => (hSliceDual L K m (s := 1) T x k hKpos hp0 hp1' hq0.le hq1.le hp_nn hp_le hp_nn hA_flow
        le_rfl (le_trans hAnash hA_nash) hL_ge hinj hSparseTor hNearTor_of_sparse).1 i)
    have hCdec_le : C_dec ≤ C_ret := le_max_left _ _
    have hfac_nn : 0 ≤ (m : ℝ) * (δ + b * β ^ (-(d : ℝ) / 2)) :=
      mul_nonneg (Nat.cast_nonneg m) (add_nonneg hδ_nn (mul_nonneg hb (Real.rpow_nonneg (by linarith) _)))
    have hδ4_le : 2 * Real.exp (-c_kp * β) + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) +
        (C_sp * (A_nat : ℝ) ^ d * p ^ (2 * d) + C_sp * Real.exp (-c_sp * (A_nat : ℝ) ^ ξ_sp))) ≤ δ := by
      dsimp only [δ]
      have h1 : 0 ≤ (nE d L : ℝ) * (β / (K : ℝ)) := by positivity
      have h2 : 0 ≤ C_sp * (A_nat : ℝ) ^ d * p ^ (2 * d) := by positivity
      have h3 : 0 ≤ C_sp * Real.exp (-c_sp * (A_nat : ℝ) ^ ξ_sp) := mul_nonneg hCsp.le (Real.exp_pos _).le
      linarith
    have hD1 : direct ≤ C_dec * (m : ℝ) * (δ + b * β ^ (-(d : ℝ) / 2)) :=
      hD0.trans (mul_le_mul_of_nonneg_left (add_le_add hδ4_le le_rfl) (mul_nonneg (by linarith) (Nat.cast_nonneg m)))
    exact hD1.trans (by
      have : C_dec * (m : ℝ) * (δ + b * β ^ (-(d : ℝ) / 2)) = C_dec * ((m : ℝ) * (δ + b * β ^ (-(d : ℝ) / 2))) := by ring
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_right hCdec_le hfac_nn)
  -- Uniform measure on `U := {k : ℕ // k ∈ midWindow K}`:
  let U := {k : ℕ // k ∈ midWindow K}
  let _ : MeasurableSpace U := ⊤
  have hmid_card_ge := midWindow_card_ge hK100
  have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hU_card_pos : (0 : ℝ) < (Fintype.card U : ℝ) := by
    rw [Fintype.card_coe]; linarith
  have hU_card_nat_pos : 0 < Fintype.card U := by exact_mod_cast hU_card_pos
  let ν : Measure U := ((Fintype.card U : ENNReal)⁻¹) • Measure.count
  have _ : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hU_card_nat_pos.ne') (ENNReal.natCast_ne_top _)
  have hν_int : ∀ f : U → ℝ, (∫ u, f u ∂ν) = ((midWindow K).card : ℝ)⁻¹ * ∑ u : U, f u := by
    intro f
    have _ : MeasurableSingletonClass U := ⟨fun _ => trivial⟩
    rw [integral_fintype (Integrable.of_finite (f := f) (μ := ν))]
    have hpt : ∀ u : U, ν.real {u} = ((midWindow K).card : ℝ)⁻¹ := fun u => by
      simp only [ν, Measure.real, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, U, Fintype.card_coe]
    simp_rw [smul_eq_mul, hpt, ← Finset.mul_sum]
  have hU_ltK : ∀ u : U, u.1 < K := fun u => by
    have := (Finset.mem_Ico.mp u.2).2; omega
  -- Define `E_fn`, `F_fn : Bool → U → ℝ` for `TothReturnEnergyAbsorption`:
  let E_fn : Bool → U → ℝ := fun back u =>
    if back then
      ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBellFreeSlice d L K hd ω u.1 then
          dirForm d L (blockedSlice d L K hd T ω ⟨u.1, hU_ltK u⟩)
            (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hTne ω u.1)
        else 0
    else
      ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBellFreeSlice d L K hd ω u.1 then
          dirForm d L (blockedSlice d L K hd T ω ⟨u.1, hU_ltK u⟩)
            (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hTne ω u.1)
        else 0
  let F_fn : Bool → U → ℝ := fun back _ => if back then crossBwd else crossFwd
  -- Average energy bounds `avg (E_fn false) ≤ 3 * D / β` and `avg (E_fn true) ≤ 3 * D / β`:
  have havg_E : ∀ back : Bool, (∫ u, E_fn back u ∂ν) ≤ 3 * D_val / β := by
    intro back
    rw [hν_int]
    have hsum_eq : (∑ u : U, E_fn back u) =
        ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ∑ k ∈ midWindow K,
            if h : k < K ∧ isBellFreeSlice d L K hd ω k then
              dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
                (if back then Y_fwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k
                 else Y_bwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k)
            else 0 := by
      have hLHS : (∑ u : U, E_fn back u) =
          ∑ u : U, ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            if isBellFreeSlice d L K hd ω u.1 then
              dirForm d L (blockedSlice d L K hd T ω ⟨u.1, hU_ltK u⟩)
                (if back then Y_fwd d L K hd hp0 hp1' hq0 hq1 T hTne ω u.1
                 else Y_bwd d L K hd hp0 hp1' hq0 hq1 T hTne ω u.1)
            else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        cases back <;> rfl
      rw [hLHS, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (midWindow K)]
      refine Finset.sum_congr rfl fun u _ => congr_arg _ ?_
      have hu : u.1 < K := hU_ltK u
      by_cases hbf : isBellFreeSlice d L K hd ω u.1
      · simp only [eq_true hu, eq_true hbf, and_self, dite_true, ite_true]
      · simp only [eq_false hbf, and_false, dite_false, ite_false]
    rw [hsum_eq, Finset.mul_sum]
    calc (∑ ω : Cfg d L K, ((midWindow K).card : ℝ)⁻¹ * (cfgMass d L K pE q ω *
            ∑ k ∈ midWindow K,
              if h : k < K ∧ isBellFreeSlice d L K hd ω k then
                dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
                  (if back then Y_fwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k
                   else Y_bwd d L K hd hp0 hp1' hq0 hq1 T hTne ω k)
              else 0))
        ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω * (3 * dissipT d L K hd pE q T ω (g ω) / β) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (hcfg_nn ω)
          cases back
          · simpa only [Bool.false_eq_true, ↓reduceIte] using
              avg_dirForm_Y_bwd_le d L K hd hL2 hK100 (by linarith) hp0 hp1 hp_small hp_lb hq0 hq1 T hTne ω
          · simpa only [↓reduceIte] using
              avg_dirForm_Y_fwd_le d L K hd hL2 hK100 (by linarith) hp0 hp1 hp_small hp_lb hq0 hq1 T hTne ω
      _ = 3 * D_val / β := by
          dsimp only [D_val]; rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => by ring
  -- Pointwise cross-term bounds `F_fn back u ≤ C_ret * m * δ + √(J_ub * E_fn back u) + C_ret * m * L^(-d/2) * √N_val`:
  have hF_bd : ∀ (back : Bool) (u : U),
      0 ≤ E_fn back u ∧
      F_fn back u ≤ C_ret * (m : ℝ) * δ + Real.sqrt (J_ub * E_fn back u) +
        C_ret * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_val := by
    intro back u
    set k : Fin K := ⟨u.1, hU_ltK u⟩
    set mk := u.1 * nE d L
    have hmk_le : mk ≤ nS d L K := by
      unfold nS; exact Nat.mul_le_mul_right _ (le_of_lt (hU_ltK u))
    have hE_nn : 0 ≤ E_fn back u := by
      cases back <;> dsimp only [E_fn] <;>
        exact Finset.sum_nonneg fun ω _ => mul_nonneg (hcfg_nn ω) (by
          split_ifs; exact dirForm_nonneg d L _ _; exact le_rfl)
    refine ⟨hE_nn, ?_⟩
    -- Define `v_src` and `Y_dir` according to `back`:
    let v_src : Cfg d L K → Fin m → Tor d L → ℝ := fun ω i =>
      if back then
        killedBwd d L K hd pE T ω (ballT d L (red L (x i)) (A_nat : ℝ)) mk (nS d L K) (deltaT d L (red L (x i)))
      else
        killedFwd d L K hd pE T ω (ballT d L (red L (x i)) (A_nat : ℝ)) 0 mk (deltaT d L (red L (x i)))
    let Y_dir : Cfg d L K → Tor d L → ℝ := fun ω =>
      if back then Y_fwd d L K hd hp0 hp1' hq0 hq1 T hTne ω u.1
      else Y_bwd d L K hd hp0 hp1' hq0 hq1 T hTne ω u.1
    have hg_Icc : ∀ ω z, 0 ≤ g ω z ∧ g ω z ≤ 1 := fun ω z =>
      (fExp_spec d L K hd hp0 hp1' hq0 hq1 T hTne ω).2.2.2.2.1 z
    have hY_Icc : ∀ ω z, 0 ≤ Y_dir ω z ∧ Y_dir ω z ≤ 1 := fun ω z => by
      cases back
      · exact matRange_transpose_mulVec_mem_Icc d L K hd hp0 hp1' T ω hmk_le le_rfl (hg_Icc ω) z
      · exact matRange_mulVec_mem_Icc d L K hd hp0 hp1' T ω (Nat.zero_le _) hmk_le (hg_Icc ω) z
    have hv_nn : ∀ ω i z, 0 ≤ v_src ω i z := fun ω i z => by
      cases back
      · exact killedFwd_nonneg d L K hd hp0 hp1' T ω _ (Nat.zero_le _) hmk_le
          (fun w => by unfold deltaT; split_ifs <;> norm_num) z
      · exact killedBwd_nonneg d L K hd hp0 hp1' T ω _ hmk_le le_rfl
          (fun w => by unfold deltaT; split_ifs <;> norm_num) z
    have hv_sum : ∀ ω i, (∑ z : Tor d L, v_src ω i z) ≤ 1 := fun ω i => by
      have h1 : (∑ w : Tor d L, deltaT d L (red L (x i)) w) = 1 := by unfold deltaT; simp
      cases back
      · exact (killedFwd_sum_le d L K hd hp0 hp1' T ω _ (Nat.zero_le _) hmk_le
          (fun w => by unfold deltaT; split_ifs <;> norm_num)).trans h1.le
      · exact (killedBwd_sum_le d L K hd hp0 hp1' T ω _ hmk_le le_rfl
          (fun w => by unfold deltaT; split_ifs <;> norm_num)).trans h1.le
    have hv_B : ∀ ω i z, z ∈ blockedSlice d L K hd T ω k → v_src ω i z = 0 := fun ω i z hz => by
      have hxiT : red L (x i) ∈ T := hT_eq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hxiB : red L (x i) ∉ blockedAt d L K hd T ω 0 :=
        Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd T ω) hxiT
      cases back
      · exact killedFwd_zero_on_blocked d L K hd hL2 pE T ω _ (Nat.zero_le _) hmk_le
          (fun w hw => by unfold deltaT; split_ifs with h; exact absurd (h ▸ hw) hxiB; rfl) z hz
      · exact killedBwd_zero_on_blocked d L K hd hL2 pE T ω _ hmk_le le_rfl
          (fun w hw => by
            have hw0 : w ∈ blockedAt d L K hd T ω 0 := (blockedAt_last_eq_zero d L K hd hL2 T ω) ▸ hw
            unfold deltaT; split_ifs with h; exact absurd (h ▸ hw0) hxiB; rfl) z hz
    have hv_out : ∀ ω i z, (A_nat : ℝ) < rhoT z (red L (x i)) → v_src ω i z = 0 := fun ω i z hz => by
      have hnotS : z ∉ ballT d L (red L (x i)) (A_nat : ℝ) := fun hm =>
        (not_le.mpr hz) (Finset.mem_filter.mp hm).2
      cases back
      · exact killedFwd_support d L K hd pE T ω _ (Nat.zero_le _) hmk_le _ hnotS
      · exact killedBwd_support d L K hd pE T ω _ hmk_le le_rfl _ hnotS
    -- Invoke `hSliceDual`!
    have hA_ge1 : 1 ≤ (A_nat : ℝ) := le_trans hAnash hA_nash
    have hE_eq_k : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFreeSlice d L K hd ω u.1 then dirForm d L (blockedSlice d L K hd T ω k) (Y_dir ω) else 0) =
        E_fn back u := by
      cases back <;> rfl
    have hEsc_k : ∀ i : Fin m,
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (1 - ∑ z : Tor d L, v_src ω i z)) ≤
          2 * Real.exp (-c_kp * β) := fun i => by
      cases back
      · exact (hEscBounds L K A_nat T (red L (x i)) hL2 hβ hA_kp hK2A hp0 hp_ub hq0.le hq1.le
          (Nat.zero_le _) hmk_le).1
      · exact (hEscBounds L K A_nat T (red L (x i)) hL2 hβ hA_kp hK2A hp0 hp_ub hq0.le hq1.le
          hmk_le le_rfl).2
    set P_irreg : ℝ := C_sp * (A_nat : ℝ) ^ d * p ^ (2 * d) + C_sp * Real.exp (-c_sp * (A_nat : ℝ) ^ ξ_sp)
    have hPirreg_nn : 0 ≤ P_irreg := add_nonneg (by positivity) (mul_nonneg hCsp.le (Real.exp_pos _).le)
    have hnE_nn : 0 ≤ (nE d L : ℝ) * (β / (K : ℝ)) := by positivity
    rcases hCase with ⟨hsep, hJ_sep⟩ | ⟨hsp, hJ_sp⟩ | ⟨hK300, hJ_sq_ub⟩
    · have hv_pt1 : ∀ ω i z, isBellFreeSlice d L K hd ω u.1 →
          v_src ω i z ≤ C_dec * (1 : ℝ) ^ (-(d : ℝ)) := fun ω i z _ => by
        rw [Real.one_rpow, mul_one]
        exact ((Finset.single_le_sum (fun w _ => hv_nn ω i w) (Finset.mem_univ z)).trans (hv_sum ω i)).trans hCdec
      obtain ⟨J_tot, _, hDual_k, hJ_sep_k, _, _⟩ :=
        (hSliceDual L K m (s := 1) T x k hKpos hp0 hp1' hq0.le hq1.le hp_nn hp_le hp_nn hA_flow
          le_rfl hA_ge1 hL_ge hinj hSparseTor hNearTor_of_sparse).2
          v_src (fun ω => isBellFreeSlice d L K hd ω u.1) hv_nn hv_sum hv_pt1 hv_B hv_out Y_dir hY_Icc
      rw [hE_eq_k] at hDual_k
      exact master_cross_combine d hd hL2 hLpos hβ hp0 hp1' hp_ub hq0 hq1
        hCret (le_max_right _ _) ((hJ_sep_k hsep).trans hJ_sep) hE_nn hδ_nn A_nat T hTne x hinj hT_eq k back
        (P_extra := P_irreg) (by dsimp only [δ, P_irreg]; linarith) rfl (by cases back <;> rfl) hDual_k hEsc_k
    · have hv_pt1 : ∀ ω i z, isBellFreeSlice d L K hd ω u.1 →
          v_src ω i z ≤ C_dec * (1 : ℝ) ^ (-(d : ℝ)) := fun ω i z _ => by
        rw [Real.one_rpow, mul_one]
        exact ((Finset.single_le_sum (fun w _ => hv_nn ω i w) (Finset.mem_univ z)).trans (hv_sum ω i)).trans hCdec
      obtain ⟨J_tot, _, hDual_k, _, hJ_sp_k, _⟩ :=
        (hSliceDual L K m (s := 1) T x k hKpos hp0 hp1' hq0.le hq1.le hp_nn hp_le hp_nn hA_flow
          le_rfl hA_ge1 hL_ge hinj hSparseTor hNearTor_of_sparse).2
          v_src (fun ω => isBellFreeSlice d L K hd ω u.1) hv_nn hv_sum hv_pt1 hv_B hv_out Y_dir hY_Icc
      rw [hE_eq_k] at hDual_k
      exact master_cross_combine d hd hL2 hLpos hβ hp0 hp1' hp_ub hq0 hq1
        hCret (le_max_right _ _) ((hJ_sp_k hsp).trans hJ_sp) hE_nn hδ_nn A_nat T hTne x hinj hT_eq k back
        (P_extra := P_irreg) (by dsimp only [δ, P_irreg]; linarith) rfl (by cases back <;> rfl) hDual_k hEsc_k
    · -- Branch 3 (Eq. (18)): `s = √β` via 4-interval good-time truncation!
      have hs1 : 1 ≤ Real.sqrt β := Real.le_sqrt_of_sq_le (by linarith only [hβ])
      have hsA : Real.sqrt β ≤ (A_nat : ℝ) := by
        have hsq : Real.sqrt β ≤ β :=
          Real.sqrt_le_iff.mpr ⟨by linarith only [hβ], by nlinarith only [hβ]⟩
        have hCA1 : β ≤ C_kp * β := le_mul_of_one_le_left (by linarith only [hβ]) hCkp
        linarith only [hsq, hCA1, hA_kp]
      let isGood : Fin m → Cfg d L K → ℕ → Prop := fun i ω s_idx =>
        ∃ hs : s_idx < K, isBellFreeSlice d L K hd ω s_idx ∧
          ∀ z : Lat d, rho z (x i) ≤ 11 * (A_nat : ℝ) →
            ((liftBlocked d L (x i) (blockedSlice d L K hd T ω ⟨s_idx, hs⟩)).filter
              (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
      have hMid_v : ∀ ω i z, isBellFreeSlice d L K hd ω k.val →
          ((K / 16 : ℕ) ≤ ((Finset.Ico 0 (K / 8)).filter (isGood i ω)).card ∧
           (K / 16 : ℕ) ≤ ((Finset.Ico (K / 8) (K / 4)).filter (isGood i ω)).card ∧
           (K / 16 : ℕ) ≤ ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter (isGood i ω)).card ∧
           (K / 16 : ℕ) ≤ ((Finset.Ico (7 * K / 8) K).filter (isGood i ω)).card) →
          v_src ω i z ≤ C_dec * β ^ (-(d : ℝ) / 2) := fun ω i z hbf hg => by
        by_cases hzS : z ∈ ballT d L (red L (x i)) (A_nat : ℝ)
        · by_cases hzB : z ∈ blockedSlice d L K hd T ω k
          · rw [hv_B ω i z hzB]
            exact mul_nonneg (by linarith only [hCdec]) (Real.rpow_nonneg (by linarith only [hβ]) _)
          · have hxiS : red L (x i) ∈ ballT d L (red L (x i)) (A_nat : ℝ) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [rhoT_self]; exact Nat.cast_nonneg _⟩
            have hxiT : red L (x i) ∈ T := hT_eq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
            have hxiB : red L (x i) ∉ blockedAt d L K hd T ω 0 :=
              Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd T ω) hxiT
            have hu_ico := Finset.mem_Ico.mp u.2
            have hmid := hMidPtwise L K T ω (x i) (A_nat : ℝ) hβ hA_nash hL_ge hK300
              hp0 hp1 hp_small hp_lb hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 k hu_ico.1 hu_ico.2 hbf
              (red L (x i)) z hxiS hzS hxiB hzB
            cases back
            · exact hmid.1
            · exact hmid.2
        · have hgt : (A_nat : ℝ) < rhoT z (red L (x i)) :=
            lt_of_not_ge fun h => hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hv_out ω i z hgt]
          exact mul_nonneg (by linarith only [hCdec]) (Real.rpow_nonneg (by linarith only [hβ]) _)
      have hbad_slice : ∀ (i : Fin m) (s_idx : ℕ), s_idx < K →
          (∑ ω : Cfg d L K, if ¬ isGood i ω s_idx then cfgMass d L K pE q ω else 0) ≤
            (nE d L : ℝ) * (β / (K : ℝ)) + P_irreg := fun i s_idx hs_lt => by
        have hbf_bd := (prob_not_bellFreeSlice_le d L K hd hp0 hp1' hq0.le hq1.le ⟨s_idx, hs_lt⟩).trans
          (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _))
        have hir_bd := (hSliceDual L K m (s := 1) T x ⟨s_idx, hs_lt⟩ hKpos hp0 hp1' hq0.le hq1.le
          hp_nn hp_le hp_nn hA_flow le_rfl hA_ge1 hL_ge hinj hSparseTor hNearTor_of_sparse).1 i
        have hunion : (∑ ω : Cfg d L K, if ¬ isGood i ω s_idx then cfgMass d L K pE q ω else 0) ≤
            (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω s_idx then cfgMass d L K pE q ω else 0) +
            (∑ ω : Cfg d L K, if ¬ (∀ z : Lat d, rho z (x i) ≤ 11 * (A_nat : ℝ) →
                ((liftBlocked d L (x i) (blockedSlice d L K hd T ω ⟨s_idx, hs_lt⟩)).filter
                  (fun w => rho w z ≤ (M_nash : ℝ))).card < 2 * d)
              then cfgMass d L K pE q ω else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases h1 : isBellFreeSlice d L K hd ω s_idx
          · by_cases h2 : ∀ z : Lat d, rho z (x i) ≤ 11 * (A_nat : ℝ) →
                ((liftBlocked d L (x i) (blockedSlice d L K hd T ω ⟨s_idx, hs_lt⟩)).filter
                  (fun w => rho w z ≤ (M_nash : ℝ))).card < 2 * d
            · have hg : isGood i ω s_idx := ⟨hs_lt, h1, h2⟩
              simp only [eq_true hg, eq_true h1, eq_true h2, not_true_eq_false, ite_false, zero_add]
              exact le_rfl
            · simp only [eq_true h1, eq_false h2, not_true_eq_false, not_false_eq_true, ite_false, ite_true, zero_add]
              split_ifs <;> linarith only [hcfg_nn ω]
          · simp only [eq_false h1, not_false_eq_true, ite_true]
            split_ifs <;> linarith only [hcfg_nn ω]
        exact hunion.trans (add_le_add hbf_bd hir_bd)
      obtain ⟨J_tot, hJ_sq_k, hDual_full⟩ :=
        sqrt_branch_dual_bound d L K hd hK300 hβ hp0 hp1' hq0.le hq1.le hCdec hPirreg_nn
          A_nat T x k isGood v_src Y_dir hv_nn hv_sum hv_B hv_out hY_Icc
          (by convert hMid_v) (by convert hbad_slice)
          (fun v_tr h1 h2 h3 h4 h5 => by
            obtain ⟨J_t, _, hD, _, _, hJ⟩ :=
              (hSliceDual L K m (s := Real.sqrt β) T x k hKpos hp0 hp1' hq0.le hq1.le hp_nn hp_le hp_nn
                hA_flow hs1 hsA hL_ge hinj hSparseTor hNearTor_of_sparse).2
                v_tr (fun ω => isBellFreeSlice d L K hd ω k.val) h1 h2 h3 h4 h5 Y_dir hY_Icc
            rw [hE_eq_k] at hD
            exact ⟨J_t, hJ, hD⟩)
      exact master_cross_combine d hd hL2 hLpos hβ hp0 hp1' hp_ub hq0 hq1
        hCret (le_max_right _ _) (hJ_sq_k.trans hJ_sq_ub) hE_nn hδ_nn A_nat T hTne x hinj hT_eq k back
        (P_extra := P_irreg + 16 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg))
        (by dsimp only [δ, P_irreg]; linarith only [hnE_nn, hPirreg_nn]) rfl (by cases back <;> rfl) hDual_full hEsc_k
  -- Invoke `TothReturnEnergyAbsorption`!
  have hF_avg_false : (∫ u, F_fn false u ∂ν) = crossFwd := by
    simp [F_fn, integral_const, Measure.real, measure_univ]
  have hF_avg_true : (∫ u, F_fn true u ∂ν) = crossBwd := by
    simp [F_fn, integral_const, Measure.real, measure_univ]
  have hEq_master : (m : ℝ) * r_val = direct + (∫ u, F_fn false u ∂ν) + (∫ u, F_fn true u ∂ν) - D_val := by
    rw [hF_avg_false, hF_avg_true]
    simpa only [hTcard] using hDecomp.1
  have hAbs := hAbsorb d hd3 β (L : ℝ) q (m : ℝ) b δ r_val D_val J_ub N_val direct
    (by linarith) hLpos hq0 hq1.le (by exact_mod_cast hm) hb hδ_nn hD_nn hJ_ub hN_nn hqN_le_D
    U ν E_fn F_fn
    (fun back => ⟨Integrable.of_finite, Integrable.of_finite, havg_E back, hF_bd back⟩)
    hDir hEq_master
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_nn : 0 ≤ r_val := returnRate_nonneg d L K hd hp0 hp1' hq0.le hq1.le T
  have hDm_nn : 0 ≤ D_val / (2 * (m : ℝ)) := by positivity
  refine ⟨by linarith only [hAbs, hDm_nn], fun _ _ _ _ _ => ?_⟩
  have hD_div : D_val / (2 * (m : ℝ)) ≤
      K_ret * (δ + b * β ^ (-(d : ℝ) / 2) + J_ub / ((m : ℝ) * β) + (m : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q) := by
    linarith only [hAbs, hr_nn]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mp hD_div |>.trans_eq (by ring)

end DiscreteReturnMaster

end TothCapstone

end
