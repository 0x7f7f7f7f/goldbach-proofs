import Mathlib
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscreteMultiLap

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset Matrix

section DiscreteTwoSidedDelayed

/-! ## Section 1: Energy Lower Bound, `v = (Uᵀ)^n' f`, and Matrix-Sum Helpers -/

lemma q_mul_ipT_le_dissipT {d L K : ℕ} [NeZero L] (hd : 0 < d) (hL : 2 ≤ L)
    {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (_hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (Tor d L)) (ω : Cfg d L K) (v : Tor d L → ℝ) :
    q * ipT d L v v ≤ dissipT d L K hd pE q T ω v := by
  set Kmat := cycleMat d L K hd pE T ω
  set w := Kmat.transpose.mulVec v
  have hdrop : ipT d L w w ≤ ipT d L v v :=
    matRange_transpose_ip_le d L K hd hL hp0 hp1 T ω (Nat.zero_le _) le_rfl v
  have hcs : ipT d L v w ≤ (1 / 2 : ℝ) * (ipT d L v v + ipT d L w w) := by
    have hnn : 0 ≤ ∑ z : Tor d L, (v z - w z) ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
    have hexp : (∑ z : Tor d L, (v z - w z) ^ 2) =
        ipT d L v v - 2 * ipT d L v w + ipT d L w w := by
      unfold ipT
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    linarith
  have hvw : ipT d L v w ≤ ipT d L v v := by linarith
  have hdt := dissipT_eq_ipT_sub_transpose hd pE q T ω v
  have hU_eq : (Umat d L K hd pE q T ω).transpose.mulVec v = (1 - q) • w := by
    unfold Umat; simp only [Matrix.transpose_smul, Matrix.smul_mulVec, w, Kmat]
  have hsub : ipT d L v (v - (Umat d L K hd pE q T ω).transpose.mulVec v) =
      ipT d L v v - (1 - q) * ipT d L v w := by
    rw [hU_eq]; unfold ipT
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
  rw [hdt, hsub]
  nlinarith

lemma Umat_transpose_pow_fExp_mem_Icc {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty) (ω : Cfg d L K) (m : ℕ) (z : Tor d L) :
    0 ≤ (((Umat d L K hd pE q T ω).transpose ^ m).mulVec
      (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) z ∧
    (((Umat d L K hd pE q T ω).transpose ^ m).mulVec
      (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) z ≤ 1 := by
  have hf := (fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω).1
  induction m generalizing z with
  | zero => simpa using hf z
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hU_nn : ∀ u : Tor d L, 0 ≤ (Umat d L K hd pE q T ω).transpose z u := fun u => by
      simp only [Matrix.transpose_apply, Umat, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by linarith) (matRange_nonneg d L K hd hp0 hp1 T ω (Nat.zero_le _) le_rfl u z)
    constructor
    · exact Finset.sum_nonneg fun u _ => mul_nonneg (hU_nn u) (ih u).1
    · calc ∑ u : Tor d L, (Umat d L K hd pE q T ω).transpose z u *
              (((Umat d L K hd pE q T ω).transpose ^ m).mulVec
                (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) u
          ≤ ∑ u : Tor d L, (Umat d L K hd pE q T ω).transpose z u * 1 :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ih u).2 (hU_nn u)
        _ = (1 - q) * ∑ u : Tor d L, matRange d L K hd pE T ω 0 (nS d L K) u z := by
            simp only [mul_one, Matrix.transpose_apply, Umat, cycleMat, Matrix.smul_apply,
              smul_eq_mul, ← Finset.mul_sum]
        _ = 1 - q := by rw [matRange_col_sum d L K hd pE T ω (Nat.zero_le _) le_rfl z, mul_one]
        _ ≤ 1 := by linarith

lemma dissipT_v_le_ipT_bwd {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty) (ω : Cfg d L K) (n' : ℕ) :
    let U := Umat d L K hd pE q T ω
    let v := (U.transpose ^ n').mulVec (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω)
    dissipT d L K hd pE q T ω v ≤ ipT d L ((U.transpose ^ n').mulVec (etaT d L T)) v := by
  intro U v
  have hf := fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω
  dsimp only at hf
  have hU_nn : ∀ i j, 0 ≤ U.transpose i j := fun i j => by
    simp only [U, Matrix.transpose_apply, Umat, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by linarith) (matRange_nonneg d L K hd hp0 hp1 T ω (Nat.zero_le _) le_rfl j i)
  have hpow_nn := mat_pow_nonneg U.transpose hU_nn n'
  have hv_nn : ∀ z, 0 ≤ v z := fun z =>
    (Umat_transpose_pow_fExp_mem_Icc hd hp0 hp1 hq0 hq1 T hT ω n' z).1
  have hdiff_eq : v - U.transpose.mulVec v =
      (U.transpose ^ n').mulVec (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω -
        U.transpose.mulVec (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) := by
    dsimp only [v]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ', ← pow_succ]
  have hf_sub_le : ∀ z : Tor d L,
      (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω -
        U.transpose.mulVec (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) z ≤ etaT d L T z := fun z => by
    simp only [Pi.sub_apply, etaT]
    by_cases hz : z ∈ T
    · simp only [eq_true hz, ite_true]
      rw [hf.2.1 z hz]
      have hnn : 0 ≤ (U.transpose.mulVec (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) z :=
        Finset.sum_nonneg fun u _ => mul_nonneg (hU_nn z u) (hf.1 u).1
      linarith
    · simp only [eq_false hz, ite_false]
      rw [hf.2.2.1 z hz, sub_self]
  rw [dissipT_eq_ipT_sub_transpose hd pE q T ω v, hdiff_eq]
  have hsym : ipT d L v ((U.transpose ^ n').mulVec (etaT d L T)) =
      ipT d L ((U.transpose ^ n').mulVec (etaT d L T)) v :=
    Finset.sum_congr rfl fun z _ => mul_comm _ _
  rw [← hsym]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hv_nn z)
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hf_sub_le u) (hpow_nn z u)

lemma ipT_fwd_eq_ipT_v {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty) (ω : Cfg d L K) (n' : ℕ) :
    let U := Umat d L K hd pE q T ω
    let v := (U.transpose ^ n').mulVec (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω)
    ipT d L ((U ^ (2 * n')).mulVec (etaT d L T)) (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω) =
      ipT d L ((U ^ n').mulVec (etaT d L T)) v := by
  intro U v
  rw [two_mul, pow_add, ← Matrix.mulVec_mulVec, ipT_mulVec_adj, Matrix.transpose_pow]

private lemma ipT_mulVec_etaT_eq_sum {d L mT : ℕ} [NeZero L]
    (M : Matrix (Tor d L) (Tor d L) ℝ) (x : Fin mT → Lat d) (T : Finset (Tor d L))
    (heta : etaT d L T = fun z => ∑ i : Fin mT, deltaT d L (red L (x i)) z)
    (u : Tor d L → ℝ) :
    ipT d L (M.mulVec (etaT d L T)) u =
      ∑ i : Fin mT, ipT d L (M.mulVec (deltaT d L (red L (x i)))) u := by
  rw [heta]; unfold ipT
  have hmv : ∀ z : Tor d L,
      M.mulVec (fun w => ∑ i : Fin mT, deltaT d L (red L (x i)) w) z =
        ∑ i : Fin mT, M.mulVec (deltaT d L (red L (x i))) z := fun z => by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_comm
  simp_rw [hmv, Finset.sum_mul]; exact Finset.sum_comm

private lemma sum_mulVec_eq_sum_of_col_sum {d L : ℕ} [NeZero L]
    (M : Matrix (Tor d L) (Tor d L) ℝ) (hcol : ∀ w, ∑ z : Tor d L, M z w = 1) (u : Tor d L → ℝ) :
    (∑ z : Tor d L, M.mulVec u z) = ∑ w : Tor d L, u w := by
  simp_rw [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hcol, one_mul]

/-! ## Section 2: Pointwise Split and Per-Slice Two-Sided Delayed Return Bound -/

private lemma two_sided_delayed_split_pt {d L K mT : ℕ} [NeZero L] (hd : 0 < d)
    {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (x : Fin mT → Lat d)
    (heta : etaT d L T = fun z => ∑ i : Fin mT, deltaT d L (red L (x i)) z)
    (r A_n : ℕ) (k : Fin K) (back : Bool) (ω : Cfg d L K) (v : Tor d L → ℝ)
    (hv_Icc : ∀ z, 0 ≤ v z ∧ v z ≤ 1) :
    let n' : ℕ := 2 * r + 1
    let mk : ℕ := k.val * nE d L
    let Y_dir : Tor d L → ℝ :=
      if back then (matRange d L K hd pE T ω 0 mk).mulVec v
      else (matRange d L K hd pE T ω mk (nS d L K)).transpose.mulVec v
    let v_src : Fin mT → Tor d L → ℝ := fun i =>
      if back then
        killedBwd d L K hd pE T ω (ballT d L (red L (x i)) (A_n : ℝ)) mk (nS d L K)
          ((killedBwd d L K hd pE T ω (ballT d L (red L (x i)) (A_n : ℝ)) 0 (nS d L K))^[2 * r]
            (deltaT d L (red L (x i))))
      else
        killedFwd d L K hd pE T ω (ballT d L (red L (x i)) (A_n : ℝ)) 0 mk
          ((killedFwd d L K hd pE T ω (ballT d L (red L (x i)) (A_n : ℝ)) 0 (nS d L K))^[2 * r]
            (deltaT d L (red L (x i))))
    (if back then
      ipT d L (((Umat d L K hd pE q T ω).transpose ^ n').mulVec (etaT d L T)) v
    else
      ipT d L (((Umat d L K hd pE q T ω) ^ n').mulVec (etaT d L T)) v) ≤
    (∑ i : Fin mT, ipT d L (v_src i) Y_dir) + ∑ i : Fin mT, (1 - ∑ z : Tor d L, v_src i z) := by
  intro n' mk Y_dir v_src
  have hmk_le : mk ≤ nS d L K := Nat.mul_le_mul_right _ k.isLt.le
  have h1q : (1 - q) ^ n' ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hY_Icc : ∀ z, 0 ≤ Y_dir z ∧ Y_dir z ≤ 1 := fun z => by
    dsimp only [Y_dir]; cases back
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · exact Finset.sum_nonneg fun w _ =>
          mul_nonneg (matRange_nonneg d L K hd hp0 hp1' T ω hmk_le le_rfl w z) (hv_Icc w).1
      · calc ∑ w : Tor d L, matRange d L K hd pE T ω mk (nS d L K) w z * v w
            ≤ ∑ w : Tor d L, matRange d L K hd pE T ω mk (nS d L K) w z * 1 :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hv_Icc w).2
                (matRange_nonneg d L K hd hp0 hp1' T ω hmk_le le_rfl w z)
          _ = 1 := by simp [matRange_col_sum d L K hd pE T ω hmk_le le_rfl z]
    · simp only [↓reduceIte]
      constructor
      · exact Finset.sum_nonneg fun w _ =>
          mul_nonneg (matRange_nonneg d L K hd hp0 hp1' T ω (Nat.zero_le _) hmk_le z w) (hv_Icc w).1
      · calc ∑ w : Tor d L, matRange d L K hd pE T ω 0 mk z w * v w
            ≤ ∑ w : Tor d L, matRange d L K hd pE T ω 0 mk z w * 1 :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hv_Icc w).2
                (matRange_nonneg d L K hd hp0 hp1' T ω (Nat.zero_le _) hmk_le z w)
          _ = 1 := by simp [matRange_row_sum d L K hd pE T ω (Nat.zero_le _) hmk_le z]
  cases back
  · simp only [Bool.false_eq_true, ↓reduceIte]
    set M := matRange d L K hd pE T ω 0 mk * cycleMat d L K hd pE T ω ^ (2 * r)
    have hUpow : Umat d L K hd pE q T ω ^ n' =
        ((1 - q) ^ n') • (matRange d L K hd pE T ω mk (nS d L K) * M) := by
      have h1 : Umat d L K hd pE q T ω ^ n' = ((1 - q) ^ n') • (cycleMat d L K hd pE T ω ^ n') := by
        show ((1 - q) • cycleMat d L K hd pE T ω) ^ n' = _; rw [smul_pow]
      have hK_eq : cycleMat d L K hd pE T ω =
          matRange d L K hd pE T ω mk (nS d L K) * matRange d L K hd pE T ω 0 mk :=
        (matRange_mul d L K hd pE T ω (Nat.zero_le _) hmk_le le_rfl).symm
      have hpow_mat : cycleMat d L K hd pE T ω ^ n' =
          matRange d L K hd pE T ω mk (nS d L K) * M := by
        calc cycleMat d L K hd pE T ω ^ n'
            = cycleMat d L K hd pE T ω * cycleMat d L K hd pE T ω ^ (2 * r) := pow_succ' _ _
          _ = (matRange d L K hd pE T ω mk (nS d L K) * matRange d L K hd pE T ω 0 mk) *
                cycleMat d L K hd pE T ω ^ (2 * r) := by rw [hK_eq]
          _ = matRange d L K hd pE T ω mk (nS d L K) * M := Matrix.mul_assoc _ _ _
      rw [h1, hpow_mat]
    have hstep1 : ipT d L (((Umat d L K hd pE q T ω) ^ n').mulVec (etaT d L T)) v ≤
        ipT d L (M.mulVec (etaT d L T)) Y_dir := by
      rw [hUpow, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      have hsc : ipT d L (((1 - q) ^ n') • (matRange d L K hd pE T ω mk (nS d L K)).mulVec (M.mulVec (etaT d L T))) v =
          (1 - q) ^ n' * ipT d L (M.mulVec (etaT d L T)) Y_dir := by
        rw [show ipT d L (((1 - q) ^ n') • (matRange d L K hd pE T ω mk (nS d L K)).mulVec (M.mulVec (etaT d L T))) v =
            (1 - q) ^ n' * ipT d L ((matRange d L K hd pE T ω mk (nS d L K)).mulVec (M.mulVec (etaT d L T))) v by
          unfold ipT; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring]
        rw [ipT_mulVec_adj]; rfl
      have hnn : 0 ≤ ipT d L (M.mulVec (etaT d L T)) Y_dir :=
        Finset.sum_nonneg fun z _ => mul_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg
          (Finset.sum_nonneg fun u _ => mul_nonneg
            (matRange_nonneg d L K hd hp0 hp1' T ω (Nat.zero_le _) hmk_le z u)
            (cycleMat_pow_nonneg hd hp0 hp1' T ω (2 * r) u w))
          (by unfold etaT; split_ifs <;> norm_num)) (hY_Icc z).1
      rw [hsc]; nlinarith
    rw [← Finset.sum_add_distrib]
    refine hstep1.trans ((ipT_mulVec_etaT_eq_sum M x T heta Y_dir).le.trans (Finset.sum_le_sum fun i _ => ?_))
    set full := M.mulVec (deltaT d L (red L (x i)))
    have hle_full : ∀ z, v_src i z ≤ full z := fun z => by
      dsimp only [v_src, full, M]; rw [← Matrix.mulVec_mulVec]
      refine (killedFwd_le_matRange d L K hd hp0 hp1' T ω _ (Nat.zero_le _) hmk_le
        (killedFwd_multilap_nonneg hd hp0 hp1' T ω _ (2 * r) (red L (x i))) z).trans ?_
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (killedFwd_multilap_le_cycleMat_pow hd hp0 hp1' T ω _ (2 * r) (red L (x i)) w)
        (matRange_nonneg d L K hd hp0 hp1' T ω (Nat.zero_le _) hmk_le z w)
    have hfull_sum : (∑ z : Tor d L, full z) = 1 := by
      dsimp only [full, M]; rw [← Matrix.mulVec_mulVec,
        sum_mulVec_eq_sum_of_col_sum _ (matRange_col_sum d L K hd pE T ω (Nat.zero_le _) hmk_le),
        sum_mulVec_eq_sum_of_col_sum _ (cycleMat_pow_col_sum hd pE T ω (2 * r))]
      simp [deltaT]
    calc ipT d L full Y_dir
        = ipT d L (v_src i) Y_dir + ∑ z : Tor d L, (full z - v_src i z) * Y_dir z := by
          unfold ipT; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ipT d L (v_src i) Y_dir + ∑ z : Tor d L, (full z - v_src i z) * 1 := by
          exact add_le_add le_rfl (Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hY_Icc z).2 (sub_nonneg.mpr (hle_full z)))
      _ = ipT d L (v_src i) Y_dir + (1 - ∑ z : Tor d L, v_src i z) := by
          simp only [mul_one, Finset.sum_sub_distrib, hfull_sum]
  · simp only [↓reduceIte]
    set M := (matRange d L K hd pE T ω mk (nS d L K)).transpose * (cycleMat d L K hd pE T ω ^ (2 * r)).transpose
    have hUpow : (Umat d L K hd pE q T ω).transpose ^ n' =
        ((1 - q) ^ n') • ((matRange d L K hd pE T ω 0 mk).transpose * M) := by
      have h1 : (Umat d L K hd pE q T ω).transpose ^ n' =
          ((1 - q) ^ n') • ((cycleMat d L K hd pE T ω).transpose ^ n') := by
        show ((1 - q) • (cycleMat d L K hd pE T ω).transpose) ^ n' = _; rw [smul_pow]
      have hK_eq : cycleMat d L K hd pE T ω =
          matRange d L K hd pE T ω mk (nS d L K) * matRange d L K hd pE T ω 0 mk :=
        (matRange_mul d L K hd pE T ω (Nat.zero_le _) hmk_le le_rfl).symm
      have hpow_mat : (cycleMat d L K hd pE T ω).transpose ^ n' =
          (matRange d L K hd pE T ω 0 mk).transpose * M := by
        calc (cycleMat d L K hd pE T ω).transpose ^ n'
            = (cycleMat d L K hd pE T ω).transpose * (cycleMat d L K hd pE T ω).transpose ^ (2 * r) := pow_succ' _ _
          _ = ((matRange d L K hd pE T ω 0 mk).transpose * (matRange d L K hd pE T ω mk (nS d L K)).transpose) *
                (cycleMat d L K hd pE T ω ^ (2 * r)).transpose := by
              rw [← Matrix.transpose_pow, hK_eq, Matrix.transpose_mul]
          _ = (matRange d L K hd pE T ω 0 mk).transpose * M := Matrix.mul_assoc _ _ _
      rw [h1, hpow_mat]
    have hstep1 : ipT d L (((Umat d L K hd pE q T ω).transpose ^ n').mulVec (etaT d L T)) v ≤
        ipT d L (M.mulVec (etaT d L T)) Y_dir := by
      rw [hUpow, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      have hsc : ipT d L (((1 - q) ^ n') • (matRange d L K hd pE T ω 0 mk).transpose.mulVec (M.mulVec (etaT d L T))) v =
          (1 - q) ^ n' * ipT d L (M.mulVec (etaT d L T)) Y_dir := by
        rw [show ipT d L (((1 - q) ^ n') • (matRange d L K hd pE T ω 0 mk).transpose.mulVec (M.mulVec (etaT d L T))) v =
            (1 - q) ^ n' * ipT d L ((matRange d L K hd pE T ω 0 mk).transpose.mulVec (M.mulVec (etaT d L T))) v by
          unfold ipT; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring]
        rw [ipT_mulVec_adj, Matrix.transpose_transpose]; rfl
      have hnn : 0 ≤ ipT d L (M.mulVec (etaT d L T)) Y_dir :=
        Finset.sum_nonneg fun z _ => mul_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg
          (Finset.sum_nonneg fun u _ => mul_nonneg
            (matRange_nonneg d L K hd hp0 hp1' T ω hmk_le le_rfl u z)
            (cycleMat_pow_nonneg hd hp0 hp1' T ω (2 * r) w u))
          (by unfold etaT; split_ifs <;> norm_num)) (hY_Icc z).1
      rw [hsc]; nlinarith
    rw [← Finset.sum_add_distrib]
    refine hstep1.trans ((ipT_mulVec_etaT_eq_sum M x T heta Y_dir).le.trans (Finset.sum_le_sum fun i _ => ?_))
    set full := M.mulVec (deltaT d L (red L (x i)))
    have hle_full : ∀ z, v_src i z ≤ full z := fun z => by
      dsimp only [v_src, full, M]; rw [← Matrix.mulVec_mulVec]
      refine (killedBwd_le_matRange_transpose d L K hd hp0 hp1' T ω _ hmk_le le_rfl
        (killedBwd_multilap_nonneg hd hp0 hp1' T ω _ (2 * r) (red L (x i))) z).trans ?_
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (killedBwd_multilap_le_cycleMat_transpose_pow hd hp0 hp1' T ω _ (2 * r) (red L (x i)) w)
        (matRange_nonneg d L K hd hp0 hp1' T ω hmk_le le_rfl w z)
    have hfull_sum : (∑ z : Tor d L, full z) = 1 := by
      dsimp only [full, M]; rw [← Matrix.mulVec_mulVec,
        sum_mulVec_eq_sum_of_col_sum (matRange d L K hd pE T ω mk (nS d L K)).transpose
          (fun w => by simp only [Matrix.transpose_apply]; exact matRange_row_sum d L K hd pE T ω hmk_le le_rfl w),
        sum_mulVec_eq_sum_of_col_sum (cycleMat d L K hd pE T ω ^ (2 * r)).transpose
          (fun w => by simp only [Matrix.transpose_apply]; exact cycleMat_pow_row_sum hd pE T ω (2 * r) w)]
      simp [deltaT]
    calc ipT d L full Y_dir
        = ipT d L (v_src i) Y_dir + ∑ z : Tor d L, (full z - v_src i z) * Y_dir z := by
          unfold ipT; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ipT d L (v_src i) Y_dir + ∑ z : Tor d L, (full z - v_src i z) * 1 := by
          exact add_le_add le_rfl (Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hY_Icc z).2 (sub_nonneg.mpr (hle_full z)))
      _ = ipT d L (v_src i) Y_dir + (1 - ∑ z : Tor d L, v_src i z) := by
          simp only [mul_one, Finset.sum_sub_distrib, hfull_sum]

/-- Unified per-direction two-sided delayed return bound (`back = false` gives `L_del`,
`back = true` gives `E_val`). -/
theorem two_sided_delayed_dir {d L K mT : ℕ} [NeZero L] (hd3 : 3 ≤ d) (hd : 0 < d)
    (P : DiscreteCoreParams d hd3) {β pE q p p_near : ℝ}
    (T : Finset (Tor d L)) (hTne : T.Nonempty) (x : Fin mT → Lat d)
    (hinj : Function.Injective (fun i : Fin mT => red L (x i)))
    (hT_eq : T = Finset.univ.image (fun i : Fin mT => red L (x i)))
    (r A₁ : ℕ) (hr : 1 ≤ r) (hβ : 1 ≤ β) (hL2 : 2 ≤ L)
    (hA₁ : P.C_kp * β ≤ (A₁ : ℝ))
    (hA_min : max P.A_nash P.A_flow_min ≤ (((2 * r + 1) * A₁ : ℕ) : ℝ))
    (hs_le_A : Real.sqrt ((r : ℝ) * β) ≤ (((2 * r + 1) * A₁ : ℕ) : ℝ))
    (hL_A : 100 * ((((2 * r + 1) * A₁ : ℕ) : ℝ) + 1) ≤ (L : ℝ))
    (hK100 : 100 ≤ K) (hK2A : 2 * A₁ ^ 2 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100) (hp1' : pE ≤ 1) (hp_ub : pE ≤ β / (K : ℝ))
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hp_nn : 0 ≤ p) (hp_le : p ≤ P.p₀_sp) (hpnear_nn : 0 ≤ p_near)
    (hSparse : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, by omega⟩
        then cfgMass d L K pE q ω else 0) ≤ p ^ F_T.card)
    (hNear2d : ∀ F_T : Finset (Tor d L), F_T.card = 2 * d →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, by omega⟩
        then cfgMass d L K pE q ω else 0) ≤ p_near ^ (2 * d))
    (back : Bool) :
    let n' : ℕ := 2 * r + 1
    let A_n : ℕ := n' * A₁
    let v : Cfg d L K → Tor d L → ℝ := fun ω =>
      ((Umat d L K hd pE q T ω).transpose ^ n').mulVec (fExp d L K hd hp0 hp1' hq0 hq1 T hTne ω)
    let E_val : ℝ := ∑ ω : Cfg d L K, cfgMass d L K pE q ω * dissipT d L K hd pE q T ω (v ω)
    let P_irreg : ℝ := P.C_sp * (A_n : ℝ) ^ d * p_near ^ (2 * d) +
      P.C_sp * Real.exp (-P.c_sp * (A_n : ℝ) ^ P.ξ_sp)
    let P_esc : ℝ := (n' : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β))
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      (if back then
        ipT d L (((Umat d L K hd pE q T ω).transpose ^ n').mulVec (etaT d L T)) (v ω)
      else
        ipT d L (((Umat d L K hd pE q T ω) ^ n').mulVec (etaT d L T)) (v ω))) ≤
      (mT : ℝ) * (P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) +
      Real.sqrt (P.C_flow * (mT : ℝ) ^ 2 * ((r : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) * (2 * E_val / β)) +
      P.C_flow * (mT : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) := by
  intro n' A_n v E_val P_irreg P_esc
  have hKpos : 0 < K := by omega
  have hKrpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hβ_pos : 0 < β := by linarith
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1' hq0.le hq1.le
  have hrβ_ge1 : 1 ≤ (r : ℝ) * β := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hs_ge1 : 1 ≤ Real.sqrt ((r : ℝ) * β) := Real.le_sqrt_of_sq_le (by linarith)
  have hPirreg_nn : 0 ≤ P_irreg := add_nonneg (by have := P.hCsp; positivity)
    (mul_nonneg P.hCsp.le (Real.exp_pos _).le)
  have hv_Icc : ∀ ω z, 0 ≤ v ω z ∧ v ω z ≤ 1 := fun ω z =>
    Umat_transpose_pow_fExp_mem_Icc hd hp0 hp1' hq0 hq1 T hTne ω n' z
  have hEv_ip_le : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * ipT d L (v ω) (v ω)) ≤ E_val / q := by
    rw [le_div_iff₀ hq0, mul_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (q_mul_ipT_le_dissipT hd hL2 hp0 hp1' hq0.le hq1.le T ω (v ω)) (hcfg_nn ω)
  have heta : etaT d L T = fun z => ∑ i : Fin mT, deltaT d L (red L (x i)) z := by
    funext z; unfold etaT deltaT
    by_cases hz : z ∈ T
    · simp only [eq_true hz, ite_true]
      rw [hT_eq] at hz; rcases Finset.mem_image.mp hz with ⟨i0, _, hi0⟩
      rw [Finset.sum_eq_single i0]
      · simp [hi0]
      · intro i _ hne
        have hne' : z ≠ red L (x i) := fun h => hne (hinj (h.symm.trans hi0.symm))
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ i0) h
    · simp only [eq_false hz, ite_false]; symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : z ≠ red L (x i) := fun h => hz (hT_eq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
      simp [hne]
  let isGood : Fin mT → Cfg d L K → ℕ → Prop := fun i ω s_idx =>
    ∃ hs : s_idx < K, isBellFreeSlice d L K hd ω s_idx ∧
      ∀ z : Lat d, rho z (x i) ≤ 11 * (A_n : ℝ) →
        ((liftBlocked d L (x i) (blockedSlice d L K hd T ω ⟨s_idx, hs⟩)).filter
          (fun w => rho w z ≤ (P.M_nash : ℝ))).card < 2 * d
  let goodWin : Fin mT → Cfg d L K → Prop := fun i ω =>
    (K / 2 : ℕ) ≤ ((Finset.range K).filter (isGood i ω)).card
  have hbad_slice : ∀ (i : Fin mT) (s_idx : ℕ), s_idx < K →
      (∑ ω : Cfg d L K, if ¬ isGood i ω s_idx then cfgMass d L K pE q ω else 0) ≤
        (nE d L : ℝ) * (β / (K : ℝ)) + P_irreg := fun i s_idx hs_lt => by
    have hbf_bd := (prob_not_bellFreeSlice_le d L K hd hp0 hp1' hq0.le hq1.le ⟨s_idx, hs_lt⟩).trans
      (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _))
    have hir_bd := (P.hSliceDual L K mT (pE := pE) (q := q) (p := p) (p_near := p_near)
      (A := (A_n : ℝ)) (s := Real.sqrt ((r : ℝ) * β)) T x ⟨s_idx, hs_lt⟩ hKpos
      hp0 hp1' hq0.le hq1.le hp_nn hp_le hpnear_nn ((le_max_right _ _).trans hA_min)
      hs_ge1 hs_le_A hL_A hinj hSparse hNear2d).1 i
    have hunion : (∑ ω : Cfg d L K, if ¬ isGood i ω s_idx then cfgMass d L K pE q ω else 0) ≤
        (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω s_idx then cfgMass d L K pE q ω else 0) +
        (∑ ω : Cfg d L K, if ¬ (∀ z : Lat d, rho z (x i) ≤ 11 * (A_n : ℝ) →
            ((liftBlocked d L (x i) (blockedSlice d L K hd T ω ⟨s_idx, hs_lt⟩)).filter
              (fun w => rho w z ≤ (P.M_nash : ℝ))).card < 2 * d)
          then cfgMass d L K pE q ω else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h1 : isBellFreeSlice d L K hd ω s_idx
      · by_cases h2 : ∀ z : Lat d, rho z (x i) ≤ 11 * (A_n : ℝ) →
            ((liftBlocked d L (x i) (blockedSlice d L K hd T ω ⟨s_idx, hs_lt⟩)).filter
              (fun w => rho w z ≤ (P.M_nash : ℝ))).card < 2 * d
        · have hg : isGood i ω s_idx := ⟨hs_lt, h1, h2⟩
          simp only [eq_true hg, eq_true h1, eq_true h2, not_true_eq_false, ite_false, zero_add]
          exact le_rfl
        · simp only [eq_true h1, eq_false h2, not_true_eq_false, not_false_eq_true, ite_false, ite_true, zero_add]
          split_ifs <;> linarith [hcfg_nn ω]
      · simp only [eq_false h1, not_false_eq_true, ite_true]
        split_ifs <;> linarith [hcfg_nn ω]
    exact hunion.trans (add_le_add hbf_bd hir_bd)
  have hbad_win : ∀ i : Fin mT,
      (∑ ω : Cfg d L K, if ¬ goodWin i ω then cfgMass d L K pE q ω else 0) ≤
        2 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := fun i => by
    have hm := prob_not_good_window_le hp0 hp1' hq0.le hq1.le (Finset.range K) (K / 2)
      (by rw [Finset.card_range]; omega) (isGood i)
      (fun k hk => hbad_slice i k (Finset.mem_range.mp hk))
    have hrat : ((Finset.range K).card : ℝ) / (((Finset.range K).card - K / 2 : ℕ) : ℝ) ≤ 2 := by
      rw [Finset.card_range, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast (show K ≤ 2 * (K - K / 2) by omega)
    exact hm.trans (mul_le_mul_of_nonneg_right hrat (add_nonneg (by positivity) hPirreg_nn))
  let Y_dir : Fin K → Cfg d L K → Tor d L → ℝ := fun k ω =>
    if back then (matRange d L K hd pE T ω 0 (k.val * nE d L)).mulVec (v ω)
    else (matRange d L K hd pE T ω (k.val * nE d L) (nS d L K)).transpose.mulVec (v ω)
  let E_slice : ℕ → ℝ := fun k =>
    if hk : k < K then
      ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBellFreeSlice d L K hd ω k then
          dirForm d L (blockedSlice d L K hd T ω ⟨k, hk⟩) (Y_dir ⟨k, hk⟩ ω)
        else 0
    else 0
  have hE_slice_nn : ∀ k ∈ Finset.range K, 0 ≤ E_slice k := fun k hk => by
    have hk_lt : k < K := Finset.mem_range.mp hk
    dsimp only [E_slice]; simp only [hk_lt, ↓reduceDIte]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (hcfg_nn ω) (by
      split_ifs; exact dirForm_nonneg d L _ _; exact le_rfl)
  set J_bd : ℝ := P.C_flow * (mT : ℝ) ^ 2 * ((r : ℝ) * β) ^ ((2 - (d : ℝ)) / 2)
  have hJ_nn : 0 ≤ J_bd := by have := P.hCflow; positivity
  set LHS_val : ℝ := ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
    (if back then
      ipT d L (((Umat d L K hd pE q T ω).transpose ^ n').mulVec (etaT d L T)) (v ω)
    else
      ipT d L (((Umat d L K hd pE q T ω) ^ n').mulVec (etaT d L T)) (v ω))
  have hper_k : ∀ k ∈ Finset.range K,
      LHS_val ≤ (mT : ℝ) * (P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) +
        Real.sqrt (J_bd * E_slice k) +
        P.C_flow * (mT : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) := fun k hk => by
    have hk_lt : k < K := Finset.mem_range.mp hk
    set kf : Fin K := ⟨k, hk_lt⟩
    set mk := k * nE d L
    have hmk_le : mk ≤ nS d L K := Nat.mul_le_mul_right _ hk_lt.le
    let v_src : Cfg d L K → Fin mT → Tor d L → ℝ := fun ω i =>
      if back then
        killedBwd d L K hd pE T ω (ballT d L (red L (x i)) (A_n : ℝ)) mk (nS d L K)
          ((killedBwd d L K hd pE T ω (ballT d L (red L (x i)) (A_n : ℝ)) 0 (nS d L K))^[2 * r]
            (deltaT d L (red L (x i))))
      else
        killedFwd d L K hd pE T ω (ballT d L (red L (x i)) (A_n : ℝ)) 0 mk
          ((killedFwd d L K hd pE T ω (ballT d L (red L (x i)) (A_n : ℝ)) 0 (nS d L K))^[2 * r]
            (deltaT d L (red L (x i))))
    have hY_Icc : ∀ ω z, 0 ≤ Y_dir kf ω z ∧ Y_dir kf ω z ≤ 1 := fun ω z => by
      dsimp only [Y_dir]; cases back
      · simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · exact Finset.sum_nonneg fun w _ =>
            mul_nonneg (matRange_nonneg d L K hd hp0 hp1' T ω hmk_le le_rfl w z) (hv_Icc ω w).1
        · calc ∑ w : Tor d L, matRange d L K hd pE T ω mk (nS d L K) w z * v ω w
              ≤ ∑ w : Tor d L, matRange d L K hd pE T ω mk (nS d L K) w z * 1 :=
                Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hv_Icc ω w).2
                  (matRange_nonneg d L K hd hp0 hp1' T ω hmk_le le_rfl w z)
            _ = 1 := by simp [matRange_col_sum d L K hd pE T ω hmk_le le_rfl z]
      · simp only [↓reduceIte]
        constructor
        · exact Finset.sum_nonneg fun w _ =>
            mul_nonneg (matRange_nonneg d L K hd hp0 hp1' T ω (Nat.zero_le _) hmk_le z w) (hv_Icc ω w).1
        · calc ∑ w : Tor d L, matRange d L K hd pE T ω 0 mk z w * v ω w
              ≤ ∑ w : Tor d L, matRange d L K hd pE T ω 0 mk z w * 1 :=
                Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hv_Icc ω w).2
                  (matRange_nonneg d L K hd hp0 hp1' T ω (Nat.zero_le _) hmk_le z w)
            _ = 1 := by simp [matRange_row_sum d L K hd pE T ω (Nat.zero_le _) hmk_le z]
    have hv_nn : ∀ ω i z, 0 ≤ v_src ω i z := fun ω i z => by
      dsimp only [v_src]; cases back
      · exact killedFwd_nonneg d L K hd hp0 hp1' T ω _ (Nat.zero_le _) hmk_le
          (killedFwd_multilap_nonneg hd hp0 hp1' T ω _ (2 * r) (red L (x i))) z
      · exact killedBwd_nonneg d L K hd hp0 hp1' T ω _ hmk_le le_rfl
          (killedBwd_multilap_nonneg hd hp0 hp1' T ω _ (2 * r) (red L (x i))) z
    have hv_sum : ∀ ω i, (∑ z : Tor d L, v_src ω i z) ≤ 1 := fun ω i => by
      dsimp only [v_src]; cases back
      · exact (killedFwd_sum_le d L K hd hp0 hp1' T ω _ (Nat.zero_le _) hmk_le
          (killedFwd_multilap_nonneg hd hp0 hp1' T ω _ (2 * r) (red L (x i)))).trans
          (killedFwd_multilap_sum_le hd hp0 hp1' T ω _ (2 * r) (red L (x i)))
      · exact (killedBwd_sum_le d L K hd hp0 hp1' T ω _ hmk_le le_rfl
          (killedBwd_multilap_nonneg hd hp0 hp1' T ω _ (2 * r) (red L (x i)))).trans
          (killedBwd_multilap_sum_le hd hp0 hp1' T ω _ (2 * r) (red L (x i)))
    have hxi_notB : ∀ ω (i : Fin mT), red L (x i) ∉ blockedAt d L K hd T ω 0 := fun ω i =>
      Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd T ω)
        (hT_eq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hv_B : ∀ ω i z, z ∈ blockedSlice d L K hd T ω kf → v_src ω i z = 0 := fun ω i z hz => by
      dsimp only [v_src]; cases back
      · exact killedFwd_zero_on_blocked d L K hd hL2 pE T ω _ (Nat.zero_le _) hmk_le
          (killedFwd_multilap_zero_on_blocked hd hL2 pE T ω _ (2 * r) (hxi_notB ω i)) z hz
      · exact killedBwd_zero_on_blocked d L K hd hL2 pE T ω _ hmk_le le_rfl
          (fun w hw => killedBwd_multilap_zero_on_blocked hd hL2 pE T ω _ (2 * r) (hxi_notB ω i) w
            ((blockedAt_last_eq_zero d L K hd hL2 T ω) ▸ hw)) z hz
    have hv_out : ∀ ω i z, (A_n : ℝ) < rhoT z (red L (x i)) → v_src ω i z = 0 := fun ω i z hz => by
      have hnotS : z ∉ ballT d L (red L (x i)) (A_n : ℝ) := fun hm =>
        (not_le.mpr hz) (Finset.mem_filter.mp hm).2
      dsimp only [v_src]; cases back
      · exact killedFwd_support d L K hd pE T ω _ (Nat.zero_le _) hmk_le _ hnotS
      · exact killedBwd_support d L K hd pE T ω _ hmk_le le_rfl _ hnotS
    let v_tr : Cfg d L K → Fin mT → Tor d L → ℝ := fun ω i z =>
      if goodWin i ω then v_src ω i z else 0
    have hvtr_nn : ∀ ω i z, 0 ≤ v_tr ω i z := fun ω i z => by
      dsimp only [v_tr]; split_ifs; exact hv_nn ω i z; exact le_rfl
    have hvtr_sum : ∀ ω i, (∑ z : Tor d L, v_tr ω i z) ≤ 1 := fun ω i => by
      dsimp only [v_tr]; by_cases hg : goodWin i ω
      · simp only [eq_true hg, ite_true]; exact hv_sum ω i
      · simp [hg]
    have hvtr_pt : ∀ ω i z, isBellFreeSlice d L K hd ω k →
        v_tr ω i z ≤ P.C_dec * (Real.sqrt ((r : ℝ) * β)) ^ (-(d : ℝ)) := fun ω i z _ => by
      have hsq_pow : (Real.sqrt ((r : ℝ) * β)) ^ (-(d : ℝ)) = ((r : ℝ) * β) ^ (-(d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
      rw [hsq_pow]
      dsimp only [v_tr]
      by_cases hg : goodWin i ω
      · simp only [eq_true hg, ite_true]
        by_cases hzS : z ∈ ballT d L (red L (x i)) (A_n : ℝ)
        · have hxiS : red L (x i) ∈ ballT d L (red L (x i)) (A_n : ℝ) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [rhoT_self]; exact Nat.cast_nonneg _⟩
          have hmp := P.hMultiPtwise L K T ω (x i) (A_n : ℝ) r hβ hr ((le_max_left _ _).trans hA_min)
            hL_A hK100 hp0 hp1 hp_small hp_lb hg mk hmk_le (red L (x i)) z hxiS hzS (hxi_notB ω i)
          dsimp only [v_src]; cases back
          · exact hmp.1
          · exact hmp.2
        · have hgt : (A_n : ℝ) < rhoT z (red L (x i)) :=
            lt_of_not_ge fun h => hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hv_out ω i z hgt]
          exact mul_nonneg (by linarith [P.hCdec]) (Real.rpow_nonneg (by positivity) _)
      · simp only [eq_false hg, ite_false]
        exact mul_nonneg (by linarith [P.hCdec]) (Real.rpow_nonneg (by positivity) _)
    have hvtr_B : ∀ ω i z, z ∈ blockedSlice d L K hd T ω kf → v_tr ω i z = 0 := fun ω i z hz => by
      dsimp only [v_tr]; split_ifs; exact hv_B ω i z hz; rfl
    have hvtr_out : ∀ ω i z, (A_n : ℝ) < rhoT z (red L (x i)) → v_tr ω i z = 0 := fun ω i z hz => by
      dsimp only [v_tr]; split_ifs; exact hv_out ω i z hz; rfl
    obtain ⟨J_tot, _, hDual, _, _, hJtot_le⟩ :=
      (P.hSliceDual L K mT (pE := pE) (q := q) (p := p) (p_near := p_near)
        (A := (A_n : ℝ)) (s := Real.sqrt ((r : ℝ) * β)) T x kf hKpos
        hp0 hp1' hq0.le hq1.le hp_nn hp_le hpnear_nn ((le_max_right _ _).trans hA_min)
        hs_ge1 hs_le_A hL_A hinj hSparse hNear2d).2
        v_tr (fun ω => isBellFreeSlice d L K hd ω k) hvtr_nn hvtr_sum hvtr_pt hvtr_B hvtr_out
        (Y_dir kf) hY_Icc
    have hJtot_le_bd : J_tot ≤ J_bd := by
      have hpow : (Real.sqrt ((r : ℝ) * β)) ^ ((2 : ℝ) - (d : ℝ)) =
          ((r : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
      rwa [hpow] at hJtot_le
    have hE_eq : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBellFreeSlice d L K hd ω k then dirForm d L (blockedSlice d L K hd T ω kf) (Y_dir kf ω) else 0) =
        E_slice k := by dsimp only [E_slice]; simp only [hk_lt, ↓reduceDIte]; rfl
    have hY_l2 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBellFreeSlice d L K hd ω k then ipT d L (Y_dir kf ω) (Y_dir kf ω) else 0) ≤ E_val / q := by
      refine le_trans (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hcfg_nn ω)) hEv_ip_le
      by_cases hbf : isBellFreeSlice d L K hd ω k
      · simp only [eq_true hbf, ite_true]; dsimp only [Y_dir]; cases back
        · exact matRange_transpose_ip_le d L K hd hL2 hp0 hp1' T ω hmk_le le_rfl (v ω)
        · exact matRange_ip_le d L K hd hL2 hp0 hp1' T ω (Nat.zero_le _) hmk_le (v ω)
      · simp only [eq_false hbf, ite_false]
        exact Finset.sum_nonneg fun z _ => mul_self_nonneg _
    have hdiff_pt : ∀ ω : Cfg d L K,
        (∑ i : Fin mT, ipT d L (v_src ω i) (Y_dir kf ω)) ≤
        (if isBellFreeSlice d L K hd ω k then ∑ i : Fin mT, ipT d L (v_tr ω i) (Y_dir kf ω) else 0) +
        (if ¬ isBellFreeSlice d L K hd ω k then (mT : ℝ) else 0) +
        ∑ i : Fin mT, if ¬ goodWin i ω then (1 : ℝ) else 0 := fun ω => by
      have hip_le1 : ∀ i : Fin mT, ipT d L (v_src ω i) (Y_dir kf ω) ≤ 1 := fun i =>
        (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hY_Icc ω z).2 (hv_nn ω i z)).trans
          (by simpa using hv_sum ω i)
      by_cases hbf : isBellFreeSlice d L K hd ω k
      · simp only [eq_true hbf, ite_true, not_true_eq_false, ite_false, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hg : goodWin i ω
        · have heq : v_tr ω i = v_src ω i := funext fun z => by dsimp only [v_tr]; simp [hg]
          simp [hg, heq]
        · have h0 : ipT d L (v_tr ω i) (Y_dir kf ω) = 0 := by unfold ipT; simp [v_tr, hg]
          simp only [eq_false hg, not_false_eq_true, ite_true, h0, zero_add]
          exact hip_le1 i
      · simp only [eq_false hbf, ite_false, not_false_eq_true, ite_true, zero_add]
        have hsum1 : (∑ i : Fin mT, ipT d L (v_src ω i) (Y_dir kf ω)) ≤ (mT : ℝ) :=
          (Finset.sum_le_sum fun i _ => hip_le1 i).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
        have hnn : 0 ≤ ∑ i : Fin mT, if ¬ goodWin i ω then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        linarith
    have hEsc_sum : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ∑ i : Fin mT, (1 - ∑ z : Tor d L, v_src ω i z)) ≤ (mT : ℝ) * P_esc := by
      have hswap : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ∑ i : Fin mT, (1 - ∑ z : Tor d L, v_src ω i z)) =
          ∑ i : Fin mT, ∑ ω : Cfg d L K, cfgMass d L K pE q ω * (1 - ∑ z : Tor d L, v_src ω i z) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hswap]
      refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hesc := killed_multilap_escape_le hd3 P T (red L (x i)) (2 * r) A₁ mk hmk_le
        hL2 hβ hA₁ hK2A hp0 hp1' hp_ub hq0.le hq1.le
      dsimp only [v_src]; cases back
      · exact hesc.1
      · exact hesc.2
    have hNotBF : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if ¬ isBellFreeSlice d L K hd ω k then (mT : ℝ) else 0) ≤
        (mT : ℝ) * ((nE d L : ℝ) * (β / (K : ℝ))) := by
      have hrew : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            if ¬ isBellFreeSlice d L K hd ω k then (mT : ℝ) else 0) =
          (mT : ℝ) * ∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω k then cfgMass d L K pE q ω else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        ((prob_not_bellFreeSlice_le d L K hd hp0 hp1' hq0.le hq1.le kf).trans
          (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    have hNotGood : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ∑ i : Fin mT, if ¬ goodWin i ω then (1 : ℝ) else 0) ≤
        (mT : ℝ) * (2 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) := by
      have hswap : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ∑ i : Fin mT, if ¬ goodWin i ω then (1 : ℝ) else 0) =
          ∑ i : Fin mT, ∑ ω : Cfg d L K, if ¬ goodWin i ω then cfgMass d L K pE q ω else 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      rw [hswap]
      exact (Finset.sum_le_sum fun i _ => hbad_win i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hLHS_step : LHS_val ≤
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFreeSlice d L K hd ω k then ∑ i : Fin mT, ipT d L (v_tr ω i) (Y_dir kf ω) else 0) +
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if ¬ isBellFreeSlice d L K hd ω k then (mT : ℝ) else 0) +
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ∑ i : Fin mT, if ¬ goodWin i ω then (1 : ℝ) else 0) +
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ∑ i : Fin mT, (1 - ∑ z : Tor d L, v_src ω i z)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [← mul_add, ← mul_add, ← mul_add]
      have hsp := two_sided_delayed_split_pt hd hp0 hp1' hq0 hq1 T x heta r A_n kf back ω (v ω) (hv_Icc ω)
      exact mul_le_mul_of_nonneg_left (hsp.trans (by linarith [hdiff_pt ω])) (hcfg_nn ω)
    rw [hE_eq] at hDual
    have hDual' : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFreeSlice d L K hd ω k then ∑ i : Fin mT, ipT d L (v_tr ω i) (Y_dir kf ω) else 0) ≤
        (mT : ℝ) * P_irreg + Real.sqrt (J_bd * E_slice k) +
        P.C_flow * (mT : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) := by
      have hsq1 : Real.sqrt (J_tot * E_slice k) ≤ Real.sqrt (J_bd * E_slice k) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hJtot_le_bd (hE_slice_nn k hk))
      have hsq2 : P.C_flow * (mT : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
          Real.sqrt (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            if isBellFreeSlice d L K hd ω k then ipT d L (Y_dir kf ω) (Y_dir kf ω) else 0) ≤
          P.C_flow * (mT : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY_l2) (by have := P.hCflow; positivity)
      change _ ≤ (mT : ℝ) * P_irreg + Real.sqrt (J_tot * E_slice k) + _ at hDual
      linarith
    have hnE_nn : 0 ≤ (nE d L : ℝ) * (β / (K : ℝ)) := by positivity
    have hsum_terms : (mT : ℝ) * P_irreg + (mT : ℝ) * ((nE d L : ℝ) * (β / (K : ℝ))) +
        (mT : ℝ) * (2 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) + (mT : ℝ) * P_esc ≤
        (mT : ℝ) * (P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) mT]
    linarith [hLHS_step, hDual', hNotBF, hNotGood, hEsc_sum, hsum_terms]
  have havg_E : ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, E_slice k) ≤ 2 * E_val / β := by
    have hswap : (∑ k ∈ Finset.range K, E_slice k) =
        ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ∑ k ∈ Finset.range K,
            if h : k < K ∧ isBellFreeSlice d L K hd ω k then
              dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩) (Y_dir ⟨k, h.1⟩ ω)
            else 0 := by
      have h1 : (∑ k ∈ Finset.range K, E_slice k) =
          ∑ k ∈ Finset.range K, ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            if h : k < K ∧ isBellFreeSlice d L K hd ω k then
              dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩) (Y_dir ⟨k, h.1⟩ ω)
            else 0 := Finset.sum_congr rfl fun k hk => by
        have hk_lt : k < K := Finset.mem_range.mp hk
        dsimp only [E_slice]; simp only [hk_lt, ↓reduceDIte]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hbf : isBellFreeSlice d L K hd ω k <;> simp [hbf]
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, Finset.mul_sum]
    calc (∑ ω : Cfg d L K, (K : ℝ)⁻¹ * (cfgMass d L K pE q ω *
            ∑ k ∈ Finset.range K,
              if h : k < K ∧ isBellFreeSlice d L K hd ω k then
                dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩) (Y_dir ⟨k, h.1⟩ ω)
              else 0))
        ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω * (2 * dissipT d L K hd pE q T ω (v ω) / β) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (hcfg_nn ω)
          have had := avg_dirForm_general_le hd hL2 (by omega) hβ_pos hp0 hp1 hp_small hp_lb
            hq0 hq1 T ω (v ω)
          cases back
          · exact had.2
          · exact had.1
      _ = 2 * E_val / β := by
          dsimp only [E_val]; rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => by ring
  have havg_sum : LHS_val ≤
      (mT : ℝ) * (P_esc + 4 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg)) +
      ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, Real.sqrt (J_bd * E_slice k)) +
      P.C_flow * (mT : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) := by
    have hsum := Finset.sum_le_sum hper_k
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hKrpos.le)
    rw [inv_mul_cancel_left₀ hKrpos.ne', mul_add, mul_add,
      inv_mul_cancel_left₀ hKrpos.ne', inv_mul_cancel_left₀ hKrpos.ne'] at hmul
    exact hmul
  have hcs := avg_sqrt_le_sqrt_avg (Finset.range K) (Finset.nonempty_range_iff.mpr hKpos.ne')
    hJ_nn hE_slice_nn
  rw [Finset.card_range] at hcs
  have hsq_final : ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, Real.sqrt (J_bd * E_slice k)) ≤
      Real.sqrt (J_bd * (2 * E_val / β)) :=
    hcs.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left havg_E hJ_nn))
  linarith

end DiscreteTwoSidedDelayed

end TothCapstone

end
