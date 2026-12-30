import Mathlib
import Conjectures.EdgePublic.TothFiniteLengthTotalVariation.DiscreteReturnBound

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset Matrix

section DiscreteDelayedReturn

/-! ## Section 1: Torus Ball Cardinality & Return-Rate Multi-Lap Decomposition -/

lemma card_ballT_zero_le (d L R : ℕ) [NeZero L] :
    (ballT d L 0 (R : ℝ)).card ≤ (2 * R + 1) ^ d := by
  let box : Finset (Lat d) :=
    Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ))
  have hbox_card : box.card = (2 * R + 1) ^ d := by
    dsimp only [box]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Int.card_Icc]
    omega
  rw [← hbox_card]
  refine Finset.card_le_card_of_injOn (emb (d := d) (L := L)) ?_ ?_
  · intro u hu
    have hrho : rhoT u 0 ≤ (R : ℝ) := (Finset.mem_filter.mp hu).2
    dsimp only [box]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hj_norm : |(min (deltaZ (u j) 0) (L - deltaZ (u j) 0) : ℝ)| ≤ (R : ℝ) := by
      have h1 := norm_le_pi_norm (fun i : Fin d =>
        (min (deltaZ (u i) ((0 : Tor d L) i)) (L - deltaZ (u i) ((0 : Tor d L) i)) : ℝ)) j
      simpa only [Real.norm_eq_abs, Pi.zero_apply] using h1.trans hrho
    have hlt : deltaZ (u j) 0 < L := deltaZ_lt (u j) 0
    have hmin_nn : 0 ≤ min (deltaZ (u j) 0 : ℝ) ((L : ℝ) - (deltaZ (u j) 0 : ℝ)) :=
      le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))
    rw [abs_of_nonneg hmin_nn] at hj_norm
    have hcast : min (deltaZ (u j) 0 : ℝ) ((L : ℝ) - (deltaZ (u j) 0 : ℝ)) =
        ((min (deltaZ (u j) 0) (L - deltaZ (u j) 0) : ℕ) : ℝ) := by
      rw [Nat.cast_min, Nat.cast_sub hlt.le]
    rw [hcast] at hj_norm
    have hmin_nat : min (deltaZ (u j) 0) (L - deltaZ (u j) 0) ≤ R := by exact_mod_cast hj_norm
    have hdz : deltaZ (u j) 0 = (u j).val := by
      unfold deltaZ; rw [ZMod.val_zero]; simp only [Nat.cast_zero, sub_zero, Int.natAbs_natCast]
    rw [hdz] at hmin_nat
    have hL : 0 < L := NeZero.pos L
    have hval_lt : (u j).val < L := ZMod.val_lt (u j)
    have hna : ((u j).valMinAbs).natAbs ≤ min (u j).val (L - (u j).val) := by
      rw [ZMod.valMinAbs_def_pos]
      split_ifs with hle <;> omega
    have hnaR : ((u j).valMinAbs).natAbs ≤ R := hna.trans hmin_nat
    unfold emb
    omega
  · intro u _ v _ hEq
    have := congr_arg (red L) hEq
    rwa [red_emb, red_emb] at this

lemma cycleMat_pow_nonneg {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (n : ℕ) (x y : Tor d L) :
    0 ≤ (cycleMat d L K hd pE T ω ^ n) x y := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg
      (matRange_nonneg d L K hd hp0 hp1 T ω (Nat.zero_le _) le_rfl x z) (ih z)

lemma cycleMat_pow_col_sum {d L K : ℕ} [NeZero L] (hd : 0 < d) (pE : ℝ)
    (T : Finset (Tor d L)) (ω : Cfg d L K) (n : ℕ) (y : Tor d L) :
    (∑ x : Tor d L, (cycleMat d L K hd pE T ω ^ n) x y) = 1 := by
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ']
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hcol : ∀ z : Tor d L, ∑ x : Tor d L, cycleMat d L K hd pE T ω x z = 1 := fun z =>
      matRange_col_sum d L K hd pE T ω (Nat.zero_le _) le_rfl z
    simp_rw [← Finset.sum_mul, hcol, one_mul]
    exact ih

private lemma ipT_mulVec_adj {d L : ℕ} [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ)
    (u v : Tor d L → ℝ) :
    ipT d L (M.mulVec u) v = ipT d L u (M.transpose.mulVec v) := by
  unfold ipT
  change (∑ y : Tor d L, (∑ x : Tor d L, M y x * u x) * v y) =
    ∑ x : Tor d L, u x * (∑ y : Tor d L, M y x * v y)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Exact multi-lap upper expansion of `returnRate {0}`:
`returnRate {0} ≤ ∑_{j=1}^n E[(K^j)_{00}] + E[⟨K^n δ_0, g⟩]`. -/
theorem returnRate_zero_le_sum_pow_add_delayed {d L K : ℕ} [NeZero L]
    (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (hn : 1 ≤ n) :
    returnRate d L K hd pE q {0} ≤
      (∑ j ∈ Finset.Icc 1 n,
        ∑ ω : Cfg d L K, cfgMass d L K pE q ω * (cycleMat d L K hd pE {0} ω ^ j) 0 0) +
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ipT d L ((cycleMat d L K hd pE {0} ω ^ n).mulVec (deltaT d L 0))
          (gExp d L K hd hp0 hp1 hq0 hq1 {0} (Finset.singleton_nonempty 0) ω)) := by
  have hTne : ({0} : Finset (Tor d L)).Nonempty := Finset.singleton_nonempty 0
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω :=
    cfgMass_nonneg d L K hp0 hp1 hq0.le hq1.le
  have hDecomp := returnRate_decomposition d L K hd hL hK hp0 hp1 hq0 hq1 {0} hTne
  have heta_eq : etaT d L ({0} : Finset (Tor d L)) = deltaT d L 0 := by
    funext y; simp [etaT, deltaT]
  -- Step 1: `returnRate {0} = E[⟨U δ₀, f⟩]` via `returnRate_decomposition.1` + `fExp_spec`:
  have hret_eq : returnRate d L K hd pE q {0} =
      ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ipT d L ((Umat d L K hd pE q {0} ω).mulVec (deltaT d L 0))
          (fExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω) := by
    have h1 := hDecomp.1
    rw [Finset.card_singleton, Nat.cast_one, one_mul] at h1
    rw [h1]
    have hpt : ∀ ω : Cfg d L K,
        cfgMass d L K pE q ω *
          ipT d L ((Umat d L K hd pE q {0} ω).mulVec (etaT d L {0})) (etaT d L {0}) +
        cfgMass d L K pE q ω *
          ipT d L ((Umat d L K hd pE q {0} ω).mulVec (etaT d L {0}))
            (gExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω) +
        cfgMass d L K pE q ω *
          ipT d L ((Umat d L K hd pE q {0} ω).transpose.mulVec (etaT d L {0}))
            (gExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω) -
        cfgMass d L K pE q ω *
          dissipT d L K hd pE q {0} ω (gExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω) =
        cfgMass d L K pE q ω *
          ipT d L ((Umat d L K hd pE q {0} ω).mulVec (deltaT d L 0))
            (fExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω) := fun ω => by
      have hEq6 := (fExp_spec d L K hd hp0 hp1 hq0 hq1 {0} hTne ω).2.2.2.2.2.2.1
      have hadd : ipT d L (((Umat d L K hd pE q {0} ω) +
            (Umat d L K hd pE q {0} ω).transpose).mulVec (etaT d L {0}))
            (gExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω) =
          ipT d L ((Umat d L K hd pE q {0} ω).mulVec (etaT d L {0}))
            (gExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω) +
          ipT d L ((Umat d L K hd pE q {0} ω).transpose.mulVec (etaT d L {0}))
            (gExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω) := by
        unfold ipT; rw [Matrix.add_mulVec]
        simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [← heta_eq, hEq6, hadd]; ring
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => hpt ω
  -- Step 2: Pointwise induction in `ω` on `n ≥ 1`:
  have hpt_ω : ∀ ω : Cfg d L K,
      ipT d L ((Umat d L K hd pE q {0} ω).mulVec (deltaT d L 0))
        (fExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω) ≤
      (∑ j ∈ Finset.Icc 1 n, (cycleMat d L K hd pE {0} ω ^ j) 0 0) +
      ipT d L ((cycleMat d L K hd pE {0} ω ^ n).mulVec (deltaT d L 0))
        (gExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω) := fun ω => by
    let U := Umat d L K hd pE q {0} ω
    let Kmat := cycleMat d L K hd pE {0} ω
    let f := fExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω
    let g := gExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω
    have hspec := fExp_spec d L K hd hp0 hp1 hq0 hq1 {0} hTne ω
    dsimp only at hspec
    have hf_eq : f = deltaT d L 0 + g := by
      funext z; dsimp only [f, g]; unfold gExp; rw [← heta_eq]; simp
    have hU_nn : ∀ x y : Tor d L, 0 ≤ U x y := fun x y => by
      dsimp only [U]; unfold Umat; simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by linarith) (matRange_nonneg d L K hd hp0 hp1 {0} ω (Nat.zero_le _) le_rfl x y)
    have hUpow_nn : ∀ m : ℕ, ∀ x y : Tor d L, 0 ≤ (U ^ m) x y := fun m => by
      induction m with
      | zero => intro x y; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      | succ m ih =>
        intro x y; rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_nonneg fun z _ => mul_nonneg (hU_nn x z) (ih z y)
    have hg_le : ∀ z : Tor d L, g z ≤ U.transpose.mulVec (deltaT d L 0) z + U.transpose.mulVec g z := fun z => by
      have hlin : U.transpose.mulVec f z = U.transpose.mulVec (deltaT d L 0) z + U.transpose.mulVec g z := by
        rw [hf_eq, Matrix.mulVec_add]; rfl
      rw [← hlin]
      by_cases hz : z ∈ ({0} : Finset (Tor d L))
      · change gExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω z ≤ _
        rw [hspec.2.2.2.2.2.1 z hz]
        exact Finset.sum_nonneg fun w _ => mul_nonneg (hU_nn w z) (hspec.1 w).1
      · have hgz : g z = f z := by dsimp only [f, g]; unfold gExp; simp [etaT, hz]
        rw [hgz]
        change fExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω z ≤ _
        rw [hspec.2.2.1 z hz]
    have hind : ∀ m : ℕ, 1 ≤ m →
        ipT d L (U.mulVec (deltaT d L 0)) f ≤
          (∑ j ∈ Finset.Icc 1 m, ipT d L ((U ^ j).mulVec (deltaT d L 0)) (deltaT d L 0)) +
          ipT d L ((U ^ m).mulVec (deltaT d L 0)) g := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          have h1 : Finset.Icc 1 1 = {1} := by decide
          rw [h1, Finset.sum_singleton, pow_one, hf_eq]
          unfold ipT
          simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          exact le_rfl
        · have hm1 : 1 ≤ m := by omega
          have hstep : ipT d L ((U ^ m).mulVec (deltaT d L 0)) g ≤
              ipT d L ((U ^ (m + 1)).mulVec (deltaT d L 0)) (deltaT d L 0) +
              ipT d L ((U ^ (m + 1)).mulVec (deltaT d L 0)) g := by
            have hvm_nn : ∀ z : Tor d L, 0 ≤ ((U ^ m).mulVec (deltaT d L 0)) z := fun z =>
              Finset.sum_nonneg fun w _ => mul_nonneg (hUpow_nn m z w) (by unfold deltaT; split_ifs <;> norm_num)
            have h1 : ipT d L ((U ^ m).mulVec (deltaT d L 0)) g ≤
                ipT d L ((U ^ m).mulVec (deltaT d L 0)) (U.transpose.mulVec (deltaT d L 0)) +
                ipT d L ((U ^ m).mulVec (deltaT d L 0)) (U.transpose.mulVec g) := by
              unfold ipT; rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun z _ => ?_
              rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg_le z) (hvm_nn z)
            rw [← ipT_mulVec_adj U, ← ipT_mulVec_adj U] at h1
            simp_rw [Matrix.mulVec_mulVec, ← pow_succ'] at h1
            exact h1
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
          rw [hIcc, Finset.sum_insert hnotmem]
          linarith [ih hm1]
    have hU_le_K : ∀ m : ℕ, ∀ v : Tor d L → ℝ, (∀ z, 0 ≤ v z) →
        ipT d L ((U ^ m).mulVec (deltaT d L 0)) v ≤ ipT d L ((Kmat ^ m).mulVec (deltaT d L 0)) v := by
      intro m v hv
      have hUpow : U ^ m = (1 - q) ^ m • (Kmat ^ m) := by
        unfold U Umat; exact smul_pow (1 - q) Kmat m
      rw [hUpow, Matrix.smul_mulVec]
      have hpull : ipT d L ((1 - q) ^ m • (Kmat ^ m).mulVec (deltaT d L 0)) v =
          (1 - q) ^ m * ipT d L ((Kmat ^ m).mulVec (deltaT d L 0)) v := by
        unfold ipT; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull]
      have hip_nn : 0 ≤ ipT d L ((Kmat ^ m).mulVec (deltaT d L 0)) v :=
        Finset.sum_nonneg fun z _ => mul_nonneg
          (Finset.sum_nonneg fun w _ => mul_nonneg (cycleMat_pow_nonneg hd hp0 hp1 {0} ω m z w)
            (by unfold deltaT; split_ifs <;> norm_num))
          (hv z)
      have hqpow : (1 - q) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      exact mul_le_of_le_one_left hip_nn hqpow
    have hdiag : ∀ j : ℕ, ipT d L ((Kmat ^ j).mulVec (deltaT d L 0)) (deltaT d L 0) = (Kmat ^ j) 0 0 := fun j => by
      unfold ipT
      rw [Finset.sum_eq_single (0 : Tor d L)]
      · simp only [deltaT, ↓reduceIte, mul_one, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (0 : Tor d L)]
        · simp
        · intro w _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hne; simp [deltaT, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hbase := hind n hn
    have hsum_le : (∑ j ∈ Finset.Icc 1 n, ipT d L ((U ^ j).mulVec (deltaT d L 0)) (deltaT d L 0)) ≤
        ∑ j ∈ Finset.Icc 1 n, (Kmat ^ j) 0 0 :=
      Finset.sum_le_sum fun j _ => by
        rw [← hdiag j]; exact hU_le_K j (deltaT d L 0) (fun z => by unfold deltaT; split_ifs <;> norm_num)
    have htail_le := hU_le_K n g (fun z => (hspec.2.2.2.2.1 z).1)
    linarith
  rw [hret_eq]
  calc (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ipT d L ((Umat d L K hd pE q {0} ω).mulVec (deltaT d L 0))
            (fExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω))
      ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ((∑ j ∈ Finset.Icc 1 n, (cycleMat d L K hd pE {0} ω ^ j) 0 0) +
            ipT d L ((cycleMat d L K hd pE {0} ω ^ n).mulVec (deltaT d L 0))
              (gExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω)) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt_ω ω) (hcfg_nn ω)
    _ = (∑ j ∈ Finset.Icc 1 n,
          ∑ ω : Cfg d L K, cfgMass d L K pE q ω * (cycleMat d L K hd pE {0} ω ^ j) 0 0) +
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ipT d L ((cycleMat d L K hd pE {0} ω ^ n).mulVec (deltaT d L 0))
            (gExp d L K hd hp0 hp1 hq0 hq1 {0} hTne ω)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]

/-! ## Section 2: Multi-Lap Killed Propagation Monotonicity, Linearity & Escape Bound -/

lemma killedFwd_mono_set_vec {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (T : Finset (Tor d L)) (ω : Cfg d L K)
    {S₁ S₂ : Finset (Tor d L)} (hS : S₁ ⊆ S₂) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    {v₁ v₂ : Tor d L → ℝ} (hv1 : ∀ z, 0 ≤ v₁ z) (hle : ∀ z, v₁ z ≤ v₂ z) :
    ∀ z : Tor d L,
      killedFwd d L K hd pE T ω S₁ a b v₁ z ≤ killedFwd d L K hd pE T ω S₂ a b v₂ z := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; intro z
    rw [killedFwd_self, killedFwd_self]
    unfold killProj
    split_ifs with h1 h2
    · exact hle z
    · exact absurd (hS h1) h2
    · exact (hv1 z).trans (hle z)
    · exact le_rfl
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; intro z
      rw [killedFwd_self, killedFwd_self]
      unfold killProj
      split_ifs with h1 h2
      · exact hle z
      · exact absurd (hS h1) h2
      · exact (hv1 z).trans (hle z)
      · exact le_rfl
    · have hab' : a ≤ b := by omega
      have hblt : b < nS d L K := Nat.lt_of_succ_le hb
      intro z
      rw [killedFwd_succ d L K hd pE T ω S₁ hab' hblt,
        killedFwd_succ d L K hd pE T ω S₂ hab' hblt]
      unfold killedLayer killProj
      have ih_b := ih hab' (Nat.le_of_succ_le hb)
      have h1_nn : ∀ w, 0 ≤ killedFwd d L K hd pE T ω S₁ a b v₁ w :=
        killedFwd_nonneg d L K hd hp0 hp1 T ω S₁ hab' (Nat.le_of_succ_le hb) hv1
      have hmv_le : (layerMat d L K hd pE T ω ⟨b, hblt⟩).mulVec (killedFwd d L K hd pE T ω S₁ a b v₁) z ≤
          (layerMat d L K hd pE T ω ⟨b, hblt⟩).mulVec (killedFwd d L K hd pE T ω S₂ a b v₂) z :=
        Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (ih_b w) (layerMat_nonneg d L K hd hp0 hp1 T ω ⟨b, hblt⟩ z w)
      have hmv_nn : 0 ≤ (layerMat d L K hd pE T ω ⟨b, hblt⟩).mulVec (killedFwd d L K hd pE T ω S₂ a b v₂) z :=
        Finset.sum_nonneg fun w _ =>
          mul_nonneg (layerMat_nonneg d L K hd hp0 hp1 T ω ⟨b, hblt⟩ z w) ((h1_nn w).trans (ih_b w))
      split_ifs with h1 h2
      · exact hmv_le
      · exact absurd (hS h1) h2
      · exact hmv_nn
      · exact le_rfl

lemma killedFwd_linear_sum {d L K : ℕ} [NeZero L] (hd : 0 < d) (pE : ℝ)
    (T : Finset (Tor d L)) (ω : Cfg d L K) (S : Finset (Tor d L))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    (A : Finset (Tor d L)) (c : Tor d L → ℝ) :
    ∀ y : Tor d L,
      killedFwd d L K hd pE T ω S a b (fun z => ∑ x ∈ A, c x * deltaT d L x z) y =
        ∑ x ∈ A, c x * killedFwd d L K hd pE T ω S a b (deltaT d L x) y := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; intro y
    simp only [killedFwd_self, killProj]
    split_ifs <;> simp
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; intro y
      simp only [killedFwd_self, killProj]
      split_ifs <;> simp
    · have hab' : a ≤ b := by omega
      have hblt : b < nS d L K := Nat.lt_of_succ_le hb
      intro y
      rw [killedFwd_succ d L K hd pE T ω S hab' hblt]
      have hrew : ∀ x ∈ A, killedFwd d L K hd pE T ω S a (b + 1) (deltaT d L x) y =
          killedLayer d L K hd pE T ω S ⟨b, hblt⟩ (killedFwd d L K hd pE T ω S a b (deltaT d L x)) y :=
        fun x _ => congr_fun (killedFwd_succ d L K hd pE T ω S hab' hblt (deltaT d L x)) y
      rw [Finset.sum_congr rfl fun x hx => by rw [hrew x hx]]
      unfold killedLayer killProj
      split_ifs with hy
      · simp only [Matrix.mulVec, dotProduct]
        have hih := ih hab' (Nat.le_of_succ_le hb)
        simp_rw [hih, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun w _ => by ring
      · simp

lemma killedFwd_multilap_nonneg {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (S : Finset (Tor d L)) (m : ℕ) (x : Tor d L) :
    ∀ z : Tor d L,
      0 ≤ (killedFwd d L K hd pE T ω S 0 (nS d L K))^[m] (deltaT d L x) z := by
  induction m with
  | zero => intro z; simp only [Function.iterate_zero, id_eq, deltaT]; split_ifs <;> norm_num
  | succ m ih =>
    intro z; rw [Function.iterate_succ_apply']
    exact killedFwd_nonneg d L K hd hp0 hp1 T ω S (Nat.zero_le _) le_rfl ih z

lemma killedFwd_multilap_sum_le {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (S : Finset (Tor d L)) (m : ℕ) (x : Tor d L) :
    (∑ z : Tor d L, (killedFwd d L K hd pE T ω S 0 (nS d L K))^[m] (deltaT d L x) z) ≤ 1 := by
  induction m with
  | zero => simp [deltaT]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (killedFwd_sum_le d L K hd hp0 hp1 T ω S (Nat.zero_le _) le_rfl
      (killedFwd_multilap_nonneg hd hp0 hp1 T ω S m x)).trans ih

lemma killedFwd_multilap_le_cycleMat_pow {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (S : Finset (Tor d L)) (m : ℕ) (x : Tor d L) :
    ∀ z : Tor d L,
      (killedFwd d L K hd pE T ω S 0 (nS d L K))^[m] (deltaT d L x) z ≤
        ((cycleMat d L K hd pE T ω ^ m).mulVec (deltaT d L x)) z := by
  induction m with
  | zero => intro z; simp
  | succ m ih =>
    intro z
    rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec]
    have h1 := killedFwd_le_matRange d L K hd hp0 hp1 T ω S (Nat.zero_le _) le_rfl
      (killedFwd_multilap_nonneg hd hp0 hp1 T ω S m x) z
    have h2 : (cycleMat d L K hd pE T ω).mulVec
          ((killedFwd d L K hd pE T ω S 0 (nS d L K))^[m] (deltaT d L x)) z ≤
        (cycleMat d L K hd pE T ω).mulVec ((cycleMat d L K hd pE T ω ^ m).mulVec (deltaT d L x)) z :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w)
        (matRange_nonneg d L K hd hp0 hp1 T ω (Nat.zero_le _) le_rfl z w)
    exact h1.trans h2

lemma killedFwd_multilap_zero_on_blocked {d L K : ℕ} [NeZero L] (hd : 0 < d) (hL : 2 ≤ L)
    (pE : ℝ) (T : Finset (Tor d L)) (ω : Cfg d L K) (S : Finset (Tor d L))
    (m : ℕ) {x : Tor d L} (hx : x ∉ blockedAt d L K hd T ω 0) :
    ∀ z ∈ blockedAt d L K hd T ω 0,
      (killedFwd d L K hd pE T ω S 0 (nS d L K))^[m] (deltaT d L x) z = 0 := by
  induction m with
  | zero =>
    intro z hz; simp only [Function.iterate_zero, id_eq, deltaT]
    split_ifs with h; exact absurd (h ▸ hz) hx; rfl
  | succ m ih =>
    intro z hz
    rw [Function.iterate_succ_apply']
    have hlast : (⟨nS d L K, Nat.lt_succ_self _⟩ : Fin (nS d L K + 1)) = Fin.last (nS d L K) := rfl
    have hz_last : z ∈ blockedAt d L K hd T ω ⟨nS d L K, Nat.lt_succ_self _⟩ := by
      rw [hlast, blockedAt_last_eq_zero d L K hd hL T ω]; exact hz
    exact killedFwd_zero_on_blocked d L K hd hL pE T ω S (Nat.zero_le _) le_rfl ih z hz_last

private def multiStepKill {d L K : ℕ} [NeZero L] (hd : 0 < d) (pE : ℝ) (A₁ : ℕ)
    (ω : Cfg d L K) : ℕ → Tor d L → ℝ
  | 0 => deltaT d L 0
  | m + 1 => killedFwd d L K hd pE {0} ω (ballT d L 0 (((m + 1) * A₁ : ℕ) : ℝ)) 0 (nS d L K)
      (multiStepKill hd pE A₁ ω m)

/-- Multi-lap escape bound for `2*r` full laps plus a fractional lap `0 → k * nE` inside
`ballT 0 ((2 * r + 1) * A₁)`, using only `P.hEscBounds` at single-lap radius `A₁`. -/
lemma killedFwd_multilap_escape_le {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d)
    (P : DiscreteCoreParams d hd3) {β pE q : ℝ} (r A₁ : ℕ) (k : Fin K)
    (hL2 : 2 ≤ L) (hβ : 1 ≤ β) (hA₁ : P.C_kp * β ≤ (A₁ : ℝ)) (hK2A : 2 * A₁ ^ 2 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hp_ub : pE ≤ β / (K : ℝ)) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let A_n : ℕ := (2 * r + 1) * A₁
    let S_n : Finset (Tor d L) := ballT d L 0 (A_n : ℝ)
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      (1 - ∑ z : Tor d L,
        killedFwd d L K (by omega) pE {0} ω S_n 0 (k.val * nE d L)
          ((killedFwd d L K (by omega) pE {0} ω S_n 0 (nS d L K))^[2 * r] (deltaT d L 0)) z)) ≤
      ((2 * r + 1 : ℕ) : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := by
  have hd : 0 < d := by omega
  intro A_n S_n
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
  have hmk_le : k.val * nE d L ≤ nS d L K := Nat.mul_le_mul_right _ (le_of_lt k.isLt)
  let S_step : ℕ → Finset (Tor d L) := fun j => ballT d L 0 ((j * A₁ : ℕ) : ℝ)
  have hS_sub : ∀ j : ℕ, j ≤ 2 * r + 1 → S_step j ⊆ S_n := fun j hj u hu => by
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 : ((j * A₁ : ℕ) : ℝ) ≤ (A_n : ℝ) := by exact_mod_cast Nat.mul_le_mul_right A₁ hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1.trans h2⟩
  let w : ℕ → Cfg d L K → Tor d L → ℝ := fun j ω => multiStepKill hd pE A₁ ω j
  have hw_nn : ∀ j ω z, 0 ≤ w j ω z := fun j ω => by
    induction j with
    | zero => intro z; simp only [w, multiStepKill, deltaT]; split_ifs <;> norm_num
    | succ m ih =>
      exact killedFwd_nonneg d L K hd hp0 hp1 {0} ω (S_step (m + 1)) (Nat.zero_le _) le_rfl ih
  have hw_sum_le : ∀ j ω, (∑ z : Tor d L, w j ω z) ≤ 1 := fun j ω => by
    induction j with
    | zero => simp [w, multiStepKill, deltaT]
    | succ m ih =>
      exact (killedFwd_sum_le d L K hd hp0 hp1 {0} ω (S_step (m + 1)) (Nat.zero_le _) le_rfl (hw_nn m ω)).trans ih
  have hw_supp : ∀ j ω z, z ∉ S_step j → w j ω z = 0 := fun j ω => by
    induction j with
    | zero =>
      intro z hz
      have hne : z ≠ 0 := fun h => hz (by
        subst h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rhoT_self]⟩)
      simp [w, multiStepKill, deltaT, hne]
    | succ m _ =>
      intro z hz
      exact killedFwd_support d L K hd pE {0} ω (S_step (m + 1)) (Nat.zero_le _) le_rfl (w m ω) hz
  have hw_le_iter : ∀ j ≤ 2 * r, ∀ ω z,
      w j ω z ≤ (killedFwd d L K hd pE {0} ω S_n 0 (nS d L K))^[j] (deltaT d L 0) z := by
    intro j hj ω
    induction j with
    | zero => intro z; exact le_rfl
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply']
      exact killedFwd_mono_set_vec hd hp0 hp1 {0} ω (hS_sub (m + 1) (by omega))
        (Nat.zero_le _) le_rfl (hw_nn m ω) (ih (by omega)) z
  -- Step bound for moving from `S_step j` to `S_step (j + 1)` over `0 → b_end`:
  have hstep_esc : ∀ j ≤ 2 * r, ∀ b_end ≤ nS d L K,
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ((∑ z : Tor d L, w j ω z) -
          ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (S_step (j + 1)) 0 b_end (w j ω) z)) ≤
      ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := by
    intro j hj b_end hb_end
    have hpt : ∀ ω : Cfg d L K,
        (∑ z : Tor d L, w j ω z) -
          (∑ z : Tor d L, killedFwd d L K hd pE {0} ω (S_step (j + 1)) 0 b_end (w j ω) z) ≤
        ∑ x ∈ S_step j,
          (1 - ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z) := fun ω => by
      have hw_rep : w j ω = fun z => ∑ x ∈ S_step j, w j ω x * deltaT d L x z := by
        funext z
        by_cases hz : z ∈ S_step j
        · rw [Finset.sum_eq_single z]
          · simp [deltaT]
          · intro x _ hne; simp [deltaT, Ne.symm hne]
          · intro h; exact absurd hz h
        · rw [hw_supp j ω z hz]
          symm; refine Finset.sum_eq_zero fun x hx => ?_
          have hne : z ≠ x := fun h => hz (h ▸ hx)
          simp [deltaT, hne]
      have hsum_w : (∑ z : Tor d L, w j ω z) = ∑ x ∈ S_step j, w j ω x := by
        symm; exact Finset.sum_subset (Finset.subset_univ _) fun z _ hz => hw_supp j ω z hz
      have hlin : (∑ z : Tor d L, killedFwd d L K hd pE {0} ω (S_step (j + 1)) 0 b_end (w j ω) z) =
          ∑ x ∈ S_step j, w j ω x *
            (∑ z : Tor d L, killedFwd d L K hd pE {0} ω (S_step (j + 1)) 0 b_end (deltaT d L x) z) := by
        have h1 : ∀ z : Tor d L, killedFwd d L K hd pE {0} ω (S_step (j + 1)) 0 b_end (w j ω) z =
            ∑ x ∈ S_step j, w j ω x * killedFwd d L K hd pE {0} ω (S_step (j + 1)) 0 b_end (deltaT d L x) z := by
          intro z; conv_lhs => rw [hw_rep]
          exact killedFwd_linear_sum hd pE {0} ω (S_step (j + 1)) (Nat.zero_le _) hb_end (S_step j) (w j ω) z
        simp_rw [h1]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [hsum_w, hlin, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx_le1 : w j ω x ≤ 1 :=
        (Finset.single_le_sum (fun z _ => hw_nn j ω z) (Finset.mem_univ x)).trans (hw_sum_le j ω)
      have hball_sub : ballT d L x (A₁ : ℝ) ⊆ S_step (j + 1) := fun y hy => by
        have h1 : rhoT y x ≤ (A₁ : ℝ) := (Finset.mem_filter.mp hy).2
        have h2 : rhoT x 0 ≤ ((j * A₁ : ℕ) : ℝ) := (Finset.mem_filter.mp hx).2
        have htri := rhoT_triangle y x 0
        have hadd : ((j * A₁ : ℕ) : ℝ) + (A₁ : ℝ) = (((j + 1) * A₁ : ℕ) : ℝ) := by push_cast; ring
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by linarith⟩
      have hmono : (∑ z : Tor d L, killedFwd d L K hd pE {0} ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z) ≤
          ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (S_step (j + 1)) 0 b_end (deltaT d L x) z :=
        Finset.sum_le_sum fun z _ =>
          killedFwd_mono_set_vec hd hp0 hp1 {0} ω hball_sub (Nat.zero_le _) hb_end
            (fun u => by unfold deltaT; split_ifs <;> norm_num) (fun _ => le_rfl) z
      have hrem_nn : 0 ≤ 1 - ∑ z : Tor d L,
          killedFwd d L K hd pE {0} ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z := by
        have hs1 := killedFwd_sum_le d L K hd hp0 hp1 {0} ω (ballT d L x (A₁ : ℝ)) (Nat.zero_le _) hb_end
          (v := deltaT d L x) (fun u => by unfold deltaT; split_ifs <;> norm_num)
        have hd1 : (∑ u : Tor d L, deltaT d L x u) = 1 := by unfold deltaT; simp
        linarith
      calc w j ω x - w j ω x * ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (S_step (j + 1)) 0 b_end (deltaT d L x) z
          = w j ω x * (1 - ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (S_step (j + 1)) 0 b_end (deltaT d L x) z) := by ring
        _ ≤ w j ω x * (1 - ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z) :=
            mul_le_mul_of_nonneg_left (by linarith) (hw_nn j ω x)
        _ ≤ 1 * (1 - ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z) :=
            mul_le_mul_of_nonneg_right hx_le1 hrem_nn
        _ = 1 - ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z := one_mul _
    have hcard_le : ((S_step j).card : ℝ) ≤ ((2 * A_n + 1 : ℕ) : ℝ) ^ d := by
      have h1 : (S_step j).card ≤ S_n.card := Finset.card_le_card (hS_sub j (by omega))
      have h2 := h1.trans (card_ballT_zero_le d L A_n)
      exact_mod_cast h2
    calc (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ((∑ z : Tor d L, w j ω z) -
              ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (S_step (j + 1)) 0 b_end (w j ω) z))
        ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ∑ x ∈ S_step j,
              (1 - ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hcfg_nn ω)
      _ = ∑ x ∈ S_step j, ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            (1 - ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ _x ∈ S_step j, (2 * Real.exp (-P.c_kp * β)) :=
          Finset.sum_le_sum fun x _ =>
            (P.hEscBounds L K A₁ {0} x hL2 hβ hA₁ hK2A hp0 hp_ub hq0 hq1 (Nat.zero_le _) hb_end).1
      _ = ((S_step j).card : ℝ) * (2 * Real.exp (-P.c_kp * β)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
  -- Telescope from `0` to `2 * r` full laps plus the fractional lap `0 → k * nE`:
  have htele : ∀ ω : Cfg d L K,
      1 - (∑ z : Tor d L,
        killedFwd d L K hd pE {0} ω S_n 0 (k.val * nE d L)
          ((killedFwd d L K hd pE {0} ω S_n 0 (nS d L K))^[2 * r] (deltaT d L 0)) z) ≤
      (∑ j ∈ Finset.range (2 * r),
        ((∑ z : Tor d L, w j ω z) - ∑ z : Tor d L, w (j + 1) ω z)) +
      ((∑ z : Tor d L, w (2 * r) ω z) -
        ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (S_step (2 * r + 1)) 0 (k.val * nE d L) (w (2 * r) ω) z) := fun ω => by
    have hsum_tele : (∑ j ∈ Finset.range (2 * r), ((∑ z : Tor d L, w j ω z) - ∑ z : Tor d L, w (j + 1) ω z)) =
        (∑ z : Tor d L, w 0 ω z) - ∑ z : Tor d L, w (2 * r) ω z := by
      have h := Finset.sum_range_sub' (fun j => ∑ z : Tor d L, w j ω z) (2 * r)
      exact h
    have hw0 : (∑ z : Tor d L, w 0 ω z) = 1 := by simp [w, multiStepKill, deltaT]
    have hlast_le : (∑ z : Tor d L,
          killedFwd d L K hd pE {0} ω (S_step (2 * r + 1)) 0 (k.val * nE d L) (w (2 * r) ω) z) ≤
        ∑ z : Tor d L, killedFwd d L K hd pE {0} ω S_n 0 (k.val * nE d L)
          ((killedFwd d L K hd pE {0} ω S_n 0 (nS d L K))^[2 * r] (deltaT d L 0)) z :=
      Finset.sum_le_sum fun z _ =>
        killedFwd_mono_set_vec hd hp0 hp1 {0} ω (hS_sub (2 * r + 1) le_rfl)
          (Nat.zero_le _) hmk_le (hw_nn (2 * r) ω) (hw_le_iter (2 * r) le_rfl ω) z
    rw [hsum_tele, hw0]; linarith
  calc (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          (1 - ∑ z : Tor d L,
            killedFwd d L K hd pE {0} ω S_n 0 (k.val * nE d L)
              ((killedFwd d L K hd pE {0} ω S_n 0 (nS d L K))^[2 * r] (deltaT d L 0)) z))
      ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ((∑ j ∈ Finset.range (2 * r),
              ((∑ z : Tor d L, w j ω z) - ∑ z : Tor d L, w (j + 1) ω z)) +
           ((∑ z : Tor d L, w (2 * r) ω z) -
              ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (S_step (2 * r + 1)) 0 (k.val * nE d L) (w (2 * r) ω) z)) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (htele ω) (hcfg_nn ω)
    _ = (∑ j ∈ Finset.range (2 * r),
          ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ((∑ z : Tor d L, w j ω z) - ∑ z : Tor d L, w (j + 1) ω z)) +
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ((∑ z : Tor d L, w (2 * r) ω z) -
            ∑ z : Tor d L, killedFwd d L K hd pE {0} ω (S_step (2 * r + 1)) 0 (k.val * nE d L) (w (2 * r) ω) z)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ (∑ _j ∈ Finset.range (2 * r), ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β))) +
        ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := by
        exact add_le_add
          (Finset.sum_le_sum fun j hj => hstep_esc j (by have := Finset.mem_range.mp hj; omega) (nS d L K) le_rfl)
          (hstep_esc (2 * r) le_rfl (k.val * nE d L) hmk_le)
    _ = ((2 * r + 1 : ℕ) : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-! ## Section 3: Markov Bound for `≥ K/2` Good Slices & §7.1 Delayed Return Bound -/

private lemma prob_not_goodHalf_le {d L K : ℕ} [NeZero L]
    (hK : 1 ≤ K) {pE q P_bad : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (isGood : Cfg d L K → ℕ → Prop) [∀ ω, DecidablePred (isGood ω)]
    (hbad : ∀ k < K, (∑ ω : Cfg d L K, if ¬ isGood ω k then cfgMass d L K pE q ω else 0) ≤ P_bad) :
    (∑ ω : Cfg d L K,
      if ¬ ((K / 2 : ℕ) ≤ ((Finset.range K).filter (isGood ω)).card) then cfgMass d L K pE q ω else 0) ≤
      2 * P_bad := by
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmarkov : ((K : ℝ) / 2) *
      (∑ ω : Cfg d L K,
        if ¬ ((K / 2 : ℕ) ≤ ((Finset.range K).filter (isGood ω)).card) then cfgMass d L K pE q ω else 0) ≤
      (K : ℝ) * P_bad := by
    rw [Finset.mul_sum]
    calc (∑ ω : Cfg d L K, ((K : ℝ) / 2) *
            (if ¬ ((K / 2 : ℕ) ≤ ((Finset.range K).filter (isGood ω)).card) then cfgMass d L K pE q ω else 0))
        ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ∑ k ∈ Finset.range K, if ¬ isGood ω k then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hgood : (K / 2 : ℕ) ≤ ((Finset.range K).filter (isGood ω)).card
          · simp only [hgood, not_true_eq_false, ↓reduceIte, mul_zero]
            exact mul_nonneg (hcfg_nn ω) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          · simp only [hgood, not_false_eq_true, ↓reduceIte]
            have hcomp : ((Finset.range K).filter (isGood ω)).card +
                ((Finset.range K).filter (fun k => ¬ isGood ω k)).card = K := by
              rw [← Finset.card_union_of_disjoint
                (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
              have hunion : (Finset.range K).filter (isGood ω) ∪
                  (Finset.range K).filter (fun k => ¬ isGood ω k) = Finset.range K := by
                ext k; simp only [Finset.mem_union, Finset.mem_filter]; tauto
              rw [hunion, Finset.card_range]
            have hge : (K : ℝ) / 2 ≤ (((Finset.range K).filter (fun k => ¬ isGood ω k)).card : ℝ) := by
              have hnat : K ≤ 2 * ((Finset.range K).filter (fun k => ¬ isGood ω k)).card := by omega
              have hr : (K : ℝ) ≤ 2 * (((Finset.range K).filter (fun k => ¬ isGood ω k)).card : ℝ) := by
                exact_mod_cast hnat
              linarith
            have hsum_eq : (∑ k ∈ Finset.range K, if ¬ isGood ω k then (1 : ℝ) else 0) =
                (((Finset.range K).filter (fun k => ¬ isGood ω k)).card : ℝ) := by
              rw [Finset.sum_boole]
            rw [hsum_eq, mul_comm ((K : ℝ) / 2)]
            exact mul_le_mul_of_nonneg_left hge (hcfg_nn ω)
      _ = ∑ k ∈ Finset.range K, ∑ ω : Cfg d L K,
            if ¬ isGood ω k then cfgMass d L K pE q ω else 0 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      _ ≤ ∑ _k ∈ Finset.range K, P_bad :=
          Finset.sum_le_sum fun k hk => hbad k (Finset.mem_range.mp hk)
      _ = (K : ℝ) * P_bad := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right hmarkov (inv_nonneg.mpr hKpos.le),
    show ((K : ℝ) / 2) * (∑ ω : Cfg d L K,
        if ¬ ((K / 2 : ℕ) ≤ ((Finset.range K).filter (isGood ω)).card) then cfgMass d L K pE q ω else 0) * (K : ℝ)⁻¹ =
      (1 / 2 : ℝ) * (∑ ω : Cfg d L K,
        if ¬ ((K / 2 : ℕ) ≤ ((Finset.range K).filter (isGood ω)).card) then cfgMass d L K pE q ω else 0) by
      field_simp [hKpos.ne'],
    show (K : ℝ) * P_bad * (K : ℝ)⁻¹ = P_bad by field_simp [hKpos.ne']]

private lemma avg_sqrt_le_sqrt_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ((s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.sqrt (c * f i)) ≤
      Real.sqrt (c * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f i)) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => Real.sqrt (c * f i))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq_eq : (∑ i ∈ s, Real.sqrt (c * f i) ^ 2) = c * ∑ i ∈ s, f i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg hc (hf i hi))
  rw [hsq_eq] at hcs
  have hLHS_nn : 0 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.sqrt (c * f i) :=
    mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hLHS_nn]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, inv_pow, ← mul_assoc]
  have hdiv : ((s.card : ℝ) ^ 2)⁻¹ * (∑ i ∈ s, Real.sqrt (c * f i)) ^ 2 ≤
      ((s.card : ℝ) ^ 2)⁻¹ * ((s.card : ℝ) * (c * ∑ i ∈ s, f i)) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have hrhs : ((s.card : ℝ) ^ 2)⁻¹ * ((s.card : ℝ) * (c * ∑ i ∈ s, f i)) =
      c * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f i) := by field_simp [hcard_pos.ne']
  linarith

/-- Per-slice duality bound for the `(2*r+1)`-lap delayed return at a fixed slice `k ∈ midWindow K`. -/
private lemma delayed_return_per_slice {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d)
    (P : DiscreteCoreParams d hd3) {β pE q : ℝ} (r A₁ : ℕ)
    (hL2 : 2 ≤ L) (hK100 : 100 ≤ K) (hβ1 : 1 ≤ β) (hr : 1 ≤ r)
    (hA₁_ge : P.C_kp * β ≤ (A₁ : ℝ)) (hK2A₁ : 2 * A₁ ^ 2 ≤ K)
    (hAn_nash : P.A_nash ≤ (((2 * r + 1) * A₁ : ℕ) : ℝ))
    (hAn_flow : P.A_flow_min ≤ (((2 * r + 1) * A₁ : ℕ) : ℝ))
    (hL_An : 100 * ((((2 * r + 1) * A₁ : ℕ) : ℝ) + 1) ≤ (L : ℝ))
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100) (hp1' : pE ≤ 1)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_ub : pE ≤ β / (K : ℝ)) (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hp_le_p0 : β ^ (-(9 : ℝ) / 10) ≤ P.p₀_sp)
    (hSparse : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, by omega⟩
        then cfgMass d L K pE q ω else 0) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F_T.card)
    (k : ℕ) (hk_lt : k < K) :
    let hd : 0 < d := by omega
    let hTne : ({0} : Finset (Tor d L)).Nonempty := Finset.singleton_nonempty 0
    let A_n : ℕ := (2 * r + 1) * A₁
    let P_irreg : ℝ := P.C_sp * (A_n : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
      P.C_sp * Real.exp (-P.c_sp * (A_n : ℝ) ^ P.ξ_sp)
    let g : Cfg d L K → Tor d L → ℝ := fun ω => gExp d L K hd hp0 hp1' hq0 hq1 {0} hTne ω
    let N_val : ℝ := ∑ ω : Cfg d L K, cfgMass d L K pE q ω * ipT d L (g ω) (g ω)
    let E_k : ℝ := ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      if isBellFreeSlice d L K hd ω k then
        dirForm d L (blockedSlice d L K hd {0} ω ⟨k, hk_lt⟩)
          (Y_bwd d L K hd hp0 hp1' hq0 hq1 {0} hTne ω k)
      else 0
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      ipT d L ((cycleMat d L K hd pE {0} ω ^ (2 * r + 1)).mulVec (deltaT d L 0)) (g ω)) ≤
      ((2 * r + 1 : ℕ) : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) +
      3 * (nE d L : ℝ) * (β / (K : ℝ)) + 3 * P_irreg +
      Real.sqrt ((P.C_flow * ((r : ℝ) * β) ^ ((1 : ℝ) - (d : ℝ) / 2)) * E_k) +
      P.C_flow * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_val := by
  have hd : 0 < d := by omega
  have hKpos_nat : 0 < K := by omega
  have hβ_pos : 0 < β := by linarith
  have hTne : ({0} : Finset (Tor d L)).Nonempty := Finset.singleton_nonempty 0
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω :=
    cfgMass_nonneg d L K hp0 hp1' hq0.le hq1.le
  set A_n : ℕ := (2 * r + 1) * A₁
  set P_irreg : ℝ := P.C_sp * (A_n : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
    P.C_sp * Real.exp (-P.c_sp * (A_n : ℝ) ^ P.ξ_sp)
  set S_n : Finset (Tor d L) := ballT d L 0 (A_n : ℝ)
  set g : Cfg d L K → Tor d L → ℝ := fun ω => gExp d L K hd hp0 hp1' hq0 hq1 {0} hTne ω
  set N_val : ℝ := ∑ ω : Cfg d L K, cfgMass d L K pE q ω * ipT d L (g ω) (g ω)
  set kf : Fin K := ⟨k, hk_lt⟩
  set mk : ℕ := k * nE d L
  have hmk_le : mk ≤ nS d L K := Nat.mul_le_mul_right _ (le_of_lt hk_lt)
  let x0 : Fin 1 → Lat d := fun _ => 0
  have hx0_inj : Function.Injective (fun j : Fin 1 => red L (x0 j)) := fun a b _ => Subsingleton.elim a b
  have hred0 : ∀ j : Fin 1, red L (x0 j) = 0 := fun _ => by funext i; simp [x0, red]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  set s_rad : ℝ := Real.sqrt ((r : ℝ) * β)
  have hrβ_ge1 : 1 ≤ (r : ℝ) * β := one_le_mul_of_one_le_of_one_le hr_ge1 hβ1
  have hs_ge1 : 1 ≤ s_rad := by
    dsimp only [s_rad]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hrβ_ge1
  have hs_le_An : s_rad ≤ (A_n : ℝ) := by
    have h1 : s_rad ≤ (r : ℝ) * β := by
      dsimp only [s_rad]; rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith only [hrβ_ge1]⟩
    have h2 : (r : ℝ) * β ≤ (A_n : ℝ) := by
      have h3 : (r : ℝ) * (P.C_kp * β) ≤ ((2 * r + 1 : ℕ) : ℝ) * (A₁ : ℝ) := by
        have hrle : (r : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (show r ≤ 2 * r + 1 by omega)
        exact mul_le_mul hrle hA₁_ge (by have := P.hCkp; positivity) (by positivity)
      have h4 : (r : ℝ) * β ≤ (r : ℝ) * (P.C_kp * β) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hβ_pos.le P.hCkp) hr_pos.le
      have h5 : ((2 * r + 1 : ℕ) : ℝ) * (A₁ : ℝ) = (A_n : ℝ) := by dsimp only [A_n]; push_cast; ring
      linarith
    exact h1.trans h2
  let isGoodSlice : Cfg d L K → ℕ → Prop := fun ω j =>
    ∃ hj : j < K, isBellFreeSlice d L K hd ω j ∧
      ∀ z : Lat d, rho z 0 ≤ 11 * (A_n : ℝ) →
        ((liftBlocked d L 0 (blockedSlice d L K hd {0} ω ⟨j, hj⟩)).filter
          (fun y => rho y z ≤ (P.M_nash : ℝ))).card < 2 * d
  let goodHalf : Cfg d L K → Prop := fun ω =>
    (K / 2 : ℕ) ≤ ((Finset.range K).filter (isGoodSlice ω)).card
  have hbad_half : (∑ ω : Cfg d L K, if ¬ goodHalf ω then cfgMass d L K pE q ω else 0) ≤
      2 * ((nE d L : ℝ) * (β / (K : ℝ)) + P_irreg) := by
    dsimp only [goodHalf]
    refine prob_not_goodHalf_le hKpos_nat hp0 hp1' hq0.le hq1.le isGoodSlice fun j hj => ?_
    have hbf := (prob_not_bellFreeSlice_le d L K hd hp0 hp1' hq0.le hq1.le ⟨j, hj⟩).trans
      (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _))
    have hirr := (P.hSliceDual L K 1 (pE := pE) (q := q) (p := β ^ (-(9 : ℝ) / 10))
      (A := (A_n : ℝ)) (s := s_rad) {0} x0 ⟨j, hj⟩ hKpos_nat hp0 hp1' hq0.le hq1.le
      (Real.rpow_nonneg hβ_pos.le _) hp_le_p0 hAn_flow hs_ge1 hs_le_An hL_An hx0_inj hSparse).1 ⟨0, by omega⟩
    have hunion : (∑ ω : Cfg d L K, if ¬ isGoodSlice ω j then cfgMass d L K pE q ω else 0) ≤
        (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω j then cfgMass d L K pE q ω else 0) +
        (∑ ω : Cfg d L K,
          if ¬ (∀ z : Lat d, rho z 0 ≤ 11 * (A_n : ℝ) →
            ((liftBlocked d L 0 (blockedSlice d L K hd {0} ω ⟨j, hj⟩)).filter
              (fun w => rho w z ≤ (P.M_nash : ℝ))).card < 2 * d)
          then cfgMass d L K pE q ω else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with hg h1 h2 <;> first | linarith [hcfg_nn ω] | exact absurd ⟨hj, by tauto, by tauto⟩ hg
    have hbf' : (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω j then cfgMass d L K pE q ω else 0) ≤
        (nE d L : ℝ) * (β / (K : ℝ)) := hbf
    have hirr' : (∑ ω : Cfg d L K,
        if ¬ (∀ z : Lat d, rho z 0 ≤ 11 * (A_n : ℝ) →
          ((liftBlocked d L 0 (blockedSlice d L K hd {0} ω ⟨j, hj⟩)).filter
            (fun w => rho w z ≤ (P.M_nash : ℝ))).card < 2 * d)
        then cfgMass d L K pE q ω else 0) ≤ P_irreg := by
      dsimp only [P_irreg]; exact hirr
    exact hunion.trans (add_le_add hbf' hirr')
  let v_raw : Cfg d L K → Tor d L → ℝ := fun ω =>
    killedFwd d L K hd pE {0} ω S_n 0 mk
      ((killedFwd d L K hd pE {0} ω S_n 0 (nS d L K))^[2 * r] (deltaT d L 0))
  let v_trunc : Cfg d L K → Fin 1 → Tor d L → ℝ := fun ω _ z =>
    if goodHalf ω then v_raw ω z else 0
  let Y_k : Cfg d L K → Tor d L → ℝ := fun ω =>
    Y_bwd d L K hd hp0 hp1' hq0 hq1 {0} hTne ω k
  have hvraw_nn : ∀ ω z, 0 ≤ v_raw ω z := fun ω z =>
    killedFwd_nonneg d L K hd hp0 hp1' {0} ω S_n (Nat.zero_le _) hmk_le
      (killedFwd_multilap_nonneg hd hp0 hp1' {0} ω S_n (2 * r) 0) z
  have hvraw_sum : ∀ ω, (∑ z : Tor d L, v_raw ω z) ≤ 1 := fun ω =>
    (killedFwd_sum_le d L K hd hp0 hp1' {0} ω S_n (Nat.zero_le _) hmk_le
      (killedFwd_multilap_nonneg hd hp0 hp1' {0} ω S_n (2 * r) 0)).trans
      (killedFwd_multilap_sum_le hd hp0 hp1' {0} ω S_n (2 * r) 0)
  have hpt_ω : ∀ ω : Cfg d L K,
      ipT d L ((cycleMat d L K hd pE {0} ω ^ (2 * r + 1)).mulVec (deltaT d L 0)) (g ω) ≤
        (1 - ∑ z : Tor d L, v_raw ω z) +
        (if ¬ isBellFreeSlice d L K hd ω k then (1 : ℝ) else 0) +
        (if ¬ goodHalf ω then (1 : ℝ) else 0) +
        (if isBellFreeSlice d L K hd ω k then ∑ i : Fin 1, ipT d L (v_trunc ω i) (Y_k ω) else 0) := fun ω => by
    set u_full : Tor d L → ℝ :=
      (matRange d L K hd pE {0} ω 0 mk).mulVec ((cycleMat d L K hd pE {0} ω ^ (2 * r)).mulVec (deltaT d L 0))
    have hip_split : ipT d L ((cycleMat d L K hd pE {0} ω ^ (2 * r + 1)).mulVec (deltaT d L 0)) (g ω) =
        ipT d L u_full (Y_k ω) := by
      have hfac : cycleMat d L K hd pE {0} ω =
          matRange d L K hd pE {0} ω mk (nS d L K) * matRange d L K hd pE {0} ω 0 mk :=
        (matRange_mul d L K hd pE {0} ω (Nat.zero_le _) hmk_le le_rfl).symm
      have h1 : (cycleMat d L K hd pE {0} ω ^ (2 * r + 1)).mulVec (deltaT d L 0) =
          (matRange d L K hd pE {0} ω mk (nS d L K)).mulVec u_full := by
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        dsimp only [u_full]
        generalize (cycleMat d L K hd pE {0} ω ^ (2 * r)).mulVec (deltaT d L 0) = v_cur
        rw [hfac, ← Matrix.mulVec_mulVec]
      rw [h1, ipT_mulVec_adj]
      have hYeq : (matRange d L K hd pE {0} ω mk (nS d L K)).transpose.mulVec (g ω) = Y_k ω := by
        dsimp only [Y_k, Y_bwd, g, mk]
      rw [hYeq]
    have hv_le_u : ∀ z : Tor d L, v_raw ω z ≤ u_full z := fun z => by
      have h1 := killedFwd_le_matRange d L K hd hp0 hp1' {0} ω S_n (Nat.zero_le _) hmk_le
        (killedFwd_multilap_nonneg hd hp0 hp1' {0} ω S_n (2 * r) 0) z
      have h2 : (matRange d L K hd pE {0} ω 0 mk).mulVec
            ((killedFwd d L K hd pE {0} ω S_n 0 (nS d L K))^[2 * r] (deltaT d L 0)) z ≤ u_full z :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (killedFwd_multilap_le_cycleMat_pow hd hp0 hp1' {0} ω S_n (2 * r) 0 w)
          (matRange_nonneg d L K hd hp0 hp1' {0} ω (Nat.zero_le _) hmk_le z w)
      exact h1.trans h2
    have hu_sum : (∑ z : Tor d L, u_full z) = 1 := by
      dsimp only [u_full]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      have hcol : ∀ w : Tor d L, ∑ z : Tor d L, matRange d L K hd pE {0} ω 0 mk z w = 1 := fun w =>
        matRange_col_sum d L K hd pE {0} ω (Nat.zero_le _) hmk_le w
      simp_rw [← Finset.sum_mul, hcol, one_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, cycleMat_pow_col_sum hd pE {0} ω (2 * r), one_mul]
      simp [deltaT]
    have hY_bd : ∀ z, 0 ≤ Y_k ω z ∧ Y_k ω z ≤ 1 := fun z =>
      Y_bwd_bounds d L K hd hp0 hp1' hq0 hq1 {0} hTne ω (le_of_lt hk_lt) z
    have hdiff : ipT d L u_full (Y_k ω) - ipT d L (v_raw ω) (Y_k ω) ≤ 1 - ∑ z : Tor d L, v_raw ω z := by
      unfold ipT; rw [← Finset.sum_sub_distrib, ← hu_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      have h1 : u_full z * Y_k ω z - v_raw ω z * Y_k ω z = (u_full z - v_raw ω z) * Y_k ω z := by ring
      rw [h1]
      exact mul_le_of_le_one_right (by linarith [hv_le_u z]) (hY_bd z).2
    have hv_ip_le1 : ipT d L (v_raw ω) (Y_k ω) ≤ 1 := by
      unfold ipT
      calc (∑ z : Tor d L, v_raw ω z * Y_k ω z) ≤ ∑ z : Tor d L, v_raw ω z * 1 :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hY_bd z).2 (hvraw_nn ω z)
        _ = ∑ z : Tor d L, v_raw ω z := by simp
        _ ≤ 1 := hvraw_sum ω
    rw [hip_split]
    by_cases hbf : isBellFreeSlice d L K hd ω k
    · by_cases hgh : goodHalf ω
      · simp only [hbf, hgh, not_true_eq_false, ↓reduceIte, add_zero, Finset.univ_unique,
          Finset.sum_singleton, v_trunc]
        linarith
      · simp only [hbf, hgh, not_false_eq_true, not_true_eq_false, ↓reduceIte, add_zero,
          Finset.univ_unique, Finset.sum_singleton, v_trunc]
        have hzero : ipT d L (fun _ => (0 : ℝ)) (Y_k ω) = 0 := by unfold ipT; simp
        rw [hzero]; linarith
    · simp only [hbf, not_false_eq_true, ↓reduceIte, add_zero]
      have hgh_nn : (0 : ℝ) ≤ if ¬ goodHalf ω then 1 else 0 := by split_ifs <;> norm_num
      linarith
  have hvt_pt : ∀ ω (i : Fin 1) z, isBellFreeSlice d L K hd ω k →
      v_trunc ω i z ≤ P.C_dec * s_rad ^ (-(d : ℝ)) := fun ω _ z _ => by
    dsimp only [v_trunc]
    have hpow : s_rad ^ (-(d : ℝ)) = ((r : ℝ) * β) ^ (-(d : ℝ) / 2) := by
      dsimp only [s_rad]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    rw [hpow]
    split_ifs with hgh
    · by_cases hzS : z ∈ S_n
      · have h0S : (0 : Tor d L) ∈ S_n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rhoT_self]⟩
        have h0B : (0 : Tor d L) ∉ blockedAt d L K hd {0} ω 0 :=
          Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd {0} ω) (Finset.mem_singleton_self 0)
        have hgh_cl : (K / 2 : ℕ) ≤
            ((Finset.range K).filter (fun k_s =>
              ∃ hk_s : k_s < K, isBellFreeSlice d L K hd ω k_s ∧
                ∀ z : Lat d, rho z 0 ≤ 11 * (A_n : ℝ) →
                  ((liftBlocked d L 0 (blockedSlice d L K hd {0} ω ⟨k_s, hk_s⟩)).filter
                    (fun y => rho y z ≤ (P.M_nash : ℝ))).card < 2 * d)).card := by
          convert hgh using 2
        have hred00 : red L (0 : Lat d) = 0 := by funext i; simp [red]
        have hmp := P.hMultiPtwise L K {0} ω 0 (A_n : ℝ) r hβ1 hr hAn_nash hL_An hK100
          hp0 hp1 hp_small hp_lb hgh_cl kf 0 z
          (by rwa [hred00]) (by rwa [hred00]) h0B
        rw [hred00] at hmp
        exact hmp
      · dsimp only [v_raw]
        rw [killedFwd_support d L K hd pE {0} ω S_n (Nat.zero_le _) hmk_le _ hzS]
        have := P.hCdec; positivity
    · have := P.hCdec; positivity
  have hvt_B : ∀ ω (i : Fin 1) z, z ∈ blockedSlice d L K hd {0} ω kf → v_trunc ω i z = 0 := fun ω _ z hz => by
    dsimp only [v_trunc]; split_ifs
    · have h0B : (0 : Tor d L) ∉ blockedAt d L K hd {0} ω 0 :=
        Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd {0} ω) (Finset.mem_singleton_self 0)
      exact killedFwd_zero_on_blocked d L K hd hL2 pE {0} ω S_n (Nat.zero_le _) hmk_le
        (killedFwd_multilap_zero_on_blocked hd hL2 pE {0} ω S_n (2 * r) h0B) z hz
    · rfl
  have hvt_out : ∀ ω (i : Fin 1) z, (A_n : ℝ) < rhoT z (red L (x0 i)) → v_trunc ω i z = 0 := fun ω i z hz => by
    dsimp only [v_trunc]; split_ifs
    · have hnotS : z ∉ S_n := fun hm => (not_le.mpr (by rwa [hred0 i] at hz)) (Finset.mem_filter.mp hm).2
      exact killedFwd_support d L K hd pE {0} ω S_n (Nat.zero_le _) hmk_le _ hnotS
    · rfl
  obtain ⟨J_tot, _, hDual_k, _, _, hJ_bd⟩ :=
    (P.hSliceDual L K 1 (pE := pE) (q := q) (p := β ^ (-(9 : ℝ) / 10))
      (A := (A_n : ℝ)) (s := s_rad) {0} x0 kf hKpos_nat hp0 hp1' hq0.le hq1.le
      (Real.rpow_nonneg hβ_pos.le _) hp_le_p0 hAn_flow hs_ge1 hs_le_An hL_An hx0_inj hSparse).2
      v_trunc (fun ω => isBellFreeSlice d L K hd ω k)
      (fun ω _ z => by dsimp only [v_trunc]; split_ifs; exact hvraw_nn ω z; exact le_rfl)
      (fun ω _ => by dsimp only [v_trunc]; split_ifs; exact hvraw_sum ω; simp)
      hvt_pt hvt_B hvt_out Y_k (fun ω z => Y_bwd_bounds d L K hd hp0 hp1' hq0 hq1 {0} hTne ω (le_of_lt hk_lt) z)
  have hJ_le_cap : J_tot ≤ P.C_flow * ((r : ℝ) * β) ^ ((1 : ℝ) - (d : ℝ) / 2) := by
    have hpow : s_rad ^ ((2 : ℝ) - (d : ℝ)) = ((r : ℝ) * β) ^ ((1 : ℝ) - (d : ℝ) / 2) := by
      dsimp only [s_rad]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    simpa [hpow] using hJ_bd
  have hE_nn : 0 ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      if isBellFreeSlice d L K hd ω k then
        dirForm d L (blockedSlice d L K hd {0} ω kf) (Y_k ω)
      else 0 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hcfg_nn ω) (by split_ifs; exact dirForm_nonneg d L _ _; exact le_rfl)
  have hNY_le : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBellFreeSlice d L K hd ω k then ipT d L (Y_k ω) (Y_k ω) else 0) ≤ N_val := by
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hcfg_nn ω)
    split_ifs
    · exact ipT_Y_bwd_le d L K hd hL2 hp0 hp1' hq0 hq1 {0} hTne ω (le_of_lt hk_lt)
    · exact Finset.sum_nonneg fun z _ => mul_self_nonneg _
  have hEsc_k := killedFwd_multilap_escape_le hd3 P r A₁ kf hL2 hβ1 hA₁_ge hK2A₁
    hp0 hp1' hp_ub hq0.le hq1.le
  have hbf_k := (prob_not_bellFreeSlice_le d L K hd hp0 hp1' hq0.le hq1.le kf).trans
    (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _))
  have hsum_lhs : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ipT d L ((cycleMat d L K hd pE {0} ω ^ (2 * r + 1)).mulVec (deltaT d L 0)) (g ω)) ≤
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (1 - ∑ z : Tor d L, v_raw ω z)) +
      (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω k then cfgMass d L K pE q ω else 0) +
      (∑ ω : Cfg d L K, if ¬ goodHalf ω then cfgMass d L K pE q ω else 0) +
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBellFreeSlice d L K hd ω k then ∑ i : Fin 1, ipT d L (v_trunc ω i) (Y_k ω) else 0) := by
    calc _ ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ((1 - ∑ z : Tor d L, v_raw ω z) +
             (if ¬ isBellFreeSlice d L K hd ω k then (1 : ℝ) else 0) +
             (if ¬ goodHalf ω then (1 : ℝ) else 0) +
             (if isBellFreeSlice d L K hd ω k then ∑ i : Fin 1, ipT d L (v_trunc ω i) (Y_k ω) else 0)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt_ω ω) (hcfg_nn ω)
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1; congr 1
          · congr 1; refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          · refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  rw [Nat.cast_one, one_mul, mul_one] at hDual_k
  have hsqrt1 : Real.sqrt (J_tot * (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBellFreeSlice d L K hd ω k then dirForm d L (blockedSlice d L K hd {0} ω kf) (Y_k ω) else 0)) ≤
      Real.sqrt ((P.C_flow * ((r : ℝ) * β) ^ ((1 : ℝ) - (d : ℝ) / 2)) *
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFreeSlice d L K hd ω k then dirForm d L (blockedSlice d L K hd {0} ω kf) (Y_k ω) else 0)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hJ_le_cap hE_nn)
  have hsqrt2 : P.C_flow * (L : ℝ) ^ (-(d : ℝ) / 2) *
        Real.sqrt (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFreeSlice d L K hd ω k then ipT d L (Y_k ω) (Y_k ω) else 0) ≤
      P.C_flow * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_val :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNY_le) (by have := P.hCflow; positivity)
  have hfinal : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ipT d L ((cycleMat d L K hd pE {0} ω ^ (2 * r + 1)).mulVec (deltaT d L 0)) (g ω)) ≤
      ((2 * r + 1 : ℕ) : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) +
      3 * (nE d L : ℝ) * (β / (K : ℝ)) + 3 * P_irreg +
      Real.sqrt ((P.C_flow * ((r : ℝ) * β) ^ ((1 : ℝ) - (d : ℝ) / 2)) *
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFreeSlice d L K hd ω k then dirForm d L (blockedSlice d L K hd {0} ω kf) (Y_k ω) else 0)) +
      P.C_flow * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_val := by
    have hbf_k' : (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω k then cfgMass d L K pE q ω else 0) ≤
        (nE d L : ℝ) * (β / (K : ℝ)) := hbf_k
    have hEsc_k' : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * (1 - ∑ z : Tor d L, v_raw ω z)) ≤
        ((2 * r + 1 : ℕ) : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := hEsc_k
    have hDual_k' : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFreeSlice d L K hd ω k then ∑ i : Fin 1, ipT d L (v_trunc ω i) (Y_k ω) else 0) ≤
        P_irreg +
        Real.sqrt (J_tot * (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFreeSlice d L K hd ω k then dirForm d L (blockedSlice d L K hd {0} ω kf) (Y_k ω) else 0)) +
        P.C_flow * (L : ℝ) ^ (-(d : ℝ) / 2) *
          Real.sqrt (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            if isBellFreeSlice d L K hd ω k then ipT d L (Y_k ω) (Y_k ω) else 0) := hDual_k
    linarith [hsum_lhs, hEsc_k', hbf_k', hbad_half, hDual_k', hsqrt1, hsqrt2]
  exact hfinal

/-- **§7.1 Delayed Return Bound (Eq. (21))**:
For `C_del := √(6 * P.C_flow * C_ret)` (independent of `r, δ, β, q, L, K`), for every `r ≥ 1`
and `δ > 0`, for sufficiently large `β`, then `L`, then `K`:
`E[⟨K^{2*r+1} δ_0, g⟩] ≤ (C_del * r^((2-d)/4) + δ) * β^(-d/2)`. -/
theorem discrete_delayed_return_bound {d : ℕ} (hd3 : 3 ≤ d) (P : DiscreteCoreParams d hd3)
    {C_ret : ℝ} (hCret : 0 < C_ret) :
    let C_del : ℝ := Real.sqrt (6 * P.C_flow * C_ret)
    ∀ (r : ℕ), 1 ≤ r → ∀ (δ : ℝ), 0 < δ →
      ∃ b_del : ℝ, 1 ≤ b_del ∧
        ∀ (β : ℝ), b_del ≤ β →
          β ^ (-(9 : ℝ) / 10) ≤ P.p₀_sp →
          ∀ (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1),
            ∃ L_del : ℕ, 10 < L_del ∧
              ∀ (L : ℕ) [NeZero L], L_del ≤ L →
                ∃ K_del : ℕ, 300 ≤ K_del ∧
                  ∀ (K : ℕ) (hKpos : 0 < K), K_del ≤ K →
                    let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
                    (∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
                      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, hKpos⟩
                        then cfgMass d L K pE q ω else 0) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F_T.card) →
                    (∀ (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1),
                      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                        dissipT d L K (by omega) pE q {0} ω
                          (gExp d L K (by omega) hp0 hp1' hq0 hq1 {0}
                            (Finset.singleton_nonempty 0) ω)) ≤
                        2 * C_ret * β ^ (-(d : ℝ) / 2)) →
                    ∀ (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1),
                      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                        ipT d L ((cycleMat d L K (by omega) pE {0} ω ^ (2 * r + 1)).mulVec (deltaT d L 0))
                          (gExp d L K (by omega) hp0 hp1' hq0 hq1 {0}
                            (Finset.singleton_nonempty 0) ω)) ≤
                        (C_del * (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + δ) * β ^ (-(d : ℝ) / 2) := by
  have hd : 0 < d := by omega
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  intro C_del r hr δ hδ
  -- Choose `b_del(r, δ)` so that all 3 `β`-dependent error terms are `≤ (δ / 5) * β^(-d/2)`:
  let K_r : ℝ := ((2 * r + 1 : ℕ) : ℝ) * (P.C_kp + 1)
  have hKr_ge1 : 1 ≤ K_r := by
    have h1 : (1 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * r + 1 by omega)
    have h2 : (1 : ℝ) ≤ P.C_kp + 1 := by linarith [P.hCkp]
    dsimp only [K_r]; nlinarith
  let C_esc_r : ℝ := 2 * ((2 * r + 1 : ℕ) : ℝ) * (2 * K_r + 1) ^ d
  have hCesc_pos : 0 < C_esc_r := by positivity
  obtain ⟨B_e1, hBe1, hExp1⟩ := exists_exp_le_rpow
    (a := (5 / δ) * C_esc_r) (c := P.c_kp) (ξ := 1) (r := 3 * (d : ℝ) / 2)
    (by positivity) P.hckp one_pos (by positivity)
  obtain ⟨B_e2, hBe2, hExp2⟩ := exists_exp_le_rpow
    (a := (5 / δ) * (3 * P.C_sp)) (c := P.c_sp * P.C_kp ^ P.ξ_sp) (ξ := P.ξ_sp) (r := (d : ℝ) / 2)
    (by have := P.hCsp; positivity)
    (mul_pos P.hcsp (Real.rpow_pos_of_pos (by linarith [P.hCkp]) _)) P.hξsp (by positivity)
  let B_irreg : ℝ := max 1 (((5 / δ) * (3 * P.C_sp * K_r ^ d)) ^ ((10 : ℝ) / 9))
  let b_del : ℝ := max (max P.A_nash P.A_flow_min) (max B_e1 (max B_e2 B_irreg))
  have hb_del_ge1 : 1 ≤ b_del :=
    le_trans (le_trans P.hAnash (le_max_left _ _)) (le_max_left _ _)
  refine ⟨b_del, hb_del_ge1, ?_⟩
  intro β hβ_ge hp_le_p0 q hq0 hq1
  have hβ1 : 1 ≤ β := hb_del_ge1.trans hβ_ge
  have hβ_pos : 0 < β := by linarith
  have hβ_Amin : max P.A_nash P.A_flow_min ≤ β := (le_max_left _ _).trans hβ_ge
  have hβ_e1 : B_e1 ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_ge
  have hβ_e2 : B_e2 ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ_ge
  have hβ_irr : B_irreg ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ_ge
  let A₁ : ℕ := Nat.ceil (P.C_kp * β)
  let A_n : ℕ := (2 * r + 1) * A₁
  have hA₁_ge : P.C_kp * β ≤ (A₁ : ℝ) := Nat.le_ceil _
  have hA₁_le : (A₁ : ℝ) ≤ (P.C_kp + 1) * β := by
    have h1 := (Nat.ceil_lt_add_one (mul_nonneg (show (0 : ℝ) ≤ P.C_kp by linarith [P.hCkp]) hβ_pos.le)).le
    linarith
  have hAn_ge_A₁ : (A₁ : ℝ) ≤ (A_n : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left A₁ (show 0 < 2 * r + 1 by omega)
  have hAn_le : (A_n : ℝ) ≤ K_r * β := by
    dsimp only [A_n, K_r]; push_cast
    exact (mul_le_mul_of_nonneg_left hA₁_le (by positivity)).trans_eq (by ring)
  have hAn_ge_β : β ≤ (A_n : ℝ) := (le_mul_of_one_le_left hβ_pos.le P.hCkp).trans (hA₁_ge.trans hAn_ge_A₁)
  have hAn_nash : P.A_nash ≤ (A_n : ℝ) := ((le_max_left _ _).trans hβ_Amin).trans hAn_ge_β
  have hAn_flow : P.A_flow_min ≤ (A_n : ℝ) := ((le_max_right _ _).trans hβ_Amin).trans hAn_ge_β
  -- Choose `L_del(r, δ, β, q)`:
  let C_L_need : ℝ := (5 / δ) * P.C_flow * Real.sqrt (2 * C_ret / q) * β ^ ((d : ℝ) / 4)
  let L_del : ℕ := max 11 (max (Nat.ceil (100 * ((A_n : ℝ) + 1)) + 1) (Nat.ceil C_L_need + 1))
  refine ⟨L_del, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro L _ hL
  have hL11 : 11 ≤ L := (le_max_left _ _).trans hL
  have hL2 : 2 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_An : 100 * ((A_n : ℝ) + 1) ≤ (L : ℝ) := by
    have hceil : Nat.ceil (100 * ((A_n : ℝ) + 1)) ≤ L := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hL; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hL_tail : P.C_flow * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (2 * C_ret * β ^ (-(d : ℝ) / 2) / q) ≤
      (δ / 5) * β ^ (-(d : ℝ) / 2) := by
    have hCL : C_L_need ≤ (L : ℝ) := by
      have hceil : Nat.ceil C_L_need ≤ L := by
        have := ((le_max_right _ _).trans (le_max_right _ _)).trans hL; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hL_ge1 : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hLpow : (L : ℝ) ^ (-(d : ℝ) / 2) ≤ (L : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one (L : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
    have hsqrt_split : Real.sqrt (2 * C_ret * β ^ (-(d : ℝ) / 2) / q) =
        Real.sqrt (2 * C_ret / q) * β ^ (-(d : ℝ) / 4) := by
      have hβs : Real.sqrt (β ^ (-(d : ℝ) / 2)) = β ^ (-(d : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβ_pos.le]; congr 1; ring
      rw [show 2 * C_ret * β ^ (-(d : ℝ) / 2) / q = (2 * C_ret / q) * β ^ (-(d : ℝ) / 2) by ring,
        Real.sqrt_mul (by positivity), hβs]
    have hβ_cancel : β ^ ((d : ℝ) / 4) * β ^ (-(d : ℝ) / 2) = β ^ (-(d : ℝ) / 4) := by
      rw [← Real.rpow_add hβ_pos]; congr 1; ring
    rw [hsqrt_split]
    calc P.C_flow * (L : ℝ) ^ (-(d : ℝ) / 2) * (Real.sqrt (2 * C_ret / q) * β ^ (-(d : ℝ) / 4))
        ≤ P.C_flow * (L : ℝ)⁻¹ * (Real.sqrt (2 * C_ret / q) * β ^ (-(d : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLpow (by linarith [P.hCflow])) (by positivity)
      _ = (P.C_flow * Real.sqrt (2 * C_ret / q) * β ^ (-(d : ℝ) / 4)) / (L : ℝ) := by ring
      _ ≤ (δ / 5) * β ^ (-(d : ℝ) / 2) := by
          rw [div_le_iff₀ hL_pos]
          have h1 : (5 / δ) * P.C_flow * Real.sqrt (2 * C_ret / q) * β ^ ((d : ℝ) / 4) * β ^ (-(d : ℝ) / 2) ≤
              (L : ℝ) * β ^ (-(d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hCL (Real.rpow_nonneg hβ_pos.le _)
          rw [mul_assoc _ (β ^ ((d : ℝ) / 4)), hβ_cancel] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ δ / 5 by positivity)
          have hlhs : (δ / 5) * ((5 / δ) * P.C_flow * Real.sqrt (2 * C_ret / q) * β ^ (-(d : ℝ) / 4)) =
              P.C_flow * Real.sqrt (2 * C_ret / q) * β ^ (-(d : ℝ) / 4) := by field_simp [hδ.ne']
          linarith
  -- Choose `K_del(r, δ, β, L)`:
  let K_del : ℕ := max 300 (max (2 * A₁ ^ 2)
    (max (Nat.ceil (100 * β) + 1)
      (max (Nat.ceil (202 * (nE d L : ℝ) * β) + 1)
        (Nat.ceil ((5 / δ) * 3 * (nE d L : ℝ) * β / (β ^ (-(d : ℝ) / 2))) + 1))))
  refine ⟨K_del, le_max_left _ _, ?_⟩
  intro K hKpos_nat hK pE hSparse hDissip hp0 hp1'
  have hK300 : 300 ≤ K := (le_max_left _ _).trans hK
  have hK100 : 100 ≤ K := by omega
  have hK2A₁ : 2 * A₁ ^ 2 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos_nat
  have hβK_le : β / (K : ℝ) ≤ 1 / 100 := by
    have hceil : Nat.ceil (100 * β) ≤ K := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hK; omega
    have h1 : 100 * β ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [div_le_iff₀ hKpos]; linarith
  have ⟨_, hp1, hp_ub, hp_lb⟩ := exp_prob_bounds (div_nonneg hβ_pos.le hKpos.le) hβK_le
  rw [← neg_div] at hp1 hp_ub hp_lb
  have hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 := by
    have hceil : Nat.ceil (202 * (nE d L : ℝ) * β) ≤ K := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK
      omega
    have h1 : 202 * (nE d L : ℝ) * β ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h2 : (nE d L : ℝ) * pE ≤ 1 / 202 := by
      have h3 : (nE d L : ℝ) * (β / (K : ℝ)) ≤ 1 / 202 := by
        rw [mul_div_assoc', div_le_iff₀ hKpos]; linarith
      exact (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _)).trans h3
    have hsq : ((nE d L : ℝ) * pE) ^ 2 ≤ (1 / 202 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp0) h2 2
    calc 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 = 404 * ((nE d L : ℝ) * pE) ^ 2 := by ring
      _ ≤ 404 * (1 / 202 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hK_bf : 3 * (nE d L : ℝ) * (β / (K : ℝ)) ≤ (δ / 5) * β ^ (-(d : ℝ) / 2) := by
    have hr_pos : 0 < β ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hβ_pos _
    have hceil : Nat.ceil ((5 / δ) * 3 * (nE d L : ℝ) * β / (β ^ (-(d : ℝ) / 2))) ≤ K := by
      have := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK
      omega
    have h1 : (5 / δ) * 3 * (nE d L : ℝ) * β / (β ^ (-(d : ℝ) / 2)) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [div_le_iff₀ hr_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ δ / 5 by positivity)
    have hlhs : (δ / 5) * ((5 / δ) * 3 * (nE d L : ℝ) * β) = 3 * (nE d L : ℝ) * β := by field_simp [hδ.ne']
    rw [hlhs] at h2
    rw [mul_div_assoc', div_le_iff₀ hKpos]
    linarith
  -- Error bounds for escape and `3 * P_irreg(A_n)`:
  have hEsc_small : ((2 * r + 1 : ℕ) : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) ≤
      (δ / 5) * β ^ (-(d : ℝ) / 2) := by
    have h2A : ((2 * A_n + 1 : ℕ) : ℝ) ≤ (2 * K_r + 1) * β := by
      push_cast; nlinarith
    have hpow : ((2 * A_n + 1 : ℕ) : ℝ) ^ d ≤ (2 * K_r + 1) ^ d * β ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2A d
    have he1 := hExp1 β hβ_e1
    rw [Real.rpow_one] at he1
    have he1' : C_esc_r * Real.exp (-P.c_kp * β) ≤ (δ / 5) * β ^ (-(3 * (d : ℝ) / 2)) := by
      have h1 := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ δ / 5 by positivity)
      have hlhs : (δ / 5) * ((5 / δ) * C_esc_r * Real.exp (-P.c_kp * β)) = C_esc_r * Real.exp (-P.c_kp * β) := by
        field_simp [hδ.ne']
      linarith
    have hβcomb : β ^ (-(3 * (d : ℝ) / 2)) * β ^ d = β ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_natCast β d, ← Real.rpow_add hβ_pos]; congr 1; ring
    calc ((2 * r + 1 : ℕ) : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β))
        ≤ ((2 * r + 1 : ℕ) : ℝ) * ((2 * K_r + 1) ^ d * β ^ d) * (2 * Real.exp (-P.c_kp * β)) := by
          have : 0 ≤ 2 * Real.exp (-P.c_kp * β) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) this
      _ = (C_esc_r * Real.exp (-P.c_kp * β)) * β ^ d := by dsimp only [C_esc_r]; ring
      _ ≤ ((δ / 5) * β ^ (-(3 * (d : ℝ) / 2))) * β ^ d :=
          mul_le_mul_of_nonneg_right he1' (pow_nonneg hβ_pos.le d)
      _ = (δ / 5) * β ^ (-(d : ℝ) / 2) := by rw [mul_assoc, hβcomb]
  set P_irreg : ℝ := P.C_sp * (A_n : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
      P.C_sp * Real.exp (-P.c_sp * (A_n : ℝ) ^ P.ξ_sp)
  have hPirreg_small : 3 * P_irreg ≤ (2 * δ / 5) * β ^ (-(d : ℝ) / 2) := by
    have hpart1 : 3 * (P.C_sp * (A_n : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) ≤
        (δ / 5) * β ^ (-(d : ℝ) / 2) := by
      have hAd : (A_n : ℝ) ^ d ≤ K_r ^ d * β ^ d := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hAn_le d
      have hβp : β ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) = β ^ (-4 * (d : ℝ) / 5) := by
        rw [← Real.rpow_natCast β d, ← Real.rpow_natCast (β ^ (-(9 : ℝ) / 10)) (2 * d),
          ← Real.rpow_mul hβ_pos.le, ← Real.rpow_add hβ_pos]
        congr 1; push_cast; ring
      have hβ_dec : β ^ (-4 * (d : ℝ) / 5) ≤ β ^ (-(9 : ℝ) / 10) * β ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_add hβ_pos]
        exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
      have hsmall : (5 / δ) * (3 * P.C_sp * K_r ^ d) * β ^ (-(9 : ℝ) / 10) ≤ 1 := by
        have hbase : ((5 / δ) * (3 * P.C_sp * K_r ^ d)) ^ ((10 : ℝ) / 9) ≤ β :=
          (le_max_right _ _).trans hβ_irr
        have hpos_c : 0 < (5 / δ) * (3 * P.C_sp * K_r ^ d) := by have := P.hCsp; positivity
        have h1 : (5 / δ) * (3 * P.C_sp * K_r ^ d) ≤ β ^ ((9 : ℝ) / 10) := by
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hpos_c.le _) hbase (by norm_num : (0 : ℝ) ≤ 9 / 10)
          rw [← Real.rpow_mul hpos_c.le, show ((10 : ℝ) / 9) * ((9 : ℝ) / 10) = 1 by norm_num, Real.rpow_one] at h2
          exact h2
        rw [show -(9 : ℝ) / 10 = -((9 : ℝ) / 10) by ring, Real.rpow_neg hβ_pos.le,
          mul_inv_le_iff₀ (Real.rpow_pos_of_pos hβ_pos _), one_mul]
        exact h1
      have hsmall' : 3 * P.C_sp * K_r ^ d * β ^ (-(9 : ℝ) / 10) ≤ δ / 5 := by
        have h1 := mul_le_mul_of_nonneg_left hsmall (show (0 : ℝ) ≤ δ / 5 by positivity)
        have hlhs : (δ / 5) * ((5 / δ) * (3 * P.C_sp * K_r ^ d) * β ^ (-(9 : ℝ) / 10)) =
            3 * P.C_sp * K_r ^ d * β ^ (-(9 : ℝ) / 10) := by field_simp [hδ.ne']
        linarith
      calc 3 * (P.C_sp * (A_n : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d))
          ≤ 3 * (P.C_sp * (K_r ^ d * β ^ d) * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) := by
            have hCsp_nn : 0 ≤ P.C_sp := P.hCsp.le
            have hpow_nn : 0 ≤ (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) := by positivity
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAd hCsp_nn) hpow_nn)
              (by norm_num)
        _ = 3 * P.C_sp * K_r ^ d * (β ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) := by ring
        _ = 3 * P.C_sp * K_r ^ d * β ^ (-4 * (d : ℝ) / 5) := by rw [hβp]
        _ ≤ 3 * P.C_sp * K_r ^ d * (β ^ (-(9 : ℝ) / 10) * β ^ (-(d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hβ_dec (by have := P.hCsp; positivity)
        _ = (3 * P.C_sp * K_r ^ d * β ^ (-(9 : ℝ) / 10)) * β ^ (-(d : ℝ) / 2) := by ring
        _ ≤ (δ / 5) * β ^ (-(d : ℝ) / 2) := mul_le_mul_of_nonneg_right hsmall' (Real.rpow_nonneg hβ_pos.le _)
    have hpart2 : 3 * (P.C_sp * Real.exp (-P.c_sp * (A_n : ℝ) ^ P.ξ_sp)) ≤ (δ / 5) * β ^ (-(d : ℝ) / 2) := by
      have hAξ : (P.C_kp * β) ^ P.ξ_sp ≤ (A_n : ℝ) ^ P.ξ_sp :=
        Real.rpow_le_rpow (by have := P.hCkp; positivity) (hA₁_ge.trans hAn_ge_A₁) P.hξsp.le
      rw [Real.mul_rpow (by linarith [P.hCkp]) hβ_pos.le] at hAξ
      have hexp_mono : Real.exp (-P.c_sp * (A_n : ℝ) ^ P.ξ_sp) ≤
          Real.exp (-(P.c_sp * P.C_kp ^ P.ξ_sp) * β ^ P.ξ_sp) :=
        Real.exp_le_exp.mpr (by have hm := mul_le_mul_of_nonneg_left hAξ P.hcsp.le; linarith only [hm])
      have he2 := hExp2 β hβ_e2
      have h1 := mul_le_mul_of_nonneg_left he2 (show (0 : ℝ) ≤ δ / 5 by positivity)
      have hlhs : (δ / 5) * ((5 / δ) * (3 * P.C_sp) * Real.exp (-(P.c_sp * P.C_kp ^ P.ξ_sp) * β ^ P.ξ_sp)) =
          3 * P.C_sp * Real.exp (-(P.c_sp * P.C_kp ^ P.ξ_sp) * β ^ P.ξ_sp) := by field_simp [hδ.ne']
      rw [hlhs, show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring] at h1
      have h2 := mul_le_mul_of_nonneg_left hexp_mono (by have := P.hCsp; positivity : (0 : ℝ) ≤ 3 * P.C_sp)
      linarith only [h1, h2]
    dsimp only [P_irreg]; linarith only [hpart1, hpart2]
  -- Now set up the slice-duality decomposition at every `k ∈ midWindow K`:
  have hTne : ({0} : Finset (Tor d L)).Nonempty := Finset.singleton_nonempty 0
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω :=
    cfgMass_nonneg d L K hp0 hp1' hq0.le hq1.le
  set S_n : Finset (Tor d L) := ballT d L 0 (A_n : ℝ)
  set g : Cfg d L K → Tor d L → ℝ := fun ω => gExp d L K hd hp0 hp1' hq0 hq1 {0} hTne ω
  set D_val : ℝ := ∑ ω : Cfg d L K, cfgMass d L K pE q ω * dissipT d L K hd pE q {0} ω (g ω)
  set N_val : ℝ := ∑ ω : Cfg d L K, cfgMass d L K pE q ω * ipT d L (g ω) (g ω)
  have hD_le : D_val ≤ 2 * C_ret * β ^ (-(d : ℝ) / 2) := hDissip hp0 hp1'
  have hN_le : N_val ≤ 2 * C_ret * β ^ (-(d : ℝ) / 2) / q := by
    have hqN := (returnRate_decomposition d L K hd hL2 hKpos_nat hp0 hp1' hq0 hq1 {0} hTne).2
    rw [le_div_iff₀ hq0]; linarith
  set lhs_val : ℝ := ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
    ipT d L ((cycleMat d L K hd pE {0} ω ^ (2 * r + 1)).mulVec (deltaT d L 0)) (g ω)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  -- Per-slice bound for every `k ∈ midWindow K`:
  let E_slice : ℕ → ℝ := fun k =>
    if hk : k < K then
      ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        if isBellFreeSlice d L K hd ω k then
          dirForm d L (blockedSlice d L K hd {0} ω ⟨k, hk⟩)
            (Y_bwd d L K hd hp0 hp1' hq0 hq1 {0} hTne ω k)
        else 0
    else 0
  have hE_nn : ∀ k : ℕ, 0 ≤ E_slice k := fun k => by
    dsimp only [E_slice]; split_ifs
    · exact Finset.sum_nonneg fun ω _ => mul_nonneg (hcfg_nn ω) (by split_ifs; exact dirForm_nonneg d L _ _; exact le_rfl)
    · exact le_rfl
  set J_cap : ℝ := P.C_flow * ((r : ℝ) * β) ^ ((1 : ℝ) - (d : ℝ) / 2)
  have hJcap_nn : 0 ≤ J_cap := by have := P.hCflow; positivity
  have hper_k : ∀ k ∈ midWindow K,
      lhs_val ≤
        ((2 * r + 1 : ℕ) : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) +
        3 * (nE d L : ℝ) * (β / (K : ℝ)) + 3 * P_irreg +
        Real.sqrt (J_cap * E_slice k) +
        P.C_flow * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_val := by
    intro k hk_mid
    have hk_lt : k < K := by have := (Finset.mem_Ico.mp hk_mid).2; omega
    have h := delayed_return_per_slice hd3 P r A₁ hL2 hK100 hβ1 hr hA₁_ge hK2A₁
      hAn_nash hAn_flow hL_An hp0 hp1 hp1' hp_small hp_ub hp_lb hq0 hq1 hp_le_p0 hSparse k hk_lt
    simpa only [lhs_val, A_n, P_irreg, g, N_val, J_cap, E_slice, hk_lt, ↓reduceDIte] using h
  -- Average `hper_k` over `k ∈ midWindow K`:
  have hmid_ne : (midWindow K).Nonempty := midWindow_nonempty hK100
  have hmid_pos : (0 : ℝ) < ((midWindow K).card : ℝ) := Nat.cast_pos.mpr hmid_ne.card_pos
  have havg_E : ((midWindow K).card : ℝ)⁻¹ * ∑ k ∈ midWindow K, E_slice k ≤ 3 * D_val / β := by
    have hsum_swap : (∑ k ∈ midWindow K, E_slice k) =
        ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ∑ k ∈ midWindow K,
            if h : k < K ∧ isBellFreeSlice d L K hd ω k then
              dirForm d L (blockedSlice d L K hd {0} ω ⟨k, h.1⟩)
                (Y_bwd d L K hd hp0 hp1' hq0 hq1 {0} hTne ω k)
            else 0 := by
      have h1 : (∑ k ∈ midWindow K, E_slice k) =
          ∑ k ∈ midWindow K, ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            if h : k < K ∧ isBellFreeSlice d L K hd ω k then
              dirForm d L (blockedSlice d L K hd {0} ω ⟨k, h.1⟩)
                (Y_bwd d L K hd hp0 hp1' hq0 hq1 {0} hTne ω k)
            else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_lt : k < K := by have := (Finset.mem_Ico.mp hk).2; omega
        dsimp only [E_slice]; simp only [hk_lt, ↓reduceDIte]
        refine Finset.sum_congr rfl fun ω _ => congr_arg _ ?_
        by_cases hbf : isBellFreeSlice d L K hd ω k <;> simp [hbf]
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
    rw [hsum_swap, Finset.mul_sum]
    calc (∑ ω : Cfg d L K, ((midWindow K).card : ℝ)⁻¹ * (cfgMass d L K pE q ω *
            ∑ k ∈ midWindow K,
              if h : k < K ∧ isBellFreeSlice d L K hd ω k then
                dirForm d L (blockedSlice d L K hd {0} ω ⟨k, h.1⟩)
                  (Y_bwd d L K hd hp0 hp1' hq0 hq1 {0} hTne ω k)
              else 0))
        ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω * (3 * dissipT d L K hd pE q {0} ω (g ω) / β) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left
            (avg_dirForm_Y_bwd_le d L K hd hL2 hK100 hβ_pos hp0 hp1 hp_small hp_lb hq0 hq1 {0} hTne ω)
            (hcfg_nn ω)
      _ = 3 * D_val / β := by
          dsimp only [D_val]; rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => by ring
  have havg_lhs : lhs_val ≤
      ((2 * r + 1 : ℕ) : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) +
      3 * (nE d L : ℝ) * (β / (K : ℝ)) + 3 * P_irreg +
      ((midWindow K).card : ℝ)⁻¹ * (∑ k ∈ midWindow K, Real.sqrt (J_cap * E_slice k)) +
      P.C_flow * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_val := by
    have hsum := Finset.sum_le_sum hper_k
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hdiv := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hmid_pos.le)
    have hmul_cancel : ∀ x : ℝ, ((midWindow K).card : ℝ)⁻¹ * (((midWindow K).card : ℝ) * x) = x := fun x => by
      field_simp [hmid_pos.ne']
    simp only [mul_add, hmul_cancel] at hdiv
    exact hdiv
  have hmain_sqrt : ((midWindow K).card : ℝ)⁻¹ * (∑ k ∈ midWindow K, Real.sqrt (J_cap * E_slice k)) ≤
      C_del * (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2) := by
    have h1 := avg_sqrt_le_sqrt_avg (midWindow K) hmid_ne hJcap_nn (fun k _ => hE_nn k)
    have h2 : J_cap * (((midWindow K).card : ℝ)⁻¹ * ∑ k ∈ midWindow K, E_slice k) ≤
        J_cap * (3 * (2 * C_ret * β ^ (-(d : ℝ) / 2)) / β) := by
      have hE_ub : ((midWindow K).card : ℝ)⁻¹ * ∑ k ∈ midWindow K, E_slice k ≤
          3 * (2 * C_ret * β ^ (-(d : ℝ) / 2)) / β :=
        havg_E.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD_le (by norm_num)) hβ_pos.le)
      exact mul_le_mul_of_nonneg_left hE_ub hJcap_nn
    have h3 : J_cap * (3 * (2 * C_ret * β ^ (-(d : ℝ) / 2)) / β) =
        (6 * P.C_flow * C_ret) * ((r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2)) ^ 2 := by
      dsimp only [J_cap]
      rw [Real.mul_rpow hr_pos.le hβ_pos.le, mul_pow,
        ← Real.rpow_natCast ((r : ℝ) ^ _) 2, ← Real.rpow_mul hr_pos.le,
        ← Real.rpow_natCast (β ^ _) 2, ← Real.rpow_mul hβ_pos.le]
      have hexp_r : ((2 : ℝ) - (d : ℝ)) / 4 * (2 : ℕ) = (1 : ℝ) - (d : ℝ) / 2 := by push_cast; ring
      have hexp_β : -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) := by push_cast; ring
      have hβ_prod : β ^ ((1 : ℝ) - (d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) / β = β ^ (-(d : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one β, ← Real.rpow_add hβ_pos, ← Real.rpow_add hβ_pos]
        congr 1; ring
      rw [hexp_r, hexp_β, ← hβ_prod]; ring
    have h4 : Real.sqrt (J_cap * (3 * (2 * C_ret * β ^ (-(d : ℝ) / 2)) / β)) =
        C_del * (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2) := by
      rw [h3, Real.sqrt_mul (by have := P.hCflow; positivity),
        Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg hβ_pos.le _))]
      dsimp only [C_del]; ring
    exact h1.trans ((Real.sqrt_le_sqrt h2).trans_eq h4)
  have hN_term : P.C_flow * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_val ≤ (δ / 5) * β ^ (-(d : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN_le) (by have := P.hCflow; positivity)).trans hL_tail
  linarith

end DiscreteDelayedReturn

end TothCapstone

end