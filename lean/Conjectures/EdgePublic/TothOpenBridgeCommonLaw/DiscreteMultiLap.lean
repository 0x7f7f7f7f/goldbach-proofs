import Mathlib
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscreteWalkCoupling

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset Matrix

section DiscreteMultiLap

/-! ## Section 1: Pair-Hit Unrolling & All-Hit Avoidance Inclusion -/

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

lemma cycleMat_pow_row_sum {d L K : ℕ} [NeZero L] (hd : 0 < d) (pE : ℝ)
    (T : Finset (Tor d L)) (ω : Cfg d L K) (n : ℕ) (x : Tor d L) :
    (∑ y : Tor d L, (cycleMat d L K hd pE T ω ^ n) x y) = 1 := by
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hrow : ∀ z : Tor d L, ∑ y : Tor d L, cycleMat d L K hd pE T ω z y = 1 := fun z =>
      matRange_row_sum d L K hd pE T ω (Nat.zero_le _) le_rfl z
    simp_rw [← Finset.mul_sum, hrow, mul_one]
    exact ih

lemma ipT_mulVec_adj {d L : ℕ} [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ)
    (u v : Tor d L → ℝ) :
    ipT d L (M.mulVec u) v = ipT d L u (M.transpose.mulVec v) := by
  unfold ipT
  change (∑ y : Tor d L, (∑ x : Tor d L, M y x * u x) * v y) =
    ∑ x : Tor d L, u x * (∑ y : Tor d L, M y x * v y)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Discrete minimum principle for `(1 - q) Kᵀ`-harmonic functions with `q > 0`. -/
lemma harmonic_nonneg_of_boundary_nonneg (d L K : ℕ) [NeZero L] (hd : 0 < d) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (h : Tor d L → ℝ)
    (hT : ∀ z ∈ T, 0 ≤ h z)
    (hOff : ∀ z, z ∉ T → h z = ((Umat d L K hd pE q T ω₀).transpose.mulVec h) z) :
    ∀ z : Tor d L, 0 ≤ h z := by
  have huniv : (Finset.univ : Finset (Tor d L)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨z₀, _, hmin⟩ := Finset.exists_min_image Finset.univ h huniv
  intro z
  have hle : h z₀ ≤ h z := hmin z (Finset.mem_univ z)
  by_contra hlt
  push Not at hlt
  have hz0_lt : h z₀ < 0 := lt_of_le_of_lt hle hlt
  have hz0_notT : z₀ ∉ T := fun hzT => not_lt_of_ge (hT z₀ hzT) hz0_lt
  have hEq : h z₀ = ∑ w : Tor d L, (1 - q) * cycleMat d L K hd pE T ω₀ w z₀ * h w := by
    rw [hOff z₀ hz0_notT]
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Umat, Matrix.smul_apply, smul_eq_mul]
  have hcol : ∑ w : Tor d L, cycleMat d L K hd pE T ω₀ w z₀ = 1 :=
    matRange_col_sum d L K hd pE T ω₀ (Nat.zero_le _) le_rfl z₀
  have hge : (1 - q) * h z₀ ≤ h z₀ := by
    calc (1 - q) * h z₀
        = (1 - q) * (∑ w : Tor d L, cycleMat d L K hd pE T ω₀ w z₀) * h z₀ := by rw [hcol, mul_one]
      _ = ∑ w : Tor d L, (1 - q) * cycleMat d L K hd pE T ω₀ w z₀ * h z₀ := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ w : Tor d L, (1 - q) * cycleMat d L K hd pE T ω₀ w z₀ * h w := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hmin w (Finset.mem_univ w)) ?_
          exact mul_nonneg (by linarith) (matRange_nonneg d L K hd hp0 hp1 T ω₀ (Nat.zero_le _) le_rfl w z₀)
      _ = h z₀ := hEq.symm
  nlinarith

lemma mat_pow_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j) : ∀ m i j, 0 ≤ (A ^ m) i j := by
  intro m
  induction m with
  | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> linarith
  | succ m ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

lemma fExp_superharmonic {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty) (ω₀ : Cfg d L K) (z : Tor d L) :
    ((Umat d L K hd pE q T ω₀).transpose.mulVec
      (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀)) z ≤
    fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀ z := by
  have hf := fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω₀
  dsimp only at hf
  by_cases hz : z ∈ T
  · rw [hf.2.1 z hz]
    have hcol : ∑ u : Tor d L, cycleMat d L K hd pE T ω₀ u z = 1 :=
      matRange_col_sum d L K hd pE T ω₀ (Nat.zero_le _) le_rfl z
    calc ((Umat d L K hd pE q T ω₀).transpose.mulVec (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀)) z
        = ∑ u : Tor d L, (1 - q) * cycleMat d L K hd pE T ω₀ u z *
            fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀ u := by
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Umat, Matrix.smul_apply, smul_eq_mul]
      _ ≤ ∑ u : Tor d L, (1 - q) * cycleMat d L K hd pE T ω₀ u z * 1 := by
          refine Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left (hf.1 u).2 (mul_nonneg (by linarith)
              (matRange_nonneg d L K hd hp0 hp1 T ω₀ (Nat.zero_le _) le_rfl u z))
      _ = 1 - q := by simp_rw [mul_one, ← Finset.mul_sum]; rw [hcol, mul_one]
      _ ≤ 1 := by linarith
  · exact (hf.2.2.1 z hz).symm.le

lemma Umat_transpose_pow_fExp_antitone {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty) (ω₀ : Cfg d L K) {a b : ℕ} (hab : a ≤ b) :
    ipT d L (((Umat d L K hd pE q T ω₀) ^ b).mulVec (etaT d L T))
      (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀) ≤
    ipT d L (((Umat d L K hd pE q T ω₀) ^ a).mulVec (etaT d L T))
      (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀) := by
  set U := Umat d L K hd pE q T ω₀
  set f := fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀
  have hU_nn : ∀ i j, 0 ≤ U i j := fun i j =>
    mul_nonneg (by linarith) (matRange_nonneg d L K hd hp0 hp1 T ω₀ (Nat.zero_le _) le_rfl i j)
  have hstep : ∀ k : ℕ, ∀ z : Tor d L,
      ((U.transpose ^ (k + 1)).mulVec f) z ≤ ((U.transpose ^ k).mulVec f) z := fun k z => by
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (fExp_superharmonic hd hp0 hp1 hq0 hq1 T hT ω₀ u)
        (mat_pow_nonneg U.transpose (fun i j => hU_nn j i) k z u)
  have hmono : ∀ m : ℕ, ∀ z : Tor d L,
      ((U.transpose ^ (a + m)).mulVec f) z ≤ ((U.transpose ^ a).mulVec f) z := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      exact (hstep (a + m) z).trans (ih z)
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
  rw [ipT_mulVec_adj, ipT_mulVec_adj, Matrix.transpose_pow, Matrix.transpose_pow]
  unfold ipT
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hmono m z) ?_
  unfold etaT; split_ifs <;> norm_num

/-- Unrolled upper bound on `P(torusHitsPair ω T x y)` for any `x, y ∈ T` and horizons `M' ≤ M`. -/
theorem prob_torusHitsPair_le_sum_pow_add_delayed (d L K : ℕ) [NeZero L]
    (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty)
    {x y : Tor d L} (hx : x ∈ T) (hy : y ∈ T) (M M' : ℕ) (hM' : M' ≤ M) :
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      (if torusHitsPair d L K hd ω T x y then (1 : ℝ) else 0)) ≤
    (∑ j ∈ Finset.Icc 1 M, ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      ((cycleMat d L K hd pE T ω ^ j) y x)) +
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      ipT d L (((Umat d L K hd pE q T ω) ^ M').mulVec (etaT d L T))
        (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) := by
  have hstep1 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        (if torusHitsPair d L K hd ω T x y then (1 : ℝ) else 0)) ≤
      (∑ j ∈ Finset.Icc 1 M, ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ((cycleMat d L K hd pE T ω ^ j) y x)) +
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ipT d L (((Umat d L K hd pE q T ω) ^ M).mulVec (etaT d L T))
          (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) := by
    rw [Finset.sum_comm (s := Finset.Icc 1 M), ← Finset.sum_add_distrib]
    let Eimg := (Finset.univ : Finset (Cfg d L K)).image (exposureCfg d L K hd T)
    rw [← Finset.sum_fiberwise_of_maps_to (g := exposureCfg d L K hd T) (t := Eimg)
        (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω)),
      ← Finset.sum_fiberwise_of_maps_to (g := exposureCfg d L K hd T) (t := Eimg)
        (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω))]
    refine Finset.sum_le_sum fun e he => ?_
    rcases Finset.mem_image.mp he with ⟨ω₀, _, rfl⟩
    set Z := ∑ ω : Cfg d L K,
      if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀ then cfgMass d L K pE q ω else 0
    have hZnn : 0 ≤ Z := Finset.sum_nonneg fun ω _ => by
      split_ifs
      · exact cfgMass_nonneg d L K hp0 hp1 hq0.le hq1.le ω
      · exact le_rfl
    set U₀ := Umat d L K hd pE q T ω₀
    set K₀ := cycleMat d L K hd pE T ω₀
    set f₀ := fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀
    have hK₀_nn : ∀ i j, 0 ≤ K₀ i j := fun i j =>
      matRange_nonneg d L K hd hp0 hp1 T ω₀ (Nat.zero_le _) le_rfl i j
    have hU₀_nn : ∀ i j, 0 ≤ U₀ i j := fun i j => mul_nonneg (by linarith) (hK₀_nn i j)
    have hfib_R : (∑ ω ∈ Finset.univ.filter (fun ω => exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀),
          ((∑ j ∈ Finset.Icc 1 M, cfgMass d L K pE q ω * ((cycleMat d L K hd pE T ω ^ j) y x)) +
            cfgMass d L K pE q ω * ipT d L (((Umat d L K hd pE q T ω) ^ M).mulVec (etaT d L T))
              (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω))) =
        Z * ((∑ j ∈ Finset.Icc 1 M, (K₀ ^ j) y x) +
          ipT d L ((U₀ ^ M).mulVec (etaT d L T)) f₀) := by
      have hcongr : ∀ ω ∈ Finset.univ.filter (fun ω => exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀),
          (∑ j ∈ Finset.Icc 1 M, cfgMass d L K pE q ω * ((cycleMat d L K hd pE T ω ^ j) y x)) +
            cfgMass d L K pE q ω * ipT d L (((Umat d L K hd pE q T ω) ^ M).mulVec (etaT d L T))
              (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω) =
          cfgMass d L K pE q ω * ((∑ j ∈ Finset.Icc 1 M, (K₀ ^ j) y x) +
            ipT d L ((U₀ ^ M).mulVec (etaT d L T)) f₀) := by
        intro ω hω
        have hEq := (Finset.mem_filter.mp hω).2
        have hKeq : cycleMat d L K hd pE T ω = K₀ :=
          matRange_eq_of_exposure_eq d L K hd pE T hEq 0 (nS d L K)
        have hUeq : Umat d L K hd pE q T ω = U₀ := by simp [Umat, U₀, hKeq, K₀]
        have hfeq := fExp_eq_of_exposure_eq d L K hd hp0 hp1 hq0 hq1 T hT hEq
        rw [hKeq, hUeq, hfeq, ← Finset.mul_sum, ← mul_add]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_filter, hfib_R]
    by_cases hZ0 : Z = 0
    · rw [hZ0, zero_mul]
      have hL0 : (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
          then cfgMass d L K pE q ω * (if torusHitsPair d L K hd ω T x y then (1 : ℝ) else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun ω _ => ?_
        by_cases heq : exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        · simp only [eq_true heq, ite_true]
          have hm0 : cfgMass d L K pE q ω = 0 := by
            have hle : cfgMass d L K pE q ω ≤ Z := by
              have := Finset.single_le_sum (f := fun ω' =>
                if exposureCfg d L K hd T ω' = exposureCfg d L K hd T ω₀ then cfgMass d L K pE q ω' else 0)
                (fun ω' _ => by split_ifs; exact cfgMass_nonneg d L K hp0 hp1 hq0.le hq1.le ω'; exact le_rfl)
                (Finset.mem_univ ω)
              simpa [heq] using this
            exact le_antisymm (hZ0 ▸ hle) (cfgMass_nonneg d L K hp0 hp1 hq0.le hq1.le ω)
          rw [hm0, zero_mul]
        · simp [heq]
      rw [hL0]
    · have hZpos : 0 < Z := lt_of_le_of_ne hZnn (Ne.symm hZ0)
      obtain ⟨f_y, hfy_on, hfy_off, hcond⟩ :=
        cond_hit_pair_eq_inner d L K hd hL hK hp0 hp1 hq0 hq1 T hT ω₀ hZpos hx hy
      have hL_eq : (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
            then cfgMass d L K pE q ω * (if torusHitsPair d L K hd ω T x y then (1 : ℝ) else 0) else 0) =
          Z * (U₀.transpose.mulVec f_y) x := by
        rw [mul_comm]; exact (div_eq_iff hZpos.ne').mp hcond
      rw [hL_eq]
      refine mul_le_mul_of_nonneg_left ?_ hZnn
      have hfy_nn : ∀ z, 0 ≤ f_y z :=
        harmonic_nonneg_of_boundary_nonneg d L K hd hp0 hp1 hq0 hq1 T ω₀ f_y
          (fun z hz => by rw [hfy_on z hz]; split_ifs <;> linarith) hfy_off
      have hf0_spec := fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω₀
      dsimp only at hf0_spec
      have hfy_le_f0 : ∀ z, f_y z ≤ f₀ z := by
        have hdiff_nn : ∀ z, 0 ≤ (f₀ - f_y) z :=
          harmonic_nonneg_of_boundary_nonneg d L K hd hp0 hp1 hq0 hq1 T ω₀ (f₀ - f_y)
            (fun z hz => by
              change fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀ z - f_y z ≥ 0
              rw [hf0_spec.2.1 z hz, hfy_on z hz]
              split_ifs <;> linarith)
            (fun z hz => by
              change fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀ z - f_y z =
                ((Umat d L K hd pE q T ω₀).transpose.mulVec (f₀ - f_y)) z
              rw [Matrix.mulVec_sub, Pi.sub_apply, hf0_spec.2.2.1 z hz, hfy_off z hz])
        intro z; have := hdiff_nn z; simp only [Pi.sub_apply] at this; linarith
      have hmul_mono : ∀ (k : ℕ) (v w : Tor d L → ℝ), (∀ z, v z ≤ w z) →
          ∀ z, ((U₀.transpose ^ k).mulVec v) z ≤ ((U₀.transpose ^ k).mulVec w) z := by
        intro k v w hvw z
        have hnn := mat_pow_nonneg U₀.transpose (fun i j => hU₀_nn j i) k
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hvw u) (hnn z u)
      let δy : Tor d L → ℝ := fun z => if z = y then 1 else 0
      have hstep_le : ∀ z, f_y z ≤ δy z + (U₀.transpose.mulVec f_y) z := by
        intro z
        by_cases hz : z ∈ T
        · rw [hfy_on z hz]
          have hnn : 0 ≤ (U₀.transpose.mulVec f_y) z := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_nonneg fun u _ => mul_nonneg (hU₀_nn u z) (hfy_nn u)
          dsimp only [δy]; linarith
        · rw [hfy_off z hz]
          have hnn : 0 ≤ δy z := by dsimp only [δy]; split_ifs <;> linarith
          linarith
      have hunroll : ∀ k : ℕ, (U₀.transpose.mulVec f_y) x ≤
          (∑ j ∈ Finset.Icc 1 k, (U₀ ^ j) y x) + ((U₀.transpose ^ (k + 1)).mulVec f_y) x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
          rw [hIcc, Finset.sum_insert hnotmem]
          have h1 : ((U₀.transpose ^ (k + 1)).mulVec f_y) x ≤
              ((U₀.transpose ^ (k + 1)).mulVec (δy + U₀.transpose.mulVec f_y)) x :=
            hmul_mono (k + 1) f_y (δy + U₀.transpose.mulVec f_y) hstep_le x
          have h2 : ((U₀.transpose ^ (k + 1)).mulVec (δy + U₀.transpose.mulVec f_y)) x =
              (U₀ ^ (k + 1)) y x + ((U₀.transpose ^ (k + 2)).mulVec f_y) x := by
            rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec, ← pow_succ]
            congr 1
            rw [← Matrix.transpose_pow]
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, δy, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          linarith
      have hU_le_K : ∀ j ∈ Finset.Icc 1 M, (U₀ ^ j) y x ≤ (K₀ ^ j) y x := by
        intro j _
        have hpow : U₀ ^ j = ((1 - q) ^ j) • (K₀ ^ j) := by
          show ((1 - q) • K₀) ^ j = _; rw [smul_pow]
        rw [hpow, Matrix.smul_apply, smul_eq_mul]
        have hqpow : (1 - q) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hKnn := mat_pow_nonneg K₀ hK₀_nn j y x
        nlinarith
      have htail : ((U₀.transpose ^ (M + 1)).mulVec f_y) x ≤
          ipT d L ((U₀ ^ M).mulVec (etaT d L T)) f₀ := by
        have h1 : ((U₀.transpose ^ (M + 1)).mulVec f_y) x ≤
            ((U₀.transpose ^ (M + 1)).mulVec f₀) x := hmul_mono (M + 1) f_y f₀ hfy_le_f0 x
        have h2 : ((U₀.transpose ^ (M + 1)).mulVec f₀) x ≤ ((U₀.transpose ^ M).mulVec f₀) x := by
          rw [pow_succ, ← Matrix.mulVec_mulVec]
          exact hmul_mono M (U₀.transpose.mulVec f₀) f₀
            (fun z => fExp_superharmonic hd hp0 hp1 hq0 hq1 T hT ω₀ z) x
        have h3 : ((U₀.transpose ^ M).mulVec f₀) x ≤ ∑ z ∈ T, ((U₀.transpose ^ M).mulVec f₀) z :=
          Finset.single_le_sum (fun z _ => by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_nonneg fun u _ =>
              mul_nonneg (mat_pow_nonneg U₀.transpose (fun i j => hU₀_nn j i) M z u) (hf0_spec.1 u).1) hx
        have h4 : (∑ z ∈ T, ((U₀.transpose ^ M).mulVec f₀) z) =
            ipT d L ((U₀ ^ M).mulVec (etaT d L T)) f₀ := by
          unfold ipT etaT
          simp only [Matrix.mulVec, dotProduct, ← Matrix.transpose_pow, Matrix.transpose_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        linarith
      have hsum_le : (∑ j ∈ Finset.Icc 1 M, (U₀ ^ j) y x) ≤ ∑ j ∈ Finset.Icc 1 M, (K₀ ^ j) y x :=
        Finset.sum_le_sum hU_le_K
      linarith [hunroll M]
  refine hstep1.trans (add_le_add le_rfl ?_)
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (Umat_transpose_pow_fExp_antitone hd hp0 hp1 hq0 hq1 T hT ω hM')
    (cfgMass_nonneg d L K hp0 hp1 hq0.le hq1.le ω)

/-- If every `z ∈ T` returns to `T` before hitting any soft pin, then `T ⊆ avoidSetE ω 0`. -/
lemma torusHits_subset_avoidSetE_of_all_hit (d L K : ℕ) [NeZero L]
    (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (hall : ∀ z ∈ T, z ∈ torusHits d L K hd ω T) :
    T ⊆ avoidSetE d L K hd ω ⟨0, hK⟩ := by
  have hall_pins : ∀ m : ℕ, ∀ z ∈ T, ω.2 ((torusPerm d L K hd ω.1)^[m + 1] z) = false := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro z hz
      rcases (Finset.mem_filter.mp (hall z hz)).2 with ⟨i, hiT, hpins⟩
      by_cases hle : m ≤ i
      · exact hpins m hle
      · set m' := m - (i + 1)
        have hm' : m' < m := by omega
        have heq : m + 1 = (m' + 1) + (i + 1) := by omega
        rw [heq, Function.iterate_add_apply]
        exact ih m' hm' _ hiT
  intro z hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun k => ?_⟩
  set step := nS d L K + 1
  have hstep_pos : 0 < step := Nat.succ_pos _
  set qm := k / step
  set rm := k % step
  have hdiv : qm * step + rm = k := by rw [mul_comm]; exact Nat.div_add_mod k step
  have hrm_lt : rm < step := Nat.mod_lt k hstep_pos
  have hrm_le : rm ≤ nS d L K := by dsimp only [step] at hrm_lt; omega
  rw [← hdiv, add_comm, Function.iterate_add_apply]
  have h0f : (⟨0 * nE d L, by unfold nS; nlinarith [nE_pos d L hd]⟩ : Fin (nS d L K + 1)) = 0 :=
    Fin.ext (Nat.zero_mul _)
  rw [h0f, netPerm_iter_cycles d L K hd hL ω z qm (fun j _ => hall_pins j z hz)]
  have hlay := netPerm_iterate_layers d L K hd hL ω (a := 0) (r := rm) (by omega)
    ((torusPerm d L K hd ω.1)^[qm] z)
  simp only [zero_add] at hlay
  have h0z : (⟨0, Nat.zero_lt_succ _⟩ : Fin (nS d L K + 1)) = 0 := rfl
  rw [h0z] at hlay
  rw [hlay, mem_auxPins_iff]
  rintro ⟨u, hu⟩
  exact Sum.inl_ne_inr hu

lemma prob_all_torusHits_le_avoidSetE (d L K : ℕ) [NeZero L]
    (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (T : Finset (Tor d L)) :
    (∑ ω : Cfg d L K, if (∀ z ∈ T, z ∈ torusHits d L K hd ω T) then cfgMass d L K pE q ω else 0) ≤
    (∑ ω : Cfg d L K, if T ⊆ avoidSetE d L K hd ω ⟨0, hK⟩ then cfgMass d L K pE q ω else 0) := by
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h1 : ∀ z ∈ T, z ∈ torusHits d L K hd ω T
  · have h2 : T ⊆ avoidSetE d L K hd ω ⟨0, hK⟩ :=
      torusHits_subset_avoidSetE_of_all_hit d L K hd hL hK T ω h1
    simp only [eq_true h1, eq_true h2, ite_true]; exact le_rfl
  · simp only [eq_false h1, ite_false]
    split_ifs
    · exact cfgMass_nonneg d L K hp0 hp1 hq0 hq1 ω
    · exact le_rfl

/-! ## Section 2: Multi-Lap Killed Propagation & Escape Bounds (Forward & Backward) -/

lemma card_ballT_le (d L : ℕ) [NeZero L] (x₀ : Tor d L) (R : ℕ) :
    (ballT d L x₀ (R : ℝ)).card ≤ (2 * R + 1) ^ d := by
  let box : Finset (Lat d) :=
    Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ))
  have hbox_card : box.card = (2 * R + 1) ^ d := by
    dsimp only [box]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; rw [Int.card_Icc]; omega
  rw [← hbox_card]
  refine Finset.card_le_card_of_injOn (fun u => emb (u - x₀)) ?_ ?_
  · intro u hu
    have hrho : rhoT u x₀ ≤ (R : ℝ) := (Finset.mem_filter.mp hu).2
    dsimp only [box]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hj_norm : |(min (deltaZ (u j) (x₀ j)) (L - deltaZ (u j) (x₀ j)) : ℝ)| ≤ (R : ℝ) := by
      have h1 := norm_le_pi_norm (fun i : Fin d =>
        (min (deltaZ (u i) (x₀ i)) (L - deltaZ (u i) (x₀ i)) : ℝ)) j
      simpa only [Real.norm_eq_abs] using h1.trans hrho
    have hlt : deltaZ (u j) (x₀ j) < L := deltaZ_lt (u j) (x₀ j)
    have hmin_nn : 0 ≤ min (deltaZ (u j) (x₀ j) : ℝ) ((L : ℝ) - (deltaZ (u j) (x₀ j) : ℝ)) :=
      le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))
    rw [abs_of_nonneg hmin_nn] at hj_norm
    have hcast : min (deltaZ (u j) (x₀ j) : ℝ) ((L : ℝ) - (deltaZ (u j) (x₀ j) : ℝ)) =
        ((min (deltaZ (u j) (x₀ j)) (L - deltaZ (u j) (x₀ j)) : ℕ) : ℝ) := by
      rw [Nat.cast_min, Nat.cast_sub hlt.le]
    rw [hcast] at hj_norm
    have hmin_nat : min (deltaZ (u j) (x₀ j)) (L - deltaZ (u j) (x₀ j)) ≤ R := by exact_mod_cast hj_norm
    have hL : 0 < L := NeZero.pos L
    have hval_lt : ((u - x₀) j).val < L := ZMod.val_lt _
    have hmin_sub : min ((u - x₀) j).val (L - ((u - x₀) j).val) =
        min (deltaZ (u j) (x₀ j)) (L - deltaZ (u j) (x₀ j)) := by
      have hval : ((u - x₀) j).val = ((u j).val + L - (x₀ j).val) % L := by
        change (u j - x₀ j).val = _
        rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]
        by_cases h0 : x₀ j = 0
        · simp only [h0, ↓reduceIte, ZMod.val_zero, Nat.sub_zero, Nat.add_zero, Nat.add_mod_right]
        · simp only [eq_false h0, ite_false]
          have := ZMod.val_lt (x₀ j); congr 1; omega
      have h1 := ZMod.val_lt (u j)
      have h2 := ZMod.val_lt (x₀ j)
      rw [hval]; unfold deltaZ
      by_cases hge : (x₀ j).val ≤ (u j).val
      · have hmod : ((u j).val + L - (x₀ j).val) % L = (u j).val - (x₀ j).val := by
          have : (u j).val + L - (x₀ j).val = ((u j).val - (x₀ j).val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      · have hmod : ((u j).val + L - (x₀ j).val) % L = (u j).val + L - (x₀ j).val :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
    have hna : (((u - x₀) j).valMinAbs).natAbs ≤ min ((u - x₀) j).val (L - ((u - x₀) j).val) := by
      rw [ZMod.valMinAbs_def_pos]; split_ifs with hle <;> omega
    have hnaR : (((u - x₀) j).valMinAbs).natAbs ≤ R := hna.trans (hmin_sub ▸ hmin_nat)
    unfold emb; omega
  · intro u _ v _ hEq
    have h1 := congr_arg (red L) hEq
    rw [red_emb, red_emb] at h1
    exact sub_left_inj.mp h1

lemma killedFwd_mono_set_vec {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (T : Finset (Tor d L)) (ω : Cfg d L K)
    {S₁ S₂ : Finset (Tor d L)} (hS : S₁ ⊆ S₂) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    {v₁ v₂ : Tor d L → ℝ} (hv1 : ∀ z, 0 ≤ v₁ z) (hle : ∀ z, v₁ z ≤ v₂ z) :
    ∀ z : Tor d L,
      killedFwd d L K hd pE T ω S₁ a b v₁ z ≤ killedFwd d L K hd pE T ω S₂ a b v₂ z := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; intro z; rw [killedFwd_self, killedFwd_self]; unfold killProj
    split_ifs with h1 h2
    · exact hle z
    · exact absurd (hS h1) h2
    · exact (hv1 z).trans (hle z)
    · exact le_rfl
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; intro z; rw [killedFwd_self, killedFwd_self]; unfold killProj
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

lemma killedBwd_mono_set_vec {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (T : Finset (Tor d L)) (ω : Cfg d L K)
    {S₁ S₂ : Finset (Tor d L)} (hS : S₁ ⊆ S₂) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    {v₁ v₂ : Tor d L → ℝ} (hv1 : ∀ z, 0 ≤ v₁ z) (hle : ∀ z, v₁ z ≤ v₂ z) :
    ∀ z : Tor d L,
      killedBwd d L K hd pE T ω S₁ a b v₁ z ≤ killedBwd d L K hd pE T ω S₂ a b v₂ z := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
  induction m generalizing a with
  | zero =>
    intro z; rw [Nat.add_zero, killedBwd_self, killedBwd_self]; unfold killProj
    split_ifs with h1 h2
    · exact hle z
    · exact absurd (hS h1) h2
    · exact (hv1 z).trans (hle z)
    · exact le_rfl
  | succ m ih =>
    intro z
    have halt : a < a + (m + 1) := by omega
    rw [killedBwd_pred d L K hd pE T ω S₁ halt hb,
      killedBwd_pred d L K hd pE T ω S₂ halt hb]
    unfold killedLayer killProj
    have ih_b := ih (a := a + 1) (by omega) (by omega)
    rw [show a + 1 + m = a + (m + 1) by omega] at ih_b
    have h1_nn : ∀ w, 0 ≤ killedBwd d L K hd pE T ω S₁ (a + 1) (a + (m + 1)) v₁ w :=
      killedBwd_nonneg d L K hd hp0 hp1 T ω S₁ (by omega) hb hv1
    have hmv_le : (layerMat d L K hd pE T ω ⟨a, lt_of_lt_of_le halt hb⟩).mulVec
          (killedBwd d L K hd pE T ω S₁ (a + 1) (a + (m + 1)) v₁) z ≤
        (layerMat d L K hd pE T ω ⟨a, lt_of_lt_of_le halt hb⟩).mulVec
          (killedBwd d L K hd pE T ω S₂ (a + 1) (a + (m + 1)) v₂) z :=
      Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (ih_b w) (layerMat_nonneg d L K hd hp0 hp1 T ω _ z w)
    have hmv_nn : 0 ≤ (layerMat d L K hd pE T ω ⟨a, lt_of_lt_of_le halt hb⟩).mulVec
          (killedBwd d L K hd pE T ω S₂ (a + 1) (a + (m + 1)) v₂) z :=
      Finset.sum_nonneg fun w _ =>
        mul_nonneg (layerMat_nonneg d L K hd hp0 hp1 T ω _ z w) ((h1_nn w).trans (ih_b w))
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
    subst ha0; intro y; simp only [killedFwd_self, killProj]; split_ifs <;> simp
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; intro y; simp only [killedFwd_self, killProj]; split_ifs <;> simp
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
        simp_rw [hih, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by ring
      · simp

lemma killedBwd_linear_sum {d L K : ℕ} [NeZero L] (hd : 0 < d) (pE : ℝ)
    (T : Finset (Tor d L)) (ω : Cfg d L K) (S : Finset (Tor d L))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    (A : Finset (Tor d L)) (c : Tor d L → ℝ) :
    ∀ y : Tor d L,
      killedBwd d L K hd pE T ω S a b (fun z => ∑ x ∈ A, c x * deltaT d L x z) y =
        ∑ x ∈ A, c x * killedBwd d L K hd pE T ω S a b (deltaT d L x) y := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
  induction m generalizing a with
  | zero => intro y; simp only [Nat.add_zero, killedBwd_self, killProj]; split_ifs <;> simp
  | succ m ih =>
    intro y
    have halt : a < a + (m + 1) := by omega
    rw [killedBwd_pred d L K hd pE T ω S halt hb]
    have hrew : ∀ x ∈ A, killedBwd d L K hd pE T ω S a (a + (m + 1)) (deltaT d L x) y =
        killedLayer d L K hd pE T ω S ⟨a, lt_of_lt_of_le halt hb⟩
          (killedBwd d L K hd pE T ω S (a + 1) (a + (m + 1)) (deltaT d L x)) y :=
      fun x _ => congr_fun (killedBwd_pred d L K hd pE T ω S halt hb (deltaT d L x)) y
    rw [Finset.sum_congr rfl fun x hx => by rw [hrew x hx]]
    unfold killedLayer killProj
    split_ifs with hy
    · simp only [Matrix.mulVec, dotProduct]
      have hih := ih (a := a + 1) (by omega) (by omega)
      rw [show a + 1 + m = a + (m + 1) by omega] at hih
      simp_rw [hih, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by ring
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

lemma killedBwd_multilap_nonneg {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (S : Finset (Tor d L)) (m : ℕ) (x : Tor d L) :
    ∀ z : Tor d L,
      0 ≤ (killedBwd d L K hd pE T ω S 0 (nS d L K))^[m] (deltaT d L x) z := by
  induction m with
  | zero => intro z; simp only [Function.iterate_zero, id_eq, deltaT]; split_ifs <;> norm_num
  | succ m ih =>
    intro z; rw [Function.iterate_succ_apply']
    exact killedBwd_nonneg d L K hd hp0 hp1 T ω S (Nat.zero_le _) le_rfl ih z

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

lemma killedBwd_multilap_sum_le {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (S : Finset (Tor d L)) (m : ℕ) (x : Tor d L) :
    (∑ z : Tor d L, (killedBwd d L K hd pE T ω S 0 (nS d L K))^[m] (deltaT d L x) z) ≤ 1 := by
  induction m with
  | zero => simp [deltaT]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (killedBwd_sum_le d L K hd hp0 hp1 T ω S (Nat.zero_le _) le_rfl
      (killedBwd_multilap_nonneg hd hp0 hp1 T ω S m x)).trans ih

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

lemma killedBwd_multilap_le_cycleMat_transpose_pow {d L K : ℕ} [NeZero L] (hd : 0 < d) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (S : Finset (Tor d L)) (m : ℕ) (x : Tor d L) :
    ∀ z : Tor d L,
      (killedBwd d L K hd pE T ω S 0 (nS d L K))^[m] (deltaT d L x) z ≤
        (((cycleMat d L K hd pE T ω ^ m).transpose).mulVec (deltaT d L x)) z := by
  induction m with
  | zero => intro z; simp
  | succ m ih =>
    intro z
    rw [Function.iterate_succ_apply', pow_succ, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    have h1 := killedBwd_le_matRange_transpose d L K hd hp0 hp1 T ω S (Nat.zero_le _) le_rfl
      (killedBwd_multilap_nonneg hd hp0 hp1 T ω S m x) z
    have h2 : (cycleMat d L K hd pE T ω).transpose.mulVec
          ((killedBwd d L K hd pE T ω S 0 (nS d L K))^[m] (deltaT d L x)) z ≤
        (cycleMat d L K hd pE T ω).transpose.mulVec
          (((cycleMat d L K hd pE T ω ^ m).transpose).mulVec (deltaT d L x)) z :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w)
        (matRange_nonneg d L K hd hp0 hp1 T ω (Nat.zero_le _) le_rfl w z)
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

lemma killedBwd_multilap_zero_on_blocked {d L K : ℕ} [NeZero L] (hd : 0 < d) (hL : 2 ≤ L)
    (pE : ℝ) (T : Finset (Tor d L)) (ω : Cfg d L K) (S : Finset (Tor d L))
    (m : ℕ) {x : Tor d L} (hx : x ∉ blockedAt d L K hd T ω 0) :
    ∀ z ∈ blockedAt d L K hd T ω 0,
      (killedBwd d L K hd pE T ω S 0 (nS d L K))^[m] (deltaT d L x) z = 0 := by
  induction m with
  | zero =>
    intro z hz; simp only [Function.iterate_zero, id_eq, deltaT]
    split_ifs with h; exact absurd (h ▸ hz) hx; rfl
  | succ m ih =>
    intro z hz
    rw [Function.iterate_succ_apply']
    have ih_last : ∀ w ∈ blockedAt d L K hd T ω ⟨nS d L K, Nat.lt_succ_self _⟩,
        (killedBwd d L K hd pE T ω S 0 (nS d L K))^[m] (deltaT d L x) w = 0 := fun w hw =>
      ih w ((blockedAt_last_eq_zero d L K hd hL T ω) ▸ hw)
    exact killedBwd_zero_on_blocked d L K hd hL pE T ω S (Nat.zero_le _) le_rfl ih_last z hz

private lemma sum_range_sub_tele (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f j - f (j + 1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_range_sub_tele_rev (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f (j + 1) - f j)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private def multiStepKillGen {d L K : ℕ} [NeZero L] (hd : 0 < d) (pE : ℝ)
    (T : Finset (Tor d L)) (x₀ : Tor d L) (A₁ : ℕ) (back : Bool)
    (ω : Cfg d L K) : ℕ → Tor d L → ℝ
  | 0 => deltaT d L x₀
  | m + 1 =>
    if back then
      killedBwd d L K hd pE T ω (ballT d L x₀ (((m + 1) * A₁ : ℕ) : ℝ)) 0 (nS d L K)
        (multiStepKillGen hd pE T x₀ A₁ true ω m)
    else
      killedFwd d L K hd pE T ω (ballT d L x₀ (((m + 1) * A₁ : ℕ) : ℝ)) 0 (nS d L K)
        (multiStepKillGen hd pE T x₀ A₁ false ω m)

/-- Unified multi-lap forward & backward escape bound for `m_laps` full laps plus an extra
sub-lap (`0 → m_s` forward or `m_s → nS` backward) inside `ballT x₀ ((m_laps + 1) * A₁)`. -/
lemma killed_multilap_escape_le {d L K : ℕ} [NeZero L] (hd3 : 3 ≤ d)
    (P : DiscreteCoreParams d hd3) {β pE q : ℝ} (T : Finset (Tor d L)) (x₀ : Tor d L)
    (m_laps A₁ m_s : ℕ) (hm_s : m_s ≤ nS d L K)
    (hL2 : 2 ≤ L) (hβ : 1 ≤ β) (hA₁ : P.C_kp * β ≤ (A₁ : ℝ)) (hK2A : 2 * A₁ ^ 2 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hp_ub : pE ≤ β / (K : ℝ)) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let A_n : ℕ := (m_laps + 1) * A₁
    let S_n : Finset (Tor d L) := ballT d L x₀ (A_n : ℝ)
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      (1 - ∑ z : Tor d L,
        killedFwd d L K (by omega) pE T ω S_n 0 m_s
          ((killedFwd d L K (by omega) pE T ω S_n 0 (nS d L K))^[m_laps] (deltaT d L x₀)) z)) ≤
      ((m_laps + 1 : ℕ) : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) ∧
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      (1 - ∑ z : Tor d L,
        killedBwd d L K (by omega) pE T ω S_n m_s (nS d L K)
          ((killedBwd d L K (by omega) pE T ω S_n 0 (nS d L K))^[m_laps] (deltaT d L x₀)) z)) ≤
      ((m_laps + 1 : ℕ) : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := by
  have hd : 0 < d := by omega
  intro A_n S_n
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
  let S_step : ℕ → Finset (Tor d L) := fun j => ballT d L x₀ ((j * A₁ : ℕ) : ℝ)
  have hS_sub : ∀ j : ℕ, j ≤ m_laps + 1 → S_step j ⊆ S_n := fun j hj u hu => by
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 : ((j * A₁ : ℕ) : ℝ) ≤ (A_n : ℝ) := by exact_mod_cast Nat.mul_le_mul_right A₁ hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1.trans h2⟩
  have hcard_le : ∀ j ≤ m_laps, ((S_step j).card : ℝ) ≤ ((2 * A_n + 1 : ℕ) : ℝ) ^ d := fun j hj => by
    have h1 : (S_step j).card ≤ S_n.card := Finset.card_le_card (hS_sub j (by omega))
    exact_mod_cast h1.trans (card_ballT_le d L x₀ A_n)
  have hball_sub : ∀ j : ℕ, ∀ x ∈ S_step j, ballT d L x (A₁ : ℝ) ⊆ S_step (j + 1) := fun j x hx y hy => by
    have h1 : rhoT y x ≤ (A₁ : ℝ) := (Finset.mem_filter.mp hy).2
    have h2 : rhoT x x₀ ≤ ((j * A₁ : ℕ) : ℝ) := (Finset.mem_filter.mp hx).2
    have htri := rhoT_triangle y x x₀
    have hadd : ((j * A₁ : ℕ) : ℝ) + (A₁ : ℝ) = (((j + 1) * A₁ : ℕ) : ℝ) := by push_cast; ring
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by linarith⟩
  constructor
  · -- Forward branch:
    let w : ℕ → Cfg d L K → Tor d L → ℝ := fun j ω => multiStepKillGen hd pE T x₀ A₁ false ω j
    have hw_nn : ∀ j ω z, 0 ≤ w j ω z := fun j ω => by
      induction j with
      | zero => intro z; simp only [w, multiStepKillGen, deltaT]; split_ifs <;> norm_num
      | succ m ih =>
        exact killedFwd_nonneg d L K hd hp0 hp1 T ω (S_step (m + 1)) (Nat.zero_le _) le_rfl ih
    have hw_sum_le : ∀ j ω, (∑ z : Tor d L, w j ω z) ≤ 1 := fun j ω => by
      induction j with
      | zero => simp [w, multiStepKillGen, deltaT]
      | succ m ih =>
        exact (killedFwd_sum_le d L K hd hp0 hp1 T ω (S_step (m + 1)) (Nat.zero_le _) le_rfl (hw_nn m ω)).trans ih
    have hw_supp : ∀ j ω z, z ∉ S_step j → w j ω z = 0 := fun j ω => by
      induction j with
      | zero =>
        intro z hz
        have hne : z ≠ x₀ := fun h => hz (by subst h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rhoT_self]⟩)
        simp [w, multiStepKillGen, deltaT, hne]
      | succ m _ =>
        intro z hz; exact killedFwd_support d L K hd pE T ω (S_step (m + 1)) (Nat.zero_le _) le_rfl _ hz
    have hw_le_iter : ∀ j ≤ m_laps, ∀ ω z,
        w j ω z ≤ (killedFwd d L K hd pE T ω S_n 0 (nS d L K))^[j] (deltaT d L x₀) z := by
      intro j hj ω
      induction j with
      | zero => intro z; exact le_rfl
      | succ m ih =>
        intro z; rw [Function.iterate_succ_apply']
        exact killedFwd_mono_set_vec hd hp0 hp1 T ω (hS_sub (m + 1) (by omega))
          (Nat.zero_le _) le_rfl (hw_nn m ω) (ih (by omega)) z
    have hstep_esc : ∀ j ≤ m_laps, ∀ b_end ≤ nS d L K,
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ((∑ z : Tor d L, w j ω z) -
            ∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (j + 1)) 0 b_end (w j ω) z)) ≤
        ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := by
      intro j hj b_end hb_end
      have hpt : ∀ ω : Cfg d L K,
          (∑ z : Tor d L, w j ω z) -
            (∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (j + 1)) 0 b_end (w j ω) z) ≤
          ∑ x ∈ S_step j,
            (1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z) := fun ω => by
        have hw_rep : w j ω = fun z => ∑ x ∈ S_step j, w j ω x * deltaT d L x z := by
          funext z
          by_cases hz : z ∈ S_step j
          · rw [Finset.sum_eq_single z]; · simp [deltaT]
            · intro x _ hne; simp [deltaT, Ne.symm hne]
            · intro h; exact absurd hz h
          · rw [hw_supp j ω z hz]; symm; refine Finset.sum_eq_zero fun x hx => ?_
            have hne : z ≠ x := fun h => hz (h ▸ hx)
            simp [deltaT, hne]
        have hsum_w : (∑ z : Tor d L, w j ω z) = ∑ x ∈ S_step j, w j ω x := by
          symm; exact Finset.sum_subset (Finset.subset_univ _) fun z _ hz => hw_supp j ω z hz
        have hlin : (∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (j + 1)) 0 b_end (w j ω) z) =
            ∑ x ∈ S_step j, w j ω x *
              (∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (j + 1)) 0 b_end (deltaT d L x) z) := by
          have h1 : ∀ z : Tor d L, killedFwd d L K hd pE T ω (S_step (j + 1)) 0 b_end (w j ω) z =
              ∑ x ∈ S_step j, w j ω x * killedFwd d L K hd pE T ω (S_step (j + 1)) 0 b_end (deltaT d L x) z := by
            intro z; conv_lhs => rw [hw_rep]
            exact killedFwd_linear_sum hd pE T ω (S_step (j + 1)) (Nat.zero_le _) hb_end (S_step j) (w j ω) z
          simp_rw [h1]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        rw [hsum_w, hlin, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun x hx => ?_
        have hx_le1 : w j ω x ≤ 1 :=
          (Finset.single_le_sum (fun z _ => hw_nn j ω z) (Finset.mem_univ x)).trans (hw_sum_le j ω)
        have hmono : (∑ z : Tor d L, killedFwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z) ≤
            ∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (j + 1)) 0 b_end (deltaT d L x) z :=
          Finset.sum_le_sum fun z _ =>
            killedFwd_mono_set_vec hd hp0 hp1 T ω (hball_sub j x hx) (Nat.zero_le _) hb_end
              (fun u => by unfold deltaT; split_ifs <;> norm_num) (fun _ => le_rfl) z
        have hrem_nn : 0 ≤ 1 - ∑ z : Tor d L,
            killedFwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z := by
          have hs1 := killedFwd_sum_le d L K hd hp0 hp1 T ω (ballT d L x (A₁ : ℝ)) (Nat.zero_le _) hb_end
            (v := deltaT d L x) (fun u => by unfold deltaT; split_ifs <;> norm_num)
          have hd1 : (∑ u : Tor d L, deltaT d L x u) = 1 := by unfold deltaT; simp
          linarith
        calc w j ω x - w j ω x * ∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (j + 1)) 0 b_end (deltaT d L x) z
            = w j ω x * (1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (j + 1)) 0 b_end (deltaT d L x) z) := by ring
          _ ≤ w j ω x * (1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z) :=
              mul_le_mul_of_nonneg_left (by linarith) (hw_nn j ω x)
          _ ≤ 1 * (1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z) :=
              mul_le_mul_of_nonneg_right hx_le1 hrem_nn
          _ = 1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z := one_mul _
      calc (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              ((∑ z : Tor d L, w j ω z) -
                ∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (j + 1)) 0 b_end (w j ω) z))
          ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              ∑ x ∈ S_step j,
                (1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hcfg_nn ω)
        _ = ∑ x ∈ S_step j, ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              (1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) 0 b_end (deltaT d L x) z) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ ∑ _x ∈ S_step j, 2 * Real.exp (-P.c_kp * β) :=
            Finset.sum_le_sum fun x _ =>
              (P.hEscBounds L K A₁ T x hL2 hβ hA₁ hK2A hp0 hp_ub hq0 hq1 (Nat.zero_le _) hb_end).1
        _ = ((S_step j).card : ℝ) * (2 * Real.exp (-P.c_kp * β)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) :=
            mul_le_mul_of_nonneg_right (hcard_le j hj) (by positivity)
    have htele : ∀ ω : Cfg d L K,
        1 - (∑ z : Tor d L, killedFwd d L K hd pE T ω S_n 0 m_s
            ((killedFwd d L K hd pE T ω S_n 0 (nS d L K))^[m_laps] (deltaT d L x₀)) z) ≤
        (∑ j ∈ Finset.range m_laps,
          ((∑ z : Tor d L, w j ω z) -
            ∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (j + 1)) 0 (nS d L K) (w j ω) z)) +
        ((∑ z : Tor d L, w m_laps ω z) -
          ∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (m_laps + 1)) 0 m_s (w m_laps ω) z) := fun ω => by
      have htsum : (∑ j ∈ Finset.range m_laps,
            ((∑ z : Tor d L, w j ω z) -
              ∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (j + 1)) 0 (nS d L K) (w j ω) z)) =
          (∑ z : Tor d L, w 0 ω z) - (∑ z : Tor d L, w m_laps ω z) :=
        sum_range_sub_tele (fun j => ∑ z : Tor d L, w j ω z) m_laps
      have hw0 : (∑ z : Tor d L, w 0 ω z) = 1 := by simp [w, multiStepKillGen, deltaT]
      have hlast_le : (∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (m_laps + 1)) 0 m_s (w m_laps ω) z) ≤
          ∑ z : Tor d L, killedFwd d L K hd pE T ω S_n 0 m_s
            ((killedFwd d L K hd pE T ω S_n 0 (nS d L K))^[m_laps] (deltaT d L x₀)) z :=
        Finset.sum_le_sum fun z _ =>
          killedFwd_mono_set_vec hd hp0 hp1 T ω (hS_sub (m_laps + 1) le_rfl)
            (Nat.zero_le _) hm_s (hw_nn m_laps ω) (hw_le_iter m_laps le_rfl ω) z
      linarith
    calc (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            (1 - ∑ z : Tor d L, killedFwd d L K hd pE T ω S_n 0 m_s
              ((killedFwd d L K hd pE T ω S_n 0 (nS d L K))^[m_laps] (deltaT d L x₀)) z))
        ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ((∑ j ∈ Finset.range m_laps,
              ((∑ z : Tor d L, w j ω z) -
                ∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (j + 1)) 0 (nS d L K) (w j ω) z)) +
            ((∑ z : Tor d L, w m_laps ω z) -
              ∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (m_laps + 1)) 0 m_s (w m_laps ω) z)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (htele ω) (hcfg_nn ω)
      _ = (∑ j ∈ Finset.range m_laps, ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ((∑ z : Tor d L, w j ω z) -
              ∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (j + 1)) 0 (nS d L K) (w j ω) z)) +
          (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ((∑ z : Tor d L, w m_laps ω z) -
              ∑ z : Tor d L, killedFwd d L K hd pE T ω (S_step (m_laps + 1)) 0 m_s (w m_laps ω) z)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ (∑ _j ∈ Finset.range m_laps, ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β))) +
          ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := by
          exact add_le_add
            (Finset.sum_le_sum fun j hj => hstep_esc j (by have := Finset.mem_range.mp hj; omega) (nS d L K) le_rfl)
            (hstep_esc m_laps le_rfl m_s hm_s)
      _ = ((m_laps + 1 : ℕ) : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  · -- Backward branch:
    let w : ℕ → Cfg d L K → Tor d L → ℝ := fun j ω => multiStepKillGen hd pE T x₀ A₁ true ω j
    have hw_nn : ∀ j ω z, 0 ≤ w j ω z := fun j ω => by
      induction j with
      | zero => intro z; simp only [w, multiStepKillGen, deltaT]; split_ifs <;> norm_num
      | succ m ih =>
        exact killedBwd_nonneg d L K hd hp0 hp1 T ω (S_step (m + 1)) (Nat.zero_le _) le_rfl ih
    have hw_sum_le : ∀ j ω, (∑ z : Tor d L, w j ω z) ≤ 1 := fun j ω => by
      induction j with
      | zero => simp [w, multiStepKillGen, deltaT]
      | succ m ih =>
        exact (killedBwd_sum_le d L K hd hp0 hp1 T ω (S_step (m + 1)) (Nat.zero_le _) le_rfl (hw_nn m ω)).trans ih
    have hw_supp : ∀ j ω z, z ∉ S_step j → w j ω z = 0 := fun j ω => by
      induction j with
      | zero =>
        intro z hz
        have hne : z ≠ x₀ := fun h => hz (by subst h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rhoT_self]⟩)
        simp [w, multiStepKillGen, deltaT, hne]
      | succ m _ =>
        intro z hz; exact killedBwd_support d L K hd pE T ω (S_step (m + 1)) (Nat.zero_le _) le_rfl _ hz
    have hw_le_iter : ∀ j ≤ m_laps, ∀ ω z,
        w j ω z ≤ (killedBwd d L K hd pE T ω S_n 0 (nS d L K))^[j] (deltaT d L x₀) z := by
      intro j hj ω
      induction j with
      | zero => intro z; exact le_rfl
      | succ m ih =>
        intro z; rw [Function.iterate_succ_apply']
        exact killedBwd_mono_set_vec hd hp0 hp1 T ω (hS_sub (m + 1) (by omega))
          (Nat.zero_le _) le_rfl (hw_nn m ω) (ih (by omega)) z
    have hstep_esc : ∀ j ≤ m_laps, ∀ a_start ≤ nS d L K,
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ((∑ z : Tor d L, w j ω z) -
            ∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (j + 1)) a_start (nS d L K) (w j ω) z)) ≤
        ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := by
      intro j hj a_start ha_start
      have hpt : ∀ ω : Cfg d L K,
          (∑ z : Tor d L, w j ω z) -
            (∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (j + 1)) a_start (nS d L K) (w j ω) z) ≤
          ∑ x ∈ S_step j,
            (1 - ∑ z : Tor d L, killedBwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) a_start (nS d L K) (deltaT d L x) z) := fun ω => by
        have hw_rep : w j ω = fun z => ∑ x ∈ S_step j, w j ω x * deltaT d L x z := by
          funext z
          by_cases hz : z ∈ S_step j
          · rw [Finset.sum_eq_single z]; · simp [deltaT]
            · intro x _ hne; simp [deltaT, Ne.symm hne]
            · intro h; exact absurd hz h
          · rw [hw_supp j ω z hz]; symm; refine Finset.sum_eq_zero fun x hx => ?_
            have hne : z ≠ x := fun h => hz (h ▸ hx)
            simp [deltaT, hne]
        have hsum_w : (∑ z : Tor d L, w j ω z) = ∑ x ∈ S_step j, w j ω x := by
          symm; exact Finset.sum_subset (Finset.subset_univ _) fun z _ hz => hw_supp j ω z hz
        have hlin : (∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (j + 1)) a_start (nS d L K) (w j ω) z) =
            ∑ x ∈ S_step j, w j ω x *
              (∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (j + 1)) a_start (nS d L K) (deltaT d L x) z) := by
          have h1 : ∀ z : Tor d L, killedBwd d L K hd pE T ω (S_step (j + 1)) a_start (nS d L K) (w j ω) z =
              ∑ x ∈ S_step j, w j ω x * killedBwd d L K hd pE T ω (S_step (j + 1)) a_start (nS d L K) (deltaT d L x) z := by
            intro z; conv_lhs => rw [hw_rep]
            exact killedBwd_linear_sum hd pE T ω (S_step (j + 1)) ha_start le_rfl (S_step j) (w j ω) z
          simp_rw [h1]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        rw [hsum_w, hlin, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun x hx => ?_
        have hx_le1 : w j ω x ≤ 1 :=
          (Finset.single_le_sum (fun z _ => hw_nn j ω z) (Finset.mem_univ x)).trans (hw_sum_le j ω)
        have hmono : (∑ z : Tor d L, killedBwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) a_start (nS d L K) (deltaT d L x) z) ≤
            ∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (j + 1)) a_start (nS d L K) (deltaT d L x) z :=
          Finset.sum_le_sum fun z _ =>
            killedBwd_mono_set_vec hd hp0 hp1 T ω (hball_sub j x hx) ha_start le_rfl
              (fun u => by unfold deltaT; split_ifs <;> norm_num) (fun _ => le_rfl) z
        have hrem_nn : 0 ≤ 1 - ∑ z : Tor d L,
            killedBwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) a_start (nS d L K) (deltaT d L x) z := by
          have hs1 := killedBwd_sum_le d L K hd hp0 hp1 T ω (ballT d L x (A₁ : ℝ)) ha_start le_rfl
            (v := deltaT d L x) (fun u => by unfold deltaT; split_ifs <;> norm_num)
          have hd1 : (∑ u : Tor d L, deltaT d L x u) = 1 := by unfold deltaT; simp
          linarith
        calc w j ω x - w j ω x * ∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (j + 1)) a_start (nS d L K) (deltaT d L x) z
            = w j ω x * (1 - ∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (j + 1)) a_start (nS d L K) (deltaT d L x) z) := by ring
          _ ≤ w j ω x * (1 - ∑ z : Tor d L, killedBwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) a_start (nS d L K) (deltaT d L x) z) :=
              mul_le_mul_of_nonneg_left (by linarith) (hw_nn j ω x)
          _ ≤ 1 * (1 - ∑ z : Tor d L, killedBwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) a_start (nS d L K) (deltaT d L x) z) :=
              mul_le_mul_of_nonneg_right hx_le1 hrem_nn
          _ = 1 - ∑ z : Tor d L, killedBwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) a_start (nS d L K) (deltaT d L x) z := one_mul _
      calc (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              ((∑ z : Tor d L, w j ω z) -
                ∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (j + 1)) a_start (nS d L K) (w j ω) z))
          ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              ∑ x ∈ S_step j,
                (1 - ∑ z : Tor d L, killedBwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) a_start (nS d L K) (deltaT d L x) z) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hcfg_nn ω)
        _ = ∑ x ∈ S_step j, ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              (1 - ∑ z : Tor d L, killedBwd d L K hd pE T ω (ballT d L x (A₁ : ℝ)) a_start (nS d L K) (deltaT d L x) z) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ ∑ _x ∈ S_step j, 2 * Real.exp (-P.c_kp * β) :=
            Finset.sum_le_sum fun x _ =>
              (P.hEscBounds L K A₁ T x hL2 hβ hA₁ hK2A hp0 hp_ub hq0 hq1 ha_start le_rfl).2
        _ = ((S_step j).card : ℝ) * (2 * Real.exp (-P.c_kp * β)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) :=
            mul_le_mul_of_nonneg_right (hcard_le j hj) (by positivity)
    have htele : ∀ ω : Cfg d L K,
        1 - (∑ z : Tor d L, killedBwd d L K hd pE T ω S_n m_s (nS d L K)
            ((killedBwd d L K hd pE T ω S_n 0 (nS d L K))^[m_laps] (deltaT d L x₀)) z) ≤
        (∑ j ∈ Finset.range m_laps,
          ((∑ z : Tor d L, w j ω z) -
            ∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (j + 1)) 0 (nS d L K) (w j ω) z)) +
        ((∑ z : Tor d L, w m_laps ω z) -
          ∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (m_laps + 1)) m_s (nS d L K) (w m_laps ω) z) := fun ω => by
      have htsum : (∑ j ∈ Finset.range m_laps,
            ((∑ z : Tor d L, w j ω z) -
              ∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (j + 1)) 0 (nS d L K) (w j ω) z)) =
          (∑ z : Tor d L, w 0 ω z) - (∑ z : Tor d L, w m_laps ω z) :=
        sum_range_sub_tele (fun j => ∑ z : Tor d L, w j ω z) m_laps
      have hw0 : (∑ z : Tor d L, w 0 ω z) = 1 := by simp [w, multiStepKillGen, deltaT]
      have hlast_le : (∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (m_laps + 1)) m_s (nS d L K) (w m_laps ω) z) ≤
          ∑ z : Tor d L, killedBwd d L K hd pE T ω S_n m_s (nS d L K)
            ((killedBwd d L K hd pE T ω S_n 0 (nS d L K))^[m_laps] (deltaT d L x₀)) z :=
        Finset.sum_le_sum fun z _ =>
          killedBwd_mono_set_vec hd hp0 hp1 T ω (hS_sub (m_laps + 1) le_rfl)
            hm_s le_rfl (hw_nn m_laps ω) (hw_le_iter m_laps le_rfl ω) z
      linarith
    calc (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            (1 - ∑ z : Tor d L, killedBwd d L K hd pE T ω S_n m_s (nS d L K)
              ((killedBwd d L K hd pE T ω S_n 0 (nS d L K))^[m_laps] (deltaT d L x₀)) z))
        ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ((∑ j ∈ Finset.range m_laps,
              ((∑ z : Tor d L, w j ω z) -
                ∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (j + 1)) 0 (nS d L K) (w j ω) z)) +
            ((∑ z : Tor d L, w m_laps ω z) -
              ∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (m_laps + 1)) m_s (nS d L K) (w m_laps ω) z)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (htele ω) (hcfg_nn ω)
      _ = (∑ j ∈ Finset.range m_laps, ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ((∑ z : Tor d L, w j ω z) -
              ∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (j + 1)) 0 (nS d L K) (w j ω) z)) +
          (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ((∑ z : Tor d L, w m_laps ω z) -
              ∑ z : Tor d L, killedBwd d L K hd pE T ω (S_step (m_laps + 1)) m_s (nS d L K) (w m_laps ω) z)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ (∑ _j ∈ Finset.range m_laps, ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β))) +
          ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := by
          exact add_le_add
            (Finset.sum_le_sum fun j hj => hstep_esc j (by have := Finset.mem_range.mp hj; omega) 0 (Nat.zero_le _))
            (hstep_esc m_laps le_rfl m_s hm_s)
      _ = ((m_laps + 1 : ℕ) : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-! ## Section 3: General `v`-Dissipation, Slice Dirichlet Bounds & Markov Helpers -/

lemma dissipT_eq_ipT_sub_transpose {d L K : ℕ} [NeZero L] (hd : 0 < d) (pE q : ℝ)
    (T : Finset (Tor d L)) (ω : Cfg d L K) (v : Tor d L → ℝ) :
    dissipT d L K hd pE q T ω v =
      ipT d L v (v - (Umat d L K hd pE q T ω).transpose.mulVec v) := by
  set U := Umat d L K hd pE q T ω
  have hadj : ipT d L v (U.mulVec v) = ipT d L v (U.transpose.mulVec v) := by
    have h1 := ipT_mulVec_adj U v v
    have hsym : ∀ a b : Tor d L → ℝ, ipT d L a b = ipT d L b a := fun a b =>
      Finset.sum_congr rfl fun z _ => mul_comm _ _
    rw [hsym v (U.mulVec v), h1]
  have h1 : dissipT d L K hd pE q T ω v =
      ipT d L v v - (1 / 2 : ℝ) * (ipT d L v (U.mulVec v) + ipT d L v (U.transpose.mulVec v)) := by
    unfold dissipT ipT
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change (∑ x : Tor d L, v x * v x) -
      ((∑ x : Tor d L, v x * ((1 / 2 : ℝ) * (U.mulVec v) x)) +
        ∑ x : Tor d L, v x * ((1 / 2 : ℝ) * (U.transpose.mulVec v) x)) = _
    have hs1 : (∑ x : Tor d L, v x * ((1 / 2 : ℝ) * (U.mulVec v) x)) =
        (1 / 2 : ℝ) * ∑ x : Tor d L, v x * (U.mulVec v) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    have hs2 : (∑ x : Tor d L, v x * ((1 / 2 : ℝ) * (U.transpose.mulVec v) x)) =
        (1 / 2 : ℝ) * ∑ x : Tor d L, v x * (U.transpose.mulVec v) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hs1, hs2]
  have h2 : ipT d L v (v - U.transpose.mulVec v) = ipT d L v v - ipT d L v (U.transpose.mulVec v) := by
    unfold ipT; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2, hadj]; ring

lemma ipT_sub_U_le_two_dissipT {d L K : ℕ} [NeZero L] (hd : 0 < d) (pE q : ℝ)
    (T : Finset (Tor d L)) (ω : Cfg d L K) (v : Tor d L → ℝ) :
    ipT d L v v - ipT d L ((Umat d L K hd pE q T ω).mulVec v) ((Umat d L K hd pE q T ω).mulVec v) ≤
      2 * dissipT d L K hd pE q T ω v ∧
    ipT d L v v - ipT d L ((Umat d L K hd pE q T ω).transpose.mulVec v)
        ((Umat d L K hd pE q T ω).transpose.mulVec v) ≤
      2 * dissipT d L K hd pE q T ω v := by
  set U := Umat d L K hd pE q T ω
  have hid : ∀ w : Tor d L → ℝ, ipT d L v v - ipT d L w w ≤ 2 * ipT d L v (v - w) := fun w => by
    have hnn : 0 ≤ ipT d L (v - w) (v - w) := Finset.sum_nonneg fun z _ => mul_self_nonneg _
    have heq : ipT d L v v - ipT d L w w = 2 * ipT d L v (v - w) - ipT d L (v - w) (v - w) := by
      unfold ipT; simp only [Pi.sub_apply]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    linarith
  have hd_t := dissipT_eq_ipT_sub_transpose hd pE q T ω v
  have hadj : ipT d L v (v - U.mulVec v) = ipT d L v (v - U.transpose.mulVec v) := by
    have h1 : ipT d L v (U.mulVec v) = ipT d L v (U.transpose.mulVec v) := by
      have hsym : ∀ a b : Tor d L → ℝ, ipT d L a b = ipT d L b a := fun a b =>
        Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [hsym v (U.mulVec v), ipT_mulVec_adj U v v]
    have hl : ∀ w : Tor d L → ℝ, ipT d L v (v - w) = ipT d L v v - ipT d L v w := fun w => by
      unfold ipT; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hl, hl, h1]
  rw [hd_t]
  exact ⟨(hid _).trans_eq (by rw [hadj]), hid _⟩

/-- Average Dirichlet energy over all `K` slices for ANY `v : Tor d L → ℝ`, both forward and backward. -/
lemma avg_dirForm_general_le {d L K : ℕ} [NeZero L] (hd : 0 < d) (hL : 2 ≤ L) (hK : 10 ≤ K)
    {β pE q : ℝ} (hβ : 0 < β) (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (ω : Cfg d L K) (v : Tor d L → ℝ) :
    ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      if h : k < K ∧ isBellFreeSlice d L K hd ω k then
        dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
          ((matRange d L K hd pE T ω 0 (k * nE d L)).mulVec v)
      else 0) ≤ 2 * dissipT d L K hd pE q T ω v / β ∧
    ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      if h : k < K ∧ isBellFreeSlice d L K hd ω k then
        dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
          ((matRange d L K hd pE T ω (k * nE d L) (nS d L K)).transpose.mulVec v)
      else 0) ≤ 2 * dissipT d L K hd pE q T ω v / β := by
  have hp1' : pE ≤ 1 := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenom : β ≤ (19 / 10 : ℝ) * pE * (K : ℝ) := by
    have h1 : (99 / 100 : ℝ) * β ≤ pE * (K : ℝ) := by
      rw [mul_div_assoc'] at hp_lb
      exact (div_le_iff₀ hKpos).mp hp_lb
    nlinarith
  have ⟨hdF, hdB⟩ := ipT_sub_U_le_two_dissipT hd pE q T ω v
  have h1q_le : (1 - q) ^ 2 ≤ 1 := by nlinarith
  constructor
  · let y : ℕ → Tor d L → ℝ := fun k => (matRange d L K hd pE T ω 0 (k * nE d L)).mulVec v
    have hy0 : y 0 = v := by simp [y, matRange_self]
    have hyK : y K = (cycleMat d L K hd pE T ω).mulVec v := by simp [y, cycleMat, nS]
    have hU_ip : ipT d L ((Umat d L K hd pE q T ω).mulVec v) ((Umat d L K hd pE q T ω).mulVec v) =
        (1 - q) ^ 2 * ipT d L (y K) (y K) := by
      rw [hyK]; unfold Umat ipT
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hcy_le : ipT d L (y 0) (y 0) - ipT d L (y K) (y K) ≤ 2 * dissipT d L K hd pE q T ω v := by
      have hnn : 0 ≤ ipT d L (y K) (y K) := Finset.sum_nonneg fun x _ => mul_self_nonneg _
      rw [hy0]; nlinarith [hdF, hU_ip]
    have htele : ipT d L (y 0) (y 0) - ipT d L (y K) (y K) =
        ∑ k ∈ Finset.range K, (ipT d L (y k) (y k) - ipT d L (y (k + 1)) (y (k + 1))) :=
      (sum_range_sub_tele (fun k => ipT d L (y k) (y k)) K).symm
    have hsum_dir : (19 / 10 : ℝ) * pE * (∑ k ∈ Finset.range K,
        if h : k < K ∧ isBellFreeSlice d L K hd ω k then
          dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩) (y k)
        else 0) ≤ ipT d L (y 0) (y 0) - ipT d L (y K) (y K) := by
      rw [htele, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hy_step : y (k + 1) =
          (matRange d L K hd pE T ω (k * nE d L) ((k + 1) * nE d L)).mulVec (y k) := by
        dsimp only [y]; rw [Matrix.mulVec_mulVec]
        congr 1
        exact (matRange_mul d L K hd pE T ω (Nat.zero_le _)
          (Nat.mul_le_mul_right _ (Nat.le_succ k)) (Nat.mul_le_mul_right _ hk_lt)).symm
      by_cases hbf : isBellFreeSlice d L K hd ω k
      · simp only [hk_lt, hbf, and_self, ↓reduceDIte]
        rw [hy_step]
        exact matRange_slice_dirForm_le d L K hd hL hp0 hp1 hp_small T ω ⟨k, hk_lt⟩ hbf (y k)
      · simp only [hk_lt, hbf, and_false, ↓reduceDIte, mul_zero]
        rw [hy_step]
        have hdrop := matRange_ip_le d L K hd hL hp0 hp1' T ω
          (Nat.mul_le_mul_right _ (Nat.le_succ k)) (Nat.mul_le_mul_right _ hk_lt) (y k)
        linarith
    have hS_nn : 0 ≤ ∑ k ∈ Finset.range K,
        if h : k < K ∧ isBellFreeSlice d L K hd ω k then
          dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩) (y k)
        else 0 := Finset.sum_nonneg fun k _ => by
      split_ifs; exact dirForm_nonneg d L _ _; exact le_rfl
    have h1 : β * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        if h : k < K ∧ isBellFreeSlice d L K hd ω k then
          dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩) (y k)
        else 0) ≤ 2 * dissipT d L K hd pE q T ω v := by
      calc β * ((K : ℝ)⁻¹ * _)
          ≤ ((19 / 10 : ℝ) * pE * (K : ℝ)) * ((K : ℝ)⁻¹ * _) :=
            mul_le_mul_of_nonneg_right hdenom (mul_nonneg (inv_nonneg.mpr hKpos.le) hS_nn)
        _ = (19 / 10 : ℝ) * pE * _ := by field_simp [hKpos.ne']
        _ ≤ 2 * dissipT d L K hd pE q T ω v := hsum_dir.trans hcy_le
    exact (le_div_iff₀ hβ).mpr (by linarith)
  · let w : ℕ → Tor d L → ℝ := fun k => (matRange d L K hd pE T ω (k * nE d L) (nS d L K)).transpose.mulVec v
    have hwK : w K = v := by simp [w, nS, matRange_self]
    have hw0 : w 0 = (cycleMat d L K hd pE T ω).transpose.mulVec v := by simp [w, cycleMat]
    have hU_ip : ipT d L ((Umat d L K hd pE q T ω).transpose.mulVec v)
          ((Umat d L K hd pE q T ω).transpose.mulVec v) =
        (1 - q) ^ 2 * ipT d L (w 0) (w 0) := by
      rw [hw0]; unfold Umat ipT
      simp only [Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hcy_le : ipT d L (w K) (w K) - ipT d L (w 0) (w 0) ≤ 2 * dissipT d L K hd pE q T ω v := by
      have hnn : 0 ≤ ipT d L (w 0) (w 0) := Finset.sum_nonneg fun x _ => mul_self_nonneg _
      rw [hwK]; nlinarith [hdB, hU_ip]
    have htele : ipT d L (w K) (w K) - ipT d L (w 0) (w 0) =
        ∑ k ∈ Finset.range K, (ipT d L (w (k + 1)) (w (k + 1)) - ipT d L (w k) (w k)) :=
      (sum_range_sub_tele_rev (fun k => ipT d L (w k) (w k)) K).symm
    have hsum_dir : (19 / 10 : ℝ) * pE * (∑ k ∈ Finset.range K,
        if h : k < K ∧ isBellFreeSlice d L K hd ω k then
          dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩) (w k)
        else 0) ≤ ipT d L (w K) (w K) - ipT d L (w 0) (w 0) := by
      rw [htele, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hw_step : w k =
          (matRange d L K hd pE T ω (k * nE d L) ((k + 1) * nE d L)).transpose.mulVec (w (k + 1)) := by
        dsimp only [w]; rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
        congr 2
        exact (matRange_mul d L K hd pE T ω (Nat.mul_le_mul_right _ (Nat.le_succ k))
          (Nat.mul_le_mul_right _ hk_lt) le_rfl).symm
      by_cases hbf : isBellFreeSlice d L K hd ω k
      · simp only [hk_lt, hbf, and_self, ↓reduceDIte]
        rw [hw_step]
        exact matRange_transpose_slice_dirForm_le d L K hd hL hp0 hp1 hp_small T ω ⟨k, hk_lt⟩ hbf (w (k + 1))
      · simp only [hk_lt, hbf, and_false, ↓reduceDIte, mul_zero]
        rw [hw_step]
        have hdrop := matRange_transpose_ip_le d L K hd hL hp0 hp1' T ω
          (Nat.mul_le_mul_right _ (Nat.le_succ k)) (Nat.mul_le_mul_right _ hk_lt) (w (k + 1))
        linarith
    have hS_nn : 0 ≤ ∑ k ∈ Finset.range K,
        if h : k < K ∧ isBellFreeSlice d L K hd ω k then
          dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩) (w k)
        else 0 := Finset.sum_nonneg fun k _ => by
      split_ifs; exact dirForm_nonneg d L _ _; exact le_rfl
    have h1 : β * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        if h : k < K ∧ isBellFreeSlice d L K hd ω k then
          dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩) (w k)
        else 0) ≤ 2 * dissipT d L K hd pE q T ω v := by
      calc β * ((K : ℝ)⁻¹ * _)
          ≤ ((19 / 10 : ℝ) * pE * (K : ℝ)) * ((K : ℝ)⁻¹ * _) :=
            mul_le_mul_of_nonneg_right hdenom (mul_nonneg (inv_nonneg.mpr hKpos.le) hS_nn)
        _ = (19 / 10 : ℝ) * pE * _ := by field_simp [hKpos.ne']
        _ ≤ 2 * dissipT d L K hd pE q T ω v := hsum_dir.trans hcy_le
    exact (le_div_iff₀ hβ).mpr (by linarith)

/-- Markov bound on the probability that fewer than `req` slices in `I` are good. -/
lemma prob_not_good_window_le {d L K : ℕ} [NeZero L]
    {pE q P_bad : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (I : Finset ℕ) (req : ℕ) (hreq : req < I.card)
    (isGood : Cfg d L K → ℕ → Prop) [∀ ω, DecidablePred (isGood ω)]
    (hbad : ∀ k ∈ I, (∑ ω : Cfg d L K, if ¬ isGood ω k then cfgMass d L K pE q ω else 0) ≤ P_bad) :
    (∑ ω : Cfg d L K,
      if ¬ (req ≤ (I.filter (isGood ω)).card) then cfgMass d L K pE q ω else 0) ≤
      ((I.card : ℝ) / ((I.card - req : ℕ) : ℝ)) * P_bad := by
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
  have hgap_pos : (0 : ℝ) < ((I.card - req : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmarkov : ((I.card - req : ℕ) : ℝ) *
      (∑ ω : Cfg d L K, if ¬ (req ≤ (I.filter (isGood ω)).card) then cfgMass d L K pE q ω else 0) ≤
      (I.card : ℝ) * P_bad := by
    rw [Finset.mul_sum]
    calc (∑ ω : Cfg d L K, ((I.card - req : ℕ) : ℝ) *
            (if ¬ (req ≤ (I.filter (isGood ω)).card) then cfgMass d L K pE q ω else 0))
        ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ∑ k ∈ I, if ¬ isGood ω k then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hgood : req ≤ (I.filter (isGood ω)).card
          · simp only [hgood, not_true_eq_false, ↓reduceIte, mul_zero]
            exact mul_nonneg (hcfg_nn ω) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          · simp only [hgood, not_false_eq_true, ↓reduceIte]
            have hcomp : (I.filter (isGood ω)).card + (I.filter (fun k => ¬ isGood ω k)).card = I.card := by
              rw [← Finset.card_union_of_disjoint
                (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
              have hunion : I.filter (isGood ω) ∪ I.filter (fun k => ¬ isGood ω k) = I := by
                ext k; simp only [Finset.mem_union, Finset.mem_filter]; tauto
              rw [hunion]
            have hge : ((I.card - req : ℕ) : ℝ) ≤ ((I.filter (fun k => ¬ isGood ω k)).card : ℝ) := by
              exact_mod_cast (show I.card - req ≤ (I.filter (fun k => ¬ isGood ω k)).card by omega)
            rw [Finset.sum_boole, mul_comm ((I.card - req : ℕ) : ℝ)]
            exact mul_le_mul_of_nonneg_left hge (hcfg_nn ω)
      _ = ∑ k ∈ I, ∑ ω : Cfg d L K, if ¬ isGood ω k then cfgMass d L K pE q ω else 0 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      _ ≤ ∑ _k ∈ I, P_bad := Finset.sum_le_sum hbad
      _ = (I.card : ℝ) * P_bad := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_mul_eq_mul_div, le_div_iff₀ hgap_pos]
  linarith

lemma avg_sqrt_le_sqrt_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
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

end DiscreteMultiLap

end TothCapstone

end
