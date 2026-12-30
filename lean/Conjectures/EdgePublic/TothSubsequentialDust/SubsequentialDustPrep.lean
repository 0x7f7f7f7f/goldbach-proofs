import Mathlib
import Conjectures.EdgePublic.TothSubsequentialDust.BootstrapDescent
import Conjectures.EdgePublic.TothSubsequentialDust.HoleRWComparison

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothSubDust

/-!
# Sharp Subsequential Dust Preparation Lemmas

This module combines:
- Piece (i) (`offdiag_multiperiod_le` in `MultiPeriodDecay`),
- Piece (ii) (`diag_multiperiod_le` in `HoleRWComparison`),
- Piece (iii) (`delayed_tail_ipX_le` in `MultiPeriodDecay`),
- the downward sparse-pin bootstrap (`BootstrapDescent`),
- the torus RW return-sum asymptotics (`TorusHeatKernel`),
- the moment-to-a.s. weak-limit transfer (`RanksWeakLimit`), and
- Half 1 (`toth_subsequential_dust_lower_bound` in `LocalBoxCoupling`)

to prove the full `TothSubsequentialDust` theorem.
-/

section HelperBounds

private lemma integrable_finset_sum_sdm {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_sdm {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hti := integrable_finset_sum_sdm t f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i t)) hti,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- `s₀`-step iteration of the killed return equation:
`rT ≤ ∑_{j=1}^{s₀} (diag_j + offdiag_j) + (1/m) * E[ipX (K^{s₀} η) g]`. -/
lemma rT_le_sum_diag_offdiag_tail {d l s₀ : ℕ} (hd1 : 1 ≤ d) (hs₀ : 1 ≤ s₀)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    {T : Finset (X d l)} (hT : T.Nonempty) :
    let μ := jointMeasure d l β q
    rT d l β q T ≤
      (∑ j ∈ Finset.Icc 1 s₀,
        ((∑ x ∈ T, ∫ ω, ((contKernel d l β T ω) ^ j) x x ∂μ) / (T.card : ℝ) +
         (∑ x ∈ T, ∑ y ∈ T.erase x, ∫ ω, ((contKernel d l β T ω) ^ j) y x ∂μ) / (T.card : ℝ))) +
      (∫ ω, ipX (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) (gCont d l β q T ω) ∂μ) / (T.card : ℝ) := by
  intro μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβ.le hq0.le hq1.le
  have hm_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hK_pow_ds (ω : TimedConf (E d l) × (X d l → Bool)) (k : ℕ) :
      isDoublyStoch ((contKernel d l β T ω) ^ k) := by
    induction k with
    | zero => exact isDoublyStoch_one
    | succ k ih => rw [pow_succ']; exact isDoublyStoch_mul (isDoublyStoch_contKernel β T ω) ih
  have hK_pow_meas : ∀ (k : ℕ) (y x : X d l), Measurable fun ω => ((contKernel d l β T ω) ^ k) y x := by
    intro k; induction k with
    | zero => intro y x; simp only [pow_zero]; exact measurable_const
    | succ k ih =>
      intro y x
      have heq : (fun ω => ((contKernel d l β T ω) ^ (k + 1)) y x) =
          fun ω => ∑ w : X d l, contKernel d l β T ω y w * ((contKernel d l β T ω) ^ k) w x := by
        funext ω; rw [pow_succ', Matrix.mul_apply]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun w _ =>
        (measurable_contKernel_entry β T y w).mul (ih w x)
  have hentry_int (k : ℕ) (y x : X d l) :
      Integrable (fun ω => ((contKernel d l β T ω) ^ k) y x) μ := by
    refine Integrable.of_bound (hK_pow_meas k y x).aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    have hds := hK_pow_ds ω k
    rw [Real.norm_eq_abs, abs_of_nonneg (hds.1 y x)]
    exact (Finset.single_le_sum (fun w _ => hds.1 y w) (Finset.mem_univ x)).trans_eq (hds.2.1 y)
  have htail_int : Integrable (fun ω =>
      ipX (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) (gCont d l β q T ω)) μ := by
    have hm : Measurable (fun ω =>
        ipX (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) (gCont d l β q T ω)) := by
      unfold ipX
      refine Finset.measurable_sum Finset.univ fun y _ => ?_
      have hmul : Measurable (fun ω => (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) y) := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum Finset.univ fun x _ => (hK_pow_meas s₀ y x).mul measurable_const
      exact hmul.mul (measurable_gCont hd1 hβ hq0 hq1 hT y)
    refine Integrable.of_bound hm.aestronglyMeasurable (T.card : ℝ) (Eventually.of_forall fun ω => ?_)
    have hkrk := killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT
    have hds := hK_pow_ds ω s₀
    have hnn : 0 ≤ ipX (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) (gCont d l β q T ω) :=
      Finset.sum_nonneg fun y _ => mul_nonneg
        (Finset.sum_nonneg fun x _ => mul_nonneg (hds.1 y x) (by unfold etaX; split_ifs <;> norm_num))
        (hkrk.2.2.2.2.2.1 y).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold ipX
    calc (∑ y : X d l, (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) y * gCont d l β q T ω y)
        ≤ ∑ y : X d l, (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) y :=
          Finset.sum_le_sum fun y _ => mul_le_of_le_one_right
            (Finset.sum_nonneg fun x _ => mul_nonneg (hds.1 y x) (by unfold etaX; split_ifs <;> norm_num))
            (hkrk.2.2.2.2.2.1 y).2
      _ = ∑ x : X d l, (∑ y : X d l, ((contKernel d l β T ω) ^ s₀) y x) * etaX T x := by
          simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ x : X d l, etaX T x := Finset.sum_congr rfl fun x _ => by rw [hds.2.2 x, one_mul]
      _ = (T.card : ℝ) := by
          unfold etaX; rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Pointwise `s₀`-step inequality
  have hpt (ω : TimedConf (E d l) × (X d l → Bool)) :
      ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (retVecX (contKernel d l β T ω) q T) ≤
        (∑ j ∈ Finset.Icc 1 s₀,
          ((∑ x ∈ T, ((contKernel d l β T ω) ^ j) x x) +
           (∑ x ∈ T, ∑ y ∈ T.erase x, ((contKernel d l β T ω) ^ j) y x))) +
        ipX (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) (gCont d l β q T ω) := by
    set K := contKernel d l β T ω
    set η := etaX T
    set f := retVecX K q T
    set g := gCont d l β q T ω
    have hKds : isDoublyStoch K := isDoublyStoch_contKernel β T ω
    have hkrk := killedReturnKernel_X hKds hq0 hq1 hT
    have hf_eq : f = η + g := by funext x; dsimp only [g, gCont, f, η, K]; simp
    have hη_nn (x : X d l) : 0 ≤ η x := by dsimp only [η, etaX]; split_ifs <;> norm_num
    have hg_nn (x : X d l) : 0 ≤ g x := (hkrk.2.2.2.2.2.1 x).1
    have hf_nn (x : X d l) : 0 ≤ f x := (hkrk.2.1 x).1
    have hstep_g (x : X d l) : g x ≤ (K.transpose.mulVec η) x + (K.transpose.mulVec g) x := by
      by_cases hx : x ∈ T
      · have hg0 : g x = 0 := hkrk.2.2.2.2.2.2.1 x hx
        rw [hg0]
        exact add_nonneg
          (Finset.sum_nonneg fun y _ => mul_nonneg (hKds.1 y x) (hη_nn y))
          (Finset.sum_nonneg fun y _ => mul_nonneg (hKds.1 y x) (hg_nn y))
      · have hη0 : η x = 0 := by dsimp only [η, etaX]; rw [ite_eq_right hx]
        have hgx : g x = f x := by have hfx_eq : f x = η x + g x := congrFun hf_eq x; linarith
        have hfx : f x = (((1 - q) • K).transpose.mulVec f) x := hkrk.2.2.2.1 x hx
        have hrew : (((1 - q) • K).transpose.mulVec f) x = (1 - q) * (K.transpose.mulVec f) x := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        have hKf_nn : 0 ≤ (K.transpose.mulVec f) x :=
          Finset.sum_nonneg fun y _ => mul_nonneg (hKds.1 y x) (hf_nn y)
        have hle1 : (1 - q) * (K.transpose.mulVec f) x ≤ (K.transpose.mulVec f) x :=
          mul_le_of_le_one_left hKf_nn (by linarith)
        have hadd : (K.transpose.mulVec f) x = (K.transpose.mulVec η) x + (K.transpose.mulVec g) x := by
          rw [hf_eq, Matrix.mulVec_add]; rfl
        linarith only [hgx, hfx, hrew, hle1, hadd]
    have hstep_ip (k : ℕ) :
        ipX ((K ^ k).mulVec η) g ≤ ipX ((K ^ (k + 1)).mulVec η) η + ipX ((K ^ (k + 1)).mulVec η) g := by
      have hv_nn (x : X d l) : 0 ≤ ((K ^ k).mulVec η) x :=
        Finset.sum_nonneg fun y _ => mul_nonneg ((hK_pow_ds ω k).1 x y) (hη_nn y)
      calc ipX ((K ^ k).mulVec η) g
          ≤ ipX ((K ^ k).mulVec η) (K.transpose.mulVec η + K.transpose.mulVec g) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep_g x) (hv_nn x)
        _ = ipX ((K ^ k).mulVec η) (K.transpose.mulVec η) + ipX ((K ^ k).mulVec η) (K.transpose.mulVec g) :=
            ipX_add_right _ _ _
        _ = ipX (K.mulVec ((K ^ k).mulVec η)) η + ipX (K.mulVec ((K ^ k).mulVec η)) g := by
            unfold ipX
            rw [ipX_mulVec_eq_transpose K.transpose, ipX_mulVec_eq_transpose K.transpose, Matrix.transpose_transpose]
        _ = ipX ((K ^ (k + 1)).mulVec η) η + ipX ((K ^ (k + 1)).mulVec η) g := by
            rw [Matrix.mulVec_mulVec, pow_succ']
    have hind : ∀ n : ℕ,
        ipX (K.mulVec η) η + ipX (K.mulVec η) g ≤
          (∑ j ∈ Finset.Icc 1 (n + 1), ipX ((K ^ j).mulVec η) η) + ipX ((K ^ (n + 1)).mulVec η) g := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hst := hstep_ip (n + 1)
        linarith only [ih, hst]
    have h0_le : ipX (((1 - q) • K).mulVec η) f ≤ ipX (K.mulVec η) η + ipX (K.mulVec η) g := by
      have hsmul : ipX (((1 - q) • K).mulVec η) f = (1 - q) * ipX (K.mulVec η) f := by
        unfold ipX
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hip_nn : 0 ≤ ipX (K.mulVec η) f :=
        Finset.sum_nonneg fun x _ => mul_nonneg
          (Finset.sum_nonneg fun y _ => mul_nonneg (hKds.1 x y) (hη_nn y)) (hf_nn x)
      rw [hsmul]
      calc (1 - q) * ipX (K.mulVec η) f
          ≤ ipX (K.mulVec η) f := mul_le_of_le_one_left hip_nn (by linarith)
        _ = ipX (K.mulVec η) η + ipX (K.mulVec η) g := by rw [hf_eq, ipX_add_right]
    have hmain := h0_le.trans (hind (s₀ - 1))
    rw [Nat.sub_add_cancel hs₀] at hmain
    have hdiag_split (j : ℕ) :
        ipX ((K ^ j).mulVec η) η =
          (∑ x ∈ T, (K ^ j) x x) + (∑ x ∈ T, ∑ y ∈ T.erase x, (K ^ j) y x) := by
      have h1 : ipX ((K ^ j).mulVec η) η = ∑ x ∈ T, ∑ y ∈ T, (K ^ j) y x := by
        unfold ipX; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        have h2 : (∑ x : X d l, ∑ y : X d l, (K ^ j) y x * η x * η y) =
            ∑ x : X d l, if x ∈ T then ∑ y : X d l, if y ∈ T then (K ^ j) y x else 0 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ T
          · rw [ite_eq_left hx]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : y ∈ T <;> simp [η, etaX, hx, hy]
          · rw [ite_eq_right hx]
            exact Finset.sum_eq_zero fun y _ => by simp [η, etaX, hx]
        rw [h2, Finset.sum_ite_mem, Finset.univ_inter]
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => (Finset.add_sum_erase T (fun y => (K ^ j) y x) hx).symm
    simp_rw [hdiag_split] at hmain
    exact hmain
  -- Integrate `hpt` over `μ` and divide by `T.card`
  have hLHS_int : Integrable (fun ω =>
      ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (retVecX (contKernel d l β T ω) q T)) μ := by
    have hm : Measurable (fun ω =>
        ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (retVecX (contKernel d l β T ω) q T)) := by
      unfold ipX
      refine Finset.measurable_sum Finset.univ fun y _ => ?_
      have hm1 : Measurable (fun ω => (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) y) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
        exact Finset.measurable_sum Finset.univ fun x _ =>
          (measurable_const.mul (measurable_contKernel_entry β T y x)).mul measurable_const
      have hm2 : Measurable (fun ω => retVecX (contKernel d l β T ω) q T y) := by
        have heq : (fun ω => retVecX (contKernel d l β T ω) q T y) =
            fun ω => gCont d l β q T ω y + etaX T y := by
          funext ω; unfold gCont; simp
        rw [heq]
        exact (measurable_gCont hd1 hβ hq0 hq1 hT y).add measurable_const
      exact hm1.mul hm2
    refine Integrable.of_bound hm.aestronglyMeasurable (T.card : ℝ) (Eventually.of_forall fun ω => ?_)
    have hKds := isDoublyStoch_contKernel β T ω
    have hkrk := killedReturnKernel_X hKds hq0 hq1 hT
    have hnn : 0 ≤ ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (retVecX (contKernel d l β T ω) q T) :=
      Finset.sum_nonneg fun y _ => mul_nonneg
        (Finset.sum_nonneg fun x _ => mul_nonneg
          (mul_nonneg (by linarith) (hKds.1 y x)) (by unfold etaX; split_ifs <;> norm_num))
        (hkrk.2.1 y).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold ipX
    calc (∑ y : X d l, (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) y * retVecX (contKernel d l β T ω) q T y)
        ≤ ∑ y : X d l, ((contKernel d l β T ω).mulVec (etaX T)) y := Finset.sum_le_sum fun y _ => by
          have hmv : (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) y =
              (1 - q) * ((contKernel d l β T ω).mulVec (etaX T)) y := by
            simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          have hmnn : 0 ≤ ((contKernel d l β T ω).mulVec (etaX T)) y :=
            Finset.sum_nonneg fun x _ => mul_nonneg (hKds.1 y x) (by unfold etaX; split_ifs <;> norm_num)
          rw [hmv]
          have h1 := mul_le_of_le_one_right (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - q) hmnn) (hkrk.2.1 y).2
          have h2 := mul_le_of_le_one_left hmnn (by linarith : 1 - q ≤ 1)
          linarith
      _ = (T.card : ℝ) := by
          simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
          have h1 : (∑ x : X d l, ∑ y : X d l, contKernel d l β T ω y x * etaX T x) = ∑ x : X d l, etaX T x :=
            Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hKds.2.2 x, one_mul]
          rw [h1]; unfold etaX; rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdiag_int (j : ℕ) : Integrable (fun ω => ∑ x ∈ T, ((contKernel d l β T ω) ^ j) x x) μ :=
    integrable_finset_sum_sdm T _ fun x _ => hentry_int j x x
  have hoff_int (j : ℕ) : Integrable (fun ω => ∑ x ∈ T, ∑ y ∈ T.erase x, ((contKernel d l β T ω) ^ j) y x) μ :=
    integrable_finset_sum_sdm T _ fun x _ => integrable_finset_sum_sdm (T.erase x) _ fun y _ => hentry_int j y x
  have hsum_j_int : Integrable (fun ω => ∑ j ∈ Finset.Icc 1 s₀,
      ((∑ x ∈ T, ((contKernel d l β T ω) ^ j) x x) +
       (∑ x ∈ T, ∑ y ∈ T.erase x, ((contKernel d l β T ω) ^ j) y x))) μ :=
    integrable_finset_sum_sdm (Finset.Icc 1 s₀) _ fun j _ => (hdiag_int j).add (hoff_int j)
  have hint_le := integral_mono hLHS_int (hsum_j_int.add htail_int) hpt
  rw [← card_mul_rT_eq_integral_contKernel hd1 hβ hq0 hq1 hT] at hint_le
  have hadd_int := integral_add hsum_j_int htail_int
  have hsum_int : (∫ ω, (∑ j ∈ Finset.Icc 1 s₀,
        ((∑ x ∈ T, ((contKernel d l β T ω) ^ j) x x) +
         (∑ x ∈ T, ∑ y ∈ T.erase x, ((contKernel d l β T ω) ^ j) y x))) ∂μ) =
      ∑ j ∈ Finset.Icc 1 s₀,
        ((∑ x ∈ T, ∫ ω, ((contKernel d l β T ω) ^ j) x x ∂μ) +
         (∑ x ∈ T, ∑ y ∈ T.erase x, ∫ ω, ((contKernel d l β T ω) ^ j) y x ∂μ)) := by
    rw [integral_finset_sum_sdm (Finset.Icc 1 s₀)
      (fun j ω => (∑ x ∈ T, ((contKernel d l β T ω) ^ j) x x) +
        (∑ x ∈ T, ∑ y ∈ T.erase x, ((contKernel d l β T ω) ^ j) y x))
      (fun j _ => (hdiag_int j).add (hoff_int j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_add (hdiag_int j) (hoff_int j),
      integral_finset_sum_sdm T (fun x ω => ((contKernel d l β T ω) ^ j) x x) (fun x _ => hentry_int j x x),
      integral_finset_sum_sdm T (fun x ω => ∑ y ∈ T.erase x, ((contKernel d l β T ω) ^ j) y x)
        (fun x _ => integrable_finset_sum_sdm (T.erase x) (fun y ω => ((contKernel d l β T ω) ^ j) y x)
          (fun y _ => hentry_int j y x))]
    congr 1
    refine Finset.sum_congr rfl fun x _ =>
      integral_finset_sum_sdm (T.erase x) (fun y ω => ((contKernel d l β T ω) ^ j) y x)
        (fun y _ => hentry_int j y x)
  have hcard_le : (T.card : ℝ) * rT d l β q T ≤
      (∑ j ∈ Finset.Icc 1 s₀,
        ((∑ x ∈ T, ∫ ω, ((contKernel d l β T ω) ^ j) x x ∂μ) +
         (∑ x ∈ T, ∑ y ∈ T.erase x, ∫ ω, ((contKernel d l β T ω) ^ j) y x ∂μ))) +
      ∫ ω, ipX (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) (gCont d l β q T ω) ∂μ := by
    change (T.card : ℝ) * rT d l β q T ≤
      ∫ ω, ((∑ j ∈ Finset.Icc 1 s₀,
          ((∑ x ∈ T, ((contKernel d l β T ω) ^ j) x x) +
           (∑ x ∈ T, ∑ y ∈ T.erase x, ((contKernel d l β T ω) ^ j) y x))) +
        ipX (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) (gCont d l β q T ω)) ∂μ at hint_le
    linarith only [hint_le, hadd_int, hsum_int]
  have hdiv := div_le_div_of_nonneg_right hcard_le hm_pos.le
  rw [mul_div_cancel_left₀ _ hm_pos.ne', add_div, Finset.sum_div] at hdiv
  refine hdiv.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => add_div _ _ _

/-- Simple uniform Gaussian bound on `P_RW d l (β / 2) 0 0` for `1 ≤ β ≤ L`. -/
lemma P_RW_half_le_five_pow {d l : ℕ} {β : ℝ} (hβ : 1 ≤ β) (hL : β ≤ ((l + 3 : ℕ) : ℝ)) :
    P_RW d l (β / 2) 0 0 ≤ (5 : ℝ) ^ d * β ^ (-(d : ℝ) / 2) := by
  have hβpos : 0 < β := by linarith
  have hgauss := (P_RW_diag_le_gaussian d l (δ := (1 : ℝ) / 4) (t := β / 2)
    (by norm_num) (by norm_num) (by linarith)).2
  have hθ0 : min (1 : ℝ) (Real.sqrt (12 * ((1 : ℝ) / 4))) = 1 := by
    refine min_eq_left ?_
    rw [Real.le_sqrt zero_le_one (by norm_num)]
    norm_num
  have hc_eq : (1 - (1 : ℝ) / 4) * (min (1 : ℝ) (Real.sqrt (12 * ((1 : ℝ) / 4)))) ^ 2 = 3 / 4 := by
    rw [hθ0]; norm_num
  have h1 : (4 * Real.pi * (1 - (1 : ℝ) / 4) * (β / 2)) ^ (-(1 : ℝ) / 2) ≤ 1 * β ^ (-(1 : ℝ) / 2) := by
    have hrew : 4 * Real.pi * (1 - (1 : ℝ) / 4) * (β / 2) = (3 * Real.pi / 2) * β := by ring
    rw [hrew, Real.mul_rpow (by positivity) hβpos.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hβpos.le _)
    have hge1 : (1 : ℝ) ≤ 3 * Real.pi / 2 := by linarith [Real.pi_gt_three]
    calc (3 * Real.pi / 2) ^ (-(1 : ℝ) / 2)
        ≤ (3 * Real.pi / 2) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hinv_le : β⁻¹ ≤ β ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one β]
    exact Real.rpow_le_rpow_of_exponent_le hβ (by norm_num)
  have h2 : Real.exp (-((1 - (1 : ℝ) / 4) * (min (1 : ℝ) (Real.sqrt (12 * ((1 : ℝ) / 4)))) ^ 2) * (β / 2)) ≤
      (8 / 3 : ℝ) * β ^ (-(1 : ℝ) / 2) := by
    rw [hc_eq]
    have harg : -((3 : ℝ) / 4) * (β / 2) = -(3 * β / 8) := by ring
    rw [harg, Real.exp_neg]
    have hexp : 3 * β / 8 ≤ Real.exp (3 * β / 8) := by
      have := Real.add_one_le_exp (3 * β / 8); linarith
    have h38 : (Real.exp (3 * β / 8))⁻¹ ≤ (3 * β / 8)⁻¹ :=
      inv_anti₀ (by positivity) hexp
    have heq : (3 * β / 8)⁻¹ = (8 / 3 : ℝ) * β⁻¹ := by field_simp [hβpos.ne']
    rw [heq] at h38
    exact h38.trans (mul_le_mul_of_nonneg_left hinv_le (by norm_num))
  have h3 : 1 / ((l + 3 : ℕ) : ℝ) ≤ β ^ (-(1 : ℝ) / 2) := by
    rw [one_div]
    exact (inv_anti₀ hβpos hL).trans hinv_le
  have hbase_nn : 0 ≤ (4 * Real.pi * (1 - (1 : ℝ) / 4) * (β / 2)) ^ (-(1 : ℝ) / 2) +
      Real.exp (-((1 - (1 : ℝ) / 4) * (min (1 : ℝ) (Real.sqrt (12 * ((1 : ℝ) / 4)))) ^ 2) * (β / 2)) +
      1 / ((l + 3 : ℕ) : ℝ) := by positivity
  have hbase_le : (4 * Real.pi * (1 - (1 : ℝ) / 4) * (β / 2)) ^ (-(1 : ℝ) / 2) +
      Real.exp (-((1 - (1 : ℝ) / 4) * (min (1 : ℝ) (Real.sqrt (12 * ((1 : ℝ) / 4)))) ^ 2) * (β / 2)) +
      1 / ((l + 3 : ℕ) : ℝ) ≤ 5 * β ^ (-(1 : ℝ) / 2) := by
    have hnn : 0 ≤ β ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hβpos.le _
    linarith only [h1, h2, h3, hnn]
  refine hgauss.trans ((pow_le_pow_left₀ hbase_nn hbase_le d).trans_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast (β ^ (-(1 : ℝ) / 2)) d, ← Real.rpow_mul hβpos.le]
  congr 2; ring

end HelperBounds

section LargeTorusThreshold

/-- Existence of the large-torus threshold `N` satisfying all `l ≥ N` inequalities
for the sharp `s₀`-period dust moment bound. -/
lemma sharp_exists_N {d M_torus k₀ s₀ m : ℕ} (hd : 3 ≤ d)
    (hM_real : (1 : ℝ) ≤ (M_torus : ℝ)) (hk₀_pos : 1 ≤ k₀) (hs₀ : 1 ≤ s₀) (hm : 1 ≤ m)
    {C₀ K_abs C_dual β p A K δ : ℝ} (hC₀_ge1 : 1 ≤ C₀) (hK_pos : 0 < K_abs) (hC_dual : 0 < C_dual)
    (hβpos : 0 < β) (hp0 : 0 < p) (hA_pos : 0 < A) (_hK_val : 0 < K) (hδ : 0 < δ) (N_rw : ℕ) :
    ∃ N : ℕ, ∀ l : ℕ, N ≤ l →
      let L : ℝ := ((l + 3 : ℕ) : ℝ)
      let U : ℝ := Real.sqrt L
      let A_big : ℝ := (s₀ : ℝ) * A
      let N_max : ℕ := Nat.ceil ((M_torus : ℝ) * (1 + L) ^ ((1 : ℝ) / 100))
      N_rw ≤ l ∧
      100 * (A_big + 1) ≤ L ∧
      12 * A_big < U ∧
      K / (V d l : ℝ) ≤ 1 / 2 ∧
      k₀ ≤ N_max ∧
      (C₀ / p) * (N_max : ℝ) / (V d l : ℝ) ≤ 1 / 2 ∧
      (k₀ : ℝ) ≤ (M_torus : ℝ) * (1 + U / 2) ^ ((1 : ℝ) / 100) ∧
      (k₀ : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ p ^ k₀ ∧
      K_abs * ((m : ℝ) * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β) ≤
        (1 / 2 : ℝ) * β ^ (-(d : ℝ) / 2) ∧
      3 * (m : ℝ) * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A_big ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β *
        (2 * (K_abs + 1) * β ^ (-(d : ℝ) / 2)) ≤ (δ / 2) ^ 2 ∧
      (m : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ δ := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs₀_real : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀
  have hC₀_pos : 0 < C₀ := by linarith
  have hk₀_real : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀_pos
  set A_big : ℝ := (s₀ : ℝ) * A
  have hAbig_pos : 0 < A_big := mul_pos (by linarith) hA_pos
  obtain ⟨L₅, hL₅1, hL₅⟩ := rpow_neg_eventually_le (α := (1 : ℝ) / 100 - (d : ℝ))
    (C := (C₀ / p) * (2 * ((M_torus : ℝ) + 1))) (ε := 1 / 2) (by linarith) (by positivity) (by norm_num)
  obtain ⟨L₆, hL₆1, hL₆⟩ := rpow_neg_eventually_le (α := -(d : ℝ) / 2)
    (C := (k₀ : ℝ) ^ 2 * (3 : ℝ) ^ d) (ε := p ^ k₀) (by linarith) (by positivity) (pow_pos hp0 k₀)
  obtain ⟨L₇, hL₇1, hL₇⟩ := rpow_neg_eventually_le (α := -(d : ℝ) / 2)
    (C := (m : ℝ) ^ 2 * (3 : ℝ) ^ d) (ε := δ) (by linarith) (by positivity) hδ
  obtain ⟨L₈, hL₈1, hL₈⟩ := rpow_neg_eventually_le (α := -(1 : ℝ) / 2)
    (C := K_abs * ((m : ℝ) * (1 + A ^ ((d : ℝ) / 2)) / β))
    (ε := (1 / 2 : ℝ) * β ^ (-(d : ℝ) / 2))
    (by norm_num) (by positivity) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hβpos _))
  obtain ⟨L₉, hL₉1, hL₉⟩ := rpow_neg_eventually_le (α := -(1 : ℝ) / 2)
    (C := 3 * (m : ℝ) * C_dual * (1 + A_big ^ ((d : ℝ) / 2)) / β * (2 * (K_abs + 1) * β ^ (-(d : ℝ) / 2)))
    (ε := (δ / 2) ^ 2)
    (by norm_num) (by positivity) (by positivity)
  let L_req : ℝ := max (max (max (100 * (A_big + 1)) ((12 * A_big + 1) ^ 2))
    (max (2 * K) ((2 * (k₀ : ℝ) ^ 100) ^ 2))) (max (max (max L₅ L₆) (max L₇ L₈)) L₉)
  refine ⟨max N_rw (Nat.ceil L_req), fun l hl => ?_⟩
  have hl_rw : N_rw ≤ l := le_trans (le_max_left _ _) hl
  have hl_req : Nat.ceil L_req ≤ l := le_trans (le_max_right _ _) hl
  set L : ℝ := ((l + 3 : ℕ) : ℝ)
  set U : ℝ := Real.sqrt L
  set N_max : ℕ := Nat.ceil ((M_torus : ℝ) * (1 + L) ^ ((1 : ℝ) / 100))
  have hL_ge_req : L_req ≤ L := by
    have h1 : L_req ≤ (Nat.ceil L_req : ℝ) := Nat.le_ceil L_req
    have h2 : (Nat.ceil L_req : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_req
    have h3 : (l : ℝ) ≤ L := by dsimp only [L]; push_cast; linarith
    linarith
  have hL_L1 : 100 * (A_big + 1) ≤ L :=
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)).trans hL_ge_req
  have hL_L2 : (12 * A_big + 1) ^ 2 ≤ L :=
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)).trans hL_ge_req
  have hL_L3 : 2 * K ≤ L :=
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)).trans hL_ge_req
  have hL_L4 : (2 * (k₀ : ℝ) ^ 100) ^ 2 ≤ L :=
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)).trans hL_ge_req
  have hL_L5 : L₅ ≤ L :=
    (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)).trans hL_ge_req
  have hL_L6 : L₆ ≤ L :=
    (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)).trans hL_ge_req
  have hL_L7 : L₇ ≤ L :=
    (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)).trans hL_ge_req
  have hL_L8 : L₈ ≤ L :=
    (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)).trans hL_ge_req
  have hL_L9 : L₉ ≤ L :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL_ge_req
  have hL1 : 1 ≤ L := hL₅1.trans hL_L5
  have hLpos : 0 < L := by linarith
  have hU1 : 1 ≤ U := Real.one_le_sqrt.mpr hL1
  have hV_eq : (V d l : ℝ) = L ^ d := by dsimp only [L]; unfold V; push_cast; rfl
  have hVpos : 0 < (V d l : ℝ) := by exact_mod_cast V_pos d l
  have h12A_U : 12 * A_big < U := by
    have hsq : 12 * A_big + 1 ≤ U := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 12 * A_big + 1)]
      exact Real.sqrt_le_sqrt hL_L2
    linarith
  have hq_half : K / (V d l : ℝ) ≤ 1 / 2 := by
    have hV_ge_L : L ≤ (V d l : ℝ) := by rw [hV_eq]; exact le_self_pow₀ hL1 (by omega)
    rw [div_le_iff₀ hVpos]; linarith
  have hk₀_M : (k₀ : ℝ) ≤ (M_torus : ℝ) * (1 + U / 2) ^ ((1 : ℝ) / 100) := by
    have hU_ge : 2 * (k₀ : ℝ) ^ 100 ≤ U := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (k₀ : ℝ) ^ 100)]
      exact Real.sqrt_le_sqrt hL_L4
    have hk_pow : (k₀ : ℝ) ≤ (1 + U / 2) ^ ((1 : ℝ) / 100) := by
      have hbase : (k₀ : ℝ) ^ 100 ≤ 1 + U / 2 := by linarith
      have h1 := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 100)
      rw [← Real.rpow_natCast (k₀ : ℝ) 100, ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
      norm_num at h1; exact h1
    exact hk_pow.trans (le_mul_of_one_le_left (by positivity) hM_real)
  have hk₀_Nmax : k₀ ≤ N_max := by
    have hU_le_L : U ≤ L := Real.sqrt_le_iff.mpr ⟨hLpos.le, by rw [sq]; exact le_mul_of_one_le_left hLpos.le hL1⟩
    have h1 : (k₀ : ℝ) ≤ (M_torus : ℝ) * (1 + L) ^ ((1 : ℝ) / 100) :=
      hk₀_M.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)) (by positivity))
    exact_mod_cast (h1.trans (Nat.le_ceil _))
  have hBNmax_half : (C₀ / p) * (N_max : ℝ) / (V d l : ℝ) ≤ 1 / 2 := by
    have hN_ub : (N_max : ℝ) ≤ 2 * ((M_torus : ℝ) + 1) * L ^ ((1 : ℝ) / 100) := by
      have hc : (N_max : ℝ) < (M_torus : ℝ) * (1 + L) ^ ((1 : ℝ) / 100) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1L : (1 + L) ^ ((1 : ℝ) / 100) ≤ (2 * L) ^ ((1 : ℝ) / 100) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 100) ≤ 2 := by
        have : (2 : ℝ) ^ ((1 : ℝ) / 100) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa using this
      have h2L : (2 * L) ^ ((1 : ℝ) / 100) ≤ 2 * L ^ ((1 : ℝ) / 100) := by
        rw [Real.mul_rpow (by norm_num) hLpos.le]
        exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hLpos.le _)
      have hLpow1 : 1 ≤ L ^ ((1 : ℝ) / 100) := Real.one_le_rpow hL1 (by norm_num)
      have hM2 : (M_torus : ℝ) * (1 + L) ^ ((1 : ℝ) / 100) ≤ 2 * (M_torus : ℝ) * L ^ ((1 : ℝ) / 100) := by
        have := mul_le_mul_of_nonneg_left (h1L.trans h2L) (Nat.cast_nonneg M_torus)
        linarith only [this]
      linarith only [hc, hM2, hLpow1]
    have hratio : (C₀ / p) * (N_max : ℝ) / (V d l : ℝ) ≤
        (C₀ / p) * (2 * ((M_torus : ℝ) + 1)) * L ^ ((1 : ℝ) / 100 - (d : ℝ)) := by
      rw [hV_eq, ← Real.rpow_natCast L d, Real.rpow_sub hLpos]
      have h1 := mul_le_mul_of_nonneg_left hN_ub (div_nonneg hC₀_pos.le hp0.le)
      have h2 := div_le_div_of_nonneg_right h1 (Real.rpow_pos_of_pos hLpos (d : ℝ)).le
      calc (C₀ / p) * (N_max : ℝ) / L ^ (d : ℝ)
          ≤ (C₀ / p) * (2 * ((M_torus : ℝ) + 1) * L ^ ((1 : ℝ) / 100)) / L ^ (d : ℝ) := h2
        _ = (C₀ / p) * (2 * ((M_torus : ℝ) + 1)) * (L ^ ((1 : ℝ) / 100) / L ^ (d : ℝ)) := by ring
    exact hratio.trans (hL₅ L hL_L5)
  have hball_ratio : ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ (3 : ℝ) ^ d * L ^ (-(d : ℝ) / 2) := by
    have hfl : ((2 * Nat.floor U + 1 : ℕ) : ℝ) ≤ 3 * U := by
      have h1 : (Nat.floor U : ℝ) ≤ U := Nat.floor_le (by linarith)
      push_cast; linarith
    have hpow : ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d ≤ (3 : ℝ) ^ d * U ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hfl d
    have hUd : U ^ d / (V d l : ℝ) = L ^ (-(d : ℝ) / 2) := by
      rw [hV_eq]; dsimp only [U]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 2)) d, ← Real.rpow_mul hLpos.le,
        ← Real.rpow_natCast L d, ← Real.rpow_sub hLpos]
      congr 1; ring
    calc ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)
        ≤ ((3 : ℝ) ^ d * U ^ d) / (V d l : ℝ) := div_le_div_of_nonneg_right hpow hVpos.le
      _ = (3 : ℝ) ^ d * (U ^ d / (V d l : ℝ)) := by ring
      _ = (3 : ℝ) ^ d * L ^ (-(d : ℝ) / 2) := by rw [hUd]
  have hbad_k₀ : (k₀ : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ p ^ k₀ := by
    calc (k₀ : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)
        = (k₀ : ℝ) ^ 2 * (((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := by ring
      _ ≤ (k₀ : ℝ) ^ 2 * ((3 : ℝ) ^ d * L ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hball_ratio (sq_nonneg _)
      _ = (k₀ : ℝ) ^ 2 * (3 : ℝ) ^ d * L ^ (-(d : ℝ) / 2) := by ring
      _ ≤ p ^ k₀ := hL₆ L hL_L6
  have hbad_m : (m : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ δ := by
    calc (m : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)
        = (m : ℝ) ^ 2 * (((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := by ring
      _ ≤ (m : ℝ) ^ 2 * ((3 : ℝ) ^ d * L ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hball_ratio (sq_nonneg _)
      _ = (m : ℝ) ^ 2 * (3 : ℝ) ^ d * L ^ (-(d : ℝ) / 2) := by ring
      _ ≤ δ := hL₇ L hL_L7
  have hU_inv : U ^ (-1 : ℝ) = L ^ (-(1 : ℝ) / 2) := by
    dsimp only [U]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; congr 1; ring
  have hU1_le : U ^ ((2 : ℝ) - (d : ℝ)) ≤ L ^ (-(1 : ℝ) / 2) := by
    rw [← hU_inv]; exact Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
  have hU2_le : U ^ ((1 : ℝ) - (d : ℝ)) ≤ L ^ (-(1 : ℝ) / 2) := by
    rw [← hU_inv]; exact Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
  have hU_err1 : K_abs * ((m : ℝ) * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β) ≤
      (1 / 2 : ℝ) * β ^ (-(d : ℝ) / 2) := by
    have hsum : U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ)) ≤
        (1 + A ^ ((d : ℝ) / 2)) * L ^ (-(1 : ℝ) / 2) := by
      have h2' := mul_le_mul_of_nonneg_left hU2_le (Real.rpow_nonneg hA_pos.le ((d : ℝ) / 2))
      linarith only [hU1_le, h2']
    calc K_abs * ((m : ℝ) * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β)
        ≤ K_abs * ((m : ℝ) * ((1 + A ^ ((d : ℝ) / 2)) * L ^ (-(1 : ℝ) / 2)) / β) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum (by linarith)) hβpos.le) hK_pos.le
      _ = K_abs * ((m : ℝ) * (1 + A ^ ((d : ℝ) / 2)) / β) * L ^ (-(1 : ℝ) / 2) := by ring
      _ ≤ (1 / 2 : ℝ) * β ^ (-(d : ℝ) / 2) := hL₈ L hL_L8
  have hU_err2 : 3 * (m : ℝ) * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A_big ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β *
      (2 * (K_abs + 1) * β ^ (-(d : ℝ) / 2)) ≤ (δ / 2) ^ 2 := by
    have hsum : U ^ ((2 : ℝ) - (d : ℝ)) + A_big ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ)) ≤
        (1 + A_big ^ ((d : ℝ) / 2)) * L ^ (-(1 : ℝ) / 2) := by
      have h2' := mul_le_mul_of_nonneg_left hU2_le (Real.rpow_nonneg hAbig_pos.le ((d : ℝ) / 2))
      linarith only [hU1_le, h2']
    calc 3 * (m : ℝ) * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A_big ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β *
            (2 * (K_abs + 1) * β ^ (-(d : ℝ) / 2))
        ≤ 3 * (m : ℝ) * C_dual * ((1 + A_big ^ ((d : ℝ) / 2)) * L ^ (-(1 : ℝ) / 2)) / β *
            (2 * (K_abs + 1) * β ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum (by positivity)) hβpos.le) (by positivity)
      _ = 3 * (m : ℝ) * C_dual * (1 + A_big ^ ((d : ℝ) / 2)) / β * (2 * (K_abs + 1) * β ^ (-(d : ℝ) / 2)) *
            L ^ (-(1 : ℝ) / 2) := by ring
      _ ≤ (δ / 2) ^ 2 := hL₉ L hL_L9
  exact ⟨hl_rw, hL_L1, h12A_U, hq_half, hk₀_Nmax, hBNmax_half, hk₀_M, hbad_k₀, hU_err1, hU_err2, hbad_m⟩

end LargeTorusThreshold


section SeparatedReturnBound

/-- Per-set sharp `rT` upper bound for a `U`-separated set `T` of cardinality `m`:
combines `rT_le_sum_diag_offdiag_tail` with Piece (i) (`offdiag_multiperiod_le`),
Piece (ii) (`diag_multiperiod_le`), and Piece (iii) (`delayed_tail_ipX_le`). -/
lemma sharp_rT_sep_le {d l M_nash M_torus s₀ m : ℕ} (hd : 3 ≤ d)
    (hs₀ : 1 ≤ s₀) (hm : 1 ≤ m)
    {c_A A₀_flow p₀ c_s C_s ξ_s c_exit C_dec C_dual K_abs β p p_eff K q ε δ : ℝ}
    (hcA_ge1 : 1 ≤ c_A) (h1_A₀ : 1 ≤ A₀_flow) (hA₀_cA : A₀_flow ≤ c_A)
    (hc_s : 0 < c_s) (hC_s : 0 < C_s) (hξ_s : 0 < ξ_s)
    (hC_dec : 0 < C_dec) (hC_dual : 0 < C_dual) (hK_pos : 0 < K_abs)
    (hβ1 : 1 ≤ β) (_hp0 : 0 < p) (hpeff_nn : 0 ≤ p_eff) (hpeff_le : p_eff ≤ p₀)
    (hK_pos_val : 0 < K) (hq_def : q = K / (V d l : ℝ)) (hq0 : 0 < q) (hq1 : q < 1)
    (hK_dual : C_dual * Real.sqrt (2 * (K_abs + 1) * (m : ℝ) * β ^ (-(d : ℝ) / 2) / K) ≤ δ / 2)
    (hδ : 0 < δ)
    (hRW_sum : (∑ j ∈ Finset.Icc 1 s₀, P_RW d l ((j : ℝ) * β) 0 0) ≤
      ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + ε / 4) *
        β ^ (-(d : ℝ) / 2))
    (hs₀_tail : Real.sqrt (6 * C_dual * (K_abs + 1)) * (s₀ : ℝ) ^ ((2 - (d : ℝ)) / 4) ≤ ε / 4)
    (hcomp1 : (s₀ : ℝ) * (5 : ℝ) ^ d * (16 * (d : ℝ) * (2 * K_abs + 1)) * β ^ (1 - (d : ℝ) / 2) ≤ ε / 8)
    (hcomp2 : (s₀ : ℝ) ^ 2 * C_dec * (16 * (d : ℝ) * (2 * K_abs + 1)) * β ^ (1 - (d : ℝ) / 2) ≤ ε / 8)
    (hexit_bud : (((s₀ : ℝ) ^ 2 + (s₀ : ℝ)) * (3 * (s₀ : ℝ) * c_A) ^ d + 2 * (s₀ : ℝ)) *
      β ^ d * Real.exp (-c_exit * β) ≤ (ε / 16) * β ^ (-(d : ℝ) / 2))
    (hreg_bud : (200 * (s₀ : ℝ) + 102) *
      (C_s * ((s₀ : ℝ) * (c_A * β)) ^ d * p_eff ^ (2 * d) +
       C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) + p ^ (2 * d)) ≤ (3 * ε / 16) * β ^ (-(d : ℝ) / 2))
    (hL_100 : 100 * ((s₀ : ℝ) * (c_A * β) + 1) ≤ ((l + 3 : ℕ) : ℝ))
    (h12Abig_U : 12 * ((s₀ : ℝ) * (c_A * β)) < Real.sqrt ((l + 3 : ℕ) : ℝ))
    (hU_err2 : 3 * (m : ℝ) * C_dual * ((Real.sqrt ((l + 3 : ℕ) : ℝ)) ^ ((2 : ℝ) - (d : ℝ)) +
        ((s₀ : ℝ) * (c_A * β)) ^ ((d : ℝ) / 2) * (Real.sqrt ((l + 3 : ℕ) : ℝ)) ^ ((1 : ℝ) - (d : ℝ))) / β *
        (2 * (K_abs + 1) * β ^ (-(d : ℝ) / 2)) ≤ (δ / 2) ^ 2)
    {T : Finset (X d l)} (hTcard : T.card = m)
    (hTsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Real.sqrt ((l + 3 : ℕ) : ℝ) ≤ rhoT d l x y)
    (hG_compl : ((jointMeasure d l β q) (G_unpin d l p)ᶜ).toReal ≤ p ^ (2 * d))
    (hsp_G : ∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
      ((jointMeasure d l β q) {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
        p_eff ^ F.card)
    (hED_div : (∫ ω, DCont d l β q T ω ∂(jointMeasure d l β q)) / (m : ℝ) ≤ 2 * (K_abs + 1) * β ^ (-(d : ℝ) / 2))
    (havoid_Cpair : ∀ z : X d l, probAvoid d l β q {z} ≤ (2 * K_abs + 1) * β ^ (-(d : ℝ) / 2))
    (hrT_edge_Cpair : ∀ e : E d l, rT d l β q {e.1, tip e} ≤ (2 * K_abs + 1) * β ^ (-(d : ℝ) / 2))
    (hexit_T : ∀ (x : X d l) {u : ℝ}, 0 ≤ u → u ≤ β →
      (∫ ω, (∑ y : X d l, (contProp d l β T ω 0 u y x - killedProp d l β T ω x (c_A * β) 0 u y x))
        ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β) ∧
      (∫ ω, (∑ y : X d l, (contProp d l β T ω u β x y - killedProp d l β T ω x (c_A * β) u β x y))
        ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β))
    (hdecay_single_T :
      ∀ {ω : TimedConf (E d l) × (X d l → Bool)}, ω.1.2.1 ∈ simplex ω.1.1 β →
      ∀ (z₀ : Fin d → ℤ), badNashDur d l β T z₀ (c_A * β) M_nash ω ≤ β / 100 →
      ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → β / 3 ≤ t₂ - t₁ → t₂ ≤ β →
      ∀ (x y : X d l), x ∉ segBlocked d l T ω (segIdxLe ω.1 t₁) →
        y ∉ segBlocked d l T ω (segIdxLe ω.1 t₂) →
        killedProp d l β T ω (redZ d l z₀) (c_A * β) t₁ t₂ y x ≤ C_dec * β ^ (-(d : ℝ) / 2))
    (hbadNash_T : ∀ (z₀ : Fin d → ℤ),
      ((jointMeasure d l β q) {ω | β / 100 < badNashDur d l β T z₀ (c_A * β) M_nash ω}).toReal ≤
        100 * (C_s * (c_A * β) ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) +
          ((jointMeasure d l β q) (G_unpin d l p)ᶜ).toReal))
    (hdecay_multi_T :
      ∀ {ω : TimedConf (E d l) × (X d l → Bool)}, ω.1.2.1 ∈ simplex ω.1.1 β →
      ∀ (z₀ : Fin d → ℤ) {A_b : ℝ}, A₀_flow ≤ A_b → 2 * A_b + 4 < ((l + 3 : ℕ) : ℝ) →
        badNashDur d l β T z₀ A_b M_nash ω ≤ β / 100 →
      ∀ {u : ℝ}, β / 3 ≤ u → u ≤ 2 * β / 3 →
      ∀ (x y : X d l), x ∉ contBlocked0 d l T ω → y ∉ segBlocked d l T ω (segIdxLe ω.1 u) →
        ((killedProp d l β T ω (redZ d l z₀) A_b 0 u) *
          (killedProp d l β T ω (redZ d l z₀) A_b 0 β) ^ (s₀ - 1)) y x ≤
            C_dec * ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2))
    (hslice_dual_T :
      ∀ {A_b s_scale : ℝ}, A₀_flow ≤ A_b → 1 ≤ s_scale → s_scale ≤ A_b →
        100 * (A_b + 1) ≤ ((l + 3 : ℕ) : ℝ) →
      ∀ {u : ℝ}, 0 < u → u < β →
      ∀ (P_src : (TimedConf (E d l) × (X d l → Bool)) → X d l → X d l → ℝ),
        (∀ x y : X d l, Measurable fun ω => P_src ω x y) →
        (∀ ω x y, 0 ≤ P_src ω x y) →
        (∀ ω x, (∑ y : X d l, P_src ω x y) ≤ 1) →
        (∀ ω x, x ∈ T → ∀ y, A_b < rhoT d l y x → P_src ω x y = 0) →
        (∀ ω x, x ∈ T → ∀ y, ω.1.2.1 ∈ simplex ω.1.1 β →
          (∀ r : Fin ω.1.1, ω.1.2.1 r ≠ u) → y ∈ contBlockedAt d l T u ω → P_src ω x y = 0) →
        (∀ ω x, x ∈ T → ∀ y, ω.1.2.1 ∈ simplex ω.1.1 β →
          (∀ r : Fin ω.1.1, ω.1.2.1 r ≠ u) →
          badNashDur d l β T (liftAround d l 0 x) A_b M_nash ω ≤ β / 100 →
          y ∉ contBlockedAt d l T u ω →
          P_src ω x y ≤ C_dec * s_scale ^ (-(d : ℝ))) →
      ∀ (Y : (TimedConf (E d l) × (X d l → Bool)) → X d l → ℝ),
        (∀ v : X d l, Measurable fun ω => Y ω v) →
        (∀ ω v, |Y ω v| ≤ 1) →
      ∀ U' : ℝ, 12 * A_b < U' → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → U' ≤ rhoT d l x y) →
      |∫ ω, (∑ x ∈ T, ∑ y : X d l, P_src ω x y * Y ω y) ∂(jointMeasure d l β q)| ≤
        (T.card : ℝ) * (102 * (C_s * A_b ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A_b ^ ξ_s) +
          ((jointMeasure d l β q) (G_unpin d l p)ᶜ).toReal)) +
        Real.sqrt (((T.card : ℝ) * C_dual * s_scale ^ ((2 : ℝ) - (d : ℝ)) +
          ((T.card : ℝ) ^ 2) * C_dual * (U' ^ ((2 : ℝ) - (d : ℝ)) + A_b ^ ((d : ℝ) / 2) * U' ^ ((1 : ℝ) - (d : ℝ)))) *
          (∫ ω, holeEnergy d l (contBlockedAt d l T u ω) (Y ω) ∂(jointMeasure d l β q))) +
        C_dual * (T.card : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) *
          Real.sqrt (∫ ω, (∑ v : X d l, (Y ω v) ^ 2) ∂(jointMeasure d l β q))) :
    rT d l β q T ≤
      ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + ε) *
        β ^ (-(d : ℝ) / 2) + δ := by
  have hd1 : 1 ≤ d := by omega
  have hβpos : 0 < β := by linarith
  have hs₀_real : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  set A : ℝ := c_A * β
  set A_big : ℝ := (s₀ : ℝ) * A
  set L : ℝ := ((l + 3 : ℕ) : ℝ)
  set U : ℝ := Real.sqrt L
  set μ := jointMeasure d l β q
  set C_pair : ℝ := (2 * K_abs + 1) * β ^ (-(d : ℝ) / 2)
  set E_D : ℝ := ∫ ω, DCont d l β q T ω ∂μ
  have hA_ge1 : 1 ≤ A := by dsimp only [A]; exact le_trans hcA_ge1 (le_mul_of_one_le_right (by linarith) hβ1)
  have hA_flow : A₀_flow ≤ A := le_trans hA₀_cA (le_mul_of_one_le_right (by linarith) hβ1)
  have hA_le_Abig : A ≤ A_big := le_mul_of_one_le_left (by linarith) hs₀_real
  have hsqrt_le_A : Real.sqrt β ≤ A := by
    have h1 : Real.sqrt β ≤ β := Real.sqrt_le_iff.mpr ⟨hβpos.le, by rw [sq]; exact le_mul_of_one_le_left hβpos.le hβ1⟩
    have h2 : β ≤ A := by dsimp only [A]; exact le_mul_of_one_le_left hβpos.le hcA_ge1
    exact h1.trans h2
  have hLpos : 0 < L := by dsimp only [L]; positivity
  have hVpos : (0 : ℝ) < (V d l : ℝ) := by exact_mod_cast V_pos d l
  have hL_ge_β : β ≤ L := by
    have h1 : β ≤ A_big := (le_mul_of_one_le_left hβpos.le hcA_ge1).trans hA_le_Abig
    linarith
  have hL_pow_V : L ^ (-(d : ℝ)) = ((V d l : ℝ))⁻¹ := by
    rw [Real.rpow_neg hLpos.le, Real.rpow_natCast]; dsimp only [L]; unfold V; push_cast; rfl
  have hCp_nn : 0 ≤ C_pair := by dsimp only [C_pair]; positivity
  have hrT_decomp := rT_le_sum_diag_offdiag_tail hd1 hs₀ hβpos hq0 hq1 hTne
  have hfl_pow (j : ℕ) (hj : j ≤ s₀) :
      ((2 * Nat.floor ((j : ℝ) * A) + 1 : ℕ) : ℝ) ^ d ≤ (3 * (s₀ : ℝ) * c_A) ^ d * β ^ d := by
    have h1 : ((2 * Nat.floor ((j : ℝ) * A) + 1 : ℕ) : ℝ) ≤ 3 * (s₀ : ℝ) * c_A * β := by
      have hfl : (Nat.floor ((j : ℝ) * A) : ℝ) ≤ (j : ℝ) * A :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      have hjR : (j : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hj
      have h2 : (j : ℝ) * A ≤ (s₀ : ℝ) * c_A * β := by
        dsimp only [A]; rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjR (by linarith)) hβpos.le
      have h1_le : (1 : ℝ) ≤ (s₀ : ℝ) * c_A * β := by
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ (s₀ : ℝ) * c_A * β := mul_le_mul (mul_le_mul hs₀_real hcA_ge1 zero_le_one (by linarith))
              hβ1 zero_le_one (by positivity)
      push_cast; linarith
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 d
  -- Piece (i) for each `j ∈ Icc 1 s₀`
  have hpiece1 (j : ℕ) (hj : j ∈ Finset.Icc 1 s₀) :
      (∑ x ∈ T, ∑ y ∈ T.erase x, ∫ ω, ((contKernel d l β T ω) ^ j) y x ∂μ) / (T.card : ℝ) ≤
        (s₀ : ℝ) * (3 * (s₀ : ℝ) * c_A) ^ d * β ^ d * Real.exp (-c_exit * β) := by
    have hjs : j ≤ s₀ := (Finset.mem_Icc.mp hj).2
    have hU_gt : (j : ℝ) * A < U := by
      have hjA : (j : ℝ) * A ≤ A_big :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjs) (by linarith)
      linarith only [hjA, h12Abig_U, hA_ge1, hA_le_Abig]
    have ho := offdiag_multiperiod_le hβpos hq0.le hq1.le (by linarith) T hTne hTsep hU_gt
      (fun z => (hexit_T z hβpos.le le_rfl).1)
    refine ho.trans ?_
    have hjR : (j : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hjs
    have h1 := mul_le_mul hjR (hfl_pow j hjs) (by positivity) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c_exit * β)).le
    linarith only [h2]
  -- Piece (ii) for each `j ∈ Icc 1 s₀`
  have hpiece2 (j : ℕ) (hj : j ∈ Finset.Icc 1 s₀) :
      (∑ x ∈ T, ∫ ω, ((contKernel d l β T ω) ^ j) x x ∂μ) / (T.card : ℝ) ≤
        P_RW d l ((j : ℝ) * β) 0 0 +
        P_RW d l (β / 2) 0 0 * (16 * (d : ℝ) * C_pair * β) +
        C_dec * β ^ (-(d : ℝ) / 2) * (16 * (d : ℝ) * C_pair * ((s₀ : ℝ) * β)) +
        2 * Real.exp (-c_exit * β) +
        200 * (C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) + p ^ (2 * d)) := by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjs : j ≤ s₀ := (Finset.mem_Icc.mp hj).2
    have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTne.card_pos
    rw [div_le_iff₀ hTcard_pos]
    have hApow : A ^ d ≤ A_big ^ d := pow_le_pow_left₀ (by linarith) hA_le_Abig d
    have hreg_le : C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) + (μ (G_unpin d l p)ᶜ).toReal ≤
        C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) + p ^ (2 * d) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hApow hC_s.le) (pow_nonneg hpeff_nn (2 * d))
      linarith only [h1, hG_compl]
    have hterm_x (x : X d l) (hx : x ∈ T) :
        (∫ ω, ((contKernel d l β T ω) ^ j) x x ∂μ) ≤
          P_RW d l ((j : ℝ) * β) 0 0 +
          P_RW d l (β / 2) 0 0 * (16 * (d : ℝ) * C_pair * β) +
          C_dec * β ^ (-(d : ℝ) / 2) * (16 * (d : ℝ) * C_pair * ((s₀ : ℝ) * β)) +
          2 * Real.exp (-c_exit * β) +
          200 * (C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) + p ^ (2 * d)) := by
      have hd_j := diag_multiperiod_le (M_nash := M_nash) hd1 hβ1 hq0.le hq1.le hCp_nn hC_dec.le T hx
        havoid_Cpair hrT_edge_Cpair
        (fun u hu0 huβ => (hexit_T x hu0 huβ).2)
        (fun hsim hbad _t₁ _t₂ ht1 hlen ht2 w y hw hy => by
          have h := hdecay_single_T hsim (liftAround d l 0 x) hbad ht1 hlen ht2 w y hw hy
          rwa [redZ_liftAround] at h)
        (hbadNash_T (liftAround d l 0 x))
        hj1
      have hj_le : 16 * (d : ℝ) * C_pair * ((j : ℝ) * β) ≤ 16 * (d : ℝ) * C_pair * ((s₀ : ℝ) * β) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hjs) hβpos.le) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hj_le (mul_nonneg hC_dec.le (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2)))
      linarith only [hd_j, hmul, hreg_le]
    calc (∑ x ∈ T, ∫ ω, ((contKernel d l β T ω) ^ j) x x ∂μ)
        ≤ ∑ _x ∈ T, _ := Finset.sum_le_sum fun x hx => hterm_x x hx
      _ = _ * (T.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Piece (iii): Delayed-tail bound
  have hpiece3 :
      (∫ ω, ipX (((contKernel d l β T ω) ^ s₀).mulVec (etaX T)) (gCont d l β q T ω) ∂μ) / (T.card : ℝ) ≤
        (s₀ : ℝ) * (3 * (s₀ : ℝ) * c_A) ^ d * β ^ d * Real.exp (-c_exit * β) +
        102 * (C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) + p ^ (2 * d)) +
        (ε / 4) * β ^ (-(d : ℝ) / 2) + δ / 2 + δ / 2 := by
    have hp3 := delayed_tail_ipX_le (M_nash := M_nash) (M_torus := M_torus) (s₀ := s₀)
      (A₀_flow := A₀_flow) (p₀ := p₀) (c_s := c_s) (C_s := C_s) (ξ_s := ξ_s)
      (c_exit := c_exit) (C_dec := C_dec) (C_dual := C_dual) (p_eff := p_eff) (A := A) (U := U)
      hd hs₀ hβ1 hq0 hq1 hpeff_nn hpeff_le hA_flow h1_A₀ hsqrt_le_A hC_dec hC_dual
      hL_100 h12Abig_U T hTne hTsep (G_unpin d l p) (measurableSet_G_unpin d l p) hsp_G
      hdecay_multi_T hslice_dual_T
      (fun z _u hu0 huβ => (hexit_T z hu0 huβ).1)
    have ht1 : (s₀ : ℝ) * ((2 * Nat.floor A_big + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_exit * β) ≤
        (s₀ : ℝ) * (3 * (s₀ : ℝ) * c_A) ^ d * β ^ d * Real.exp (-c_exit * β) := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hfl_pow s₀ le_rfl) (Nat.cast_nonneg s₀)) (Real.exp_pos (-c_exit * β)).le
      linarith only [h]
    have ht2 : 102 * (C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A_big ^ ξ_s) +
          (μ (G_unpin d l p)ᶜ).toReal) ≤
        102 * (C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) + p ^ (2 * d)) := by
      have hξ : A ^ ξ_s ≤ A_big ^ ξ_s := Real.rpow_le_rpow (by linarith only [hA_ge1]) hA_le_Abig hξ_s.le
      have hexp : Real.exp (-c_s * A_big ^ ξ_s) ≤ Real.exp (-c_s * A ^ ξ_s) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left hξ hc_s.le
        linarith only [hmul]
      have hCs := mul_le_mul_of_nonneg_left hexp hC_s.le
      linarith only [hCs, hG_compl]
    have ht3 : Real.sqrt (3 * C_dual * ((s₀ : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) / β * (E_D / (T.card : ℝ))) ≤
        (ε / 4) * β ^ (-(d : ℝ) / 2) := by
      rw [hTcard]
      have hinside : 3 * C_dual * ((s₀ : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) / β * (E_D / (m : ℝ)) ≤
          (Real.sqrt (6 * C_dual * (K_abs + 1)) * (s₀ : ℝ) ^ ((2 - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2)) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hED_div
          (div_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * C_dual)
            (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg s₀) hβpos.le) ((2 - (d : ℝ)) / 2))) hβpos.le)
        refine h1.trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast ((s₀ : ℝ) ^ ((2 - (d : ℝ)) / 4)) 2,
          ← Real.rpow_mul (by linarith),
          ← Real.rpow_natCast (β ^ (-(d : ℝ) / 2)) 2,
          ← Real.rpow_mul hβpos.le,
          Real.mul_rpow (by linarith) hβpos.le,
          div_eq_mul_inv (3 * C_dual * _), ← Real.rpow_neg_one β]
        have hs_exp : (2 - (d : ℝ)) / 4 * ((2 : ℕ) : ℝ) = (2 - (d : ℝ)) / 2 := by push_cast; ring
        have hβ_exp : (2 - (d : ℝ)) / 2 + -1 + -(d : ℝ) / 2 = -(d : ℝ) / 2 * ((2 : ℕ) : ℝ) := by push_cast; ring
        rw [hs_exp]
        have hβmul : β ^ ((2 - (d : ℝ)) / 2) * β ^ (-1 : ℝ) * β ^ (-(d : ℝ) / 2) =
            β ^ (-(d : ℝ) / 2 * ((2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos, hβ_exp]
        calc 3 * C_dual * ((s₀ : ℝ) ^ ((2 - (d : ℝ)) / 2) * β ^ ((2 - (d : ℝ)) / 2)) * β ^ (-1 : ℝ) *
              (2 * (K_abs + 1) * β ^ (-(d : ℝ) / 2))
            = 6 * C_dual * (K_abs + 1) * (s₀ : ℝ) ^ ((2 - (d : ℝ)) / 2) *
                (β ^ ((2 - (d : ℝ)) / 2) * β ^ (-1 : ℝ) * β ^ (-(d : ℝ) / 2)) := by ring
          _ = 6 * C_dual * (K_abs + 1) * (s₀ : ℝ) ^ ((2 - (d : ℝ)) / 2) *
                β ^ (-(d : ℝ) / 2 * ((2 : ℕ) : ℝ)) := by rw [hβmul]
      have hsq := Real.sqrt_le_sqrt hinside
      rw [Real.sqrt_sq (by positivity)] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right hs₀_tail (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2)))
    have ht4 : Real.sqrt (3 * (T.card : ℝ) * C_dual *
          (U ^ ((2 : ℝ) - (d : ℝ)) + A_big ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β *
          (E_D / (T.card : ℝ))) ≤ δ / 2 := by
      rw [hTcard]
      have h1 : 3 * (m : ℝ) * C_dual *
          (U ^ ((2 : ℝ) - (d : ℝ)) + A_big ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β * (E_D / (m : ℝ)) ≤
          (δ / 2) ^ 2 :=
        (mul_le_mul_of_nonneg_left hED_div (by positivity)).trans hU_err2
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
    have ht5 : C_dual * L ^ (-(d : ℝ) / 2) * Real.sqrt (E_D / q) ≤ δ / 2 := by
      have hLsqrt : L ^ (-(d : ℝ) / 2) = Real.sqrt ((V d l : ℝ)⁻¹) := by
        rw [← hL_pow_V, Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; congr 1; ring
      have hprod_eq : L ^ (-(d : ℝ) / 2) * Real.sqrt (E_D / q) = Real.sqrt (E_D / K) := by
        rw [hLsqrt, ← Real.sqrt_mul (inv_nonneg.mpr hVpos.le)]
        congr 1; rw [hq_def]; field_simp [hVpos.ne', hK_pos_val.ne']
      have hED_le : E_D ≤ 2 * (K_abs + 1) * (m : ℝ) * β ^ (-(d : ℝ) / 2) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
        have h1 := (div_le_iff₀ hmpos).mp hED_div
        linarith only [h1]
      have hdiv_le : E_D / K ≤ 2 * (K_abs + 1) * (m : ℝ) * β ^ (-(d : ℝ) / 2) / K :=
        div_le_div_of_nonneg_right hED_le hK_pos_val.le
      rw [mul_assoc, hprod_eq]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) hC_dual.le).trans hK_dual
    linarith only [hp3, ht1, ht2, ht3, ht4, ht5]
  -- Combine Pieces (i), (ii), (iii) across `j ∈ Icc 1 s₀`
  have hcard_Icc : ((Finset.Icc 1 s₀).card : ℝ) = (s₀ : ℝ) := by rw [Nat.card_Icc]; simp
  have hsum_12 :
      (∑ j ∈ Finset.Icc 1 s₀,
        ((∑ x ∈ T, ∫ ω, ((contKernel d l β T ω) ^ j) x x ∂μ) / (T.card : ℝ) +
         (∑ x ∈ T, ∑ y ∈ T.erase x, ∫ ω, ((contKernel d l β T ω) ^ j) y x ∂μ) / (T.card : ℝ))) ≤
      (∑ j ∈ Finset.Icc 1 s₀, P_RW d l ((j : ℝ) * β) 0 0) +
      (s₀ : ℝ) * (P_RW d l (β / 2) 0 0 * (16 * (d : ℝ) * C_pair * β)) +
      (s₀ : ℝ) * (C_dec * β ^ (-(d : ℝ) / 2) * (16 * (d : ℝ) * C_pair * ((s₀ : ℝ) * β))) +
      (s₀ : ℝ) * ((s₀ : ℝ) * (3 * (s₀ : ℝ) * c_A) ^ d * β ^ d * Real.exp (-c_exit * β) + 2 * Real.exp (-c_exit * β)) +
      (s₀ : ℝ) * (200 * (C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) + p ^ (2 * d))) := by
    have hle_sum := Finset.sum_le_sum fun j hj => add_le_add (hpiece2 j hj) (hpiece1 j hj)
    refine hle_sum.trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_Icc]
    ring
  have hβ_exp_rel : β ^ (-(d : ℝ) / 2) * β = β ^ (1 - (d : ℝ) / 2) := by
    conv_lhs => arg 2; rw [← Real.rpow_one β]
    rw [← Real.rpow_add hβpos]; congr 1; ring
  have hc1_le : (s₀ : ℝ) * (P_RW d l (β / 2) 0 0 * (16 * (d : ℝ) * C_pair * β)) ≤
      (ε / 8) * β ^ (-(d : ℝ) / 2) := by
    have hP5 := P_RW_half_le_five_pow (d := d) hβ1 hL_ge_β
    have h1 : (s₀ : ℝ) * (P_RW d l (β / 2) 0 0 * (16 * (d : ℝ) * C_pair * β)) ≤
        (s₀ : ℝ) * (((5 : ℝ) ^ d * β ^ (-(d : ℝ) / 2)) * (16 * (d : ℝ) * C_pair * β)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP5 (by positivity)) (by linarith)
    have heq : (s₀ : ℝ) * (((5 : ℝ) ^ d * β ^ (-(d : ℝ) / 2)) * (16 * (d : ℝ) * C_pair * β)) =
        ((s₀ : ℝ) * (5 : ℝ) ^ d * (16 * (d : ℝ) * (2 * K_abs + 1)) * β ^ (1 - (d : ℝ) / 2)) * β ^ (-(d : ℝ) / 2) := by
      dsimp only [C_pair]
      rw [← hβ_exp_rel]; ring
    rw [heq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hcomp1 (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2)))
  have hc2_le : (s₀ : ℝ) * (C_dec * β ^ (-(d : ℝ) / 2) * (16 * (d : ℝ) * C_pair * ((s₀ : ℝ) * β))) ≤
      (ε / 8) * β ^ (-(d : ℝ) / 2) := by
    have heq : (s₀ : ℝ) * (C_dec * β ^ (-(d : ℝ) / 2) * (16 * (d : ℝ) * C_pair * ((s₀ : ℝ) * β))) =
        ((s₀ : ℝ) ^ 2 * C_dec * (16 * (d : ℝ) * (2 * K_abs + 1)) * β ^ (1 - (d : ℝ) / 2)) * β ^ (-(d : ℝ) / 2) := by
      dsimp only [C_pair]
      rw [← hβ_exp_rel]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcomp2 (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
  have hexit_le :
      (s₀ : ℝ) * ((s₀ : ℝ) * (3 * (s₀ : ℝ) * c_A) ^ d * β ^ d * Real.exp (-c_exit * β) + 2 * Real.exp (-c_exit * β)) +
      (s₀ : ℝ) * (3 * (s₀ : ℝ) * c_A) ^ d * β ^ d * Real.exp (-c_exit * β) ≤
      (ε / 16) * β ^ (-(d : ℝ) / 2) := by
    have hβd_ge1 : (1 : ℝ) ≤ β ^ d := one_le_pow₀ hβ1
    have h2exp : 2 * (s₀ : ℝ) * Real.exp (-c_exit * β) ≤ 2 * (s₀ : ℝ) * β ^ d * Real.exp (-c_exit * β) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβd_ge1 (by positivity : (0 : ℝ) ≤ 2 * (s₀ : ℝ)))
        (Real.exp_pos (-c_exit * β)).le
      linarith only [h1]
    have hlhs : (s₀ : ℝ) * ((s₀ : ℝ) * (3 * (s₀ : ℝ) * c_A) ^ d * β ^ d * Real.exp (-c_exit * β) + 2 * Real.exp (-c_exit * β)) +
          (s₀ : ℝ) * (3 * (s₀ : ℝ) * c_A) ^ d * β ^ d * Real.exp (-c_exit * β) =
        ((s₀ : ℝ) ^ 2 + (s₀ : ℝ)) * (3 * (s₀ : ℝ) * c_A) ^ d * β ^ d * Real.exp (-c_exit * β) +
          2 * (s₀ : ℝ) * Real.exp (-c_exit * β) := by ring
    have hrhs : (((s₀ : ℝ) ^ 2 + (s₀ : ℝ)) * (3 * (s₀ : ℝ) * c_A) ^ d + 2 * (s₀ : ℝ)) * β ^ d * Real.exp (-c_exit * β) =
        ((s₀ : ℝ) ^ 2 + (s₀ : ℝ)) * (3 * (s₀ : ℝ) * c_A) ^ d * β ^ d * Real.exp (-c_exit * β) +
          2 * (s₀ : ℝ) * β ^ d * Real.exp (-c_exit * β) := by ring
    linarith only [hlhs, hrhs, h2exp, hexit_bud]
  have hreg_tot :
      (s₀ : ℝ) * (200 * (C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) + p ^ (2 * d))) +
      102 * (C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) + p ^ (2 * d)) ≤
      (3 * ε / 16) * β ^ (-(d : ℝ) / 2) := by
    have heq : (s₀ : ℝ) * (200 * (C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) + p ^ (2 * d))) +
          102 * (C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) + p ^ (2 * d)) =
        (200 * (s₀ : ℝ) + 102) * (C_s * A_big ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) + p ^ (2 * d)) := by ring
    rw [heq]; exact hreg_bud
  have hu_eq : ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + ε / 4) * β ^ (-(d : ℝ) / 2) +
      (ε / 8) * β ^ (-(d : ℝ) / 2) + (ε / 8) * β ^ (-(d : ℝ) / 2) +
      (ε / 16) * β ^ (-(d : ℝ) / 2) + (3 * ε / 16) * β ^ (-(d : ℝ) / 2) +
      (ε / 4) * β ^ (-(d : ℝ) / 2) =
      ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + ε) * β ^ (-(d : ℝ) / 2) := by
    ring
  linarith only [hrT_decomp, hsum_12, hpiece3, hRW_sum, hc1_le, hc2_le, hexit_le, hreg_tot, hu_eq]

end SeparatedReturnBound

section BetaBudgets

/-- Existence of the inverse-temperature threshold `b > 1` and period count `s₀ ≥ 1`
satisfying all bootstrap and sharp `ε`-budget inequalities for every `β ≥ b`. -/
lemma beta_sharp_budgets {d M_torus : ℕ} (hd : 3 ≤ d) (hM_ge1 : 1 ≤ M_torus)
    {c_A p₀ c_s C_s ξ_s c_exit C_dec C_dual K_abs C₀ C_boot ε : ℝ}
    (hcA_ge1 : 1 ≤ c_A) (hp₀_pos : 0 < p₀) (hc_s : 0 < c_s) (hC_s : 0 < C_s) (hξ_s : 0 < ξ_s)
    (hc_exit : 0 < c_exit) (hC_dec : 0 < C_dec) (hC_dual : 0 < C_dual) (hK_pos : 0 < K_abs)
    (hC₀_ge1 : 1 ≤ C₀) (hCboot_pos : 0 < C_boot) (hε : 0 < ε) :
    ∃ (s₀ : ℕ) (B_rw b : ℝ), 1 ≤ s₀ ∧ 1 < b ∧
      (∀ β : ℝ, B_rw ≤ β → ∀ s : ℕ, ∃ N : ℕ, ∀ l : ℕ, N ≤ l →
        (∑ j ∈ Finset.Icc 1 s, P_RW d l ((j : ℝ) * β) 0 0) ≤
          ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + ε / 4) *
            β ^ (-(d : ℝ) / 2)) ∧
      Real.sqrt (6 * C_dual * (K_abs + 1)) * (s₀ : ℝ) ^ ((2 - (d : ℝ)) / 4) ≤ ε / 4 ∧
      ∀ β : ℝ, b ≤ β →
        let p : ℝ := β ^ (-(9 : ℝ) / 10)
        let p_eff : ℝ := p * Real.exp (8 * C₀)
        ∃ k₀ : ℕ, 1 ≤ k₀ ∧ B_rw ≤ β ∧ 0 < p ∧ p < 1 / 4 ∧ p_eff ≤ p₀ ∧
          2 * (1 / 4 : ℝ) ^ k₀ ≤ p ^ (2 * d) ∧
          (C₀ / p) * (k₀ : ℝ) ≤ C_boot * β ^ ((d : ℝ) / 2) ∧
          K_abs * (C_s * (c_A * β) ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) +
              Real.exp (-c_exit * β) + p ^ (2 * d)) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) ∧
          K_abs * (C_s * (c_A * β) ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) +
              Real.exp (-c_exit * β) + p ^ (2 * d)) +
            K_abs * ((M_torus : ℝ) * (1 + c_A * β) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)) +
            K_abs * ((M_torus : ℝ) * (c_A * β) ^ ((1 : ℝ) / 100) / β) ≤ 4 * p / 10 ∧
          (s₀ : ℝ) * (5 : ℝ) ^ d * (16 * (d : ℝ) * (2 * K_abs + 1)) * β ^ (1 - (d : ℝ) / 2) ≤ ε / 8 ∧
          (s₀ : ℝ) ^ 2 * C_dec * (16 * (d : ℝ) * (2 * K_abs + 1)) * β ^ (1 - (d : ℝ) / 2) ≤ ε / 8 ∧
          (((s₀ : ℝ) ^ 2 + (s₀ : ℝ)) * (3 * (s₀ : ℝ) * c_A) ^ d + 2 * (s₀ : ℝ)) *
            β ^ d * Real.exp (-c_exit * β) ≤ (ε / 16) * β ^ (-(d : ℝ) / 2) ∧
          (200 * (s₀ : ℝ) + 102) *
            (C_s * ((s₀ : ℝ) * (c_A * β)) ^ d * p_eff ^ (2 * d) +
             C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) + p ^ (2 * d)) ≤ (3 * ε / 16) * β ^ (-(d : ℝ) / 2) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hM_real : (1 : ℝ) ≤ (M_torus : ℝ) := by exact_mod_cast hM_ge1
  set E_c : ℝ := Real.exp (8 * C₀)
  have hEc_pos : 0 < E_c := Real.exp_pos _
  -- Step 1: Choose `s₀ : ℕ` (`1 ≤ s₀`) from `d, ε` so the delayed-tail constant `≤ ε / 4`
  obtain ⟨S₀, hS₀1, hS₀⟩ := rpow_neg_eventually_le (α := (2 - (d : ℝ)) / 4)
    (C := Real.sqrt (6 * C_dual * (K_abs + 1))) (ε := ε / 4)
    (by linarith) (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  set s₀ : ℕ := max 1 (Nat.ceil S₀)
  have hs₀ : 1 ≤ s₀ := le_max_left _ _
  have hs₀_tail : Real.sqrt (6 * C_dual * (K_abs + 1)) * (s₀ : ℝ) ^ ((2 - (d : ℝ)) / 4) ≤ ε / 4 := by
    refine hS₀ (s₀ : ℝ) ?_
    have h1 : S₀ ≤ (Nat.ceil S₀ : ℝ) := Nat.le_ceil S₀
    have h2 : (Nat.ceil S₀ : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil S₀)
    exact h1.trans h2
  -- Step 2: Obtain RW threshold `B_rw > 1` for `ε / 4`
  obtain ⟨B_rw, _hBrw_gt1, hB_rw⟩ := sum_P_RW_diag_eventually_le hd (by positivity : 0 < ε / 4)
  -- Step 3: Collect all `β`-thresholds (bootstrap + sharp `ε`-budgets)
  obtain ⟨B₀, _, h0⟩ := rpow_neg_eventually_le (α := -(9 : ℝ) / 10) (C := 1) (ε := 1 / 5)
    (by norm_num) zero_lt_one (by norm_num)
  obtain ⟨B₁, _, h1⟩ := rpow_neg_eventually_le (α := -(9 : ℝ) / 10) (C := E_c) (ε := p₀)
    (by norm_num) hEc_pos hp₀_pos
  obtain ⟨B₂, _, h2⟩ := rpow_neg_eventually_le (α := -(3 : ℝ) * (d : ℝ) / 10)
    (C := K_abs * C_s * c_A ^ d * E_c ^ (2 * d)) (ε := 1 / 16)
    (by linarith) (by positivity) (by norm_num)
  obtain ⟨B₃, _, h3⟩ := exp_neg_rpow_eventually_le (c := c_s * c_A ^ ξ_s) (ξ := ξ_s)
    (α := (d : ℝ) / 2) (C := K_abs * C_s) (ε := 1 / 16)
    (by positivity) hξ_s (by positivity) (by norm_num)
  obtain ⟨B₄, _, h4⟩ := exp_neg_rpow_eventually_le (c := c_exit) (ξ := 1)
    (α := (d : ℝ) / 2) (C := K_abs) (ε := 1 / 16)
    hc_exit zero_lt_one hK_pos (by norm_num)
  obtain ⟨B₅, _, h5⟩ := rpow_neg_eventually_le (α := -(13 : ℝ) * (d : ℝ) / 10)
    (C := K_abs) (ε := 1 / 16) (by linarith) hK_pos (by norm_num)
  obtain ⟨B₆, _, h6⟩ := rpow_neg_eventually_le (α := (9 : ℝ) / 10 - (d : ℝ) / 2)
    (C := 1 / 4) (ε := 1 / 5) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨B₇, _, h7⟩ := rpow_neg_eventually_le (α := (1 : ℝ) / 100 + (9 : ℝ) / 10 - (d : ℝ) / 2)
    (C := K_abs * (M_torus : ℝ) * (2 * c_A) ^ ((1 : ℝ) / 100)) (ε := 1 / 10)
    (by linarith) (by positivity) (by norm_num)
  obtain ⟨B₈, _, h8⟩ := rpow_neg_eventually_le (α := -(9 : ℝ) / 100)
    (C := K_abs * (M_torus : ℝ) * c_A ^ ((1 : ℝ) / 100)) (ε := 1 / 10)
    (by norm_num) (by positivity) (by norm_num)
  obtain ⟨B₉, _, h9⟩ := log_le_rpow_eventually (γ := (1 : ℝ) / 2)
    (C := 8 * (d : ℝ) * C₀ / C_boot) (by norm_num) (by positivity)
  obtain ⟨B₁₀, _, h10⟩ := rpow_neg_eventually_le (α := -(1 : ℝ) / 2)
    (C := (2 * (d : ℝ) + 4) * C₀ / C_boot) (ε := 1 / 2)
    (by norm_num) (by positivity) (by norm_num)
  obtain ⟨B_c1, _, hc1⟩ := rpow_neg_eventually_le (α := 1 - (d : ℝ) / 2)
    (C := (s₀ : ℝ) * (5 : ℝ) ^ d * (16 * (d : ℝ) * (2 * K_abs + 1))) (ε := ε / 8)
    (by linarith) (by positivity) (by positivity)
  obtain ⟨B_c2, _, hc2⟩ := rpow_neg_eventually_le (α := 1 - (d : ℝ) / 2)
    (C := (s₀ : ℝ) ^ 2 * C_dec * (16 * (d : ℝ) * (2 * K_abs + 1))) (ε := ε / 8)
    (by linarith) (by positivity) (by positivity)
  obtain ⟨B_ex, _, hex_b⟩ := exp_neg_rpow_eventually_le (c := c_exit) (ξ := 1)
    (α := 3 * (d : ℝ) / 2)
    (C := ((s₀ : ℝ) ^ 2 + (s₀ : ℝ)) * (3 * (s₀ : ℝ) * c_A) ^ d + 2 * (s₀ : ℝ)) (ε := ε / 16)
    hc_exit zero_lt_one (by positivity) (by positivity)
  obtain ⟨B_r1, _, hr1⟩ := rpow_neg_eventually_le (α := -(3 : ℝ) * (d : ℝ) / 10)
    (C := (200 * (s₀ : ℝ) + 102) * C_s * ((s₀ : ℝ) * c_A) ^ d * E_c ^ (2 * d)) (ε := ε / 16)
    (by linarith) (by positivity) (by positivity)
  obtain ⟨B_r2, _, hr2⟩ := exp_neg_rpow_eventually_le (c := c_s * c_A ^ ξ_s) (ξ := ξ_s)
    (α := (d : ℝ) / 2) (C := (200 * (s₀ : ℝ) + 102) * C_s) (ε := ε / 16)
    (by positivity) hξ_s (by positivity) (by positivity)
  obtain ⟨B_r3, _, hr3⟩ := rpow_neg_eventually_le (α := -(13 : ℝ) * (d : ℝ) / 10)
    (C := 200 * (s₀ : ℝ) + 102) (ε := ε / 16) (by linarith) (by positivity) (by positivity)
  set B_boot1 : ℝ := max (max (max B₀ B₁) (max B₂ B₃)) (max (max B₄ B₅) (max B₆ B₇))
  set B_boot2 : ℝ := max (max B₈ B₉) (max B₁₀ (max 2 B_rw))
  set B_sharp : ℝ := max (max (max B_c1 B_c2) (max B_ex B_r1)) (max B_r2 B_r3)
  set b : ℝ := max (max B_boot1 B_boot2) B_sharp
  have hb_gt1 : 1 < b := by
    have h2_boot2 : (2 : ℝ) ≤ B_boot2 :=
      (le_max_left 2 B_rw).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2_le : (2 : ℝ) ≤ b :=
      h2_boot2.trans ((le_max_right B_boot1 B_boot2).trans (le_max_left _ _))
    linarith
  refine ⟨s₀, B_rw, b, hs₀, hb_gt1, hB_rw, hs₀_tail, fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := (hb_gt1.le).trans hβ
  have hβpos : 0 < β := by linarith
  have hβ_boot1 : B_boot1 ≤ β := ((le_max_left B_boot1 B_boot2).trans (le_max_left _ _)).trans hβ
  have hβ_boot2 : B_boot2 ≤ β := ((le_max_right B_boot1 B_boot2).trans (le_max_left _ _)).trans hβ
  have hβ_sharp : B_sharp ≤ β := (le_max_right _ _).trans hβ
  have hβ_rw : B_rw ≤ β :=
    ((le_max_right 2 B_rw).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ_boot2
  have hβ_B0 : B₀ ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ_boot1
  have hβ_B1 : B₁ ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ_boot1
  have hβ_B2 : B₂ ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ_boot1
  have hβ_B3 : B₃ ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ_boot1
  have hβ_B4 : B₄ ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ_boot1
  have hβ_B5 : B₅ ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ_boot1
  have hβ_B6 : B₆ ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ_boot1
  have hβ_B7 : B₇ ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ_boot1
  have hβ_B8 : B₈ ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ_boot2
  have hβ_B9 : B₉ ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ_boot2
  have hβ_B10 : B₁₀ ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_boot2
  have hβ_c1 : B_c1 ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ_sharp
  have hβ_c2 : B_c2 ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ_sharp
  have hβ_ex : B_ex ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ_sharp
  have hβ_r1 : B_r1 ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ_sharp
  have hβ_r2 : B_r2 ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_sharp
  have hβ_r3 : B_r3 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ_sharp
  set p : ℝ := β ^ (-(9 : ℝ) / 10)
  set p_eff : ℝ := p * E_c
  set A : ℝ := c_A * β
  have hp0 : 0 < p := Real.rpow_pos_of_pos hβpos _
  have hp_lt14 : p < 1 / 4 := by have := h0 β hβ_B0; dsimp only [p]; linarith
  have hpeff_le : p_eff ≤ p₀ := by have := h1 β hβ_B1; dsimp only [p_eff, p]; linarith
  have hβ_rpow_2d : p ^ (2 * d) = β ^ (-(9 : ℝ) * (d : ℝ) / 5) := by
    dsimp only [p]
    rw [← Real.rpow_natCast (β ^ (-(9 : ℝ) / 10)) (2 * d), ← Real.rpow_mul hβpos.le]
    congr 1; push_cast; ring
  have hβ_cancel (e₁ e₂ : ℝ) : β ^ e₁ * β ^ e₂ = β ^ (e₁ + e₂) := (Real.rpow_add hβpos e₁ e₂).symm
  have hδ_β : K_abs * (C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
      Real.exp (-c_exit * β) + p ^ (2 * d)) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := by
    have h_t1 : K_abs * C_s * A ^ d * p_eff ^ (2 * d) ≤ (1 / 16 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      have h2m := mul_le_mul_of_nonneg_right (h2 β hβ_B2) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
      have heq : K_abs * C_s * A ^ d * p_eff ^ (2 * d) =
          K_abs * C_s * c_A ^ d * E_c ^ (2 * d) * β ^ (-(3 : ℝ) * (d : ℝ) / 10) * β ^ (-(d : ℝ) / 2) := by
        dsimp only [A, p_eff]; rw [mul_pow c_A β d, mul_pow p E_c (2 * d), hβ_rpow_2d, ← Real.rpow_natCast β d]
        have he : (d : ℝ) + -(9 : ℝ) * (d : ℝ) / 5 = -(3 : ℝ) * (d : ℝ) / 10 + -(d : ℝ) / 2 := by ring
        calc K_abs * C_s * (c_A ^ d * β ^ (d : ℝ)) * (β ^ (-(9 : ℝ) * (d : ℝ) / 5) * E_c ^ (2 * d))
            = K_abs * C_s * c_A ^ d * E_c ^ (2 * d) * (β ^ (d : ℝ) * β ^ (-(9 : ℝ) * (d : ℝ) / 5)) := by ring
          _ = K_abs * C_s * c_A ^ d * E_c ^ (2 * d) * (β ^ (-(3 : ℝ) * (d : ℝ) / 10) * β ^ (-(d : ℝ) / 2)) := by
              rw [hβ_cancel, hβ_cancel, he]
          _ = _ := by ring
      linarith only [h2m, heq]
    have h_t2 : K_abs * C_s * Real.exp (-c_s * A ^ ξ_s) ≤ (1 / 16 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      have h3m := mul_le_mul_of_nonneg_right (h3 β hβ_B3) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
      have heq : K_abs * C_s * Real.exp (-c_s * A ^ ξ_s) =
          K_abs * C_s * β ^ ((d : ℝ) / 2) * Real.exp (-(c_s * c_A ^ ξ_s) * β ^ ξ_s) * β ^ (-(d : ℝ) / 2) := by
        dsimp only [A]; rw [Real.mul_rpow (by linarith) hβpos.le]
        have harg : -c_s * (c_A ^ ξ_s * β ^ ξ_s) = -(c_s * c_A ^ ξ_s) * β ^ ξ_s := by ring
        rw [harg]
        have hbc : β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) = 1 := by
          rw [hβ_cancel, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
        calc K_abs * C_s * Real.exp (-(c_s * c_A ^ ξ_s) * β ^ ξ_s)
            = K_abs * C_s * Real.exp (-(c_s * c_A ^ ξ_s) * β ^ ξ_s) * (β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by
              rw [hbc, mul_one]
          _ = _ := by ring
      linarith only [h3m, heq]
    have h_t3 : K_abs * Real.exp (-c_exit * β) ≤ (1 / 16 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      have h4m := mul_le_mul_of_nonneg_right (h4 β hβ_B4) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
      have heq : K_abs * Real.exp (-c_exit * β) =
          K_abs * β ^ ((d : ℝ) / 2) * Real.exp (-c_exit * β ^ (1 : ℝ)) * β ^ (-(d : ℝ) / 2) := by
        rw [Real.rpow_one]
        have hbc : β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) = 1 := by
          rw [hβ_cancel, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
        calc K_abs * Real.exp (-c_exit * β)
            = K_abs * Real.exp (-c_exit * β) * (β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by rw [hbc, mul_one]
          _ = _ := by ring
      linarith only [h4m, heq]
    have h_t4 : K_abs * p ^ (2 * d) ≤ (1 / 16 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      have h5m := mul_le_mul_of_nonneg_right (h5 β hβ_B5) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
      have heq : K_abs * p ^ (2 * d) = K_abs * β ^ (-(13 : ℝ) * (d : ℝ) / 10) * β ^ (-(d : ℝ) / 2) := by
        rw [hβ_rpow_2d, mul_assoc, hβ_cancel]; congr 2; ring
      linarith only [h5m, heq]
    linarith only [h_t1, h_t2, h_t3, h_t4]
  have hβ_err : K_abs * (C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
      Real.exp (-c_exit * β) + p ^ (2 * d)) +
    K_abs * ((M_torus : ℝ) * (1 + A) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)) +
    K_abs * ((M_torus : ℝ) * A ^ ((1 : ℝ) / 100) / β) ≤ 4 * p / 10 := by
    have hpart1 : K_abs * (C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
        Real.exp (-c_exit * β) + p ^ (2 * d)) ≤ 2 * p / 10 := by
      have h6m := mul_le_mul_of_nonneg_right (h6 β hβ_B6) hp0.le
      have heq : (1 / 4 : ℝ) * β ^ ((9 : ℝ) / 10 - (d : ℝ) / 2) * p = (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := by
        dsimp only [p]; rw [mul_assoc, hβ_cancel]; congr 2; ring
      rw [heq] at h6m; linarith only [hδ_β, h6m]
    have hpart2 : K_abs * ((M_torus : ℝ) * (1 + A) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)) ≤ p / 10 := by
      have h1A : 1 + A ≤ 2 * c_A * β := by
        dsimp only [A]
        have h1 : 1 ≤ c_A * β := le_trans hcA_ge1 (le_mul_of_one_le_right (by linarith) hβ1)
        linarith only [h1]
      have hpow : (1 + A) ^ ((1 : ℝ) / 100) ≤ (2 * c_A) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) := by
        rw [← Real.mul_rpow (by linarith) hβpos.le]
        exact Real.rpow_le_rpow (by linarith) h1A (by norm_num)
      have h7m := mul_le_mul_of_nonneg_right (h7 β hβ_B7) hp0.le
      have heq : K_abs * (M_torus : ℝ) * (2 * c_A) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100 + 9 / 10 - (d : ℝ) / 2) * p =
          K_abs * ((M_torus : ℝ) * ((2 * c_A) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100)) * β ^ (-(d : ℝ) / 2)) := by
        dsimp only [p]
        have hβe : β ^ ((1 : ℝ) / 100 + 9 / 10 - (d : ℝ) / 2) * β ^ (-(9 : ℝ) / 10) =
            β ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2) := by
          rw [hβ_cancel, hβ_cancel]; congr 1; ring
        calc K_abs * (M_torus : ℝ) * (2 * c_A) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100 + 9 / 10 - (d : ℝ) / 2) * β ^ (-(9 : ℝ) / 10)
            = K_abs * (M_torus : ℝ) * (2 * c_A) ^ ((1 : ℝ) / 100) *
                (β ^ ((1 : ℝ) / 100 + 9 / 10 - (d : ℝ) / 2) * β ^ (-(9 : ℝ) / 10)) := by ring
          _ = _ := by rw [hβe]; ring
      rw [heq] at h7m
      have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg M_torus)) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))) hK_pos.le
      linarith only [hle, h7m]
    have hpart3 : K_abs * ((M_torus : ℝ) * A ^ ((1 : ℝ) / 100) / β) ≤ p / 10 := by
      have h8m := mul_le_mul_of_nonneg_right (h8 β hβ_B8) hp0.le
      have heq : K_abs * (M_torus : ℝ) * c_A ^ ((1 : ℝ) / 100) * β ^ (-(9 : ℝ) / 100) * p =
          K_abs * ((M_torus : ℝ) * A ^ ((1 : ℝ) / 100) / β) := by
        dsimp only [A, p]; rw [Real.mul_rpow (by linarith) hβpos.le]
        have hβe : β ^ (-(9 : ℝ) / 100) * β ^ (-(9 : ℝ) / 10) = β ^ ((1 : ℝ) / 100) / β := by
          rw [div_eq_mul_inv (β ^ ((1 : ℝ) / 100)) β, ← Real.rpow_neg_one β, hβ_cancel, hβ_cancel]; congr 1; norm_num
        calc K_abs * (M_torus : ℝ) * c_A ^ ((1 : ℝ) / 100) * β ^ (-(9 : ℝ) / 100) * β ^ (-(9 : ℝ) / 10)
            = K_abs * (M_torus : ℝ) * c_A ^ ((1 : ℝ) / 100) * (β ^ (-(9 : ℝ) / 100) * β ^ (-(9 : ℝ) / 10)) := by ring
          _ = _ := by rw [hβe]; ring
      rw [heq] at h8m; linarith only [h8m]
    linarith only [hpart1, hpart2, hpart3]
  let k₀ : ℕ := max (2 * d) (Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) + 2)
  have hk₀_pos : 1 ≤ k₀ := by omega
  have h4k₀ : 2 * (1 / 4 : ℝ) ^ k₀ ≤ p ^ (2 * d) := by
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
    have hlog2 : Real.log 2 < (1 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have hlogp_pos : 0 < Real.log (1 / p) := Real.log_pos (by rw [one_div, one_lt_inv₀ hp0]; linarith)
    have hk₀_ge : 4 * (d : ℝ) * Real.log (1 / p) + 2 ≤ (k₀ : ℝ) := by
      have h1 : Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) + 2 ≤ k₀ := le_max_right _ _
      have h2 : 4 * (d : ℝ) * Real.log (1 / p) ≤ (Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) : ℝ) + 2 ≤ (k₀ : ℝ) := by exact_mod_cast h1
      linarith
    have hexp_ineq : Real.log 2 + (2 * (d : ℝ)) * Real.log (1 / p) ≤ (k₀ : ℝ) * Real.log 4 := by
      have h1 : (k₀ : ℝ) * 1 ≤ (k₀ : ℝ) * Real.log 4 := mul_le_mul_of_nonneg_left hlog4.le (Nat.cast_nonneg _)
      have h2 : 0 ≤ (d : ℝ) * Real.log (1 / p) := mul_nonneg (Nat.cast_nonneg _) hlogp_pos.le
      linarith only [h1, h2, hlog2, hk₀_ge]
    have h4pow : 2 * (1 / p) ^ (2 * d) ≤ (4 : ℝ) ^ k₀ := by
      have hL : Real.exp (Real.log 2 + (2 * (d : ℝ)) * Real.log (1 / p)) = 2 * (1 / p) ^ (2 * d) := by
        rw [Real.exp_add, Real.exp_log (by norm_num),
          show (2 * (d : ℝ)) * Real.log (1 / p) = ((2 * d : ℕ) : ℝ) * Real.log (1 / p) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log (by positivity)]
      have hR : Real.exp ((k₀ : ℝ) * Real.log 4) = (4 : ℝ) ^ k₀ := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [← hL, ← hR]; exact Real.exp_le_exp.mpr hexp_ineq
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k₀ := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h4pos]
    have hmul := mul_le_mul_of_nonneg_left h4pow (pow_nonneg hp0.le (2 * d))
    have hcancel : p ^ (2 * d) * (2 * (1 / p) ^ (2 * d)) = 2 := by
      rw [one_div, inv_pow]; field_simp [(pow_pos hp0 (2 * d)).ne']
    linarith
  have hBk₀_le : (C₀ / p) * (k₀ : ℝ) ≤ C_boot * β ^ ((d : ℝ) / 2) := by
    have hlogp : Real.log (1 / p) = (9 / 10 : ℝ) * Real.log β := by
      dsimp only [p]; rw [one_div, Real.log_inv, Real.log_rpow hβpos]; ring
    have hlogβ_pos : 0 ≤ Real.log β := Real.log_nonneg hβ1
    have hk₀_ub : (k₀ : ℝ) ≤ 4 * (d : ℝ) * Real.log β + (2 * (d : ℝ) + 4) := by
      have h1 : (k₀ : ℝ) ≤ (2 * (d : ℝ)) + ((Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) : ℝ) + 2) := by
        have : k₀ ≤ 2 * d + (Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) + 2) :=
          max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
        exact_mod_cast this
      have h2 : (Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) : ℝ) < 4 * (d : ℝ) * Real.log (1 / p) + 1 :=
        Nat.ceil_lt_add_one (by rw [hlogp]; positivity)
      rw [hlogp] at h1 h2
      have hdlog : 0 ≤ (d : ℝ) * Real.log β := mul_nonneg (Nat.cast_nonneg _) hlogβ_pos
      linarith only [h1, h2, hdlog]
    have hpow_mono : β ^ ((1 : ℝ) / 2) ≤ β ^ ((d : ℝ) / 2 - 9 / 10) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    have hstep1 : (4 * (d : ℝ) * C₀ / C_boot) * Real.log β ≤ (1 / 2 : ℝ) * β ^ ((d : ℝ) / 2 - 9 / 10) := by
      have h9b := h9 β hβ_B9
      have hhalf : (4 * (d : ℝ) * C₀ / C_boot) * Real.log β = (1 / 2 : ℝ) * (8 * (d : ℝ) * C₀ / C_boot * Real.log β) := by ring
      linarith only [h9b, hhalf, hpow_mono]
    have hstep2 : ((2 * (d : ℝ) + 4) * C₀ / C_boot) ≤ (1 / 2 : ℝ) * β ^ ((d : ℝ) / 2 - 9 / 10) := by
      have h10b := mul_le_mul_of_nonneg_right (h10 β hβ_B10) (Real.rpow_nonneg hβpos.le ((1 : ℝ) / 2))
      have hcancel : (2 * (d : ℝ) + 4) * C₀ / C_boot * β ^ (-(1 : ℝ) / 2) * β ^ ((1 : ℝ) / 2) =
          (2 * (d : ℝ) + 4) * C₀ / C_boot := by
        rw [mul_assoc, hβ_cancel, show -(1 : ℝ) / 2 + 1 / 2 = 0 by ring, Real.rpow_zero, mul_one]
      rw [hcancel] at h10b; linarith
    have hratio : (C₀ / C_boot) * (k₀ : ℝ) ≤ β ^ ((d : ℝ) / 2 - 9 / 10) := by
      have h1 : (C₀ / C_boot) * (k₀ : ℝ) ≤ (C₀ / C_boot) * (4 * (d : ℝ) * Real.log β + (2 * (d : ℝ) + 4)) :=
        mul_le_mul_of_nonneg_left hk₀_ub (div_nonneg (by linarith) hCboot_pos.le)
      have h2 : (C₀ / C_boot) * (4 * (d : ℝ) * Real.log β + (2 * (d : ℝ) + 4)) =
          (4 * (d : ℝ) * C₀ / C_boot) * Real.log β + ((2 * (d : ℝ) + 4) * C₀ / C_boot) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hratio (div_nonneg hCboot_pos.le hp0.le)
    have hLHS : C_boot / p * ((C₀ / C_boot) * (k₀ : ℝ)) = (C₀ / p) * (k₀ : ℝ) := by
      field_simp [hCboot_pos.ne', hp0.ne']
    have hRHS : C_boot / p * β ^ ((d : ℝ) / 2 - 9 / 10) = C_boot * β ^ ((d : ℝ) / 2) := by
      dsimp only [p]; rw [div_eq_mul_inv, ← Real.rpow_neg hβpos.le, mul_assoc, hβ_cancel]; congr 2; ring
    linarith
  have hcomp1 : (s₀ : ℝ) * (5 : ℝ) ^ d * (16 * (d : ℝ) * (2 * K_abs + 1)) * β ^ (1 - (d : ℝ) / 2) ≤ ε / 8 :=
    hc1 β hβ_c1
  have hcomp2 : (s₀ : ℝ) ^ 2 * C_dec * (16 * (d : ℝ) * (2 * K_abs + 1)) * β ^ (1 - (d : ℝ) / 2) ≤ ε / 8 :=
    hc2 β hβ_c2
  have hexit_bud : (((s₀ : ℝ) ^ 2 + (s₀ : ℝ)) * (3 * (s₀ : ℝ) * c_A) ^ d + 2 * (s₀ : ℝ)) *
      β ^ d * Real.exp (-c_exit * β) ≤ (ε / 16) * β ^ (-(d : ℝ) / 2) := by
    have h1 := mul_le_mul_of_nonneg_right (hex_b β hβ_ex) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
    have heq : (((s₀ : ℝ) ^ 2 + (s₀ : ℝ)) * (3 * (s₀ : ℝ) * c_A) ^ d + 2 * (s₀ : ℝ)) *
          β ^ d * Real.exp (-c_exit * β) =
        (((s₀ : ℝ) ^ 2 + (s₀ : ℝ)) * (3 * (s₀ : ℝ) * c_A) ^ d + 2 * (s₀ : ℝ)) *
          β ^ (3 * (d : ℝ) / 2) * Real.exp (-c_exit * β ^ (1 : ℝ)) * β ^ (-(d : ℝ) / 2) := by
      rw [Real.rpow_one, ← Real.rpow_natCast β d]
      have hbc : β ^ (3 * (d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) = β ^ (d : ℝ) := by
        rw [hβ_cancel]; congr 1; ring
      calc _ * β ^ (d : ℝ) * Real.exp (-c_exit * β)
          = _ * (β ^ (3 * (d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) * Real.exp (-c_exit * β) := by rw [hbc]
        _ = _ := by ring
    linarith only [h1, heq]
  have hreg_bud : (200 * (s₀ : ℝ) + 102) *
      (C_s * ((s₀ : ℝ) * (c_A * β)) ^ d * p_eff ^ (2 * d) +
       C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) + p ^ (2 * d)) ≤ (3 * ε / 16) * β ^ (-(d : ℝ) / 2) := by
    have h_a : (200 * (s₀ : ℝ) + 102) * (C_s * ((s₀ : ℝ) * (c_A * β)) ^ d * p_eff ^ (2 * d)) ≤
        (ε / 16) * β ^ (-(d : ℝ) / 2) := by
      have h1 := mul_le_mul_of_nonneg_right (hr1 β hβ_r1) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
      have heq : (200 * (s₀ : ℝ) + 102) * (C_s * ((s₀ : ℝ) * (c_A * β)) ^ d * p_eff ^ (2 * d)) =
          (200 * (s₀ : ℝ) + 102) * C_s * ((s₀ : ℝ) * c_A) ^ d * E_c ^ (2 * d) *
            β ^ (-(3 : ℝ) * (d : ℝ) / 10) * β ^ (-(d : ℝ) / 2) := by
        dsimp only [p_eff]
        rw [show (s₀ : ℝ) * (c_A * β) = ((s₀ : ℝ) * c_A) * β by ring,
          mul_pow ((s₀ : ℝ) * c_A) β d, mul_pow p E_c (2 * d), hβ_rpow_2d, ← Real.rpow_natCast β d]
        have he : (d : ℝ) + -(9 : ℝ) * (d : ℝ) / 5 = -(3 : ℝ) * (d : ℝ) / 10 + -(d : ℝ) / 2 := by ring
        calc (200 * (s₀ : ℝ) + 102) * (C_s * (((s₀ : ℝ) * c_A) ^ d * β ^ (d : ℝ)) *
              (β ^ (-(9 : ℝ) * (d : ℝ) / 5) * E_c ^ (2 * d)))
            = (200 * (s₀ : ℝ) + 102) * C_s * ((s₀ : ℝ) * c_A) ^ d * E_c ^ (2 * d) *
                (β ^ (d : ℝ) * β ^ (-(9 : ℝ) * (d : ℝ) / 5)) := by ring
          _ = (200 * (s₀ : ℝ) + 102) * C_s * ((s₀ : ℝ) * c_A) ^ d * E_c ^ (2 * d) *
                (β ^ (-(3 : ℝ) * (d : ℝ) / 10) * β ^ (-(d : ℝ) / 2)) := by
              rw [hβ_cancel, hβ_cancel, he]
          _ = _ := by ring
      linarith only [h1, heq]
    have h_b : (200 * (s₀ : ℝ) + 102) * (C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s)) ≤
        (ε / 16) * β ^ (-(d : ℝ) / 2) := by
      have h1 := mul_le_mul_of_nonneg_right (hr2 β hβ_r2) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
      have heq : (200 * (s₀ : ℝ) + 102) * (C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s)) =
          (200 * (s₀ : ℝ) + 102) * C_s * β ^ ((d : ℝ) / 2) *
            Real.exp (-(c_s * c_A ^ ξ_s) * β ^ ξ_s) * β ^ (-(d : ℝ) / 2) := by
        rw [Real.mul_rpow (by linarith) hβpos.le]
        have harg : -c_s * (c_A ^ ξ_s * β ^ ξ_s) = -(c_s * c_A ^ ξ_s) * β ^ ξ_s := by ring
        rw [harg]
        have hbc : β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) = 1 := by
          rw [hβ_cancel, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
        calc (200 * (s₀ : ℝ) + 102) * (C_s * Real.exp (-(c_s * c_A ^ ξ_s) * β ^ ξ_s))
            = (200 * (s₀ : ℝ) + 102) * C_s * Real.exp (-(c_s * c_A ^ ξ_s) * β ^ ξ_s) *
                (β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by rw [hbc, mul_one]; ring
          _ = _ := by ring
      linarith only [h1, heq]
    have h_c : (200 * (s₀ : ℝ) + 102) * p ^ (2 * d) ≤ (ε / 16) * β ^ (-(d : ℝ) / 2) := by
      have h1 := mul_le_mul_of_nonneg_right (hr3 β hβ_r3) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
      have heq : (200 * (s₀ : ℝ) + 102) * p ^ (2 * d) =
          (200 * (s₀ : ℝ) + 102) * β ^ (-(13 : ℝ) * (d : ℝ) / 10) * β ^ (-(d : ℝ) / 2) := by
        rw [hβ_rpow_2d, mul_assoc, hβ_cancel]; congr 2; ring
      linarith only [h1, heq]
    linarith only [h_a, h_b, h_c]
  exact ⟨k₀, hk₀_pos, hβ_rw, hp0, hp_lt14, hpeff_le, h4k₀, hBk₀_le, hδ_β, hβ_err, hcomp1, hcomp2, hexit_bud, hreg_bud⟩

end BetaBudgets

end TothSubDust
