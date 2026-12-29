import Conjectures.EdgePublic.TothAdditiveCorrelation.Pd1Bridge3

namespace TothAddCorrProof
noncomputable section
open scoped Classical

private lemma pb_snExpect_sq_snTransp_le {n : ℕ} (hn : 0 < n) (f : Equiv.Perm (Fin n) → ℝ) :
    snExpect (fun σ => (snTransp f σ) ^ 2) ≤ snExpect (fun σ => (f σ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpt : ∀ σ : Equiv.Perm (Fin n),
      (snTransp f σ) ^ 2 ≤ (∑ i : Fin n, ∑ j : Fin n, (f (σ * Equiv.swap i j)) ^ 2) / ((n : ℝ) ^ 2) := by
    intro σ
    unfold snTransp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun _ => (1 : ℝ)) (fun p => f (σ * Equiv.swap p.1 p.2))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Fintype.sum_prod_type] at hcs
    rw [← sq] at hcs
    rw [div_pow]
    calc (∑ i : Fin n, ∑ j : Fin n, f (σ * Equiv.swap i j)) ^ 2 / ((n : ℝ) ^ 2) ^ 2
        ≤ ((n : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, f (σ * Equiv.swap i j) ^ 2) / ((n : ℝ) ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hcs (by positivity)
      _ = (∑ i : Fin n, ∑ j : Fin n, f (σ * Equiv.swap i j) ^ 2) / (n : ℝ) ^ 2 := by
          rw [sq ((n : ℝ) ^ 2), mul_div_mul_left _ _ (sq_pos_of_pos hn_pos).ne']
  calc snExpect (fun σ => (snTransp f σ) ^ 2)
      ≤ snExpect (fun σ => (∑ i : Fin n, ∑ j : Fin n, (f (σ * Equiv.swap i j)) ^ 2) / ((n : ℝ) ^ 2)) := by
        unfold snExpect
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => hpt σ) (by positivity)
    _ = snExpect (fun σ => (f σ) ^ 2) := by
        unfold snExpect
        rw [← Finset.sum_div, Finset.sum_comm]
        have hswap : ∀ i : Fin n,
            ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, (f (σ * Equiv.swap i j)) ^ 2 =
            ∑ _j : Fin n, ∑ σ : Equiv.Perm (Fin n), (f σ) ^ 2 := by
          intro i
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun τ => (f τ) ^ 2)
        simp_rw [hswap]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hn_pos.ne', hnf]

private lemma pb_snExpect_sq_snTransp_iter_le {n : ℕ} (hn : 0 < n) (j : ℕ)
    (f : Equiv.Perm (Fin n) → ℝ) :
    snExpect (fun σ => ((snTransp^[j] f) σ) ^ 2) ≤ snExpect (fun σ => (f σ) ^ 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (pb_snExpect_sq_snTransp_le hn _).trans ih

private lemma pb_snTransp_iter_abs_le {n : ℕ} (hn : 0 < n) (j : ℕ)
    {f : Equiv.Perm (Fin n) → ℝ} {B : ℝ} (hf : ∀ σ, |f σ| ≤ B) (σ : Equiv.Perm (Fin n)) :
    |(snTransp^[j] f) σ| ≤ B := by
  induction j generalizing σ with
  | zero => exact hf σ
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact pb_snTransp_abs_le hn ih σ

private lemma pb_snTransp_iter_sub {n : ℕ} (j : ℕ) (f₁ f₂ : Equiv.Perm (Fin n) → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (snTransp^[j] (fun τ => f₁ τ - f₂ τ)) σ = (snTransp^[j] f₁) σ - (snTransp^[j] f₂) σ := by
  induction j generalizing σ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : snTransp^[j] (fun τ => f₁ τ - f₂ τ) = fun τ => (snTransp^[j] f₁) τ - (snTransp^[j] f₂) τ :=
      funext ih
    rw [hfun]
    unfold snTransp
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_sub_distrib _ _

private lemma pb_poisson_hasSum (t : ℝ) :
    HasSum (fun j : ℕ => Real.exp (-t) * (t ^ j / (j.factorial : ℝ))) 1 := by
  have hexp : HasSum (fun j : ℕ => t ^ j / (j.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have h1 := hexp.mul_left (Real.exp (-t))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1

private lemma pb_snSemi_sub {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (f₁ f₂ : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) :
    snSemi t (fun τ => f₁ τ - f₂ τ) σ = snSemi t f₁ σ - snSemi t f₂ σ := by
  let B₁ : ℝ := ∑ τ : Equiv.Perm (Fin n), |f₁ τ|
  let B₂ : ℝ := ∑ τ : Equiv.Perm (Fin n), |f₂ τ|
  have hB₁ : ∀ τ, |f₁ τ| ≤ B₁ := fun τ =>
    Finset.single_le_sum (f := fun τ => |f₁ τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)
  have hB₂ : ∀ τ, |f₂ τ| ≤ B₂ := fun τ =>
    Finset.single_le_sum (f := fun τ => |f₂ τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)
  have hexp : Summable (fun j : ℕ => t ^ j / (j.factorial : ℝ)) := by
    have h1 := (pb_poisson_hasSum t).summable.mul_left (Real.exp t)
    exact h1.congr fun j => by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hs₁ : Summable (fun j : ℕ => t ^ j / (j.factorial : ℝ) * (snTransp^[j] f₁) σ) := by
    refine Summable.of_norm_bounded (g := fun j => (t ^ j / (j.factorial : ℝ)) * B₁)
      (hexp.mul_right B₁) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg ht j) (by positivity))]
    exact mul_le_mul_of_nonneg_left (pb_snTransp_iter_abs_le hn j hB₁ σ) (by positivity)
  have hs₂ : Summable (fun j : ℕ => t ^ j / (j.factorial : ℝ) * (snTransp^[j] f₂) σ) := by
    refine Summable.of_norm_bounded (g := fun j => (t ^ j / (j.factorial : ℝ)) * B₂)
      (hexp.mul_right B₂) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg ht j) (by positivity))]
    exact mul_le_mul_of_nonneg_left (pb_snTransp_iter_abs_le hn j hB₂ σ) (by positivity)
  unfold snSemi
  simp_rw [pb_snTransp_iter_sub, mul_sub]
  rw [Summable.tsum_sub hs₁ hs₂, mul_sub]

private lemma pb_snExpect_sq_snSemi_le {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (f : Equiv.Perm (Fin n) → ℝ) :
    snExpect (fun σ => (snSemi t f σ) ^ 2) ≤ snExpect (fun σ => (f σ) ^ 2) := by
  let w : ℕ → ℝ := fun j => Real.exp (-t) * (t ^ j / (j.factorial : ℝ))
  have hw_nn : ∀ j, 0 ≤ w j := fun j => mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht j) (by positivity))
  have hw_sum : HasSum w 1 := pb_poisson_hasSum t
  let B : ℝ := ∑ τ : Equiv.Perm (Fin n), |f τ|
  have hB : ∀ τ, |f τ| ≤ B := fun τ =>
    Finset.single_le_sum (f := fun τ => |f τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs_a : ∀ σ : Equiv.Perm (Fin n), Summable (fun j : ℕ => w j * (snTransp^[j] f) σ) := fun σ => by
    refine Summable.of_norm_bounded (g := fun j => w j * B) (hw_sum.summable.mul_right B) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn j)]
    exact mul_le_mul_of_nonneg_left (pb_snTransp_iter_abs_le hn j hB σ) (hw_nn j)
  have hs_a2 : ∀ σ : Equiv.Perm (Fin n), Summable (fun j : ℕ => w j * ((snTransp^[j] f) σ) ^ 2) := fun σ => by
    refine Summable.of_norm_bounded (g := fun j => w j * B ^ 2) (hw_sum.summable.mul_right (B ^ 2)) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn j), abs_of_nonneg (sq_nonneg _)]
    have hab := pb_snTransp_iter_abs_le hn j hB σ
    have hsq : ((snTransp^[j] f) σ) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs ((snTransp^[j] f) σ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    exact mul_le_mul_of_nonneg_left hsq (hw_nn j)
  have hsemi_eq : ∀ σ, snSemi t f σ = ∑' j : ℕ, w j * (snTransp^[j] f) σ := by
    intro σ
    unfold snSemi
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    dsimp only [w]; ring
  have hjensen : ∀ σ : Equiv.Perm (Fin n),
      (snSemi t f σ) ^ 2 ≤ ∑' j : ℕ, w j * ((snTransp^[j] f) σ) ^ 2 := by
    intro σ
    set M := snSemi t f σ
    have hnn : 0 ≤ ∑' j : ℕ, w j * ((snTransp^[j] f) σ - M) ^ 2 :=
      tsum_nonneg fun j => mul_nonneg (hw_nn j) (sq_nonneg _)
    have hexpand : ∀ j : ℕ, w j * ((snTransp^[j] f) σ - M) ^ 2 =
        (w j * ((snTransp^[j] f) σ) ^ 2 - (2 * M) * (w j * (snTransp^[j] f) σ)) + M ^ 2 * w j := fun j => by ring
    simp_rw [hexpand] at hnn
    have h1 := (hs_a2 σ).sub ((hs_a σ).mul_left (2 * M))
    have h2 := hw_sum.summable.mul_left (M ^ 2)
    rw [Summable.tsum_add h1 h2, Summable.tsum_sub (hs_a2 σ) ((hs_a σ).mul_left (2 * M)),
      tsum_mul_left, tsum_mul_left, hw_sum.tsum_eq, ← hsemi_eq σ] at hnn
    linarith
  have htot_sum : HasSum (fun j : ℕ => w j * snExpect (fun σ => ((snTransp^[j] f) σ) ^ 2))
      (snExpect (fun σ => ∑' j : ℕ, w j * ((snTransp^[j] f) σ) ^ 2)) := by
    have hsum_fin := hasSum_sum fun σ (_ : σ ∈ Finset.univ) => (hs_a2 σ).hasSum
    have hdiv := hsum_fin.div_const (n.factorial : ℝ)
    refine hdiv.congr_fun fun j => ?_
    unfold snExpect
    rw [← Finset.mul_sum, mul_div_assoc]
  have hle_exp : snExpect (fun σ => (snSemi t f σ) ^ 2) ≤
      ∑' j : ℕ, w j * snExpect (fun σ => ((snTransp^[j] f) σ) ^ 2) := by
    rw [htot_sum.tsum_eq]
    unfold snExpect
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => hjensen σ) (by positivity)
  have hle_f2 : ∑' j : ℕ, w j * snExpect (fun σ => ((snTransp^[j] f) σ) ^ 2) ≤
      ∑' j : ℕ, w j * snExpect (fun σ => (f σ) ^ 2) := by
    refine Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (pb_snExpect_sq_snTransp_iter_le hn j f) (hw_nn j))
      htot_sum.summable (hw_sum.summable.mul_right _)
  calc snExpect (fun σ => (snSemi t f σ) ^ 2)
      ≤ ∑' j : ℕ, w j * snExpect (fun σ => (f σ) ^ 2) := hle_exp.trans hle_f2
    _ = (∑' j : ℕ, w j) * snExpect (fun σ => (f σ) ^ 2) := tsum_mul_right
    _ = snExpect (fun σ => (f σ) ^ 2) := by rw [hw_sum.tsum_eq, one_mul]

private lemma pb_ae_isSimplex
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)) :
    ∀ᵐ θ ∂ν, pb_isSimplex (P θ) := by
  filter_upwards [pb_gemW_tsum_ae_eq_one ν U hU hU01 hUcdf] with θ hθ
  obtain ⟨_, e, he⟩ := hPgem θ
  have hP_eq : ∀ i, P θ i = pb_gemW U θ (e i) := he
  refine ⟨fun i => (hP_eq i ▸ (pb_gemW_pos U hU01 θ (e i)).le), ?_, ?_⟩
  · have hhs : HasSum (fun i => P θ i) 1 := by
      have h1 := (e.hasSum_iff (f := fun i => pb_gemW U θ i)).mpr ((pb_gemW_summable U hU01 θ).hasSum)
      rw [hθ] at h1
      exact h1.congr_fun fun i => hP_eq i
    exact hhs.summable
  · have hhs : HasSum (fun i => P θ i) 1 := by
      have h1 := (e.hasSum_iff (f := fun i => pb_gemW U θ i)).mpr ((pb_gemW_summable U hU01 θ).hasSum)
      rw [hθ] at h1
      exact h1.congr_fun fun i => hP_eq i
    exact hhs.tsum_eq

private lemma pb_P_le_one_all
    {Θ : Type} (U P : Θ → ℕ → ℝ)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)) (θ : Θ) :
    (∀ i, 0 ≤ P θ i) ∧ Summable (P θ) ∧ ∑' i, P θ i ≤ 1 := by
  obtain ⟨_, e, he⟩ := hPgem θ
  have hhs := (e.hasSum_iff (f := fun i => pb_gemW U θ i)).mpr (pb_gemW_summable U hU01 θ).hasSum
  have hhs' : HasSum (P θ) (∑' i, pb_gemW U θ i) := hhs.congr_fun fun i => he i
  exact ⟨fun i => (he i ▸ (pb_gemW_pos U hU01 θ (e i)).le), hhs'.summable,
    hhs'.tsum_eq.le.trans (pb_gemW_tsum_le_one U hU01 θ)⟩

private lemma pb_measurable_psum_P
    {Θ : Type} [MeasurableSpace Θ] (U P : Θ → ℕ → ℝ) (hP : Measurable P)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    {d : ℕ} (hd : 1 ≤ d) :
    Measurable (fun θ => pb_psum d (P θ)) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N θ => ∑ i ∈ Finset.range N, (P θ i) ^ d)
    (fun N => Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hP).pow_const d)
    (tendsto_pi_nhds.mpr fun θ => ?_)
  have hP0 := pb_P_le_one_all U P hU01 hPgem θ
  have hle1 : ∀ i, P θ i ≤ 1 := fun i =>
    (Summable.le_tsum hP0.2.1 i fun j _ => hP0.1 j).trans hP0.2.2
  have hsum_d : Summable (fun i => (P θ i) ^ d) := by
    refine Summable.of_nonneg_of_le (fun i => pow_nonneg (hP0.1 i) d) (fun i => ?_) hP0.2.1
    conv_rhs => rw [← pow_one (P θ i)]
    exact pow_le_pow_of_le_one (hP0.1 i) (hle1 i) hd
  exact hsum_d.hasSum.tendsto_sum_nat

private lemma pb_measurable_mono_P
    {Θ : Type} [MeasurableSpace Θ] (U P : Θ → ℕ → ℝ) (hP : Measurable P)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)) (l : List ℕ) :
    Measurable (fun θ => pb_mono l (P θ)) := by
  unfold pb_mono
  exact Finset.measurable_prod _ fun s _ => pb_measurable_psum_P U P hP hU01 hPgem (by omega)

private lemma pb_mono_P_abs_le_one
    {Θ : Type} (U P : Θ → ℕ → ℝ)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (l : List ℕ) (θ : Θ) :
    |pb_mono l (P θ)| ≤ 1 := by
  have hP0 := pb_P_le_one_all U P hU01 hPgem θ
  have hle1 : ∀ i, P θ i ≤ 1 := fun i =>
    (Summable.le_tsum hP0.2.1 i fun j _ => hP0.1 j).trans hP0.2.2
  have hpsum_le : ∀ d, 1 ≤ d → pb_psum d (P θ) ≤ 1 := fun d hd => by
    have hsum_d : Summable (fun i => (P θ i) ^ d) := by
      refine Summable.of_nonneg_of_le (fun i => pow_nonneg (hP0.1 i) d) (fun i => ?_) hP0.2.1
      conv_rhs => rw [← pow_one (P θ i)]
      exact pow_le_pow_of_le_one (hP0.1 i) (hle1 i) hd
    exact (Summable.tsum_le_tsum (fun i => by
      conv_rhs => rw [← pow_one (P θ i)]
      exact pow_le_pow_of_le_one (hP0.1 i) (hle1 i) hd) hsum_d hP0.2.1).trans hP0.2.2
  have hpsum_nn : ∀ d, 0 ≤ pb_psum d (P θ) := fun d => tsum_nonneg fun i => pow_nonneg (hP0.1 i) d
  have hnn : 0 ≤ pb_mono l (P θ) := Finset.prod_nonneg fun s _ => hpsum_nn _
  rw [abs_of_nonneg hnn]
  exact Finset.prod_le_one₀ (fun s _ => hpsum_nn _) (fun s _ => hpsum_le _ (by omega))

private lemma pb_integrable_evalY
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hP : Measurable P)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)) (E : pb_Lin) :
    MeasureTheory.Integrable (fun θ => pb_evalY E (P θ)) ν := by
  induction E with
  | nil =>
    simp only [pb_evalY, List.map_nil, List.sum_nil]
    exact MeasureTheory.integrable_zero _ _ _
  | cons p rest ih =>
    simp only [pb_evalY, List.map_cons, List.sum_cons]
    have h1 : MeasureTheory.Integrable (fun θ => pb_mono p.2 (P θ)) ν :=
      MeasureTheory.Integrable.of_bound
        (pb_measurable_mono_P U P hP hU01 hPgem p.2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs]; exact pb_mono_P_abs_le_one U P hU01 hPgem p.2 θ)
    exact (h1.const_mul p.1).add ih

private lemma pb_snExpect_evalSn_tendsto
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U) (hP : Measurable P)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)) (E : pb_Lin) :
    Filter.Tendsto (fun n : ℕ => snExpect (n := n) (pb_evalSn E))
      Filter.atTop (nhds (∫ θ, pb_evalY E (P θ) ∂ν)) := by
  induction E with
  | nil =>
    simp only [pb_evalSn, pb_evalY, List.map_nil, List.sum_nil, snExpect, Finset.sum_const_zero,
      zero_div, MeasureTheory.integral_zero]
    exact tendsto_const_nhds
  | cons p rest ih =>
    have hsn : ∀ n : ℕ, snExpect (n := n) (pb_evalSn (p :: rest)) =
        p.1 * snExpect (n := n) (pb_snMono p.2) + snExpect (n := n) (pb_evalSn rest) := fun n => by
      have hfun : pb_evalSn (n := n) (p :: rest) = fun σ => p.1 * pb_snMono p.2 σ + pb_evalSn rest σ := by
        funext σ; simp [pb_evalSn]
      rw [hfun, pb_snExpect_add, pb_snExpect_const_mul]
    have h1 : MeasureTheory.Integrable (fun θ => pb_mono p.2 (P θ)) ν :=
      MeasureTheory.Integrable.of_bound
        (pb_measurable_mono_P U P hP hU01 hPgem p.2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs]; exact pb_mono_P_abs_le_one U P hU01 hPgem p.2 θ)
    have h2 := pb_integrable_evalY ν U P hP hU01 hPgem rest
    have hint : (∫ θ, pb_evalY (p :: rest) (P θ) ∂ν) =
        p.1 * (∫ θ, pb_mono p.2 (P θ) ∂ν) + (∫ θ, pb_evalY rest (P θ) ∂ν) := by
      have hfun : (fun θ => pb_evalY (p :: rest) (P θ)) = fun θ => p.1 * pb_mono p.2 (P θ) + pb_evalY rest (P θ) := by
        funext θ; simp [pb_evalY]
      rw [hfun, MeasureTheory.integral_add (h1.const_mul p.1) h2, MeasureTheory.integral_const_mul]
    simp_rw [hsn]
    rw [hint]
    exact ((pb_snExpect_mono_tendsto ν U P hU hU01 hUcdf hPgem p.2).const_mul p.1).add ih

private lemma pb_pd1_semi_integrable_and_tsum
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U) (hP : Measurable P)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (E₁ E₂ : pb_Lin) {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.Integrable (fun θ => pb_evalY E₁ (P θ) * semiH t (pb_evalY E₂) (P θ)) ν ∧
    (∫ θ, pb_evalY E₁ (P θ) * semiH t (pb_evalY E₂) (P θ) ∂ν) =
      ∑' j : ℕ, (Real.exp (-t) * (t ^ j / (j.factorial : ℝ))) *
        ∫ θ, pb_evalY (pb_mulLin E₁ (pb_stepLin^[j] E₂)) (P θ) ∂ν := by
  let w : ℕ → ℝ := fun j => Real.exp (-t) * (t ^ j / (j.factorial : ℝ))
  have hw_nn : ∀ j, 0 ≤ w j := fun j => mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht j) (by positivity))
  have hw_sum : HasSum w 1 := pb_poisson_hasSum t
  let B₁ := pb_linNorm E₁
  let B₂ := pb_linNorm E₂
  have hB₁_nn : 0 ≤ B₁ := pb_linNorm_nonneg E₁
  have hB₂_nn : 0 ≤ B₂ := pb_linNorm_nonneg E₂
  have hae_simp := pb_ae_isSimplex ν U P hU hU01 hUcdf hPgem
  let F : ℕ → Θ → ℝ := fun j θ => w j * pb_evalY (pb_mulLin E₁ (pb_stepLin^[j] E₂)) (P θ)
  have hF_int : ∀ j, MeasureTheory.Integrable (F j) ν := fun j =>
    (pb_integrable_evalY ν U P hP hU01 hPgem (pb_mulLin E₁ (pb_stepLin^[j] E₂))).const_mul (w j)
  have hF_pt_bd : ∀ j θ, pb_isSimplex (P θ) → ‖F j θ‖ ≤ w j * (B₁ * B₂) := by
    intro j θ hθ
    rw [Real.norm_eq_abs]
    dsimp only [F]
    rw [abs_mul, abs_of_nonneg (hw_nn j), pb_evalY_mulLin, abs_mul,
      ← pb_splitMergeK_iter_evalY j E₂ hθ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pb_evalY_abs_le E₁ hθ)
      (pb_splitMergeK_iter_abs_le j hB₂_nn (fun y hy => pb_evalY_abs_le E₂ hy) (P θ) hθ)
      (abs_nonneg _) hB₁_nn) (hw_nn j)
  have hF_norm_sum : Summable (fun j : ℕ => ∫ θ, ‖F j θ‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun j => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun j => ?_) (hw_sum.summable.mul_right (B₁ * B₂))
    have hbd : ∀ᵐ θ ∂ν, ‖F j θ‖ ≤ w j * (B₁ * B₂) := by
      filter_upwards [hae_simp] with θ hθ; exact hF_pt_bd j θ hθ
    have hle := MeasureTheory.integral_mono_ae (hF_int j).norm (MeasureTheory.integrable_const _) hbd
    simpa [MeasureTheory.integral_const] using hle
  have hF_ae_eq : ∀ᵐ θ ∂ν, pb_evalY E₁ (P θ) * semiH t (pb_evalY E₂) (P θ) = ∑' j : ℕ, F j θ := by
    filter_upwards [hae_simp] with θ hθ
    unfold semiH
    rw [← mul_assoc, mul_comm (pb_evalY E₁ (P θ)) (Real.exp (-t)), mul_assoc,
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    dsimp only [F, w]
    rw [pb_evalY_mulLin, pb_splitMergeK_iter_evalY j E₂ hθ]
    ring
  have hF_ae_summable : ∀ᵐ θ ∂ν, Summable (fun j => F j θ) := by
    filter_upwards [hae_simp] with θ hθ
    exact Summable.of_norm_bounded (hw_sum.summable.mul_right (B₁ * B₂)) fun j => hF_pt_bd j θ hθ
  have hlim_int : MeasureTheory.Integrable (fun θ => pb_evalY E₁ (P θ) * semiH t (pb_evalY E₂) (P θ)) ν := by
    have hsum_meas : MeasureTheory.AEStronglyMeasurable (fun θ => ∑' j : ℕ, F j θ) ν := by
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (f := fun N θ => ∑ j ∈ Finset.range N, F j θ)
        (fun N => (pb_integrable_finset_sum ν (Finset.range N) F fun j _ => hF_int j).aestronglyMeasurable) ?_
      filter_upwards [hF_ae_summable] with θ hθ
      exact hθ.hasSum.tendsto_sum_nat
    have hsum_int : MeasureTheory.Integrable (fun θ => ∑' j : ℕ, F j θ) ν := by
      refine MeasureTheory.Integrable.of_bound hsum_meas (B₁ * B₂) ?_
      filter_upwards [hae_simp, hF_ae_summable] with θ hθ hs
      rw [Real.norm_eq_abs]
      calc |∑' j : ℕ, F j θ|
          ≤ ∑' j : ℕ, ‖F j θ‖ := by rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hs.norm
        _ ≤ ∑' j : ℕ, w j * (B₁ * B₂) :=
            Summable.tsum_le_tsum (fun j => hF_pt_bd j θ hθ) hs.norm (hw_sum.summable.mul_right (B₁ * B₂))
        _ = B₁ * B₂ := by rw [tsum_mul_right, hw_sum.tsum_eq, one_mul]
    exact hsum_int.congr (hF_ae_eq.mono fun _ h => h.symm)
  refine ⟨hlim_int, ?_⟩
  rw [MeasureTheory.integral_congr_ae hF_ae_eq,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  refine tsum_congr fun j => ?_
  dsimp only [F, w]
  exact MeasureTheory.integral_const_mul _ _

private lemma pb_snExpect_semi_tendsto
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U) (hP : Measurable P)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (E₁ E₂ : pb_Lin) {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.Integrable (fun θ => pb_evalY E₁ (P θ) * semiH t (pb_evalY E₂) (P θ)) ν ∧
    Filter.Tendsto
      (fun n : ℕ => snExpect (n := n) (fun σ => pb_evalSn E₁ σ * snSemi (n := n) t (pb_evalSn E₂) σ))
      Filter.atTop
      (nhds (∫ θ, pb_evalY E₁ (P θ) * semiH t (pb_evalY E₂) (P θ) ∂ν)) := by
  let w : ℕ → ℝ := fun j => Real.exp (-t) * (t ^ j / (j.factorial : ℝ))
  have hw_nn : ∀ j, 0 ≤ w j := fun j => mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht j) (by positivity))
  have hw_sum : HasSum w 1 := pb_poisson_hasSum t
  let B₁ := pb_linNorm E₁
  let B₂ := pb_linNorm E₂
  have hB₁_nn : 0 ≤ B₁ := pb_linNorm_nonneg E₁
  have hB₂_nn : 0 ≤ B₂ := pb_linNorm_nonneg E₂
  have hpd1 := pb_pd1_semi_integrable_and_tsum ν U P hU hP hU01 hUcdf hPgem E₁ E₂ ht
  refine ⟨hpd1.1, ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1, hpd1.2]
  let aSn : ℕ → ℕ → ℝ := fun n j =>
    w j * snExpect (n := n + 1) (fun σ => pb_evalSn E₁ σ * (snTransp^[j] (pb_evalSn E₂)) σ)
  have hsn_eq : ∀ n : ℕ,
      snExpect (n := n + 1) (fun σ => pb_evalSn E₁ σ * snSemi (n := n + 1) t (pb_evalSn E₂) σ) =
      ∑' j : ℕ, aSn n j := by
    intro n
    have hn : 0 < n + 1 := Nat.succ_pos n
    have hpt : ∀ σ : Equiv.Perm (Fin (n + 1)),
        HasSum (fun j : ℕ => w j * (pb_evalSn E₁ σ * (snTransp^[j] (pb_evalSn E₂)) σ))
          (pb_evalSn E₁ σ * snSemi (n := n + 1) t (pb_evalSn E₂) σ) := by
      intro σ
      have hs : Summable (fun j : ℕ => w j * (pb_evalSn E₁ σ * (snTransp^[j] (pb_evalSn E₂)) σ)) := by
        refine Summable.of_norm_bounded (g := fun j => w j * (B₁ * B₂))
          (hw_sum.summable.mul_right (B₁ * B₂)) fun j => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn j), abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (pb_evalSn_abs_le hn E₁ σ)
          (pb_snTransp_iter_abs_le hn j (pb_evalSn_abs_le hn E₂) σ) (abs_nonneg _) hB₁_nn) (hw_nn j)
      have heq : pb_evalSn E₁ σ * snSemi (n := n + 1) t (pb_evalSn E₂) σ =
          ∑' j : ℕ, w j * (pb_evalSn E₁ σ * (snTransp^[j] (pb_evalSn E₂)) σ) := by
        unfold snSemi
        rw [← mul_assoc, mul_comm (pb_evalSn E₁ σ) (Real.exp (-t)), mul_assoc,
          ← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun j => ?_
        dsimp only [w]; ring
      rw [heq]
      exact hs.hasSum
    have htot := (hasSum_sum fun σ (_ : σ ∈ Finset.univ) => hpt σ).div_const ((n + 1).factorial : ℝ)
    have htot' : HasSum (aSn n)
        (snExpect (n := n + 1) (fun σ => pb_evalSn E₁ σ * snSemi (n := n + 1) t (pb_evalSn E₂) σ)) := by
      refine htot.congr_fun fun j => ?_
      dsimp only [aSn]
      unfold snExpect
      rw [← Finset.mul_sum, mul_div_assoc]
    exact htot'.tsum_eq.symm
  simp_rw [hsn_eq]
  refine tendsto_tsum_of_dominated_convergence (hw_sum.summable.mul_right (B₁ * B₂)) ?_ ?_
  · intro j
    have hlim_E : Filter.Tendsto (fun n : ℕ =>
        snExpect (n := n + 1) (pb_evalSn (pb_mulLin E₁ (pb_stepLin^[j] E₂))))
        Filter.atTop (nhds (∫ θ, pb_evalY (pb_mulLin E₁ (pb_stepLin^[j] E₂)) (P θ) ∂ν)) :=
      (pb_snExpect_evalSn_tendsto ν U P hU hP hU01 hUcdf hPgem _).comp (Filter.tendsto_add_atTop_nat 1)
    obtain ⟨C, hC_nn, hC⟩ := pb_snTransp_iter_evalSn_err j E₂
    have herr : Filter.Tendsto (fun n : ℕ =>
        snExpect (n := n + 1) (fun σ => pb_evalSn E₁ σ * (snTransp^[j] (pb_evalSn E₂)) σ) -
        snExpect (n := n + 1) (pb_evalSn (pb_mulLin E₁ (pb_stepLin^[j] E₂))))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ => B₁ * C / ((n + 1 : ℕ) : ℝ)) (fun n => ?_) ?_
      · rw [Real.norm_eq_abs, ← pb_snExpect_sub]
        refine pb_snExpect_abs_le fun σ => ?_
        rw [pb_evalSn_mulLin, ← mul_sub, abs_mul]
        calc |pb_evalSn E₁ σ| * |(snTransp^[j] (pb_evalSn E₂)) σ - pb_evalSn (pb_stepLin^[j] E₂) σ|
            ≤ B₁ * (C / ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul (pb_evalSn_abs_le (Nat.succ_pos n) E₁ σ)
                (hC (n + 1) (Nat.succ_pos n) σ) (abs_nonneg _) hB₁_nn
          _ = B₁ * C / ((n + 1 : ℕ) : ℝ) := by ring
      · have h1 : Filter.Tendsto (fun n : ℕ => (B₁ * C) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
          (tendsto_const_div_atTop_nhds_zero_nat (B₁ * C)).comp (Filter.tendsto_add_atTop_nat 1)
        exact h1
    have hinner : Filter.Tendsto (fun n : ℕ =>
        snExpect (n := n + 1) (fun σ => pb_evalSn E₁ σ * (snTransp^[j] (pb_evalSn E₂)) σ))
        Filter.atTop (nhds (∫ θ, pb_evalY (pb_mulLin E₁ (pb_stepLin^[j] E₂)) (P θ) ∂ν)) := by
      have hsum := herr.add hlim_E
      simp only [sub_add_cancel, zero_add] at hsum
      exact hsum
    exact hinner.const_mul (w j)
  · refine Filter.Eventually.of_forall fun n j => ?_
    dsimp only [aSn]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn j)]
    refine mul_le_mul_of_nonneg_left (pb_snExpect_abs_le fun σ => ?_) (hw_nn j)
    rw [abs_mul]
    exact mul_le_mul (pb_evalSn_abs_le (Nat.succ_pos n) E₁ σ)
      (pb_snTransp_iter_abs_le (Nat.succ_pos n) j (pb_evalSn_abs_le (Nat.succ_pos n) E₂) σ)
      (abs_nonneg _) hB₁_nn

private lemma pb_mul_sub_decomp (a a' b b' : ℝ) :
    a * b - a' * b' = (a - a') * b' + a' * (b - b') + (a - a') * (b - b') := by ring

private lemma pb_snCov_perturb_bound {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (A B A' B' : Equiv.Perm (Fin n) → ℝ) {B₁ B₂ δ₁ δ₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (hδ₁ : 0 ≤ δ₁)
    (hA' : Real.sqrt (snExpect (fun σ => (A' σ) ^ 2)) ≤ B₁)
    (hB' : Real.sqrt (snExpect (fun σ => (B' σ) ^ 2)) ≤ B₂)
    (hdA : Real.sqrt (snExpect (fun σ => (A σ - A' σ) ^ 2)) ≤ δ₁)
    (hdB : Real.sqrt (snExpect (fun σ => (B σ - B' σ) ^ 2)) ≤ δ₂) :
    |(snExpect (fun σ => A σ * snSemi t B σ) - snExpect A * snExpect (snSemi t B)) -
     (snExpect (fun σ => A' σ * snSemi t B' σ) - snExpect A' * snExpect (snSemi t B'))| ≤
    2 * (δ₁ * B₂ + B₁ * δ₂ + δ₁ * δ₂) := by
  let dA : Equiv.Perm (Fin n) → ℝ := fun σ => A σ - A' σ
  let dB : Equiv.Perm (Fin n) → ℝ := fun σ => B σ - B' σ
  have hsplit : (snExpect (fun σ => A σ * snSemi t B σ) - snExpect A * snExpect (snSemi t B)) -
      (snExpect (fun σ => A' σ * snSemi t B' σ) - snExpect A' * snExpect (snSemi t B')) =
      (snExpect (fun σ => A σ * snSemi t B σ) - snExpect (fun σ => A' σ * snSemi t B' σ)) -
      (snExpect A * snExpect (snSemi t B) - snExpect A' * snExpect (snSemi t B')) := by ring
  rw [hsplit]
  have hHB'_sq : Real.sqrt (snExpect (fun σ => (snSemi t B' σ) ^ 2)) ≤ B₂ :=
    (Real.sqrt_le_sqrt (pb_snExpect_sq_snSemi_le hn ht B')).trans hB'
  have hHdB_sq : Real.sqrt (snExpect (fun σ => (snSemi t dB σ) ^ 2)) ≤ δ₂ :=
    (Real.sqrt_le_sqrt (pb_snExpect_sq_snSemi_le hn ht dB)).trans hdB
  have hterm1 : |snExpect (fun σ => A σ * snSemi t B σ) - snExpect (fun σ => A' σ * snSemi t B' σ)| ≤
      δ₁ * B₂ + B₁ * δ₂ + δ₁ * δ₂ := by
    have hdecomp : snExpect (fun σ => A σ * snSemi t B σ) - snExpect (fun σ => A' σ * snSemi t B' σ) =
        snExpect (fun σ => dA σ * snSemi t B' σ) +
        snExpect (fun σ => A' σ * snSemi t dB σ) +
        snExpect (fun σ => dA σ * snSemi t dB σ) := by
      rw [← pb_snExpect_sub, ← pb_snExpect_add, ← pb_snExpect_add]
      congr 1; funext σ
      rw [pb_mul_sub_decomp (A σ) (A' σ) (snSemi t B σ) (snSemi t B' σ),
        ← pb_snSemi_sub hn ht B B' σ]
    rw [hdecomp]
    have h1 : |snExpect (fun σ => dA σ * snSemi t B' σ)| ≤ δ₁ * B₂ :=
      (pb_snExpect_cauchy_schwarz dA (snSemi t B')).trans
        (mul_le_mul hdA hHB'_sq (Real.sqrt_nonneg _) hδ₁)
    have h2 : |snExpect (fun σ => A' σ * snSemi t dB σ)| ≤ B₁ * δ₂ :=
      (pb_snExpect_cauchy_schwarz A' (snSemi t dB)).trans
        (mul_le_mul hA' hHdB_sq (Real.sqrt_nonneg _) hB₁)
    have h3 : |snExpect (fun σ => dA σ * snSemi t dB σ)| ≤ δ₁ * δ₂ :=
      (pb_snExpect_cauchy_schwarz dA (snSemi t dB)).trans
        (mul_le_mul hdA hHdB_sq (Real.sqrt_nonneg _) hδ₁)
    have htri1 := abs_add_le
      (snExpect (fun σ => dA σ * snSemi t B' σ) + snExpect (fun σ => A' σ * snSemi t dB σ))
      (snExpect (fun σ => dA σ * snSemi t dB σ))
    have htri2 := abs_add_le
      (snExpect (fun σ => dA σ * snSemi t B' σ))
      (snExpect (fun σ => A' σ * snSemi t dB σ))
    linarith
  have hterm2 : |snExpect A * snExpect (snSemi t B) - snExpect A' * snExpect (snSemi t B')| ≤
      δ₁ * B₂ + B₁ * δ₂ + δ₁ * δ₂ := by
    have hcs1 : ∀ f : Equiv.Perm (Fin n) → ℝ, |snExpect f| ≤ Real.sqrt (snExpect (fun σ => (f σ) ^ 2)) := by
      intro f
      have := pb_snExpect_cauchy_schwarz f (fun _ => (1 : ℝ))
      simpa [pb_snExpect_one] using this
    have h_dA : |snExpect dA| ≤ δ₁ := (hcs1 dA).trans hdA
    have h_dB : |snExpect (snSemi t dB)| ≤ δ₂ := (hcs1 (snSemi t dB)).trans hHdB_sq
    have h_A' : |snExpect A'| ≤ B₁ := (hcs1 A').trans hA'
    have h_HB' : |snExpect (snSemi t B')| ≤ B₂ := (hcs1 (snSemi t B')).trans hHB'_sq
    have hdecomp : snExpect A * snExpect (snSemi t B) - snExpect A' * snExpect (snSemi t B') =
        snExpect dA * snExpect (snSemi t B') +
        snExpect A' * snExpect (snSemi t dB) +
        snExpect dA * snExpect (snSemi t dB) := by
      rw [pb_mul_sub_decomp (snExpect A) (snExpect A') (snExpect (snSemi t B)) (snExpect (snSemi t B')),
        ← pb_snExpect_sub A A']
      have h2 : snExpect (snSemi t B) - snExpect (snSemi t B') = snExpect (snSemi t dB) := by
        rw [← pb_snExpect_sub]; congr 1; funext σ; exact (pb_snSemi_sub hn ht B B' σ).symm
      rw [h2]
    rw [hdecomp]
    have h1 := mul_le_mul h_dA h_HB' (abs_nonneg _) hδ₁
    have h2 := mul_le_mul h_A' h_dB (abs_nonneg _) hB₁
    have h3 := mul_le_mul h_dA h_dB (abs_nonneg _) hδ₁
    have htri1 := abs_add_le
      (snExpect dA * snExpect (snSemi t B') + snExpect A' * snExpect (snSemi t dB))
      (snExpect dA * snExpect (snSemi t dB))
    have htri2 := abs_add_le
      (snExpect dA * snExpect (snSemi t B'))
      (snExpect A' * snExpect (snSemi t dB))
    rw [abs_mul] at htri1
    rw [abs_mul, abs_mul] at htri2
    linarith
  have habs := abs_sub
    (snExpect (fun σ => A σ * snSemi t B σ) - snExpect (fun σ => A' σ * snSemi t B' σ))
    (snExpect A * snExpect (snSemi t B) - snExpect A' * snExpect (snSemi t B'))
  linarith

private lemma pb_snCov_sub_full_tendsto (g h : Polynomial ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let E₁ : pb_Lin := pb_polyLin g
    let E₂ : pb_Lin := pb_polyLin h
    let snCovFull : ℕ → ℝ := fun n =>
      snExpect (n := n) (fun σ => pb_evalSn E₁ σ * snSemi (n := n) t (pb_evalSn E₂) σ) -
      snExpect (n := n) (pb_evalSn E₁) *
        snExpect (n := n) (fun σ => snSemi (n := n) t (pb_evalSn E₂) σ)
    Filter.Tendsto
      (fun n : ℕ => snCov (n := n) t (fun x => g.eval x) (fun x => h.eval x) - snCovFull n)
      Filter.atTop (nhds 0) := by
  intro E₁ E₂ snCovFull
  let B₁ := pb_linNorm E₁
  let B₂ := pb_linNorm E₂
  have hB₁_nn : 0 ≤ B₁ := pb_linNorm_nonneg E₁
  have hB₂_nn : 0 ≤ B₂ := pb_linNorm_nonneg E₂
  let δ₁ : ℕ → ℝ := fun n => Real.sqrt 2 * ((1 / (n : ℝ)) * |g.eval (1 / (n : ℝ))|)
  let δ₂ : ℕ → ℝ := fun n => Real.sqrt 2 * ((1 / (n : ℝ)) * |h.eval (1 / (n : ℝ))|)
  have hδ_lim : ∀ (p : Polynomial ℝ),
      Filter.Tendsto (fun n : ℕ => Real.sqrt 2 * ((1 / (n : ℝ)) * |p.eval (1 / (n : ℝ))|))
        Filter.atTop (nhds 0) := by
    intro p
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have hp : Filter.Tendsto (fun n : ℕ => |p.eval (1 / (n : ℝ))|) Filter.atTop (nhds |p.eval 0|) :=
      (p.continuous.abs.tendsto 0).comp hinv
    have hmul := (hinv.mul hp).const_mul (Real.sqrt 2)
    simpa using hmul
  have hbd_lim : Filter.Tendsto
      (fun n : ℕ => 2 * (δ₁ n * B₂ + B₁ * δ₂ n + δ₁ n * δ₂ n))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto δ₁ Filter.atTop (nhds 0) := hδ_lim g
    have h2 : Filter.Tendsto δ₂ Filter.atTop (nhds 0) := hδ_lim h
    have hcomb := (((h1.mul_const B₂).add (h2.const_mul B₁)).add (h1.mul h2)).const_mul 2
    simpa using hcomb
  refine squeeze_zero_norm' (a := fun n : ℕ => 2 * (δ₁ n * B₂ + B₁ * δ₂ n + δ₁ n * δ₂ n)) ?_ hbd_lim
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  have hn : 0 < n := by omega
  rw [Real.norm_eq_abs]
  have hsnCov_expand : snCov (n := n) t (fun x => g.eval x) (fun x => h.eval x) =
      snExpect (n := n) (fun σ => snAddF (fun x => g.eval x) σ * snSemi t (snAddF (fun x => h.eval x)) σ) -
      snExpect (n := n) (snAddF (fun x => g.eval x)) *
        snExpect (n := n) (snSemi t (snAddF (fun x => h.eval x))) := by
    unfold snCov
    set fA := snAddF (n := n) (fun x => g.eval x)
    set fB := snAddF (n := n) (fun x => h.eval x)
    have hexp : (fun σ => (fA σ - snExpect fA) * (snSemi t fB σ - snExpect fB)) =
        fun σ => ((fA σ * snSemi t fB σ - snExpect fB * fA σ) - snExpect fA * snSemi t fB σ) +
          (snExpect fA * snExpect fB) * (1 : ℝ) := by
      funext σ; ring
    rw [hexp, pb_snExpect_add, pb_snExpect_sub, pb_snExpect_sub,
      pb_snExpect_const_mul, pb_snExpect_const_mul, pb_snExpect_const_mul, pb_snExpect_one]
    ring
  rw [hsnCov_expand]
  refine pb_snCov_perturb_bound hn ht
    (snAddF (fun x => g.eval x)) (snAddF (fun x => h.eval x)) (pb_evalSn E₁) (pb_evalSn E₂)
    hB₁_nn (by dsimp only [δ₁]; positivity) ?_ ?_ ?_ ?_
  · rw [← Real.sqrt_sq hB₁_nn]
    refine Real.sqrt_le_sqrt (pb_snExpect_le_const fun σ => ?_)
    rw [← sq_abs (pb_evalSn E₁ σ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (pb_evalSn_abs_le hn E₁ σ) 2
  · rw [← Real.sqrt_sq hB₂_nn]
    refine Real.sqrt_le_sqrt (pb_snExpect_le_const fun σ => ?_)
    rw [← sq_abs (pb_evalSn E₂ σ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (pb_evalSn_abs_le hn E₂ σ) 2
  · have heq : ∀ σ : Equiv.Perm (Fin n), (snAddF (fun x => g.eval x) σ - pb_evalSn E₁ σ) ^ 2 =
        ((1 / (n : ℝ)) * g.eval (1 / (n : ℝ))) ^ 2 *
          ((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ) ^ 2 := fun σ => by
      have hsub := pb_evalSn_polyLin_sub_snAddF g σ
      have hneg : snAddF (fun x => g.eval x) σ - pb_evalSn E₁ σ =
          -(((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ) *
            ((1 / (n : ℝ)) * g.eval (1 / (n : ℝ)))) := by
        dsimp only [E₁]; linarith
      rw [hneg]; ring
    simp_rw [heq]
    rw [pb_snExpect_const_mul, pb_snExpect_fixCount_sq hn2, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    dsimp only [δ₁]; linarith
  · have heq : ∀ σ : Equiv.Perm (Fin n), (snAddF (fun x => h.eval x) σ - pb_evalSn E₂ σ) ^ 2 =
        ((1 / (n : ℝ)) * h.eval (1 / (n : ℝ))) ^ 2 *
          ((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ) ^ 2 := fun σ => by
      have hsub := pb_evalSn_polyLin_sub_snAddF h σ
      have hneg : snAddF (fun x => h.eval x) σ - pb_evalSn E₂ σ =
          -(((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ) *
            ((1 / (n : ℝ)) * h.eval (1 / (n : ℝ)))) := by
        dsimp only [E₂]; linarith
      rw [hneg]; ring
    simp_rw [heq]
    rw [pb_snExpect_const_mul, pb_snExpect_fixCount_sq hn2, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    dsimp only [δ₂]; linarith

theorem sn_cov_eq_pd1_cov
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U) (hP : Measurable P)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (g h : Polynomial ℝ) (t : ℝ) (ht : 0 ≤ t) :
    let mean := fun (f : YSeq → ℝ) => ∫ θ, f (P θ) ∂ν
    let cov := fun (s : ℝ) (f₁ f₂ : YSeq → ℝ) =>
      mean (fun x => (f₁ x - mean f₁) * (semiH s f₂ x - mean f₂))
    Filter.Tendsto (fun n : ℕ => snCov (n := n) t (fun x => g.eval x) (fun x => h.eval x))
      Filter.atTop (nhds (cov t (addF (fun x => g.eval x)) (addF (fun x => h.eval x)))) := by
  intro mean cov
  let E₁ : pb_Lin := pb_polyLin g
  let E₂ : pb_Lin := pb_polyLin h
  let Eone : pb_Lin := [(1, [])]
  have hEone_Y : ∀ x, pb_evalY Eone x = 1 := fun x => by simp [Eone, pb_evalY, pb_mono_nil]
  have hEone_Sn : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)), pb_evalSn Eone σ = 1 := fun σ => by
    simp [Eone, pb_evalSn, pb_snMono_nil]
  have hae_simp := pb_ae_isSimplex ν U P hU hU01 hUcdf hPgem
  have hsemi_ae : ∀ᵐ θ ∂ν, semiH t (addF (fun x => h.eval x)) (P θ) = semiH t (pb_evalY E₂) (P θ) := by
    filter_upwards [hae_simp] with θ hθ
    unfold semiH
    congr 1
    refine tsum_congr fun j => ?_
    congr 1
    have hiter : ∀ (k : ℕ) (y : YSeq), pb_isSimplex y →
        (splitMergeK^[k] (addF (fun u => h.eval u))) y = (splitMergeK^[k] (pb_evalY E₂)) y := by
      intro k
      induction k with
      | zero => intro y hy; exact (pb_evalY_polyLin h hy).symm
      | succ k ih =>
        intro y hy
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact pb_splitMergeK_congr_simplex (fun z hz => ih z hz) hy
    exact hiter j (P θ) hθ
  have hmean1_eq : mean (addF (fun x => g.eval x)) = ∫ θ, pb_evalY E₁ (P θ) ∂ν := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae_simp] with θ hθ
    exact (pb_evalY_polyLin g hθ).symm
  have h12 := pb_snExpect_semi_tendsto ν U P hU hP hU01 hUcdf hPgem E₁ E₂ ht
  have h02 := pb_snExpect_semi_tendsto ν U P hU hP hU01 hUcdf hPgem Eone E₂ ht
  have h02_int : MeasureTheory.Integrable (fun θ => semiH t (pb_evalY E₂) (P θ)) ν := by
    simpa [hEone_Y] using h02.1
  have h1_int := pb_integrable_evalY ν U P hP hU01 hPgem E₁
  have hcov_eq : cov t (addF (fun x => g.eval x)) (addF (fun x => h.eval x)) =
      (∫ θ, pb_evalY E₁ (P θ) * semiH t (pb_evalY E₂) (P θ) ∂ν) -
      (∫ θ, pb_evalY E₁ (P θ) ∂ν) * (∫ θ, semiH t (pb_evalY E₂) (P θ) ∂ν) := by
    dsimp only [cov, mean]
    set μ₁ := ∫ θ, addF (fun x => g.eval x) (P θ) ∂ν
    set μ₂ := ∫ θ, addF (fun x => h.eval x) (P θ) ∂ν
    have hae_integrand : ∀ᵐ θ ∂ν,
        (addF (fun x => g.eval x) (P θ) - μ₁) * (semiH t (addF (fun x => h.eval x)) (P θ) - μ₂) =
        ((pb_evalY E₁ (P θ) * semiH t (pb_evalY E₂) (P θ) - μ₂ * pb_evalY E₁ (P θ)) -
          μ₁ * semiH t (pb_evalY E₂) (P θ)) + μ₁ * μ₂ := by
      filter_upwards [hae_simp, hsemi_ae] with θ hθ hs
      rw [← pb_evalY_polyLin g hθ, hs]
      ring
    rw [MeasureTheory.integral_congr_ae hae_integrand]
    have hi1 : MeasureTheory.Integrable (fun θ => pb_evalY E₁ (P θ) * semiH t (pb_evalY E₂) (P θ) - μ₂ * pb_evalY E₁ (P θ)) ν :=
      h12.1.sub (h1_int.const_mul μ₂)
    have hi2 : MeasureTheory.Integrable (fun θ =>
        (pb_evalY E₁ (P θ) * semiH t (pb_evalY E₂) (P θ) - μ₂ * pb_evalY E₁ (P θ)) -
          μ₁ * semiH t (pb_evalY E₂) (P θ)) ν :=
      hi1.sub (h02_int.const_mul μ₁)
    rw [MeasureTheory.integral_add hi2 (MeasureTheory.integrable_const _),
      MeasureTheory.integral_sub hi1 (h02_int.const_mul μ₁),
      MeasureTheory.integral_sub h12.1 (h1_int.const_mul μ₂),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const]
    have hμ₁ : μ₁ = ∫ θ, pb_evalY E₁ (P θ) ∂ν := hmean1_eq
    simp only [MeasureTheory.probReal_univ, one_smul]
    rw [hμ₁]
    ring
  let snCovFull : ℕ → ℝ := fun n =>
    snExpect (n := n) (fun σ => pb_evalSn E₁ σ * snSemi (n := n) t (pb_evalSn E₂) σ) -
    snExpect (n := n) (pb_evalSn E₁) *
      snExpect (n := n) (fun σ => snSemi (n := n) t (pb_evalSn E₂) σ)
  have hfull_lim : Filter.Tendsto snCovFull Filter.atTop
      (nhds (cov t (addF (fun x => g.eval x)) (addF (fun x => h.eval x)))) := by
    rw [hcov_eq]
    have h02_lim : Filter.Tendsto
        (fun n : ℕ => snExpect (n := n) (fun σ => snSemi (n := n) t (pb_evalSn E₂) σ))
        Filter.atTop (nhds (∫ θ, semiH t (pb_evalY E₂) (P θ) ∂ν)) := by
      simpa [hEone_Sn, hEone_Y] using h02.2
    have h1_lim := pb_snExpect_evalSn_tendsto ν U P hU hP hU01 hUcdf hPgem E₁
    exact h12.2.sub (h1_lim.mul h02_lim)
  have hdiff_lim : Filter.Tendsto
      (fun n : ℕ => snCov (n := n) t (fun x => g.eval x) (fun x => h.eval x) - snCovFull n)
      Filter.atTop (nhds 0) := pb_snCov_sub_full_tendsto g h ht
  have htot := hdiff_lim.add hfull_lim
  simp only [sub_add_cancel, zero_add] at htot
  exact htot

end
end TothAddCorrProof
