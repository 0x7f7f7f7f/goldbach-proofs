import Conjectures.EdgePublic.HcVertexMultiplicityAndDistributionLimit
import Conjectures.EdgePublic.HcWeightedShellTailsAndCutoffConvergence
import Conjectures.EdgePublic.HcMatrixFourierIntegrabilityAndFiniteRank.P5aGapVanishing

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Filter

namespace HcMatFourier

section BasicDiscAndHaar

variable {F : Type*} [NontriviallyNormedField F] [DecidableEq F] [IsUltrametricDist F]

omit [DecidableEq F] [IsUltrametricDist F] in
/-- Conjugation invariance of the adjoint discriminant `discD`. -/
lemma discD_conj {a : ℕ} (A : (Matrix (Fin a) (Fin a) F)ˣ) (X : Matrix (Fin a) (Fin a) F) :
    discD ((A : Matrix (Fin a) (Fin a) F) * X * (↑A⁻¹ : Matrix (Fin a) (Fin a) F)) = discD X := by
  let M := Matrix (Fin a) (Fin a) F
  let P : Matrix (Fin a × Fin a) (Fin a × Fin a) F :=
    fun i j => (A : M) i.1 j.1 * (↑A⁻¹ : M) j.2 i.2
  let Pinv : Matrix (Fin a × Fin a) (Fin a × Fin a) F :=
    fun i j => (↑A⁻¹ : M) i.1 j.1 * (A : M) j.2 i.2
  have hP_ad : ∀ Y : M, P.mulVec (fun p => Y p.1 p.2) = fun p => ((A : M) * Y * (↑A⁻¹ : M)) p.1 p.2 := by
    intro Y; ext ⟨i₁, i₂⟩
    change ∑ q' : Fin a × Fin a, ((A : M) i₁ q'.1 * (↑A⁻¹ : M) q'.2 i₂) * Y q'.1 q'.2 = _
    rw [Fintype.sum_prod_type, Matrix.mul_apply]
    conv_rhs => arg 2; ext r₂; rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
  have hPinv_ad : ∀ Y : M, Pinv.mulVec (fun p => Y p.1 p.2) = fun p => ((↑A⁻¹ : M) * Y * (A : M)) p.1 p.2 := by
    intro Y; ext ⟨i₁, i₂⟩
    change ∑ q' : Fin a × Fin a, ((↑A⁻¹ : M) i₁ q'.1 * (A : M) q'.2 i₂) * Y q'.1 q'.2 = _
    rw [Fintype.sum_prod_type, Matrix.mul_apply]
    conv_rhs => arg 2; ext r₂; rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
  have had_mulVec : ∀ (B Y : M), (adMat B).mulVec (fun p => Y p.1 p.2) = fun p => (B * Y - Y * B) p.1 p.2 := by
    intro B Y; ext ⟨i₁, i₂⟩
    change ∑ q' : Fin a × Fin a, (B i₁ q'.1 * (if q'.2 = i₂ then 1 else 0) -
      (if i₁ = q'.1 then 1 else 0) * B q'.2 i₂) * Y q'.1 q'.2 = (B * Y - Y * B) i₁ i₂
    rw [Fintype.sum_prod_type, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_eq_single i₂]
      · simp
      · intro r₂ _ hr₂; simp [hr₂]
      · intro h; exact absurd (Finset.mem_univ i₂) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Finset.sum_eq_single i₁]
      · simp [mul_comm]
      · intro r₁ _ hr₁; simp [Ne.symm hr₁]
      · intro h; exact absurd (Finset.mem_univ i₁) h
  have hPinvP : Pinv * P = 1 := by
    apply Matrix.ext_of_mulVec_single; intro v
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    let Y : M := fun i j => Pi.single (M := fun _ => F) v (1 : F) (i, j)
    have hv : Pi.single v (1 : F) = fun p => Y p.1 p.2 := rfl
    rw [hv, hP_ad, hPinv_ad]
    ext ⟨i₁, i₂⟩
    have h1 : (↑A⁻¹ : M) * ((A : M) * Y * (↑A⁻¹ : M)) * (A : M) = Y := by
      simp only [mul_assoc, Units.inv_mul, mul_one]
      rw [← mul_assoc (↑A⁻¹ : M) (A : M), Units.inv_mul, one_mul]
    rw [h1]
  have hconj : adMat ((A : M) * X * (↑A⁻¹ : M)) = P * adMat X * Pinv := by
    apply Matrix.ext_of_mulVec_single; intro v
    let Y : M := fun i j => Pi.single (M := fun _ => F) v (1 : F) (i, j)
    have hv : Pi.single v (1 : F) = fun p => Y p.1 p.2 := rfl
    rw [hv, had_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hPinv_ad, had_mulVec, hP_ad]
    ext ⟨i₁, i₂⟩
    have h1 : (A : M) * (X * ((↑A⁻¹ : M) * Y * (A : M)) - ((↑A⁻¹ : M) * Y * (A : M)) * X) * (↑A⁻¹ : M) =
        ((A : M) * X * (↑A⁻¹ : M)) * Y - Y * ((A : M) * X * (↑A⁻¹ : M)) := by
      rw [mul_sub, sub_mul]
      congr 1
      · simp only [mul_assoc, Units.mul_inv, mul_one]
      · simp only [mul_assoc]
        rw [← mul_assoc (A : M) (↑A⁻¹ : M), Units.mul_inv, one_mul]
    rw [h1]; simp only [mul_assoc]
  unfold discD
  rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPinvP, one_mul]

omit [DecidableEq F] in
/-- Entry bound preservation under conjugation by `unitO`. -/
lemma norm_conj_unitO_le {a : ℕ} (k : unitOSubgroup F a) {X : Matrix (Fin a) (Fin a) F} {R : ℝ}
    (hR : 0 ≤ R) (hX : ∀ i j, ‖X i j‖ ≤ R) :
    ∀ i j, ‖((↑(k : (Matrix (Fin a) (Fin a) F)ˣ)⁻¹ : Matrix (Fin a) (Fin a) F) * X *
      ((k : (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F)) i j‖ ≤ R := by
  intro i j
  have h1 : ∀ p r, ‖((↑(k : (Matrix (Fin a) (Fin a) F)ˣ)⁻¹ : Matrix (Fin a) (Fin a) F) * X) p r‖ ≤ R := by
    intro p r
    rw [Matrix.mul_apply]
    refine ultrametric_norm_sum_le Finset.univ _ hR fun l _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (k.property p l).2 (hX l r) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  rw [Matrix.mul_apply]
  refine ultrametric_norm_sum_le Finset.univ _ hR fun l _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (h1 i l) (k.property l j).1 (norm_nonneg _) hR).trans (by rw [mul_one])

omit [DecidableEq F] in
/-- Conjugation invariance of additive Haar measure `μ` on `M` under `unitOSubgroup F a`. -/
lemma mu_conj_unitO_eq_self [ProperSpace F] [SecondCountableTopology F]
    {a : ℕ} (μ : @Measure (Matrix (Fin a) (Fin a) F) (borel (Matrix (Fin a) (Fin a) F)))
    [hμ : @Measure.IsAddHaarMeasure (Matrix (Fin a) (Fin a) F) _ _ (borel (Matrix (Fin a) (Fin a) F)) μ]
    (k : unitOSubgroup F a) :
    let M := Matrix (Fin a) (Fin a) F
    @Measure.map M M (borel M) (borel M)
      (fun Z => (↑(k : Mˣ)⁻¹ : M) * Z * ((k : Mˣ) : M)) μ = μ := by
  classical
  let M := Matrix (Fin a) (Fin a) F
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : LocallyCompactSpace M := inferInstanceAs (LocallyCompactSpace (Fin a → Fin a → F))
  let eLin : M →ₗ[F] M :=
    { toFun := fun Z => (↑(k : Mˣ)⁻¹ : M) * Z * ((k : Mˣ) : M)
      map_add' := fun X Y => by noncomm_ring
      map_smul' := fun c X => by simp }
  let eLinInv : M →ₗ[F] M :=
    { toFun := fun Z => ((k : Mˣ) : M) * Z * (↑(k : Mˣ)⁻¹ : M)
      map_add' := fun X Y => by noncomm_ring
      map_smul' := fun c X => by simp }
  let e : M ≃L[F] M :=
    { toLinearMap := eLin
      invFun := eLinInv
      left_inv := fun Z => by
        change ((k : Mˣ) : M) * ((↑(k : Mˣ)⁻¹ : M) * Z * ((k : Mˣ) : M)) * (↑(k : Mˣ)⁻¹ : M) = Z
        simp only [mul_assoc, Units.mul_inv, mul_one]
        rw [← mul_assoc ((k : Mˣ) : M) (↑(k : Mˣ)⁻¹ : M), Units.mul_inv, one_mul]
      right_inv := fun Z => by
        change (↑(k : Mˣ)⁻¹ : M) * (((k : Mˣ) : M) * Z * (↑(k : Mˣ)⁻¹ : M)) * ((k : Mˣ) : M) = Z
        simp only [mul_assoc, Units.inv_mul, mul_one]
        rw [← mul_assoc (↑(k : Mˣ)⁻¹ : M) ((k : Mˣ) : M), Units.inv_mul, one_mul]
      continuous_toFun := eLin.continuous_of_finiteDimensional
      continuous_invFun := eLinInv.continuous_of_finiteDimensional }
  have : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (Fin a → Fin a → F))
  have hmap_haar : (Measure.map e μ).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hsmul := Measure.isAddLeftInvariant_eq_smul (Measure.map e μ) μ
  let U0 : Set M := ballM (2 : ℝ) 0
  have hU0_eq : U0 = {Z : M | ∀ i j, ‖Z i j‖ ≤ 1} := by
    ext Z
    change (∀ i j, ‖Z i j‖ ≤ (2 : ℝ) ^ ((0 : ℤ) : ℝ)) ↔ (∀ i j, ‖Z i j‖ ≤ 1)
    simp
  have hU0_open : IsOpen U0 := isOpen_ballM (by norm_num : (1 : ℝ) < 2) 0
  have hU0_comp : IsCompact U0 := isCompact_ballM (2 : ℝ) 0
  have hμU0_pos : 0 < μ U0 := hU0_open.measure_pos μ ⟨0, zero_mem_ballM (by norm_num) 0⟩
  have hμU0_ne_top : μ U0 ≠ ⊤ := hU0_comp.measure_lt_top.ne
  have he_pre : e ⁻¹' U0 = U0 := by
    ext Z
    simp only [Set.mem_preimage, hU0_eq, Set.mem_ofPred_eq]
    constructor
    · intro h
      have h' := norm_conj_unitO_le k⁻¹ zero_le_one h
      have hinv_k : ((k⁻¹ : unitOSubgroup F a) : Mˣ) = (k : Mˣ)⁻¹ := rfl
      intro i j
      have h1 : ‖(((k : Mˣ) : M) * ((↑(k : Mˣ)⁻¹ : M) * Z * ((k : Mˣ) : M)) * (↑(k : Mˣ)⁻¹ : M)) i j‖ ≤ 1 := by
        simpa [hinv_k, inv_inv, e, eLin] using h' i j
      have hcancel : ((k : Mˣ) : M) * ((↑(k : Mˣ)⁻¹ : M) * Z * ((k : Mˣ) : M)) * (↑(k : Mˣ)⁻¹ : M) = Z := by
        simp only [mul_assoc, Units.mul_inv, mul_one]
        rw [← mul_assoc ((k : Mˣ) : M) (↑(k : Mˣ)⁻¹ : M), Units.mul_inv, one_mul]
      rwa [hcancel] at h1
    · intro h
      exact norm_conj_unitO_le k zero_le_one h
  have hU0_m := congrArg (fun m : Measure M => m U0) hsmul
  rw [Measure.map_apply e.continuous.measurable hU0_open.measurableSet, he_pre, smul_apply, ENNReal.smul_def] at hU0_m
  have hsf : (Measure.addHaarScalarFactor (Measure.map e μ) μ : ℝ≥0∞) = 1 := by
    by_contra hne
    have h1 : (1 : ℝ≥0∞) * μ U0 = Measure.addHaarScalarFactor (Measure.map e μ) μ * μ U0 := by
      rwa [one_mul]
    exact hne ((ENNReal.mul_left_inj hμU0_pos.ne' hμU0_ne_top).mp h1).symm
  have hsf1 : Measure.addHaarScalarFactor (Measure.map e μ) μ = 1 := by exact_mod_cast hsf
  change Measure.map e μ = μ
  rw [hsmul, hsf1, one_smul]

omit [DecidableEq F] in
/-- Open compact congruence subgroup `I₁ = {g ∈ Mˣ | ∀ i j, ‖(g - 1) i j‖ ≤ q⁻¹}`, together with
`O_open`, `LocallyCompactSpace Mˣ`, and a normalized Haar measure `ξ` on `Mˣ`. -/
lemma exists_congr_open_subgroups_and_haar [ProperSpace F] [SecondCountableTopology F]
    {a : ℕ} {q : ℝ} (hq : 1 < q) :
    let M := Matrix (Fin a) (Fin a) F
    ∃ (O_open I₁ : OpenSubgroup Mˣ) (_ : LocallyCompactSpace Mˣ)
      (ξ : @Measure Mˣ (borel Mˣ)),
      @Measure.IsHaarMeasure Mˣ _ _ (borel Mˣ) ξ ∧
      (∀ g : Mˣ, g ∈ O_open ↔ unitO g) ∧
      (∀ g : Mˣ, g ∈ I₁ ↔ ∀ i j, ‖((g : M) - 1) i j‖ ≤ q ^ (-(1 : ℝ))) ∧
      IsCompact (O_open : Set Mˣ) ∧ IsCompact (I₁ : Set Mˣ) ∧
      I₁ ≤ O_open ∧ ξ (I₁ : Set Mˣ) = 1 ∧ 0 < ξ (O_open : Set Mˣ) ∧ ξ (O_open : Set Mˣ) < ⊤ := by
  classical
  let M := Matrix (Fin a) (Fin a) F
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqi_pos : 0 < q⁻¹ := inv_pos.mpr hq0
  have hqi_lt1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hqi_eq : q ^ (-(1 : ℝ)) = q⁻¹ := by rw [Real.rpow_neg_one]
  -- Congruence subgroup `I₁` via ultrametric Neumann series for `g⁻¹`!
  have hI1_inv : ∀ g : Mˣ, (∀ i j, ‖((g : M) - 1) i j‖ ≤ q⁻¹) →
      ∀ i j, ‖((↑g⁻¹ : M) - 1) i j‖ ≤ q⁻¹ := by
    intro g hg
    let E : M := (g : M) - 1
    have hE : ∀ i j, ‖E i j‖ ≤ q⁻¹ := hg
    have hpow : ∀ k : ℕ, 1 ≤ k → ∀ i j, ‖((-E) ^ k) i j‖ ≤ (q⁻¹) ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; intro i j; rw [pow_one, Matrix.neg_apply, norm_neg, pow_one]; exact hE i j
        · intro i j
          rw [pow_succ, Matrix.mul_apply, pow_succ]
          refine ultrametric_norm_sum_le Finset.univ _ (by positivity) fun l _ => ?_
          rw [norm_mul, Matrix.neg_apply, norm_neg]
          exact mul_le_mul (ih (by omega) i l) (hE l j) (norm_nonneg _) (by positivity)
    have htele : ∀ N : ℕ, (1 + E) * (∑ k ∈ Finset.range N, (-E) ^ k) = 1 - (-E) ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have h1 : (1 + E) * (-E) ^ m = (-E) ^ m - (-E) ^ (m + 1) := by
          rw [add_mul, one_mul, pow_succ']; noncomm_ring
        rw [h1]; abel
    let M_inv : ℝ := 1 + ∑ p : Fin a, ∑ r : Fin a, ‖(↑g⁻¹ : M) p r‖
    have hMinv_pos : 0 < M_inv := by
      dsimp only [M_inv]
      linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) =>
        Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => norm_nonneg ((↑g⁻¹ : M) p r)]
    have hMinv_le : ∀ p r : Fin a, ‖(↑g⁻¹ : M) p r‖ ≤ M_inv := fun p r => by
      have h1 : ‖(↑g⁻¹ : M) p r‖ ≤ ∑ l : Fin a, ‖(↑g⁻¹ : M) p l‖ :=
        Finset.single_le_sum (fun l _ => norm_nonneg _) (Finset.mem_univ r)
      have h2 : (∑ l : Fin a, ‖(↑g⁻¹ : M) p l‖) ≤ ∑ u : Fin a, ∑ l : Fin a, ‖(↑g⁻¹ : M) u l‖ :=
        Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ p)
      dsimp only [M_inv]; linarith
    obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (M_inv * q) hq
    let N : ℕ := N₀ + 1
    have hN1 : 1 ≤ N := by omega
    have hrem_le : M_inv * (q⁻¹) ^ N ≤ q⁻¹ := by
      have h1 : M_inv * q < q ^ N := hN₀.trans (pow_lt_pow_right₀ hq (Nat.lt_succ_self N₀))
      have h2 : M_inv * q * (q⁻¹) ^ N < q ^ N * (q⁻¹) ^ N :=
        mul_lt_mul_of_pos_right h1 (pow_pos hqi_pos N)
      rw [← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow] at h2
      have h3 : M_inv * (q⁻¹) ^ N * q < 1 := by linarith
      have h4 : M_inv * (q⁻¹) ^ N ≤ 1 / q := (le_div_iff₀ hq0).mpr h3.le
      rwa [one_div] at h4
    have hg_eq : (g : M) = 1 + E := by dsimp only [E]; abel
    have hsum_eq : ∑ k ∈ Finset.range N, (-E) ^ k = (↑g⁻¹ : M) - (↑g⁻¹ : M) * (-E) ^ N := by
      have h1 := congrArg (fun X => (↑g⁻¹ : M) * X) (htele N)
      rw [← mul_assoc, ← hg_eq, Units.inv_mul, one_mul, mul_sub, mul_one] at h1
      exact h1
    have hsplit : ∑ k ∈ Finset.range N, (-E) ^ k = 1 + ∑ k ∈ Finset.Ico 1 N, (-E) ^ k := by
      have hr : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr, Finset.sum_insert (by simp), pow_zero]
    have hdiff : (↑g⁻¹ : M) - 1 = (∑ k ∈ Finset.Ico 1 N, (-E) ^ k) + (↑g⁻¹ : M) * (-E) ^ N := by
      rw [hsplit] at hsum_eq
      calc (↑g⁻¹ : M) - 1 = ((↑g⁻¹ : M) - (↑g⁻¹ : M) * (-E) ^ N - 1) + (↑g⁻¹ : M) * (-E) ^ N := by abel
        _ = (1 + ∑ k ∈ Finset.Ico 1 N, (-E) ^ k - 1) + (↑g⁻¹ : M) * (-E) ^ N := by rw [← hsum_eq]
        _ = (∑ k ∈ Finset.Ico 1 N, (-E) ^ k) + (↑g⁻¹ : M) * (-E) ^ N := by abel
    intro i j
    rw [hdiff, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [Matrix.sum_apply]
      refine ultrametric_norm_sum_le (Finset.Ico 1 N) _ hqi_pos.le fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      exact (hpow k hk1 i j).trans ((pow_le_pow_of_le_one hqi_pos.le hqi_lt1.le hk1).trans (by rw [pow_one]))
    · rw [Matrix.mul_apply]
      refine ultrametric_norm_sum_le Finset.univ _ hqi_pos.le fun l _ => ?_
      rw [norm_mul]
      exact (mul_le_mul (hMinv_le i l) (hpow N hN1 l j) (norm_nonneg _) hMinv_pos.le).trans hrem_le
  have hI1_sub_unitO : ∀ g : Mˣ, (∀ i j, ‖((g : M) - 1) i j‖ ≤ q⁻¹) → unitO g := by
    intro g hg
    have hg_inv := hI1_inv g hg
    intro i j
    constructor
    · have h1 : (g : M) i j = ((g : M) - 1) i j + (1 : M) i j := by rw [Matrix.sub_apply, sub_add_cancel]
      rw [h1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hg i j).trans hqi_lt1.le) ?_)
      rw [Matrix.one_apply]; split_ifs <;> simp
    · have h1 : (↑g⁻¹ : M) i j = ((↑g⁻¹ : M) - 1) i j + (1 : M) i j := by rw [Matrix.sub_apply, sub_add_cancel]
      rw [h1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hg_inv i j).trans hqi_lt1.le) ?_)
      rw [Matrix.one_apply]; split_ifs <;> simp
  let I₁_sub : Subgroup Mˣ :=
    { carrier := {g : Mˣ | ∀ i j, ‖((g : M) - 1) i j‖ ≤ q ^ (-(1 : ℝ))}
      one_mem' := fun _ _ => by
        change ‖((1 : M) - 1) _ _‖ ≤ q ^ (-(1 : ℝ))
        rw [sub_self, Matrix.zero_apply, norm_zero]
        exact Real.rpow_nonneg hq0.le _
      mul_mem' := fun {g₁ g₂} h1 h2 i j => by
        rw [hqi_eq] at h1 h2 ⊢
        have hmul : ((g₁ * g₂ : Mˣ) : M) - 1 = ((g₁ : M) - 1) * ((g₂ : M) - 1) + ((g₁ : M) - 1) + ((g₂ : M) - 1) := by
          simp only [Units.val_mul]; noncomm_ring
        rw [hmul, Matrix.add_apply, Matrix.add_apply]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (h2 i j))
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (h1 i j))
        rw [Matrix.mul_apply]
        refine ultrametric_norm_sum_le Finset.univ _ hqi_pos.le fun l _ => ?_
        rw [norm_mul]
        exact (mul_le_mul (h1 i l) ((h2 l j).trans hqi_lt1.le) (norm_nonneg _) hqi_pos.le).trans (by rw [mul_one])
      inv_mem' := fun {g} hg => by rw [hqi_eq] at hg ⊢; exact hI1_inv g hg }
  have hI1_open : IsOpen (I₁_sub : Set Mˣ) := by
    have heq : (I₁_sub : Set Mˣ) = ⋂ p : Fin a × Fin a,
        {g : Mˣ | ‖((g : M) - 1) p.1 p.2‖ ≤ q ^ (-(1 : ℝ))} := by
      ext g; simp [I₁_sub]
    rw [heq]
    refine isOpen_iInter_of_finite fun p => ?_
    have hsub : Continuous (fun g : Mˣ => (g : M) - 1) := Units.continuous_val.sub continuous_const
    have hcont : Continuous (fun g : Mˣ => ((g : M) - 1) p.1 p.2) :=
      (continuous_apply p.2).comp ((continuous_apply p.1).comp hsub)
    convert (IsUltrametricDist.isOpen_closedBall (0 : F) (Real.rpow_pos_of_pos hq0 (-(1 : ℝ))).ne').preimage hcont using 1
    ext g; simp [Metric.mem_closedBall, dist_zero_right]
  have hI1_closed : IsClosed (I₁_sub : Set Mˣ) := by
    have heq : (I₁_sub : Set Mˣ) = ⋂ p : Fin a × Fin a,
        {g : Mˣ | ‖((g : M) - 1) p.1 p.2‖ ≤ q ^ (-(1 : ℝ))} := by
      ext g; simp [I₁_sub]
    rw [heq]
    refine isClosed_iInter fun p => ?_
    have hsub : Continuous (fun g : Mˣ => (g : M) - 1) := Units.continuous_val.sub continuous_const
    have hcont : Continuous (fun g : Mˣ => ‖((g : M) - 1) p.1 p.2‖) :=
      ((continuous_apply p.2).comp ((continuous_apply p.1).comp hsub)).norm
    exact isClosed_le hcont continuous_const
  let I₁ : OpenSubgroup Mˣ := ⟨I₁_sub, hI1_open⟩
  have hI1_le_O : (I₁ : Set Mˣ) ⊆ (unitOSubgroup F a : Set Mˣ) := fun g hg =>
    hI1_sub_unitO g fun i j => by have := hg i j; rwa [hqi_eq] at this
  have hO_comp : IsCompact (unitOSubgroup F a : Set Mˣ) := isCompact_unitOSubgroup
  have hI1_comp : IsCompact (I₁ : Set Mˣ) := hO_comp.of_isClosed_subset hI1_closed hI1_le_O
  have hO_open : IsOpen (unitOSubgroup F a : Set Mˣ) := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hsub : (fun x : Mˣ => g * x) '' (I₁ : Set Mˣ) ⊆ (unitOSubgroup F a : Set Mˣ) := by
      rintro _ ⟨x, hx, rfl⟩
      exact (unitOSubgroup F a).mul_mem hg (hI1_le_O hx)
    have hopen_tr : IsOpen ((fun x : Mˣ => g * x) '' (I₁ : Set Mˣ)) :=
      (Homeomorph.mulLeft g).isOpenMap _ hI1_open
    exact Filter.mem_of_superset (hopen_tr.mem_nhds ⟨1, I₁.one_mem, mul_one g⟩) hsub
  let O_open : OpenSubgroup Mˣ := ⟨unitOSubgroup F a, hO_open⟩
  have hWLC : WeaklyLocallyCompactSpace Mˣ :=
    ⟨fun g => ⟨(fun x : Mˣ => g * x) '' (I₁ : Set Mˣ),
      hI1_comp.image (continuous_const.mul continuous_id),
      ((Homeomorph.mulLeft g).isOpenMap _ hI1_open).mem_nhds ⟨1, I₁.one_mem, mul_one g⟩⟩⟩
  have hLC : LocallyCompactSpace Mˣ := WeaklyLocallyCompactSpace.locallyCompactSpace
  let : MeasurableSpace Mˣ := borel Mˣ
  have : BorelSpace Mˣ := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts Mˣ :=
    ⟨⟨(I₁ : Set Mˣ), hI1_comp⟩, by
      change (interior (I₁ : Set Mˣ)).Nonempty
      rw [I₁.isOpen.interior_eq]; exact ⟨1, I₁.one_mem⟩⟩
  let ξ : Measure Mˣ := Measure.haarMeasure K₀
  have hξ_haar : ξ.IsHaarMeasure := inferInstance
  have hξ_I1 : ξ (I₁ : Set Mˣ) = 1 := Measure.haarMeasure_self (K₀ := K₀)
  have hξ_O_pos : 0 < ξ (O_open : Set Mˣ) := hO_open.measure_pos ξ ⟨1, O_open.one_mem⟩
  have hξ_O_lt : ξ (O_open : Set Mˣ) < ⊤ := hO_comp.measure_lt_top
  exact ⟨O_open, I₁, hLC, ξ, hξ_haar, fun _ => Iff.rfl, fun _ => Iff.rfl,
    hO_comp, hI1_comp, hI1_le_O, hξ_I1, hξ_O_pos, hξ_O_lt⟩

/-- Global nullity of `{X : M | discD X = 0}` under additive Haar measure `μ`. -/
lemma mu_discD_eq_zero [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {a : ℕ} {π : F} {q : ℝ} (ν₀ : Measure F) [ν₀.IsAddHaarMeasure]
    (ha : 1 < a) (hq : 1 < q) (hπq : ‖π‖ = q⁻¹)
    (hscale : ∀ b : F, b ≠ 0 → ∀ S : Set F, MeasurableSet S →
      ν₀ ((fun x => b * x) '' S) = ENNReal.ofReal ‖b‖ * ν₀ S)
    (hunit : ν₀ {x : F | ‖x‖ ≤ 1} = 1)
    (μ : @Measure (Matrix (Fin a) (Fin a) F) (borel (Matrix (Fin a) (Fin a) F)))
    [hμ : @Measure.IsAddHaarMeasure (Matrix (Fin a) (Fin a) F) _ _ (borel (Matrix (Fin a) (Fin a) F)) μ]
    (hμ1 : μ {Z : Matrix (Fin a) (Fin a) F | ∀ i j, ‖Z i j‖ ≤ 1} = 1) :
    μ {X : Matrix (Fin a) (Fin a) F | discD X = 0} = 0 := by
  classical
  let M := Matrix (Fin a) (Fin a) F
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace Mˣ := borel Mˣ
  have : BorelSpace Mˣ := ⟨rfl⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hd_pos : 0 < a * (a - 1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨_, I₁, hLC, ξ, hξ_haar, _, hI1_mem, _, _, _, hξ_I1, _, _⟩ :=
    exists_congr_open_subgroups_and_haar (F := F) (a := a) hq
  have hcov : {X : M | discD X = 0} ⊆ ⋃ N : ℕ, (ballM q (N : ℤ) ∩ {X : M | discD X = 0}) := by
    intro X hX
    let R : ℝ := ∑ i : Fin a, ∑ j : Fin a, ‖X i j‖
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R hq
    refine Set.mem_iUnion.mpr ⟨N, ⟨fun i j => ?_, hX⟩⟩
    have h1 : ‖X i j‖ ≤ ∑ l : Fin a, ‖X i l‖ :=
      Finset.single_le_sum (fun l _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ l : Fin a, ‖X i l‖) ≤ R :=
      Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ i)
    rw [Real.rpow_intCast, zpow_natCast]
    exact h1.trans (h2.trans hN.le)
  refine measure_mono_null hcov (measure_iUnion_null fun N => ?_)
  obtain ⟨C, hC0, hC⟩ := clause2_box_volume_and_sublevel ν₀ ha hq hπq hscale hunit μ ξ hμ1
    N 1 I₁.toSubgroup zero_lt_one hI1_mem
  have hspec := hC (fun _ => 0)
  have hdiag0 : (Matrix.diagonal (fun _ : Fin a => π ^ (0 : ℤ))) = (1 : M) := by
    ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]; simp
  have hinv1 : (1 : M)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one (1 : M))
  have hbox_eq : {Z : M | ∀ i j, ‖Z i j‖ ≤ q ^ (N : ℝ) ∧
      ‖((Matrix.diagonal (fun _ : Fin a => π ^ (0 : ℤ)))⁻¹ * Z *
        Matrix.diagonal (fun _ : Fin a => π ^ (0 : ℤ))) i j‖ ≤ q ^ (N : ℝ)} = ballM q (N : ℤ) := by
    ext Z
    rw [hdiag0, hinv1]
    change (∀ i j, ‖Z i j‖ ≤ q ^ (N : ℝ) ∧ ‖(1 * Z * 1) i j‖ ≤ q ^ (N : ℝ)) ↔
      (∀ i j, ‖Z i j‖ ≤ q ^ ((N : ℤ) : ℝ))
    simp
  have hJ_eq : {g : Mˣ | g ∈ I₁.toSubgroup ∧ ∀ i j,
      ‖((Matrix.diagonal (fun _ : Fin a => π ^ (0 : ℤ)))⁻¹ * ((g : M) - 1) *
        Matrix.diagonal (fun _ : Fin a => π ^ (0 : ℤ))) i j‖ ≤ q ^ (-((1 : ℕ) : ℝ))} = (I₁ : Set Mˣ) := by
    ext g
    rw [hdiag0, hinv1]
    change (g ∈ I₁.toSubgroup ∧ ∀ i j, ‖(1 * ((g : M) - 1) * 1) i j‖ ≤ q ^ (-((1 : ℕ) : ℝ))) ↔ g ∈ I₁
    simp only [one_mul, mul_one, Nat.cast_one, OpenSubgroup.mem_toSubgroup, hI1_mem, and_self]
  have hbound : ∀ n : ℕ, μ (ballM q (N : ℤ) ∩ {X : M | discD X = 0}) ≤
      ENNReal.ofReal (C * q ^ (-(n : ℝ) / ((a * (a - 1) : ℕ) : ℝ))) := fun n => by
    have hsub : ballM q (N : ℤ) ∩ {X : M | discD X = 0} ⊆
        ballM q (N : ℤ) ∩ {Z : M | ‖discD Z‖ ≤ q ^ (-(n : ℝ))} := by
      rintro Z ⟨hZb, hZ0⟩
      refine ⟨hZb, ?_⟩
      change ‖discD Z‖ ≤ q ^ (-(n : ℝ))
      rw [hZ0, norm_zero]
      exact Real.rpow_nonneg hq0.le _
    have hsp := hspec.2.2 n
    rw [hbox_eq, hJ_eq] at hsp
    calc μ (ballM q (N : ℤ) ∩ {X : M | discD X = 0})
        ≤ μ (ballM q (N : ℤ) ∩ {Z : M | ‖discD Z‖ ≤ q ^ (-(n : ℝ))}) := measure_mono hsub
      _ ≤ ENNReal.ofReal (C * q ^ (-(n : ℝ) / ((a * (a - 1) : ℕ) : ℝ))) * ξ (I₁ : Set Mˣ) := hsp
      _ = ENNReal.ofReal (C * q ^ (-(n : ℝ) / ((a * (a - 1) : ℕ) : ℝ))) := by rw [hξ_I1, mul_one]
  refine le_antisymm ?_ bot_le
  have hbase : 0 ≤ q ^ (-(1 / ((a * (a - 1) : ℕ) : ℝ))) ∧ q ^ (-(1 / ((a * (a - 1) : ℕ) : ℝ))) < 1 := by
    refine ⟨Real.rpow_nonneg hq0.le _, Real.rpow_lt_one_of_one_lt_of_neg hq ?_⟩
    have : (0 : ℝ) < ((a * (a - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hd_pos
    exact neg_lt_zero.mpr (one_div_pos.mpr this)
  have htend_r : Tendsto (fun n : ℕ => C * (q ^ (-(1 / ((a * (a - 1) : ℕ) : ℝ)))) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hbase.1 hbase.2).const_mul C
  have htend_eq : (fun n : ℕ => C * (q ^ (-(1 / ((a * (a - 1) : ℕ) : ℝ)))) ^ n) =
      fun n : ℕ => C * q ^ (-(n : ℝ) / ((a * (a - 1) : ℕ) : ℝ)) := funext fun n => by
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    congr 1; ring
  rw [htend_eq] at htend_r
  exact ge_of_tendsto (by simpa using ENNReal.tendsto_ofReal htend_r) (Eventually.of_forall hbound)

end BasicDiscAndHaar

section ValuationDiscD

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

/-- `WithTop ℤ`-valued valuation of `discD X`: `⊤` if `discD X = 0`, else the unique `k : ℤ`
with `‖discD X‖ = q ^ (-k)`. -/
noncomputable def valD {a : ℕ} (π : F) (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    (X : Matrix (Fin a) (Fin a) F) : WithTop ℤ := by
  classical
  exact if h : discD X = 0 then ⊤ else ((Classical.choose (hval (discD X) h) : ℤ) : WithTop ℤ)

omit [IsUltrametricDist F] in
lemma valD_eq_top_iff {a : ℕ} {π : F} (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    (X : Matrix (Fin a) (Fin a) F) :
    valD π hval X = ⊤ ↔ discD X = 0 := by
  unfold valD
  by_cases h : discD X = 0
  · simp [h]
  · simp [h, WithTop.coe_ne_top]

omit [IsUltrametricDist F] in
lemma norm_discD_eq_q_zpow {a : ℕ} {π : F} {q : ℝ} (hq : 1 < q) (hπq : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    {X : Matrix (Fin a) (Fin a) F} (hX : discD X ≠ 0) :
    ∃ k : ℤ, valD π hval X = (k : WithTop ℤ) ∧ ‖discD X‖ = q ^ (-(k : ℝ)) := by
  set k : ℤ := Classical.choose (hval (discD X) hX)
  have hk_norm : ‖discD X‖ = ‖π‖ ^ k := Classical.choose_spec (hval (discD X) hX)
  refine ⟨k, by simp [valD, hX, k], ?_⟩
  rw [hk_norm, hπq, inv_zpow, ← zpow_neg, Real.rpow_neg (zero_lt_one.trans hq).le, Real.rpow_intCast, zpow_neg]

omit [IsUltrametricDist F] in
lemma valD_le_coe_iff {a : ℕ} {π : F} {q : ℝ} (hq : 1 < q) (hπq : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    (X : Matrix (Fin a) (Fin a) F) (m : ℤ) :
    valD π hval X ≤ (m : WithTop ℤ) ↔ q ^ (-(m : ℝ)) ≤ ‖discD X‖ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  by_cases hX : discD X = 0
  · rw [(valD_eq_top_iff hval X).mpr hX, hX, norm_zero]
    simp only [top_le_iff, WithTop.coe_ne_top, false_iff, not_le]
    exact Real.rpow_pos_of_pos hq0 _
  · obtain ⟨k, hk_eq, hk_norm⟩ := norm_discD_eq_q_zpow hq hπq hval hX
    rw [hk_eq, hk_norm, WithTop.coe_le_coe, Real.rpow_le_rpow_left_iff hq]
    constructor <;> intro h
    · have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
      linarith
    · have : (k : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this

omit [IsUltrametricDist F] in
lemma coe_le_valD_iff {a : ℕ} {π : F} {q : ℝ} (hq : 1 < q) (hπq : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    (X : Matrix (Fin a) (Fin a) F) (m : ℤ) :
    (m : WithTop ℤ) ≤ valD π hval X ↔ ‖discD X‖ ≤ q ^ (-(m : ℝ)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  by_cases hX : discD X = 0
  · rw [(valD_eq_top_iff hval X).mpr hX, hX, norm_zero]
    simp only [le_top, true_iff]
    exact Real.rpow_nonneg hq0.le _
  · obtain ⟨k, hk_eq, hk_norm⟩ := norm_discD_eq_q_zpow hq hπq hval hX
    rw [hk_eq, hk_norm, WithTop.coe_le_coe, Real.rpow_le_rpow_left_iff hq]
    constructor <;> intro h
    · have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
      linarith
    · have : (m : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this

omit [IsUltrametricDist F] in
lemma valD_eq_coe_iff {a : ℕ} {π : F} {q : ℝ} (hq : 1 < q) (hπq : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    (X : Matrix (Fin a) (Fin a) F) (m : ℤ) :
    valD π hval X = (m : WithTop ℤ) ↔ ‖discD X‖ = q ^ (-(m : ℝ)) := by
  rw [le_antisymm_iff, valD_le_coe_iff hq hπq hval, coe_le_valD_iff hq hπq hval]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h2 h1
  · intro h; rw [h]; exact ⟨le_rfl, le_rfl⟩

omit [IsUltrametricDist F] in
lemma measurableSet_valD_le {a : ℕ} {π : F} {q : ℝ} (hq : 1 < q) (hπq : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k) (m : ℤ) :
    @MeasurableSet (Matrix (Fin a) (Fin a) F) (borel (Matrix (Fin a) (Fin a) F))
      {X | valD π hval X ≤ (m : WithTop ℤ)} := by
  let : MeasurableSpace (Matrix (Fin a) (Fin a) F) := borel (Matrix (Fin a) (Fin a) F)
  have : BorelSpace (Matrix (Fin a) (Fin a) F) := ⟨rfl⟩
  have heq : {X : Matrix (Fin a) (Fin a) F | valD π hval X ≤ (m : WithTop ℤ)} =
      {X | q ^ (-(m : ℝ)) ≤ ‖discD X‖} := by
    ext X; exact valD_le_coe_iff hq hπq hval X m
  rw [heq]
  exact (isClosed_le continuous_const continuous_discD.norm).measurableSet

omit [IsUltrametricDist F] in
lemma weight_valD_eq_rpow {a : ℕ} {π : F} {q : ℝ} (hq : 1 < q) (hπq : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    (ε : ℝ) {X : Matrix (Fin a) (Fin a) F} (hX : discD X ≠ 0) :
    q ^ (ε * (((valD π hval X).untopD (0 : ℤ) : ℤ) : ℝ)) = ‖discD X‖ ^ (-ε) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨k, hk_eq, hk_norm⟩ := norm_discD_eq_q_zpow hq hπq hval hX
  rw [hk_eq, WithTop.untopD_coe, hk_norm, ← Real.rpow_mul hq0.le]
  congr 1; ring

end ValuationDiscD

section P5bMaster

variable {F : Type*} [NontriviallyNormedField F] [DecidableEq F] [IsUltrametricDist F]
  [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

/-- Reconstruct a dominant weight `lam : Fin a → ℤ` (with `lam (a - 1) = 0`) from its consecutive gaps. -/
def lamOfGaps {a : ℕ} (ns : Fin (a - 1) → ℕ) : Fin a → ℤ :=
  fun i => ∑ k ∈ Finset.univ.filter (fun k : Fin (a - 1) => i.val ≤ k.val), (ns k : ℤ)

/-- Extract the consecutive gaps of a dominant weight `lam : Fin a → ℤ`. -/
def gapsOfLam {a : ℕ} (lam : Fin a → ℤ) : Fin (a - 1) → ℕ :=
  fun k => (lam ⟨k.val, by omega⟩ - lam ⟨k.val + 1, by omega⟩).toNat

lemma lamOfGaps_gapsOfLam {a : ℕ} (ha : 1 < a) (lam : Fin a → ℤ)
    (hanti : Antitone lam) (hlast : lam ⟨a - 1, by omega⟩ = 0) :
    lamOfGaps (gapsOfLam lam) = lam := by
  ext i
  dsimp only [lamOfGaps, gapsOfLam]
  have hdesc : ∀ t : ℕ, t ≤ a - 1 →
      ∑ k ∈ Finset.univ.filter (fun k : Fin (a - 1) => a - 1 - t ≤ k.val),
        ((lam ⟨k.val, by omega⟩ - lam ⟨k.val + 1, by omega⟩).toNat : ℤ) =
      lam ⟨a - 1 - t, by omega⟩ - lam ⟨a - 1, by omega⟩ := by
    intro t
    induction t with
    | zero =>
      intro _
      have hemp : Finset.univ.filter (fun k : Fin (a - 1) => a - 1 - 0 ≤ k.val) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
      have h0 : (⟨a - 1 - 0, by omega⟩ : Fin a) = ⟨a - 1, by omega⟩ := Fin.ext (Nat.sub_zero _)
      rw [hemp, Finset.sum_empty, h0, sub_self]
    | succ t ih =>
      intro ht
      have hfilt : Finset.univ.filter (fun k : Fin (a - 1) => a - 1 - (t + 1) ≤ k.val) =
          insert ⟨a - 1 - (t + 1), by omega⟩ (Finset.univ.filter (fun k : Fin (a - 1) => a - 1 - t ≤ k.val)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega), ih (by omega)]
      have hnn : 0 ≤ lam ⟨a - 1 - (t + 1), by omega⟩ - lam ⟨a - 1 - (t + 1) + 1, by omega⟩ :=
        sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (Nat.le_succ _)))
      rw [Int.toNat_of_nonneg hnn]
      have hmk : (⟨a - 1 - (t + 1) + 1, by omega⟩ : Fin a) = ⟨a - 1 - t, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hmk]; ring
  have hspec := hdesc (a - 1 - i.val) (Nat.sub_le _ _)
  have heq : a - 1 - (a - 1 - i.val) = i.val := by omega
  have hmk : (⟨a - 1 - (a - 1 - i.val), by omega⟩ : Fin a) = i := Fin.ext heq
  have hfilt_eq : Finset.univ.filter (fun k : Fin (a - 1) => a - 1 - (a - 1 - i.val) ≤ k.val) =
      Finset.univ.filter (fun k : Fin (a - 1) => i.val ≤ k.val) := by
    congr 1; ext k; rw [heq]
  rw [hfilt_eq, hmk, hlast, sub_zero] at hspec
  exact hspec

/-- Universal `ρ` exponent for weighted tail decay (independent of `W`!). -/
def tailDecayRho (a c : ℕ) : ℝ :=
  (1 / ((a * (a - 1) : ℕ) : ℝ) - (1 + universalSigma a) * universalEps a) / (2 * (c : ℝ))

lemma tailDecayRho_pos {a c : ℕ} (ha : 1 < a) (hc : 0 < c) : 0 < tailDecayRho a c := by
  have hspec := universal_eps_sigma_spec ha
  have hnum : 0 < 1 / ((a * (a - 1) : ℕ) : ℝ) - (1 + universalSigma a) * universalEps a :=
    sub_pos.mpr hspec.2.2
  have hden : 0 < 2 * (c : ℝ) := by positivity
  exact div_pos hnum hden

private lemma integrable_finset_sum_c {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
    have h1 : (fun x => ∑ i ∈ insert u s, f i x) = fun x => f u x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert hu
    rw [h1]
    exact (hf u (Finset.mem_insert_self u s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_c {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
    have hf_u : Integrable (f u) μ := hf u (Finset.mem_insert_self u s)
    have hf_s : ∀ j ∈ s, Integrable (f j) μ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : Integrable (fun x => ∑ j ∈ s, f j x) μ := integrable_finset_sum_c μ s f hf_s
    have h1 : (fun x => ∑ j ∈ insert u s, f j x) = fun x => f u x + ∑ j ∈ s, f j x :=
      funext fun x => Finset.sum_insert hu
    rw [h1, integral_add hf_u hsum_int, ih hf_s, Finset.sum_insert hu]

omit [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F] in
/-- Combine the two weighted `HcWeightedShellTailsAndCutoffConvergence` outputs (`δ = 0` and `δ = ε`)
into Clauses 8b, 8c, 8d (uniform in `τ`), and 8e! -/
private lemma p5b_combine_two_weights {a : ℕ} {π : F} {q : ℝ}
    (ha : 1 < a) (hq : 1 < q) (hπq : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    (μ : @Measure (Matrix (Fin a) (Fin a) F) (borel (Matrix (Fin a) (Fin a) F)))
    (C : Set (Matrix (Fin a) (Fin a) F)) (hC_meas : @MeasurableSet _ (borel (Matrix (Fin a) (Fin a) F)) C)
    (c : ℕ) (hc_pos : 0 < c)
    (family F_C : Option NNReal → Matrix (Fin a) (Fin a) F → ℂ)
    (hF_meas : ∀ τ, @Measurable _ ℂ (borel (Matrix (Fin a) (Fin a) F)) _ (F_C τ))
    (hF_C_eq : ∀ τ, ∀ X ∈ C, F_C τ X = family τ X)
    (B_cap C0 Cε : ℝ) (hBcap_pos : 0 < B_cap) (hC0_pos : 0 < C0) (hCε_pos : 0 < Cε)
    (hcap : ∀ τ (n : ℕ) (X : Matrix (Fin a) (Fin a) F), valD π hval X ≤ ((n : ℤ) : WithTop ℤ) →
      ‖F_C τ X‖ ≤ B_cap * (1 + (n : ℝ)) ^ (a - 1) * q ^ (universalSigma a * (n : ℝ)))
    (hnul : @Measure.restrict _ (borel (Matrix (Fin a) (Fin a) F)) μ C {X | valD π hval X = ⊤} = 0)
    (hshell0 : ∀ τ (n : ℕ),
      @MeasureTheory.lintegral _ (borel (Matrix (Fin a) (Fin a) F))
        (@Measure.restrict _ (borel (Matrix (Fin a) (Fin a) F))
          (@Measure.restrict _ (borel (Matrix (Fin a) (Fin a) F)) μ C)
          {X | valD π hval X = ((n : ℤ) : WithTop ℤ)})
        (fun X => ENNReal.ofReal ‖F_C τ X‖) ≤
      ENNReal.ofReal (C0 * (1 + (n : ℝ)) ^ (a - 1) * q ^ (-(1 / ((a * (a - 1) : ℕ) : ℝ)) * (n : ℝ))))
    (hfin0 : @MeasureTheory.lintegral _ (borel (Matrix (Fin a) (Fin a) F))
      (@Measure.restrict _ (borel (Matrix (Fin a) (Fin a) F)) μ C)
      (fun X => (ENNReal.ofReal ‖F_C none X‖) ^ (1 + universalEps a) *
        (if valD π hval X = ⊤ then 0 else
          ENNReal.ofReal (q ^ ((0 : ℝ) * (((valD π hval X).untopD (0 : ℤ) : ℤ) : ℝ))))) < ⊤)
    (hfinε : @MeasureTheory.lintegral _ (borel (Matrix (Fin a) (Fin a) F))
      (@Measure.restrict _ (borel (Matrix (Fin a) (Fin a) F)) μ C)
      (fun X => (ENNReal.ofReal ‖F_C none X‖) ^ (1 + universalEps a) *
        (if valD π hval X = ⊤ then 0 else
          ENNReal.ofReal (q ^ (universalEps a * (((valD π hval X).untopD (0 : ℤ) : ℤ) : ℝ))))) < ⊤)
    (htail0 : ∀ H : NNReal,
      @MeasureTheory.lintegral _ (borel (Matrix (Fin a) (Fin a) F))
        (@Measure.restrict _ (borel (Matrix (Fin a) (Fin a) F)) μ C)
        (fun X => (ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + universalEps a) *
          (if valD π hval X = ⊤ then 0 else
            ENNReal.ofReal (q ^ ((0 : ℝ) * (((valD π hval X).untopD (0 : ℤ) : ℤ) : ℝ))))) ≤
      ENNReal.ofReal (C0 * q ^ (-((1 / ((a * (a - 1) : ℕ) : ℝ) - 0 - universalSigma a * universalEps a) / (2 * (c : ℝ))) * (H : ℝ))))
    (htailε : ∀ H : NNReal,
      @MeasureTheory.lintegral _ (borel (Matrix (Fin a) (Fin a) F))
        (@Measure.restrict _ (borel (Matrix (Fin a) (Fin a) F)) μ C)
        (fun X => (ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + universalEps a) *
          (if valD π hval X = ⊤ then 0 else
            ENNReal.ofReal (q ^ (universalEps a * (((valD π hval X).untopD (0 : ℤ) : ℤ) : ℝ))))) ≤
      ENNReal.ofReal (Cε * q ^ (-((1 / ((a * (a - 1) : ℕ) : ℝ) - universalEps a - universalSigma a * universalEps a) / (2 * (c : ℝ))) * (H : ℝ)))) :
    let M := Matrix (Fin a) (Fin a) F
    let d : ℕ := a * (a - 1)
    let ε : ℝ := universalEps a
    let σ : ℝ := universalSigma a
    let ρ : ℝ := tailDecayRho a c
    let weight : M → ENNReal := fun X => if discD X = 0 then 0 else ENNReal.ofReal (‖discD X‖ ^ (-ε))
    ∃ B : ℝ, 0 < B ∧
      (∀ τ (n : ℕ), ∀ X ∈ C, q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
        ‖family τ X‖ ≤ B * (1 + (n : ℝ)) ^ (a - 1) * q ^ (σ * (n : ℝ))) ∧
      (∀ τ (n : ℕ),
        @MeasureTheory.lintegral M (borel M)
          (@Measure.restrict M (borel M) μ (C ∩ {X : M | ‖discD X‖ = q ^ (-(n : ℝ))}))
          (fun X => ENNReal.ofReal ‖family τ X‖) ≤
        ENNReal.ofReal (B * (1 + (n : ℝ)) ^ (a - 1) * q ^ (-(n : ℝ) / (d : ℝ)))) ∧
      (∀ τ,
        @MeasureTheory.lintegral M (borel M) (@Measure.restrict M (borel M) μ C)
          (fun X => (ENNReal.ofReal ‖family τ X‖) ^ (1 + ε) * (1 + weight X)) ≤
        ENNReal.ofReal B) ∧
      (∀ H : NNReal,
        @MeasureTheory.lintegral M (borel M) (@Measure.restrict M (borel M) μ C)
          (fun X => (ENNReal.ofReal ‖family (some H) X - family none X‖) ^ (1 + ε) * (1 + weight X)) ≤
        ENNReal.ofReal (B * q ^ (-ρ * (H : ℝ)))) := by
  classical
  intro M d ε σ ρ weight
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let μC : Measure M := μ.restrict C
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hε_spec := universal_eps_sigma_spec ha
  have hε_pos : 0 < ε := hε_spec.1
  let w0 : M → ENNReal := fun X => if valD π hval X = ⊤ then 0 else
    ENNReal.ofReal (q ^ ((0 : ℝ) * (((valD π hval X).untopD (0 : ℤ) : ℤ) : ℝ)))
  let wε : M → ENNReal := fun X => if valD π hval X = ⊤ then 0 else
    ENNReal.ofReal (q ^ (ε * (((valD π hval X).untopD (0 : ℤ) : ℤ) : ℝ)))
  have hweight_ae : (fun X : M => (1 : ENNReal) + weight X) =ᵐ[μC] fun X => w0 X + wε X := by
    have hnul_ae : ∀ᵐ X ∂μC, valD π hval X ≠ ⊤ := by
      rw [ae_iff]; simp only [not_not]; exact hnul
    filter_upwards [hnul_ae] with X hX
    have hDX_ne : discD X ≠ 0 := mt (valD_eq_top_iff hval X).mpr hX
    simp only [weight, w0, wε, hDX_ne, ↓reduceIte, zero_mul, Real.rpow_zero, ENNReal.ofReal_one]
    rw [ite_eq_right hX, ite_eq_right hX, weight_valD_eq_rpow hq hπq hval ε hDX_ne]
  have hF_C_ae : ∀ τ, (fun X : M => F_C τ X) =ᵐ[μC] family τ := fun τ => by
    filter_upwards [ae_restrict_mem hC_meas] with X hXC
    exact hF_C_eq τ X hXC
  have hm_w0 : Measurable w0 := by
    have heq : w0 = Set.indicator {X : M | discD X ≠ 0} (fun _ => (1 : ENNReal)) := by
      ext X
      by_cases hX : discD X = 0
      · simp [w0, (valD_eq_top_iff hval X).mpr hX, hX]
      · have hne : valD π hval X ≠ ⊤ := mt (valD_eq_top_iff hval X).mp hX
        simp [w0, hne, hX]
    rw [heq]
    exact measurable_const.indicator (isOpen_ne_fun continuous_discD continuous_const).measurableSet
  have hm_wε : Measurable wε := by
    have heq : wε = Set.indicator {X : M | discD X ≠ 0} (fun X => ENNReal.ofReal (‖discD X‖ ^ (-ε))) := by
      ext X
      by_cases hX : discD X = 0
      · simp [wε, (valD_eq_top_iff hval X).mpr hX, hX]
      · have hne : valD π hval X ≠ ⊤ := mt (valD_eq_top_iff hval X).mp hX
        simp only [wε, hne, ↓reduceIte, Set.indicator, Set.mem_ofPred_eq]
        rw [weight_valD_eq_rpow hq hπq hval ε hX, ite_eq_left hX]
    rw [heq]
    exact (continuous_discD.norm.measurable.pow_const (-ε)).ennreal_ofReal.indicator
      (isOpen_ne_fun continuous_discD continuous_const).measurableSet
  have htri_pow : ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → (u + v) ^ (1 + ε) ≤ (2 : ℝ) ^ (1 + ε) * (u ^ (1 + ε) + v ^ (1 + ε)) := by
    intro u v hu hv
    have h1 : u + v ≤ 2 * max u v := by linarith [le_max_left u v, le_max_right u v]
    have hp : 0 ≤ 1 + ε := by linarith
    calc (u + v) ^ (1 + ε) ≤ (2 * max u v) ^ (1 + ε) := Real.rpow_le_rpow (add_nonneg hu hv) h1 hp
      _ = (2 : ℝ) ^ (1 + ε) * (max u v) ^ (1 + ε) := Real.mul_rpow zero_le_two (le_max_of_le_left hu)
      _ ≤ (2 : ℝ) ^ (1 + ε) * (u ^ (1 + ε) + v ^ (1 + ε)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
          rcases le_total u v with h | h
          · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hu _)
          · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hv _)
  let I0_none : ℝ := (∫⁻ X : M, (ENNReal.ofReal ‖F_C none X‖) ^ (1 + ε) * w0 X ∂μC).toReal
  let Iε_none : ℝ := (∫⁻ X : M, (ENNReal.ofReal ‖F_C none X‖) ^ (1 + ε) * wε X ∂μC).toReal
  let B_L1p : ℝ := (2 : ℝ) ^ (1 + ε) * (C0 + I0_none + Cε + Iε_none) + 1
  let B_fin : ℝ := max (max B_cap C0) (max B_L1p (C0 + Cε))
  have hBfin_pos : 0 < B_fin := lt_of_lt_of_le hBcap_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨B_fin, hBfin_pos, ?_, ?_, ?_, ?_⟩
  · intro τ n X hXC hDX
    have hXv : valD π hval X ≤ ((n : ℤ) : WithTop ℤ) :=
      (valD_le_coe_iff hq hπq hval X (n : ℤ)).mpr (by simpa using hDX)
    have h1 := hcap τ n X hXv
    rw [hF_C_eq τ X hXC] at h1
    have hle : B_cap ≤ B_fin := (le_max_left _ _).trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity))
  · intro τ n
    have hset_eq : C ∩ {X : M | ‖discD X‖ = q ^ (-(n : ℝ))} =
        {X : M | valD π hval X = ((n : ℤ) : WithTop ℤ)} ∩ C := by
      ext X
      change (X ∈ C ∧ ‖discD X‖ = q ^ (-(n : ℝ))) ↔ (valD π hval X = ((n : ℤ) : WithTop ℤ) ∧ X ∈ C)
      rw [and_comm, valD_eq_coe_iff hq hπq hval X (n : ℤ)]
      simp
    have hm_shell : MeasurableSet {X : M | valD π hval X = ((n : ℤ) : WithTop ℤ)} := by
      have heq : {X : M | valD π hval X = ((n : ℤ) : WithTop ℤ)} =
          {X : M | ‖discD X‖ = q ^ (-(n : ℝ))} := by
        ext X; simpa using valD_eq_coe_iff hq hπq hval X (n : ℤ)
      rw [heq]; exact (isClosed_eq continuous_discD.norm continuous_const).measurableSet
    have hres_eq' : μ.restrict (C ∩ {X : M | ‖discD X‖ = q ^ (-(n : ℝ))}) =
        μC.restrict {X : M | valD π hval X = ((n : ℤ) : WithTop ℤ)} := by
      rw [hset_eq, Measure.restrict_restrict hm_shell]
    rw [hres_eq']
    have hae_sh : (fun X => ENNReal.ofReal ‖family τ X‖) =ᵐ[μC.restrict {X : M | valD π hval X = ((n : ℤ) : WithTop ℤ)}]
        (fun X => ENNReal.ofReal ‖F_C τ X‖) := by
      filter_upwards [ae_restrict_of_ae (hF_C_ae τ)] with X hX
      rw [hX]
    rw [lintegral_congr_ae hae_sh]
    refine (hshell0 τ n).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : C0 ≤ B_fin := (le_max_right _ _).trans (le_max_left _ _)
    have hexp : -(1 / (d : ℝ)) * (n : ℝ) = -(n : ℝ) / (d : ℝ) := by ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)
  · intro τ
    have hae_w : (fun X => (ENNReal.ofReal ‖family τ X‖) ^ (1 + ε) * (1 + weight X)) =ᵐ[μC]
        (fun X => (ENNReal.ofReal ‖F_C τ X‖) ^ (1 + ε) * w0 X +
                  (ENNReal.ofReal ‖F_C τ X‖) ^ (1 + ε) * wε X) := by
      filter_upwards [hF_C_ae τ, hweight_ae] with X hF hW
      rw [← hF, hW, mul_add]
    rw [lintegral_congr_ae hae_w]
    have hm_f0 : Measurable (fun X : M => (ENNReal.ofReal ‖F_C τ X‖) ^ (1 + ε) * w0 X) :=
      ((hF_meas τ).norm.ennreal_ofReal.pow_const _).mul hm_w0
    rw [lintegral_add_left hm_f0]
    have hbound_w : ∀ (w_fn : M → ENNReal) (C_w I_w : ℝ),
        Measurable w_fn → 0 < C_w → 0 ≤ I_w →
        (∫⁻ X : M, (ENNReal.ofReal ‖F_C none X‖) ^ (1 + ε) * w_fn X ∂μC) = ENNReal.ofReal I_w →
        (∀ H : NNReal, ∫⁻ X : M, (ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) * w_fn X ∂μC ≤
          ENNReal.ofReal C_w) →
        (∫⁻ X : M, (ENNReal.ofReal ‖F_C τ X‖) ^ (1 + ε) * w_fn X ∂μC) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (1 + ε) * (C_w + I_w)) := by
      intro w_fn C_w I_w hm_w hCw0 hIw0 hnone hdiff
      cases τ with
      | none =>
        rw [hnone]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 + ε) := Real.one_le_rpow one_le_two (by linarith)
        nlinarith
      | some H =>
        have hpt : ∀ X : M, (ENNReal.ofReal ‖F_C (some H) X‖) ^ (1 + ε) * w_fn X ≤
            ENNReal.ofReal ((2 : ℝ) ^ (1 + ε)) *
              ((ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) * w_fn X +
               (ENNReal.ofReal ‖F_C none X‖) ^ (1 + ε) * w_fn X) := fun X => by
          have h1 : ‖F_C (some H) X‖ ≤ ‖F_C (some H) X - F_C none X‖ + ‖F_C none X‖ := by
            simpa [sub_add_cancel] using norm_add_le (F_C (some H) X - F_C none X) (F_C none X)
          have h2 := (Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)).trans
            (htri_pow _ _ (norm_nonneg _) (norm_nonneg _))
          have h3 : (ENNReal.ofReal ‖F_C (some H) X‖) ^ (1 + ε) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (1 + ε)) *
                ((ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) +
                 (ENNReal.ofReal ‖F_C none X‖) ^ (1 + ε)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
              ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
            exact ENNReal.ofReal_le_ofReal h2
          calc (ENNReal.ofReal ‖F_C (some H) X‖) ^ (1 + ε) * w_fn X
              ≤ (ENNReal.ofReal ((2 : ℝ) ^ (1 + ε)) *
                  ((ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) +
                   (ENNReal.ofReal ‖F_C none X‖) ^ (1 + ε))) * w_fn X :=
                mul_le_mul' h3 le_rfl
            _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + ε)) *
                  ((ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) * w_fn X +
                   (ENNReal.ofReal ‖F_C none X‖) ^ (1 + ε) * w_fn X) := by ring
        have hm_sub : Measurable (fun X : M => (ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) * w_fn X) :=
          (((hF_meas (some H)).sub (hF_meas none)).norm.ennreal_ofReal.pow_const _).mul hm_w
        have hm_non : Measurable (fun X : M => (ENNReal.ofReal ‖F_C none X‖) ^ (1 + ε) * w_fn X) :=
          ((hF_meas none).norm.ennreal_ofReal.pow_const _).mul hm_w
        have hm_sum : Measurable (fun X : M =>
            (ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) * w_fn X +
            (ENNReal.ofReal ‖F_C none X‖) ^ (1 + ε) * w_fn X) := hm_sub.add hm_non
        refine (lintegral_mono hpt).trans ?_
        rw [lintegral_const_mul _ hm_sum, lintegral_add_left hm_sub, hnone]
        calc ENNReal.ofReal ((2 : ℝ) ^ (1 + ε)) *
              ((∫⁻ X, (ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) * w_fn X ∂μC) + ENNReal.ofReal I_w)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 + ε)) * (ENNReal.ofReal C_w + ENNReal.ofReal I_w) :=
              mul_le_mul' le_rfl (add_le_add (hdiff H) le_rfl)
          _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + ε) * (C_w + I_w)) := by
              rw [← ENNReal.ofReal_add hCw0.le hIw0, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    have h1 := hbound_w w0 C0 I0_none hm_w0 hC0_pos ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal hfin0.ne).symm (fun H => (htail0 H).trans (ENNReal.ofReal_le_ofReal (by
        have hqle : q ^ (-((1 / (d : ℝ) - 0 - σ * ε) / (2 * (c : ℝ))) * (H : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hq.le
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (by linarith [hε_spec.2.2]) (by positivity))) H.coe_nonneg)
        exact (mul_le_mul_of_nonneg_left hqle hC0_pos.le).trans (by rw [mul_one]))))
    have h2 := hbound_w wε Cε Iε_none hm_wε hCε_pos ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal hfinε.ne).symm (fun H => (htailε H).trans (ENNReal.ofReal_le_ofReal (by
        have hqle : q ^ (-((1 / (d : ℝ) - ε - σ * ε) / (2 * (c : ℝ))) * (H : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hq.le
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (by linarith [hε_spec.2.2]) (by positivity))) H.coe_nonneg)
        exact (mul_le_mul_of_nonneg_left hqle hCε_pos.le).trans (by rw [mul_one]))))
    refine (add_le_add h1 h2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : B_L1p ≤ B_fin := (le_max_left _ _).trans (le_max_right _ _)
    dsimp only [B_L1p] at hle; linarith
  · intro H
    have hae_d : (fun X => (ENNReal.ofReal ‖family (some H) X - family none X‖) ^ (1 + ε) * (1 + weight X)) =ᵐ[μC]
        (fun X => (ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) * w0 X +
                  (ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) * wε X) := by
      filter_upwards [hF_C_ae (some H), hF_C_ae none, hweight_ae] with X h1 h2 hW
      rw [← h1, ← h2, hW, mul_add]
    rw [lintegral_congr_ae hae_d]
    have hm_d0 : Measurable (fun X : M => (ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) * w0 X) :=
      (((hF_meas (some H)).sub (hF_meas none)).norm.ennreal_ofReal.pow_const _).mul hm_w0
    rw [lintegral_add_left hm_d0]
    have hgap_cmp : ρ ≤ (1 / (d : ℝ) - 0 - σ * ε) / (2 * (c : ℝ)) := by
      dsimp only [ρ, tailDecayRho]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hgap_eqε : (1 / (d : ℝ) - ε - σ * ε) / (2 * (c : ℝ)) = ρ := by
      dsimp only [ρ, tailDecayRho]; ring
    have h1 : (∫⁻ X, (ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) * w0 X ∂μC) ≤
        ENNReal.ofReal (C0 * q ^ (-ρ * (H : ℝ))) :=
      (htail0 H).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq.le (mul_le_mul_of_nonneg_right (neg_le_neg hgap_cmp) H.coe_nonneg))
        hC0_pos.le))
    have h2 : (∫⁻ X, (ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) * wε X ∂μC) ≤
        ENNReal.ofReal (Cε * q ^ (-ρ * (H : ℝ))) := by
      have heq : (1 / ((a * (a - 1) : ℕ) : ℝ) - ε - σ * ε) / (2 * (c : ℝ)) = ρ := by
        dsimp only [ρ, tailDecayRho, ε, σ]; ring
      rw [← heq]; exact htailε H
    refine (add_le_add h1 h2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : C0 + Cε ≤ B_fin := (le_max_right _ _).trans (le_max_right _ _)
    have hsum : C0 * q ^ (-ρ * (H : ℝ)) + Cε * q ^ (-ρ * (H : ℝ)) = (C0 + Cε) * q ^ (-ρ * (H : ℝ)) := by ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hq0.le _)

omit [CompleteSpace F] in
/-- Main P5b estimates: pointwise cap, shell `L¹` bound, uniform weighted `L^{1+ε}` bound,
and `q^(-ρ * H)` weighted tail bound for ANY invariant `W` and its stabilized limit `T` on `C`! -/
theorem exists_p5b_estimates {a : ℕ} {π : F} {q : ℝ}
    (ν₀ : Measure F) [ν₀.IsAddHaarMeasure]
    (ha : 1 < a) (hq : 1 < q) (hπq : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    (hscale : ∀ b : F, b ≠ 0 → ∀ S : Set F, MeasurableSet S →
      ν₀ ((fun x => b * x) '' S) = ENNReal.ofReal ‖b‖ * ν₀ S)
    (hunit : ν₀ {x : F | ‖x‖ ≤ 1} = 1)
    (μ : @Measure (Matrix (Fin a) (Fin a) F) (borel (Matrix (Fin a) (Fin a) F)))
    [hμ : @Measure.IsAddHaarMeasure (Matrix (Fin a) (Fin a) F) _ _ (borel (Matrix (Fin a) (Fin a) F)) μ]
    (hμ1 : μ {Z : Matrix (Fin a) (Fin a) F | ∀ i j, ‖Z i j‖ ≤ 1} = 1)
    (ψ : F → ℂ) (χ : Matrix (Fin a) (Fin a) F → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (hψ_lc : IsLocallyConstant ψ) (hψ0 : ψ 0 = 1) (hψ_add : ∀ x y, ψ (x + y) = ψ x * ψ y)
    (hχ : ∀ X Z, χ X Z = ψ (Matrix.trace (Z * X)))
    {FT : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ]
          LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ}
    {g : ℕ → (Matrix (Fin a) (Fin a) F)ˣ} {y : ℕ → Fin a → ℤ}
    {hfin : ∀ H : NNReal,
      {n : ℕ | Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y n i - y n j : ℤ) : ℝ) ^ 2) ≤ (H : ℝ)}.Finite}
    (hrep : ∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∃ n : ℕ, ∃ k : (Matrix (Fin a) (Fin a) F)ˣ, ∃ c : Fˣ,
      unitO k ∧ (A : Matrix (Fin a) (Fin a) F) =
        (g n : Matrix (Fin a) (Fin a) F) * (k : Matrix (Fin a) (Fin a) F) *
          Matrix.diagonal (fun _ => (c : F)))
    (huniq : ∀ i j : ℕ, (∃ k : (Matrix (Fin a) (Fin a) F)ˣ, ∃ c : Fˣ, unitO k ∧
      (g i : Matrix (Fin a) (Fin a) F) =
        (g j : Matrix (Fin a) (Fin a) F) * (k : Matrix (Fin a) (Fin a) F) *
          Matrix.diagonal (fun _ => (c : F))) → i = j)
    {m : ℕ} {K C C_fat : Set (Matrix (Fin a) (Fin a) F)}
    (hC_comp : IsCompact C) (hC_sub : C ⊆ C_fat)
    (p4 : P4Bundle π q χ FT g y hfin m K C_fat)
    (p5a : P5aBundle p4 C)
    (c : ℕ) (hc_stab : p5a.c_stab ≤ c)
    (W : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ)
    (hWinv : ∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      ∀ f' : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      (∀ Z, f' Z = f ((A : Matrix (Fin a) (Fin a) F) * Z * (↑A⁻¹ : Matrix (Fin a) (Fin a) F))) → W f' = W f)
    (T : Matrix (Fin a) (Fin a) F → ℂ)
    (hT_meas : @Measurable (Matrix (Fin a) (Fin a) F) ℂ (borel (Matrix (Fin a) (Fin a) F)) _ T)
    (hT_stab : ∀ (n : ℕ) (H : NNReal) (X : Matrix (Fin a) (Fin a) F),
      X ∈ C → q ^ (-(n : ℝ)) ≤ ‖discD X‖ → ((c * (n + 1) : ℕ) : ℝ) ≤ (H : ℝ) →
      W (p4.cut H * χ X) = T X) :
    let M := Matrix (Fin a) (Fin a) F
    let d : ℕ := a * (a - 1)
    let ε : ℝ := universalEps a
    let σ : ℝ := universalSigma a
    let ρ : ℝ := tailDecayRho a c
    let family : Option NNReal → M → ℂ := fun τ => match τ with
      | none => T
      | some H => fun X => W (p4.cut H * χ X)
    let weight : M → ENNReal := fun X => if discD X = 0 then 0 else ENNReal.ofReal (‖discD X‖ ^ (-ε))
    ∃ B : ℝ, 0 < B ∧
      (∀ τ (n : ℕ), ∀ X ∈ C, q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
        ‖family τ X‖ ≤ B * (1 + (n : ℝ)) ^ (a - 1) * q ^ (σ * (n : ℝ))) ∧
      (∀ τ (n : ℕ),
        @MeasureTheory.lintegral M (borel M)
          (@Measure.restrict M (borel M) μ (C ∩ {X : M | ‖discD X‖ = q ^ (-(n : ℝ))}))
          (fun X => ENNReal.ofReal ‖family τ X‖) ≤
        ENNReal.ofReal (B * (1 + (n : ℝ)) ^ (a - 1) * q ^ (-(n : ℝ) / (d : ℝ)))) ∧
      (∀ τ,
        @MeasureTheory.lintegral M (borel M) (@Measure.restrict M (borel M) μ C)
          (fun X => (ENNReal.ofReal ‖family τ X‖) ^ (1 + ε) * (1 + weight X)) ≤
        ENNReal.ofReal B) ∧
      (∀ H : NNReal,
        @MeasureTheory.lintegral M (borel M) (@Measure.restrict M (borel M) μ C)
          (fun X => (ENNReal.ofReal ‖family (some H) X - T X‖) ^ (1 + ε) * (1 + weight X)) ≤
        ENNReal.ofReal (B * q ^ (-ρ * (H : ℝ)))) := by
  classical
  intro M d ε σ ρ family weight
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace Mˣ := borel Mˣ
  have : BorelSpace Mˣ := ⟨rfl⟩
  let : MeasurableSpace (unitOSubgroup F a) := p4.instM_O
  let : BorelSpace (unitOSubgroup F a) := p4.instB_O
  let : IsProbabilityMeasure p4.μO := p4.hμO_prob
  have ha0 : 0 < a := by omega
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hπ0 : 0 < ‖π‖ := by rw [hπq]; exact inv_pos.mpr hq0
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp hπ0.ne'
  have hd_pos : 0 < d := Nat.mul_pos (by omega) (by omega)
  have hc_pos : 0 < c := lt_of_lt_of_le p5a.hc_stab hc_stab
  have hε_spec := universal_eps_sigma_spec ha
  have hε_pos : 0 < ε := hε_spec.1
  have hσ_nn : 0 ≤ σ := hε_spec.2.1
  have hκ_pos : 0 < (1 / (d : ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr hd_pos)
  have hgap_pos : 0 < 1 / (d : ℝ) - (1 + σ) * ε := sub_pos.mpr hε_spec.2.2
  -- SecondCountableTopology for `M`, `Mˣ`, `unitOSubgroup F a`!
  let : SecondCountableTopology M := show SecondCountableTopology (Fin a → Fin a → F) from inferInstance
  let homeoOp : M ≃ₜ Mᵐᵒᵖ :=
    { toFun := MulOpposite.op
      invFun := MulOpposite.unop
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := MulOpposite.continuous_op
      continuous_invFun := MulOpposite.continuous_unop }
  let : SecondCountableTopology Mᵐᵒᵖ := homeoOp.symm.isEmbedding.secondCountableTopology
  let : SecondCountableTopology Mˣ := (Units.isEmbedding_embedProduct (M := M)).secondCountableTopology
  let : SecondCountableTopology (unitOSubgroup F a) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : CompactSpace (unitOSubgroup F a) := isCompact_iff_compactSpace.mp isCompact_unitOSubgroup
  -- Step 1: Open compact subgroups `O_open`, `I₁`, Haar measure `ξ`, and Clause 2 constants!
  obtain ⟨O_open, I₁, hLC_units, ξ, hξ_haar, hO_mem, hI1_mem, hO_comp, hI1_comp, hI1_le_O,
    hξ_I1, hξ_O_pos, hξ_O_lt⟩ := exists_congr_open_subgroups_and_haar (F := F) (a := a) hq
  obtain ⟨C_c2, hCc2_pos, hCc2⟩ := clause2_box_volume_and_sublevel ν₀ ha hq hπq hscale hunit
    μ ξ hμ1 p4.B_box 1 I₁.toSubgroup zero_lt_one hI1_mem
  have hC_meas : MeasurableSet C := hC_comp.isClosed.measurableSet
  let μC : Measure M := μ.restrict C
  have hμC_fin : IsFiniteMeasure μC := ⟨by rw [Measure.restrict_apply_univ]; exact hC_comp.measure_lt_top⟩
  -- Step 2: Encoding dominant `lam` via gaps `ns : Fin (a - 1) → ℕ` and vertex sets `V_fin lam`!
  let ht : ℕ → ℝ := fun v => Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y v i - y v j : ℤ) : ℝ) ^ 2)
  let M_gap : ℕ → ℕ := fun n => (2 * a + 1) ^ (a - 1) * (n + p5a.C_gap + 1)
  let GapBox : ℕ → Finset (Fin (a - 1) → ℕ) := fun n =>
    Fintype.piFinset fun _ : Fin (a - 1) => Finset.range (M_gap n + 1)
  let A_idx : ℕ → Finset ℕ := fun n => (GapBox n).image Encodable.encode
  let lamOfIdx : ℕ → Fin a → ℤ := fun a_idx =>
    match (Encodable.decode a_idx : Option (Fin (a - 1) → ℕ)) with
    | some ns => lamOfGaps ns
    | none => fun _ => 0
  have hA_card : ∃ C_card : ℝ, 0 < C_card ∧ ∀ n : ℕ, ((A_idx n).card : ℝ) ≤ C_card * (1 + (n : ℝ)) ^ (a - 1) := by
    let c0 : ℝ := ((2 * a + 1) ^ (a - 1) * (p5a.C_gap + 1) + 1 : ℕ)
    refine ⟨c0 ^ (a - 1), by positivity, fun n => ?_⟩
    have h1 : (A_idx n).card ≤ (GapBox n).card := Finset.card_image_le
    have h2 : (GapBox n).card = (M_gap n + 1) ^ (a - 1) := by
      simp [GapBox, Fintype.card_piFinset]
    have h3 : (M_gap n + 1 : ℝ) ≤ c0 * (1 + (n : ℝ)) := by
      dsimp only [M_gap, c0]
      have hnat : (2 * a + 1) ^ (a - 1) * (n + p5a.C_gap + 1) + 1 ≤
          ((2 * a + 1) ^ (a - 1) * (p5a.C_gap + 1) + 1) * (1 + n) := by
        set P := (2 * a + 1) ^ (a - 1)
        have h1 : P * n ≤ P * (p5a.C_gap + 1) * n :=
          Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right P (Nat.succ_pos _))
        calc P * (n + p5a.C_gap + 1) + 1 = P * (p5a.C_gap + 1) + P * n + 1 := by ring
          _ ≤ P * (p5a.C_gap + 1) + P * (p5a.C_gap + 1) * n + 1 + n := by omega
          _ = (P * (p5a.C_gap + 1) + 1) * (1 + n) := by ring
      exact_mod_cast hnat
    calc ((A_idx n).card : ℝ) ≤ ((GapBox n).card : ℝ) := by exact_mod_cast h1
      _ = ((M_gap n + 1 : ℝ)) ^ (a - 1) := by rw [h2]; push_cast; rfl
      _ ≤ (c0 * (1 + (n : ℝ))) ^ (a - 1) := pow_le_pow_left₀ (by positivity) h3 _
      _ = c0 ^ (a - 1) * (1 + (n : ℝ)) ^ (a - 1) := mul_pow _ _ _
  obtain ⟨C_card, hC_card_pos, hA_card_le⟩ := hA_card
  -- Finite vertex fibers `V_fin lam` and vertex multiplicity bound via `HcVertexMultiplicityAndDistributionLimit` Part 1!
  have hV_fin_set : ∀ lam : Fin a → ℤ, {v : ℕ | p4.lam v = lam}.Finite := fun lam => by
    let H_lam : NNReal := ⟨Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((lam i - lam j : ℤ) : ℝ) ^ 2),
      Real.sqrt_nonneg _⟩
    refine (hfin H_lam).subset fun v hv => ?_
    change ht v ≤ (H_lam : ℝ)
    have hsq : ∑ i : Fin a, ∑ j : Fin a, ((y v i - y v j : ℤ) : ℝ) ^ 2 =
        ∑ i : Fin a, ∑ j : Fin a, ((lam i - lam j : ℤ) : ℝ) ^ 2 := by
      have h1 := p4.hlam_sq v
      rw [hv] at h1
      exact_mod_cast h1.symm
    change Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y v i - y v j : ℤ) : ℝ) ^ 2) ≤
      Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((lam i - lam j : ℤ) : ℝ) ^ 2)
    rw [hsq]
  let V_fin : (Fin a → ℤ) → Finset ℕ := fun lam => (hV_fin_set lam).toFinset
  let J_lam : (Fin a → ℤ) → Set Mˣ := fun lam =>
    let t : M := Matrix.diagonal (fun i => π ^ (lam i))
    {g : Mˣ | g ∈ I₁.toSubgroup ∧ ∀ i j, ‖(t⁻¹ * ((g : M) - 1) * t) i j‖ ≤ q ^ (-((1 : ℕ) : ℝ))}
  have hJ_pos_lt : ∀ lam : Fin a → ℤ,
      0 < ξ (J_lam lam) ∧ ξ (J_lam lam) < ⊤ ∧
      ((V_fin lam).card : ENNReal) * ξ (J_lam lam) ≤ ξ (O_open : Set Mˣ) := by
    intro lam
    let tU : Mˣ := diagZpowUnit hπ_ne lam
    let t : M := Matrix.diagonal (fun i => π ^ (lam i))
    have ht_inv : t⁻¹ = (↑tU⁻¹ : M) := Matrix.inv_eq_right_inv (Units.mul_inv tU)
    have hJ_open : IsOpen (J_lam lam) := by
      have heq : J_lam lam = (I₁ : Set Mˣ) ∩ ⋂ p : Fin a × Fin a,
          {g : Mˣ | ‖(t⁻¹ * ((g : M) - 1) * t) p.1 p.2‖ ≤ q ^ (-((1 : ℕ) : ℝ))} := by
        ext g
        change (g ∈ I₁.toSubgroup ∧ ∀ i j, ‖(t⁻¹ * ((g : M) - 1) * t) i j‖ ≤ q ^ (-((1 : ℕ) : ℝ))) ↔
          (g ∈ (I₁ : Set Mˣ) ∧ g ∈ ⋂ p : Fin a × Fin a, {g : Mˣ | ‖(t⁻¹ * ((g : M) - 1) * t) p.1 p.2‖ ≤ q ^ (-((1 : ℕ) : ℝ))})
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, OpenSubgroup.mem_toSubgroup, Prod.forall]
      rw [heq]
      refine I₁.isOpen.inter (isOpen_iInter_of_finite fun p => ?_)
      have hM : Continuous (fun g : Mˣ => t⁻¹ * ((g : M) - 1) * t) :=
        (continuous_const.mul (Units.continuous_val.sub continuous_const)).mul continuous_const
      have hcont : Continuous (fun g : Mˣ => (t⁻¹ * ((g : M) - 1) * t) p.1 p.2) :=
        (continuous_apply p.2).comp ((continuous_apply p.1).comp hM)
      convert (IsUltrametricDist.isOpen_closedBall (0 : F) (Real.rpow_pos_of_pos hq0 (-((1 : ℕ) : ℝ))).ne').preimage hcont using 1
      ext g; simp [Metric.mem_closedBall, dist_zero_right]
    have hJ_1 : (1 : Mˣ) ∈ J_lam lam := by
      refine ⟨I₁.one_mem, fun i j => ?_⟩
      simp [Real.rpow_nonneg hq0.le]
    have hJ_pos : 0 < ξ (J_lam lam) := hJ_open.measure_pos ξ ⟨1, hJ_1⟩
    have hJ_sub_A : J_lam lam ⊆ {g : Mˣ | g ∈ O_open ∧ tU⁻¹ * g * tU ∈ I₁} := by
      rintro g ⟨hgI, hgt⟩
      refine ⟨hI1_le_O hgI, ?_⟩
      rw [hI1_mem]
      intro i j
      have hdiff : ((tU⁻¹ * g * tU : Mˣ) : M) - 1 = t⁻¹ * ((g : M) - 1) * t := by
        simp only [Units.val_mul, ← ht_inv]
        have h1 : t⁻¹ * t = 1 := by rw [ht_inv]; exact Units.inv_mul tU
        calc t⁻¹ * (g : M) * t - 1 = t⁻¹ * (g : M) * t - t⁻¹ * 1 * t := by rw [mul_one, h1]
          _ = t⁻¹ * ((g : M) - 1) * t := by noncomm_ring
      rw [hdiff]
      simpa using hgt i j
    have hmult_part := Vertex145.partOne
      Mˣ (BTNorm (a := a) π) O_open I₁ (btP π 1 (fun _ => 0)) tU ξ hO_comp hI1_le_O
      (fun j hj => by
        change btP π (j * 1) (fun _ => 0) = btP π 1 (fun _ => 0)
        rw [mul_one, ← one_mul j]
        exact btP_unitO_right π 1 j ((hO_mem j).mp (hI1_le_O hj)))
    have hJ_lt : ξ (J_lam lam) < ⊤ := (measure_mono hJ_sub_A).trans_lt hmult_part.2.2.1
    have hinj_map : Set.InjOn (fun v : ℕ => btP π (g v) (fun _ => 0)) (V_fin lam : Set ℕ) :=
      fun v₁ _ v₂ _ heq => (btP_gn_inj ha hπ0 hval g hrep huniq).1 v₁ v₂ heq
    have hmaps : Set.MapsTo (fun v : ℕ => btP π (g v) (fun _ => 0)) (V_fin lam : Set ℕ)
        {x : BTNorm (a := a) π | ∃ i ∈ O_open, x = i • (tU • btP π 1 (fun _ => 0))} := by
      intro v hv
      have hlam_v : p4.lam v = lam := (Set.Finite.mem_toFinset (hV_fin_set lam)).mp hv
      refine ⟨(p4.k_rep v : Mˣ), (hO_mem _).mpr (p4.k_rep v).property, ?_⟩
      dsimp only
      rw [p4.hgn_rep hπ_ne v, hlam_v]
      change btP π ((p4.k_rep v : Mˣ) * tU) (fun _ => 0) = btP π ((p4.k_rep v : Mˣ) * (tU * 1)) (fun _ => 0)
      rw [mul_one]
    have hcard_le : (V_fin lam).card ≤
        ({x : BTNorm (a := a) π | ∃ i ∈ O_open, x = i • (tU • btP π 1 (fun _ => 0))}).ncard := by
      have h1 := Set.ncard_le_ncard_of_injOn _ hmaps hinj_map hmult_part.1
      rwa [Set.ncard_coe_finset] at h1
    have hmul_le : ((V_fin lam).card : ENNReal) * ξ (J_lam lam) ≤ ξ (O_open : Set Mˣ) := by
      calc ((V_fin lam).card : ENNReal) * ξ (J_lam lam)
          ≤ ({x : BTNorm (a := a) π | ∃ i ∈ O_open, x = i • (tU • btP π 1 (fun _ => 0))}).ncard *
              ξ {g : Mˣ | g ∈ O_open ∧ tU⁻¹ * g * tU ∈ I₁} :=
            mul_le_mul' (Nat.cast_le.mpr hcard_le) (measure_mono hJ_sub_A)
        _ ≤ ξ (O_open : Set Mˣ) := hmult_part.2.2.2.2.1
    exact ⟨hJ_pos, hJ_lt, hmul_le⟩
  -- Step 3: Define `F_C`, `w_idx`, and `g_C` for `HcWeightedShellTailsAndCutoffConvergence` Part 3!
  let F_C : Option NNReal → M → ℂ := fun τ X => if X ∈ C then family τ X else 0
  let w_idx : ℕ → ℕ → ℝ := fun _ a_idx => (ξ (J_lam (lamOfIdx a_idx))).toReal
  let V_act : Option NNReal → (Fin a → ℤ) → Finset ℕ := fun τ lam =>
    match τ with
    | none => V_fin lam
    | some H => (V_fin lam).filter (fun v => ht v ≤ (H : ℝ))
  let g_C : Option NNReal → ℕ → ℕ → unitOSubgroup F a × M → ℂ := fun τ _ a_idx p =>
    if p.2 ∈ C then
      let lam := lamOfIdx a_idx
      ∑ v ∈ V_act τ lam,
        W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne lam)⁻¹ : M) *
          (↑(p.1 : Mˣ)⁻¹ : M) * p.2 * ((p.1 : Mˣ) : M) * (diagZpowUnit hπ_ne lam : M)))
    else 0
  -- Uniform finite-test amplitude cap `M_W`!
  let M_W : ℝ := 1 + ∑ l : Fin p4.N, ‖W (p4.test l)‖
  have hMW_pos : 0 < M_W := by
    dsimp only [M_W]; linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => norm_nonneg (W (p4.test l))]
  have hW_tpl_le : ∀ (v : ℕ) (k : unitOSubgroup F a) (X : M), X ∈ C →
      ‖W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
        (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M)))‖ ≤ M_W := by
    intro v k X hXC
    by_cases h0 : W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
        (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M))) = 0
    · rw [h0, norm_zero]; exact hMW_pos.le
    · have hK' := p4.heq55 hπ_ne W hWinv v k X (hC_sub hXC) h0
      obtain ⟨l, hl⟩ := p4.htest_cov (p4.idx v) _ hK'
      rw [hl]
      have h1 : ‖W (p4.test l)‖ ≤ ∑ r : Fin p4.N, ‖W (p4.test r)‖ :=
        Finset.single_le_sum (fun r _ => norm_nonneg _) (Finset.mem_univ l)
      dsimp only [M_W]; linarith
  -- Continuity & measurability of `F_C` and `g_C`!
  have hW_b_lc : ∀ b : LocallyConstant M ℂ, HasCompactSupport (b : M → ℂ) →
      IsLocallyConstant (fun X : M => W (b * χ X)) := fun b hb => by
    have h1 := Conjectures.EdgePublic.HcFiniteTestAveragesAndEscapingFrequency.{0, _, 0, 0, 0, 0, 0, 0}.2.1
      F a ψ χ hψ_lc hψ0 hψ_add hχ b hb
    obtain ⟨_, _, _, hcov⟩ := h1
    exact (hcov ∅ isCompact_empty).choose_spec.choose_spec.choose_spec.2.2 W |>.1
  have hF_meas : ∀ τ : Option NNReal, Measurable (F_C τ) := by
    intro τ
    cases τ with
    | none => exact hT_meas.indicator hC_meas
    | some H => exact (hW_b_lc (p4.cut H) (p4.hcut H).1).continuous.measurable.indicator hC_meas
  have hg_meas : ∀ τ n a_idx, Measurable (g_C τ n a_idx) := by
    intro τ n a_idx
    have : BorelSpace (unitOSubgroup F a × M) := Prod.borelSpace
    have hcont_sum : Continuous (fun p : unitOSubgroup F a × M =>
        let lam := lamOfIdx a_idx
        ∑ v ∈ V_act τ lam,
          W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne lam)⁻¹ : M) *
            (↑(p.1 : Mˣ)⁻¹ : M) * p.2 * ((p.1 : Mˣ) : M) * (diagZpowUnit hπ_ne lam : M)))) := by
      refine continuous_sum_finset _ _ fun v _ => ?_
      have hlc := (hW_b_lc (p4.tpl (p4.idx v)) (p4.htpl_supp (p4.idx v))).continuous
      have hc1 : Continuous (fun p : unitOSubgroup F a × M => (↑(p.1 : Mˣ)⁻¹ : M)) :=
        Units.continuous_coe_inv.comp (continuous_subtype_val.comp continuous_fst)
      have hc2 : Continuous (fun p : unitOSubgroup F a × M => ((p.1 : Mˣ) : M)) :=
        Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
      exact hlc.comp ((((continuous_const.mul hc1).mul continuous_snd).mul hc2).mul continuous_const)
    have hset : MeasurableSet (Set.univ ×ˢ C : Set (unitOSubgroup F a × M)) :=
      MeasurableSet.univ.prod hC_meas
    have heq : g_C τ n a_idx = Set.indicator (Set.univ ×ˢ C) (fun p : unitOSubgroup F a × M =>
        let lam := lamOfIdx a_idx
        ∑ v ∈ V_act τ lam,
          W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne lam)⁻¹ : M) *
            (↑(p.1 : Mˣ)⁻¹ : M) * p.2 * ((p.1 : Mˣ) : M) * (diagZpowUnit hπ_ne lam : M)))) := by
      ext ⟨k, X⟩; simp [g_C, Set.indicator]
    rw [heq]
    exact hcont_sum.measurable.indicator hset
  -- Step 4: Verify ALL hypotheses of `HcWeightedShellTailsAndCutoffConvergence` Part 3!
  have hw_pos : ∀ n a_idx, a_idx ∈ A_idx n → 0 < w_idx n a_idx := fun _ a_idx _ =>
    ENNReal.toReal_pos (hJ_pos_lt (lamOfIdx a_idx)).1.ne' (hJ_pos_lt (lamOfIdx a_idx)).2.1.ne
  -- Sublevel measure bound `μC {X | n ≤ valD X}` from Clause 2 at `lam = 0`!
  have hsublevel_C : ∃ B_sub : ℝ, 0 < B_sub ∧ ∀ n : ℕ,
      μC {X : M | ((n : ℤ) : WithTop ℤ) ≤ valD π hval X} ≤
        ENNReal.ofReal (B_sub * q ^ (-(1 / (d : ℝ)) * (n : ℝ))) := by
    have h0 := hCc2 (fun _ => 0)
    have hdiag0 : (Matrix.diagonal (fun _ : Fin a => π ^ (0 : ℤ))) = (1 : M) := by
      ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]; simp
    have hinv1 : (1 : M)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one (1 : M))
    have hbox0 : {Z : M | ∀ i j, ‖Z i j‖ ≤ q ^ (p4.B_box : ℝ) ∧
        ‖((Matrix.diagonal (fun _ : Fin a => π ^ (0 : ℤ)))⁻¹ * Z *
          Matrix.diagonal (fun _ : Fin a => π ^ (0 : ℤ))) i j‖ ≤ q ^ (p4.B_box : ℝ)} =
        ballM q (p4.B_box : ℤ) := by
      ext Z
      rw [hdiag0, hinv1]
      change (∀ i j, ‖Z i j‖ ≤ q ^ (p4.B_box : ℝ) ∧ ‖(1 * Z * 1) i j‖ ≤ q ^ (p4.B_box : ℝ)) ↔
        (∀ i j, ‖Z i j‖ ≤ q ^ ((p4.B_box : ℤ) : ℝ))
      simp
    have hJ0 : {g : Mˣ | g ∈ I₁.toSubgroup ∧ ∀ i j,
        ‖((Matrix.diagonal (fun _ : Fin a => π ^ (0 : ℤ)))⁻¹ * ((g : M) - 1) *
          Matrix.diagonal (fun _ : Fin a => π ^ (0 : ℤ))) i j‖ ≤ q ^ (-((1 : ℕ) : ℝ))} = (I₁ : Set Mˣ) := by
      ext g
      rw [hdiag0, hinv1]
      change (g ∈ I₁.toSubgroup ∧ ∀ i j, ‖(1 * ((g : M) - 1) * 1) i j‖ ≤ q ^ (-((1 : ℕ) : ℝ))) ↔ g ∈ I₁
      simp only [one_mul, mul_one, Nat.cast_one, OpenSubgroup.mem_toSubgroup, hI1_mem, and_self]
    refine ⟨C_c2, hCc2_pos, fun n => ?_⟩
    rw [Measure.restrict_apply' hC_meas]
    have hsub : {X : M | ((n : ℤ) : WithTop ℤ) ≤ valD π hval X} ∩ C ⊆
        ballM q (p4.B_box : ℤ) ∩ {Z : M | ‖discD Z‖ ≤ q ^ (-(n : ℝ))} := by
      rintro X ⟨hXv, hXC⟩
      refine ⟨fun i j => by rw [Real.rpow_intCast]; simpa [Real.rpow_natCast] using p4.hC_box X (hC_sub hXC) i j, ?_⟩
      have h1 := (coe_le_valD_iff hq hπq hval X (n : ℤ)).mp hXv
      simpa using h1
    have hsp := h0.2.2 n
    rw [hbox0, hJ0, hξ_I1, mul_one] at hsp
    have h1 := (measure_mono hsub).trans hsp
    have hexp : -(1 / (d : ℝ)) * (n : ℝ) = -(n : ℝ) / ((a * (a - 1) : ℕ) : ℝ) := by
      dsimp only [d]; ring
    rw [hexp]
    exact h1
  obtain ⟨B_sub, hB_sub_pos, hmeas_sub⟩ := hsublevel_C
  -- Orbit grouping identity for `F_C τ X` whenever `X ∈ C` and `valD X ≤ n`!
  have hgroup : ∀ (τ : Option NNReal) (n : ℕ) (X : M), X ∈ C → valD π hval X ≤ ((n : ℤ) : WithTop ℤ) →
      F_C τ X = ∑ a_idx ∈ A_idx n,
        @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO (fun k => g_C τ n a_idx (k, X)) := by
    intro τ n X hXC hXv
    have hDX : q ^ (-(n : ℝ)) ≤ ‖discD X‖ := by
      simpa using (valD_le_coe_iff hq hπq hval X (n : ℤ)).mp hXv
    have hsum_eq_H : ∀ (H : NNReal),
        (∀ v : ℕ, @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
          (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
            (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M)))) ≠ 0 →
          ht v ≤ (H : ℝ) → v ∈ (hfin H).toFinset) →
        ∀ (S_act : (Fin a → ℤ) → Finset ℕ),
        (∀ lam v, v ∈ S_act lam → p4.lam v = lam) →
        (∀ v : ℕ, @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
          (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
            (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M)))) ≠ 0 →
          (v ∈ (hfin H).toFinset ↔ v ∈ S_act (p4.lam v))) →
        W (p4.cut H * χ X) = ∑ a_idx ∈ A_idx n,
          @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
            (fun k => ∑ v ∈ S_act (lamOfIdx a_idx),
              W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (lamOfIdx a_idx))⁻¹ : M) *
                (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (lamOfIdx a_idx) : M)))) := by
      intro H _ S_act hS_lam hS_iff
      rw [p4.heq54 hπ_ne W hWinv H X]
      have hcomm : ∀ a_idx ∈ A_idx n,
          @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
            (fun k => ∑ v ∈ S_act (lamOfIdx a_idx),
              W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (lamOfIdx a_idx))⁻¹ : M) *
                (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (lamOfIdx a_idx) : M)))) =
          ∑ v ∈ S_act (lamOfIdx a_idx),
            @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
              (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
                (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M)))) := by
        intro a_idx _
        rw [integral_finset_sum_c]
        · refine Finset.sum_congr rfl fun v hv => ?_
          rw [hS_lam _ v hv]
        · intro v _
          have hlc := (hW_b_lc (p4.tpl (p4.idx v)) (p4.htpl_supp (p4.idx v))).continuous
          have hc1 : Continuous (fun k : unitOSubgroup F a => (↑(k : Mˣ)⁻¹ : M)) :=
            Units.continuous_coe_inv.comp continuous_subtype_val
          have hc2 : Continuous (fun k : unitOSubgroup F a => ((k : Mˣ) : M)) :=
            Units.continuous_val.comp continuous_subtype_val
          exact (hlc.comp ((((continuous_const.mul hc1).mul continuous_const).mul hc2).mul continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [Finset.sum_congr rfl hcomm]
      let φ : ℕ → ℂ := fun v => @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
        (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
          (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M))))
      have hdisj : Set.PairwiseDisjoint (A_idx n : Set ℕ) (fun a_idx => S_act (lamOfIdx a_idx)) := by
        intro a₁ ha₁ a₂ ha₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        apply hne
        obtain ⟨ns₁, _, rfl⟩ := Finset.mem_image.mp ha₁
        obtain ⟨ns₂, _, rfl⟩ := Finset.mem_image.mp ha₂
        have hlam1 : p4.lam v = lamOfGaps ns₁ := by
          have := hS_lam _ v hv₁
          simpa [lamOfIdx, Encodable.encodek] using this
        have hlam2 : p4.lam v = lamOfGaps ns₂ := by
          have := hS_lam _ v hv₂
          simpa [lamOfIdx, Encodable.encodek] using this
        have hns : ns₁ = ns₂ := by
          ext k
          have hgap1 : lamOfGaps ns₁ ⟨k.val, by omega⟩ - lamOfGaps ns₁ ⟨k.val + 1, by omega⟩ = (ns₁ k : ℤ) := by
            dsimp only [lamOfGaps]
            have hfilt : Finset.univ.filter (fun l : Fin (a - 1) => k.val ≤ l.val) =
                insert k (Finset.univ.filter (fun l : Fin (a - 1) => k.val + 1 ≤ l.val)) := by
              ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
            rw [hfilt, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)]
            ring
          have hgap2 : lamOfGaps ns₂ ⟨k.val, by omega⟩ - lamOfGaps ns₂ ⟨k.val + 1, by omega⟩ = (ns₂ k : ℤ) := by
            dsimp only [lamOfGaps]
            have hfilt : Finset.univ.filter (fun l : Fin (a - 1) => k.val ≤ l.val) =
                insert k (Finset.univ.filter (fun l : Fin (a - 1) => k.val + 1 ≤ l.val)) := by
              ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
            rw [hfilt, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)]
            ring
          have heq_l : lamOfGaps ns₁ = lamOfGaps ns₂ := hlam1.symm.trans hlam2
          have : (ns₁ k : ℤ) = (ns₂ k : ℤ) := by rw [← hgap1, ← hgap2, heq_l]
          exact_mod_cast this
        rw [hns]
      rw [← Finset.sum_biUnion hdisj]
      refine Finset.sum_bij_ne_zero (fun v _ _ => v) (fun v hv hφ => ?_) (fun _ _ _ _ _ _ h => h)
        (fun v hv hφ => ⟨v, ?_, hφ, rfl⟩) (fun _ _ _ => rfl)
      · have hact := (p5a.hactive hπ_ne ha W hWinv n X (hC_sub hXC) hDX v hφ).1
        have hmem_box : gapsOfLam (p4.lam v) ∈ GapBox n := by
          rw [Fintype.mem_piFinset]
          intro k; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hact k))
        have hmem_A : Encodable.encode (gapsOfLam (p4.lam v)) ∈ A_idx n :=
          Finset.mem_image.mpr ⟨gapsOfLam (p4.lam v), hmem_box, rfl⟩
        have hlam_eq : lamOfIdx (Encodable.encode (gapsOfLam (p4.lam v))) = p4.lam v := by
          simp only [lamOfIdx, Encodable.encodek]
          exact lamOfGaps_gapsOfLam ha (p4.lam v) (p4.hlam_anti v) (p4.hlam_last ha0 v)
        refine Finset.mem_biUnion.mpr ⟨Encodable.encode (gapsOfLam (p4.lam v)), hmem_A, ?_⟩
        rw [hlam_eq]
        exact (hS_iff v hφ).mp hv
      · obtain ⟨a_idx, _, hvS⟩ := Finset.mem_biUnion.mp hv
        rw [← hS_lam _ v hvS] at hvS
        exact (hS_iff v hφ).mpr hvS
    cases τ with
    | some H =>
      simp only [F_C, family, hXC, ↓reduceIte, g_C]
      refine hsum_eq_H H (fun v _ hle => (Set.Finite.mem_toFinset (hfin H)).mpr hle)
        (V_act (some H)) (fun lam v hv => (Set.Finite.mem_toFinset (hV_fin_set lam)).mp (Finset.mem_filter.mp hv).1)
        (fun v _ => ?_)
      simp only [V_act, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨(Set.Finite.mem_toFinset (hV_fin_set (p4.lam v))).mpr rfl, h⟩, fun h => h.2⟩
    | none =>
      let H_n : NNReal := ⟨((c * (n + 1) : ℕ) : ℝ), Nat.cast_nonneg _⟩
      have hT_eq : T X = W (p4.cut H_n * χ X) := (hT_stab n H_n X hXC hDX le_rfl).symm
      simp only [F_C, family, hXC, ↓reduceIte, g_C, hT_eq]
      refine hsum_eq_H H_n (fun v _ hle => (Set.Finite.mem_toFinset (hfin H_n)).mpr hle)
        (V_act none) (fun lam v hv => (Set.Finite.mem_toFinset (hV_fin_set lam)).mp hv)
        (fun v hφ => ?_)
      have hht_le : ht v ≤ (H_n : ℝ) := by
        have h1 := (p5a.hactive hπ_ne ha W hWinv n X (hC_sub hXC) hDX v hφ).2.1
        have h2 : ((p5a.c_stab * (n + 1) : ℕ) : ℝ) ≤ ((c * (n + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_right (n + 1) hc_stab
        exact h1.trans h2
      simp only [V_act, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun _ => (Set.Finite.mem_toFinset (hV_fin_set (p4.lam v))).mpr rfl, fun _ => hht_le⟩
  -- Pointwise norm bound on `g_C` (`gb`)!
  let B_gb : ℝ := (ξ (O_open : Set Mˣ)).toReal * M_W
  have hBgb_pos : 0 < B_gb := mul_pos (ENNReal.toReal_pos hξ_O_pos.ne' hξ_O_lt.ne) hMW_pos
  have hgb : ∀ τ n a_idx, a_idx ∈ A_idx n → ∀ k X,
      ‖g_C τ n a_idx (k, X)‖ ≤ B_gb / w_idx n a_idx := by
    intro τ n a_idx _ k X
    by_cases hXC : X ∈ C
    · simp only [g_C, hXC, ↓reduceIte]
      let lam := lamOfIdx a_idx
      have h1 : ‖∑ v ∈ V_act τ lam,
          W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne lam)⁻¹ : M) *
            (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne lam : M)))‖ ≤
          ((V_act τ lam).card : ℝ) * M_W := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ v ∈ V_act τ lam,
              ‖W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne lam)⁻¹ : M) *
                (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne lam : M)))‖
            ≤ ∑ _v ∈ V_act τ lam, M_W := Finset.sum_le_sum fun v hv => by
              have hlam_v : p4.lam v = lam := by
                cases τ with
                | none => exact (Set.Finite.mem_toFinset (hV_fin_set lam)).mp hv
                | some H => exact (Set.Finite.mem_toFinset (hV_fin_set lam)).mp (Finset.mem_filter.mp hv).1
              rw [← hlam_v]
              exact hW_tpl_le v k X hXC
          _ = ((V_act τ lam).card : ℝ) * M_W := by simp
      have hcard_sub : (V_act τ lam).card ≤ (V_fin lam).card := by
        cases τ with
        | none => exact le_rfl
        | some H => exact Finset.card_filter_le _ _
      have hmult_R : ((V_fin lam).card : ℝ) * w_idx n a_idx ≤ (ξ (O_open : Set Mˣ)).toReal := by
        have hm := (hJ_pos_lt lam).2.2
        have h1 := ENNReal.toReal_mono hξ_O_lt.ne hm
        rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
      have hw0 : 0 < w_idx n a_idx := ENNReal.toReal_pos (hJ_pos_lt lam).1.ne' (hJ_pos_lt lam).2.1.ne
      have hcard_div : ((V_fin lam).card : ℝ) ≤ (ξ (O_open : Set Mˣ)).toReal / w_idx n a_idx :=
        (le_div_iff₀ hw0).mpr hmult_R
      calc ‖∑ v ∈ V_act τ lam, _‖ ≤ ((V_act τ lam).card : ℝ) * M_W := h1
        _ ≤ ((V_fin lam).card : ℝ) * M_W := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_sub) hMW_pos.le
        _ ≤ ((ξ (O_open : Set Mˣ)).toReal / w_idx n a_idx) * M_W :=
          mul_le_mul_of_nonneg_right hcard_div hMW_pos.le
        _ = B_gb / w_idx n a_idx := by dsimp only [B_gb]; ring
    · simp only [g_C, hXC, ↓reduceIte, norm_zero]
      exact div_nonneg hBgb_pos.le (ENNReal.toReal_nonneg)
  -- Support measure bound on `g_C` (`gv`) via `mu_conj_unitO_eq_self` + Clause 2!
  have hgv : ∀ τ n a_idx, a_idx ∈ A_idx n → ∀ k : unitOSubgroup F a,
      μC {X : M | valD π hval X = ((n : ℤ) : WithTop ℤ) ∧ g_C τ n a_idx (k, X) ≠ 0} ≤
        ENNReal.ofReal (C_c2 * q ^ (-(1 / (d : ℝ)) * (n : ℝ)) * w_idx n a_idx) := by
    intro τ n a_idx _ k
    let lam := lamOfIdx a_idx
    let t : M := Matrix.diagonal (fun i => π ^ (lam i))
    let tU : Mˣ := diagZpowUnit hπ_ne lam
    have ht_inv : t⁻¹ = (↑tU⁻¹ : M) := Matrix.inv_eq_right_inv (Units.mul_inv tU)
    let box_l : Set M := {Z : M | ∀ i j, ‖Z i j‖ ≤ q ^ (p4.B_box : ℝ) ∧ ‖(t⁻¹ * Z * t) i j‖ ≤ q ^ (p4.B_box : ℝ)}
    let S_box : Set M := box_l ∩ {Z : M | ‖discD Z‖ ≤ q ^ (-(n : ℝ))}
    have hS_meas : MeasurableSet S_box := by
      have hbox_cl : IsClosed box_l := by
        have heq : box_l = ⋂ p : Fin a × Fin a,
            ({Z : M | ‖Z p.1 p.2‖ ≤ q ^ (p4.B_box : ℝ)} ∩
             {Z : M | ‖(t⁻¹ * Z * t) p.1 p.2‖ ≤ q ^ (p4.B_box : ℝ)}) := by
          ext Z; simp [box_l, forall_and]
        rw [heq]
        refine isClosed_iInter fun p => ?_
        have hM : Continuous (fun Z : M => t⁻¹ * Z * t) :=
          (continuous_const.mul continuous_id).mul continuous_const
        exact (isClosed_le (((continuous_apply p.2).comp (continuous_apply p.1)).norm)
          continuous_const).inter (isClosed_le
            (((continuous_apply p.2).comp ((continuous_apply p.1).comp hM)).norm) continuous_const)
      exact hbox_cl.measurableSet.inter (isClosed_le continuous_discD.norm continuous_const).measurableSet
    have hsub : {X : M | valD π hval X = ((n : ℤ) : WithTop ℤ) ∧ g_C τ n a_idx (k, X) ≠ 0} ∩ C ⊆
        (fun X : M => (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M)) ⁻¹' S_box := by
      rintro X ⟨⟨hXv, hne⟩, hXC⟩
      simp only [g_C, hXC, ↓reduceIte] at hne
      obtain ⟨v, hv_act, hv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hlam_v : p4.lam v = lam := by
        cases τ with
        | none => exact (Set.Finite.mem_toFinset (hV_fin_set lam)).mp hv_act
        | some H => exact (Set.Finite.mem_toFinset (hV_fin_set lam)).mp (Finset.mem_filter.mp hv_act).1
      have hY_K' : (↑tU⁻¹ : M) * (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (tU : M) ∈ p4.K' := by
        have h1 := p4.heq55 hπ_ne W hWinv v k X (hC_sub hXC)
        rw [hlam_v] at h1
        exact h1 hv_ne
      refine ⟨fun i j => ⟨?_, ?_⟩, ?_⟩
      · exact norm_conj_unitO_le k (Real.rpow_nonneg hq0.le _) (p4.hC_box X (hC_sub hXC)) i j
      · have hconj : t⁻¹ * ((↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M)) * t =
            (↑tU⁻¹ : M) * (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (tU : M) := by
          rw [ht_inv]; simp only [mul_assoc]; rfl
        rw [hconj]
        exact p4.hK'_box _ hY_K' i j
      · have hconjD : discD ((↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M)) = discD X := by
          have h := discD_conj (k : Mˣ)⁻¹ X
          simpa using h
        change ‖discD ((↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M))‖ ≤ q ^ (-(n : ℝ))
        rw [hconjD]
        have heqD := (valD_eq_coe_iff hq hπq hval X (n : ℤ)).mp hXv
        simpa using heqD.le
    rw [Measure.restrict_apply' hC_meas]
    have hcont_c : Continuous (fun X : M => (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M)) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hinv_m : μ ((fun X : M => (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M)) ⁻¹' S_box) = μ S_box := by
      have hmap := mu_conj_unitO_eq_self μ k
      have h1 := congrArg (fun m : Measure M => m S_box) hmap
      rwa [Measure.map_apply hcont_c.measurable hS_meas] at h1
    calc μ ({X : M | valD π hval X = ((n : ℤ) : WithTop ℤ) ∧ g_C τ n a_idx (k, X) ≠ 0} ∩ C)
        ≤ μ ((fun X : M => (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M)) ⁻¹' S_box) := measure_mono hsub
      _ = μ S_box := hinv_m
      _ ≤ ENNReal.ofReal (C_c2 * q ^ (-(n : ℝ) / (d : ℝ))) * ξ (J_lam lam) := (hCc2 lam).2.2 n
      _ = ENNReal.ofReal (C_c2 * q ^ (-(1 / (d : ℝ)) * (n : ℝ)) * w_idx n a_idx) := by
          have hexp : -(n : ℝ) / (d : ℝ) = -(1 / (d : ℝ)) * (n : ℝ) := by ring
          have hw_eq : w_idx n a_idx = (ξ (J_lam lam)).toReal := rfl
          rw [hw_eq, hexp]
          conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hJ_pos_lt lam).2.1.ne]
  -- Pointwise cap on `F_C τ X` (`cap`) for `valD X ≤ n`!
  let B_cap : ℝ := C_card * B_gb * C_c2 * q ^ p5a.C_σ
  have hBcap_pos : 0 < B_cap := by
    dsimp only [B_cap]; positivity
  have hcap : ∀ τ (n : ℕ) (X : M), valD π hval X ≤ ((n : ℤ) : WithTop ℤ) →
      ‖F_C τ X‖ ≤ B_cap * (1 + (n : ℝ)) ^ (a - 1) * q ^ (σ * (n : ℝ)) := by
    intro τ n X hXv
    by_cases hXC : X ∈ C
    · have hDX : q ^ (-(n : ℝ)) ≤ ‖discD X‖ := by
        simpa using (valD_le_coe_iff hq hπq hval X (n : ℤ)).mp hXv
      rw [hgroup τ n X hXC hXv]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ a_idx ∈ A_idx n,
          ‖@MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
            (fun k => g_C τ n a_idx (k, X))‖ ≤ B_gb * C_c2 * q ^ p5a.C_σ * q ^ (σ * (n : ℝ)) := by
        intro a_idx ha_idx
        by_cases h0 : @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
            (fun k => g_C τ n a_idx (k, X)) = 0
        · rw [h0, norm_zero]; positivity
        · -- Some `v ∈ V_act τ lam` has nonzero `μO`-integral, so `p5a.hactive` bounds `S(lam)`!
          let lam := lamOfIdx a_idx
          have hex_v : ∃ v ∈ V_act τ lam,
              @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
                (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
                  (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M)))) ≠ 0 := by
            by_contra hall0; push Not at hall0
            apply h0
            have hcomm : @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
                (fun k => g_C τ n a_idx (k, X)) =
                ∑ v ∈ V_act τ lam, @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
                  (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
                    (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M)))) := by
              simp only [g_C, hXC, ↓reduceIte]
              rw [integral_finset_sum_c]
              · refine Finset.sum_congr rfl fun v hv => ?_
                have hlam_v : p4.lam v = lam := by
                  cases τ with
                  | none => exact (Set.Finite.mem_toFinset (hV_fin_set lam)).mp hv
                  | some H => exact (Set.Finite.mem_toFinset (hV_fin_set lam)).mp (Finset.mem_filter.mp hv).1
                rw [hlam_v]
              · intro v _
                have hlc := (hW_b_lc (p4.tpl (p4.idx v)) (p4.htpl_supp (p4.idx v))).continuous
                have hc1 : Continuous (fun k : unitOSubgroup F a => (↑(k : Mˣ)⁻¹ : M)) :=
                  Units.continuous_coe_inv.comp continuous_subtype_val
                have hc2 : Continuous (fun k : unitOSubgroup F a => ((k : Mˣ) : M)) :=
                  Units.continuous_val.comp continuous_subtype_val
                exact (hlc.comp ((((continuous_const.mul hc1).mul continuous_const).mul hc2).mul continuous_const)).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
            rw [hcomm]
            exact Finset.sum_eq_zero hall0
          obtain ⟨v, hv_act, hv_ne⟩ := hex_v
          have hlam_v : p4.lam v = lam := by
            cases τ with
            | none => exact (Set.Finite.mem_toFinset (hV_fin_set lam)).mp hv_act
            | some H => exact (Set.Finite.mem_toFinset (hV_fin_set lam)).mp (Finset.mem_filter.mp hv_act).1
          have hS_le : (∑ i : Fin a, ∑ j ∈ Finset.univ.filter (fun j : Fin a => i < j),
              ((|lam i - lam j| : ℤ) : ℝ)) ≤ σ * (n : ℝ) + p5a.C_σ := by
            rw [← hlam_v]
            exact (p5a.hactive hπ_ne ha W hWinv n X (hC_sub hXC) hDX v hv_ne).2.2
          have hbox_le := (hCc2 lam).2.1
          rw [(hCc2 lam).1] at hbox_le
          have hbox_R : q ^ (((p4.B_box * a * a : ℕ) : ℝ) -
              ∑ i : Fin a, ∑ j ∈ Finset.univ.filter (fun j : Fin a => i < j),
                ((|lam i - lam j| : ℤ) : ℝ)) ≤ C_c2 * w_idx n a_idx := by
            have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hJ_pos_lt lam).2.1.ne) hbox_le
            rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hq0.le _), ENNReal.toReal_mul,
              ENNReal.toReal_ofReal hCc2_pos.le] at h1
            exact h1
          have hw0 : 0 < w_idx n a_idx := hw_pos n a_idx ha_idx
          have hinv_w : (w_idx n a_idx)⁻¹ ≤ C_c2 * q ^ (σ * (n : ℝ) + p5a.C_σ) := by
            have hq_ge : q ^ (-(σ * (n : ℝ) + p5a.C_σ)) ≤
                q ^ (((p4.B_box * a * a : ℕ) : ℝ) -
                  ∑ i : Fin a, ∑ j ∈ Finset.univ.filter (fun j : Fin a => i < j),
                    ((|lam i - lam j| : ℤ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hq.le (by linarith [Nat.cast_nonneg (α := ℝ) (p4.B_box * a * a)])
            have h1 : q ^ (-(σ * (n : ℝ) + p5a.C_σ)) ≤ C_c2 * w_idx n a_idx := hq_ge.trans hbox_R
            have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hq0.le (σ * (n : ℝ) + p5a.C_σ))
            rw [← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero] at h2
            exact (inv_le_iff_one_le_mul₀ hw0).mpr (by linarith)
          have hint_le : ‖@MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
              (fun k => g_C τ n a_idx (k, X))‖ ≤ B_gb / w_idx n a_idx := by
            refine (norm_integral_le_integral_norm _).trans ?_
            have hcont : Continuous (fun k : unitOSubgroup F a => ‖g_C τ n a_idx (k, X)‖) := by
              simp only [g_C, hXC, ↓reduceIte]
              refine (continuous_sum_finset _ _ fun u _ => ?_).norm
              have hlc := (hW_b_lc (p4.tpl (p4.idx u)) (p4.htpl_supp (p4.idx u))).continuous
              have hc1 : Continuous (fun k : unitOSubgroup F a => (↑(k : Mˣ)⁻¹ : M)) :=
                Units.continuous_coe_inv.comp continuous_subtype_val
              have hc2 : Continuous (fun k : unitOSubgroup F a => ((k : Mˣ) : M)) :=
                Units.continuous_val.comp continuous_subtype_val
              exact hlc.comp ((((continuous_const.mul hc1).mul continuous_const).mul hc2).mul continuous_const)
            calc (∫ k : unitOSubgroup F a, ‖g_C τ n a_idx (k, X)‖ ∂p4.μO)
                ≤ ∫ _k : unitOSubgroup F a, (B_gb / w_idx n a_idx) ∂p4.μO :=
                  integral_mono (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                    (integrable_const _) (fun k => hgb τ n a_idx ha_idx k X)
              _ = B_gb / w_idx n a_idx := by simp
          calc ‖∫ k : unitOSubgroup F a, g_C τ n a_idx (k, X) ∂p4.μO‖
              ≤ B_gb / w_idx n a_idx := hint_le
            _ = B_gb * (w_idx n a_idx)⁻¹ := div_eq_mul_inv _ _
            _ ≤ B_gb * (C_c2 * q ^ (σ * (n : ℝ) + p5a.C_σ)) :=
              mul_le_mul_of_nonneg_left hinv_w hBgb_pos.le
            _ = B_gb * C_c2 * q ^ p5a.C_σ * q ^ (σ * (n : ℝ)) := by
              rw [Real.rpow_add hq0]; ring
      calc ∑ a_idx ∈ A_idx n, ‖∫ k : unitOSubgroup F a, g_C τ n a_idx (k, X) ∂p4.μO‖
          ≤ ∑ _a_idx ∈ A_idx n, (B_gb * C_c2 * q ^ p5a.C_σ * q ^ (σ * (n : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = ((A_idx n).card : ℝ) * (B_gb * C_c2 * q ^ p5a.C_σ * q ^ (σ * (n : ℝ))) := by simp
        _ ≤ (C_card * (1 + (n : ℝ)) ^ (a - 1)) * (B_gb * C_c2 * q ^ p5a.C_σ * q ^ (σ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (hA_card_le n) (by positivity)
        _ = B_cap * (1 + (n : ℝ)) ^ (a - 1) * q ^ (σ * (n : ℝ)) := by dsimp only [B_cap]; ring
    · simp only [F_C, hXC, ↓reduceIte, norm_zero]
      positivity
  -- Majorization hypothesis (`major`)!
  have hmajor : ∀ τ (n : ℕ) (X : M), valD π hval X = ((n : ℤ) : WithTop ℤ) →
      ENNReal.ofReal ‖F_C τ X‖ ≤
        ∑ a_idx ∈ A_idx n, ∫⁻ k : unitOSubgroup F a, ENNReal.ofReal ‖g_C τ n a_idx (k, X)‖ ∂p4.μO := by
    intro τ n X hXv
    by_cases hXC : X ∈ C
    · rw [hgroup τ n X hXC (le_of_eq hXv)]
      calc ENNReal.ofReal ‖∑ a_idx ∈ A_idx n, ∫ k : unitOSubgroup F a, g_C τ n a_idx (k, X) ∂p4.μO‖
          ≤ ENNReal.ofReal (∑ a_idx ∈ A_idx n, ‖∫ k : unitOSubgroup F a, g_C τ n a_idx (k, X) ∂p4.μO‖) :=
            ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
        _ = ∑ a_idx ∈ A_idx n, ENNReal.ofReal ‖∫ k : unitOSubgroup F a, g_C τ n a_idx (k, X) ∂p4.μO‖ :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _
        _ ≤ ∑ a_idx ∈ A_idx n, ∫⁻ k : unitOSubgroup F a, ENNReal.ofReal ‖g_C τ n a_idx (k, X)‖ ∂p4.μO := by
            refine Finset.sum_le_sum fun a_idx _ => ?_
            have hcont : Continuous (fun k : unitOSubgroup F a => ‖g_C τ n a_idx (k, X)‖) := by
              simp only [g_C, hXC, ↓reduceIte]
              refine (continuous_sum_finset _ _ fun u _ => ?_).norm
              have hlc := (hW_b_lc (p4.tpl (p4.idx u)) (p4.htpl_supp (p4.idx u))).continuous
              have hc1 : Continuous (fun k : unitOSubgroup F a => (↑(k : Mˣ)⁻¹ : M)) :=
                Units.continuous_coe_inv.comp continuous_subtype_val
              have hc2 : Continuous (fun k : unitOSubgroup F a => ((k : Mˣ) : M)) :=
                Units.continuous_val.comp continuous_subtype_val
              exact hlc.comp ((((continuous_const.mul hc1).mul continuous_const).mul hc2).mul continuous_const)
            have hint := hcont.integrable_of_hasCompactSupport (μ := p4.μO) (HasCompactSupport.of_compactSpace _)
            refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
            exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => norm_nonneg _))
    · simp only [F_C, hXC, ↓reduceIte, norm_zero, ENNReal.ofReal_zero]; exact bot_le
  -- Stabilization hypothesis (`fix`)!
  have hfix : ∀ (H : NNReal) (n : ℕ), (c : ℝ) * ((n : ℝ) + 1) ≤ (H : ℝ) →
      ∀ X : M, valD π hval X ≤ ((n : ℤ) : WithTop ℤ) → F_C (some H) X = F_C none X := by
    intro H n hH X hXv
    by_cases hXC : X ∈ C
    · simp only [F_C, family, hXC, ↓reduceIte]
      have hDX : q ^ (-(n : ℝ)) ≤ ‖discD X‖ := by
        simpa using (valD_le_coe_iff hq hπq hval X (n : ℤ)).mp hXv
      have hH' : ((c * (n + 1) : ℕ) : ℝ) ≤ (H : ℝ) := by push_cast; exact hH
      exact hT_stab n H X hXC hDX hH'
    · simp only [F_C, hXC, ↓reduceIte]
  -- Combine master `B_in` and call `HcWeightedShellTailsAndCutoffConvergence` Part 3 TWICE (`δ = 0` and `δ = ε`)!
  let B_in : ℝ := max (max B_sub C_card) (max B_gb (max C_c2 B_cap))
  have hBin_pos : 0 < B_in := lt_of_lt_of_le hB_sub_pos ((le_max_left _ _).trans (le_max_left _ _))
  have hBsub_le : B_sub ≤ B_in := (le_max_left _ _).trans (le_max_left _ _)
  have hCcard_le : C_card ≤ B_in := (le_max_right _ _).trans (le_max_left _ _)
  have hBgb_le : B_gb ≤ B_in := (le_max_left _ _).trans (le_max_right _ _)
  have hCc2_le : C_c2 ≤ B_in := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBcap_le : B_cap ≤ B_in := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcall : ∀ (δ : ℝ), 0 ≤ δ → δ + σ * ε < 1 / (d : ℝ) →
      let weightδ : M → ENNReal := fun X => if valD π hval X = ⊤ then 0 else
        ENNReal.ofReal (q ^ (δ * (((valD π hval X).untopD (0 : ℤ) : ℤ) : ℝ)))
      let gapδ : ℝ := 1 / (d : ℝ) - δ - σ * ε
      μC {X : M | valD π hval X = ⊤} = 0 ∧
      ∃ C_out : ℝ, 0 < C_out ∧
        (∀ τ (n : ℕ),
          ∫⁻ X in {X : M | valD π hval X = ((n : ℤ) : WithTop ℤ)}, ENNReal.ofReal ‖F_C τ X‖ ∂μC ≤
            ENNReal.ofReal (C_out * (1 + (n : ℝ)) ^ (a - 1) * q ^ (-(1 / (d : ℝ)) * (n : ℝ)))) ∧
        (∀ τ, ∫⁻ X : M, (ENNReal.ofReal ‖F_C τ X‖) ^ (1 + ε) * weightδ X ∂μC < ⊤) ∧
        (∀ H : NNReal, ∫⁻ X : M, (ENNReal.ofReal ‖F_C (some H) X - F_C none X‖) ^ (1 + ε) * weightδ X ∂μC ≤
            ENNReal.ofReal (C_out * q ^ (-(gapδ / (2 * (c : ℝ))) * (H : ℝ)))) := by
    intro δ hδ0 hδgap
    have hres := Conjectures.EdgePublic.HcWeightedShellTailsAndCutoffConvergence.2.2
      M (unitOSubgroup F a) μC p4.μO (valD π hval) (a - 1) q (1 / (d : ℝ)) σ (c : ℝ) B_in δ ε
      F_C A_idx w_idx g_C
      hq hκ_pos hσ_nn hδ0 hε_pos.le hδgap (Nat.cast_pos.mpr hc_pos) hBin_pos
      (measurableSet_valD_le hq hπq hval) hF_meas hg_meas
      (fun n => (hmeas_sub n).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBsub_le (by positivity))))
      (fun n => (hA_card_le n).trans (mul_le_mul_of_nonneg_right hCcard_le (by positivity)))
      hw_pos
      (fun τ n a_idx ha_idx k X _ => (hgb τ n a_idx ha_idx k X).trans
        (div_le_div_of_nonneg_right hBgb_le (hw_pos n a_idx ha_idx).le))
      (fun τ n a_idx ha_idx k => (hgv τ n a_idx ha_idx k).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCc2_le (by positivity))
          (hw_pos n a_idx ha_idx).le)))
      hmajor
      (fun τ n X hXv => (hcap τ n X hXv).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBcap_le (by positivity)) (by positivity)))
      hfix (fun _ => 0)
    obtain ⟨hnul, C_out, hCout0, hshell, _, hfin_int, htail, _⟩ := hres
    exact ⟨hnul, C_out, hCout0, hshell, hfin_int, htail⟩
  -- Call for `δ = 0` and `δ = ε`, and combine via `p5b_combine_two_weights`!
  obtain ⟨hnul, C0, hC0_pos, hshell0, hfin0, htail0⟩ := hcall 0 le_rfl (by linarith [hε_spec.2.2])
  obtain ⟨_, Cε, hCε_pos, _, hfinε, htailε⟩ := hcall ε hε_pos.le (by linarith [hε_spec.2.2])
  exact p5b_combine_two_weights ha hq hπq hval μ C hC_meas c hc_pos family F_C hF_meas
    (fun τ X hXC => by simp [F_C, hXC]) B_cap C0 Cε hBcap_pos hC0_pos hCε_pos hcap hnul hshell0 (hfin0 none) (hfinε none)
    htail0 htailε

omit [DecidableEq F] [IsUltrametricDist F] [ProperSpace F] [CompleteSpace F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
/-- Deduce `Integrable (T * f) μ` and `W (FT f) = ∫ X, T X * f X ∂μ` from `L^{1+ε}` boundedness
and `q^(-ρ * H)` tail convergence on a compact set `C' ⊇ tsupport f`! -/
lemma integrable_and_fourier_eq_of_L1_tail {a : ℕ} {q ε ρ B : ℝ}
    (hq : 1 < q) (hε : 0 < ε) (hρ : 0 < ρ) (hB : 0 < B)
    (μ : @Measure (Matrix (Fin a) (Fin a) F) (borel (Matrix (Fin a) (Fin a) F)))
    [hμ : @Measure.IsAddHaarMeasure (Matrix (Fin a) (Fin a) F) _ _ (borel (Matrix (Fin a) (Fin a) F)) μ]
    (χ : Matrix (Fin a) (Fin a) F → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (FT : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ]
          LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (W : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ)
    (cut : NNReal → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (hcut_supp : ∀ H, HasCompactSupport (cut H : Matrix (Fin a) (Fin a) F → ℂ))
    (hW_FT : ∀ (b f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ),
      HasCompactSupport (b : Matrix (Fin a) (Fin a) F → ℂ) →
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      W (b * FT f) = @MeasureTheory.integral _ _ _ _ (borel (Matrix (Fin a) (Fin a) F)) μ
        (fun X => W (b * χ X) * f X))
    (C' : Set (Matrix (Fin a) (Fin a) F)) (hC'_comp : IsCompact C')
    (f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (hf_supp : HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ))
    (hf_sub : tsupport (f : Matrix (Fin a) (Fin a) F → ℂ) ⊆ C')
    (hcut_stab : ∃ H₀ : NNReal, ∀ H : NNReal, H₀ ≤ H → W (cut H * FT f) = W (FT f))
    (T : Matrix (Fin a) (Fin a) F → ℂ)
    (hT_meas : @Measurable (Matrix (Fin a) (Fin a) F) ℂ (borel (Matrix (Fin a) (Fin a) F)) _ T)
    (hcut_meas : ∀ H : NNReal, @Measurable (Matrix (Fin a) (Fin a) F) ℂ (borel (Matrix (Fin a) (Fin a) F)) _
      (fun X => W (cut H * χ X)))
    (hL1p : @MeasureTheory.lintegral _ (borel (Matrix (Fin a) (Fin a) F))
      (@Measure.restrict _ (borel (Matrix (Fin a) (Fin a) F)) μ C')
      (fun X => (ENNReal.ofReal ‖T X‖) ^ (1 + ε)) ≤ ENNReal.ofReal B)
    (htail : ∀ H : NNReal, @MeasureTheory.lintegral _ (borel (Matrix (Fin a) (Fin a) F))
      (@Measure.restrict _ (borel (Matrix (Fin a) (Fin a) F)) μ C')
      (fun X => (ENNReal.ofReal ‖W (cut H * χ X) - T X‖) ^ (1 + ε)) ≤
        ENNReal.ofReal (B * q ^ (-ρ * (H : ℝ)))) :
    letI : MeasurableSpace (Matrix (Fin a) (Fin a) F) := borel (Matrix (Fin a) (Fin a) F)
    MeasureTheory.Integrable (fun X => T X * f X) μ ∧
    W (FT f) = ∫ X, T X * f X ∂μ := by
  classical
  let M := Matrix (Fin a) (Fin a) F
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hC'_meas : MeasurableSet C' := hC'_comp.isClosed.measurableSet
  have hμC'_lt : μ C' < ⊤ := hC'_comp.measure_lt_top
  obtain ⟨M_f, hMf_le⟩ := (hC'_comp.image f.continuous.norm).bddAbove
  let Mf : ℝ := max 1 M_f
  have hMf_pos : 0 < Mf := lt_of_lt_of_le zero_lt_one (le_max_left 1 M_f)
  have hf_le : ∀ X : M, ‖f X‖ ≤ Mf := fun X => by
    by_cases hX : X ∈ C'
    · exact (hMf_le ⟨X, hX, rfl⟩).trans (le_max_right 1 M_f)
    · have hf0 : f X = 0 := by
        by_contra hne; exact hX (hf_sub (subset_tsupport (f : M → ℂ) hne))
      rw [hf0, norm_zero]; exact hMf_pos.le
  have hf_out : ∀ X : M, X ∉ C' → f X = 0 := fun X hX => by
    by_contra hne; exact hX (hf_sub (subset_tsupport (f : M → ℂ) hne))
  -- Elementary bound `u ≤ δ + δ^(-ε) * u^(1+ε)` for all `u ≥ 0, δ > 0`!
  have hyoung : ∀ (u δ : ℝ), 0 ≤ u → 0 < δ → u ≤ δ + δ ^ (-ε) * u ^ (1 + ε) := fun u δ hu hδ => by
    by_cases hle : u ≤ δ
    · linarith [mul_nonneg (Real.rpow_nonneg hδ.le (-ε)) (Real.rpow_nonneg hu (1 + ε))]
    · push Not at hle
      have h1 : 1 ≤ u / δ := (one_le_div hδ).mpr hle.le
      have h2 : u / δ ≤ (u / δ) ^ (1 + ε) := by
        calc u / δ = (u / δ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (u / δ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      have h3 : u ≤ δ * (u / δ) ^ (1 + ε) := (div_le_iff₀ hδ).mp h2 |>.trans (by ring_nf; rfl)
      have h4 : δ * (u / δ) ^ (1 + ε) = δ ^ (-ε) * u ^ (1 + ε) := by
        rw [Real.div_rpow hu hδ.le]
        have hpow : δ / δ ^ (1 + ε) = δ ^ (-ε) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hδ.le]
          conv_lhs => arg 1; rw [← Real.rpow_one δ]
          rw [← Real.rpow_add hδ]; congr 1; ring
        calc δ * (u ^ (1 + ε) / δ ^ (1 + ε)) = (δ / δ ^ (1 + ε)) * u ^ (1 + ε) := by ring
          _ = δ ^ (-ε) * u ^ (1 + ε) := by rw [hpow]
      linarith
  -- Step 1: `Integrable (fun X => T X * f X) μ`!
  have hT_int_C' : ∫⁻ X in C', ENNReal.ofReal ‖T X‖ ∂μ < ⊤ := by
    have hpt : ∀ X : M, ENNReal.ofReal ‖T X‖ ≤ 1 + (ENNReal.ofReal ‖T X‖) ^ (1 + ε) := fun X => by
      have h1 := hyoung ‖T X‖ 1 (norm_nonneg _) zero_lt_one
      simp only [Real.one_rpow, one_mul] at h1
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ 1 + ε),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal h1
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_add_left measurable_const, lintegral_const, one_mul, Measure.restrict_apply_univ]
    exact ENNReal.add_lt_top.mpr ⟨hμC'_lt, hL1p.trans_lt ENNReal.ofReal_lt_top⟩
  have hTf_int : Integrable (fun X : M => T X * f X) μ := by
    refine ⟨(hT_meas.mul f.continuous.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hle : (∫⁻ X : M, ENNReal.ofReal ‖T X * f X‖ ∂μ) ≤
        ENNReal.ofReal Mf * ∫⁻ X in C', ENNReal.ofReal ‖T X‖ ∂μ := by
      have hind : (fun X : M => ENNReal.ofReal ‖T X * f X‖) ≤
          Set.indicator C' (fun X => ENNReal.ofReal Mf * ENNReal.ofReal ‖T X‖) := fun X => by
        by_cases hX : X ∈ C'
        · simp only [Set.indicator, hX, ↓reduceIte, norm_mul, ← ENNReal.ofReal_mul hMf_pos.le]
          exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hf_le X) (norm_nonneg _))
        · simp [Set.indicator, hX, hf_out X hX]
      refine (lintegral_mono hind).trans ?_
      rw [lintegral_indicator hC'_meas, lintegral_const_mul _ hT_meas.norm.ennreal_ofReal]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT_int_C')
  refine ⟨hTf_int, ?_⟩
  -- Step 2: `W (FT f) = ∫ X, T X * f X ∂μ` via `L^{1+ε} → 0` tail bound!
  obtain ⟨H₀, hH₀⟩ := hcut_stab
  have hdiff_zero : ‖W (FT f) - ∫ X : M, T X * f X ∂μ‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (norm_nonneg _)
    rw [zero_add]
    let K_tot : ℝ := Mf * ((μ C').toReal + B)
    have hKtot_pos : 0 < K_tot := mul_pos hMf_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hB)
    let rate : ℝ := ρ / (1 + ε)
    have hrate_pos : 0 < rate := div_pos hρ (by linarith)
    -- Pick `H ≥ H₀` large enough that `K_tot * q ^ (-rate * H) ≤ η`!
    obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (K_tot / η) (Real.one_lt_rpow hq hrate_pos)
    let H : NNReal := max H₀ (N₁ : NNReal)
    have hHH₀ : H₀ ≤ H := le_max_left _ _
    have hHN₁ : (N₁ : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_max_right H₀ (N₁ : NNReal)
    rw [← hH₀ H hHH₀, hW_FT (cut H) f (hcut_supp H) hf_supp]
    have hcut_int : Integrable (fun X : M => W (cut H * χ X) * f X) μ := by
      have hsub_int : Integrable (fun X : M => (W (cut H * χ X) - T X) * f X) μ := by
        refine ⟨(((hcut_meas H).sub hT_meas).mul f.continuous.measurable).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        have h1 : (∫⁻ X in C', ENNReal.ofReal ‖W (cut H * χ X) - T X‖ ∂μ) < ⊤ := by
          have hpt : ∀ X : M, ENNReal.ofReal ‖W (cut H * χ X) - T X‖ ≤
              1 + (ENNReal.ofReal ‖W (cut H * χ X) - T X‖) ^ (1 + ε) := fun X => by
            have hy := hyoung ‖W (cut H * χ X) - T X‖ 1 (norm_nonneg _) zero_lt_one
            simp only [Real.one_rpow, one_mul] at hy
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ 1 + ε),
              ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _)]
            exact ENNReal.ofReal_le_ofReal hy
          refine (lintegral_mono hpt).trans_lt ?_
          rw [lintegral_add_left measurable_const, lintegral_const, one_mul, Measure.restrict_apply_univ]
          exact ENNReal.add_lt_top.mpr ⟨hμC'_lt, (htail H).trans_lt ENNReal.ofReal_lt_top⟩
        have hle : (∫⁻ X : M, ENNReal.ofReal ‖(W (cut H * χ X) - T X) * f X‖ ∂μ) ≤
            ENNReal.ofReal Mf * ∫⁻ X in C', ENNReal.ofReal ‖W (cut H * χ X) - T X‖ ∂μ := by
          have hind : (fun X : M => ENNReal.ofReal ‖(W (cut H * χ X) - T X) * f X‖) ≤
              Set.indicator C' (fun X => ENNReal.ofReal Mf * ENNReal.ofReal ‖W (cut H * χ X) - T X‖) := fun X => by
            by_cases hX : X ∈ C'
            · simp only [Set.indicator, hX, ↓reduceIte, norm_mul, ← ENNReal.ofReal_mul hMf_pos.le]
              exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hf_le X) (norm_nonneg _))
            · simp [Set.indicator, hX, hf_out X hX]
          refine (lintegral_mono hind).trans ?_
          have hm_sub : Measurable (fun X : M => ENNReal.ofReal ‖W (cut H * χ X) - T X‖) :=
            ((hcut_meas H).sub hT_meas).norm.ennreal_ofReal
          rw [lintegral_indicator hC'_meas, lintegral_const_mul _ hm_sub]
        exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)
      have heq : (fun X : M => W (cut H * χ X) * f X) =
          fun X => (W (cut H * χ X) - T X) * f X + T X * f X := funext fun X => by ring
      rw [heq]
      exact hsub_int.add hTf_int
    rw [← integral_sub hcut_int hTf_int]
    have hδ_def : let δ : ℝ := q ^ (-rate * (H : ℝ))
        0 < δ ∧ δ ^ (-ε) * q ^ (-ρ * (H : ℝ)) = δ := by
      dsimp only
      refine ⟨Real.rpow_pos_of_pos hq0 _, ?_⟩
      rw [← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
      congr 1; dsimp only [rate]; field_simp [show 1 + ε ≠ 0 by linarith]; ring
    let δ : ℝ := q ^ (-rate * (H : ℝ))
    have hL1_tail : (∫⁻ X : M, ENNReal.ofReal ‖W (cut H * χ X) * f X - T X * f X‖ ∂μ) ≤
        ENNReal.ofReal (Mf * δ * ((μ C').toReal + B)) := by
      have hind : (fun X : M => ENNReal.ofReal ‖W (cut H * χ X) * f X - T X * f X‖) ≤
          Set.indicator C' (fun X => ENNReal.ofReal Mf *
            (ENNReal.ofReal δ + ENNReal.ofReal (δ ^ (-ε)) * (ENNReal.ofReal ‖W (cut H * χ X) - T X‖) ^ (1 + ε))) := by
        intro X
        by_cases hX : X ∈ C'
        · simp only [Set.indicator, hX, ↓reduceIte]
          have hfac : W (cut H * χ X) * f X - T X * f X = (W (cut H * χ X) - T X) * f X := by ring
          rw [hfac, norm_mul, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ 1 + ε),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ_def.1.le _),
            ← ENNReal.ofReal_add hδ_def.1.le (by positivity),
            ← ENNReal.ofReal_mul hMf_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖W (cut H * χ X) - T X‖ * ‖f X‖
              ≤ ‖W (cut H * χ X) - T X‖ * Mf := mul_le_mul_of_nonneg_left (hf_le X) (norm_nonneg _)
            _ = Mf * ‖W (cut H * χ X) - T X‖ := mul_comm _ _
            _ ≤ Mf * (δ + δ ^ (-ε) * ‖W (cut H * χ X) - T X‖ ^ (1 + ε)) :=
              mul_le_mul_of_nonneg_left (hyoung _ δ (norm_nonneg _) hδ_def.1) hMf_pos.le
        · simp [Set.indicator, hX, hf_out X hX]
      refine (lintegral_mono hind).trans ?_
      have hm_pow : Measurable (fun X : M => (ENNReal.ofReal ‖W (cut H * χ X) - T X‖) ^ (1 + ε)) :=
        ((hcut_meas H).sub hT_meas).norm.ennreal_ofReal.pow_const _
      have hm_rhs : Measurable (fun X : M => ENNReal.ofReal δ +
          ENNReal.ofReal (δ ^ (-ε)) * (ENNReal.ofReal ‖W (cut H * χ X) - T X‖) ^ (1 + ε)) :=
        measurable_const.add (measurable_const.mul hm_pow)
      rw [lintegral_indicator hC'_meas, lintegral_const_mul _ hm_rhs,
        lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
        lintegral_const_mul _ hm_pow]
      calc ENNReal.ofReal Mf * (ENNReal.ofReal δ * μ C' +
              ENNReal.ofReal (δ ^ (-ε)) * ∫⁻ X in C', (ENNReal.ofReal ‖W (cut H * χ X) - T X‖) ^ (1 + ε) ∂μ)
          ≤ ENNReal.ofReal Mf * (ENNReal.ofReal δ * μ C' +
              ENNReal.ofReal (δ ^ (-ε)) * ENNReal.ofReal (B * q ^ (-ρ * (H : ℝ)))) :=
            mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl (htail H)))
        _ = ENNReal.ofReal (Mf * δ * ((μ C').toReal + B)) := by
            conv_lhs => rw [← ENNReal.ofReal_toReal hμC'_lt.ne]
            rw [← ENNReal.ofReal_mul hδ_def.1.le,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ_def.1.le _),
              show δ ^ (-ε) * (B * q ^ (-ρ * (H : ℝ))) = δ * B by
                calc δ ^ (-ε) * (B * q ^ (-ρ * (H : ℝ)))
                    = (δ ^ (-ε) * q ^ (-ρ * (H : ℝ))) * B := by ring
                  _ = δ * B := by rw [hδ_def.2],
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul hMf_pos.le]
            congr 1; ring
    have hnorm_le : ‖∫ X : M, (W (cut H * χ X) * f X - T X * f X) ∂μ‖ ≤ Mf * δ * ((μ C').toReal + B) := by
      have hint_sub : Integrable (fun X : M => ‖W (cut H * χ X) * f X - T X * f X‖) μ :=
        (hcut_int.sub hTf_int).norm
      have h1 := norm_integral_le_integral_norm (μ := μ) (fun X : M => W (cut H * χ X) * f X - T X * f X)
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL1_tail
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (Eventually.of_forall fun _ => norm_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _),
        ENNReal.toReal_ofReal (by positivity)] at h2
      exact h1.trans h2
    refine hnorm_le.trans ?_
    have hpow_lt : K_tot / η < q ^ (rate * (H : ℝ)) := by
      calc K_tot / η < (q ^ rate) ^ N₁ := hN₁
        _ = q ^ (rate * (N₁ : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
        _ ≤ q ^ (rate * (H : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq.le (mul_le_mul_of_nonneg_left hHN₁ hrate_pos.le)
    have hmul_le : K_tot * δ ≤ η := by
      have h1 : K_tot < q ^ (rate * (H : ℝ)) * η := (div_lt_iff₀ hη).mp hpow_lt
      have h2 : K_tot * δ < q ^ (rate * (H : ℝ)) * η * δ := mul_lt_mul_of_pos_right h1 hδ_def.1
      have hcancel : q ^ (rate * (H : ℝ)) * η * δ = η := by
        have hq1 : q ^ (rate * (H : ℝ)) * δ = 1 := by
          dsimp only [δ]; rw [← Real.rpow_add hq0]; simp
        rw [mul_right_comm, hq1, one_mul]
      rw [hcancel] at h2
      exact h2.le
    calc Mf * δ * ((μ C').toReal + B) = K_tot * δ := by dsimp only [K_tot]; ring
      _ ≤ η := hmul_le
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)

end P5bMaster

end HcMatFourier
