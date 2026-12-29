import Conjectures.EdgePublic.HcMatrixFourierIntegrabilityAndFiniteRank.P1DiscAndVolume

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal NNReal

namespace HcMatFourier

/-! ### Module 2: Matrix balls, character orthogonality, Fourier transform `FT`, and adjoint identity -/

section Balls

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [ProperSpace F] [SecondCountableTopology F]

def ballM {a : ℕ} (q : ℝ) (k : ℤ) : Set (Matrix (Fin a) (Fin a) F) :=
  {Z | ∀ i j, ‖Z i j‖ ≤ q ^ (k : ℝ)}

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] in
lemma zero_mem_ballM {a : ℕ} {q : ℝ} (hq : 1 < q) (k : ℤ) :
    (0 : Matrix (Fin a) (Fin a) F) ∈ ballM q k := by
  intro i j; simp only [Matrix.zero_apply, norm_zero]
  exact Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ q) _

omit [ProperSpace F] [SecondCountableTopology F] in
lemma add_mem_ballM {a : ℕ} {q : ℝ} {k : ℤ} {X Y : Matrix (Fin a) (Fin a) F}
    (hX : X ∈ ballM q k) (hY : Y ∈ ballM q k) : X + Y ∈ ballM q k := fun i j => by
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX i j) (hY i j))

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] in
lemma neg_mem_ballM {a : ℕ} {q : ℝ} {k : ℤ} {X : Matrix (Fin a) (Fin a) F}
    (hX : X ∈ ballM q k) : -X ∈ ballM q k := fun i j => by
  rw [Matrix.neg_apply, norm_neg]; exact hX i j

omit [ProperSpace F] [SecondCountableTopology F] in
lemma sub_mem_ballM {a : ℕ} {q : ℝ} {k : ℤ} {X Y : Matrix (Fin a) (Fin a) F}
    (hX : X ∈ ballM q k) (hY : Y ∈ ballM q k) : X - Y ∈ ballM q k := by
  rw [sub_eq_add_neg]; exact add_mem_ballM hX (neg_mem_ballM hY)

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] in
lemma ballM_mono {a : ℕ} {q : ℝ} (hq : 1 < q) {k₁ k₂ : ℤ} (h : k₁ ≤ k₂) :
    (ballM (F := F) (a := a) q k₁) ⊆ ballM q k₂ := fun _ hZ i j =>
  (hZ i j).trans (Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast h))

omit [ProperSpace F] [SecondCountableTopology F] in
lemma isOpen_ballM {a : ℕ} {q : ℝ} (hq : 1 < q) (k : ℤ) :
    IsOpen (ballM (F := F) (a := a) q k) := by
  have hq_pos : 0 < q := by linarith
  have heq : ballM (F := F) (a := a) q k =
      ⋂ i : Fin a, ⋂ j : Fin a, (fun Z : Matrix (Fin a) (Fin a) F => Z i j) ⁻¹'
        Metric.closedBall (0 : F) (q ^ (k : ℝ)) := by
    ext Z; simp [ballM, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  have hentry : Continuous (fun Z : Matrix (Fin a) (Fin a) F => Z i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact (IsUltrametricDist.isOpen_closedBall (0 : F) (Real.rpow_pos_of_pos hq_pos _).ne').preimage hentry

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] in
lemma isClosed_ballM {a : ℕ} (q : ℝ) (k : ℤ) :
    IsClosed (ballM (F := F) (a := a) q k) := by
  have heq : ballM (F := F) (a := a) q k =
      ⋂ i : Fin a, ⋂ j : Fin a, {Z : Matrix (Fin a) (Fin a) F | ‖Z i j‖ ≤ q ^ (k : ℝ)} := by
    ext Z; simp [ballM]
  rw [heq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have hentry : Continuous (fun Z : Matrix (Fin a) (Fin a) F => Z i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact isClosed_le hentry.norm continuous_const

omit [IsUltrametricDist F] [SecondCountableTopology F] in
lemma isCompact_ballM {a : ℕ} (q : ℝ) (k : ℤ) :
    IsCompact (ballM (F := F) (a := a) q k) := by
  let M := Matrix (Fin a) (Fin a) F
  let e : (Fin a × Fin a → F) ≃ₜ M :=
    { toFun := fun f i j => f (i, j)
      invFun := fun Z ij => Z ij.1 ij.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
      continuous_invFun := continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1) }
  have himg : ballM (F := F) (a := a) q k =
      e '' Set.univ.pi (fun _ : Fin a × Fin a => Metric.closedBall (0 : F) (q ^ (k : ℝ))) := by
    ext Z
    simp only [ballM, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies,
      Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h => ⟨e.symm Z, fun ij => h ij.1 ij.2, rfl⟩,
      fun ⟨f, hf, hfe⟩ i j => by rw [← hfe]; exact hf (i, j)⟩
  rw [himg]
  exact (isCompact_univ_pi fun _ => isCompact_closedBall (0 : F) _).image e.continuous

omit [ProperSpace F] [SecondCountableTopology F] in
lemma isClopen_ballM {a : ℕ} {q : ℝ} (hq : 1 < q) (k : ℤ) :
    IsClopen (ballM (F := F) (a := a) q k) :=
  ⟨isClosed_ballM q k, isOpen_ballM hq k⟩

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] in
lemma compact_subset_ballM {a : ℕ} {q : ℝ} (hq : 1 < q) {K : Set (Matrix (Fin a) (Fin a) F)}
    (hK : IsCompact K) : ∃ N : ℕ, K ⊆ ballM q (N : ℤ) := by
  let M := Matrix (Fin a) (Fin a) F
  let e : M ≃ₜ (Fin a × Fin a → F) :=
    { toFun := fun Z ij => Z ij.1 ij.2
      invFun := fun f i j => f (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1)
      continuous_invFun := continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j) }
  obtain ⟨C, hC⟩ := (hK.image e.continuous).isBounded.subset_closedBall (0 : Fin a × Fin a → F)
  obtain ⟨N, hN⟩ := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop (max C 1) |>.exists
  refine ⟨N, fun Z hZ i j => ?_⟩
  have hle : ‖e Z‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_image_of_mem e hZ)
  have hij : ‖Z i j‖ ≤ ‖e Z‖ := norm_le_pi_norm (e Z) (i, j)
  rw [Int.cast_natCast, Real.rpow_natCast]
  exact hij.trans (hle.trans ((le_max_left C 1).trans hN))

/-- Additive subgroup structure on `ballM q k`. -/
def ballMSubgroup {a : ℕ} {q : ℝ} (hq : 1 < q) (k : ℤ) :
    AddSubgroup (Matrix (Fin a) (Fin a) F) where
  carrier := ballM q k
  zero_mem' := zero_mem_ballM hq k; add_mem' := fun h1 h2 => add_mem_ballM h1 h2
  neg_mem' := fun h => neg_mem_ballM h

omit [IsUltrametricDist F] in
lemma mu_ballM [MeasurableSpace F] [BorelSpace F] {a : ℕ} {π : F} {q : ℝ}
    (ν₀ : Measure F) [ν₀.IsAddHaarMeasure]
    (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hscale : ∀ b : F, b ≠ 0 → ∀ S : Set F, MeasurableSet S →
      ν₀ ((fun x => b * x) '' S) = ENNReal.ofReal ‖b‖ * ν₀ S)
    (hunit : ν₀ {x : F | ‖x‖ ≤ 1} = 1) :
    let M := Matrix (Fin a) (Fin a) F
    letI : MeasurableSpace M := borel M
    ∀ (μ : Measure M) [μ.IsAddHaarMeasure],
      μ {Z : M | ∀ i j, ‖Z i j‖ ≤ 1} = 1 →
      ∀ k : ℤ, μ (ballM q k) = ENNReal.ofReal (q ^ ((k : ℝ) * (a : ℝ) * (a : ℝ))) := by
  intro M μ _ hμ1 k
  have h := mu_rect_eq ν₀ hq hπ hscale hunit μ hμ1 (fun _ _ => k)
  simpa only [ballM, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc, mul_comm, mul_left_comm] using h

end Balls

/-! #### Character orthogonality on `ballM q k` -/

section Orthogonality

variable {F : Type*} [NontriviallyNormedField F] [DecidableEq F] [IsUltrametricDist F]
  [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

omit [DecidableEq F] [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F] [MeasurableSpace F]
  [BorelSpace F] in
lemma psi_trace_eq_one_iff {a : ℕ} {π : F} {q : ℝ}
    (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ r : ℤ, ‖x‖ = ‖π‖ ^ r)
    (ψ : F → ℂ)
    (hψ_one : ∀ x, ‖x‖ ≤ 1 → ψ x = 1)
    (hψ_ne : ∃ x, ‖x‖ ≤ q ∧ ψ x ≠ 1)
    (k : ℤ) (X : Matrix (Fin a) (Fin a) F) :
    (∀ Z ∈ ballM q k, ψ (Matrix.trace (Z * X)) = 1) ↔ X ∈ ballM q (-k) := by
  have hq_pos : 0 < q := by linarith
  constructor
  · intro hall i₀ j₀
    by_contra hgt
    push Not at hgt
    have hX_ne : X i₀ j₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hgt
      exact (Real.rpow_pos_of_pos hq_pos _).not_gt hgt
    obtain ⟨r, hr⟩ := hval (X i₀ j₀) hX_ne
    have hX_norm : ‖X i₀ j₀‖ = q ^ ((-r : ℤ) : ℝ) := by
      rw [hr, hπ, inv_zpow, ← zpow_neg, Real.rpow_intCast]
    have hlt_exp : ((-k : ℤ) : ℝ) < ((-r : ℤ) : ℝ) := by
      rw [hX_norm] at hgt
      exact (Real.rpow_lt_rpow_left_iff hq).mp hgt
    have hlt_int : -k < -r := by exact_mod_cast hlt_exp
    have hle_int : -k + 1 ≤ -r := by omega
    have hX_ge : q ^ (((-k + 1 : ℤ) : ℝ)) ≤ ‖X i₀ j₀‖ := by
      rw [hX_norm]
      exact Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast hle_int)
    obtain ⟨x₀, hx₀_le, hx₀_ne⟩ := hψ_ne
    let c : F := x₀ * (X i₀ j₀)⁻¹
    have hc_le : ‖c‖ ≤ q ^ (k : ℝ) := by
      rw [norm_mul, norm_inv]
      have hpos : 0 < ‖X i₀ j₀‖ := norm_pos_iff.mpr hX_ne
      rw [mul_inv_le_iff₀ hpos]
      calc ‖x₀‖ ≤ q := hx₀_le
        _ = q ^ (k : ℝ) * q ^ (((-k + 1 : ℤ) : ℝ)) := by
            rw [← Real.rpow_add hq_pos]; push_cast; ring_nf; simp
        _ ≤ q ^ (k : ℝ) * ‖X i₀ j₀‖ :=
            mul_le_mul_of_nonneg_left hX_ge (Real.rpow_nonneg hq_pos.le _)
    let Z : Matrix (Fin a) (Fin a) F := Matrix.of fun i j => if i = j₀ ∧ j = i₀ then c else 0
    have hZ_mem : Z ∈ ballM q k := fun i j => by
      simp only [Z, Matrix.of_apply]
      split_ifs
      · exact hc_le
      · simp only [norm_zero]; exact Real.rpow_nonneg hq_pos.le _
    have htr : Matrix.trace (Z * X) = x₀ := by
      simp only [Matrix.trace, Matrix.diag_apply]
      have hterm : ∀ i : Fin a, (Z * X) i i = if i = j₀ then x₀ else 0 := fun i => by
        rw [Matrix.mul_apply]
        by_cases hi : i = j₀
        · subst hi
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single i₀]
          · simp [Z, c, inv_mul_cancel_right₀ hX_ne]
          · intro l _ hl; simp [Z, hl]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · simp only [hi, ↓reduceIte]
          exact Finset.sum_eq_zero fun l _ => by simp [Z, hi]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ j₀]
      simp
    have h1 := hall Z hZ_mem
    rw [htr] at h1
    exact hx₀_ne h1
  · intro hX Z hZ
    apply hψ_one
    simp only [Matrix.trace, Matrix.diag_apply]
    refine ultrametric_norm_sum_le Finset.univ _ zero_le_one fun i _ => ?_
    have hmul := norm_matrix_mul_le Z X (Real.rpow_nonneg hq_pos.le _)
      (Real.rpow_nonneg hq_pos.le _) hZ hX i i
    refine hmul.trans ?_
    rw [← Real.rpow_add hq_pos, Int.cast_neg, add_neg_cancel, Real.rpow_zero]

omit [DecidableEq F] [CompleteSpace F] in
lemma integral_psi_trace_ballM {a : ℕ} {π : F} {q : ℝ}
    (ν₀ : Measure F) [ν₀.IsAddHaarMeasure]
    (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ r : ℤ, ‖x‖ = ‖π‖ ^ r)
    (hscale : ∀ b : F, b ≠ 0 → ∀ S : Set F, MeasurableSet S →
      ν₀ ((fun x => b * x) '' S) = ENNReal.ofReal ‖b‖ * ν₀ S)
    (hunit : ν₀ {x : F | ‖x‖ ≤ 1} = 1) :
    let M := Matrix (Fin a) (Fin a) F
    letI : MeasurableSpace M := borel M
    ∀ (μ : Measure M) [μ.IsAddHaarMeasure],
      μ {Z : M | ∀ i j, ‖Z i j‖ ≤ 1} = 1 →
      ∀ (ψ : F → ℂ), IsLocallyConstant ψ → ψ 0 = 1 →
      (∀ x y, ψ (x + y) = ψ x * ψ y) →
      (∀ x, ‖ψ x‖ = 1) → (∀ x, ‖x‖ ≤ 1 → ψ x = 1) → (∃ x, ‖x‖ ≤ q ∧ ψ x ≠ 1) →
      ∀ (k : ℤ) (X : M),
      (∫ Z in ballM q k, ψ (Matrix.trace (Z * X)) ∂μ) =
        if X ∈ ballM q (-k) then ((q ^ ((k : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ) else 0 := by
  intro M μ _ hμ1 ψ hψ _ hψ_add _ hψ_one hψ_ne k X
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hq_pos : 0 < q := by linarith
  have hvol : μ (ballM q k) = ENNReal.ofReal (q ^ ((k : ℝ) * (a : ℝ) * (a : ℝ))) :=
    mu_ballM ν₀ hq hπ hscale hunit μ hμ1 k
  by_cases hX : X ∈ ballM q (-k)
  · simp only [hX, ↓reduceIte]
    have h1 : Set.EqOn (fun Z : M => ψ (Matrix.trace (Z * X))) (fun _ => (1 : ℂ)) (ballM q k) :=
      fun Z hZ => (psi_trace_eq_one_iff hq hπ hval ψ hψ_one hψ_ne k X).mpr hX Z hZ
    rw [setIntegral_congr_fun (isOpen_ballM hq k).measurableSet h1, setIntegral_const,
      Complex.real_smul, mul_one, Measure.real, hvol,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hq_pos.le _)]
  · simp only [hX, ↓reduceIte]
    have hnot : ¬ ∀ Z ∈ ballM q k, ψ (Matrix.trace (Z * X)) = 1 :=
      fun h => hX ((psi_trace_eq_one_iff hq hπ hval ψ hψ_one hψ_ne k X).mp h)
    push Not at hnot
    obtain ⟨Z₀, hZ₀_mem, hZ₀_ne⟩ := hnot
    set I : ℂ := ∫ Z in ballM q k, ψ (Matrix.trace (Z * X)) ∂μ
    have hshift : I = ψ (Matrix.trace (Z₀ * X)) * I := by
      have hpre : (fun Z : M => Z₀ + Z) ⁻¹' ballM q k = ballM q k := by
        ext Z; simp only [Set.mem_preimage]
        exact ⟨fun h => by simpa using sub_mem_ballM h hZ₀_mem, fun h => add_mem_ballM hZ₀_mem h⟩
      have htr : ∀ Z : M, ψ (Matrix.trace ((Z₀ + Z) * X)) =
          ψ (Matrix.trace (Z₀ * X)) * ψ (Matrix.trace (Z * X)) := fun Z => by
        rw [Matrix.add_mul, Matrix.trace_add, hψ_add]
      have hch : I = ∫ Z in ballM q k, ψ (Matrix.trace ((Z₀ + Z) * X)) ∂μ := by
        have hI_eq : I = ∫ Z, (ballM q k).indicator (fun Z => ψ (Matrix.trace (Z * X))) Z ∂μ :=
          (integral_indicator (isOpen_ballM hq k).measurableSet).symm
        rw [hI_eq, ← integral_add_left_eq_self _ Z₀,
          ← integral_indicator (isOpen_ballM hq k).measurableSet]
        refine integral_congr_ae (ae_of_all _ fun Z => ?_)
        dsimp only
        by_cases hZ : Z ∈ ballM q k
        · rw [Set.indicator_of_mem hZ, Set.indicator_of_mem (add_mem_ballM hZ₀_mem hZ)]
        · have hnot' : Z₀ + Z ∉ ballM q k := fun hm => hZ (by simpa using sub_mem_ballM hm hZ₀_mem)
          rw [Set.indicator_of_notMem hZ, Set.indicator_of_notMem hnot']
      conv_lhs => rw [hch]
      simp_rw [htr]
      rw [integral_const_mul]
    have hmul0 : (1 - ψ (Matrix.trace (Z₀ * X))) * I = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hZ₀_ne.symm)

end Orthogonality

/-! #### Locally constant compactly supported decomposition, Fourier transform `FT`, and Adjoint identity -/

section Fourier

variable {F : Type*} [NontriviallyNormedField F] [DecidableEq F] [IsUltrametricDist F]
  [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

omit [DecidableEq F] [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F] [MeasurableSpace F]
  [BorelSpace F] in
/-- Every compactly supported locally constant function `f : M → ℂ` has a uniform scale `N : ℕ`
such that `tsupport f ⊆ ballM q N` and `f` is invariant under translation by `ballM q (-N)`. -/
lemma exists_scale_locallyConstant {a : ℕ} {q : ℝ} (hq : 1 < q)
    (f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (hf : HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ)) :
    ∃ N : ℕ, (∀ Z, Z ∈ tsupport (f : Matrix (Fin a) (Fin a) F → ℂ) → Z ∈ ballM q (N : ℤ)) ∧
      (∀ Z Y, Y ∈ ballM q (-(N : ℤ)) → f (Z + Y) = f Z) := by
  let M := Matrix (Fin a) (Fin a) F
  have hq_pos : 0 < q := by linarith
  obtain ⟨N₀, hN₀⟩ := compact_subset_ballM hq (show IsCompact (tsupport (f : M → ℂ)) from hf)
  -- For every `Z ∈ tsupport f`, pick `k Z : ℕ` such that `f` is constant on `Z + ballM (-k Z)`!
  have hloc : ∀ Z : M, ∃ k : ℕ, ∀ Y ∈ ballM q (-(k : ℤ)), f (Z + Y) = f Z := by
    intro Z
    have hopen : IsOpen (f ⁻¹' {f Z}) := f.isLocallyConstant {f Z}
    have hmem : Z ∈ f ⁻¹' {f Z} := rfl
    rw [isOpen_iff_mem_nhds] at hopen
    have hnhds := hopen Z hmem
    -- Product neighborhood on `Fin a → Fin a → F` contains `Z + ballM (-k)`!
    let e : (Fin a × Fin a → F) ≃ₜ M :=
      { toFun := fun g i j => g (i, j)
        invFun := fun W ij => W ij.1 ij.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
        continuous_invFun := continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1) }
    have hpre_nhds : e ⁻¹' (f ⁻¹' {f Z}) ∈ 𝓝 (e.symm Z) :=
      e.continuous.continuousAt.preimage_mem_nhds (by simpa using hnhds)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre_nhds
    obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop (δ⁻¹) |>.exists
    refine ⟨k, fun Y hY => ?_⟩
    have hdist : dist (e.symm (Z + Y)) (e.symm Z) < δ := by
      rw [dist_pi_lt_iff hδ_pos]
      intro ij
      change dist (Z ij.1 ij.2 + Y ij.1 ij.2) (Z ij.1 ij.2) < δ
      rw [dist_eq_norm, add_sub_cancel_left]
      refine (hY ij.1 ij.2).trans_lt ?_
      rw [Int.cast_neg, Int.cast_natCast, Real.rpow_neg hq_pos.le, Real.rpow_natCast]
      exact (inv_lt_comm₀ hδ_pos (pow_pos hq_pos k)).mp hk
    have hmem' : e.symm (Z + Y) ∈ e ⁻¹' (f ⁻¹' {f Z}) := hball hdist
    simpa [Set.mem_preimage] using hmem'
  choose k hk using hloc
  let U : M → Set M := fun Z => (fun W => W - Z) ⁻¹' ballM q (-(k Z : ℤ))
  have hU_open : ∀ Z, IsOpen (U Z) := fun Z =>
    (isOpen_ballM hq _).preimage (continuous_id.sub continuous_const)
  have hcov : tsupport (f : M → ℂ) ⊆ ⋃ Z ∈ tsupport (f : M → ℂ), U Z := fun Z hZ =>
    Set.mem_biUnion hZ (by simp [U, zero_mem_ballM hq])
  obtain ⟨S_set, _, hS_fin, hS_cov⟩ :=
    (show IsCompact (tsupport (f : M → ℂ)) from hf).elim_finite_subcover_image
      (fun Z _ => hU_open Z) hcov
  let S : Finset M := hS_fin.toFinset
  let N : ℕ := max N₀ (S.sup k)
  refine ⟨N, fun Z hZ => ballM_mono hq (by exact_mod_cast le_max_left N₀ (S.sup k)) (hN₀ hZ), fun Z Y hY => ?_⟩
  have hY_le : ∀ Z₀ ∈ S, Y ∈ ballM q (-(k Z₀ : ℤ)) := fun Z₀ hZ₀ =>
    ballM_mono hq (by
      have hle : k Z₀ ≤ N := (Finset.le_sup hZ₀).trans (le_max_right _ _)
      omega) hY
  by_cases hZ_supp : Z ∈ tsupport (f : M → ℂ)
  · obtain ⟨Z₀, hZ₀S, hZZ₀⟩ := Set.mem_iUnion₂.mp (hS_cov hZ_supp)
    have hZ₀_mem : Z₀ ∈ S := hS_fin.mem_toFinset.mpr hZ₀S
    have h1 : Z - Z₀ ∈ ballM q (-(k Z₀ : ℤ)) := hZZ₀
    have h2 : (Z + Y) - Z₀ ∈ ballM q (-(k Z₀ : ℤ)) := by
      have : (Z + Y) - Z₀ = (Z - Z₀) + Y := by abel
      rw [this]; exact add_mem_ballM h1 (hY_le Z₀ hZ₀_mem)
    have hA : f Z = f Z₀ := by simpa [add_sub_cancel] using hk Z₀ (Z - Z₀) h1
    have hB : f (Z + Y) = f Z₀ := by simpa [add_sub_cancel] using hk Z₀ ((Z + Y) - Z₀) h2
    rw [hA, hB]
  · by_cases hZY_supp : Z + Y ∈ tsupport (f : M → ℂ)
    · obtain ⟨Z₀, hZ₀S, hZYZ₀⟩ := Set.mem_iUnion₂.mp (hS_cov hZY_supp)
      have hZ₀_mem : Z₀ ∈ S := hS_fin.mem_toFinset.mpr hZ₀S
      have h1 : (Z + Y) - Z₀ ∈ ballM q (-(k Z₀ : ℤ)) := hZYZ₀
      have h2 : Z - Z₀ ∈ ballM q (-(k Z₀ : ℤ)) := by
        have : Z - Z₀ = ((Z + Y) - Z₀) - Y := by abel
        rw [this]; exact sub_mem_ballM h1 (hY_le Z₀ hZ₀_mem)
      have hA : f Z = f Z₀ := by simpa [add_sub_cancel] using hk Z₀ (Z - Z₀) h2
      have hB : f (Z + Y) = f Z₀ := by simpa [add_sub_cancel] using hk Z₀ ((Z + Y) - Z₀) h1
      rw [hA, hB]
    · rw [image_eq_zero_of_notMem_tsupport hZY_supp, image_eq_zero_of_notMem_tsupport hZ_supp]

omit [DecidableEq F] [CompleteSpace F] [SecondCountableTopology F] [MeasurableSpace F]
  [BorelSpace F] in
/-- Finite disjoint coset partition of `ballM q N` by `ballM q (-N)`. -/
lemma exists_coset_partition_ballM {a : ℕ} {q : ℝ} (hq : 1 < q) (N : ℕ) :
    ∃ (S : Finset (Matrix (Fin a) (Fin a) F)),
      (∀ c ∈ S, c ∈ ballM q (N : ℤ)) ∧
      (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ →
        Disjoint ((fun U => c₁ + U) '' ballM q (-(N : ℤ)))
          ((fun U => c₂ + U) '' ballM q (-(N : ℤ)))) ∧
      (⋃ c ∈ S, (fun U => c + U) '' ballM q (-(N : ℤ))) = ballM q (N : ℤ) := by
  let M := Matrix (Fin a) (Fin a) F
  let G : AddSubgroup M := ballMSubgroup hq (N : ℤ)
  let H : AddSubgroup M := ballMSubgroup hq (-(N : ℤ))
  let H_in_G : AddSubgroup G := H.comap G.subtype
  have hH_le_G : (H : Set M) ⊆ (G : Set M) := ballM_mono hq (by omega)
  have hcoset_open : ∀ c : G, IsOpen ((fun U : M => c.1 + U) '' (H : Set M)) := fun c =>
    (Homeomorph.addLeft c.1).isOpenMap _ (isOpen_ballM hq _)
  have hcov : (G : Set M) ⊆ ⋃ c : G, (fun U : M => c.1 + U) '' (H : Set M) := fun c hc =>
    Set.mem_iUnion.mpr ⟨⟨c, hc⟩, 0, zero_mem_ballM hq _, by simp⟩
  obtain ⟨R₀, hR₀⟩ := (isCompact_ballM (F := F) (a := a) q (N : ℤ)).elim_finite_subcover _ hcoset_open hcov
  let Q := G ⧸ H_in_G
  have : Finite Q := by
    have hsurj : Set.Finite (Set.univ : Set Q) := by
      refine (R₀.image (fun c : G => (c : Q))).finite_toSet.subset fun q' _ => ?_
      obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q'
      obtain ⟨c', hc'R, u, huH, hcu⟩ := Set.mem_iUnion₂.mp (hR₀ c.2)
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨c', hc'R, ?_⟩)
      rw [QuotientAddGroup.eq]
      change -c' + c ∈ H_in_G
      change -(c'.1) + c.1 ∈ H
      rw [← hcu, neg_add_cancel_left]
      exact huH
    exact Set.finite_univ_iff.mp hsurj
  have : Fintype Q := Fintype.ofFinite Q
  let rep : Q → M := fun x => (Quotient.out x : G).1
  have hrep_inj : Function.Injective rep := fun x₁ x₂ h => by
    have hG : (Quotient.out x₁ : G) = Quotient.out x₂ := Subtype.ext h
    rw [← Quotient.out_eq x₁, ← Quotient.out_eq x₂, hG]
  refine ⟨Finset.univ.image rep, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact (Quotient.out x).2
  · intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hc₂
    rw [Set.disjoint_left]
    rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
    dsimp only at heq
    apply hne
    have hqx : x₁ = x₂ := by
      rw [← Quotient.out_eq x₁, ← Quotient.out_eq x₂]
      change ((Quotient.out x₁ : G) : Q) = ((Quotient.out x₂ : G) : Q)
      rw [QuotientAddGroup.eq]
      change -(Quotient.out x₁ : G) + Quotient.out x₂ ∈ H_in_G
      change -rep x₁ + rep x₂ ∈ H
      have hsub : -rep x₁ + rep x₂ = u₁ - u₂ := by
        have := congrArg (fun W => W - rep x₁ - u₂) heq
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      rw [hsub]
      exact sub_mem_ballM hu₁ hu₂
    rw [hqx]
  · ext Z
    simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨c, ⟨x, rfl⟩, u, hu, rfl⟩
      exact add_mem_ballM (Quotient.out x).2 (hH_le_G hu)
    · intro hZ
      let x : Q := (⟨Z, hZ⟩ : G)
      refine ⟨rep x, ⟨x, rfl⟩, -rep x + Z, ?_, by abel⟩
      have hmem : -(Quotient.out x : G) + ⟨Z, hZ⟩ ∈ H_in_G := by
        rw [← QuotientAddGroup.eq]
        exact Quotient.out_eq x
      exact hmem

omit [CompleteSpace F] in
/-- Exact formula for `∫ Z, f Z * ψ (trace (Z * X)) ∂μ` on a uniform scale `N`,
proving compact support, local constancy, Fourier inversion, and existence of `FT : LC →ₗ[ℂ] LC`! -/
theorem exists_fourier_transform {a : ℕ} {π : F} {q : ℝ}
    (ν₀ : Measure F) [ν₀.IsAddHaarMeasure]
    (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ r : ℤ, ‖x‖ = ‖π‖ ^ r)
    (hscale : ∀ b : F, b ≠ 0 → ∀ S : Set F, MeasurableSet S →
      ν₀ ((fun x => b * x) '' S) = ENNReal.ofReal ‖b‖ * ν₀ S)
    (hunit : ν₀ {x : F | ‖x‖ ≤ 1} = 1) :
    let M := Matrix (Fin a) (Fin a) F
    let LC := LocallyConstant M ℂ
    letI : MeasurableSpace M := borel M
    ∀ (μ : Measure M) [μ.IsAddHaarMeasure] (ψ : F → ℂ),
      IsLocallyConstant ψ → ψ 0 = 1 → (∀ x y, ψ (x + y) = ψ x * ψ y) →
      (∀ x, ‖ψ x‖ = 1) → (∀ x, ‖x‖ ≤ 1 → ψ x = 1) → (∃ x, ‖x‖ ≤ q ∧ ψ x ≠ 1) →
      μ {Z : M | ∀ i j, ‖Z i j‖ ≤ 1} = 1 →
      ∃ FT : LC →ₗ[ℂ] LC,
        ∀ f : LC, HasCompactSupport (f : M → ℂ) →
          HasCompactSupport (FT f : M → ℂ) ∧
          (∀ X : M, FT f X = ∫ Z : M, f Z * ψ (Matrix.trace (Z * X)) ∂μ) ∧
          (∀ X : M, FT (FT f) X = f (-X)) := by
  intro M LC μ _ ψ hψ hψ0 hψ_add hψ_norm hψ_one hψ_ne hμ1
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hq_pos : 0 < q := by linarith
  have hentry : ∀ (i j : Fin a), Continuous (fun X : M => X i j) := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have htr_cont : ∀ X : M, Continuous (fun Z : M => Matrix.trace (Z * X)) := fun X => by
    have heq : (fun Z : M => Matrix.trace (Z * X)) =
        fun Z => ∑ i : Fin a, ∑ k : Fin a, Z i k * X k i := funext fun Z => by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_apply]
    rw [heq]
    exact continuous_sum_finset Finset.univ _ fun i _ =>
      continuous_sum_finset Finset.univ _ fun k _ => (hentry i k).mul continuous_const
  -- Define raw Fourier integral on compactly supported `LC`!
  let FT_fun : LC → M → ℂ := fun f X => ∫ Z : M, f Z * ψ (Matrix.trace (Z * X)) ∂μ
  -- Key explicit finite-sum expansion on any uniform scale `N`!
  have hexpand : ∀ (f : LC) (N : ℕ),
      (∀ Z, Z ∈ tsupport (f : M → ℂ) → Z ∈ ballM q (N : ℤ)) →
      (∀ Z Y, Y ∈ ballM q (-(N : ℤ)) → f (Z + Y) = f Z) →
      ∀ (S : Finset M),
        (∀ c ∈ S, c ∈ ballM q (N : ℤ)) →
        (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ →
          Disjoint ((fun U => c₁ + U) '' ballM q (-(N : ℤ)))
            ((fun U => c₂ + U) '' ballM q (-(N : ℤ)))) →
        (⋃ c ∈ S, (fun U => c + U) '' ballM q (-(N : ℤ))) = ballM q (N : ℤ) →
        ∀ X : M, FT_fun f X =
          if X ∈ ballM q (N : ℤ) then
            ((q ^ ((-(N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ) *
              ∑ c ∈ S, f c * ψ (Matrix.trace (c * X))
          else 0 := by
    intro f N hsupp hinv S hSc hSdisj hSunion X
    have hcont : Continuous (fun Z : M => f Z * ψ (Matrix.trace (Z * X))) :=
      f.continuous.mul (hψ.continuous.comp (htr_cont X))
    have hsupp_sub : Function.support (fun Z : M => f Z * ψ (Matrix.trace (Z * X))) ⊆ ballM q (N : ℤ) := by
      intro Z hZ
      have hfZ : f Z ≠ 0 := left_ne_zero_of_mul hZ
      exact hsupp Z (subset_tsupport (f : M → ℂ) hfZ)
    have h1 : FT_fun f X = ∫ Z in ballM q (N : ℤ), f Z * ψ (Matrix.trace (Z * X)) ∂μ := by
      dsimp only [FT_fun]
      rw [← integral_indicator (isOpen_ballM hq (N : ℤ)).measurableSet]
      refine integral_congr_ae (ae_of_all _ fun Z => ?_)
      by_cases hZ : Z ∈ ballM q (N : ℤ)
      · rw [Set.indicator_of_mem hZ]
      · rw [Set.indicator_of_notMem hZ]
        by_contra hne
        exact hZ (hsupp_sub hne)
    conv_lhs => rw [h1, ← hSunion]
    have hcoset_meas : ∀ c ∈ S, MeasurableSet ((fun U : M => c + U) '' ballM q (-(N : ℤ))) :=
      fun c _ => ((Homeomorph.addLeft c).isOpenMap _ (isOpen_ballM hq _)).measurableSet
    have hcoset_int : ∀ c ∈ S, IntegrableOn (fun Z : M => f Z * ψ (Matrix.trace (Z * X)))
        ((fun U : M => c + U) '' ballM q (-(N : ℤ))) μ := fun c _ =>
      hcont.continuousOn.integrableOn_compact
        ((isCompact_ballM q (-(N : ℤ))).image (continuous_const.add continuous_id))
    rw [integral_biUnion_finset S hcoset_meas (fun c₁ hc₁ c₂ hc₂ hne => hSdisj c₁ hc₁ c₂ hc₂ hne) hcoset_int]
    have hcoset_val : ∀ c ∈ S,
        (∫ Z in (fun U : M => c + U) '' ballM q (-(N : ℤ)), f Z * ψ (Matrix.trace (Z * X)) ∂μ) =
          f c * ψ (Matrix.trace (c * X)) *
            (if X ∈ ballM q (N : ℤ) then ((q ^ ((-(N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ) else 0) := by
      intro c hc
      have hch : (∫ Z in (fun U : M => c + U) '' ballM q (-(N : ℤ)), f Z * ψ (Matrix.trace (Z * X)) ∂μ) =
          ∫ U in ballM q (-(N : ℤ)), f (c + U) * ψ (Matrix.trace ((c + U) * X)) ∂μ := by
        rw [← integral_indicator (hcoset_meas c hc), ← integral_add_left_eq_self _ c,
          ← integral_indicator (isOpen_ballM hq (-(N : ℤ))).measurableSet]
        refine integral_congr_ae (ae_of_all _ fun U => ?_)
        dsimp only
        by_cases hU : U ∈ ballM q (-(N : ℤ))
        · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (Set.mem_image_of_mem _ hU)]
        · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem]
          rintro ⟨V, hV, hVU⟩
          exact hU (by simpa using (add_left_cancel hVU) ▸ hV)
      rw [hch]
      have hcong : Set.EqOn (fun U : M => f (c + U) * ψ (Matrix.trace ((c + U) * X)))
          (fun U : M => (f c * ψ (Matrix.trace (c * X))) * ψ (Matrix.trace (U * X)))
          (ballM q (-(N : ℤ))) := fun U hU => by
        dsimp only
        rw [hinv c U hU, Matrix.add_mul, Matrix.trace_add, hψ_add, mul_assoc]
      rw [setIntegral_congr_fun (isOpen_ballM hq (-(N : ℤ))).measurableSet hcong,
        integral_const_mul]
      have horth := integral_psi_trace_ballM ν₀ hq hπ hval hscale hunit μ hμ1
        ψ hψ hψ0 hψ_add hψ_norm hψ_one hψ_ne (-(N : ℤ)) X
      rw [horth]
      simp only [neg_neg]
      by_cases hX : X ∈ ballM q (N : ℤ)
      · simp only [hX, ↓reduceIte]; push_cast; rfl
      · simp only [hX, ↓reduceIte]
    rw [Finset.sum_congr rfl hcoset_val]
    by_cases hX : X ∈ ballM q (N : ℤ)
    · simp only [hX, ↓reduceIte]; rw [← Finset.sum_mul, mul_comm]
    · simp only [hX, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  -- Now prove `IsLocallyConstant (FT_fun f)`, `HasCompactSupport (FT_fun f)`, and inversion!
  have hFT_props : ∀ (f : LC), HasCompactSupport (f : M → ℂ) →
      IsLocallyConstant (FT_fun f) ∧ HasCompactSupport (FT_fun f) ∧
      ∀ X : M, ∫ Y : M, FT_fun f Y * ψ (Matrix.trace (Y * X)) ∂μ = f (-X) := by
    intro f hf
    obtain ⟨N, hsupp, hinv⟩ := exists_scale_locallyConstant hq f hf
    obtain ⟨S, hSc, hSdisj, hSunion⟩ := exists_coset_partition_ballM (F := F) (a := a) hq N
    have hform := hexpand f N hsupp hinv S hSc hSdisj hSunion
    have hloc : IsLocallyConstant (FT_fun f) := by
      rw [IsLocallyConstant.iff_exists_open]
      intro X
      refine ⟨(fun W => W - X) ⁻¹' ballM q (-(N : ℤ)),
        (isOpen_ballM hq _).preimage (continuous_id.sub continuous_const),
        by simp [zero_mem_ballM hq], fun Y hY => ?_⟩
      have hYX : Y - X ∈ ballM q (-(N : ℤ)) := hY
      have hYX_N : Y - X ∈ ballM q (N : ℤ) := ballM_mono hq (by omega) hYX
      rw [hform Y, hform X]
      have hmem_iff : Y ∈ ballM q (N : ℤ) ↔ X ∈ ballM q (N : ℤ) :=
        ⟨fun h => by rw [show X = Y - (Y - X) by abel]; exact sub_mem_ballM h hYX_N,
         fun h => by rw [show Y = X + (Y - X) by abel]; exact add_mem_ballM h hYX_N⟩
      by_cases hX : X ∈ ballM q (N : ℤ)
      · simp only [hmem_iff.mpr hX, hX, ↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun c hc => ?_
        congr 1
        have hYeq : Y = X + (Y - X) := by abel
        rw [hYeq, Matrix.mul_add, Matrix.trace_add, hψ_add]
        have h1 : ψ (Matrix.trace (c * (Y - X))) = 1 :=
          (psi_trace_eq_one_iff hq hπ hval ψ hψ_one hψ_ne (N : ℤ) (Y - X)).mpr hYX c (hSc c hc)
        rw [h1, mul_one]
      · simp only [mt hmem_iff.mp hX, hX, ↓reduceIte]
    have hcs : HasCompactSupport (FT_fun f) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_ballM q (N : ℤ)) fun X hX => ?_
      by_contra hnot
      exact hX (by simp only [hform X, hnot, ↓reduceIte])
    refine ⟨hloc, hcs, fun X => ?_⟩
    -- Fourier inversion!
    have h1 : (∫ Y : M, FT_fun f Y * ψ (Matrix.trace (Y * X)) ∂μ) =
        ∫ Y in ballM q (N : ℤ), FT_fun f Y * ψ (Matrix.trace (Y * X)) ∂μ := by
      rw [← integral_indicator (isOpen_ballM hq (N : ℤ)).measurableSet]
      refine integral_congr_ae (ae_of_all _ fun Y => ?_)
      dsimp only
      by_cases hY : Y ∈ ballM q (N : ℤ)
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]; simp only [hform Y, hY, ↓reduceIte, zero_mul]
    rw [h1]
    have hcong : Set.EqOn (fun Y : M => FT_fun f Y * ψ (Matrix.trace (Y * X)))
        (fun Y : M => ((q ^ ((-(N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ) *
          ∑ c ∈ S, f c * ψ (Matrix.trace (Y * (c + X))))
        (ballM q (N : ℤ)) := fun Y hY => by
      dsimp only
      simp only [hform Y, hY, ↓reduceIte, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.trace_mul_comm c Y, ← hψ_add, ← Matrix.trace_add, ← Matrix.mul_add]
    have hint_sum : ∀ (t : Finset M),
        (∫ Y in ballM q (N : ℤ), ∑ c ∈ t, f c * ψ (Matrix.trace (Y * (c + X))) ∂μ) =
          ∑ c ∈ t, ∫ Y in ballM q (N : ℤ), f c * ψ (Matrix.trace (Y * (c + X))) ∂μ := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert c t hct ih =>
        simp_rw [Finset.sum_insert hct]
        have hc_int : IntegrableOn (fun Y : M => f c * ψ (Matrix.trace (Y * (c + X))))
            (ballM q (N : ℤ)) μ :=
          (continuous_const.mul (hψ.continuous.comp (htr_cont (c + X)))).continuousOn.integrableOn_compact
            (isCompact_ballM q (N : ℤ))
        have ht_int : IntegrableOn (fun Y : M => ∑ c' ∈ t, f c' * ψ (Matrix.trace (Y * (c' + X))))
            (ballM q (N : ℤ)) μ :=
          (continuous_sum_finset t _ fun c' _ =>
            continuous_const.mul (hψ.continuous.comp (htr_cont (c' + X)))).continuousOn.integrableOn_compact
            (isCompact_ballM q (N : ℤ))
        rw [integral_add hc_int ht_int, ih]
    rw [setIntegral_congr_fun (isOpen_ballM hq (N : ℤ)).measurableSet hcong,
      integral_const_mul, hint_sum S]
    have hterm : ∀ c ∈ S,
        (∫ Y in ballM q (N : ℤ), f c * ψ (Matrix.trace (Y * (c + X))) ∂μ) =
          f c * (if c + X ∈ ballM q (-(N : ℤ)) then
            ((q ^ (((N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ) else 0) := fun c _ => by
      rw [integral_const_mul, integral_psi_trace_ballM ν₀ hq hπ hval hscale hunit μ hμ1
        ψ hψ hψ0 hψ_add hψ_norm hψ_one hψ_ne (N : ℤ) (c + X)]
    rw [Finset.sum_congr rfl hterm]
    have hcancel_r : q ^ ((-(N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) *
        q ^ (((N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) = 1 := by
      rw [← Real.rpow_add hq_pos]
      have : (-(N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ) + ((N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ) = 0 := by
        push_cast; ring
      rw [this, Real.rpow_zero]
    have hcancel : ((q ^ ((-(N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ) *
        ((q ^ (((N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hcancel_r, Complex.ofReal_one]
    rw [Finset.mul_sum]
    have hsimp : ∀ c ∈ S,
        ((q ^ ((-(N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ) *
          (f c * (if c + X ∈ ballM q (-(N : ℤ)) then
            ((q ^ (((N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ) else 0)) =
        if -X ∈ (fun U : M => c + U) '' ballM q (-(N : ℤ)) then f c else 0 := fun c _ => by
      have hiff : c + X ∈ ballM q (-(N : ℤ)) ↔ -X ∈ (fun U : M => c + U) '' ballM q (-(N : ℤ)) := by
        simp only [Set.mem_image]
        exact ⟨fun h => ⟨-(c + X), neg_mem_ballM h, by abel⟩,
          fun ⟨U, hU, h⟩ => by
            have h0 : c + X + U = 0 := by
              calc c + X + U = (c + U) + X := by abel
                _ = -X + X := by rw [h]
                _ = 0 := neg_add_cancel X
            rw [eq_neg_of_add_eq_zero_left h0]
            exact neg_mem_ballM hU⟩
      by_cases h : c + X ∈ ballM q (-(N : ℤ))
      · simp only [h, hiff.mp h, ↓reduceIte]
        calc ((q ^ ((-(N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ) *
              (f c * ((q ^ (((N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ))
            = f c * (((q ^ ((-(N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ) *
                ((q ^ (((N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ)) := by ring
          _ = f c := by rw [hcancel, mul_one]
      · simp only [h, mt hiff.mpr h, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hsimp]
    by_cases hmX : -X ∈ ballM q (N : ℤ)
    · rw [← hSunion] at hmX
      obtain ⟨c₀, hc₀S, hmX_c₀⟩ := Set.mem_iUnion₂.mp hmX
      rw [Finset.sum_eq_single c₀]
      · split_ifs with hcond
        · obtain ⟨U, hU, hUeq⟩ := hmX_c₀
          rw [← hUeq, hinv c₀ U hU]
        · exact absurd hmX_c₀ hcond
      · intro c hcS hne
        have hnot : -X ∉ (fun U : M => c + U) '' ballM q (-(N : ℤ)) := fun hmX_c =>
          Set.disjoint_left.mp (hSdisj c hcS c₀ hc₀S hne) hmX_c hmX_c₀
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd hc₀S h
    · have h0 : f (-X) = 0 := by
        by_contra hne
        exact hmX (hsupp (-X) (subset_tsupport (f : M → ℂ) hne))
      rw [h0]
      refine Finset.sum_eq_zero fun c hcS => ?_
      have hnot : -X ∉ (fun U : M => c + U) '' ballM q (-(N : ℤ)) := fun hmX_c =>
        hmX (hSunion ▸ Set.mem_biUnion hcS hmX_c)
      simp only [hnot, ↓reduceIte]
  -- Build the linear map on compactly supported submodule `V` and extend to `LC`!
  let V : Submodule ℂ LC :=
    { carrier := {f : LC | HasCompactSupport (f : M → ℂ)}
      zero_mem' := HasCompactSupport.zero, add_mem' := fun h1 h2 => h1.add h2
      smul_mem' := fun c _ h => h.smul_left }
  have hFT_int : ∀ (f : LC), HasCompactSupport (f : M → ℂ) → ∀ X : M,
      Integrable (fun Z : M => f Z * ψ (Matrix.trace (Z * X))) μ := fun f hf X =>
    (f.continuous.mul (hψ.continuous.comp (htr_cont X))).integrable_of_hasCompactSupport hf.mul_right
  let FT₀ : V →ₗ[ℂ] LC :=
    { toFun := fun f => ⟨FT_fun f.1, (hFT_props f.1 f.2).1⟩
      map_add' := fun f g => by
        ext X
        change ∫ Z : M, (f.1 Z + g.1 Z) * ψ (Matrix.trace (Z * X)) ∂μ =
          (∫ Z : M, f.1 Z * ψ (Matrix.trace (Z * X)) ∂μ) +
          (∫ Z : M, g.1 Z * ψ (Matrix.trace (Z * X)) ∂μ)
        simp_rw [add_mul]
        exact integral_add (hFT_int f.1 f.2 X) (hFT_int g.1 g.2 X)
      map_smul' := fun c f => by
        ext X
        change ∫ Z : M, (c * f.1 Z) * ψ (Matrix.trace (Z * X)) ∂μ =
          c * ∫ Z : M, f.1 Z * ψ (Matrix.trace (Z * X)) ∂μ
        simp_rw [mul_assoc]
        exact integral_const_mul c _ }
  obtain ⟨FT, hFT_ext⟩ := FT₀.exists_extend
  refine ⟨FT, fun f hf => ?_⟩
  have hFTf : FT f = ⟨FT_fun f, (hFT_props f hf).1⟩ :=
    DFunLike.congr_fun hFT_ext ⟨f, hf⟩
  have hcs_FTf : HasCompactSupport (FT f : M → ℂ) := by
    rw [hFTf]; exact (hFT_props f hf).2.1
  have hFTf_eq : ∀ X : M, FT f X = ∫ Z : M, f Z * ψ (Matrix.trace (Z * X)) ∂μ := fun X => by
    rw [hFTf]; rfl
  have hFTFTf : FT (FT f) = ⟨FT_fun (FT f), (hFT_props (FT f) hcs_FTf).1⟩ :=
    DFunLike.congr_fun hFT_ext ⟨FT f, hcs_FTf⟩
  refine ⟨hcs_FTf, hFTf_eq, fun X => ?_⟩
  rw [hFTFTf]
  change ∫ Y : M, (FT f) Y * ψ (Matrix.trace (Y * X)) ∂μ = f (-X)
  have hfun : (fun Y : M => (FT f) Y * ψ (Matrix.trace (Y * X))) =
      fun Y : M => FT_fun f Y * ψ (Matrix.trace (Y * X)) := funext fun Y => by rw [hFTf]; rfl
  rw [hfun]
  exact (hFT_props f hf).2.2 X

omit [CompleteSpace F] in
/-- Exact distribution adjoint identity: for any compactly supported `b, f : LC` and ANY
linear functional `W : LC →ₗ[ℂ] ℂ`, `W (b * FT f) = ∫ X, W (b * χ X) * f X ∂μ`! -/
lemma W_mul_FT_eq_integral {a : ℕ} {π : F} {q : ℝ}
    (ν₀ : Measure F) [ν₀.IsAddHaarMeasure]
    (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ r : ℤ, ‖x‖ = ‖π‖ ^ r)
    (hscale : ∀ b : F, b ≠ 0 → ∀ S : Set F, MeasurableSet S →
      ν₀ ((fun x => b * x) '' S) = ENNReal.ofReal ‖b‖ * ν₀ S)
    (hunit : ν₀ {x : F | ‖x‖ ≤ 1} = 1) :
    let M := Matrix (Fin a) (Fin a) F
    let LC := LocallyConstant M ℂ
    letI : MeasurableSpace M := borel M
    ∀ (μ : Measure M) [μ.IsAddHaarMeasure] (ψ : F → ℂ) (χ : M → LC),
      IsLocallyConstant ψ → ψ 0 = 1 → (∀ x y, ψ (x + y) = ψ x * ψ y) →
      (∀ x, ‖ψ x‖ = 1) → (∀ x, ‖x‖ ≤ 1 → ψ x = 1) → (∃ x, ‖x‖ ≤ q ∧ ψ x ≠ 1) →
      (∀ X Z, χ X Z = ψ (Matrix.trace (Z * X))) →
      μ {Z : M | ∀ i j, ‖Z i j‖ ≤ 1} = 1 →
      ∀ (FT : LC →ₗ[ℂ] LC),
        (∀ f : LC, HasCompactSupport (f : M → ℂ) →
          ∀ X : M, FT f X = ∫ Z : M, f Z * ψ (Matrix.trace (Z * X)) ∂μ) →
        ∀ (W : LC →ₗ[ℂ] ℂ) (b f : LC),
          HasCompactSupport (b : M → ℂ) → HasCompactSupport (f : M → ℂ) →
          W (b * FT f) = ∫ X : M, W (b * χ X) * f X ∂μ := by
  intro M LC μ _ ψ χ hψ hψ0 hψ_add hψ_norm hψ_one hψ_ne hχ hμ1 FT hFT W b f hb hf
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hq_pos : 0 < q := by linarith
  have hentry : ∀ (i j : Fin a), Continuous (fun X : M => X i j) := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have htr_cont : ∀ X : M, Continuous (fun Z : M => Matrix.trace (Z * X)) := fun X => by
    have heq : (fun Z : M => Matrix.trace (Z * X)) =
        fun Z => ∑ i : Fin a, ∑ k : Fin a, Z i k * X k i := funext fun Z => by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_apply]
    rw [heq]
    exact continuous_sum_finset Finset.univ _ fun i _ =>
      continuous_sum_finset Finset.univ _ fun k _ => (hentry i k).mul continuous_const
  obtain ⟨Nf, hsupp_f, hinv_f⟩ := exists_scale_locallyConstant hq f hf
  obtain ⟨Nb, hsupp_b, _⟩ := exists_scale_locallyConstant hq b hb
  let N : ℕ := max Nf Nb
  have hsupp_fN : ∀ Z, Z ∈ tsupport (f : M → ℂ) → Z ∈ ballM q (N : ℤ) := fun Z hZ =>
    ballM_mono hq (by exact_mod_cast le_max_left Nf Nb) (hsupp_f Z hZ)
  have hsupp_bN : ∀ Z, Z ∈ tsupport (b : M → ℂ) → Z ∈ ballM q (N : ℤ) := fun Z hZ =>
    ballM_mono hq (by exact_mod_cast le_max_right Nf Nb) (hsupp_b Z hZ)
  have hinv_fN : ∀ Z Y, Y ∈ ballM q (-(N : ℤ)) → f (Z + Y) = f Z := fun Z Y hY =>
    hinv_f Z Y (ballM_mono hq (by have : Nf ≤ N := le_max_left Nf Nb; omega) hY)
  have hinv_bχ : ∀ X Y, Y ∈ ballM q (-(N : ℤ)) → b * χ (X + Y) = b * χ X := fun X Y hY => by
    ext Z
    change b Z * χ (X + Y) Z = b Z * χ X Z
    by_cases hbZ : b Z = 0
    · simp [hbZ]
    · have hZ_N : Z ∈ ballM q (N : ℤ) := hsupp_bN Z (subset_tsupport (b : M → ℂ) hbZ)
      rw [hχ, hχ, Matrix.mul_add, Matrix.trace_add, hψ_add]
      have h1 : ψ (Matrix.trace (Z * Y)) = 1 :=
        (psi_trace_eq_one_iff hq hπ hval ψ hψ_one hψ_ne (N : ℤ) Y).mpr hY Z hZ_N
      rw [h1, mul_one]
  obtain ⟨S, _, hSdisj, hSunion⟩ := exists_coset_partition_ballM (F := F) (a := a) hq N
  set vol : ℂ := ((q ^ ((-(N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) : ℝ) : ℂ)
  have hsum_lc : ∀ (s : Finset M) (g : M → LC) (Z : M), (∑ c ∈ s, g c) Z = ∑ c ∈ s, g c Z := by
    intro s g Z
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert x s hxs ih =>
      rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
      exact congrArg (g x Z + ·) ih
  -- Show `b * FT f = ∑ c ∈ S, (vol * f c) • (b * χ c)`!
  have hprod_eq : b * FT f = ∑ c ∈ S, (vol * f c) • (b * χ c) := by
    ext Z
    rw [hsum_lc]
    change b Z * FT f Z = ∑ c ∈ S, (vol * f c) * (b Z * χ c Z)
    by_cases hbZ : b Z = 0
    · simp [hbZ]
    · have hZ_N : Z ∈ ballM q (N : ℤ) := hsupp_bN Z (subset_tsupport (b : M → ℂ) hbZ)
      rw [hFT f hf Z]
      have hcont : Continuous (fun X : M => f X * ψ (Matrix.trace (X * Z))) :=
        f.continuous.mul (hψ.continuous.comp (htr_cont Z))
      have h1 : (∫ X : M, f X * ψ (Matrix.trace (X * Z)) ∂μ) =
          ∫ X in ballM q (N : ℤ), f X * ψ (Matrix.trace (X * Z)) ∂μ := by
        rw [← integral_indicator (isOpen_ballM hq (N : ℤ)).measurableSet]
        refine integral_congr_ae (ae_of_all _ fun X => ?_)
        by_cases hX : X ∈ ballM q (N : ℤ)
        · rw [Set.indicator_of_mem hX]
        · rw [Set.indicator_of_notMem hX]
          have hf0 : f X = 0 := by
            by_contra hne; exact hX (hsupp_fN X (subset_tsupport (f : M → ℂ) hne))
          simp [hf0]
      conv_lhs => rw [h1, ← hSunion]
      have hcoset_meas : ∀ c ∈ S, MeasurableSet ((fun U : M => c + U) '' ballM q (-(N : ℤ))) :=
        fun c _ => ((Homeomorph.addLeft c).isOpenMap _ (isOpen_ballM hq _)).measurableSet
      have hcoset_int : ∀ c ∈ S, IntegrableOn (fun X : M => f X * ψ (Matrix.trace (X * Z)))
          ((fun U : M => c + U) '' ballM q (-(N : ℤ))) μ := fun c _ =>
        hcont.continuousOn.integrableOn_compact
          ((isCompact_ballM q (-(N : ℤ))).image (continuous_const.add continuous_id))
      rw [integral_biUnion_finset S hcoset_meas (fun c₁ hc₁ c₂ hc₂ hne => hSdisj c₁ hc₁ c₂ hc₂ hne) hcoset_int]
      have hcoset_val : ∀ c ∈ S,
          (∫ X in (fun U : M => c + U) '' ballM q (-(N : ℤ)), f X * ψ (Matrix.trace (X * Z)) ∂μ) =
            vol * f c * χ c Z := by
        intro c hc
        have hch : (∫ X in (fun U : M => c + U) '' ballM q (-(N : ℤ)), f X * ψ (Matrix.trace (X * Z)) ∂μ) =
            ∫ U in ballM q (-(N : ℤ)), f (c + U) * ψ (Matrix.trace ((c + U) * Z)) ∂μ := by
          rw [← integral_indicator (hcoset_meas c hc), ← integral_add_left_eq_self _ c,
            ← integral_indicator (isOpen_ballM hq (-(N : ℤ))).measurableSet]
          refine integral_congr_ae (ae_of_all _ fun U => ?_)
          dsimp only
          by_cases hU : U ∈ ballM q (-(N : ℤ))
          · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (Set.mem_image_of_mem _ hU)]
          · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem]
            rintro ⟨V, hV, hVU⟩
            exact hU (by simpa using (add_left_cancel hVU) ▸ hV)
        rw [hch]
        have hcong : Set.EqOn (fun U : M => f (c + U) * ψ (Matrix.trace ((c + U) * Z)))
            (fun U : M => (f c * ψ (Matrix.trace (c * Z))) * ψ (Matrix.trace (U * Z)))
            (ballM q (-(N : ℤ))) := fun U hU => by
          dsimp only
          rw [hinv_fN c U hU, Matrix.add_mul, Matrix.trace_add, hψ_add, mul_assoc]
        rw [setIntegral_congr_fun (isOpen_ballM hq (-(N : ℤ))).measurableSet hcong,
          integral_const_mul,
          integral_psi_trace_ballM ν₀ hq hπ hval hscale hunit μ hμ1
            ψ hψ hψ0 hψ_add hψ_norm hψ_one hψ_ne (-(N : ℤ)) Z]
        simp only [neg_neg, hZ_N, ↓reduceIte, hχ c Z, Matrix.trace_mul_comm c Z, vol]
        have hexp : (((-(N : ℤ) : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)) =
            (-(N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ) := by push_cast; ring
        rw [hexp]; ring
      rw [Finset.sum_congr rfl hcoset_val, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
  rw [hprod_eq, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  -- Compute RHS integral over `ballM q N` split into the same disjoint cosets `c + ballM (-N)`!
  have hrhs_supp : (∫ X : M, W (b * χ X) * f X ∂μ) =
      ∫ X in ballM q (N : ℤ), W (b * χ X) * f X ∂μ := by
    rw [← integral_indicator (isOpen_ballM hq (N : ℤ)).measurableSet]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    by_cases hX : X ∈ ballM q (N : ℤ)
    · rw [Set.indicator_of_mem hX]
    · rw [Set.indicator_of_notMem hX]
      have hf0 : f X = 0 := by
        by_contra hne; exact hX (hsupp_fN X (subset_tsupport (f : M → ℂ) hne))
      simp [hf0]
  have hcoset_meas : ∀ c ∈ S, MeasurableSet ((fun U : M => c + U) '' ballM q (-(N : ℤ))) :=
    fun c _ => ((Homeomorph.addLeft c).isOpenMap _ (isOpen_ballM hq _)).measurableSet
  have hconst_coset : ∀ c ∈ S, Set.EqOn (fun X : M => W (b * χ X) * f X)
      (fun _ => W (b * χ c) * f c) ((fun U : M => c + U) '' ballM q (-(N : ℤ))) := by
    rintro c _ X ⟨U, hU, rfl⟩
    dsimp only
    rw [hinv_bχ c U hU, hinv_fN c U hU]
  have hcoset_int : ∀ c ∈ S, IntegrableOn (fun X : M => W (b * χ X) * f X)
      ((fun U : M => c + U) '' ballM q (-(N : ℤ))) μ := fun c hc => by
    have hfin : μ ((fun U : M => c + U) '' ballM q (-(N : ℤ))) < ⊤ :=
      ((isCompact_ballM q (-(N : ℤ))).image (continuous_const.add continuous_id)).measure_lt_top
    have hconst_int : IntegrableOn (fun _ : M => W (b * χ c) * f c)
        ((fun U : M => c + U) '' ballM q (-(N : ℤ))) μ := integrableOn_const hfin.ne
    exact hconst_int.congr_fun (fun X hX => (hconst_coset c hc hX).symm) (hcoset_meas c hc)
  rw [hrhs_supp, ← hSunion,
    integral_biUnion_finset S hcoset_meas (fun c₁ hc₁ c₂ hc₂ hne => hSdisj c₁ hc₁ c₂ hc₂ hne) hcoset_int]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [setIntegral_congr_fun (hcoset_meas c hc) (hconst_coset c hc), setIntegral_const, Complex.real_smul]
  have hvol_coset : μ ((fun U : M => c + U) '' ballM q (-(N : ℤ))) =
      ENNReal.ofReal (q ^ ((-(N : ℤ) : ℝ) * (a : ℝ) * (a : ℝ))) := by
    have hpre : (fun U : M => c + U) '' ballM q (-(N : ℤ)) =
        (fun Z : M => -c + Z) ⁻¹' ballM q (-(N : ℤ)) := by
      ext Z; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨U, hU, h⟩ => by rw [← h]; simpa using hU, fun h => ⟨-c + Z, h, by abel⟩⟩
    rw [hpre, measure_preimage_add, mu_ballM ν₀ hq hπ hscale hunit μ hμ1 (-(N : ℤ))]
    push_cast; rfl
  rw [Measure.real, hvol_coset, ENNReal.toReal_ofReal (Real.rpow_nonneg hq_pos.le _)]
  change vol * f c * W (b * χ c) = vol * (W (b * χ c) * f c)
  ring

end Fourier

end HcMatFourier
