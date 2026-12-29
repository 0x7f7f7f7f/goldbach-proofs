import Conjectures.EdgePublic.HcMatrixFourierIntegrabilityAndFiniteRank.P5bBoundsAndTails

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Filter

namespace HcMatFourier

section P6Master

variable {F : Type*} [NontriviallyNormedField F] [DecidableEq F] [IsUltrametricDist F]
  [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

/-- Main P6 assembly theorem: proves Clauses 4–10 for fixed `(μ, ψ, χ, FT)` and
`(g, y, u, v, m, K, C)` from `P4`, `P5a`, and `P5b`. -/
theorem assemble_main_part {a : ℕ} {π : F} {q : ℝ}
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
    (hψ_norm : ∀ x, ‖ψ x‖ = 1) (hψ_one : ∀ x, ‖x‖ ≤ 1 → ψ x = 1) (hψ_nontriv : ∃ x, ‖x‖ ≤ q ∧ ψ x ≠ 1)
    (hχ : ∀ X Z, χ X Z = ψ (Matrix.trace (Z * X)))
    (FT : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ]
          LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (hFT : ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      HasCompactSupport (FT f : Matrix (Fin a) (Fin a) F → ℂ) ∧
      (∀ X, FT f X = @MeasureTheory.integral _ _ _ _ (borel (Matrix (Fin a) (Fin a) F)) μ
        (fun Z => f Z * ψ (Matrix.trace (Z * X)))))
    (g : ℕ → (Matrix (Fin a) (Fin a) F)ˣ) (y : ℕ → Fin a → ℤ) (u v : ℕ → (Matrix (Fin a) (Fin a) F)ˣ)
    (hdecomp : ∀ n, unitO (u n) ∧ unitO (v n) ∧
      (g n : Matrix (Fin a) (Fin a) F) =
        (u n : Matrix (Fin a) (Fin a) F) * Matrix.diagonal (fun i => π ^ (y n i)) *
          (v n : Matrix (Fin a) (Fin a) F))
    (hmono : Monotone (fun n => Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y n i - y n j : ℤ) : ℝ) ^ 2)))
    (hfin : ∀ H : NNReal,
      {n : ℕ | Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y n i - y n j : ℤ) : ℝ) ^ 2) ≤ (H : ℝ)}.Finite)
    (hrep : ∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∃ n : ℕ, ∃ k : (Matrix (Fin a) (Fin a) F)ˣ, ∃ c : Fˣ,
      unitO k ∧ (A : Matrix (Fin a) (Fin a) F) =
        (g n : Matrix (Fin a) (Fin a) F) * (k : Matrix (Fin a) (Fin a) F) *
          Matrix.diagonal (fun _ => (c : F)))
    (huniq : ∀ i j : ℕ, (∃ k : (Matrix (Fin a) (Fin a) F)ˣ, ∃ c : Fˣ, unitO k ∧
      (g i : Matrix (Fin a) (Fin a) F) =
        (g j : Matrix (Fin a) (Fin a) F) * (k : Matrix (Fin a) (Fin a) F) *
          Matrix.diagonal (fun _ => (c : F))) → i = j)
    (m : ℕ) (K C : Set (Matrix (Fin a) (Fin a) F)) (hC_comp : IsCompact C)
    (hK_cov : ∀ Z ∈ K, ∃ n : ℕ, ∀ i j,
      ‖((↑(g n)⁻¹ : Matrix (Fin a) (Fin a) F) * Z * (g n : Matrix (Fin a) (Fin a) F)) i j‖ ≤ q ^ (m : ℝ)) :
    let M := Matrix (Fin a) (Fin a) F
    let LC := LocallyConstant M ℂ
    letI : MeasurableSpace M := borel M
    let d := a * (a - 1)
    let ε := universalEps a
    let σ := universalSigma a
    let ht := fun n => Real.sqrt (∑ i, ∑ j, ((y n i - y n j : ℤ) : ℝ) ^ 2)
    let ball := fun (A : Mˣ) (r : ℕ) => {Z : M | ∀ i j, ‖((↑A⁻¹ : M) * Z * (A : M)) i j‖ ≤ q ^ (r : ℝ)}
    ∃ (cut : NNReal → LC) (c N : ℕ) (ρ : ℝ) (test : Fin N → LC) (coef : Fin N → LC →ₗ[ℂ] ℂ),
      0 < c ∧ 0 < ρ ∧
      (∀ H, HasCompactSupport (cut H : M → ℂ) ∧ ∀ Z : M,
        (cut H Z = 1 ↔ ∃ n, ht n ≤ (H : ℝ) ∧ Z ∈ ball (g n) m) ∧
        (cut H Z = 0 ↔ ¬∃ n, ht n ≤ (H : ℝ) ∧ Z ∈ ball (g n) m)) ∧
      (∀ i, HasCompactSupport (test i : M → ℂ)) ∧
      ∀ W : LC →ₗ[ℂ] ℂ,
      (∀ A : Mˣ, ∀ f : LC, HasCompactSupport (f : M → ℂ) →
        ∀ f' : LC, (∀ Z, f' Z = f ((A : M) * Z * (↑A⁻¹ : M))) → W f' = W f) →
      (∀ f : LC, HasCompactSupport (f : M → ℂ) →
        (∀ Z ∈ tsupport (f : M → ℂ), ¬∃ A : Mˣ, ∃ Y ∈ K, Z = (A : M) * Y * (↑A⁻¹ : M)) → W f = 0) →
      ∃ T : M → ℂ, Measurable T ∧ IsLocallyConstant (fun X : {X : M // discD X ≠ 0} => T X.val) ∧
      let family : Option NNReal → M → ℂ := fun τ => match τ with
        | none => T
        | some H => fun X => W (cut H * χ X)
      let weight := fun X : M => if discD X = 0 then (0 : ENNReal) else ENNReal.ofReal (‖discD X‖ ^ (-ε))
      μ {X : M | discD X = 0} = 0 ∧
      (∀ (n : ℕ) (H : NNReal) X, X ∈ C → q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
        ((c * (n + 1) : ℕ) : ℝ) ≤ (H : ℝ) → family (some H) X = T X) ∧
      (∀ f : LC, HasCompactSupport (f : M → ℂ) →
        MeasureTheory.Integrable (fun X : M => T X * f X) μ ∧
        W (FT f) = ∫ X : M, T X * f X ∂μ) ∧
      (∀ f : LC, HasCompactSupport (f : M → ℂ) → tsupport (f : M → ℂ) ⊆ C →
        W (FT f) = ∑ i, coef i f * W (test i)) ∧
      (∀ τ, ∀ n : ℕ, ∀ X ∈ C, q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
        ∀ Y : M, (∀ i j, ‖Y i j - X i j‖ ≤ q ^ (-((c * (n + 1) : ℕ) : ℝ))) → family τ Y = family τ X) ∧
      ∃ B : ℝ, 0 < B ∧
      (∀ τ, ∀ n : ℕ, ∀ X ∈ C, q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
        ‖family τ X‖ ≤ B * (1 + (n : ℝ)) ^ (a - 1) * q ^ (σ * (n : ℝ))) ∧
      (∀ τ, ∀ n : ℕ, MeasureTheory.lintegral
        (μ.restrict (C ∩ {X : M | ‖discD X‖ = q ^ (-(n : ℝ))}))
        (fun X => ENNReal.ofReal ‖family τ X‖) ≤
          ENNReal.ofReal (B * (1 + (n : ℝ)) ^ (a - 1) * q ^ (-(n : ℝ) / d))) ∧
      (∀ τ, MeasureTheory.lintegral (μ.restrict C)
        (fun X => (ENNReal.ofReal ‖family τ X‖) ^ (1 + ε) * (1 + weight X)) ≤ ENNReal.ofReal B) ∧
      (∀ H : NNReal, MeasureTheory.lintegral (μ.restrict C)
        (fun X => (ENNReal.ofReal ‖family (some H) X - T X‖) ^ (1 + ε) * (1 + weight X)) ≤
          ENNReal.ofReal (B * q ^ (-ρ * (H : ℝ)))) ∧
      (∀ f : LC, HasCompactSupport (f : M → ℂ) →
        ∃ H : NNReal, ∀ H' ≥ H, W (cut H' * FT f) = W (FT f)) := by
  classical
  intro M LC d ε σ ht ball
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hψ_nt : ∃ x : F, ψ x ≠ 1 := let ⟨x, _, hx⟩ := hψ_nontriv; ⟨x, hx⟩
  have hW_FT_all : ∀ (W : LC →ₗ[ℂ] ℂ) (b f : LC),
      HasCompactSupport (b : M → ℂ) → HasCompactSupport (f : M → ℂ) →
      W (b * FT f) = ∫ X : M, W (b * χ X) * f X ∂μ := fun W b f hb hf =>
    W_mul_FT_eq_integral ν₀ hq hπq hval hscale hunit μ ψ χ hψ_lc hψ0 hψ_add
      hψ_norm hψ_one hψ_nontriv hχ hμ1 FT (fun f' hf' => (hFT f' hf').2) W b f hb hf
  -- Helper: fatten any compact `S : Set M` by `ballM q 0`!
  let fatOf : Set M → Set M := fun S => (fun p : M × M => p.1 + p.2) '' (S ×ˢ ballM q 0)
  have hfat_comp : ∀ S : Set M, IsCompact S → IsCompact (fatOf S) := fun S hS =>
    (hS.prod (isCompact_ballM q 0)).image continuous_add
  have hfat_sub : ∀ S : Set M, S ⊆ fatOf S := fun S X hX =>
    ⟨(X, 0), ⟨hX, zero_mem_ballM hq 0⟩, add_zero X⟩
  have hfat_ball : ∀ (S : Set M) (X : M), X ∈ S → ∀ Y : M, (∀ i j, ‖Y i j - X i j‖ ≤ 1) → Y ∈ fatOf S := by
    intro S X hX Y hYX
    refine ⟨(X, Y - X), ⟨hX, ?_⟩, add_sub_cancel X Y⟩
    intro i j
    change ‖(Y - X) i j‖ ≤ q ^ ((0 : ℤ) : ℝ)
    rw [Matrix.sub_apply, Int.cast_zero, Real.rpow_zero]
    exact hYX i j
  -- Helper: instantiate `(P4Bundle, P5aBundle)` on `fatOf S` for ANY compact `S : Set M`!
  have hmk_bundles : ∀ (S : Set M), IsCompact S →
      ∃ p4S : P4Bundle π q χ FT g y hfin m K (fatOf S), Nonempty (P5aBundle p4S S) := by
    intro S hS
    obtain ⟨p4S⟩ := exists_p4_bundle ha hq hπq hval μ ψ χ hψ_lc hψ0 hψ_add hψ_norm hψ_nt hχ
      FT hFT hW_FT_all g y u v hdecomp hmono hfin hrep huniq m K (fatOf S) (hfat_comp S hS) hK_cov
    obtain ⟨p5aS⟩ := exists_p5a_bundle ha hq hπq ν₀ ψ χ hψ_lc hψ0 hψ_add hψ_nt hχ
      (hfat_sub S) (hfat_ball S) p4S
    exact ⟨p4S, ⟨p5aS⟩⟩
  -- Instantiate for the given compact set `C`!
  obtain ⟨p4, ⟨p5a⟩⟩ := hmk_bundles C hC_comp
  let cut : NNReal → LC := p4.cut
  let c : ℕ := max p5a.c_stab p5a.c_loc
  have hc_pos : 0 < c := lt_of_lt_of_le p5a.hc_stab (le_max_left _ _)
  let ρ : ℝ := tailDecayRho a c
  have hρ_pos : 0 < ρ := tailDecayRho_pos ha hc_pos
  have hcut_eq_any : ∀ (S : Set M) (p4S : P4Bundle π q χ FT g y hfin m K S) (H : NNReal),
      p4S.cut H = cut H := by
    intro S p4S H
    ext Z
    by_cases h : ∃ n : ℕ, ht n ≤ (H : ℝ) ∧ Z ∈ ball (g n) m
    · rw [((p4S.hcut H).2 Z).1.mpr h, ((p4.hcut H).2 Z).1.mpr h]
    · rw [((p4S.hcut H).2 Z).2.mpr h, ((p4.hcut H).2 Z).2.mpr h]
  refine ⟨cut, c, p4.N, ρ, p4.test, p4.coef, hc_pos, hρ_pos, p4.hcut, p4.htest_supp, ?_⟩
  intro W hWinv hWsupp
  -- Define the SINGLE global function `T : M → ℂ` as the stabilized cutoff limit on `{discD ≠ 0}`!
  let T : M → ℂ := fun X =>
    if discD X = 0 then 0
    else if h : ∃ val : ℂ, ∃ H₀ : NNReal, ∀ H : NNReal, H₀ ≤ H → W (cut H * χ X) = val
    then Classical.choose h else 0
  -- Stabilization lemma valid on ANY compact `S` (and `fatOf S`)!
  have hT_stab_on : ∀ (S : Set M) (p4S : P4Bundle π q χ FT g y hfin m K (fatOf S))
      (p5aS : P5aBundle p4S S) (n : ℕ) (H : NNReal) (X : M),
      X ∈ fatOf S → q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
      ((p5aS.c_stab * (n + 1) : ℕ) : ℝ) ≤ (H : ℝ) → W (cut H * χ X) = T X := by
    intro S p4S p5aS n H X hX hDX hH
    have hD_ne : discD X ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hDX
      exact not_lt_of_ge hDX (Real.rpow_pos_of_pos hq0 _)
    let H₀ : NNReal := ⟨((p5aS.c_stab * (n + 1) : ℕ) : ℝ), Nat.cast_nonneg _⟩
    have hstab_cut : ∀ H₁ H₂ : NNReal, H₀ ≤ H₁ → H₀ ≤ H₂ → W (cut H₁ * χ X) = W (cut H₂ * χ X) := by
      intro H₁ H₂ h1 h2
      rw [← hcut_eq_any (fatOf S) p4S H₁, ← hcut_eq_any (fatOf S) p4S H₂]
      exact p5aS.hstab W hWinv n X hX hDX H₁ H₂ h1 h2
    have hex : ∃ val : ℂ, ∃ H₀' : NNReal, ∀ H' : NNReal, H₀' ≤ H' → W (cut H' * χ X) = val :=
      ⟨W (cut H₀ * χ X), H₀, fun H' hH' => hstab_cut H' H₀ hH' le_rfl⟩
    simp only [T, hD_ne, ↓reduceIte, hex, ↓reduceDIte]
    obtain ⟨H₁, hH₁⟩ := Classical.choose_spec hex
    let H_max : NNReal := max H H₁
    have hH0_le_H : H₀ ≤ H := by exact_mod_cast hH
    have hH0_le_max : H₀ ≤ H_max := hH0_le_H.trans (le_max_left H H₁)
    rw [hstab_cut H H_max hH0_le_H hH0_le_max, hH₁ H_max (le_max_right H H₁)]
  -- Local constancy of `T` on `{X : M // discD X ≠ 0}`!
  have hT_lc : IsLocallyConstant (fun X : {X : M // discD X ≠ 0} => T X.val) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨X₀, hX₀⟩
    have hD_pos : 0 < ‖discD X₀‖ := norm_pos_iff.mpr hX₀
    obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (‖discD X₀‖⁻¹) hq
    have hDX₀ : q ^ (-(n₀ : ℝ)) ≤ ‖discD X₀‖ := by
      rw [Real.rpow_neg hq0.le, Real.rpow_natCast]
      exact (inv_le_comm₀ hD_pos (pow_pos hq0 n₀)).mp hn₀.le
    obtain ⟨p4X, ⟨p5aX⟩⟩ := hmk_bundles {X₀} isCompact_singleton
    let r₀ : ℝ := q ^ (-((p5aX.c_loc * (n₀ + 1) : ℕ) : ℝ))
    have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hq0 _
    let U₀ : Set {X : M // discD X ≠ 0} :=
      {Y | ∀ i j, ‖Y.val i j - X₀ i j‖ ≤ r₀}
    have hU₀_open : IsOpen U₀ := by
      have heq : U₀ = ⋂ p : Fin a × Fin a,
          {Y : {X : M // discD X ≠ 0} | ‖Y.val p.1 p.2 - X₀ p.1 p.2‖ ≤ r₀} := by
        ext Y; simp [U₀]
      rw [heq]
      refine isOpen_iInter_of_finite fun p => ?_
      have hval_c : Continuous (fun Y : {X : M // discD X ≠ 0} => Y.val) := continuous_subtype_val
      have hcont : Continuous (fun Y : {X : M // discD X ≠ 0} => Y.val p.1 p.2 - X₀ p.1 p.2) :=
        ((continuous_apply p.2).comp ((continuous_apply p.1).comp hval_c)).sub continuous_const
      convert (IsUltrametricDist.isOpen_closedBall (0 : F) hr₀_pos.ne').preimage hcont using 1
      ext Y; simp [Metric.mem_closedBall, dist_zero_right]
    have hX₀_mem : (⟨X₀, hX₀⟩ : {X : M // discD X ≠ 0}) ∈ U₀ := fun i j => by
      simp [hr₀_pos.le]
    filter_upwards [hU₀_open.mem_nhds hX₀_mem] with Y hY
    obtain ⟨hY_fat, hDY_eq, hcut_eq⟩ := p5aX.hloc W hWinv n₀ X₀ (Set.mem_singleton X₀) hDX₀ Y.val hY
    let H₀ : NNReal := ⟨((p5aX.c_stab * (n₀ + 1) : ℕ) : ℝ), Nat.cast_nonneg _⟩
    have h1 := hT_stab_on {X₀} p4X p5aX n₀ H₀ Y.val hY_fat (hDY_eq ▸ hDX₀) le_rfl
    have h2 := hT_stab_on {X₀} p4X p5aX n₀ H₀ X₀ (hfat_sub {X₀} (Set.mem_singleton X₀)) hDX₀ le_rfl
    rw [← h1, ← h2, ← hcut_eq_any (fatOf {X₀}) p4X H₀, hcut_eq H₀]
  -- Borel measurability of `T` from local constancy on open `{discD ≠ 0}` and `0` on closed `{discD = 0}`!
  have hT_meas : Measurable T := by
    let U : Set M := {X : M | discD X ≠ 0}
    have hU_open : IsOpen U := isOpen_ne_fun continuous_discD continuous_const
    have hT_cont_U : Continuous (fun x : U => T x.val) := hT_lc.continuous
    refine measurable_of_isOpen fun s hs => ?_
    have himg_open : IsOpen ((Subtype.val : U → M) '' ((fun x : U => T x.val) ⁻¹' s)) :=
      hU_open.isOpenMap_subtype_val _ (hs.preimage hT_cont_U)
    by_cases h0 : (0 : ℂ) ∈ s
    · have hpre : T ⁻¹' s = Uᶜ ∪ ((Subtype.val : U → M) '' ((fun x : U => T x.val) ⁻¹' s)) := by
        ext X
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, Set.mem_image, U, Set.mem_ofPred_eq]
        by_cases hX : discD X = 0
        · simp [T, hX, h0]
        · constructor
          · intro hTX; exact Or.inr ⟨⟨X, hX⟩, hTX, rfl⟩
          · rintro (h | ⟨⟨Y, _⟩, hTY, rfl⟩)
            · exact absurd hX h
            · exact hTY
      rw [hpre]
      exact hU_open.isClosed_compl.measurableSet.union himg_open.measurableSet
    · have hpre : T ⁻¹' s = (Subtype.val : U → M) '' ((fun x : U => T x.val) ⁻¹' s) := by
        ext X
        simp only [Set.mem_preimage, Set.mem_image, U, Set.mem_ofPred_eq]
        by_cases hX : discD X = 0
        · simp [T, hX, h0]
        · constructor
          · intro hTX; exact ⟨⟨X, hX⟩, hTX, rfl⟩
          · rintro ⟨⟨Y, _⟩, hTY, rfl⟩; exact hTY
      rw [hpre]
      exact himg_open.measurableSet
  -- Stabilization on `C` (Clause 5)!
  have hstab_C : ∀ (n : ℕ) (H : NNReal) (X : M), X ∈ C → q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
      ((c * (n + 1) : ℕ) : ℝ) ≤ (H : ℝ) → W (cut H * χ X) = T X := fun n H X hXC hDX hH => by
    have hle : ((p5a.c_stab * (n + 1) : ℕ) : ℝ) ≤ (H : ℝ) :=
      le_trans (by exact_mod_cast Nat.mul_le_mul_right (n + 1) (le_max_left p5a.c_stab p5a.c_loc)) hH
    exact hT_stab_on C p4 p5a n H X (hfat_sub C hXC) hDX hle
  -- Local constancy of `family τ` on `C` (Clause 8a)!
  have hloc_C : ∀ (τ : Option NNReal) (n : ℕ), ∀ X ∈ C, q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
      ∀ Y : M, (∀ i j, ‖Y i j - X i j‖ ≤ q ^ (-((c * (n + 1) : ℕ) : ℝ))) →
      (match τ with | none => T | some H => fun Z => W (cut H * χ Z)) Y =
      (match τ with | none => T | some H => fun Z => W (cut H * χ Z)) X := by
    intro τ n X hXC hDX Y hYX
    have hYX_loc : ∀ i j, ‖Y i j - X i j‖ ≤ q ^ (-((p5a.c_loc * (n + 1) : ℕ) : ℝ)) := fun i j => by
      refine (hYX i j).trans (Real.rpow_le_rpow_of_exponent_le hq.le ?_)
      have hle : p5a.c_loc * (n + 1) ≤ c * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (le_max_right p5a.c_stab p5a.c_loc)
      have hR : ((p5a.c_loc * (n + 1) : ℕ) : ℝ) ≤ ((c * (n + 1) : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    obtain ⟨hY_fat, hDY_eq, hcut_eq⟩ := p5a.hloc W hWinv n X hXC hDX Y hYX_loc
    cases τ with
    | some H => exact hcut_eq H
    | none =>
      let H₀ : NNReal := ⟨((p5a.c_stab * (n + 1) : ℕ) : ℝ), Nat.cast_nonneg _⟩
      have h1 := hT_stab_on C p4 p5a n H₀ Y hY_fat (hDY_eq ▸ hDX) le_rfl
      have h2 := hT_stab_on C p4 p5a n H₀ X (hfat_sub C hXC) hDX le_rfl
      change T Y = T X
      rw [← h1, ← h2, hcut_eq H₀]
  -- Clause 6: `Integrable (T * f) μ ∧ W (FT f) = ∫ X, T X * f X ∂μ` for ALL compactly supported `f`!
  have hW_cut_meas : ∀ H : NNReal, Measurable (fun X : M => W (cut H * χ X)) := fun H => by
    have h1 := Conjectures.EdgePublic.HcFiniteTestAveragesAndEscapingFrequency.{0, _, 0, 0, 0, 0, 0, 0}.2.1
      F a ψ χ hψ_lc hψ0 hψ_add hχ (cut H) (p4.hcut H).1
    obtain ⟨_, _, _, hcov⟩ := h1
    exact ((hcov ∅ isCompact_empty).choose_spec.choose_spec.choose_spec.2.2 W).1.continuous.measurable
  have hclause6 : ∀ f : LC, HasCompactSupport (f : M → ℂ) →
      Integrable (fun X : M => T X * f X) μ ∧ W (FT f) = ∫ X : M, T X * f X ∂μ := by
    intro f hf
    let C' : Set M := tsupport (f : M → ℂ)
    have hC'_comp : IsCompact C' := hf.isCompact
    obtain ⟨p4', ⟨p5a'⟩⟩ := hmk_bundles C' hC'_comp
    let c' : ℕ := max p5a'.c_stab p5a'.c_loc
    have hc'_pos : 0 < c' := lt_of_lt_of_le p5a'.hc_stab (le_max_left _ _)
    let ρ' : ℝ := tailDecayRho a c'
    have hρ'_pos : 0 < ρ' := tailDecayRho_pos ha hc'_pos
    have hT_stab' : ∀ (n : ℕ) (H : NNReal) (X : M),
        X ∈ C' → q ^ (-(n : ℝ)) ≤ ‖discD X‖ → ((c' * (n + 1) : ℕ) : ℝ) ≤ (H : ℝ) →
        W (p4'.cut H * χ X) = T X := fun n H X hX hDX hH => by
      rw [hcut_eq_any (fatOf C') p4' H]
      have hle : ((p5a'.c_stab * (n + 1) : ℕ) : ℝ) ≤ (H : ℝ) :=
        le_trans (by exact_mod_cast Nat.mul_le_mul_right (n + 1) (le_max_left p5a'.c_stab p5a'.c_loc)) hH
      exact hT_stab_on C' p4' p5a' n H X (hfat_sub C' hX) hDX hle
    obtain ⟨B', hB'_pos, _, _, hL1p', htail'⟩ :=
      exists_p5b_estimates ν₀ ha hq hπq hval hscale hunit μ hμ1 ψ χ hψ_lc hψ0 hψ_add hχ
        hrep huniq hC'_comp (hfat_sub C') p4' p5a' c' (le_max_left _ _) W hWinv T hT_meas hT_stab'
    have hL1p_plain : ∫⁻ X in C', (ENNReal.ofReal ‖T X‖) ^ (1 + ε) ∂μ ≤ ENNReal.ofReal B' := by
      refine (lintegral_mono fun X => ?_).trans (hL1p' none)
      exact le_mul_of_one_le_right bot_le (le_add_right le_rfl)
    have htail_plain : ∀ H : NNReal,
        ∫⁻ X in C', (ENNReal.ofReal ‖W (cut H * χ X) - T X‖) ^ (1 + ε) ∂μ ≤
          ENNReal.ofReal (B' * q ^ (-ρ' * (H : ℝ))) := fun H => by
      have h1 := htail' H
      simp only [hcut_eq_any (fatOf C') p4' H] at h1
      refine (lintegral_mono fun X => ?_).trans h1
      exact le_mul_of_one_le_right bot_le (le_add_right le_rfl)
    exact integrable_and_fourier_eq_of_L1_tail hq (universal_eps_sigma_spec ha).1 hρ'_pos hB'_pos
      μ χ FT W cut (fun H => (p4.hcut H).1) (hW_FT_all W) C' hC'_comp f hf Set.Subset.rfl
      (p4.hclause10 W hWsupp f hf) T hT_meas hW_cut_meas hL1p_plain htail_plain
  -- Clauses 8b–8e on `C` via `exists_p5b_estimates`!
  obtain ⟨B, hB_pos, h8b, h8c, h8d, h8e⟩ :=
    exists_p5b_estimates ν₀ ha hq hπq hval hscale hunit μ hμ1 ψ χ hψ_lc hψ0 hψ_add hχ
      hrep huniq hC_comp (hfat_sub C) p4 p5a c (le_max_left _ _) W hWinv T hT_meas hstab_C
  -- Global nullity of `{discD = 0}`!
  have hnull := mu_discD_eq_zero ν₀ ha hq hπq hscale hunit μ hμ1
  refine ⟨T, hT_meas, hT_lc, hnull, hstab_C, hclause6,
    fun f hf hsub => p4.hclause7 W hWinv hWsupp f hf (hsub.trans (hfat_sub C)),
    hloc_C, ⟨B, hB_pos, h8b, h8c, h8d, h8e, p4.hclause10 W hWsupp⟩⟩

end P6Master

end HcMatFourier
