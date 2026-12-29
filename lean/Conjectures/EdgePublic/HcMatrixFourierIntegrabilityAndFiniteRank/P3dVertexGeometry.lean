import Conjectures.EdgePublic.HcMatrixFourierIntegrabilityAndFiniteRank.P3cAlcoveHeight

open scoped BigOperators Pointwise

namespace HcMatFourier

section VertexGeometry

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

/-- Product of two `unitO` matrices is `unitO`. -/
lemma unitO_mul {a : ℕ} (A B : (Matrix (Fin a) (Fin a) F)ˣ) (hA : unitO A) (hB : unitO B) :
    unitO (A * B) := by
  let M := Matrix (Fin a) (Fin a) F
  intro i j
  constructor
  · change ‖∑ k : Fin a, (A : M) i k * (B : M) k j‖ ≤ 1
    refine ultrametric_norm_sum_le Finset.univ _ zero_le_one fun k _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (hA i k).1 (hB k j).1 (norm_nonneg _) zero_le_one).trans (by norm_num)
  · have hinv : (↑(A * B)⁻¹ : M) = (↑B⁻¹ : M) * (↑A⁻¹ : M) := by rw [mul_inv_rev, Units.val_mul]
    rw [hinv]
    change ‖∑ k : Fin a, (↑B⁻¹ : M) i k * (↑A⁻¹ : M) k j‖ ≤ 1
    refine ultrametric_norm_sum_le Finset.univ _ zero_le_one fun k _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (hB i k).2 (hA k j).2 (norm_nonneg _) zero_le_one).trans (by norm_num)

omit [IsUltrametricDist F] in
/-- Inverse of a `unitO` matrix is `unitO`. -/
lemma unitO_inv {a : ℕ} (A : (Matrix (Fin a) (Fin a) F)ˣ) (hA : unitO A) : unitO A⁻¹ :=
  fun i j => ⟨(hA i j).2, by simpa using (hA i j).1⟩

omit [IsUltrametricDist F] in
/-- Identity matrix is `unitO`. -/
lemma unitO_one {a : ℕ} : unitO (1 : (Matrix (Fin a) (Fin a) F)ˣ) := by
  intro i j
  have h1 : ‖(1 : Matrix (Fin a) (Fin a) F) i j‖ ≤ 1 := by
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  exact ⟨h1, by simpa using h1⟩

/-- Permutation matrix unit `P_σ` with `(P_σ : M) i j = if i = σ j then 1 else 0`. -/
def permUnit {a : ℕ} (σ : Equiv.Perm (Fin a)) : (Matrix (Fin a) (Fin a) F)ˣ where
  val := Matrix.of (fun i j => if i = σ j then (1 : F) else 0)
  inv := Matrix.of (fun i j => if σ i = j then (1 : F) else 0)
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hk
      have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, σ.injective.ne hij]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h

omit [IsUltrametricDist F] in
lemma unitO_permUnit {a : ℕ} (σ : Equiv.Perm (Fin a)) : unitO (permUnit (F := F) σ) := by
  intro i j
  constructor
  · change ‖if i = σ j then (1 : F) else 0‖ ≤ 1
    split_ifs <;> simp
  · change ‖if σ i = j then (1 : F) else 0‖ ≤ 1
    split_ifs <;> simp

omit [IsUltrametricDist F] in
/-- Conjugating a diagonal matrix by `permUnit σ` permutes its diagonal entries! -/
lemma permUnit_mul_diag_mul_inv {a : ℕ} (σ : Equiv.Perm (Fin a)) (d : Fin a → F) :
    (permUnit (F := F) σ : Matrix (Fin a) (Fin a) F) * Matrix.diagonal (fun i => d (σ i)) *
      (↑(permUnit (F := F) σ)⁻¹ : Matrix (Fin a) (Fin a) F) = Matrix.diagonal d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  change ∑ l : Fin a, (∑ k : Fin a, (if i = σ k then (1 : F) else 0) *
      (if k = l then d (σ k) else 0)) * (if σ l = j then (1 : F) else 0) =
    if i = j then d i else 0
  rw [Finset.sum_eq_single (σ.symm i)]
  · rw [Finset.sum_eq_single (σ.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    have hinner : ∑ k : Fin a, (if i = σ k then (1 : F) else 0) *
        (if k = l then d (σ k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkl : k = l
      · subst hkl
        have hne : i ≠ σ k := fun h => hl (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      · simp [hkl]
    rw [hinner, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Injectivity and unique vertex lookup for a vertex enumeration `g : ℕ → Mˣ`. -/
lemma btP_gn_inj {a : ℕ} {π : F} (ha : 1 < a) (hπ0 : 0 < ‖π‖)
    (hval : ∀ r : F, r ≠ 0 → ∃ k : ℤ, ‖r‖ = ‖π‖ ^ k)
    (g : ℕ → (Matrix (Fin a) (Fin a) F)ˣ)
    (hrep : ∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∃ n : ℕ, ∃ k : (Matrix (Fin a) (Fin a) F)ˣ, ∃ c : Fˣ,
      unitO k ∧ (A : Matrix (Fin a) (Fin a) F) =
        (g n : Matrix (Fin a) (Fin a) F) * (k : Matrix (Fin a) (Fin a) F) *
          Matrix.diagonal (fun _ => (c : F)))
    (huniq : ∀ i j : ℕ, (∃ k : (Matrix (Fin a) (Fin a) F)ˣ, ∃ c : Fˣ, unitO k ∧
      (g i : Matrix (Fin a) (Fin a) F) =
        (g j : Matrix (Fin a) (Fin a) F) * (k : Matrix (Fin a) (Fin a) F) *
          Matrix.diagonal (fun _ => (c : F))) → i = j) :
    (∀ i j : ℕ, btP π (g i) (fun _ => 0) = btP π (g j) (fun _ => 0) → i = j) ∧
    (∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∃! n : ℕ, btP π A (fun _ => 0) = btP π (g n) (fun _ => 0)) := by
  let M := Matrix (Fin a) (Fin a) F
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp hπ0.ne'
  have ha0 : 0 < a := by omega
  have hinj : ∀ i j : ℕ, btP π (g i) (fun _ => 0) = btP π (g j) (fun _ => 0) → i = j := by
    intro i j hij
    rw [btP_eq_iff] at hij
    obtain ⟨c, hc0, hce⟩ := hij
    let i₀ : Fin a := ⟨0, ha0⟩
    let v₀ : Fin a → F := fun l => (g j : M) l i₀
    have hv₀_j : normAt π (g j) (fun _ => 0) v₀ = 1 := by
      have := normAt_col π (g j) (fun _ => 0) i₀
      simpa using this
    have hv₀_i : normAt π (g i) (fun _ => 0) v₀ = c := by rw [hce v₀, hv₀_j, mul_one]
    have hne : (Finset.univ : Finset (Fin a)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    obtain ⟨l₀, _, hl₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin a))
      (fun l => ‖((↑(g i)⁻¹ : M).mulVec v₀) l‖) hne
    have hc_eq_max : c = ‖((↑(g i)⁻¹ : M).mulVec v₀) l₀‖ := by
      rw [← hv₀_i]
      refine le_antisymm ?_ ?_
      · rw [normAt_le_iff π (g i) (fun _ => 0) v₀ (norm_nonneg _)]
        intro l; simp only [Real.rpow_zero, mul_one]; exact hl₀ l (Finset.mem_univ l)
      · have := le_normAt π (g i) (fun _ => 0) v₀ l₀
        simpa only [Real.rpow_zero, mul_one] using this
    have hne0 : ((↑(g i)⁻¹ : M).mulVec v₀) l₀ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hc_eq_max; linarith
    obtain ⟨k, hk⟩ := hval _ hne0
    have hc_val : c = ‖π‖ ^ k := by rw [hc_eq_max, hk]
    let cF : Fˣ := Units.mk0 (π ^ (-k)) (zpow_ne_zero (-k) hπ_ne)
    let S : Mˣ := diagScalarUnit (a := a) cF
    have hcF_inv : ‖(↑cF⁻¹ : F)‖ = c := by
      have h1 : (↑cF⁻¹ : F) = π ^ k := by
        have hmul : (π ^ (-k) : F) * π ^ k = 1 := by rw [← zpow_add₀ hπ_ne]; simp
        have hinv : cF * Units.mk0 (π ^ k) (zpow_ne_zero k hπ_ne) = 1 := by
          ext; exact hmul
        exact congrArg Units.val (mul_eq_one_iff_inv_eq.mp hinv)
      rw [h1, norm_zpow, hc_val]
    have hnorm_eq : ∀ v : Fin a → F, normAt π (g i) (fun _ => 0) v = normAt π (g j * S) (fun _ => 0) v := by
      intro v
      have hS_norm : normAt π (g j * S) (fun _ => 0) v = ‖(↑cF⁻¹ : F)‖ * normAt π (g j) (fun _ => 0) v := by
        have hmv : ∀ l : Fin a,
            ((↑((g j * S)⁻¹) : M).mulVec v) l = (↑cF⁻¹ : F) * ((↑(g j)⁻¹ : M).mulVec v) l := fun l => by
          have hinv : (↑((g j * S)⁻¹) : M) = (↑S⁻¹ : M) * (↑(g j)⁻¹ : M) := by
            rw [mul_inv_rev, Units.val_mul]
          rw [hinv, ← Matrix.mulVec_mulVec]
          change (Matrix.diagonal (fun _ : Fin a => (↑cF⁻¹ : F))).mulVec ((↑(g j)⁻¹ : M).mulVec v) l = _
          simp [Matrix.mulVec_diagonal]
        unfold normAt
        simp only [Real.rpow_zero, mul_one]
        have hfun : (fun l : Fin a => ‖((↑((g j * S)⁻¹) : M).mulVec v) l‖) =
            ‖(↑cF⁻¹ : F)‖ • (fun l : Fin a => ‖((↑(g j)⁻¹ : M).mulVec v) l‖) := funext fun l => by
          rw [hmv l, norm_mul, Pi.smul_apply, smul_eq_mul]
        rw [hfun, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      rw [hS_norm, hcF_inv, hce v]
    let kM : Mˣ := (g j * S)⁻¹ * g i
    have hkM_unitO : unitO kM := by
      intro p q
      constructor
      · let v : Fin a → F := fun l => (g i : M) l q
        have h1 := hnorm_eq v
        rw [normAt_col] at h1
        have hle := le_normAt π (g j * S) (fun _ => 0) v p
        simp only [Real.rpow_zero, mul_one] at h1 hle
        have hmv : ((↑((g j * S)⁻¹) : M).mulVec v) p = (kM : M) p q := by
          change ∑ l, (↑((g j * S)⁻¹) : M) p l * (g i : M) l q =
            ((↑((g j * S)⁻¹) : M) * (g i : M)) p q
          rw [Matrix.mul_apply]
        rwa [hmv, ← h1] at hle
      · let v : Fin a → F := fun l => ((g j * S : Mˣ) : M) l q
        have h1 := (hnorm_eq v).symm
        rw [normAt_col] at h1
        have hle := le_normAt π (g i) (fun _ => 0) v p
        simp only [Real.rpow_zero, mul_one] at h1 hle
        have hinv : (↑kM⁻¹ : M) = (↑(g i)⁻¹ : M) * ((g j * S : Mˣ) : M) := by
          dsimp [kM]; rw [mul_inv_rev, inv_inv, Units.val_mul]
          rfl
        have hmv : ((↑(g i)⁻¹ : M).mulVec v) p = (↑kM⁻¹ : M) p q := by
          rw [hinv]
          change ∑ l, (↑(g i)⁻¹ : M) p l * ((g j * S : Mˣ) : M) l q =
            ((↑(g i)⁻¹ : M) * ((g j * S : Mˣ) : M)) p q
          rw [Matrix.mul_apply]
        rwa [hmv, ← h1] at hle
    have heq_g : (g i : M) = (g j : M) * (kM : M) * Matrix.diagonal (fun _ => (cF : F)) := by
      have h1 : g i = g j * S * kM := by dsimp [kM]; group
      have hcomm : S * kM = kM * S := by
        ext p q
        change (Matrix.diagonal (fun _ : Fin a => (cF : F)) * (kM : Matrix (Fin a) (Fin a) F)) p q =
          ((kM : Matrix (Fin a) (Fin a) F) * Matrix.diagonal (fun _ : Fin a => (cF : F))) p q
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
      rw [h1, mul_assoc, hcomm, ← mul_assoc]
      rfl
    exact huniq i j ⟨kM, cF, hkM_unitO, heq_g⟩
  refine ⟨hinj, fun A => ?_⟩
  obtain ⟨n, k, c, hk, hA⟩ := hrep A
  have hAu : A = g n * k * diagScalarUnit (a := a) c := by ext p q; exact congrFun (congrFun hA p) q
  refine ⟨n, ?_, fun m hm => hinj m n ?_⟩
  · rw [hAu, btP_diagScalar_right, btP_unitO_right π (g n) k hk]
  · rw [← hm, hAu, btP_diagScalar_right, btP_unitO_right π (g n) k hk]

/-- Representation of `btP π (g n) 0` via the Cartan decomposition `u n * diag(π^{y n}) * v n`. -/
lemma btP_gn_eq_diag {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖)
    (g u v : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℤ)
    (_hu : unitO u) (hv : unitO v)
    (hdecomp : (g : Matrix (Fin a) (Fin a) F) =
      (u : Matrix (Fin a) (Fin a) F) * Matrix.diagonal (fun i => π ^ (y i)) *
        (v : Matrix (Fin a) (Fin a) F)) :
    let hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp hπ0.ne'
    btP π g (fun _ => 0) = btP π (u * diagZpowUnit hπ_ne y) (fun _ => 0) ∧
    btP π g (fun _ => 0) = btP π u (fun i => -(y i : ℝ)) := by
  intro hπ_ne
  have hg_eq : g = u * diagZpowUnit hπ_ne y * v := by
    ext p q; exact congrFun (congrFun hdecomp p) q
  have h1 : btP π g (fun _ => 0) = btP π (u * diagZpowUnit hπ_ne y) (fun _ => 0) := by
    rw [hg_eq, btP_unitO_right π _ v hv]
  refine ⟨h1, ?_⟩
  rw [h1, btP_eq_iff]
  refine ⟨1, zero_lt_one, fun w => ?_⟩
  rw [one_mul]
  have hshift := normAt_shift_int hπ0 u (fun i => -(y i : ℝ)) y w
  have hzero : (fun i : Fin a => -(y i : ℝ) + (y i : ℝ)) = fun _ => 0 := funext fun i => by ring
  rw [hzero] at hshift
  exact hshift

/-- Every vertex `g n` has a DOMINANT representative `k * diag(π^lam)` with `unitO k`,
`Antitone lam`, `lam (a - 1) = 0`, and `∑_{i,j} (lam i - lam j)^2 = (ht n)^2`! -/
lemma exists_dominant_vertex_rep {a : ℕ} {π : F} (ha : 1 < a) (hπ0 : 0 < ‖π‖)
    (g u v : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℤ)
    (hu : unitO u) (hv : unitO v)
    (hdecomp : (g : Matrix (Fin a) (Fin a) F) =
      (u : Matrix (Fin a) (Fin a) F) * Matrix.diagonal (fun i => π ^ (y i)) *
        (v : Matrix (Fin a) (Fin a) F)) :
    let hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp hπ0.ne'
    ∃ (k : (Matrix (Fin a) (Fin a) F)ˣ) (lam : Fin a → ℤ),
      unitO k ∧ Antitone lam ∧ lam ⟨a - 1, by omega⟩ = 0 ∧
      btP π g (fun _ => 0) = btP π (k * diagZpowUnit hπ_ne lam) (fun _ => 0) ∧
      (∑ i : Fin a, ∑ j : Fin a, ((lam i - lam j : ℤ) : ℝ) ^ 2) =
        ∑ i : Fin a, ∑ j : Fin a, ((y i - y j : ℤ) : ℝ) ^ 2 := by
  intro hπ_ne
  obtain ⟨σ, hσ_real⟩ := exists_antitone_perm (fun i : Fin a => (y i : ℝ))
  have hσ : Antitone (fun i : Fin a => y (σ i)) := fun i j hij => by
    have h1 : (y (σ j) : ℝ) ≤ (y (σ i) : ℝ) := hσ_real hij
    exact_mod_cast h1
  let c₀ : ℤ := y (σ ⟨a - 1, by omega⟩)
  let lam : Fin a → ℤ := fun i => y (σ i) - c₀
  have hlam_anti : Antitone lam := fun i j hij => by dsimp [lam]; linarith [hσ hij]
  have hlam_last : lam ⟨a - 1, by omega⟩ = 0 := by dsimp [lam, c₀]; ring
  let P : (Matrix (Fin a) (Fin a) F)ˣ := permUnit (F := F) σ
  let k : (Matrix (Fin a) (Fin a) F)ˣ := u * P
  have hk_unitO : unitO k := unitO_mul u P hu (unitO_permUnit σ)
  let cF : Fˣ := Units.mk0 (π ^ c₀) (zpow_ne_zero c₀ hπ_ne)
  have hdiag_split : diagZpowUnit hπ_ne y =
      P * diagZpowUnit hπ_ne lam * diagScalarUnit (a := a) cF * P⁻¹ := by
    ext p q
    have hmul_c : (diagZpowUnit hπ_ne lam : Matrix (Fin a) (Fin a) F) *
        (diagScalarUnit (a := a) cF : Matrix (Fin a) (Fin a) F) =
        Matrix.diagonal (fun i => π ^ (y (σ i))) := by
      change Matrix.diagonal (fun i => π ^ (lam i)) * Matrix.diagonal (fun _ => π ^ c₀) = _
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; dsimp [lam]; rw [← zpow_add₀ hπ_ne]; congr 1; ring
    have hval : ((P * diagZpowUnit hπ_ne lam * diagScalarUnit (a := a) cF * P⁻¹ :
        (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F) =
        Matrix.diagonal (fun i => π ^ (y i)) := by
      rw [Units.val_mul, Units.val_mul, Units.val_mul,
        mul_assoc (P : Matrix (Fin a) (Fin a) F), hmul_c]
      exact permUnit_mul_diag_mul_inv σ (fun i => π ^ (y i))
    exact congrFun (congrFun hval.symm p) q
  have hcomm_c : diagScalarUnit (a := a) cF * P⁻¹ = P⁻¹ * diagScalarUnit (a := a) cF := by
    ext p q
    change (Matrix.diagonal (fun _ : Fin a => (cF : F)) * (↑P⁻¹ : Matrix (Fin a) (Fin a) F)) p q =
      ((↑P⁻¹ : Matrix (Fin a) (Fin a) F) * Matrix.diagonal (fun _ : Fin a => (cF : F))) p q
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hbt : btP π g (fun _ => 0) = btP π (k * diagZpowUnit hπ_ne lam) (fun _ => 0) := by
    rw [(btP_gn_eq_diag hπ0 g u v y hu hv hdecomp).1, hdiag_split]
    have hassoc : u * (P * diagZpowUnit hπ_ne lam * diagScalarUnit (a := a) cF * P⁻¹) =
        (k * diagZpowUnit hπ_ne lam) * P⁻¹ * diagScalarUnit (a := a) cF := by
      dsimp [k]
      calc u * (P * diagZpowUnit hπ_ne lam * diagScalarUnit (a := a) cF * P⁻¹)
          = (u * P * diagZpowUnit hπ_ne lam) * (diagScalarUnit (a := a) cF * P⁻¹) := by group
        _ = (u * P * diagZpowUnit hπ_ne lam) * (P⁻¹ * diagScalarUnit (a := a) cF) := by rw [hcomm_c]
        _ = (u * P * diagZpowUnit hπ_ne lam) * P⁻¹ * diagScalarUnit (a := a) cF := by group
    rw [hassoc, btP_diagScalar_right, btP_unitO_right π _ P⁻¹ (unitO_inv P (unitO_permUnit σ))]
  refine ⟨k, lam, hk_unitO, hlam_anti, hlam_last, hbt, ?_⟩
  have hdiff : ∀ i j : Fin a, lam i - lam j = y (σ i) - y (σ j) := fun i j => by dsimp [lam]; ring
  simp_rw [hdiff]
  exact Fintype.sum_equiv σ (fun i => ∑ j : Fin a, ((y (σ i) - y (σ j) : ℤ) : ℝ) ^ 2)
    (fun i => ∑ j : Fin a, ((y i - y j : ℤ) : ℝ) ^ 2)
    (fun i => Fintype.sum_equiv σ (fun j => ((y (σ i) - y (σ j) : ℤ) : ℝ) ^ 2)
      (fun j => ((y (σ i) - y j : ℤ) : ℝ) ^ 2) fun _ => rfl)

/-- For a small step `x i = t * w i ∈ [0, 1/2)`, every `0/1` alcove step `e i = [v₀ ≤ w i]` lies
in `closure (face x)`! -/
lemma mem_closure_face_of_unit_step {a : ℕ} (w : Fin a → ℤ) {t : ℝ} (ht0 : 0 < t)
    (ht : ∀ i : Fin a, 0 ≤ t * (w i : ℝ) ∧ t * (w i : ℝ) < 1 / 2) (v₀ : ℤ) :
    let face := fun y : Fin a → ℝ => {u : Fin a → ℝ | ∀ i j (k : ℤ),
      ((k : ℝ) < y i - y j ↔ (k : ℝ) < u i - u j) ∧ (y i - y j < (k : ℝ) ↔ u i - u j < (k : ℝ))}
    (fun i : Fin a => if v₀ ≤ w i then (1 : ℝ) else 0) ∈ closure (face (fun i => t * (w i : ℝ))) := by
  intro face
  let x : Fin a → ℝ := fun i => t * (w i : ℝ)
  let e : Fin a → ℝ := fun i => if v₀ ≤ w i then (1 : ℝ) else 0
  let seq : ℕ → Fin a → ℝ := fun n i => (1 - (1 / ((n : ℝ) + 2))) * e i + (1 / ((n : ℝ) + 2)) * x i
  have hmem : ∀ n : ℕ, seq n ∈ face x := by
    intro n i j k
    set r : ℝ := 1 / ((n : ℝ) + 2)
    have hr0 : 0 < r := div_pos zero_lt_one (by positivity)
    have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hdiff : seq n i - seq n j = (1 - r) * (e i - e j) + r * (x i - x j) := by
      dsimp only [seq]; ring
    rcases lt_trichotomy (w i) (w j) with hlt | heq | hgt
    · have hx_lt0 : x i - x j < 0 := by
        dsimp only [x]; rw [← mul_sub]; exact mul_neg_of_pos_of_neg ht0 (by exact_mod_cast sub_neg.mpr hlt)
      have hx_gt : -1 < x i - x j := by linarith [(ht i).1, (ht j).2]
      have he_le0 : e i - e j ≤ 0 := by
        dsimp only [e]; split_ifs with h1 h2
        · linarith
        · omega
        · linarith
        · linarith
      have he_ge : -1 ≤ e i - e j := by dsimp only [e]; split_ifs <;> linarith
      have hu_lt0 : seq n i - seq n j < 0 := by rw [hdiff]; nlinarith
      have hu_gt : -1 < seq n i - seq n j := by rw [hdiff]; nlinarith
      constructor
      · constructor <;> intro hk
        · have hk_lt : k < 0 := by exact_mod_cast (hk.trans hx_lt0)
          have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          linarith
        · have hk_lt : k < 0 := by exact_mod_cast (hk.trans hu_lt0)
          have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          linarith
      · constructor <;> intro hk
        · have hk_gt : -1 < k := by exact_mod_cast (hx_gt.trans hk)
          have hk_ge : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ k by omega)
          linarith
        · have hk_gt : -1 < k := by exact_mod_cast (hu_gt.trans hk)
          have hk_ge : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ k by omega)
          linarith
    · have hxeq : x i = x j := by dsimp only [x]; rw [heq]
      have heeq : e i = e j := by dsimp only [e]; rw [heq]
      rw [hdiff, hxeq, heeq]; simp
    · have hx_gt0 : 0 < x i - x j := by
        dsimp only [x]; rw [← mul_sub]; exact mul_pos ht0 (by exact_mod_cast sub_pos.mpr hgt)
      have hx_lt1 : x i - x j < 1 := by linarith [(ht i).2, (ht j).1]
      have he_ge0 : 0 ≤ e i - e j := by
        dsimp only [e]; split_ifs with h1 h2
        · linarith
        · linarith
        · omega
        · linarith
      have he_le1 : e i - e j ≤ 1 := by dsimp only [e]; split_ifs <;> linarith
      have hu_gt0 : 0 < seq n i - seq n j := by rw [hdiff]; nlinarith
      have hu_lt1 : seq n i - seq n j < 1 := by rw [hdiff]; nlinarith
      constructor
      · constructor <;> intro hk
        · have hk_lt : k < 1 := by exact_mod_cast (hk.trans hx_lt1)
          have hk_le : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
          linarith
        · have hk_lt : k < 1 := by exact_mod_cast (hk.trans hu_lt1)
          have hk_le : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
          linarith
      · constructor <;> intro hk
        · have hk_gt : 0 < k := by exact_mod_cast (hx_gt0.trans hk)
          have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
          linarith
        · have hk_gt : 0 < k := by exact_mod_cast (hu_gt0.trans hk)
          have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
          linarith
  have htend : Filter.Tendsto seq Filter.atTop (nhds e) := by
    rw [tendsto_pi_nhds]
    intro i
    have hr0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      exact h.congr fun n => by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have h1 : Filter.Tendsto (fun n : ℕ => (1 - (1 / ((n : ℝ) + 2))) * e i + (1 / ((n : ℝ) + 2)) * x i)
        Filter.atTop (nhds ((1 - 0) * e i + 0 * x i)) :=
      ((tendsto_const_nhds.sub hr0).mul tendsto_const_nhds).add (hr0.mul tendsto_const_nhds)
    rw [sub_zero, one_mul, zero_mul, add_zero] at h1
    exact h1
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- Helper: `hO` evaluated in any common adapted basis `D` equals `∑ p, phiPL ((y₁ p.1 - y₂ p.1) - (y₁ p.2 - y₂ p.2))`. -/
private lemma hO_eq_sum_same_basis [ProperSpace F] {a : ℕ} {π : F} (ha0 : 0 < a) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (D : (Matrix (Fin a) (Fin a) F)ˣ) (y₁ y₂ : Fin a → ℝ) :
    let S := btS ha0 hπ0 hπ1
    let u := fun X (i : Fin a) => S (btP π D y₁) X (i.val + 1) - S (btP π D y₁) X i.val
    (∑ p : Fin a × Fin a, phiPL (u (btP π D y₂) p.1 - u (btP π D y₂) p.2)) =
      ∑ p : Fin a × Fin a, phiPL ((y₁ p.1 - y₂ p.1) - (y₁ p.2 - y₂ p.2)) := by
  intro S u
  obtain ⟨σ, hσ⟩ := exists_antitone_perm (fun i => y₁ i - y₂ i)
  have hu : ∀ i : Fin a, u (btP π D y₂) i =
      (y₁ (σ i) - y₂ (σ i)) - (∑ l : Fin a, (y₁ l - y₂ l)) / (a : ℝ) := fun i => by
    dsimp only [u, S]
    rw [btS_same_basis ha0 hπ0 hπ1 D y₁ y₂ i.isLt σ hσ,
      btS_same_basis ha0 hπ0 hπ1 D y₁ y₂ i.isLt.le σ hσ]
    have hfilt : (Finset.univ.filter (fun l : Fin a => l.val < i.val + 1)) =
        insert i (Finset.univ.filter (fun l : Fin a => l.val < i.val)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]
  have hdiff : ∀ p : Fin a × Fin a,
      u (btP π D y₂) p.1 - u (btP π D y₂) p.2 =
        (y₁ (σ p.1) - y₂ (σ p.1)) - (y₁ (σ p.2) - y₂ (σ p.2)) := fun p => by
    rw [hu p.1, hu p.2]; ring
  simp_rw [hdiff]
  exact Fintype.sum_equiv (Equiv.prodCongr σ σ) _ _ fun _ => rfl

/-- Case 2 alcove neighbor reduction: if `w : Fin a → ℤ` has `min = 0`, `max ≥ 2`, and
`dist(O, btP A w) ≤ dist(O, btP A 0)`, then for `t = 1 / (3 * w_max + 4)` there exists a
`0/1` alcove step `v₀` with `0 < v₀ ≤ w_max` such that `dist(O, btP A e(v₀)) < dist(O, btP A 0)`! -/
private lemma bt_vertex_neighbor_wide [ProperSpace F] {a : ℕ} {π : F}
    (ha : 1 < a) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hval : ∀ r : F, r ≠ 0 → ∃ k : ℤ, ‖r‖ = ‖π‖ ^ k)
    (instM : MetricSpace (BTNorm (a := a) π))
    (hdist_apt : ∀ (A : (Matrix (Fin a) (Fin a) F)ˣ) (y z : Fin a → ℝ),
      (@dist _ instM.toDist (btP π A y) (btP π A z)) ^ 2 =
        ∑ i : Fin a, ∑ l : Fin a, ((y i - y l) - (z i - z l)) ^ 2)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (w : Fin a → ℤ)
    (hw_nn : ∀ i : Fin a, 0 ≤ w i) (hw_min : ∃ i_min : Fin a, w i_min = 0)
    (w_max : ℤ) (hw_max_ge2 : 2 ≤ w_max) (hw_le_max : ∀ i : Fin a, w i ≤ w_max)
    (hw_att_max : ∃ i_max : Fin a, w i_max = w_max)
    (hdist_le : @dist _ instM.toDist (btP π 1 (fun _ => 0)) (btP π A (fun i => (w i : ℝ))) ≤
                @dist _ instM.toDist (btP π 1 (fun _ => 0)) (btP π A (fun _ => 0))) :
    ∃ v₀ : ℤ, 0 < v₀ ∧ v₀ ≤ w_max ∧
      @dist _ instM.toDist (btP π 1 (fun _ => 0))
        (btP π A (fun i => if v₀ ≤ w i then (1 : ℝ) else 0)) <
      @dist _ instM.toDist (btP π 1 (fun _ => 0)) (btP π A (fun _ => 0)) := by
  let t : ℝ := 1 / (3 * (w_max : ℝ) + 4)
  have ha0 : 0 < a := by omega
  let S := btS (a := a) ha0 hπ0 hπ1
  let O : BTNorm (a := a) π := btP π 1 (fun _ => 0)
  let uBT : BTNorm (a := a) π → Fin a → ℝ := fun X i => S O X (i.val + 1) - S O X i.val
  let hO : BTNorm (a := a) π → ℝ := fun X => ∑ p : Fin a × Fin a, phiPL (uBT X p.1 - uBT X p.2)
  have hwmax_pos : (0 : ℝ) < (w_max : ℝ) := by exact_mod_cast (show (0 : ℤ) < w_max by omega)
  have ht0 : 0 < t := div_pos zero_lt_one (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ht_w : ∀ i : Fin a, 0 ≤ t * (w i : ℝ) ∧ t * (w i : ℝ) < 1 / 2 := fun i => by
    have h1 : (0 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hw_nn i
    have h2 : (w i : ℝ) ≤ (w_max : ℝ) := by exact_mod_cast hw_le_max i
    refine ⟨mul_nonneg ht0.le h1, ?_⟩
    dsimp only [t]
    rw [one_div_mul_eq_div, div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have ht_top : t * ((w_max + 1 : ℤ) : ℝ) < 1 / 2 := by
    dsimp only [t]; push_cast
    rw [one_div_mul_eq_div, div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- Helper: on any integer vertex `X = btP π D y` with `O = btP π D uO` (`uO, y : Fin a → ℤ`), `hO X = dist(O, X)^2`!
  have hhO_int : ∀ (D : (Matrix (Fin a) (Fin a) F)ˣ) (y₁ y₂ : Fin a → ℤ),
      O = btP π D (fun i => (y₁ i : ℝ)) →
      hO (btP π D (fun i => (y₂ i : ℝ))) =
        (@dist _ instM.toDist O (btP π D (fun i => (y₂ i : ℝ)))) ^ 2 := by
    intro D y₁ y₂ hOD
    have h1 : hO (btP π D (fun i => (y₂ i : ℝ))) =
        ∑ p : Fin a × Fin a, phiPL (((y₁ p.1 : ℝ) - (y₂ p.1 : ℝ)) - ((y₁ p.2 : ℝ) - (y₂ p.2 : ℝ))) := by
      dsimp only [hO, uBT]; rw [hOD]
      exact hO_eq_sum_same_basis ha0 hπ0 hπ1 D (fun i => (y₁ i : ℝ)) (fun i => (y₂ i : ℝ))
    rw [h1, hOD, hdist_apt D (fun i => (y₁ i : ℝ)) (fun i => (y₂ i : ℝ)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have heq : ((y₁ i : ℝ) - (y₂ i : ℝ)) - ((y₁ j : ℝ) - (y₂ j : ℝ)) =
        (((y₁ i - y₂ i) - (y₁ j - y₂ j) : ℤ) : ℝ) := by push_cast; ring
    rw [heq, phiPL_int]
    push_cast; ring
  -- Apply `btP_alcove_common_basis`!
  obtain ⟨D, uO, σ, hOD, hAtwD, hAeD⟩ := btP_alcove_common_basis hπ0 hπ1 hval A w ht0 ht_w
  -- Deduce `btP π A 0 = btP π D 0` by taking `v₀ = w_max + 1`!
  have hA0D : btP π A (fun _ => 0) = btP π D (fun _ => 0) := by
    have h := hAeD (w_max + 1) (by omega) ht_top
    have h0L : (fun i : Fin a => if w_max + 1 ≤ w i then (1 : ℝ) else 0) = fun _ => 0 :=
      funext fun i => ite_eq_right_iff.mpr fun hle => absurd hle (by have := hw_le_max i; omega)
    have h0R : (fun i : Fin a => if w_max + 1 ≤ w (σ.symm i) then (1 : ℝ) else 0) = fun _ => 0 :=
      funext fun i => ite_eq_right_iff.mpr fun hle => absurd hle (by have := hw_le_max (σ.symm i); omega)
    rwa [h0L, h0R] at h
  -- Also express `hO (btP A w) ≤ hO (btP A 0)` from `hdist_le`!
  have hhO_1_le_0 : hO (btP π A (fun i => (w i : ℝ))) ≤ hO (btP π A (fun _ => 0)) := by
    obtain ⟨E, yE, zE, hOE, hAwE, _⟩ := btSeg_spec hπ0 hπ1 O (btP π A (fun i => (w i : ℝ)))
    let i₀ : Fin a := ⟨0, ha0⟩
    have hO_int := btP_int_diff hπ0 hπ1 hval E 1 yE hOE.symm
    have hAw_eq : btP π A (fun i => (w i : ℝ)) =
        btP π (A * diagZpowUnit (norm_ne_zero_iff.mp hπ0.ne') (-w)) (fun _ => 0) := by
      rw [btP_eq_iff]; refine ⟨1, zero_lt_one, fun v => ?_⟩
      rw [one_mul, ← normAt_shift_int hπ0 A (fun i => (w i : ℝ)) (-w) v]
      have hz : (fun i : Fin a => (w i : ℝ) + ((-w) i : ℝ)) = fun _ => 0 := funext fun i => by simp
      rw [hz]
    have hAw_int := btP_int_diff hπ0 hπ1 hval E (A * diagZpowUnit (norm_ne_zero_iff.mp hπ0.ne') (-w))
      zE (hAw_eq ▸ hAwE).symm
    choose k1 hk1 using fun i => hO_int i i₀
    choose k2 hk2 using fun i => hAw_int i i₀
    have hOE' : O = btP π E (fun i => (k1 i : ℝ)) := by
      rw [hOE]
      have hs : yE = fun i => (k1 i : ℝ) + yE i₀ := funext fun i => by linarith [hk1 i]
      rw [hs]; exact btP_add_const hπ0 E _ _
    have hAwE' : btP π A (fun i => (w i : ℝ)) = btP π E (fun i => (k2 i : ℝ)) := by
      rw [hAwE]
      have hs : zE = fun i => (k2 i : ℝ) + zE i₀ := funext fun i => by linarith [hk2 i]
      rw [hs]; exact btP_add_const hπ0 E _ _
    have hL : hO (btP π A (fun i => (w i : ℝ))) =
        (@dist _ instM.toDist O (btP π A (fun i => (w i : ℝ)))) ^ 2 := by
      rw [hAwE']; exact hhO_int E k1 k2 hOE'
    have hR : hO (btP π A (fun _ => 0)) =
        (@dist _ instM.toDist O (btP π A (fun _ => 0))) ^ 2 := by
      rw [hA0D]
      have hz0 : (fun _ : Fin a => (0 : ℝ)) = fun i => ((0 : ℤ) : ℝ) := by simp
      rw [hz0]; exact hhO_int D uO (fun _ => 0) hOD
    rw [hL, hR]
    exact pow_le_pow_left₀ (@dist_nonneg _ instM.toPseudoMetricSpace _ _) hdist_le 2
  -- Strict drop at `t` by `hO_strict_lt_of_wide`!
  obtain ⟨i_min, hi_min⟩ := hw_min
  obtain ⟨i_max, hi_max⟩ := hw_att_max
  have hwide : ∃ i₀ j₀ : Fin a, 2 ≤ |w i₀ - w j₀| := ⟨i_max, i_min, by
    rw [hi_max, hi_min, sub_zero, abs_of_nonneg (by omega)]; exact hw_max_ge2⟩
  have hstrict : hO (btP π A (fun i => t * (w i : ℝ))) < hO (btP π A (fun _ => 0)) :=
    hO_strict_lt_of_wide ha hπ0 hπ1 hval A w hwide hhO_1_le_0 t ht0 ht1
  -- Decompose `t * w` as a convex combination of `0` and alcove steps `e_k`!
  let vals : Finset ℤ := Finset.univ.image w
  have h0_mem : (0 : ℤ) ∈ vals := Finset.mem_image.mpr ⟨i_min, Finset.mem_univ _, hi_min⟩
  have hmax_mem : w_max ∈ vals := Finset.mem_image.mpr ⟨i_max, Finset.mem_univ _, hi_max⟩
  have hcard_ge2 : 2 ≤ vals.card := by
    have hsub : ({0, w_max} : Finset ℤ) ⊆ vals := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : ({0, w_max} : Finset ℤ).card = 2 := Finset.card_pair (by omega)
    linarith [Finset.card_le_card hsub]
  let m_v : ℕ := vals.card
  let vOrd : Fin m_v ↪o ℤ := vals.orderEmbOfFin rfl
  have hvOrd_mem : ∀ k : Fin m_v, vOrd k ∈ vals := fun k => vals.orderEmbOfFin_mem rfl k
  have hvOrd_0 : vOrd ⟨0, by omega⟩ = 0 := by
    refine le_antisymm ?_ ?_
    · have h0_ran : (0 : ℤ) ∈ Set.range vOrd := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr h0_mem
      obtain ⟨k0, hk0⟩ := h0_ran
      have hle : (⟨0, by omega⟩ : Fin m_v) ≤ k0 := Fin.mk_le_mk.mpr (Nat.zero_le _)
      have h1 := vOrd.monotone hle
      rw [hk0] at h1; exact h1
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hvOrd_mem ⟨0, by omega⟩)
      rw [← hi]; exact hw_nn i
  have hvOrd_top : vOrd ⟨m_v - 1, by omega⟩ = w_max := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hvOrd_mem ⟨m_v - 1, by omega⟩)
      rw [← hi]; exact hw_le_max i
    · have hmax_ran : w_max ∈ Set.range vOrd := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hmax_mem
      obtain ⟨k1, hk1⟩ := hmax_ran
      have hle : k1 ≤ ⟨m_v - 1, by omega⟩ := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k1.isLt)
      have h1 := vOrd.monotone hle
      rw [hk1] at h1; exact h1
  let e : Fin (m_v - 1) → Fin a → ℝ := fun k i =>
    if vOrd ⟨k.val + 1, by omega⟩ ≤ w i then (1 : ℝ) else 0
  let lam : Fin (m_v - 1) → ℝ := fun k =>
    t * ((vOrd ⟨k.val + 1, by omega⟩ : ℝ) - (vOrd ⟨k.val, by omega⟩ : ℝ))
  let lam0 : ℝ := 1 - t * (w_max : ℝ)
  have hlam_pos : ∀ k : Fin (m_v - 1), 0 < lam k := fun k => by
    have hlt : vOrd ⟨k.val, by omega⟩ < vOrd ⟨k.val + 1, by omega⟩ :=
      vOrd.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    exact mul_pos ht0 (by exact_mod_cast sub_pos.mpr hlt)
  have hlam_sum : lam0 + ∑ k : Fin (m_v - 1), lam k = 1 := by
    have htele : ∀ (r : ℕ) (hr : r ≤ m_v - 1),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m_v - 1) => k.val < r),
          ((vOrd ⟨k.val + 1, by omega⟩ : ℝ) - (vOrd ⟨k.val, by omega⟩ : ℝ)) =
        (vOrd ⟨r, by omega⟩ : ℝ) - (vOrd ⟨0, by omega⟩ : ℝ) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hfilt : Finset.univ.filter (fun k : Fin (m_v - 1) => k.val < r + 1) =
            insert ⟨r, hr⟩ (Finset.univ.filter (fun k : Fin (m_v - 1) => k.val < r)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hr)]
        ring
    have huniv : Finset.univ.filter (fun k : Fin (m_v - 1) => k.val < m_v - 1) = Finset.univ := by
      ext k; simp
    have hsum := htele (m_v - 1) le_rfl
    rw [huniv, hvOrd_top, hvOrd_0, Int.cast_zero, sub_zero] at hsum
    dsimp only [lam, lam0]
    rw [← Finset.mul_sum, hsum]; ring
  have hcomb_i : ∀ i : Fin a, t * (w i : ℝ) = ∑ k : Fin (m_v - 1), lam k * e k i := by
    intro i
    have hmem : w i ∈ vals := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hmem_ran : w i ∈ Set.range vOrd := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hmem
    obtain ⟨r, hr⟩ := hmem_ran
    have hr' : vOrd r = w i := hr
    have htele : ∀ (s : ℕ) (hs : s ≤ m_v - 1),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m_v - 1) => k.val < s),
          ((vOrd ⟨k.val + 1, by omega⟩ : ℝ) - (vOrd ⟨k.val, by omega⟩ : ℝ)) =
        (vOrd ⟨s, by omega⟩ : ℝ) - (vOrd ⟨0, by omega⟩ : ℝ) := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        have hfilt : Finset.univ.filter (fun k : Fin (m_v - 1) => k.val < s + 1) =
            insert ⟨s, hs⟩ (Finset.univ.filter (fun k : Fin (m_v - 1) => k.val < s)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hs)]
        ring
    have hsplit : ∑ k : Fin (m_v - 1), lam k * e k i =
        t * ∑ k ∈ Finset.univ.filter (fun k : Fin (m_v - 1) => k.val < r.val),
          ((vOrd ⟨k.val + 1, by omega⟩ : ℝ) - (vOrd ⟨k.val, by omega⟩ : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (m_v - 1) => k.val < r.val)]
      have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (m_v - 1) => k.val < r.val), lam k * e k i =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (m_v - 1) => k.val < r.val),
            t * ((vOrd ⟨k.val + 1, by omega⟩ : ℝ) - (vOrd ⟨k.val, by omega⟩ : ℝ)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k.val < r.val := (Finset.mem_filter.mp hk).2
        have hle : vOrd ⟨k.val + 1, by omega⟩ ≤ w i := by
          rw [← hr']; exact vOrd.monotone (Fin.mk_le_mk.mpr (by omega))
        dsimp only [lam, e]; simp [hle]
      have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (m_v - 1) => ¬k.val < r.val), lam k * e k i = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hge : r.val ≤ k.val := Nat.le_of_not_lt (Finset.mem_filter.mp hk).2
        have hgt : w i < vOrd ⟨k.val + 1, by omega⟩ := by
          rw [← hr']; exact vOrd.strictMono (Fin.mk_lt_mk.mpr (by omega))
        dsimp only [e]; simp [not_le.mpr hgt]
      rw [h1, h2, add_zero]
    rw [hsplit, htele r.val (Nat.le_sub_one_of_lt r.isLt), hvOrd_0, Int.cast_zero, sub_zero]
    have hrmk : (⟨r.val, by omega⟩ : Fin m_v) = r := Fin.ext rfl
    rw [hrmk, hr']
  -- Linearity of `hO` on the alcove simplex!
  have hv_ok : ∀ k : Fin (m_v - 1), 0 < vOrd ⟨k.val + 1, by omega⟩ ∧
      vOrd ⟨k.val + 1, by omega⟩ ≤ w_max ∧
      t * (vOrd ⟨k.val + 1, by omega⟩ : ℝ) < 1 / 2 := fun k => by
    have h1 : 0 < vOrd ⟨k.val + 1, by omega⟩ := by
      rw [← hvOrd_0]; exact vOrd.strictMono (Fin.mk_lt_mk.mpr (Nat.succ_pos _))
    have h2 : vOrd ⟨k.val + 1, by omega⟩ ≤ w_max := by
      rw [← hvOrd_top]; exact vOrd.monotone (Fin.mk_le_mk.mpr (by omega))
    have h3 : t * (vOrd ⟨k.val + 1, by omega⟩ : ℝ) < 1 / 2 := by
      have hle : (vOrd ⟨k.val + 1, by omega⟩ : ℝ) ≤ (w_max : ℝ) := by exact_mod_cast h2
      have := (ht_w i_max).2
      rw [hi_max] at this
      nlinarith
    exact ⟨h1, h2, h3⟩
  have hconv_alcove : hO (btP π A (fun i => t * (w i : ℝ))) =
      lam0 * hO (btP π A (fun _ => 0)) + ∑ k : Fin (m_v - 1), lam k * hO (btP π A (e k)) := by
    have hL : hO (btP π A (fun i => t * (w i : ℝ))) =
        ∑ p : Fin a × Fin a, phiPL (((uO p.1 : ℝ) - t * (w (σ.symm p.1) : ℝ)) -
          ((uO p.2 : ℝ) - t * (w (σ.symm p.2) : ℝ))) := by
      dsimp only [hO, uBT, O]; rw [hOD, hAtwD]
      exact hO_eq_sum_same_basis ha0 hπ0 hπ1 D (fun i => (uO i : ℝ)) (fun i => t * (w (σ.symm i) : ℝ))
    have h0 : hO (btP π A (fun _ => 0)) =
        ∑ p : Fin a × Fin a, phiPL (((uO p.1 : ℝ) - 0) - ((uO p.2 : ℝ) - 0)) := by
      dsimp only [hO, uBT, O]; rw [hOD, hA0D]
      exact hO_eq_sum_same_basis ha0 hπ0 hπ1 D (fun i => (uO i : ℝ)) (fun _ => 0)
    have hk_eq : ∀ k : Fin (m_v - 1), hO (btP π A (e k)) =
        ∑ p : Fin a × Fin a, phiPL (((uO p.1 : ℝ) - e k (σ.symm p.1)) -
          ((uO p.2 : ℝ) - e k (σ.symm p.2))) := fun k => by
      dsimp only [hO, uBT, O]
      rw [hOD, hAeD (vOrd ⟨k.val + 1, by omega⟩) (hv_ok k).1.le (hv_ok k).2.2]
      exact hO_eq_sum_same_basis ha0 hπ0 hπ1 D (fun i => (uO i : ℝ)) (fun i => e k (σ.symm i))
    rw [hL, h0]
    simp_rw [hk_eq, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    set d₀ : ℤ := uO p.1 - uO p.2
    have hcomb_p : ((uO p.1 : ℝ) - t * (w (σ.symm p.1) : ℝ)) -
        ((uO p.2 : ℝ) - t * (w (σ.symm p.2) : ℝ)) =
        lam0 * (((uO p.1 : ℝ) - 0) - ((uO p.2 : ℝ) - 0)) +
          ∑ k : Fin (m_v - 1), lam k * (((uO p.1 : ℝ) - e k (σ.symm p.1)) -
            ((uO p.2 : ℝ) - e k (σ.symm p.2))) := by
      have h1 := hcomb_i (σ.symm p.1)
      have h2 := hcomb_i (σ.symm p.2)
      have hsum_d : lam0 * ((uO p.1 : ℝ) - (uO p.2 : ℝ)) +
          ∑ k : Fin (m_v - 1), lam k * ((uO p.1 : ℝ) - (uO p.2 : ℝ)) =
          (uO p.1 : ℝ) - (uO p.2 : ℝ) := by
        rw [← Finset.sum_mul, ← add_mul, hlam_sum, one_mul]
      have hrew : ∑ k : Fin (m_v - 1), lam k * (((uO p.1 : ℝ) - e k (σ.symm p.1)) -
            ((uO p.2 : ℝ) - e k (σ.symm p.2))) =
          (∑ k : Fin (m_v - 1), lam k * ((uO p.1 : ℝ) - (uO p.2 : ℝ))) -
          (∑ k : Fin (m_v - 1), lam k * e k (σ.symm p.1)) +
          (∑ k : Fin (m_v - 1), lam k * e k (σ.symm p.2)) := by
        have : ∀ k : Fin (m_v - 1),
            lam k * (((uO p.1 : ℝ) - e k (σ.symm p.1)) - ((uO p.2 : ℝ) - e k (σ.symm p.2))) =
            lam k * ((uO p.1 : ℝ) - (uO p.2 : ℝ)) - lam k * e k (σ.symm p.1) +
            lam k * e k (σ.symm p.2) := fun _ => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hrew, sub_zero, sub_zero, ← h1, ← h2]
      linarith
    by_cases hge : w (σ.symm p.2) ≤ w (σ.symm p.1)
    · -- All points lie in `[d₀ - 1, d₀]`!
      have hx_lo : ((d₀ - 1 : ℤ) : ℝ) ≤ ((uO p.1 : ℝ) - t * (w (σ.symm p.1) : ℝ)) -
          ((uO p.2 : ℝ) - t * (w (σ.symm p.2) : ℝ)) := by
        push_cast [d₀]; linarith [(ht_w (σ.symm p.1)).2, (ht_w (σ.symm p.2)).1]
      have hx_hi : ((uO p.1 : ℝ) - t * (w (σ.symm p.1) : ℝ)) -
          ((uO p.2 : ℝ) - t * (w (σ.symm p.2) : ℝ)) ≤ ((d₀ - 1 : ℤ) : ℝ) + 1 := by
        have hle : t * (w (σ.symm p.2) : ℝ) ≤ t * (w (σ.symm p.1) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hge) ht0.le
        push_cast [d₀]; linarith
      have h0_lo : ((d₀ - 1 : ℤ) : ℝ) ≤ ((uO p.1 : ℝ) - 0) - ((uO p.2 : ℝ) - 0) := by
        push_cast [d₀]; linarith
      have h0_hi : ((uO p.1 : ℝ) - 0) - ((uO p.2 : ℝ) - 0) ≤ ((d₀ - 1 : ℤ) : ℝ) + 1 := by
        push_cast [d₀]; linarith
      have hk_in : ∀ k : Fin (m_v - 1),
          ((d₀ - 1 : ℤ) : ℝ) ≤ ((uO p.1 : ℝ) - e k (σ.symm p.1)) - ((uO p.2 : ℝ) - e k (σ.symm p.2)) ∧
          ((uO p.1 : ℝ) - e k (σ.symm p.1)) - ((uO p.2 : ℝ) - e k (σ.symm p.2)) ≤ ((d₀ - 1 : ℤ) : ℝ) + 1 := by
        intro k; dsimp only [e]; push_cast [d₀]
        split_ifs with h1 h2
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
        · omega
        · exact ⟨by linarith, by linarith⟩
      rw [phiPL_on_unit (d₀ - 1) hx_lo hx_hi, phiPL_on_unit (d₀ - 1) h0_lo h0_hi]
      have hrew_k : ∀ k : Fin (m_v - 1),
          lam k * phiPL (((uO p.1 : ℝ) - e k (σ.symm p.1)) - ((uO p.2 : ℝ) - e k (σ.symm p.2))) =
          (2 * ((d₀ - 1 : ℤ) : ℝ) + 1) * (lam k * (((uO p.1 : ℝ) - e k (σ.symm p.1)) - ((uO p.2 : ℝ) - e k (σ.symm p.2)))) -
          lam k * (((d₀ - 1 : ℤ) : ℝ) * (((d₀ - 1 : ℤ) : ℝ) + 1)) := fun k => by
        rw [phiPL_on_unit (d₀ - 1) (hk_in k).1 (hk_in k).2]; ring
      simp_rw [hrew_k]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hcomb_p]
      have hconst : lam0 * (((d₀ - 1 : ℤ) : ℝ) * (((d₀ - 1 : ℤ) : ℝ) + 1)) +
          (∑ k : Fin (m_v - 1), lam k) * (((d₀ - 1 : ℤ) : ℝ) * (((d₀ - 1 : ℤ) : ℝ) + 1)) =
          ((d₀ - 1 : ℤ) : ℝ) * (((d₀ - 1 : ℤ) : ℝ) + 1) := by
        rw [← add_mul, hlam_sum, one_mul]
      linarith
    · -- All points lie in `[d₀, d₀ + 1]`!
      have hlt : w (σ.symm p.1) < w (σ.symm p.2) := not_le.mp hge
      have hx_lo : (d₀ : ℝ) ≤ ((uO p.1 : ℝ) - t * (w (σ.symm p.1) : ℝ)) -
          ((uO p.2 : ℝ) - t * (w (σ.symm p.2) : ℝ)) := by
        have hle : t * (w (σ.symm p.1) : ℝ) ≤ t * (w (σ.symm p.2) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hlt.le) ht0.le
        push_cast [d₀]; linarith
      have hx_hi : ((uO p.1 : ℝ) - t * (w (σ.symm p.1) : ℝ)) -
          ((uO p.2 : ℝ) - t * (w (σ.symm p.2) : ℝ)) ≤ (d₀ : ℝ) + 1 := by
        push_cast [d₀]; linarith [(ht_w (σ.symm p.1)).1, (ht_w (σ.symm p.2)).2]
      have h0_lo : (d₀ : ℝ) ≤ ((uO p.1 : ℝ) - 0) - ((uO p.2 : ℝ) - 0) := by
        push_cast [d₀]; linarith
      have h0_hi : ((uO p.1 : ℝ) - 0) - ((uO p.2 : ℝ) - 0) ≤ (d₀ : ℝ) + 1 := by
        push_cast [d₀]; linarith
      have hk_in : ∀ k : Fin (m_v - 1),
          (d₀ : ℝ) ≤ ((uO p.1 : ℝ) - e k (σ.symm p.1)) - ((uO p.2 : ℝ) - e k (σ.symm p.2)) ∧
          ((uO p.1 : ℝ) - e k (σ.symm p.1)) - ((uO p.2 : ℝ) - e k (σ.symm p.2)) ≤ (d₀ : ℝ) + 1 := by
        intro k; dsimp only [e]; push_cast [d₀]
        split_ifs with h1 h2
        · exact ⟨by linarith, by linarith⟩
        · omega
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
      rw [phiPL_on_unit d₀ hx_lo hx_hi, phiPL_on_unit d₀ h0_lo h0_hi]
      have hrew_k : ∀ k : Fin (m_v - 1),
          lam k * phiPL (((uO p.1 : ℝ) - e k (σ.symm p.1)) - ((uO p.2 : ℝ) - e k (σ.symm p.2))) =
          (2 * (d₀ : ℝ) + 1) * (lam k * (((uO p.1 : ℝ) - e k (σ.symm p.1)) - ((uO p.2 : ℝ) - e k (σ.symm p.2)))) -
          lam k * ((d₀ : ℝ) * ((d₀ : ℝ) + 1)) := fun k => by
        rw [phiPL_on_unit d₀ (hk_in k).1 (hk_in k).2]; ring
      simp_rw [hrew_k]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hcomb_p]
      have hconst : lam0 * ((d₀ : ℝ) * ((d₀ : ℝ) + 1)) +
          (∑ k : Fin (m_v - 1), lam k) * ((d₀ : ℝ) * ((d₀ : ℝ) + 1)) =
          (d₀ : ℝ) * ((d₀ : ℝ) + 1) := by
        rw [← add_mul, hlam_sum, one_mul]
      linarith
  -- Find `k_best` with `hO (btP A (e k_best)) < hO (btP A 0)`!
  rw [hconv_alcove] at hstrict
  have hex_k : ∃ k : Fin (m_v - 1), hO (btP π A (e k)) < hO (btP π A (fun _ => 0)) := by
    by_contra hall; push Not at hall
    have hge_sum : ∑ k : Fin (m_v - 1), lam k * hO (btP π A (fun _ => 0)) ≤
        ∑ k : Fin (m_v - 1), lam k * hO (btP π A (e k)) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hall k) (hlam_pos k).le
    rw [← Finset.sum_mul] at hge_sum
    have htot : lam0 * hO (btP π A (fun _ => 0)) +
        (∑ k : Fin (m_v - 1), lam k) * hO (btP π A (fun _ => 0)) = hO (btP π A (fun _ => 0)) := by
      rw [← add_mul, hlam_sum, one_mul]
    linarith
  obtain ⟨k_best, hk_best⟩ := hex_k
  refine ⟨vOrd ⟨k_best.val + 1, by omega⟩, (hv_ok k_best).1, (hv_ok k_best).2.1, ?_⟩
  have hL : hO (btP π A (e k_best)) = (@dist _ instM.toDist O (btP π A (e k_best))) ^ 2 := by
    rw [hAeD (vOrd ⟨k_best.val + 1, by omega⟩) (hv_ok k_best).1.le (hv_ok k_best).2.2]
    have he_int : (fun i : Fin a => if vOrd ⟨k_best.val + 1, by omega⟩ ≤ w (σ.symm i) then (1 : ℝ) else 0) =
        fun i => ((if vOrd ⟨k_best.val + 1, by omega⟩ ≤ w (σ.symm i) then (1 : ℤ) else 0 : ℤ) : ℝ) :=
      funext fun i => by split_ifs <;> simp
    rw [he_int]
    exact hhO_int D uO _ hOD
  have hR : hO (btP π A (fun _ => 0)) = (@dist _ instM.toDist O (btP π A (fun _ => 0))) ^ 2 := by
    rw [hA0D]
    have hz0 : (fun _ : Fin a => (0 : ℝ)) = fun i => ((0 : ℤ) : ℝ) := by simp
    rw [hz0]; exact hhO_int D uO (fun _ => 0) hOD
  rw [hL, hR] at hk_best
  have hd_nn1 : 0 ≤ @dist _ instM.toDist O (btP π A (e k_best)) :=
    @dist_nonneg _ instM.toPseudoMetricSpace _ _
  have hd_nn2 : 0 ≤ @dist _ instM.toDist O (btP π A (fun _ => 0)) :=
    @dist_nonneg _ instM.toPseudoMetricSpace _ _
  nlinarith

/-- Master vertex geometry theorem for `HcFirstVertexPiecesAndFiniteTemplates` Parts 1–3! -/
theorem bt_vertex_geometry [ProperSpace F] {a : ℕ} {π : F}
    (ha : 1 < a) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hval : ∀ r : F, r ≠ 0 → ∃ k : ℤ, ‖r‖ = ‖π‖ ^ k)
    (instM : MetricSpace (BTNorm (a := a) π))
    (ballBT : ℕ → BTNorm (a := a) π → Set (Matrix (Fin a) (Fin a) F))
    (hdist_inv : ∀ (g : (Matrix (Fin a) (Fin a) F)ˣ) (X Y : BTNorm (a := a) π),
      @dist _ instM.toDist (g • X) (g • Y) = @dist _ instM.toDist X Y)
    (hdist_apt : ∀ (A : (Matrix (Fin a) (Fin a) F)ˣ) (y z : Fin a → ℝ),
      (@dist _ instM.toDist (btP π A y) (btP π A z)) ^ 2 =
        ∑ i : Fin a, ∑ l : Fin a, ((y i - y l) - (z i - z l)) ^ 2)
    (hball_char : ∀ (m : ℕ) (A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℝ)
      (Z : Matrix (Fin a) (Fin a) F),
      Z ∈ ballBT m (btP π A y) ↔
        ∀ i l, ‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F) * Z * (A : Matrix (Fin a) (Fin a) F)) i l‖ *
          ‖π‖ ^ (y i - y l) ≤ ‖π‖ ^ (-(m : ℤ)))
    (hball_equiv : ∀ (m : ℕ) (g : (Matrix (Fin a) (Fin a) F)ˣ) (X : BTNorm (a := a) π),
      (fun Z : Matrix (Fin a) (Fin a) F =>
        (g : Matrix (Fin a) (Fin a) F) * Z * (↑g⁻¹ : Matrix (Fin a) (Fin a) F)) '' ballBT m X =
        ballBT m (g • X))
    (g : ℕ → (Matrix (Fin a) (Fin a) F)ˣ) (y : ℕ → Fin a → ℤ)
    (u v : ℕ → (Matrix (Fin a) (Fin a) F)ˣ)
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
          Matrix.diagonal (fun _ => (c : F))) → i = j) :
    let M := Matrix (Fin a) (Fin a) F
    let ht := fun n => Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y n i - y n j : ℤ) : ℝ) ^ 2)
    let ballA := fun (m : ℕ) (A : Mˣ) (p : Fin a → ℝ) =>
      {Z : M | ∀ i j, ‖((↑A⁻¹ : M) * Z * (A : M)) i j‖ ≤ ‖π‖ ^ (-(m : ℝ) - p i + p j)}
    let face := fun p : Fin a → ℝ => {q : Fin a → ℝ | ∀ i j (k : ℤ),
      ((k : ℝ) < p i - p j ↔ (k : ℝ) < q i - q j) ∧ (p i - p j < (k : ℝ) ↔ q i - q j < (k : ℝ))}
    ∃ (instAct : MulAction Mˣ ℕ) (nb : ℕ → Finset ℕ),
      (∀ n, ht n = @dist _ instM.toDist (btP π 1 (fun _ => 0)) (btP π (g n) (fun _ => 0))) ∧
      btP π (g 0) (fun _ => 0) = btP π 1 (fun _ => 0) ∧
      (∀ (A : Mˣ) (n : ℕ),
        btP π (g (@SMul.smul Mˣ ℕ instAct.toSMul A n)) (fun _ => 0) = btP π (A * g n) (fun _ => 0)) ∧
      (∀ (m : ℕ) (A : Mˣ) (n : ℕ),
        (fun Z : M => (A : M) * Z * (↑A⁻¹ : M)) '' ballBT m (btP π (g n) (fun _ => 0)) =
          ballBT m (btP π (g (@SMul.smul Mˣ ℕ instAct.toSMul A n)) (fun _ => 0))) ∧
      (∀ (k : Mˣ), unitO k → ∀ n : ℕ, ht (@SMul.smul Mˣ ℕ instAct.toSMul k n) = ht n) ∧
      (∀ n : ℕ, ∃ A : Mˣ, @SMul.smul Mˣ ℕ instAct.toSMul A n = 0) ∧
      (∀ (A : Mˣ) (n u₀ : ℕ), u₀ ∈ nb n ↔
        @SMul.smul Mˣ ℕ instAct.toSMul A u₀ ∈ nb (@SMul.smul Mˣ ℕ instAct.toSMul A n)) ∧
      (∀ (m : ℕ) (y₀ z₀ : ℕ), z₀ < y₀ →
        ∃ (A : Mˣ) (pos : ℕ → Fin a → ℝ) (t : ℝ) (S : Finset ℕ),
          0 < t ∧ t < 1 ∧
          ballBT m (btP π (g y₀) (fun _ => 0)) = ballA m A (pos y₀) ∧
          ballBT m (btP π (g z₀) (fun _ => 0)) = ballA m A (pos z₀) ∧
          S ⊆ nb y₀ ∧ (∃ u₀ ∈ S, u₀ < y₀) ∧
          ∀ u₀ ∈ S, ballBT m (btP π (g u₀) (fun _ => 0)) = ballA m A (pos u₀) ∧
            pos u₀ ∈ closure (face (fun i => (1 - t) * pos y₀ i + t * pos z₀ i))) := by
  classical
  intro M ht ballA face
  have ha0 : 0 < a := by omega
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp hπ0.ne'
  obtain ⟨hinj, hex_uniq⟩ := btP_gn_inj ha hπ0 hval g hrep huniq
  -- Step 1: `ht n = dist (btP 1 0) (btP (g n) 0)` and `btP (g 0) 0 = btP 1 0`!
  have hht_eq : ∀ n : ℕ, ht n = @dist _ instM.toDist (btP π 1 (fun _ => 0)) (btP π (g n) (fun _ => 0)) := by
    intro n
    have hgn := (btP_gn_eq_diag hπ0 (g n) (u n) (v n) (y n) (hdecomp n).1 (hdecomp n).2.1 (hdecomp n).2.2).2
    have h1u : btP π 1 (fun _ => 0) = btP π (u n) (fun _ => 0) := by
      have := btP_unitO_right π 1 (u n) (hdecomp n).1
      rw [one_mul] at this
      exact this.symm
    have hsq : (@dist _ instM.toDist (btP π 1 (fun _ => 0)) (btP π (g n) (fun _ => 0))) ^ 2 =
        ∑ i : Fin a, ∑ j : Fin a, ((y n i - y n j : ℤ) : ℝ) ^ 2 := by
      rw [h1u, hgn, hdist_apt (u n)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    have hd_nn : 0 ≤ @dist _ instM.toDist (btP π 1 (fun _ => 0)) (btP π (g n) (fun _ => 0)) :=
      @dist_nonneg _ instM.toPseudoMetricSpace _ _
    dsimp only [ht]; rw [← hsq, Real.sqrt_sq hd_nn]
  have hbtP_g0 : btP π (g 0) (fun _ => 0) = btP π 1 (fun _ => 0) := by
    obtain ⟨n₀, hn₀, _⟩ := hex_uniq 1
    have h0 : ht n₀ = 0 := by
      rw [hht_eq n₀, hn₀, @dist_self _ instM.toPseudoMetricSpace]
    have hle : ht 0 ≤ ht n₀ := hmono (Nat.zero_le n₀)
    have hht0 : ht 0 = 0 := le_antisymm (h0 ▸ hle) (Real.sqrt_nonneg _)
    rw [hht_eq 0] at hht0
    exact ((@dist_eq_zero _ instM _ _).mp hht0).symm
  -- Step 2: `MulAction Mˣ ℕ`!
  let actFun : Mˣ → ℕ → ℕ := fun A n => Classical.choose (hex_uniq (A * g n))
  have hact_spec : ∀ (A : Mˣ) (n : ℕ),
      btP π (g (actFun A n)) (fun _ => 0) = btP π (A * g n) (fun _ => 0) := fun A n =>
    (Classical.choose_spec (hex_uniq (A * g n))).1.symm
  let instAct : MulAction Mˣ ℕ :=
    { smul := actFun
      one_smul := fun n => hinj (actFun 1 n) n (by rw [hact_spec, one_mul])
      mul_smul := fun A B n => hinj (actFun (A * B) n) (actFun A (actFun B n)) (by
        rw [hact_spec, hact_spec]
        have h1 : btP π (A * g (actFun B n)) (fun _ => 0) = A • btP π (g (actFun B n)) (fun _ => 0) := rfl
        have h2 : btP π (A * B * g n) (fun _ => 0) = A • btP π (B * g n) (fun _ => 0) := by
          rw [mul_assoc]; rfl
        rw [h1, h2, hact_spec B n]) }
  have hact_bt : ∀ (A : Mˣ) (n : ℕ),
      btP π (g (@SMul.smul Mˣ ℕ instAct.toSMul A n)) (fun _ => 0) = A • btP π (g n) (fun _ => 0) :=
    fun A n => hact_spec A n
  have hact_ball : ∀ (m : ℕ) (A : Mˣ) (n : ℕ),
      (fun Z : M => (A : M) * Z * (↑A⁻¹ : M)) '' ballBT m (btP π (g n) (fun _ => 0)) =
        ballBT m (btP π (g (@SMul.smul Mˣ ℕ instAct.toSMul A n)) (fun _ => 0)) := fun m A n => by
    rw [hball_equiv m A (btP π (g n) (fun _ => 0)), hact_bt A n]
  have hact_ht_unitO : ∀ (k : Mˣ), unitO k → ∀ n : ℕ,
      ht (@SMul.smul Mˣ ℕ instAct.toSMul k n) = ht n := fun k hk n => by
    rw [hht_eq, hht_eq, hact_bt k n]
    have hk_fix : (k : (Matrix (Fin a) (Fin a) F)ˣ) • btP π (1 : (Matrix (Fin a) (Fin a) F)ˣ) (fun _ => 0) =
        btP π (1 : (Matrix (Fin a) (Fin a) F)ˣ) (fun _ => 0) := by
      change btP π (k * 1) (fun _ => 0) = btP π 1 (fun _ => 0)
      rw [mul_one]
      have := btP_unitO_right π 1 k hk
      rwa [one_mul] at this
    calc @dist _ instM.toDist (btP π 1 (fun _ => 0)) ((k : (Matrix (Fin a) (Fin a) F)ˣ) • btP π (g n) (fun _ => 0))
        = @dist _ instM.toDist ((k : (Matrix (Fin a) (Fin a) F)ˣ) • btP π (1 : (Matrix (Fin a) (Fin a) F)ˣ) (fun _ => 0))
            ((k : (Matrix (Fin a) (Fin a) F)ˣ) • btP π (g n) (fun _ => 0)) := by rw [hk_fix]
      _ = @dist _ instM.toDist (btP π 1 (fun _ => 0)) (btP π (g n) (fun _ => 0)) := hdist_inv k _ _
  have hact_trans : ∀ n : ℕ, ∃ A : Mˣ, @SMul.smul Mˣ ℕ instAct.toSMul A n = 0 := fun n =>
    ⟨g 0 * (g n)⁻¹, hinj _ 0 (by
      change btP π (g (actFun (g 0 * (g n)⁻¹) n)) (fun _ => 0) = btP π (g 0) (fun _ => 0)
      rw [hact_spec, mul_assoc, inv_mul_cancel, mul_one])⟩
  -- Step 3: `nb n := {u | dist (btP (g n) 0) (btP (g u) 0) ≤ a}`!
  have hnb_fin : ∀ n : ℕ, {u₀ : ℕ | @dist _ instM.toDist (btP π (g n) (fun _ => 0))
      (btP π (g u₀) (fun _ => 0)) ≤ (a : ℝ)}.Finite := by
    intro n
    let R : NNReal := ⟨(a : ℝ), Nat.cast_nonneg a⟩
    have h0_fin : {u₀ : ℕ | @dist _ instM.toDist (btP π 1 (fun _ => 0))
        (btP π (g u₀) (fun _ => 0)) ≤ (a : ℝ)}.Finite := by
      have heq : {u₀ : ℕ | @dist _ instM.toDist (btP π 1 (fun _ => 0))
          (btP π (g u₀) (fun _ => 0)) ≤ (a : ℝ)} = {u₀ : ℕ | ht u₀ ≤ (R : ℝ)} := by
        ext u₀; simp only [Set.mem_ofPred_eq, hht_eq u₀]; rfl
      rw [heq]; exact hfin R
    refine (h0_fin.image (fun u₀ => actFun (g n) u₀)).subset ?_
    intro u₀ hu₀
    refine ⟨actFun (g n)⁻¹ u₀, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq] at hu₀ ⊢
      have h1 : @dist _ instM.toDist (btP π 1 (fun _ => 0)) (btP π (g (actFun (g n)⁻¹ u₀)) (fun _ => 0)) =
          @dist _ instM.toDist (btP π (g n) (fun _ => 0)) (btP π (g u₀) (fun _ => 0)) := by
        rw [hact_spec, ← hdist_inv (g n)]
        have hL : (g n) • btP π 1 (fun _ => 0) = btP π (g n) (fun _ => 0) := by
          change btP π (g n * 1) (fun _ => 0) = _; rw [mul_one]
        have hR : (g n) • btP π ((g n)⁻¹ * g u₀) (fun _ => 0) = btP π (g u₀) (fun _ => 0) := by
          change btP π (g n * ((g n)⁻¹ * g u₀)) (fun _ => 0) = _; rw [← mul_assoc, mul_inv_cancel, one_mul]
        rw [hL, hR]
      rwa [h1]
    · exact hinj _ u₀ (by
        rw [hact_spec]
        have h1 : btP π (g n * g (actFun (g n)⁻¹ u₀)) (fun _ => 0) =
            (g n) • btP π (g (actFun (g n)⁻¹ u₀)) (fun _ => 0) := rfl
        rw [h1, hact_spec]
        change btP π (g n * ((g n)⁻¹ * g u₀)) (fun _ => 0) = _
        rw [← mul_assoc, mul_inv_cancel, one_mul])
  let nb : ℕ → Finset ℕ := fun n => (hnb_fin n).toFinset
  have hnb_mem : ∀ n u₀ : ℕ, u₀ ∈ nb n ↔
      @dist _ instM.toDist (btP π (g n) (fun _ => 0)) (btP π (g u₀) (fun _ => 0)) ≤ (a : ℝ) := by
    intro n u₀; simp [nb]
  have hnb_equiv : ∀ (A : Mˣ) (n u₀ : ℕ), u₀ ∈ nb n ↔
      @SMul.smul Mˣ ℕ instAct.toSMul A u₀ ∈ nb (@SMul.smul Mˣ ℕ instAct.toSMul A n) := by
    intro A n u₀
    rw [hnb_mem, hnb_mem, hact_bt A n, hact_bt A u₀, hdist_inv A]
  -- Helper: `ballBT m (btP π A p) = ballA m A p`!
  have hball_eq : ∀ (m : ℕ) (A : Mˣ) (p : Fin a → ℝ), ballBT m (btP π A p) = ballA m A p := by
    intro m A p; ext Z
    rw [hball_char m A p Z]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    have hp_pos : 0 < ‖π‖ ^ (p i - p j) := Real.rpow_pos_of_pos hπ0 _
    rw [← le_div_iff₀ hp_pos, ← Real.rpow_intCast, ← Real.rpow_sub hπ0]
    have hexp : ((-(m : ℤ) : ℤ) : ℝ) - (p i - p j) = -(m : ℝ) - p i + p j := by push_cast; ring
    rw [hexp]
  -- Step 4: Neighbor reduction for `z₀ < y₀`!
  refine ⟨instAct, nb, hht_eq, hbtP_g0, hact_spec, hact_ball, hact_ht_unitO, hact_trans, hnb_equiv, ?_⟩
  intro m y₀ z₀ hzlt
  let Y0 : BTNorm (a := a) π := btP π (g y₀) (fun _ => 0)
  let Z0 : BTNorm (a := a) π := btP π (g z₀) (fun _ => 0)
  obtain ⟨E, pY, pZ, hY0, hZ0, _⟩ := btSeg_spec hπ0 hπ1 Y0 Z0
  let i₀ : Fin a := ⟨0, ha0⟩
  have hY_int := btP_int_diff hπ0 hπ1 hval E (g y₀) pY hY0.symm
  choose kY hkY using fun i => hY_int i i₀
  let A : Mˣ := E * diagZpowUnit hπ_ne (-kY)
  have hYA : Y0 = btP π A (fun _ => 0) := by
    rw [hY0]
    have h1 : btP π E pY = btP π E (fun i => (kY i : ℝ)) := by
      have hs : pY = fun i => (kY i : ℝ) + pY i₀ := funext fun i => by linarith [hkY i]
      rw [hs]; exact btP_add_const hπ0 E _ _
    rw [h1, btP_eq_iff]
    refine ⟨1, zero_lt_one, fun w => ?_⟩
    rw [one_mul, ← normAt_shift_int hπ0 E (fun i => (kY i : ℝ)) (-kY) w]
    have hz : (fun i : Fin a => (kY i : ℝ) + ((-kY) i : ℝ)) = fun _ => 0 := funext fun i => by simp
    rw [hz]
  have hZA_raw : Z0 = btP π A (fun i => pZ i - (kY i : ℝ)) := by
    rw [hZ0, btP_eq_iff]
    refine ⟨1, zero_lt_one, fun w => ?_⟩
    rw [one_mul, ← normAt_shift_int hπ0 E pZ (-kY) w]
    have hs : (fun i : Fin a => pZ i + ((-kY) i : ℝ)) = fun i => pZ i - (kY i : ℝ) :=
      funext fun i => by simp [sub_eq_add_neg]
    rw [hs]
  have hZ_int := btP_int_diff hπ0 hπ1 hval A (g z₀) (fun i => pZ i - (kY i : ℝ)) hZA_raw.symm
  choose w₀ hw₀ using fun i => hZ_int i i₀
  have hne_fin : (Finset.univ : Finset (Fin a)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨i_min, _, hi_min_le⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin a)) w₀ hne_fin
  let w : Fin a → ℤ := fun i => w₀ i - w₀ i_min
  have hw_nn : ∀ i : Fin a, 0 ≤ w i := fun i => sub_nonneg.mpr (hi_min_le i (Finset.mem_univ i))
  have hw_min : w i_min = 0 := sub_self _
  have hZA : Z0 = btP π A (fun i => (w i : ℝ)) := by
    rw [hZA_raw]
    have hs : (fun i : Fin a => pZ i - (kY i : ℝ)) =
        fun i => (w i : ℝ) + ((w₀ i_min : ℝ) + (pZ i₀ - (kY i₀ : ℝ))) := funext fun i => by
      dsimp only [w]; push_cast; linarith [hw₀ i]
    rw [hs]; exact btP_add_const hπ0 A _ _
  obtain ⟨i_max, _, hi_max_ge⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin a)) w hne_fin
  set w_max : ℤ := w i_max
  have hw_le_max : ∀ i : Fin a, w i ≤ w_max := fun i => hi_max_ge i (Finset.mem_univ i)
  have hw_max_pos : 1 ≤ w_max := by
    by_contra hlt; push Not at hlt
    have hw0 : ∀ i : Fin a, w i = 0 := fun i => le_antisymm (by have := hw_le_max i; omega) (hw_nn i)
    have hYZ : Y0 = Z0 := by rw [hYA, hZA]; congr 1; funext i; simp [hw0 i]
    exact hzlt.ne (hinj y₀ z₀ hYZ).symm
  -- Helper: any `0/1` step `e` has distance `≤ a` from `Y0 = btP A 0`!
  have hstep_dist : ∀ e : Fin a → ℝ, (∀ i, e i = 0 ∨ e i = 1) →
      @dist _ instM.toDist Y0 (btP π A e) ≤ (a : ℝ) := by
    intro e he
    have hsq : (@dist _ instM.toDist Y0 (btP π A e)) ^ 2 ≤ (a : ℝ) ^ 2 := by
      rw [hYA, hdist_apt A]
      have hterm : ∀ i j : Fin a, ((0 - 0) - (e i - e j)) ^ 2 ≤ 1 := fun i j => by
        rcases he i with hi | hi <;> rcases he j with hj | hj <;> rw [hi, hj] <;> norm_num
      calc ∑ i : Fin a, ∑ j : Fin a, ((0 - 0) - (e i - e j)) ^ 2
          ≤ ∑ _i : Fin a, ∑ _j : Fin a, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = (a : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, sq]
    have hd_nn : 0 ≤ @dist _ instM.toDist Y0 (btP π A e) :=
      @dist_nonneg _ instM.toPseudoMetricSpace _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) a]
  by_cases hw1 : w_max = 1
  · -- Case 1: `z₀` is ALREADY a `0/1` neighbor of `y₀`!
    have hw_01 : ∀ i : Fin a, (w i : ℝ) = 0 ∨ (w i : ℝ) = 1 := fun i => by
      have h1 := hw_nn i; have h2 := hw_le_max i
      have : w i = 0 ∨ w i = 1 := by omega
      rcases this with h | h <;> simp [h]
    have hz_nb : z₀ ∈ nb y₀ := (hnb_mem y₀ z₀).mpr (by
      change @dist _ instM.toDist Y0 Z0 ≤ (a : ℝ)
      rw [hZA]; exact hstep_dist _ hw_01)
    let pos : ℕ → Fin a → ℝ := fun n => if n = y₀ then (fun _ => 0) else (fun i => (w i : ℝ))
    refine ⟨A, pos, 1 / 4, {z₀}, by norm_num, by norm_num, ?_, ?_,
      Finset.singleton_subset_iff.mpr hz_nb, ⟨z₀, Finset.mem_singleton_self z₀, hzlt⟩, ?_⟩
    · change ballBT m Y0 = _; rw [hYA, hball_eq]; simp [pos]
    · change ballBT m Z0 = _; rw [hZA, hball_eq]; simp [pos, hzlt.ne]
    · intro u₀ hu₀
      rw [Finset.mem_singleton.mp hu₀]
      refine ⟨by change ballBT m Z0 = _; rw [hZA, hball_eq]; simp [pos, hzlt.ne], ?_⟩
      have hpos_y : pos y₀ = fun _ => 0 := by simp [pos]
      have hpos_z : pos z₀ = fun i => if (1 : ℤ) ≤ w i then (1 : ℝ) else 0 := funext fun i => by
        simp only [pos, hzlt.ne, ↓reduceIte]
        have h1 := hw_nn i; have h2 := hw_le_max i
        have : w i = 0 ∨ w i = 1 := by omega
        rcases this with h | h <;> simp [h]
      have hcomb : (fun i : Fin a => (1 - (1 / 4 : ℝ)) * pos y₀ i + (1 / 4 : ℝ) * pos z₀ i) =
          fun i => (1 / 4 : ℝ) * (w i : ℝ) := funext fun i => by
        simp [pos, hzlt.ne]
      rw [hcomb, hpos_z]
      refine mem_closure_face_of_unit_step w (by norm_num) (fun i => ?_) 1
      have h1 : (0 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hw_nn i
      have h2 : (w i : ℝ) ≤ 1 := by exact_mod_cast (hw1 ▸ hw_le_max i)
      exact ⟨by linarith, by linarith⟩
  · -- Case 2: `2 ≤ w_max`!
    have hw_ge2 : 2 ≤ w_max := by omega
    have hdist_le : @dist _ instM.toDist (btP π 1 (fun _ => 0)) (btP π A (fun i => (w i : ℝ))) ≤
        @dist _ instM.toDist (btP π 1 (fun _ => 0)) (btP π A (fun _ => 0)) := by
      rw [← hZA, ← hYA]
      change @dist _ instM.toDist (btP π 1 (fun _ => 0)) (btP π (g z₀) (fun _ => 0)) ≤
        @dist _ instM.toDist (btP π 1 (fun _ => 0)) (btP π (g y₀) (fun _ => 0))
      rw [← hht_eq z₀, ← hht_eq y₀]
      exact hmono hzlt.le
    obtain ⟨v₀, hv₀_pos, hv₀_le, hv₀_lt⟩ := bt_vertex_neighbor_wide ha hπ0 hπ1 hval instM hdist_apt
      A w hw_nn ⟨i_min, hw_min⟩ w_max hw_ge2 hw_le_max ⟨i_max, rfl⟩ hdist_le
    let e : Fin a → ℝ := fun i => if v₀ ≤ w i then (1 : ℝ) else 0
    let eZ : Fin a → ℤ := fun i => if v₀ ≤ w i then 1 else 0
    have he_eq : btP π A e = btP π (A * diagZpowUnit hπ_ne (-eZ)) (fun _ => 0) := by
      rw [btP_eq_iff]; refine ⟨1, zero_lt_one, fun x => ?_⟩
      rw [one_mul, ← normAt_shift_int hπ0 A e (-eZ) x]
      have hz : (fun i : Fin a => e i + ((-eZ) i : ℝ)) = fun _ => 0 := funext fun i => by
        simp only [e, eZ, Pi.neg_apply]; split_ifs <;> simp
      rw [hz]
    obtain ⟨u_best, hu_best, _⟩ := hex_uniq (A * diagZpowUnit hπ_ne (-eZ))
    have hu_bt : btP π (g u_best) (fun _ => 0) = btP π A e := by rw [← hu_best, ← he_eq]
    have hu_lt_y : u_best < y₀ := by
      by_contra hge; push Not at hge
      have h1 : ht y₀ ≤ ht u_best := hmono hge
      rw [hht_eq y₀, hht_eq u_best, hu_bt] at h1
      change @dist _ instM.toDist (btP π 1 (fun _ => 0)) Y0 ≤ _ at h1
      rw [hYA] at h1
      exact not_lt_of_ge h1 hv₀_lt
    have hu_ne_z : u_best ≠ z₀ := by
      intro heq_uz
      have hbt_eq : btP π A e = btP π A (fun i => (w i : ℝ)) := by
        rw [← hu_bt, heq_uz]; exact hZA
      have hsq0 : ∑ i : Fin a, ∑ j : Fin a, ((e i - e j) - ((w i : ℝ) - (w j : ℝ))) ^ 2 = 0 := by
        rw [← hdist_apt A, hbt_eq, @dist_self _ instM.toPseudoMetricSpace]; norm_num
      have hterm0 : ((e i_max - e i_min) - ((w i_max : ℝ) - (w i_min : ℝ))) ^ 2 = 0 := by
        have hsum_i := Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg _) |>.mp hsq0 i_max (Finset.mem_univ _)
        exact Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _) |>.mp hsum_i i_min (Finset.mem_univ _)
      have hdiff0 : e i_max - e i_min = (w i_max : ℝ) - (w i_min : ℝ) := by
        nlinarith [sq_nonneg ((e i_max - e i_min) - ((w i_max : ℝ) - (w i_min : ℝ)))]
      have he_le1 : e i_max - e i_min ≤ 1 := by dsimp only [e]; split_ifs <;> linarith
      have hw_ge2' : (2 : ℝ) ≤ (w i_max : ℝ) - (w i_min : ℝ) := by
        rw [hw_min, Int.cast_zero, sub_zero]; exact_mod_cast hw_ge2
      linarith
    have hu_nb : u_best ∈ nb y₀ := (hnb_mem y₀ u_best).mpr (by
      rw [hu_bt]; exact hstep_dist e (fun i => by dsimp only [e]; split_ifs <;> simp))
    let t : ℝ := 1 / (3 * (w_max : ℝ) + 4)
    have hwmax_pos : (0 : ℝ) < (w_max : ℝ) := by exact_mod_cast (show (0 : ℤ) < w_max by omega)
    have ht0 : 0 < t := div_pos zero_lt_one (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let pos : ℕ → Fin a → ℝ := fun n =>
      if n = y₀ then (fun _ => 0) else if n = u_best then e else (fun i => (w i : ℝ))
    refine ⟨A, pos, t, {u_best}, ht0, ht1, ?_, ?_,
      Finset.singleton_subset_iff.mpr hu_nb, ⟨u_best, Finset.mem_singleton_self u_best, hu_lt_y⟩, ?_⟩
    · change ballBT m Y0 = _; rw [hYA, hball_eq]; simp [pos]
    · change ballBT m Z0 = _; rw [hZA, hball_eq]; simp [pos, hzlt.ne, hu_ne_z.symm]
    · intro u₀ hu₀
      rw [Finset.mem_singleton.mp hu₀]
      refine ⟨by rw [hu_bt, hball_eq]; simp [pos, hu_lt_y.ne], ?_⟩
      have hcomb : (fun i : Fin a => (1 - t) * pos y₀ i + t * pos z₀ i) =
          fun i => t * (w i : ℝ) := funext fun i => by
        simp [pos, hzlt.ne, hu_ne_z.symm]
      have hpos_u : pos u_best = e := by simp [pos, hu_lt_y.ne]
      rw [hcomb, hpos_u]
      refine mem_closure_face_of_unit_step w ht0 (fun i => ?_) v₀
      have h1 : (0 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hw_nn i
      have h2 : (w i : ℝ) ≤ (w_max : ℝ) := by exact_mod_cast hw_le_max i
      refine ⟨mul_nonneg ht0.le h1, ?_⟩
      dsimp only [t]
      rw [one_div_mul_eq_div, div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
      linarith

end VertexGeometry

end HcMatFourier
