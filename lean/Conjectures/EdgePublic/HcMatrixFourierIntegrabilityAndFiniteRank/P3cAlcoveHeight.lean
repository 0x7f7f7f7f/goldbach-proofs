import Conjectures.EdgePublic.HcMatrixFourierIntegrabilityAndFiniteRank.P3bBuildingMetric

noncomputable section

open Filter Topology
open scoped Classical BigOperators NNReal

namespace HcMatFourier

/-! ### Module 3c: Diagonal units, fractional-part invariance, piecewise-linear height, and Schur-convexity -/

section DiagAndFrac

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

omit [IsUltrametricDist F] in
/-- Product monotonicity on a `Finset` for nonnegative real functions. -/
lemma finset_prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ j ∈ s, 0 ≤ f j) (hfg : ∀ j ∈ s, f j ≤ g j) :
    ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.prod_insert hu]
    exact mul_le_mul (hfg u (Finset.mem_insert_self u s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
      ((hf u (Finset.mem_insert_self u s)).trans (hfg u (Finset.mem_insert_self u s)))

omit [IsUltrametricDist F] in
/-- Diagonal matrix of powers of `π` as a unit in `(Matrix (Fin a) (Fin a) F)ˣ`. -/
def diagZpowUnit {a : ℕ} {π : F} (hπ : π ≠ 0) (y : Fin a → ℤ) :
    (Matrix (Fin a) (Fin a) F)ˣ where
  val := Matrix.diagonal (fun i => π ^ (y i))
  inv := Matrix.diagonal (fun i => π ^ (-y i))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hπ)]
    · simp [h]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hπ)]
    · simp [h]

omit [IsUltrametricDist F] in
lemma diagZpowUnit_val {a : ℕ} {π : F} (hπ : π ≠ 0) (y : Fin a → ℤ) :
    ((diagZpowUnit hπ y : (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F) =
      Matrix.diagonal (fun i => π ^ (y i)) := rfl

omit [IsUltrametricDist F] in
lemma diagZpowUnit_inv {a : ℕ} {π : F} (hπ : π ≠ 0) (y : Fin a → ℤ) :
    ((↑((diagZpowUnit hπ y)⁻¹) : Matrix (Fin a) (Fin a) F)) =
      Matrix.diagonal (fun i => π ^ (-y i)) := rfl

omit [IsUltrametricDist F] in
/-- Scalar diagonal matrix `diag(c)` as a unit in `(Matrix (Fin a) (Fin a) F)ˣ`. -/
def diagScalarUnit {a : ℕ} (c : Fˣ) : (Matrix (Fin a) (Fin a) F)ˣ where
  val := Matrix.diagonal (fun _ => (c : F))
  inv := Matrix.diagonal (fun _ => (↑c⁻¹ : F))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]

omit [IsUltrametricDist F] in
lemma btP_diagScalar_right {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ) (c : Fˣ) :
    btP π (A * diagScalarUnit c) (fun _ => 0) = btP π A (fun _ => 0) := by
  let M := Matrix (Fin a) (Fin a) F
  rw [btP_eq_iff]
  refine ⟨‖(↑c⁻¹ : F)‖, norm_pos_iff.mpr (Units.ne_zero c⁻¹), fun v => ?_⟩
  have hmv : ∀ i : Fin a,
      ((↑((A * diagScalarUnit (a := a) c)⁻¹) : M).mulVec v) i = (↑c⁻¹ : F) * ((↑A⁻¹ : M).mulVec v) i := fun i => by
    have hinv : (↑((A * diagScalarUnit (a := a) c)⁻¹) : M) =
        (↑((diagScalarUnit (a := a) c)⁻¹) : M) * (↑A⁻¹ : M) := by
      rw [mul_inv_rev, Units.val_mul]
    rw [hinv, ← Matrix.mulVec_mulVec]
    change (Matrix.diagonal (fun _ : Fin a => (↑c⁻¹ : F))).mulVec ((↑A⁻¹ : M).mulVec v) i = _
    simp [Matrix.mulVec_diagonal]
  unfold normAt
  simp only [Real.rpow_zero, mul_one]
  have hfun : (fun i : Fin a => ‖((↑((A * diagScalarUnit (a := a) c)⁻¹) : M).mulVec v) i‖) =
      ‖(↑c⁻¹ : F)‖ • (fun i : Fin a => ‖((↑A⁻¹ : M).mulVec v) i‖) := funext fun i => by
    rw [hmv i, norm_mul, Pi.smul_apply, smul_eq_mul]
  change ‖fun i : Fin a => ‖((↑((A * diagScalarUnit (a := a) c)⁻¹) : M).mulVec v) i‖‖ = _
  rw [hfun, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]

/-- Helper: upper bound on `‖T.det‖ * ∏ ‖π‖^(y i)` from entrywise bounds `‖T i j‖ * ‖π‖^(y i) ≤ ‖π‖^(x j)`. -/
private lemma det_weighted_le {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖)
    (T : Matrix (Fin a) (Fin a) F) (x y : Fin a → ℝ)
    (hT : ∀ i j : Fin a, ‖T i j‖ * ‖π‖ ^ (y i) ≤ ‖π‖ ^ (x j)) :
    ‖T.det‖ * (∏ i : Fin a, ‖π‖ ^ (y i)) ≤ ∏ j : Fin a, ‖π‖ ^ (x j) := by
  have hpx_pos : 0 < ∏ j : Fin a, ‖π‖ ^ (x j) := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ0 _
  have hpy_pos : 0 < ∏ i : Fin a, ‖π‖ ^ (y i) := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ0 _
  rw [Matrix.det_apply, ← le_div_iff₀ hpy_pos]
  refine ultrametric_norm_sum_le Finset.univ _ (div_nonneg hpx_pos.le hpy_pos.le) fun σ _ => ?_
  rw [le_div_iff₀ hpy_pos, Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : F)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  have hy_prod : (∏ i : Fin a, ‖π‖ ^ (y i)) = ∏ j : Fin a, ‖π‖ ^ (y (σ j)) :=
    (Fintype.prod_equiv σ _ _ fun _ => rfl).symm
  rw [hsign, one_mul, hy_prod, ← Finset.prod_mul_distrib]
  exact finset_prod_le_prod_nn Finset.univ _ _
    (fun j _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hπ0.le _))
    (fun j _ => hT (σ j) j)

/-- Fundamental 5-line determinant trick: if `normAt π A x = normAt π D y` with `x, y ∈ [0, 1)^a`,
then `y` is a permutation of `x`! -/
lemma normAt_frac_perm {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hval : ∀ r : F, r ≠ 0 → ∃ k : ℤ, ‖r‖ = ‖π‖ ^ k)
    (A D : (Matrix (Fin a) (Fin a) F)ˣ) (x y : Fin a → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) (hy : ∀ i, 0 ≤ y i ∧ y i < 1)
    (heq : ∀ v, normAt π A x v = normAt π D y v) :
    ∃ σ : Equiv.Perm (Fin a), ∀ j : Fin a, y (σ j) = x j := by
  let M := Matrix (Fin a) (Fin a) F
  let T : M := (↑D⁻¹ : M) * (A : M)
  let Tinv : M := (↑A⁻¹ : M) * (D : M)
  have hTmul : T * Tinv = 1 := by
    dsimp [T, Tinv]
    simp only [mul_assoc]
    rw [← mul_assoc (A : M) (↑A⁻¹ : M), Units.mul_inv, one_mul, Units.inv_mul]
  have hdet_mul : ‖T.det‖ * ‖Tinv.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, hTmul, Matrix.det_one, norm_one]
  have hT_entry : ∀ i j : Fin a, ‖T i j‖ * ‖π‖ ^ (y i) ≤ ‖π‖ ^ (x j) := fun i j => by
    let v : Fin a → F := fun l => (A : M) l j
    have h1 := heq v
    rw [normAt_col] at h1
    have hle := le_normAt π D y v i
    have hmv : ((↑D⁻¹ : M).mulVec v) i = T i j := by
      change ∑ l, (↑D⁻¹ : M) i l * (A : M) l j = ((↑D⁻¹ : M) * (A : M)) i j
      rw [Matrix.mul_apply]
    rwa [hmv, ← h1] at hle
  have hTinv_entry : ∀ j i : Fin a, ‖Tinv j i‖ * ‖π‖ ^ (x j) ≤ ‖π‖ ^ (y i) := fun j i => by
    let v : Fin a → F := fun l => (D : M) l i
    have h1 := (heq v).symm
    rw [normAt_col] at h1
    have hle := le_normAt π A x v j
    have hmv : ((↑A⁻¹ : M).mulVec v) j = Tinv j i := by
      change ∑ l, (↑A⁻¹ : M) j l * (D : M) l i = ((↑A⁻¹ : M) * (D : M)) j i
      rw [Matrix.mul_apply]
    rwa [hmv, ← h1] at hle
  have hpx_pos : 0 < ∏ j : Fin a, ‖π‖ ^ (x j) := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ0 _
  have hpy_pos : 0 < ∏ i : Fin a, ‖π‖ ^ (y i) := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ0 _
  have hdetT_le : ‖T.det‖ * (∏ i : Fin a, ‖π‖ ^ (y i)) ≤ ∏ j : Fin a, ‖π‖ ^ (x j) :=
    det_weighted_le hπ0 T x y hT_entry
  have hdetTinv_le : ‖Tinv.det‖ * (∏ j : Fin a, ‖π‖ ^ (x j)) ≤ ∏ i : Fin a, ‖π‖ ^ (y i) :=
    det_weighted_le hπ0 Tinv y x hTinv_entry
  have hdetT_eq : ‖T.det‖ * (∏ i : Fin a, ‖π‖ ^ (y i)) = ∏ j : Fin a, ‖π‖ ^ (x j) := by
    refine le_antisymm hdetT_le ?_
    have hlhs : (‖T.det‖ * ∏ i : Fin a, ‖π‖ ^ (y i)) * (‖Tinv.det‖ * ∏ j : Fin a, ‖π‖ ^ (x j)) =
        (∏ j : Fin a, ‖π‖ ^ (x j)) * (∏ i : Fin a, ‖π‖ ^ (y i)) := by
      calc _ = (‖T.det‖ * ‖Tinv.det‖) * ((∏ j : Fin a, ‖π‖ ^ (x j)) * (∏ i : Fin a, ‖π‖ ^ (y i))) := by ring
        _ = _ := by rw [hdet_mul, one_mul]
    by_contra hlt; push Not at hlt
    have hTinv_pos : 0 < ‖Tinv.det‖ := by
      by_contra h0; push Not at h0
      have h0' : ‖Tinv.det‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [h0', mul_zero] at hdet_mul; norm_num at hdet_mul
    have hstrict : (‖T.det‖ * ∏ i : Fin a, ‖π‖ ^ (y i)) * (‖Tinv.det‖ * ∏ j : Fin a, ‖π‖ ^ (x j)) <
        (∏ j : Fin a, ‖π‖ ^ (x j)) * (∏ i : Fin a, ‖π‖ ^ (y i)) := by
      calc (‖T.det‖ * ∏ i : Fin a, ‖π‖ ^ (y i)) * (‖Tinv.det‖ * ∏ j : Fin a, ‖π‖ ^ (x j))
          < (∏ j : Fin a, ‖π‖ ^ (x j)) * (‖Tinv.det‖ * ∏ j : Fin a, ‖π‖ ^ (x j)) :=
            mul_lt_mul_of_pos_right hlt (mul_pos hTinv_pos hpx_pos)
        _ ≤ (∏ j : Fin a, ‖π‖ ^ (x j)) * (∏ i : Fin a, ‖π‖ ^ (y i)) :=
            mul_le_mul_of_nonneg_left hdetTinv_le hpx_pos.le
    linarith
  have hex_σ : ∃ σ : Equiv.Perm (Fin a),
      ∏ j : Fin a, ‖π‖ ^ (x j) ≤
        ‖(Equiv.Perm.sign σ : ℤ) • ∏ j : Fin a, T (σ j) j‖ * (∏ i : Fin a, ‖π‖ ^ (y i)) := by
    by_contra hall; push Not at hall
    have hlt : ‖T.det‖ < (∏ j : Fin a, ‖π‖ ^ (x j)) / (∏ i : Fin a, ‖π‖ ^ (y i)) := by
      rw [Matrix.det_apply]
      refine ultrametric_norm_sum_lt Finset.univ _ (div_pos hpx_pos hpy_pos) fun σ _ => ?_
      exact (lt_div_iff₀ hpy_pos).mpr (hall σ)
    have hlt' := (lt_div_iff₀ hpy_pos).mp hlt
    linarith
  obtain ⟨σ, hσ⟩ := hex_σ
  refine ⟨σ, fun j => ?_⟩
  rw [zsmul_eq_mul, norm_mul, norm_prod] at hσ
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : F)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  have hy_prod : (∏ i : Fin a, ‖π‖ ^ (y i)) = ∏ l : Fin a, ‖π‖ ^ (y (σ l)) :=
    (Fintype.prod_equiv σ _ _ fun _ => rfl).symm
  rw [hsign, one_mul, hy_prod, ← Finset.prod_mul_distrib] at hσ
  have hj_eq : ‖T (σ j) j‖ * ‖π‖ ^ (y (σ j)) = ‖π‖ ^ (x j) := by
    refine le_antisymm (hT_entry (σ j) j) ?_
    by_contra hlt; push Not at hlt
    have herase : ∏ l ∈ Finset.univ.erase j, (‖T (σ l) l‖ * ‖π‖ ^ (y (σ l))) ≤
        ∏ l ∈ Finset.univ.erase j, ‖π‖ ^ (x l) :=
      finset_prod_le_prod_nn _ _ _
        (fun l _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hπ0.le _))
        (fun l _ => hT_entry (σ l) l)
    have herase_pos : 0 < ∏ l ∈ Finset.univ.erase j, ‖π‖ ^ (x l) :=
      Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ0 _
    have hprod_lt : (‖T (σ j) j‖ * ‖π‖ ^ (y (σ j))) *
        ∏ l ∈ Finset.univ.erase j, (‖T (σ l) l‖ * ‖π‖ ^ (y (σ l))) <
        ‖π‖ ^ (x j) * ∏ l ∈ Finset.univ.erase j, ‖π‖ ^ (x l) := by
      calc _ ≤ (‖T (σ j) j‖ * ‖π‖ ^ (y (σ j))) * ∏ l ∈ Finset.univ.erase j, ‖π‖ ^ (x l) :=
            mul_le_mul_of_nonneg_left herase (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hπ0.le _))
        _ < ‖π‖ ^ (x j) * ∏ l ∈ Finset.univ.erase j, ‖π‖ ^ (x l) :=
            mul_lt_mul_of_pos_right hlt herase_pos
    rw [Finset.mul_prod_erase Finset.univ (fun l => ‖T (σ l) l‖ * ‖π‖ ^ (y (σ l))) (Finset.mem_univ j),
      Finset.mul_prod_erase Finset.univ (fun l => ‖π‖ ^ (x l)) (Finset.mem_univ j)] at hprod_lt
    linarith
  have hT_ne : T (σ j) j ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_mul] at hj_eq
    exact (Real.rpow_pos_of_pos hπ0 _).ne' hj_eq.symm
  obtain ⟨k, hk⟩ := hval (T (σ j) j) hT_ne
  rw [hk, ← Real.rpow_intCast, ← Real.rpow_add hπ0] at hj_eq
  have hlog := congrArg Real.log hj_eq
  rw [Real.log_rpow hπ0, Real.log_rpow hπ0] at hlog
  have hexp : (k : ℝ) + y (σ j) = x j := mul_right_cancel₀ (Real.log_neg hπ0 hπ1).ne hlog
  have hk0 : k = 0 := by
    have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [(hx j).1, (hy (σ j)).2]
    have h2 : (k : ℝ) < 1 := by linarith [(hx j).2, (hy (σ j)).1]
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  subst hk0; simp at hexp; exact hexp

omit [IsUltrametricDist F] in
/-- Shifting `x` by integers via `diagZpowUnit` preserves `normAt`! -/
lemma normAt_shift_int {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (x : Fin a → ℝ) (k : Fin a → ℤ) (v : Fin a → F) :
    normAt π (A * diagZpowUnit (norm_ne_zero_iff.mp hπ0.ne') k) (fun i => x i + (k i : ℝ)) v =
      normAt π A x v := by
  let M := Matrix (Fin a) (Fin a) F
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp hπ0.ne'
  have hmv : ∀ i : Fin a,
      ((↑((A * diagZpowUnit hπ_ne k)⁻¹) : M).mulVec v) i = π ^ (-k i) * ((↑A⁻¹ : M).mulVec v) i := fun i => by
    have hinv : (↑((A * diagZpowUnit hπ_ne k)⁻¹) : M) = (↑((diagZpowUnit hπ_ne k)⁻¹) : M) * (↑A⁻¹ : M) := by
      rw [mul_inv_rev, Units.val_mul]
    rw [hinv, ← Matrix.mulVec_mulVec, diagZpowUnit_inv]
    simp [Matrix.mulVec_diagonal]
  unfold normAt
  congr 1; funext i
  rw [hmv i, norm_mul, norm_zpow, ← Real.rpow_intCast, mul_right_comm, ← Real.rpow_add hπ0]
  push_cast; ring_nf

/-- If `btP π A x = btP π D y`, then `x` and `y` have the EXACT SAME number of integer root differences! -/
lemma btP_frac_count_eq {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hval : ∀ r : F, r ≠ 0 → ∃ k : ℤ, ‖r‖ = ‖π‖ ^ k)
    (A D : (Matrix (Fin a) (Fin a) F)ˣ) (x y : Fin a → ℝ)
    (heq : btP π A x = btP π D y) :
    (Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, x p.1 - x p.2 = (k : ℝ))).card =
    (Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, y p.1 - y p.2 = (k : ℝ))).card := by
  obtain ⟨c, hc, hnorm⟩ := (btP_eq_iff π A D x y).mp heq
  have hlog_ne : Real.log ‖π‖ ≠ 0 := (Real.log_neg hπ0 hπ1).ne
  let s : ℝ := Real.log c / Real.log ‖π‖
  have hs_pow : ‖π‖ ^ s = c := by
    rw [Real.rpow_def_of_pos hπ0]; dsimp [s]; rw [mul_div_cancel₀ _ hlog_ne, Real.exp_log hc]
  let y1 : Fin a → ℝ := fun i => y i + s
  have hnorm1 : ∀ v, normAt π A x v = normAt π D y1 v := fun v => by
    rw [hnorm v, normAt_add_const hπ0 D y s v, hs_pow]
  let kx : Fin a → ℤ := fun i => -⌊x i⌋
  let ky : Fin a → ℤ := fun i => -⌊y1 i⌋
  let A' := A * diagZpowUnit (norm_ne_zero_iff.mp hπ0.ne') kx
  let D' := D * diagZpowUnit (norm_ne_zero_iff.mp hπ0.ne') ky
  let xf : Fin a → ℝ := fun i => x i + (kx i : ℝ)
  let yf : Fin a → ℝ := fun i => y1 i + (ky i : ℝ)
  have hxf : ∀ i, 0 ≤ xf i ∧ xf i < 1 := fun i => by
    dsimp [xf, kx]; push_cast
    exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
  have hyf : ∀ i, 0 ≤ yf i ∧ yf i < 1 := fun i => by
    dsimp [yf, ky]; push_cast
    exact ⟨by linarith [Int.floor_le (y1 i)], by linarith [Int.lt_floor_add_one (y1 i)]⟩
  have hnorm' : ∀ v, normAt π A' xf v = normAt π D' yf v := fun v => by
    rw [normAt_shift_int hπ0 A x kx v, normAt_shift_int hπ0 D y1 ky v, hnorm1 v]
  obtain ⟨σ, hσ⟩ := normAt_frac_perm hπ0 hπ1 hval A' D' xf yf hxf hyf hnorm'
  refine Finset.card_bij (fun p _ => (σ p.1, σ p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + ky (σ p.2) - ky (σ p.1) + kx p.1 - kx p.2, ?_⟩
    have h1 := hσ p.1; have h2 := hσ p.2
    dsimp [xf, yf, y1] at h1 h2
    push_cast; linarith
  · intro p₁ _ p₂ _ h
    exact Prod.ext (σ.injective (Prod.mk.inj h).1) (σ.injective (Prod.mk.inj h).2)
  · intro q hq
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
    refine ⟨(σ.symm q.1, σ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      k + kx (σ.symm q.2) - kx (σ.symm q.1) + ky q.1 - ky q.2, ?_⟩, by simp⟩
    have h1 := hσ (σ.symm q.1); have h2 := hσ (σ.symm q.2)
    simp only [Equiv.apply_symm_apply] at h1 h2
    dsimp [xf, yf, y1] at h1 h2
    push_cast; linarith

omit [IsUltrametricDist F] in
/-- If `btP π A x = btP π B 0`, then all coordinate differences `x i - x j` are integers! -/
lemma btP_int_diff {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hval : ∀ r : F, r ≠ 0 → ∃ k : ℤ, ‖r‖ = ‖π‖ ^ k)
    (A B : (Matrix (Fin a) (Fin a) F)ˣ) (x : Fin a → ℝ)
    (heq : btP π A x = btP π B (fun _ => 0)) :
    ∀ i j : Fin a, ∃ k : ℤ, x i - x j = (k : ℝ) := by
  let M := Matrix (Fin a) (Fin a) F
  obtain ⟨c, hc, hnorm⟩ := (btP_eq_iff π A B x (fun _ => 0)).mp heq
  have hcol_val : ∀ i : Fin a, ∃ k : ℤ, ‖π‖ ^ (x i) = c * ‖π‖ ^ k := fun i => by
    let v : Fin a → F := fun l => (A : M) l i
    have hv : v ≠ 0 := by
      intro h0
      have h1 := normAt_col π A (fun _ => 0) i
      rw [show (fun l => (A : M) l i) = 0 from h0, (normAt_eq_zero_iff hπ0 A _ _).mpr rfl,
        Real.rpow_zero] at h1
      norm_num at h1
    have h1 := hnorm v
    rw [normAt_col] at h1
    have hpos : 0 < normAt π B (fun _ => 0) v := lt_of_le_of_ne (normAt_nonneg _ _ _ _)
      (Ne.symm ((normAt_eq_zero_iff hπ0 B _ v).not.mpr hv))
    have : Nonempty (Fin a) := ⟨i⟩
    obtain ⟨l₀, _, hl₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin a))
      (fun l => ‖((↑B⁻¹ : M).mulVec v) l‖) Finset.univ_nonempty
    have hmax_eq : normAt π B (fun _ => 0) v = ‖((↑B⁻¹ : M).mulVec v) l₀‖ := by
      refine le_antisymm ?_ ?_
      · rw [normAt_le_iff π B _ v (norm_nonneg _)]
        intro l; simp only [Real.rpow_zero, mul_one]; exact hl₀_max l (Finset.mem_univ l)
      · have hle := le_normAt π B (fun _ => 0) v l₀; simpa using hle
    have hl₀_ne : ((↑B⁻¹ : M).mulVec v) l₀ ≠ 0 := by
      intro h0; rw [hmax_eq, h0, norm_zero] at hpos; linarith
    obtain ⟨k, hk⟩ := hval _ hl₀_ne
    exact ⟨k, by rw [h1, hmax_eq, hk]⟩
  intro i j
  obtain ⟨ki, hki⟩ := hcol_val i
  obtain ⟨kj, hkj⟩ := hcol_val j
  have hdiv : ‖π‖ ^ (x i - x j) = ‖π‖ ^ ((ki - kj : ℤ) : ℝ) := by
    rw [Real.rpow_sub hπ0, hki, hkj, mul_div_mul_left _ _ hc.ne', ← Real.rpow_intCast,
      ← Real.rpow_intCast, ← Real.rpow_sub hπ0, Int.cast_sub]
  have hlog := congrArg Real.log hdiv
  rw [Real.log_rpow hπ0, Real.log_rpow hπ0] at hlog
  exact ⟨ki - kj, mul_right_cancel₀ (Real.log_neg hπ0 hπ1).ne hlog⟩

omit [IsUltrametricDist F] in
/-- Helper: ball characterization of the alcove vertex indicator norm `normAt π E (v₀ ≤ z)`. -/
private lemma alcove_vertex_ball_iff {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hval : ∀ r : F, r ≠ 0 → ∃ k : ℤ, ‖r‖ = ‖π‖ ^ k)
    (E : (Matrix (Fin a) (Fin a) F)ˣ) (z : Fin a → ℤ) {t : ℝ} (ht0 : 0 < t)
    (hz : ∀ i, 0 ≤ t * (z i : ℝ) ∧ t * (z i : ℝ) < 1 / 2)
    {v₀ : ℤ} (hv₀0 : 0 ≤ v₀) (hv₀_lt : t * (v₀ : ℝ) < 1 / 2)
    (u : Fin a → F) (k : ℤ) :
    normAt π E (fun i => if v₀ ≤ z i then (1 : ℝ) else 0) u ≤ ‖π‖ ^ k ↔
      normAt π E (fun i => t * (z i : ℝ)) (π ^ (1 - k) • u) ≤ ‖π‖ ^ (t * (v₀ : ℝ)) := by
  let M := Matrix (Fin a) (Fin a) F
  rw [normAt_le_iff π E _ u (zpow_nonneg hπ0.le _),
    normAt_le_iff π E _ _ (Real.rpow_nonneg hπ0.le _)]
  refine forall_congr' fun i => ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_zpow]
  by_cases h0 : ((↑E⁻¹ : M).mulVec u) i = 0
  · rw [h0, norm_zero, zero_mul, mul_zero, zero_mul]
    exact iff_of_true (zpow_nonneg hπ0.le _) (Real.rpow_nonneg hπ0.le _)
  · obtain ⟨n, hn⟩ := hval _ h0
    rw [hn, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_intCast,
      ← Real.rpow_add hπ0, ← Real.rpow_add hπ0, ← Real.rpow_add hπ0]
    rw [Real.rpow_le_rpow_left_iff_of_base_lt_one hπ0 hπ1,
      Real.rpow_le_rpow_left_iff_of_base_lt_one hπ0 hπ1]
    have hv₀_nn : 0 ≤ t * (v₀ : ℝ) := mul_nonneg ht0.le (by exact_mod_cast hv₀0)
    by_cases hle : v₀ ≤ z i
    · simp only [hle, ↓reduceIte]
      have htdiff_nn : 0 ≤ t * (z i : ℝ) - t * (v₀ : ℝ) := by
        rw [← mul_sub]; exact mul_nonneg ht0.le (by exact_mod_cast sub_nonneg.mpr hle)
      have htdiff_lt1 : t * (z i : ℝ) - t * (v₀ : ℝ) < 1 := by linarith [(hz i).2]
      constructor
      · intro hk_le; push_cast at *; linarith
      · intro hk_le
        have hint : (k : ℝ) < (n : ℝ) + 2 := by push_cast at *; linarith
        have hint' : k < n + 2 := by exact_mod_cast hint
        have : k ≤ n + 1 := by omega
        exact_mod_cast this
    · simp only [hle, ↓reduceIte]
      have hlt_z : z i < v₀ := not_le.mp hle
      have htdiff_neg : t * (z i : ℝ) - t * (v₀ : ℝ) < 0 := by
        rw [← mul_sub]; exact mul_neg_of_pos_of_neg ht0 (by exact_mod_cast sub_neg.mpr hlt_z)
      have htdiff_gt : -1 < t * (z i : ℝ) - t * (v₀ : ℝ) := by linarith [(hz i).1]
      constructor
      · intro hk_le; push_cast at *; linarith
      · intro hk_le
        have hint : (k : ℝ) < (n : ℝ) + 1 := by push_cast at *; linarith
        have hint' : k < n + 1 := by exact_mod_cast hint
        have : k ≤ n := by omega
        have : (k : ℝ) ≤ (n : ℝ) + 0 := by simp; exact_mod_cast this
        exact this

omit [IsUltrametricDist F] in
/-- Helper: an integer-weighted `normAt` takes values in `{‖π‖^k}` on nonzero vectors! -/
private lemma normAt_int_exists_zpow {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖)
    (hval : ∀ r : F, r ≠ 0 → ∃ k : ℤ, ‖r‖ = ‖π‖ ^ k)
    (E : (Matrix (Fin a) (Fin a) F)ˣ) (e : Fin a → ℤ) (u : Fin a → F) (hu : u ≠ 0) :
    ∃ k : ℤ, normAt π E (fun i => (e i : ℝ)) u = ‖π‖ ^ k := by
  let M := Matrix (Fin a) (Fin a) F
  have hne : (Finset.univ : Finset (Fin a)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hu (funext fun i => absurd (Finset.mem_univ i) (hemp ▸ Finset.notMem_empty i))
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin a))
    (fun i => ‖((↑E⁻¹ : M).mulVec u) i‖ * ‖π‖ ^ (e i : ℝ)) hne
  have heq_m : normAt π E (fun i => (e i : ℝ)) u = ‖((↑E⁻¹ : M).mulVec u) j₀‖ * ‖π‖ ^ (e j₀ : ℝ) := by
    refine le_antisymm ?_ (le_normAt π E (fun i => (e i : ℝ)) u j₀)
    rw [normAt_le_iff π E (fun i => (e i : ℝ)) u (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hπ0.le _))]
    exact fun i => hj₀_max i (Finset.mem_univ i)
  have hne_z : normAt π E (fun i => (e i : ℝ)) u ≠ 0 :=
    (normAt_eq_zero_iff hπ0 E (fun i => (e i : ℝ)) u).not.mpr hu
  have hpos : 0 < normAt π E (fun i => (e i : ℝ)) u :=
    lt_of_le_of_ne (normAt_nonneg π E (fun i => (e i : ℝ)) u) hne_z.symm
  have hne0 : ((↑E⁻¹ : M).mulVec u) j₀ ≠ 0 := by
    intro h0; rw [heq_m, h0, norm_zero, zero_mul] at hpos; linarith
  obtain ⟨n, hn⟩ := hval _ hne0
  exact ⟨n + e j₀, by rw [heq_m, hn, ← Real.rpow_intCast, ← Real.rpow_add hπ0,
    ← Real.rpow_intCast, Int.cast_add]⟩

/-- Common adapted basis for `O = btP 1 0`, `btP A (t • w)`, AND ALL alcove vertices `e(v₀)`! -/
lemma btP_alcove_common_basis [ProperSpace F] {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hval : ∀ r : F, r ≠ 0 → ∃ k : ℤ, ‖r‖ = ‖π‖ ^ k)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (w : Fin a → ℤ) {t : ℝ} (ht0 : 0 < t)
    (ht : ∀ i : Fin a, 0 ≤ t * (w i : ℝ) ∧ t * (w i : ℝ) < 1 / 2) :
    ∃ (D : (Matrix (Fin a) (Fin a) F)ˣ) (uO : Fin a → ℤ) (σ : Equiv.Perm (Fin a)),
      btP π 1 (fun _ => 0) = btP π D (fun i => (uO i : ℝ)) ∧
      btP π A (fun i => t * (w i : ℝ)) = btP π D (fun i => t * (w (σ.symm i) : ℝ)) ∧
      ∀ v₀ : ℤ, 0 ≤ v₀ → t * (v₀ : ℝ) < 1 / 2 →
        btP π A (fun i => if v₀ ≤ w i then (1 : ℝ) else 0) =
          btP π D (fun i => if v₀ ≤ w (σ.symm i) then (1 : ℝ) else 0) := by
  let M := Matrix (Fin a) (Fin a) F
  let x : Fin a → ℝ := fun i => t * (w i : ℝ)
  obtain ⟨h₀, D₀, _, uO₀, uY₀, hh₀, hO₀, hY₀⟩ :=
    exists_perturbed_common_basis hπ0 hπ1 (1 : Mˣ) A (fun _ => 0) x (fun _ => 0)
  have hY₀' : ∀ v, normAt π A x v = normAt π D₀ uY₀ v := fun v => by
    have h := hY₀ 0 le_rfl hh₀.le v
    have h1 : (fun i => x i - (0 : ℝ) * 0) = x := funext fun i => by ring
    have h2 : (fun i => uY₀ i - (0 : ℝ) * 0) = uY₀ := funext fun i => by ring
    change normAt π A (fun i => x i - (0 : ℝ) * 0) v =
      normAt π D₀ (fun i => uY₀ i - (0 : ℝ) * 0) v at h
    rwa [h1, h2] at h
  let ky : Fin a → ℤ := fun i => -⌊uY₀ i⌋
  let D : Mˣ := D₀ * diagZpowUnit (norm_ne_zero_iff.mp hπ0.ne') ky
  let y' : Fin a → ℝ := fun i => uY₀ i + (ky i : ℝ)
  have hy' : ∀ i, 0 ≤ y' i ∧ y' i < 1 := fun i => by
    dsimp [y', ky]; push_cast
    exact ⟨by linarith [Int.floor_le (uY₀ i)], by linarith [Int.lt_floor_add_one (uY₀ i)]⟩
  have hnormY : ∀ v, normAt π A x v = normAt π D y' v := fun v => by
    rw [normAt_shift_int hπ0 D₀ uY₀ ky v, hY₀' v]
  obtain ⟨σ, hσ⟩ := normAt_frac_perm hπ0 hπ1 hval A D x y'
    (fun i => ⟨(ht i).1, (ht i).2.trans (by norm_num)⟩) hy' hnormY
  have hy'_eq : y' = fun i => t * (w (σ.symm i) : ℝ) := funext fun i => by
    have h := hσ (σ.symm i); rwa [Equiv.apply_symm_apply] at h
  have hOD : btP π 1 (fun _ => 0) = btP π D (fun i => uO₀ i + (ky i : ℝ)) := by
    rw [btP_eq_iff]
    refine ⟨1, zero_lt_one, fun v => ?_⟩
    rw [one_mul, normAt_shift_int hπ0 D₀ uO₀ ky v, hO₀ v]
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨D, Fin.elim0, σ, by rw [btP_eq_iff]; exact ⟨1, zero_lt_one, fun v => by
        rw [one_mul, (normAt_eq_zero_iff hπ0 _ _ v).mpr (Subsingleton.elim _ _),
          (normAt_eq_zero_iff hπ0 _ _ v).mpr (Subsingleton.elim _ _)]⟩,
      by rw [btP_eq_iff]; exact ⟨1, zero_lt_one, fun v => by
        rw [one_mul, (normAt_eq_zero_iff hπ0 _ _ v).mpr (Subsingleton.elim _ _),
          (normAt_eq_zero_iff hπ0 _ _ v).mpr (Subsingleton.elim _ _)]⟩,
      fun _ _ _ => by rw [btP_eq_iff]; exact ⟨1, zero_lt_one, fun v => by
        rw [one_mul, (normAt_eq_zero_iff hπ0 _ _ v).mpr (Subsingleton.elim _ _),
          (normAt_eq_zero_iff hπ0 _ _ v).mpr (Subsingleton.elim _ _)]⟩⟩
  · let i₀ : Fin a := ⟨0, Nat.pos_of_ne_zero ha0⟩
    have hdiff := btP_int_diff hπ0 hπ1 hval D 1 (fun i => uO₀ i + (ky i : ℝ)) hOD.symm
    choose uO huO using fun i => hdiff i i₀
    have hOD_int : btP π 1 (fun _ => 0) = btP π D (fun i => (uO i : ℝ)) := by
      rw [hOD]
      have hshift : (fun i => uO₀ i + (ky i : ℝ)) = fun i => (uO i : ℝ) + (uO₀ i₀ + (ky i₀ : ℝ)) :=
        funext fun i => by linarith [huO i]
      rw [hshift]
      exact btP_add_const hπ0 D (fun i => (uO i : ℝ)) _
    refine ⟨D, uO, σ, hOD_int, ?_, ?_⟩
    · rw [btP_eq_iff]; exact ⟨1, zero_lt_one, fun v => by rw [one_mul, ← hy'_eq, hnormY v]⟩
    · intro v₀ hv₀0 hv₀_lt
      rw [btP_eq_iff]
      refine ⟨1, zero_lt_one, fun v => ?_⟩
      rw [one_mul]
      have hsame_balls : ∀ k : ℤ,
          normAt π A (fun i => if v₀ ≤ w i then (1 : ℝ) else 0) v ≤ ‖π‖ ^ k ↔
          normAt π D (fun i => if v₀ ≤ w (σ.symm i) then (1 : ℝ) else 0) v ≤ ‖π‖ ^ k := fun k => by
        rw [alcove_vertex_ball_iff hπ0 hπ1 hval A w ht0 ht hv₀0 hv₀_lt v k,
          alcove_vertex_ball_iff hπ0 hπ1 hval D (fun i => w (σ.symm i)) ht0 (fun i => ht (σ.symm i)) hv₀0 hv₀_lt v k,
          ← hy'_eq, hnormY]
      by_cases hv0 : v = 0
      · subst hv0; rw [(normAt_eq_zero_iff hπ0 A _ 0).mpr rfl, (normAt_eq_zero_iff hπ0 D _ 0).mpr rfl]
      · have hA_eq : (fun i => if v₀ ≤ w i then (1 : ℝ) else 0) =
            fun i => ((if v₀ ≤ w i then (1 : ℤ) else 0 : ℤ) : ℝ) := funext fun i => by split_ifs <;> simp
        have hD_eq : (fun i => if v₀ ≤ w (σ.symm i) then (1 : ℝ) else 0) =
            fun i => ((if v₀ ≤ w (σ.symm i) then (1 : ℤ) else 0 : ℤ) : ℝ) := funext fun i => by split_ifs <;> simp
        obtain ⟨kA, hkA⟩ := normAt_int_exists_zpow hπ0 hval A (fun i => if v₀ ≤ w i then 1 else 0) v hv0
        obtain ⟨kD, hkD⟩ := normAt_int_exists_zpow hπ0 hval D (fun i => if v₀ ≤ w (σ.symm i) then 1 else 0) v hv0
        rw [← hA_eq] at hkA; rw [← hD_eq] at hkD
        have h1 := (hsame_balls kA).mp hkA.le
        have h2 := (hsame_balls kD).mpr hkD.le
        rw [hkD] at h1
        rw [hkA] at h2
        rw [hkA, hkD]
        exact le_antisymm h2 h1

end DiagAndFrac

/-! #### Piecewise-linear quadratic `phiPL` and Schur-convexity of `hO` -/

section PLHeight

/-- Piecewise-linear interpolation of `x ↦ x^2` with breakpoints at `ℤ`! -/
def phiPL (x : ℝ) : ℝ :=
  (1 - (x - (⌊x⌋ : ℝ))) * (⌊x⌋ : ℝ) ^ 2 + (x - (⌊x⌋ : ℝ)) * ((⌊x⌋ : ℝ) + 1) ^ 2

lemma phiPL_int (k : ℤ) : phiPL (k : ℝ) = (k : ℝ) ^ 2 := by
  unfold phiPL; rw [Int.floor_intCast]; ring

lemma phiPL_on_unit (k : ℤ) {x : ℝ} (h1 : (k : ℝ) ≤ x) (h2 : x ≤ (k : ℝ) + 1) :
    phiPL x = (2 * (k : ℝ) + 1) * x - (k : ℝ) * ((k : ℝ) + 1) := by
  rcases h2.eq_or_lt with rfl | hlt
  · have hcast : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rw [← hcast, phiPL_int]; push_cast; ring
  · have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨h1, hlt⟩
    unfold phiPL; rw [hfl]; ring

/-- Representation of `phiPL` on `[-M, M]` as an affine term plus `2 * ∑_{c = -M+1}^{M-1} max (x - c) 0`! -/
lemma phiPL_eq_sum_max (M : ℕ) {x : ℝ} (hlo : -(M : ℝ) ≤ x) (hhi : x ≤ (M : ℝ)) :
    phiPL x = (M : ℝ) ^ 2 + (-2 * (M : ℝ) + 1) * (x + (M : ℝ)) +
      2 * ∑ c ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), max (x - (c : ℝ)) 0 := by
  by_cases hM0 : M = 0
  · subst hM0
    simp only [Nat.cast_zero, neg_zero] at hlo hhi
    have hx0 : x = 0 := by linarith
    subst hx0; rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) from rfl, phiPL_int]
    simp
  · have hex_k : ∃ k : ℤ, -(M : ℤ) ≤ k ∧ k ≤ (M : ℤ) - 1 ∧ (k : ℝ) ≤ x ∧ x ≤ (k : ℝ) + 1 := by
      by_cases hxM : x = (M : ℝ)
      · refine ⟨(M : ℤ) - 1, by omega, le_rfl, ?_, ?_⟩
        · push_cast; linarith
        · push_cast; linarith
      · have hltM : x < (M : ℝ) := lt_of_le_of_ne hhi hxM
        refine ⟨⌊x⌋, ?_, ?_, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
        · exact Int.le_floor.mpr (by exact_mod_cast hlo)
        · have : ⌊x⌋ < (M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hltM)
          omega
    obtain ⟨k, hklo, hkhi, hkx1, hkx2⟩ := hex_k
    rw [phiPL_on_unit k hkx1 hkx2]
    have hsplit : ∑ c ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), max (x - (c : ℝ)) 0 =
        ∑ c ∈ Finset.Icc (-(M : ℤ) + 1) k, (x - (c : ℝ)) := by
      have hsub : Finset.Icc (-(M : ℤ) + 1) k ⊆ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) :=
        Finset.Icc_subset_Icc_right hkhi
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun c hc => ?_
        have hc_le : (c : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).2
        exact max_eq_left (by linarith)
      · intro c hc hnot
        have hc_gt : k < c := by
          have h1 := (Finset.mem_Icc.mp hc).1
          by_contra hle; push Not at hle
          exact hnot (Finset.mem_Icc.mpr ⟨h1, hle⟩)
        have hc_ge : (k : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast (show k + 1 ≤ c by omega)
        exact max_eq_right (by linarith)
    rw [hsplit]
    set n : ℕ := (k + (M : ℤ)).toNat
    have hk_eq : k = -(M : ℤ) + (n : ℤ) := by omega
    have hsum_val : 2 * ∑ c ∈ Finset.Icc (-(M : ℤ) + 1) (-(M : ℤ) + (n : ℤ)), (x - (c : ℝ)) =
        2 * (n : ℝ) * x + (n : ℝ) * (2 * (M : ℝ) - (n : ℝ) - 1) := by
      induction n with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc (-(M : ℤ) + 1) (-(M : ℤ) + ((m + 1 : ℕ) : ℤ)) =
            insert (-(M : ℤ) + ((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ) + 1) (-(M : ℤ) + (m : ℤ))) := by
          ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add, ih]
        push_cast; ring
    rw [hk_eq, hsum_val]
    push_cast; ring

/-- Abel summation by parts on `Fin a` for `∑ i, c i * v i` when `∑ i, v i = 0`! -/
lemma abel_sum_zero {a : ℕ} (c v : Fin a → ℝ) (hv0 : ∑ i : Fin a, v i = 0) :
    ∑ i : Fin a, c i * v i =
      ∑ k : Fin (a - 1),
        (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k.val + 1), v i := by
  have hpref : ∀ m : ℕ, (hm : m ≤ a) →
      (∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < m), c i * v i) =
        (if h0 : m = 0 then 0 else
          c ⟨m - 1, by omega⟩ * ∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < m), v i) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (a - 1) => k.val + 1 < m),
          (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k.val + 1), v i := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hfilt : (Finset.univ.filter (fun i : Fin a => i.val < m + 1)) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin a => i.val < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hm)]
      by_cases hm0 : m = 0
      · subst hm0
        simp
      · have hfilt_k : Finset.univ.filter (fun k : Fin (a - 1) => k.val + 1 < m + 1) =
            insert ⟨m - 1, by omega⟩ (Finset.univ.filter (fun k : Fin (a - 1) => k.val + 1 < m)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        simp only [hm0, Nat.succ_ne_zero, ↓reduceDIte]
        rw [hfilt_k, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega)]
        have hmk1 : (⟨m - 1 + 1, by omega⟩ : Fin a) = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega)
        have hmk2 : (⟨m + 1 - 1, by omega⟩ : Fin a) = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega)
        have hfilt_eq : Finset.univ.filter (fun i : Fin a => i.val < m - 1 + 1) =
            Finset.univ.filter (fun i : Fin a => i.val < m) := by
          congr 1; ext i; omega
        simp only [hmk1, hmk2, hfilt_eq]
        ring
  have htop := hpref a le_rfl
  have huniv : Finset.univ.filter (fun i : Fin a => i.val < a) = Finset.univ := by
    ext i; simp
  have huniv_k : Finset.univ.filter (fun k : Fin (a - 1) => k.val + 1 < a) = Finset.univ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [huniv, huniv_k] at htop
  rw [htop]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · simp only [ha0, ↓reduceDIte, hv0, mul_zero, zero_add]

/-- Rearrangement inequality for zero-sum tuples against an antitone vector `v`! -/
lemma rearrangement_antitone {a : ℕ} (c v : Fin a → ℝ) (hv : Antitone v)
    (hc0 : ∑ i : Fin a, c i = 0) (σ : Equiv.Perm (Fin a)) (hσ : Antitone (fun i => c (σ i))) :
    ∑ i : Fin a, c i * v i ≤ ∑ i : Fin a, c (σ i) * v i := by
  have hcσ0 : ∑ i : Fin a, c (σ i) = 0 := by
    rw [Fintype.sum_equiv σ _ _ fun _ => rfl]; exact hc0
  have hL : ∑ i : Fin a, c i * v i =
      ∑ k : Fin (a - 1),
        (v ⟨k.val, by omega⟩ - v ⟨k.val + 1, by omega⟩) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k.val + 1), c i := by
    simp_rw [mul_comm (c _) (v _)]
    exact abel_sum_zero v c hc0
  have hR : ∑ i : Fin a, c (σ i) * v i =
      ∑ k : Fin (a - 1),
        (v ⟨k.val, by omega⟩ - v ⟨k.val + 1, by omega⟩) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k.val + 1), c (σ i) := by
    simp_rw [mul_comm (c (σ _)) (v _)]
    exact abel_sum_zero v (fun i => c (σ i)) hcσ0
  rw [hL, hR]
  refine Finset.sum_le_sum fun k _ => ?_
  have hv_nn : 0 ≤ v ⟨k.val, by omega⟩ - v ⟨k.val + 1, by omega⟩ :=
    sub_nonneg.mpr (hv (Fin.mk_le_mk.mpr (by omega)))
  refine mul_le_mul_of_nonneg_left ?_ hv_nn
  let P : Finset (Fin a) := Finset.univ.filter (fun i : Fin a => i.val < k.val + 1)
  let I' : Finset (Fin a) := P.map σ.symm.toEmbedding
  have hI'_card : I'.card = k.val + 1 := by rw [Finset.card_map]; exact card_filter_lt (by omega)
  have hsum_eq : ∑ i ∈ P, c i = ∑ j ∈ I', c (σ j) := by simp [I', Finset.sum_map]
  rw [hsum_eq]
  exact max_k_sum_eq_prefix hσ (by omega) I' hI'_card

/-- Sum of `j` largest pairwise differences `v p.1 - v p.2`! -/
def pairMaxSum {a : ℕ} (v : Fin a → ℝ) (j : ℕ) (hj : j ≤ a * a) : ℝ :=
  let subs : Finset (Finset (Fin a × Fin a)) :=
    (Finset.univ : Finset (Finset (Fin a × Fin a))).filter (fun J => J.card = j)
  have hne : subs.Nonempty := by
    have hcard : (Finset.univ : Finset (Fin a × Fin a)).card = a * a := by simp
    obtain ⟨J, _, hJ⟩ := Finset.exists_subset_card_eq (hcard ▸ hj)
    exact ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩⟩
  subs.sup' hne (fun J => ∑ p ∈ J, (v p.1 - v p.2))

lemma pairMaxSum_ge {a : ℕ} (v : Fin a → ℝ) {j : ℕ} (hj : j ≤ a * a)
    (J : Finset (Fin a × Fin a)) (hJ : J.card = j) :
    ∑ p ∈ J, (v p.1 - v p.2) ≤ pairMaxSum v j hj := by
  unfold pairMaxSum
  exact Finset.le_sup' (fun J : Finset (Fin a × Fin a) => ∑ p ∈ J, (v p.1 - v p.2))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)

lemma pairMaxSum_le_iff {a : ℕ} (v : Fin a → ℝ) {j : ℕ} (hj : j ≤ a * a) {r : ℝ} :
    pairMaxSum v j hj ≤ r ↔ ∀ J : Finset (Fin a × Fin a), J.card = j → ∑ p ∈ J, (v p.1 - v p.2) ≤ r := by
  unfold pairMaxSum
  rw [Finset.sup'_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Convexity of `t ↦ pairMaxSum (f t) j` whenever initial sums of antitone zero-sum `f t` are convex! -/
lemma pairMaxSum_convex {a : ℕ} (f : ℝ → Fin a → ℝ) (j : ℕ) (hj : j ≤ a * a)
    (hanti : ∀ t ∈ Set.Icc (0 : ℝ) 1, Antitone (f t))
    (hsum0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ i : Fin a, f t i = 0)
    (hconv : ∀ k ≤ a, ∀ t₁ t₂ s : ℝ, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ s → s ≤ 1 →
      ∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k), f ((1 - s) * t₁ + s * t₂) i ≤
        (1 - s) * (∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k), f t₁ i) +
        s * (∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k), f t₂ i)) :
    ∀ t₁ t₂ s : ℝ, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ s → s ≤ 1 →
      pairMaxSum (f ((1 - s) * t₁ + s * t₂)) j hj ≤
        (1 - s) * pairMaxSum (f t₁) j hj + s * pairMaxSum (f t₂) j hj := by
  intro t₁ t₂ s ht₁ ht₂ hs0 hs1
  have ht_mem : (1 - s) * t₁ + s * t₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩
  rw [pairMaxSum_le_iff]
  intro J hJ
  let c : Fin a → ℝ := fun r =>
    ((J.filter (fun p => p.1 = r)).card : ℝ) - ((J.filter (fun p => p.2 = r)).card : ℝ)
  have hpair_eq : ∀ v : Fin a → ℝ, ∑ p ∈ J, (v p.1 - v p.2) = ∑ r : Fin a, c r * v r := fun v => by
    have h1 : ∑ p ∈ J, v p.1 = ∑ r : Fin a, ((J.filter (fun p => p.1 = r)).card : ℝ) * v r := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := J) (t := (Finset.univ : Finset (Fin a)))
        (g := Prod.fst) (f := fun p : Fin a × Fin a => v p.1) (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_congr rfl fun p hp => congrArg v (Finset.mem_filter.mp hp).2,
        Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ p ∈ J, v p.2 = ∑ r : Fin a, ((J.filter (fun p => p.2 = r)).card : ℝ) * v r := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := J) (t := (Finset.univ : Finset (Fin a)))
        (g := Prod.snd) (f := fun p : Fin a × Fin a => v p.2) (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_congr rfl fun p hp => congrArg v (Finset.mem_filter.mp hp).2,
        Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by dsimp [c]; ring
  have hc0 : ∑ r : Fin a, c r = 0 := by
    have := hpair_eq (fun _ => 1); simpa using this.symm
  obtain ⟨σ, hσ⟩ := exists_antitone_perm c
  let J' : Finset (Fin a × Fin a) := J.image (fun p => (σ.symm p.1, σ.symm p.2))
  have hJ'_card : J'.card = j := by
    rw [← hJ]; refine Finset.card_image_of_injective J fun p₁ p₂ h => ?_
    exact Prod.ext (σ.symm.injective (Prod.mk.inj h).1) (σ.symm.injective (Prod.mk.inj h).2)
  have hJ'_eq : ∀ v : Fin a → ℝ, ∑ p ∈ J', (v p.1 - v p.2) = ∑ r : Fin a, c (σ r) * v r := fun v => by
    have hinj : Function.Injective (fun p : Fin a × Fin a => (σ.symm p.1, σ.symm p.2)) := fun p₁ p₂ h =>
      Prod.ext (σ.symm.injective (Prod.mk.inj h).1) (σ.symm.injective (Prod.mk.inj h).2)
    rw [Finset.sum_image (fun x _ y _ h => hinj h), hpair_eq (fun i => v (σ.symm i))]
    exact (Fintype.sum_equiv σ _ _ fun r => by simp).symm
  calc ∑ p ∈ J, (f ((1 - s) * t₁ + s * t₂) p.1 - f ((1 - s) * t₁ + s * t₂) p.2)
      = ∑ r : Fin a, c r * f ((1 - s) * t₁ + s * t₂) r := hpair_eq _
    _ ≤ ∑ r : Fin a, c (σ r) * f ((1 - s) * t₁ + s * t₂) r :=
        rearrangement_antitone c _ (hanti _ ht_mem) hc0 σ hσ
    _ = ∑ k : Fin (a - 1),
          (c (σ ⟨k.val, by omega⟩) - c (σ ⟨k.val + 1, by omega⟩)) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k.val + 1), f ((1 - s) * t₁ + s * t₂) i :=
        abel_sum_zero (fun r => c (σ r)) _ (hsum0 _ ht_mem)
    _ ≤ ∑ k : Fin (a - 1),
          (c (σ ⟨k.val, by omega⟩) - c (σ ⟨k.val + 1, by omega⟩)) *
            ((1 - s) * (∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k.val + 1), f t₁ i) +
              s * (∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k.val + 1), f t₂ i)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hdiff_nn : 0 ≤ c (σ ⟨k.val, by omega⟩) - c (σ ⟨k.val + 1, by omega⟩) :=
          sub_nonneg.mpr (hσ (Fin.mk_le_mk.mpr (by omega)))
        exact mul_le_mul_of_nonneg_left (hconv (k.val + 1) (by omega) t₁ t₂ s ht₁ ht₂ hs0 hs1) hdiff_nn
    _ = (1 - s) * (∑ r : Fin a, c (σ r) * f t₁ r) + s * (∑ r : Fin a, c (σ r) * f t₂ r) := by
        rw [abel_sum_zero (fun r => c (σ r)) (f t₁) (hsum0 t₁ ht₁),
          abel_sum_zero (fun r => c (σ r)) (f t₂) (hsum0 t₂ ht₂),
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = (1 - s) * (∑ p ∈ J', (f t₁ p.1 - f t₁ p.2)) + s * (∑ p ∈ J', (f t₂ p.1 - f t₂ p.2)) := by
        rw [hJ'_eq, hJ'_eq]
    _ ≤ (1 - s) * pairMaxSum (f t₁) j hj + s * pairMaxSum (f t₂) j hj := by
        exact add_le_add (mul_le_mul_of_nonneg_left (pairMaxSum_ge (f t₁) hj J' hJ'_card) (by linarith))
          (mul_le_mul_of_nonneg_left (pairMaxSum_ge (f t₂) hj J' hJ'_card) hs0)

/-- Exact characterization of `∑ p, max (v p.1 - v p.2 - c) 0` as `max_j (pairMaxSum v j - j * c)`
AND exact count of maximizers `j` (`= 1 + #{p | v p.1 - v p.2 = c}`)! -/
lemma sum_max_eq_sup_pairMaxSum {a : ℕ} (v : Fin a → ℝ) (c : ℝ) :
    let G : ℝ := ∑ p : Fin a × Fin a, max (v p.1 - v p.2 - c) 0
    (∀ j : ℕ, (hj : j ≤ a * a) → pairMaxSum v j hj - (j : ℝ) * c ≤ G) ∧
    (∀ j : ℕ, (hj : j ≤ a * a) →
      (pairMaxSum v j hj - (j : ℝ) * c = G ↔
        (Finset.univ.filter (fun p : Fin a × Fin a => c < v p.1 - v p.2)).card ≤ j ∧
        j ≤ (Finset.univ.filter (fun p : Fin a × Fin a => c ≤ v p.1 - v p.2)).card)) := by
  intro G
  let Pgt : Finset (Fin a × Fin a) := Finset.univ.filter (fun p => c < v p.1 - v p.2)
  let Pge : Finset (Fin a × Fin a) := Finset.univ.filter (fun p => c ≤ v p.1 - v p.2)
  have hG_eq : G = ∑ p ∈ Pgt, (v p.1 - v p.2 - c) := by
    dsimp only [G]
    rw [← Finset.sum_subset (Finset.subset_univ Pgt)]
    · refine Finset.sum_congr rfl fun p hp => max_eq_left (sub_nonneg.mpr (Finset.mem_filter.mp hp).2.le)
    · intro p _ hnot
      have hle : v p.1 - v p.2 ≤ c := not_lt.mp (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      exact max_eq_right (sub_nonpos.mpr hle)
  have hJ_le : ∀ J : Finset (Fin a × Fin a), ∑ p ∈ J, (v p.1 - v p.2) - (J.card : ℝ) * c ≤ G := fun J => by
    have hsub : ∑ p ∈ J, (v p.1 - v p.2) - (J.card : ℝ) * c = ∑ p ∈ J, (v p.1 - v p.2 - c) := by
      conv_rhs => rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsub]
    calc ∑ p ∈ J, (v p.1 - v p.2 - c)
        ≤ ∑ p ∈ J, max (v p.1 - v p.2 - c) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
      _ ≤ ∑ p : Fin a × Fin a, max (v p.1 - v p.2 - c) 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _
  have hle_all : ∀ j : ℕ, (hj : j ≤ a * a) → pairMaxSum v j hj - (j : ℝ) * c ≤ G := fun j hj => by
    rw [sub_le_iff_le_add, pairMaxSum_le_iff]
    intro J hJ
    have := hJ_le J; rw [hJ] at this; linarith
  refine ⟨hle_all, fun j hj => ⟨?_, ?_⟩⟩
  · intro heq
    let subs : Finset (Finset (Fin a × Fin a)) :=
      (Finset.univ : Finset (Finset (Fin a × Fin a))).filter (fun J => J.card = j)
    have hne : subs.Nonempty := by
      have hcard : (Finset.univ : Finset (Fin a × Fin a)).card = a * a := by simp
      obtain ⟨J, _, hJ⟩ := Finset.exists_subset_card_eq (hcard ▸ hj)
      exact ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩⟩
    obtain ⟨J, hJ_mem, hJ_eq⟩ := Finset.exists_mem_eq_sup' hne (fun J => ∑ p ∈ J, (v p.1 - v p.2))
    have hJ_card : J.card = j := (Finset.mem_filter.mp hJ_mem).2
    have hsum_eq : ∑ p ∈ J, (v p.1 - v p.2 - c) = G := by
      conv_lhs => rw [Finset.sum_sub_distrib, Finset.sum_const, hJ_card, nsmul_eq_mul]
      have : pairMaxSum v j hj = ∑ p ∈ J, (v p.1 - v p.2) := hJ_eq
      linarith
    have hPgt_sub : Pgt ⊆ J := by
      intro p hp
      by_contra hnot
      have hp_pos : 0 < max (v p.1 - v p.2 - c) 0 :=
        lt_of_lt_of_le (sub_pos.mpr (Finset.mem_filter.mp hp).2) (le_max_left _ _)
      have hlt : ∑ q ∈ J, max (v q.1 - v q.2 - c) 0 < G := by
        have hsub' : insert p J ⊆ Finset.univ := Finset.subset_univ _
        have h1 : ∑ q ∈ J, max (v q.1 - v q.2 - c) 0 < ∑ q ∈ insert p J, max (v q.1 - v q.2 - c) 0 := by
          rw [Finset.sum_insert hnot]; linarith
        exact h1.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun _ _ _ => le_max_right _ _)
      have hle' : ∑ q ∈ J, (v q.1 - v q.2 - c) ≤ ∑ q ∈ J, max (v q.1 - v q.2 - c) 0 :=
        Finset.sum_le_sum fun _ _ => le_max_left _ _
      linarith
    have hJ_sub : J ⊆ Pge := by
      intro p hp
      by_contra hnot
      have hp_neg : v p.1 - v p.2 - c < 0 := by
        have h1 : ¬ (c ≤ v p.1 - v p.2) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        linarith
      have hlt : ∑ q ∈ J, (v q.1 - v q.2 - c) < ∑ q ∈ J, max (v q.1 - v q.2 - c) 0 := by
        refine Finset.sum_lt_sum (fun _ _ => le_max_left _ _) ⟨p, hp, lt_of_lt_of_le hp_neg (le_max_right _ _)⟩
      have hle' : ∑ q ∈ J, max (v q.1 - v q.2 - c) 0 ≤ G :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _
      linarith
    exact ⟨hJ_card ▸ Finset.card_le_card hPgt_sub, hJ_card ▸ Finset.card_le_card hJ_sub⟩
  · rintro ⟨hle1, hle2⟩
    change Pgt.card ≤ j at hle1; change j ≤ Pge.card at hle2
    refine le_antisymm (hle_all j hj) ?_
    have hsub : Pgt ⊆ Pge := fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.le⟩
    have hdiff_card : j - Pgt.card ≤ (Pge \ Pgt).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hdiff_card
    let J := Pgt ∪ E
    have hdisj : Disjoint Pgt E := Disjoint.mono_right hE_sub disjoint_sdiff_self_right
    have hJ_card : J.card = j := by rw [Finset.card_union_of_disjoint hdisj, hE_card]; omega
    have hE0 : ∑ p ∈ E, (v p.1 - v p.2 - c) = 0 := Finset.sum_eq_zero fun p hp => by
      have hp' := Finset.mem_sdiff.mp (hE_sub hp)
      have h1 : c ≤ v p.1 - v p.2 := (Finset.mem_filter.mp hp'.1).2
      have h2 : ¬ (c < v p.1 - v p.2) := fun h => hp'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      linarith
    have hJ_val : ∑ p ∈ J, (v p.1 - v p.2) - (j : ℝ) * c = G := by
      rw [← hJ_card, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
        Finset.sum_union hdisj, hE0, add_zero, hG_eq]
    have hge := pairMaxSum_ge v hj J hJ_card
    linarith

/-- Elementary convexity lemma: if `g ≤ L` on `[0, 1]`, `g` is convex, `L` is affine, and `g s₁ = L s₁`
at an interior point `s₁ ∈ (0, 1)`, then `g s₂ = L s₂` for ALL `s₂ ∈ (0, 1)`! -/
private lemma convex_touch_affine {g L : ℝ → ℝ}
    (hg_conv : ∀ t₁ t₂ r : ℝ, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ r → r ≤ 1 →
      g ((1 - r) * t₁ + r * t₂) ≤ (1 - r) * g t₁ + r * g t₂)
    (hg_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, g s ≤ L s)
    (hL_aff : ∀ s ∈ Set.Icc (0 : ℝ) 1, L s = (1 - s) * L 0 + s * L 1)
    {s₁ s₂ : ℝ} (hs₁0 : 0 < s₁) (hs₁1 : s₁ < 1) (hs₂0 : 0 < s₂) (hs₂1 : s₂ < 1)
    (heq1 : g s₁ = L s₁) : g s₂ = L s₂ := by
  refine le_antisymm (hg_le s₂ ⟨hs₂0.le, hs₂1.le⟩) ?_
  rcases le_or_gt s₂ s₁ with hle | hgt
  · have h1ms2 : 0 < 1 - s₂ := by linarith
    let α : ℝ := (s₁ - s₂) / (1 - s₂)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) h1ms2.le
    have hα1 : α ≤ 1 := (div_le_one h1ms2).mpr (by linarith)
    have hcomb : (1 - α) * s₂ + α * 1 = s₁ := by dsimp [α]; field_simp [h1ms2.ne']; ring
    have hcv := hg_conv s₂ 1 α ⟨hs₂0.le, hs₂1.le⟩ ⟨zero_le_one, le_rfl⟩ hα0 hα1
    rw [hcomb, heq1, hL_aff s₁ ⟨hs₁0.le, hs₁1.le⟩] at hcv
    have h1mα : 1 - α = (1 - s₁) / (1 - s₂) := by dsimp [α]; field_simp [h1ms2.ne']; ring
    have hpos : 0 < 1 - α := by rw [h1mα]; exact div_pos (by linarith) h1ms2
    have hle1 := hg_le 1 ⟨zero_le_one, le_rfl⟩
    have haff2 := hL_aff s₂ ⟨hs₂0.le, hs₂1.le⟩
    have hid : (1 - α) * ((1 - s₂) * L 0 + s₂ * L 1) + α * L 1 =
        (1 - s₁) * L 0 + s₁ * L 1 := by rw [h1mα]; dsimp [α]; field_simp [h1ms2.ne']; ring
    nlinarith
  · let α : ℝ := s₁ / s₂
    have hα0 : 0 < α := div_pos hs₁0 hs₂0
    have hα1 : α ≤ 1 := (div_le_one hs₂0).mpr hgt.le
    have hcomb : (1 - α) * 0 + α * s₂ = s₁ := by dsimp [α]; field_simp [hs₂0.ne']; ring
    have hcv := hg_conv 0 s₂ α ⟨le_rfl, zero_le_one⟩ ⟨hs₂0.le, hs₂1.le⟩ hα0.le hα1
    rw [hcomb, heq1, hL_aff s₁ ⟨hs₁0.le, hs₁1.le⟩] at hcv
    have hle0 := hg_le 0 ⟨le_rfl, zero_le_one⟩
    have haff2 := hL_aff s₂ ⟨hs₂0.le, hs₂1.le⟩
    have hid : (1 - α) * L 0 + α * ((1 - s₂) * L 0 + s₂ * L 1) =
        (1 - s₁) * L 0 + s₁ * L 1 := by dsimp [α]; field_simp [hs₂0.ne']; ring
    nlinarith

/-- Helper: if `f s` has convex initial sums and `h s = ∑ phiPL (f s p.1 - f s p.2)` satisfies `h 1 ≤ h 0 ≤ h t`
for some `t ∈ (0, 1)`, then `#{(p) | f s p.1 - f s p.2 ∈ ℤ}` is CONSTANT on `(0, 1)`! -/
private lemma pl_height_affine_const_int_count {a : ℕ} (f : ℝ → Fin a → ℝ) (M : ℕ)
    (hanti : ∀ s ∈ Set.Icc (0 : ℝ) 1, Antitone (f s))
    (hsum0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ i : Fin a, f s i = 0)
    (hconv_pref : ∀ k ≤ a, ∀ t₁ t₂ r : ℝ, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ r → r ≤ 1 →
      ∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k), f ((1 - r) * t₁ + r * t₂) i ≤
        (1 - r) * (∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k), f t₁ i) +
        r * (∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k), f t₂ i))
    (hM_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : Fin a × Fin a,
      -(M : ℝ) < f s p.1 - f s p.2 ∧ f s p.1 - f s p.2 < (M : ℝ))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (h1_le_0 : (∑ p : Fin a × Fin a, phiPL (f 1 p.1 - f 1 p.2)) ≤
               (∑ p : Fin a × Fin a, phiPL (f 0 p.1 - f 0 p.2)))
    (h0_le_t : (∑ p : Fin a × Fin a, phiPL (f 0 p.1 - f 0 p.2)) ≤
               (∑ p : Fin a × Fin a, phiPL (f t p.1 - f t p.2))) :
    ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < 1 → 0 < s₂ → s₂ < 1 →
      (Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, f s₁ p.1 - f s₁ p.2 = (k : ℝ))).card =
      (Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, f s₂ p.1 - f s₂ p.2 = (k : ℝ))).card := by
  let h : ℝ → ℝ := fun s => ∑ p : Fin a × Fin a, phiPL (f s p.1 - f s p.2)
  let Cs : Finset ℤ := Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)
  let G : ℤ → ℝ → ℝ := fun c s => ∑ p : Fin a × Fin a, max (f s p.1 - f s p.2 - (c : ℝ)) 0
  let C_M : ℝ := ((a * a : ℕ) : ℝ) * ((M : ℝ) ^ 2 + (-2 * (M : ℝ) + 1) * (M : ℝ))
  have hh_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, h s = C_M + 2 * ∑ c ∈ Cs, G c s := by
    intro s hs
    have hterm : ∀ p : Fin a × Fin a,
        phiPL (f s p.1 - f s p.2) =
          (M : ℝ) ^ 2 + (-2 * (M : ℝ) + 1) * (f s p.1 - f s p.2 + (M : ℝ)) +
            2 * ∑ c ∈ Cs, max (f s p.1 - f s p.2 - (c : ℝ)) 0 := fun p =>
      phiPL_eq_sum_max M (hM_bound s hs p).1.le (hM_bound s hs p).2.le
    dsimp only [h]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have hpair0 : ∑ p : Fin a × Fin a, (f s p.1 - f s p.2) = 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, sub_self]
    have hlin_sum : ∑ p : Fin a × Fin a, ((M : ℝ) ^ 2 + (-2 * (M : ℝ) + 1) * (f s p.1 - f s p.2 + (M : ℝ))) = C_M := by
      have h1 : ∀ p : Fin a × Fin a,
          (M : ℝ) ^ 2 + (-2 * (M : ℝ) + 1) * (f s p.1 - f s p.2 + (M : ℝ)) =
            ((M : ℝ) ^ 2 + (-2 * (M : ℝ) + 1) * (M : ℝ)) + (-2 * (M : ℝ) + 1) * (f s p.1 - f s p.2) :=
        fun _ => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpair0, mul_zero, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    rw [hlin_sum, ← Finset.mul_sum, Finset.sum_comm]
  have hG_conv : ∀ c : ℤ, ∀ t₁ t₂ r : ℝ, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ r → r ≤ 1 → G c ((1 - r) * t₁ + r * t₂) ≤ (1 - r) * G c t₁ + r * G c t₂ := by
    intro c t₁ t₂ r ht₁ ht₂ hr0 hr1
    set tm := (1 - r) * t₁ + r * t₂
    let j₀ := (Finset.univ.filter (fun p : Fin a × Fin a => (c : ℝ) < f tm p.1 - f tm p.2)).card
    have hj₀ : j₀ ≤ a * a := (Finset.card_le_univ _).trans_eq (by simp)
    have hspec := sum_max_eq_sup_pairMaxSum (f tm) (c : ℝ)
    have hj₀_eq : pairMaxSum (f tm) j₀ hj₀ - (j₀ : ℝ) * (c : ℝ) = G c tm :=
      (hspec.2 j₀ hj₀).mpr ⟨le_rfl, Finset.card_le_card fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.le⟩⟩
    have hcv := pairMaxSum_convex f j₀ hj₀ hanti hsum0 hconv_pref t₁ t₂ r ht₁ ht₂ hr0 hr1
    have h1 := (sum_max_eq_sup_pairMaxSum (f t₁) (c : ℝ)).1 j₀ hj₀
    have h2 := (sum_max_eq_sup_pairMaxSum (f t₂) (c : ℝ)).1 j₀ hj₀
    change pairMaxSum (f t₁) j₀ hj₀ - (j₀ : ℝ) * (c : ℝ) ≤ G c t₁ at h1
    change pairMaxSum (f t₂) j₀ hj₀ - (j₀ : ℝ) * (c : ℝ) ≤ G c t₂ at h2
    linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hr1), mul_le_mul_of_nonneg_left h2 hr0]
  have hG_aff_t : ∀ c ∈ Cs, G c t = (1 - t) * G c 0 + t * G c 1 := by
    have hsum_le : ∑ d ∈ Cs, G d t ≤ ∑ d ∈ Cs, ((1 - t) * G d 0 + t * G d 1) :=
      Finset.sum_le_sum fun d _ => by
        have := hG_conv d 0 1 t ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ht0.le ht1.le
        rwa [mul_zero, zero_add, mul_one] at this
    have hsum_ge : ∑ d ∈ Cs, ((1 - t) * G d 0 + t * G d 1) ≤ ∑ d ∈ Cs, G d t := by
      have h0 := hh_eq 0 ⟨le_rfl, zero_le_one⟩
      have h1 := hh_eq 1 ⟨zero_le_one, le_rfl⟩
      have ht' := hh_eq t ⟨ht0.le, ht1.le⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change h 1 ≤ h 0 at h1_le_0; change h 0 ≤ h t at h0_le_t
      nlinarith
    intro c hc
    by_contra hne
    have hle_c := hG_conv c 0 1 t ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ht0.le ht1.le
    rw [mul_zero, zero_add, mul_one] at hle_c
    have hlt_c : G c t < (1 - t) * G c 0 + t * G c 1 := lt_of_le_of_ne hle_c hne
    have hsum_lt : ∑ d ∈ Cs, G d t < ∑ d ∈ Cs, ((1 - t) * G d 0 + t * G d 1) :=
      Finset.sum_lt_sum (fun d _ => by
        have := hG_conv d 0 1 t ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ht0.le ht1.le
        rwa [mul_zero, zero_add, mul_one] at this) ⟨c, hc, hlt_c⟩
    linarith
  have hG_aff : ∀ c ∈ Cs, ∀ s ∈ Set.Icc (0 : ℝ) 1, G c s = (1 - s) * G c 0 + s * G c 1 := by
    intro c hc s hs
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp
    · rcases hs.2.eq_or_lt with rfl | hs1
      · simp
      · exact convex_touch_affine (L := fun u => (1 - u) * G c 0 + u * G c 1) (hG_conv c)
          (fun u hu => by
            have := hG_conv c 0 1 u ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hu.1 hu.2
            rw [mul_zero, zero_add, mul_one] at this
            exact this)
          (fun u _ => by ring) ht0 ht1 hs0 hs1 (hG_aff_t c hc)
  intro s₁ s₂ hs₁0 hs₁1 hs₂0 hs₂1
  have hsplit_s : ∀ s : ℝ, 0 < s → s < 1 →
      (Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, f s p.1 - f s p.2 = (k : ℝ))).card =
      ∑ c ∈ Cs, (Finset.univ.filter (fun p : Fin a × Fin a => f s p.1 - f s p.2 = (c : ℝ))).card := by
    intro s hs0 hs1
    have hbi : Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, f s p.1 - f s p.2 = (k : ℝ)) =
        Cs.biUnion (fun c => Finset.univ.filter (fun p : Fin a × Fin a => f s p.1 - f s p.2 = (c : ℝ))) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨k, hk⟩
        have hb := hM_bound s ⟨hs0.le, hs1.le⟩ p
        rw [hk] at hb
        have h1 : -(M : ℤ) < k := by exact_mod_cast hb.1
        have h2 : k < (M : ℤ) := by exact_mod_cast hb.2
        exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk⟩
      · rintro ⟨c, _, hc⟩; exact ⟨c, hc⟩
    rw [hbi, Finset.card_biUnion]
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    exact hne (by exact_mod_cast (h1.symm.trans h2))
  rw [hsplit_s s₁ hs₁0 hs₁1, hsplit_s s₂ hs₂0 hs₂1]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcard_j : ∀ s : ℝ,
      (Finset.univ.filter (fun p : Fin a × Fin a => f s p.1 - f s p.2 = (c : ℝ))).card + 1 =
      ((Finset.range (a * a + 1)).filter (fun j =>
        if hj : j ≤ a * a then pairMaxSum (f s) j hj - (j : ℝ) * (c : ℝ) = G c s else False)).card := by
    intro s
    let Pgt := Finset.univ.filter (fun p : Fin a × Fin a => (c : ℝ) < f s p.1 - f s p.2)
    let Pge := Finset.univ.filter (fun p : Fin a × Fin a => (c : ℝ) ≤ f s p.1 - f s p.2)
    let Peq := Finset.univ.filter (fun p : Fin a × Fin a => f s p.1 - f s p.2 = (c : ℝ))
    have hIcc : (Finset.range (a * a + 1)).filter (fun j =>
        if hj : j ≤ a * a then pairMaxSum (f s) j hj - (j : ℝ) * (c : ℝ) = G c s else False) =
        Finset.Icc Pgt.card Pge.card := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨hjlt, hjcond⟩
        have hjle : j ≤ a * a := Nat.lt_succ_iff.mp hjlt
        simp only [hjle, ↓reduceDIte] at hjcond
        exact ((sum_max_eq_sup_pairMaxSum (f s) (c : ℝ)).2 j hjle).mp hjcond
      · rintro ⟨h1, h2⟩
        have hjle : j ≤ a * a := h2.trans ((Finset.card_le_univ _).trans_eq (by simp))
        refine ⟨Nat.lt_succ_of_le hjle, ?_⟩
        simp only [hjle, ↓reduceDIte]
        exact ((sum_max_eq_sup_pairMaxSum (f s) (c : ℝ)).2 j hjle).mpr ⟨h1, h2⟩
    change Peq.card + 1 = _
    rw [hIcc, Nat.card_Icc]
    have hsub : Pgt ⊆ Pge := fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.le⟩
    have hdiff : Pge \ Pgt = Peq := by
      ext p; simp only [Pge, Pgt, Peq, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm (not_lt.mp h2) h1, fun h => ⟨h.ge, by linarith⟩⟩
    have hcard_eq : (Pge \ Pgt).card = Pge.card - Pgt.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    rw [hdiff] at hcard_eq
    have hle_c : Pgt.card ≤ Pge.card := Finset.card_le_card hsub
    omega
  have hset_eq :
      (Finset.range (a * a + 1)).filter (fun j =>
        if hj : j ≤ a * a then pairMaxSum (f s₁) j hj - (j : ℝ) * (c : ℝ) = G c s₁ else False) =
      (Finset.range (a * a + 1)).filter (fun j =>
        if hj : j ≤ a * a then pairMaxSum (f s₂) j hj - (j : ℝ) * (c : ℝ) = G c s₂ else False) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hjlt => ?_
    have hjle : j ≤ a * a := Nat.lt_succ_iff.mp hjlt
    simp only [hjle, ↓reduceDIte]
    have hg_conv : ∀ t₁ t₂ r : ℝ, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ r → r ≤ 1 →
        (pairMaxSum (f ((1 - r) * t₁ + r * t₂)) j hjle - (j : ℝ) * (c : ℝ)) ≤
        (1 - r) * (pairMaxSum (f t₁) j hjle - (j : ℝ) * (c : ℝ)) +
        r * (pairMaxSum (f t₂) j hjle - (j : ℝ) * (c : ℝ)) := fun t₁ t₂ r ht₁ ht₂ hr0 hr1 => by
      have := pairMaxSum_convex f j hjle hanti hsum0 hconv_pref t₁ t₂ r ht₁ ht₂ hr0 hr1
      linarith
    exact ⟨convex_touch_affine hg_conv (fun s _ => (sum_max_eq_sup_pairMaxSum (f s) (c : ℝ)).1 j hjle)
      (hG_aff c hc) hs₁0 hs₁1 hs₂0 hs₂1,
      convex_touch_affine hg_conv (fun s _ => (sum_max_eq_sup_pairMaxSum (f s) (c : ℝ)).1 j hjle)
      (hG_aff c hc) hs₂0 hs₂1 hs₁0 hs₁1⟩
  have h1 := hcard_j s₁; have h2 := hcard_j s₂
  rw [hset_eq] at h1; omega

/-- Strict decrease of `hO` along any wide apartment segment `btP A (t • w)` (`∃ i j, 2 ≤ |w i - w j|`)! -/
lemma hO_strict_lt_of_wide {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
    {a : ℕ} {π : F} (ha : 1 < a) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hval : ∀ r : F, r ≠ 0 → ∃ k : ℤ, ‖r‖ = ‖π‖ ^ k)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (w : Fin a → ℤ)
    (hwide : ∃ i₀ j₀ : Fin a, 2 ≤ |w i₀ - w j₀|)
    (hdist_le :
      let ha0 : 0 < a := by omega
      let S := btS ha0 hπ0 hπ1
      let O := btP π (1 : (Matrix (Fin a) (Fin a) F)ˣ) (fun _ => 0)
      let u := fun X : BTNorm (a := a) π => fun i : Fin a => S O X (i.val + 1) - S O X i.val
      (∑ p : Fin a × Fin a, phiPL (u (btP π A (fun i => (w i : ℝ))) p.1 - u (btP π A (fun i => (w i : ℝ))) p.2)) ≤
      (∑ p : Fin a × Fin a, phiPL (u (btP π A (fun _ => 0)) p.1 - u (btP π A (fun _ => 0)) p.2))) :
    ∀ t : ℝ, 0 < t → t < 1 →
      let ha0 : 0 < a := by omega
      let S := btS ha0 hπ0 hπ1
      let O := btP π (1 : (Matrix (Fin a) (Fin a) F)ˣ) (fun _ => 0)
      let u := fun X : BTNorm (a := a) π => fun i : Fin a => S O X (i.val + 1) - S O X i.val
      (∑ p : Fin a × Fin a, phiPL (u (btP π A (fun i => t * (w i : ℝ))) p.1 - u (btP π A (fun i => t * (w i : ℝ))) p.2)) <
      (∑ p : Fin a × Fin a, phiPL (u (btP π A (fun _ => 0)) p.1 - u (btP π A (fun _ => 0)) p.2)) := by
  intro t ht0 ht1 ha0 S O u
  let Y : ℝ → BTNorm (a := a) π := fun s => btP π A (fun i => s * (w i : ℝ))
  let f : ℝ → Fin a → ℝ := fun s => u (Y s)
  have h1_le_0 : (∑ p : Fin a × Fin a, phiPL (f 1 p.1 - f 1 p.2)) ≤
      (∑ p : Fin a × Fin a, phiPL (f 0 p.1 - f 0 p.2)) := by
    simpa [f, Y] using hdist_le
  have hS0 : ∀ X : BTNorm (a := a) π, S O X 0 = 0 ∧ S O X a = 0 := fun X => by
    obtain ⟨E, y, z, hO', hX', _⟩ := btSeg_spec hπ0 hπ1 O X
    obtain ⟨σ, hσ⟩ := exists_antitone_perm (fun i => y i - z i)
    dsimp only [S]; rw [hO', hX']
    constructor
    · rw [btS_same_basis ha0 hπ0 hπ1 E y z (Nat.zero_le a) σ hσ]; simp
    · rw [btS_same_basis ha0 hπ0 hπ1 E y z le_rfl σ hσ]
      have huniv : Finset.univ.filter (fun i : Fin a => i.val < a) = Finset.univ := by
        ext i; simp
      rw [huniv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ha0.ne')]
      have hperm : ∑ i : Fin a, (y (σ i) - z (σ i)) = ∑ l : Fin a, (y l - z l) :=
        Fintype.sum_equiv σ _ _ fun _ => rfl
      rw [hperm, sub_self]
  have hpref : ∀ (X : BTNorm (a := a) π) (k : ℕ), k ≤ a →
      ∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k), u X i = S O X k := by
    intro X k hk
    induction k with
    | zero => simp [(hS0 X).1]
    | succ m ih =>
      have hfilt : (Finset.univ.filter (fun i : Fin a => i.val < m + 1)) =
          insert ⟨m, hk⟩ (Finset.univ.filter (fun i : Fin a => i.val < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hk)]
      dsimp only [u]; ring
  have hanti : ∀ s ∈ Set.Icc (0 : ℝ) 1, Antitone (f s) := fun s _ => by
    obtain ⟨E, y, z, hO', hY', _⟩ := btSeg_spec hπ0 hπ1 O (Y s)
    obtain ⟨σ, hσ⟩ := exists_antitone_perm (fun i => y i - z i)
    have hueq : ∀ i : Fin a, f s i = (y (σ i) - z (σ i)) - (∑ l : Fin a, (y l - z l)) / (a : ℝ) := fun i => by
      dsimp only [f, u, S]
      rw [hO', hY', btS_same_basis ha0 hπ0 hπ1 E y z i.isLt σ hσ,
        btS_same_basis ha0 hπ0 hπ1 E y z i.isLt.le σ hσ]
      have hfilt : (Finset.univ.filter (fun l : Fin a => l.val < i.val + 1)) =
          insert i (Finset.univ.filter (fun l : Fin a => l.val < i.val)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]
    intro i j hij; rw [hueq i, hueq j]; linarith [hσ hij]
  have hsum0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ i : Fin a, f s i = 0 := fun s _ => by
    have huniv : Finset.univ.filter (fun i : Fin a => i.val < a) = Finset.univ := by
      ext i; simp
    rw [← huniv, hpref (Y s) a le_rfl, (hS0 (Y s)).2]
  have hconv_pref : ∀ k ≤ a, ∀ t₁ t₂ r : ℝ, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ r → r ≤ 1 →
      ∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k), f ((1 - r) * t₁ + r * t₂) i ≤
        (1 - r) * (∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k), f t₁ i) +
        r * (∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k), f t₂ i) := by
    intro k hk t₁ t₂ r _ _ hr0 hr1
    rw [hpref _ k hk, hpref _ k hk, hpref _ k hk]
    have hlin : (fun i : Fin a => ((1 - r) * t₁ + r * t₂) * (w i : ℝ)) =
        fun i => (1 - r) * (t₁ * (w i : ℝ)) + r * (t₂ * (w i : ℝ)) := funext fun i => by ring
    dsimp only [Y, S, O]
    rw [hlin]
    exact btS_apt_convex ha0 hπ0 hπ1 1 A (fun _ => 0) _ _ hr0 hr1 hk
  let B0 : ℝ := max (|S O (Y 0) 1| + |S O (Y 0) (a - 1)|) (|S O (Y 1) 1| + |S O (Y 1) (a - 1)|)
  let M : ℕ := ⌈2 * B0 + 2⌉₊
  have hM_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : Fin a × Fin a,
      -(M : ℝ) < f s p.1 - f s p.2 ∧ f s p.1 - f s p.2 < (M : ℝ) := by
    intro s hs p
    have htop_le : f s ⟨0, ha0⟩ ≤ B0 := by
      have h1 : f s ⟨0, ha0⟩ = S O (Y s) 1 := by
        dsimp only [f, u]; rw [(hS0 (Y s)).1, sub_zero]
      have hcv := hconv_pref 1 ha0 0 1 s ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hs.1 hs.2
      rw [hpref _ 1 ha0, hpref _ 1 ha0, hpref _ 1 ha0, mul_zero, zero_add, mul_one] at hcv
      have hb0 : S O (Y 0) 1 ≤ B0 := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_max_left _ _))
      have hb1 : S O (Y 1) 1 ≤ B0 := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_max_right _ _))
      rw [h1]; nlinarith [hs.1, hs.2]
    have hbot_ge : -B0 ≤ f s ⟨a - 1, by omega⟩ := by
      have h1 : f s ⟨a - 1, by omega⟩ = -S O (Y s) (a - 1) := by
        dsimp only [f, u]; rw [show a - 1 + 1 = a by omega, (hS0 (Y s)).2, zero_sub]
      have hcv := hconv_pref (a - 1) (by omega) 0 1 s ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hs.1 hs.2
      rw [hpref _ (a - 1) (by omega), hpref _ (a - 1) (by omega), hpref _ (a - 1) (by omega),
        mul_zero, zero_add, mul_one] at hcv
      have hb0 : S O (Y 0) (a - 1) ≤ B0 :=
        (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_max_left _ _))
      have hb1 : S O (Y 1) (a - 1) ≤ B0 :=
        (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_max_right _ _))
      rw [h1]; nlinarith [hs.1, hs.2]
    have hfi1 : -B0 ≤ f s p.1 ∧ f s p.1 ≤ B0 :=
      ⟨hbot_ge.trans (hanti s hs (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt p.1.isLt))),
       (hanti s hs (Fin.mk_le_mk.mpr (Nat.zero_le p.1.val))).trans htop_le⟩
    have hfi2 : -B0 ≤ f s p.2 ∧ f s p.2 ≤ B0 :=
      ⟨hbot_ge.trans (hanti s hs (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt p.2.isLt))),
       (hanti s hs (Fin.mk_le_mk.mpr (Nat.zero_le p.2.val))).trans htop_le⟩
    have hM_ge : 2 * B0 + 2 ≤ (M : ℝ) := Nat.le_ceil _
    exact ⟨by linarith, by linarith⟩
  by_contra hge; push Not at hge
  have h0_le_t : (∑ p : Fin a × Fin a, phiPL (f 0 p.1 - f 0 p.2)) ≤
      (∑ p : Fin a × Fin a, phiPL (f t p.1 - f t p.2)) := by
    simpa [f, Y] using hge
  have hcount_const := pl_height_affine_const_int_count f M hanti hsum0 hconv_pref hM_bound ht0 ht1 h1_le_0 h0_le_t
  have hcount_w : ∀ s : ℝ,
      (Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, f s p.1 - f s p.2 = (k : ℝ))).card =
      (Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, s * ((w p.1 : ℝ) - (w p.2 : ℝ)) = (k : ℝ))).card := by
    intro s
    obtain ⟨E, y, z, hO', hY', _⟩ := btSeg_spec hπ0 hπ1 O (Y s)
    obtain ⟨σ, hσ⟩ := exists_antitone_perm (fun i => y i - z i)
    have hO_int := btP_int_diff hπ0 hπ1 hval E 1 y hO'.symm
    have hfs : ∀ i : Fin a, f s i = (y (σ i) - z (σ i)) - (∑ l : Fin a, (y l - z l)) / (a : ℝ) := fun i => by
      dsimp only [f, u, S]
      rw [hO', hY', btS_same_basis ha0 hπ0 hπ1 E y z i.isLt σ hσ,
        btS_same_basis ha0 hπ0 hπ1 E y z i.isLt.le σ hσ]
      have hfilt : (Finset.univ.filter (fun l : Fin a => l.val < i.val + 1)) =
          insert i (Finset.univ.filter (fun l : Fin a => l.val < i.val)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]
    have h1 : (Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, f s p.1 - f s p.2 = (k : ℝ))).card =
        (Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, z p.1 - z p.2 = (k : ℝ))).card := by
      refine Finset.card_bij (fun p _ => (σ p.1, σ p.2)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp).2
        obtain ⟨ky, hky⟩ := hO_int (σ p.1) (σ p.2)
        rw [hfs p.1, hfs p.2] at hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ky - k, ?_⟩
        push_cast; linarith
      · intro p₁ _ p₂ _ h
        exact Prod.ext (σ.injective (Prod.mk.inj h).1) (σ.injective (Prod.mk.inj h).2)
      · intro q hq
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
        obtain ⟨ky, hky⟩ := hO_int q.1 q.2
        refine ⟨(σ.symm q.1, σ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ky - k, ?_⟩, by simp⟩
        rw [hfs, hfs, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        push_cast; linarith
    have h2 := btP_frac_count_eq hπ0 hπ1 hval A E (fun i => s * (w i : ℝ)) z hY'
    have h3 : (Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, s * (w p.1 : ℝ) - s * (w p.2 : ℝ) = (k : ℝ))) =
        Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, s * ((w p.1 : ℝ) - (w p.2 : ℝ)) = (k : ℝ)) := by
      ext p; simp [mul_sub]
    rw [h1, ← h2, h3]
  obtain ⟨i₀, j₀, hwide0⟩ := hwide
  let D₀ : ℤ := |w i₀ - w j₀|
  have hD₀_ge2 : (2 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hwide0
  let s₂ : ℝ := 1 / (D₀ : ℝ)
  have hs₂0 : 0 < s₂ := div_pos zero_lt_one (by linarith)
  have hs₂1 : s₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let S_tot : ℤ := ∑ p : Fin a × Fin a, |w p.1 - w p.2|
  have hStot_nn : (0 : ℝ) ≤ (S_tot : ℝ) := by
    exact_mod_cast Finset.sum_nonneg (fun (p : Fin a × Fin a) _ => abs_nonneg (w p.1 - w p.2))
  let s₁ : ℝ := 1 / ((S_tot : ℝ) + 1)
  have hs₁0 : 0 < s₁ := div_pos zero_lt_one (by linarith)
  have hs₁1 : s₁ < 1 := by
    have hD_le : (D₀ : ℝ) ≤ (S_tot : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun p : Fin a × Fin a => |w p.1 - w p.2|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (i₀, j₀))
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have heq_cnt := hcount_const s₁ s₂ hs₁0 hs₁1 hs₂0 hs₂1
  rw [hcount_w s₁, hcount_w s₂] at heq_cnt
  let F1 := Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, s₁ * ((w p.1 : ℝ) - (w p.2 : ℝ)) = (k : ℝ))
  let F2 := Finset.univ.filter (fun p : Fin a × Fin a => ∃ k : ℤ, s₂ * ((w p.1 : ℝ) - (w p.2 : ℝ)) = (k : ℝ))
  have hF1_eq : ∀ p ∈ F1, w p.1 = w p.2 := fun p hp => by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp).2
    have hle : |((w p.1 : ℝ) - (w p.2 : ℝ))| ≤ (S_tot : ℝ) := by
      have h1 : |w p.1 - w p.2| ≤ S_tot :=
        Finset.single_le_sum (f := fun q : Fin a × Fin a => |w q.1 - w q.2|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
      exact_mod_cast h1
    have habs : |(k : ℝ)| < 1 := by
      rw [← hk, abs_mul, abs_of_pos hs₁0]; dsimp [s₁]
      rw [one_div_mul_eq_div, div_lt_one (by linarith)]; linarith
    have hk0 : k = 0 := by
      have h1 : |k| < 1 := by exact_mod_cast habs
      rw [abs_lt] at h1
      omega
    subst hk0; simp only [Int.cast_zero, mul_eq_zero, hs₁0.ne', false_or] at hk
    have : (w p.1 : ℝ) = (w p.2 : ℝ) := sub_eq_zero.mp hk
    exact_mod_cast this
  have hF1_ssub : F1 ⊂ F2 := by
    refine Finset.ssubset_iff_of_subset (fun p hp => ?_) |>.mpr ⟨(i₀, j₀), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, ?_⟩
      rw [hF1_eq p hp]; simp
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, if 0 ≤ w i₀ - w j₀ then 1 else -1, ?_⟩
      dsimp [s₂, D₀]
      by_cases hpos : 0 ≤ w i₀ - w j₀
      · simp only [hpos, ↓reduceIte]; rw [abs_of_nonneg hpos]; push_cast
        have hne : ((w i₀ : ℝ) - (w j₀ : ℝ)) ≠ 0 := by
          have : (2 : ℝ) ≤ (w i₀ : ℝ) - (w j₀ : ℝ) := by
            have h1 : (2 : ℤ) ≤ w i₀ - w j₀ := by rw [abs_of_nonneg hpos] at hwide0; exact hwide0
            exact_mod_cast h1
          linarith
        field_simp [hne]
      · simp only [hpos, ↓reduceIte]; rw [abs_of_neg (not_le.mp hpos)]; push_cast
        have hne : (w i₀ : ℝ) - (w j₀ : ℝ) ≠ 0 := by
          have : (2 : ℝ) ≤ -((w i₀ : ℝ) - (w j₀ : ℝ)) := by
            have h1 : (2 : ℤ) ≤ -(w i₀ - w j₀) := by rw [abs_of_neg (not_le.mp hpos)] at hwide0; exact hwide0
            exact_mod_cast h1
          linarith
        field_simp [hne]
    · intro hmem
      have h0 := hF1_eq (i₀, j₀) hmem
      rw [h0, sub_self, abs_zero] at hwide0; omega
  exact (Finset.card_lt_card hF1_ssub).ne heq_cnt

end PLHeight

end HcMatFourier
