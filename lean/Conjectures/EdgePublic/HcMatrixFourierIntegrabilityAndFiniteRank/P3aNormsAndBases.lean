import Conjectures.EdgePublic.HcMatrixFourierIntegrabilityAndFiniteRank.P1DiscAndVolume

noncomputable section

open Filter Topology
open scoped Classical BigOperators NNReal

namespace HcMatFourier

/-! ### Module 3a: Ultrametric norms `normAt`, Cauchy-Binet `extNormRaw`, and perturbed Goldman-Iwahori -/

section NormAt

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

def normAt {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) (v : Fin a → F) : ℝ :=
  ‖fun i => ‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i‖ * ‖π‖ ^ (y i)‖

omit [IsUltrametricDist F] in
lemma normAt_nonneg {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) (v : Fin a → F) : 0 ≤ normAt π A y v :=
  norm_nonneg _

omit [IsUltrametricDist F] in
lemma normAt_le_iff {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) (v : Fin a → F) {r : ℝ} (hr : 0 ≤ r) :
    normAt π A y v ≤ r ↔
      ∀ i, ‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i‖ * ‖π‖ ^ (y i) ≤ r := by
  unfold normAt
  rw [pi_norm_le_iff_of_nonneg hr]
  refine forall_congr' fun i => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]

omit [IsUltrametricDist F] in
lemma le_normAt {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) (v : Fin a → F) (i : Fin a) :
    ‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i‖ * ‖π‖ ^ (y i) ≤ normAt π A y v :=
  (normAt_le_iff π A y v (normAt_nonneg π A y v)).mp le_rfl i

omit [IsUltrametricDist F] in
lemma normAt_smul {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) (c : F) (v : Fin a → F) :
    normAt π A y (c • v) = ‖c‖ * normAt π A y v := by
  unfold normAt
  have heq : (fun i => ‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec (c • v)) i‖ * ‖π‖ ^ (y i)) =
      ‖c‖ • (fun i => ‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i‖ * ‖π‖ ^ (y i)) := by
    funext i
    rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, norm_mul, mul_assoc]
  rw [heq, norm_smul, Real.norm_of_nonneg (norm_nonneg c)]

lemma normAt_add_le_max {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) (v w : Fin a → F) :
    normAt π A y (v + w) ≤ max (normAt π A y v) (normAt π A y w) := by
  rw [normAt_le_iff π A y (v + w) (le_max_of_le_left (normAt_nonneg π A y v))]
  intro i
  rw [Matrix.mulVec_add, Pi.add_apply]
  calc ‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i +
          ((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec w) i‖ * ‖π‖ ^ (y i)
      ≤ max ‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i‖
          ‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec w) i‖ * ‖π‖ ^ (y i) :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
          (Real.rpow_nonneg (norm_nonneg _) _)
    _ = max (‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i‖ * ‖π‖ ^ (y i))
          (‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec w) i‖ * ‖π‖ ^ (y i)) :=
        max_mul_of_nonneg _ _ (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ max (normAt π A y v) (normAt π A y w) :=
        max_le_max (le_normAt π A y v i) (le_normAt π A y w i)

omit [IsUltrametricDist F] in
lemma normAt_neg {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) (v : Fin a → F) : normAt π A y (-v) = normAt π A y v := by
  have h := normAt_smul π A y (-1 : F) v
  simpa using h

omit [IsUltrametricDist F] in
lemma normAt_eq_zero_iff {a : ℕ} {π : F} (hπ : 0 < ‖π‖)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℝ) (v : Fin a → F) :
    normAt π A y v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    have hle : ∀ i, ‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i‖ * ‖π‖ ^ (y i) ≤ 0 :=
      (normAt_le_iff π A y v le_rfl).mp h0.le
    have hmul0 : (↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v = 0 := by
      funext i
      have hi := hle i
      have hpos : 0 < ‖π‖ ^ (y i) := Real.rpow_pos_of_pos hπ _
      have hn0 : ‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i‖ = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_left hi hpos) (norm_nonneg _)
      exact norm_eq_zero.mp hn0
    calc v = (1 : Matrix (Fin a) (Fin a) F).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((A : Matrix (Fin a) (Fin a) F) * (↑A⁻¹ : Matrix (Fin a) (Fin a) F)).mulVec v := by
          rw [Units.mul_inv]
      _ = (A : Matrix (Fin a) (Fin a) F).mulVec ((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
  · rintro rfl
    have h0 : (fun _ : Fin a => (0 : ℝ)) = 0 := rfl
    simp [normAt, h0]

omit [IsUltrametricDist F] in
lemma normAt_col {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) (j : Fin a) :
    normAt π A y (fun k => (A : Matrix (Fin a) (Fin a) F) k j) = ‖π‖ ^ (y j) := by
  have hmv : (↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec (fun k => (A : Matrix (Fin a) (Fin a) F) k j) =
      Pi.single j (1 : F) := by
    funext i
    have h1 : ((↑A⁻¹ : Matrix (Fin a) (Fin a) F) * (A : Matrix (Fin a) (Fin a) F)) i j =
        (1 : Matrix (Fin a) (Fin a) F) i j := by rw [Units.inv_mul]
    rw [Matrix.mul_apply] at h1
    change ∑ k, (↑A⁻¹ : Matrix (Fin a) (Fin a) F) i k * (A : Matrix (Fin a) (Fin a) F) k j = _
    rw [h1, Matrix.one_apply, Pi.single_apply]
  refine le_antisymm ?_ ?_
  · rw [normAt_le_iff π A y _ (Real.rpow_nonneg (norm_nonneg _) _)]
    intro i
    rw [hmv, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Real.rpow_nonneg (norm_nonneg _) _]
  · have hle := le_normAt π A y (fun k => (A : Matrix (Fin a) (Fin a) F) k j) j
    rw [hmv, Pi.single_eq_same, norm_one, one_mul] at hle
    exact hle

omit [IsUltrametricDist F] in
lemma normAt_mul_left {a : ℕ} (π : F) (g A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) (v : Fin a → F) :
    normAt π (g * A) y ((g : Matrix (Fin a) (Fin a) F).mulVec v) = normAt π A y v := by
  have hmv : (↑(g * A)⁻¹ : Matrix (Fin a) (Fin a) F).mulVec ((g : Matrix (Fin a) (Fin a) F).mulVec v) =
      (↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v := by
    rw [Matrix.mulVec_mulVec]
    congr 1
    simp [Matrix.mul_assoc]
  unfold normAt
  rw [hmv]

omit [IsUltrametricDist F] in
lemma normAt_add_const {a : ℕ} {π : F} (hπ : 0 < ‖π‖)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℝ) (c : ℝ) (v : Fin a → F) :
    normAt π A (fun i => y i + c) v = ‖π‖ ^ c * normAt π A y v := by
  unfold normAt
  have heq : (fun i => ‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i‖ * ‖π‖ ^ (y i + c)) =
      (‖π‖ ^ c) • (fun i => ‖((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i‖ * ‖π‖ ^ (y i)) := by
    funext i
    rw [Real.rpow_add hπ, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hπ.le _)]

omit [IsUltrametricDist F] in
lemma continuous_normAt {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) : Continuous (normAt π A y) := by
  unfold normAt
  refine Continuous.norm (continuous_pi fun i => (Continuous.norm ?_).mul continuous_const)
  have hmv : (fun v : Fin a → F => ((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i) =
      fun v => ∑ j : Fin a, (↑A⁻¹ : Matrix (Fin a) (Fin a) F) i j * v j := rfl
  rw [hmv]
  exact continuous_sum_finset Finset.univ _ fun j _ => continuous_const.mul (continuous_apply j)

lemma norm_mulVec_eq_of_unitO {a : ℕ} (u : (Matrix (Fin a) (Fin a) F)ˣ) (hu : unitO u)
    (v : Fin a → F) : ‖(u : Matrix (Fin a) (Fin a) F).mulVec v‖ = ‖v‖ := by
  have hle : ∀ (w : (Matrix (Fin a) (Fin a) F)ˣ), unitO w → ∀ x : Fin a → F,
      ‖(w : Matrix (Fin a) (Fin a) F).mulVec x‖ ≤ ‖x‖ := fun w hw x => by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i
    change ‖∑ j : Fin a, (w : Matrix (Fin a) (Fin a) F) i j * x j‖ ≤ ‖x‖
    refine ultrametric_norm_sum_le Finset.univ _ (norm_nonneg x) fun j _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (hw i j).1 (norm_le_pi_norm x j) (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul])
  refine le_antisymm (hle u hu v) ?_
  have hinv : unitO u⁻¹ := fun i j => ⟨(hu i j).2, by simpa using (hu i j).1⟩
  have hback := hle u⁻¹ hinv ((u : Matrix (Fin a) (Fin a) F).mulVec v)
  rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at hback

lemma normAt_unitO_right {a : ℕ} (π : F) (A u : (Matrix (Fin a) (Fin a) F)ˣ)
    (hu : unitO u) (v : Fin a → F) :
    normAt π (A * u) (fun _ => 0) v = normAt π A (fun _ => 0) v := by
  have h0 : ∀ B : (Matrix (Fin a) (Fin a) F)ˣ,
      normAt π B (fun _ => 0) v = ‖(↑B⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v‖ := fun B => by
    unfold normAt
    have heq : (fun i => ‖((↑B⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i‖ * ‖π‖ ^ (0 : ℝ)) =
        fun i => ‖((↑B⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i‖ := by
      funext i; simp
    rw [heq]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_le_pi_norm _ i
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      have h := norm_le_pi_norm (fun j => ‖((↑B⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) j‖) i
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at h
  rw [h0 (A * u), h0 A]
  have hinv : (↑(A * u)⁻¹ : Matrix (Fin a) (Fin a) F) =
      (↑u⁻¹ : Matrix (Fin a) (Fin a) F) * (↑A⁻¹ : Matrix (Fin a) (Fin a) F) := by simp
  rw [hinv, ← Matrix.mulVec_mulVec]
  have hu' : unitO u⁻¹ := fun i j => ⟨(hu i j).2, by simpa using (hu i j).1⟩
  exact norm_mulVec_eq_of_unitO u⁻¹ hu' _

omit [IsUltrametricDist F] in
lemma normAt_diag_right {a : ℕ} {π : F} (hπ : 0 < ‖π‖)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℤ)
    (d : (Matrix (Fin a) (Fin a) F)ˣ) (hd : (d : Matrix (Fin a) (Fin a) F) = Matrix.diagonal (fun i => π ^ (y i)))
    (v : Fin a → F) :
    normAt π (A * d) (fun _ => 0) v = normAt π A (fun i => -((y i : ℤ) : ℝ)) v := by
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp hπ.ne'
  have hd_inv : (↑d⁻¹ : Matrix (Fin a) (Fin a) F) = Matrix.diagonal (fun i => (π ^ (y i))⁻¹) := by
    have hmul : (d : Matrix (Fin a) (Fin a) F) * Matrix.diagonal (fun i => (π ^ (y i))⁻¹) = 1 := by
      rw [hd, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; exact mul_inv_cancel₀ (zpow_ne_zero _ hπ_ne)
    have h1 := congrArg ((↑d⁻¹ : Matrix (Fin a) (Fin a) F) * ·) hmul
    simpa [← Matrix.mul_assoc] using h1.symm
  unfold normAt
  congr 1; funext i
  have hinv : (↑(A * d)⁻¹ : Matrix (Fin a) (Fin a) F) =
      (↑d⁻¹ : Matrix (Fin a) (Fin a) F) * (↑A⁻¹ : Matrix (Fin a) (Fin a) F) := by simp
  rw [hinv, ← Matrix.mulVec_mulVec, hd_inv, Matrix.mulVec_diagonal]
  simp only [Real.rpow_zero, mul_one, norm_mul, norm_inv, norm_zpow, Real.rpow_neg hπ.le,
    Real.rpow_intCast, mul_comm]

end NormAt

/-! #### Cauchy-Binet formula and intrinsic exterior norm `extNormRaw` / ratio `ratioM` -/

section CauchyBinet

variable {F : Type*} [CommRing F]

/-- Exact Cauchy-Binet identity for `(Fin k × Fin a) * (Fin a × Fin k)`. -/
lemma cauchyBinet_det {a k : ℕ} (P : Matrix (Fin k) (Fin a) F) (Q : Matrix (Fin a) (Fin k) F) :
    (P * Q).det =
      ∑ J : {J : Finset (Fin a) // J.card = k},
        (P.submatrix id (J.1.orderEmbOfFin J.2)).det *
        (Q.submatrix (J.1.orderEmbOfFin J.2) id).det := by
  -- Step 1: expand `det (P * Q) = ∑ f : Fin k → Fin a, (∏ p, P p (f p)) * det (fun p r => Q (f p) r)`!
  have hstep1 : (P * Q).det =
      ∑ f : Fin k → Fin a, (∏ p : Fin k, P p (f p)) * (Matrix.of fun p r : Fin k => Q (f p) r).det := by
    rw [Matrix.det_apply]
    have hperm : ∀ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ∏ r : Fin k, (P * Q) (σ r) r =
          ∑ f : Fin k → Fin a, Equiv.Perm.sign σ • ∏ r : Fin k, (P (σ r) (f (σ r)) * Q (f (σ r)) r) := by
      intro σ
      have hprod : (∏ r : Fin k, (P * Q) (σ r) r) =
          ∏ r : Fin k, ∑ j : Fin a, (P (σ r) j * Q j r) :=
        Finset.prod_congr rfl fun r _ => by rw [Matrix.mul_apply]
      rw [hprod, Fintype.prod_sum, Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin a))) _ _ fun g => ?_
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      simp [Equiv.arrowCongr]
    simp_rw [hperm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib]
    have hperm_prod : (∏ r : Fin k, P (σ r) (f (σ r))) = ∏ p : Fin k, P p (f p) :=
      Fintype.prod_equiv σ _ _ (fun _ => rfl)
    rw [hperm_prod, mul_smul_comm]
    rfl
  rw [hstep1]
  -- Step 2: drop non-injective `f` (whose determinant has two equal rows)!
  have hzero_noninj : ∀ f : Fin k → Fin a, ¬ Function.Injective f →
      (∏ p : Fin k, P p (f p)) * (Matrix.of fun p r : Fin k => Q (f p) r).det = 0 := by
    intro f hni
    have hpair : ∃ p₁ p₂ : Fin k, p₁ ≠ p₂ ∧ f p₁ = f p₂ := by
      by_contra hall; push Not at hall
      exact hni fun x y hxy => by by_contra hne; exact hall x y hne hxy
    obtain ⟨p₁, p₂, hne, heq⟩ := hpair
    have hdet0 : (Matrix.of fun p r : Fin k => Q (f p) r).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun r => by simp [heq])
    rw [hdet0, mul_zero]
  let Inj : Finset (Fin k → Fin a) := Finset.univ.filter Function.Injective
  have hfilter : (∑ f : Fin k → Fin a, (∏ p : Fin k, P p (f p)) *
        (Matrix.of fun p r : Fin k => Q (f p) r).det) =
      ∑ f ∈ Inj, (∏ p : Fin k, P p (f p)) * (Matrix.of fun p r : Fin k => Q (f p) r).det := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective]
    have hrest : (∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin a => ¬ Function.Injective f),
        (∏ p : Fin k, P p (f p)) * (Matrix.of fun p r : Fin k => Q (f p) r).det) = 0 :=
      Finset.sum_eq_zero fun f hf => hzero_noninj f (Finset.mem_filter.mp hf).2
    rw [hrest, add_zero]
  rw [hfilter]
  -- Step 3: biject `Inj` with `({J // J.card = k} × Equiv.Perm (Fin k))` via `(J, σ) ↦ J.orderEmb ∘ σ`!
  let Φ : {J : Finset (Fin a) // J.card = k} × Equiv.Perm (Fin k) → (Fin k → Fin a) :=
    fun p r => (p.1.1.orderEmbOfFin p.1.2) (p.2 r)
  have hΦ_mem : ∀ p, Φ p ∈ Inj := fun ⟨J, σ⟩ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (J.1.orderEmbOfFin J.2).injective.comp σ.injective⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨J₁, hJ₁⟩, σ₁⟩ ⟨⟨J₂, hJ₂⟩, σ₂⟩ heq
    have hJ : J₁ = J₂ := by
      have h1 : Finset.univ.image (Φ (⟨J₁, hJ₁⟩, σ₁)) = J₁ := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Φ]
        constructor
        · rintro ⟨r, rfl⟩; exact Finset.orderEmbOfFin_mem J₁ hJ₁ (σ₁ r)
        · intro hx
          obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin J₁ hJ₁).symm ▸ (show x ∈ (J₁ : Set (Fin a)) from hx)
          exact ⟨σ₁.symm i, by simpa using hi⟩
      have h2 : Finset.univ.image (Φ (⟨J₂, hJ₂⟩, σ₂)) = J₂ := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Φ]
        constructor
        · rintro ⟨r, rfl⟩; exact Finset.orderEmbOfFin_mem J₂ hJ₂ (σ₂ r)
        · intro hx
          obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin J₂ hJ₂).symm ▸ (show x ∈ (J₂ : Set (Fin a)) from hx)
          exact ⟨σ₂.symm i, by simpa using hi⟩
      rw [← h1, ← h2, heq]
    subst hJ
    congr 1
    apply Equiv.ext; intro r
    exact (J₁.orderEmbOfFin hJ₁).injective (congrFun heq r)
  have hΦ_surj : ∀ f ∈ Inj, ∃ p, Φ p = f := by
    intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    let J : Finset (Fin a) := Finset.univ.image f
    have hJcard : J.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hmem : ∀ r : Fin k, f r ∈ (J : Set (Fin a)) := fun r =>
      Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ r))
    have hex : ∀ r : Fin k, ∃ i : Fin k, J.orderEmbOfFin hJcard i = f r := fun r => by
      have := hmem r
      rw [← Finset.range_orderEmbOfFin J hJcard] at this
      exact this
    choose g hg using hex
    have hginj : Function.Injective g := fun r₁ r₂ h =>
      hinj (by rw [← hg r₁, ← hg r₂, h])
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    refine ⟨(⟨J, hJcard⟩, σ), funext fun r => hg r⟩
  rw [← Finset.sum_bij (fun p _ => Φ p) (fun p _ => hΦ_mem p)
    (fun p₁ _ p₂ _ h => hΦ_inj h) (fun f hf => let ⟨p, hp⟩ := hΦ_surj f hf; ⟨p, Finset.mem_univ _, hp⟩)
    (fun _ _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Matrix.det_transpose (P.submatrix id (J.1.orderEmbOfFin J.2)), Matrix.det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hrow : (Matrix.of fun p r : Fin k => Q ((J.1.orderEmbOfFin J.2) (σ p)) r) =
      (Q.submatrix (J.1.orderEmbOfFin J.2) id).submatrix σ id := by
    ext p r; rfl
  have hdet_row : (Matrix.of fun p r : Fin k => Q ((J.1.orderEmbOfFin J.2) (σ p)) r).det =
      Equiv.Perm.sign σ • (Q.submatrix (J.1.orderEmbOfFin J.2) id).det := by
    rw [hrow, Matrix.det_permute, Units.smul_def, zsmul_eq_mul]
  rw [hdet_row, mul_smul_comm, smul_mul_assoc]
  rfl

end CauchyBinet

/-! #### Intrinsic exterior norm `extNormRaw` and ratio `ratioM` -/

section ExtNorm

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

def extNormRaw {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) (k : ℕ) (v : Fin k → (Fin a → F)) : ℝ :=
  ‖fun I : {I : Finset (Fin a) // I.card = k} =>
    ‖Matrix.det (fun p r : Fin k =>
      ((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec (v r)) ((I.1.orderEmbOfFin I.2) p))‖ *
    ∏ i ∈ I.1, ‖π‖ ^ (y i)‖

def ratioM {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℝ)
    (B : (Matrix (Fin a) (Fin a) F)ˣ) (z : Fin a → ℝ) (k : ℕ) : ℝ :=
  ‖fun IJ : {I : Finset (Fin a) // I.card = k} × {J : Finset (Fin a) // J.card = k} =>
    ‖(((↑B⁻¹ : Matrix (Fin a) (Fin a) F) * (A : Matrix (Fin a) (Fin a) F)).submatrix
        (IJ.1.1.orderEmbOfFin IJ.1.2) (IJ.2.1.orderEmbOfFin IJ.2.2)).det‖ *
      (∏ i ∈ IJ.1.1, ‖π‖ ^ (z i)) / (∏ j ∈ IJ.2.1, ‖π‖ ^ (y j))‖

omit [IsUltrametricDist F] in
lemma extNormRaw_nonneg {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) (k : ℕ) (v : Fin k → (Fin a → F)) :
    0 ≤ extNormRaw π A y k v := norm_nonneg _

omit [IsUltrametricDist F] in
lemma ratioM_nonneg {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℝ)
    (B : (Matrix (Fin a) (Fin a) F)ˣ) (z : Fin a → ℝ) (k : ℕ) :
    0 ≤ ratioM π A y B z k := norm_nonneg _

omit [IsUltrametricDist F] in
lemma extNormRaw_le_iff {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) (k : ℕ) (v : Fin k → (Fin a → F)) {r : ℝ} (hr : 0 ≤ r) :
    extNormRaw π A y k v ≤ r ↔
      ∀ I : {I : Finset (Fin a) // I.card = k},
        ‖Matrix.det (fun p r : Fin k =>
          ((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec (v r)) ((I.1.orderEmbOfFin I.2) p))‖ *
        ∏ i ∈ I.1, ‖π‖ ^ (y i) ≤ r := by
  unfold extNormRaw
  rw [pi_norm_le_iff_of_nonneg hr]
  refine forall_congr' fun I => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))]

omit [IsUltrametricDist F] in
lemma le_extNormRaw {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ)
    (y : Fin a → ℝ) (k : ℕ) (v : Fin k → (Fin a → F))
    (I : {I : Finset (Fin a) // I.card = k}) :
    ‖Matrix.det (fun p r : Fin k =>
      ((↑A⁻¹ : Matrix (Fin a) (Fin a) F).mulVec (v r)) ((I.1.orderEmbOfFin I.2) p))‖ *
    ∏ i ∈ I.1, ‖π‖ ^ (y i) ≤ extNormRaw π A y k v :=
  (extNormRaw_le_iff π A y k v (extNormRaw_nonneg π A y k v)).mp le_rfl I

omit [IsUltrametricDist F] in
lemma ratioM_le_iff {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℝ)
    (B : (Matrix (Fin a) (Fin a) F)ˣ) (z : Fin a → ℝ) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ratioM π A y B z k ≤ r ↔
      ∀ I J : {I : Finset (Fin a) // I.card = k},
        ‖(((↑B⁻¹ : Matrix (Fin a) (Fin a) F) * (A : Matrix (Fin a) (Fin a) F)).submatrix
            (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖ *
          (∏ i ∈ I.1, ‖π‖ ^ (z i)) / (∏ j ∈ J.1, ‖π‖ ^ (y j)) ≤ r := by
  unfold ratioM
  rw [pi_norm_le_iff_of_nonneg hr, Prod.forall]
  refine forall_congr' fun I => forall_congr' fun J => ?_
  rw [Real.norm_of_nonneg (div_nonneg
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))]

omit [IsUltrametricDist F] in
lemma le_ratioM {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℝ)
    (B : (Matrix (Fin a) (Fin a) F)ˣ) (z : Fin a → ℝ) (k : ℕ)
    (I J : {I : Finset (Fin a) // I.card = k}) :
    ‖(((↑B⁻¹ : Matrix (Fin a) (Fin a) F) * (A : Matrix (Fin a) (Fin a) F)).submatrix
        (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖ *
      (∏ i ∈ I.1, ‖π‖ ^ (z i)) / (∏ j ∈ J.1, ‖π‖ ^ (y j)) ≤ ratioM π A y B z k :=
  (ratioM_le_iff π A y B z k (ratioM_nonneg π A y B z k)).mp le_rfl I J

/-- Fundamental Cauchy-Binet bound: `extNormRaw B z k v ≤ ratioM A y B z k * extNormRaw A y k v`! -/
lemma extNormRaw_le_ratioM_mul {a : ℕ} {π : F} (hπ : 0 < ‖π‖)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℝ)
    (B : (Matrix (Fin a) (Fin a) F)ˣ) (z : Fin a → ℝ)
    (k : ℕ) (v : Fin k → (Fin a → F)) :
    extNormRaw π B z k v ≤ ratioM π A y B z k * extNormRaw π A y k v := by
  let M := Matrix (Fin a) (Fin a) F
  rw [extNormRaw_le_iff π B z k v (mul_nonneg (ratioM_nonneg _ _ _ _ _ _) (extNormRaw_nonneg _ _ _ _ _))]
  intro I
  let T : M := (↑B⁻¹ : M) * (A : M)
  let U : Matrix (Fin a) (Fin k) F := fun i r => ((↑A⁻¹ : M).mulVec (v r)) i
  have hmat : (fun p r : Fin k => ((↑B⁻¹ : M).mulVec (v r)) ((I.1.orderEmbOfFin I.2) p)) =
      (T.submatrix (I.1.orderEmbOfFin I.2) id) * U := by
    ext p r
    change ((↑B⁻¹ : M).mulVec (v r)) ((I.1.orderEmbOfFin I.2) p) =
      ∑ j : Fin a, T ((I.1.orderEmbOfFin I.2) p) j * ((↑A⁻¹ : M).mulVec (v r)) j
    have hmul : (T.mulVec ((↑A⁻¹ : M).mulVec (v r))) = (↑B⁻¹ : M).mulVec (v r) := by
      rw [Matrix.mulVec_mulVec]
      dsimp only [T]
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← hmul]
    rfl
  rw [hmat, cauchyBinet_det]
  have hprod_z_nn : 0 ≤ ∏ i ∈ I.1, ‖π‖ ^ (z i) :=
    Finset.prod_nonneg fun _ _ => Real.rpow_nonneg hπ.le _
  have hnorm_sum : ‖∑ J : {J : Finset (Fin a) // J.card = k},
        ((T.submatrix (I.1.orderEmbOfFin I.2) id).submatrix id (J.1.orderEmbOfFin J.2)).det *
        (U.submatrix (J.1.orderEmbOfFin J.2) id).det‖ * (∏ i ∈ I.1, ‖π‖ ^ (z i)) ≤
      ratioM π A y B z k * extNormRaw π A y k v := by
    have hterm : ∀ J : {J : Finset (Fin a) // J.card = k},
        ‖((T.submatrix (I.1.orderEmbOfFin I.2) id).submatrix id (J.1.orderEmbOfFin J.2)).det *
          (U.submatrix (J.1.orderEmbOfFin J.2) id).det‖ * (∏ i ∈ I.1, ‖π‖ ^ (z i)) ≤
          ratioM π A y B z k * extNormRaw π A y k v := fun J => by
      have hprod_y_pos : 0 < ∏ j ∈ J.1, ‖π‖ ^ (y j) :=
        Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ _
      have h1 := le_ratioM π A y B z k I J
      have h2 := le_extNormRaw π A y k v J
      rw [norm_mul]
      calc ‖(T.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖ *
            ‖(U.submatrix (J.1.orderEmbOfFin J.2) id).det‖ * (∏ i ∈ I.1, ‖π‖ ^ (z i))
          = (‖(T.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖ *
              (∏ i ∈ I.1, ‖π‖ ^ (z i)) / (∏ j ∈ J.1, ‖π‖ ^ (y j))) *
            (‖(U.submatrix (J.1.orderEmbOfFin J.2) id).det‖ * (∏ j ∈ J.1, ‖π‖ ^ (y j))) := by
            field_simp [hprod_y_pos.ne']
        _ ≤ ratioM π A y B z k * extNormRaw π A y k v :=
            mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) hprod_y_pos.le) (ratioM_nonneg _ _ _ _ _ _)
    by_cases hprod_z0 : ∏ i ∈ I.1, ‖π‖ ^ (z i) = 0
    · rw [hprod_z0, mul_zero]; exact mul_nonneg (ratioM_nonneg _ _ _ _ _ _) (extNormRaw_nonneg _ _ _ _ _)
    · have hprod_z_pos : 0 < ∏ i ∈ I.1, ‖π‖ ^ (z i) := lt_of_le_of_ne hprod_z_nn (Ne.symm hprod_z0)
      rw [← le_div_iff₀ hprod_z_pos]
      refine ultrametric_norm_sum_le Finset.univ _ (div_nonneg (mul_nonneg (ratioM_nonneg _ _ _ _ _ _)
        (extNormRaw_nonneg _ _ _ _ _)) hprod_z_pos.le) fun J _ => ?_
      rw [le_div_iff₀ hprod_z_pos]
      exact hterm J
  exact hnorm_sum

omit [IsUltrametricDist F] in
/-- Value of `extNormRaw π A y k` on the `J`-columns of `A`! -/
lemma extNormRaw_cols_self {a : ℕ} {π : F} (hπ : 0 < ‖π‖)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℝ)
    {k : ℕ} (J : {J : Finset (Fin a) // J.card = k}) :
    extNormRaw π A y k (fun r i => (A : Matrix (Fin a) (Fin a) F) i ((J.1.orderEmbOfFin J.2) r)) =
      ∏ j ∈ J.1, ‖π‖ ^ (y j) := by
  let M := Matrix (Fin a) (Fin a) F
  have hmv : ∀ r : Fin k, (↑A⁻¹ : M).mulVec (fun i => (A : M) i ((J.1.orderEmbOfFin J.2) r)) =
      Pi.single ((J.1.orderEmbOfFin J.2) r) (1 : F) := fun r => by
    funext i
    have h1 : ((↑A⁻¹ : M) * (A : M)) i ((J.1.orderEmbOfFin J.2) r) =
        (1 : M) i ((J.1.orderEmbOfFin J.2) r) := by rw [Units.inv_mul]
    rw [Matrix.mul_apply] at h1
    change ∑ l, (↑A⁻¹ : M) i l * (A : M) l ((J.1.orderEmbOfFin J.2) r) = _
    rw [h1, Matrix.one_apply, Pi.single_apply]
  have hdet_I : ∀ I : {I : Finset (Fin a) // I.card = k},
      Matrix.det (fun p r : Fin k =>
        ((↑A⁻¹ : M).mulVec (fun i => (A : M) i ((J.1.orderEmbOfFin J.2) r))) ((I.1.orderEmbOfFin I.2) p)) =
      if I = J then 1 else 0 := fun I => by
    by_cases hIJ : I = J
    · subst hIJ; simp only [↓reduceIte]
      have h1 : (fun p r : Fin k =>
          ((↑A⁻¹ : M).mulVec (fun i => (A : M) i ((I.1.orderEmbOfFin I.2) r))) ((I.1.orderEmbOfFin I.2) p)) =
          (1 : Matrix (Fin k) (Fin k) F) := by
        ext p r; rw [hmv r, Pi.single_apply, Matrix.one_apply]
        by_cases hpr : p = r
        · subst hpr; simp
        · have hne : (I.1.orderEmbOfFin I.2) p ≠ (I.1.orderEmbOfFin I.2) r :=
            fun h => hpr ((I.1.orderEmbOfFin I.2).injective h)
          simp [hpr, hne]
      rw [h1, Matrix.det_one]
    · simp only [hIJ, ↓reduceIte]
      have hex : ∃ p : Fin k, (I.1.orderEmbOfFin I.2) p ∉ J.1 := by
        by_contra hall; push Not at hall
        have hsub : I.1 ⊆ J.1 := fun x hx => by
          have hx' : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨p, rfl⟩ := hx'
          exact hall p
        exact hIJ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2])))
      obtain ⟨p₀, hp₀⟩ := hex
      refine Matrix.det_eq_zero_of_row_eq_zero p₀ fun r => ?_
      rw [hmv r, Pi.single_apply]
      have hne : (I.1.orderEmbOfFin I.2) p₀ ≠ (J.1.orderEmbOfFin J.2) r := fun h =>
        hp₀ (h ▸ Finset.orderEmbOfFin_mem J.1 J.2 r)
      simp [hne]
  refine le_antisymm ?_ ?_
  · rw [extNormRaw_le_iff π A y k _ (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg hπ.le _)]
    intro I; rw [hdet_I I]
    by_cases hIJ : I = J
    · subst hIJ; simp
    · simp [hIJ, Finset.prod_nonneg fun _ _ => Real.rpow_nonneg hπ.le _]
  · have h := le_extNormRaw π A y k
      (fun r i => (A : M) i ((J.1.orderEmbOfFin J.2) r)) J
    simp only [hdet_I J, ↓reduceIte, norm_one, one_mul] at h
    exact h

omit [IsUltrametricDist F] in
/-- Value of `extNormRaw π B z k` on the `J`-columns of `A` gives exact `ratioM` characterization! -/
lemma extNormRaw_cols_other {a : ℕ} (π : F)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (B : (Matrix (Fin a) (Fin a) F)ˣ) (z : Fin a → ℝ)
    {k : ℕ} (J : {J : Finset (Fin a) // J.card = k}) :
    extNormRaw π B z k (fun r i => (A : Matrix (Fin a) (Fin a) F) i ((J.1.orderEmbOfFin J.2) r)) =
      ‖fun I : {I : Finset (Fin a) // I.card = k} =>
        ‖(((↑B⁻¹ : Matrix (Fin a) (Fin a) F) * (A : Matrix (Fin a) (Fin a) F)).submatrix
            (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖ *
        ∏ i ∈ I.1, ‖π‖ ^ (z i)‖ := by
  unfold extNormRaw
  rfl

/-- If `∀ v, normAt π A y v = c * normAt π A' y' v` (`c > 0`), then `extNormRaw` scales by `c^k`! -/
lemma extNormRaw_eq_of_normAt_smul {a : ℕ} {π : F} (hπ : 0 < ‖π‖)
    (A A' : (Matrix (Fin a) (Fin a) F)ˣ) (y y' : Fin a → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, normAt π A y v = c * normAt π A' y' v) (k : ℕ) (v : Fin k → (Fin a → F)) :
    extNormRaw π A y k v = c ^ k * extNormRaw π A' y' k v := by
  -- First prove `ratioM A' y' A y k ≤ c^k` and `ratioM A y A' y' k ≤ c^(-k)`!
  have hbound : ∀ (D E : (Matrix (Fin a) (Fin a) F)ˣ) (u w : Fin a → ℝ) (d : ℝ), 0 < d →
      (∀ x, normAt π E w x ≤ d * normAt π D u x) → ratioM π D u E w k ≤ d ^ k := by
    intro D E u w d hd hDE
    rw [ratioM_le_iff π D u E w k (pow_nonneg hd.le k)]
    intro I J
    have hprod_u_pos : 0 < ∏ j ∈ J.1, ‖π‖ ^ (u j) :=
      Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ _
    rw [div_le_iff₀ hprod_u_pos]
    -- Every entry `(i, j)` of `E⁻¹ D` satisfies `‖(E⁻¹ D) i j‖ * ‖π‖^{w i} ≤ d * ‖π‖^{u j}`!
    have hentry : ∀ i j : Fin a,
        ‖((↑E⁻¹ : Matrix (Fin a) (Fin a) F) * (D : Matrix (Fin a) (Fin a) F)) i j‖ * ‖π‖ ^ (w i) ≤
          d * ‖π‖ ^ (u j) := fun i j => by
      have hcol := hDE (fun l => (D : Matrix (Fin a) (Fin a) F) l j)
      rw [normAt_col] at hcol
      have hle := le_normAt π E w (fun l => (D : Matrix (Fin a) (Fin a) F) l j) i
      exact hle.trans hcol
    rw [Matrix.det_apply]
    have hprod_w_pos : 0 < ∏ i ∈ I.1, ‖π‖ ^ (w i) :=
      Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ _
    rw [← le_div_iff₀ hprod_w_pos]
    refine ultrametric_norm_sum_le Finset.univ _ (div_nonneg (mul_nonneg (pow_nonneg hd.le k) hprod_u_pos.le)
      hprod_w_pos.le) fun σ _ => ?_
    rw [le_div_iff₀ hprod_w_pos, Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
    have hsign1 : ‖((Equiv.Perm.sign σ : ℤ) : F)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hsign1, one_mul]
    have hprod_I : (∏ i ∈ I.1, ‖π‖ ^ (w i)) = ∏ p : Fin k, ‖π‖ ^ (w ((I.1.orderEmbOfFin I.2) (σ p))) := by
      have h1 : (∏ i ∈ I.1, ‖π‖ ^ (w i)) = ∏ p : Fin k, ‖π‖ ^ (w ((I.1.orderEmbOfFin I.2) p)) := by
        refine Finset.prod_bij (fun p _ => (I.1.orderEmbOfFin I.2) p)
          (fun p _ => Finset.orderEmbOfFin_mem I.1 I.2 p)
          (fun p₁ _ p₂ _ h => (I.1.orderEmbOfFin I.2).injective h)
          (fun i hi => by
            have : i ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hi
            obtain ⟨p, rfl⟩ := this; exact ⟨p, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl) |>.symm
      rw [h1]
      exact (Fintype.prod_equiv σ _ _ fun _ => rfl).symm
    have hprod_J : (∏ j ∈ J.1, ‖π‖ ^ (u j)) = ∏ p : Fin k, ‖π‖ ^ (u ((J.1.orderEmbOfFin J.2) p)) := by
      refine Finset.prod_bij (fun p _ => (J.1.orderEmbOfFin J.2) p)
        (fun p _ => Finset.orderEmbOfFin_mem J.1 J.2 p)
        (fun p₁ _ p₂ _ h => (J.1.orderEmbOfFin J.2).injective h)
        (fun j hj => by
          have : j ∈ Set.range (J.1.orderEmbOfFin J.2) := by rw [Finset.range_orderEmbOfFin]; exact hj
          obtain ⟨p, rfl⟩ := this; exact ⟨p, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl) |>.symm
    rw [hprod_I, hprod_J, ← Finset.prod_mul_distrib]
    calc ∏ p : Fin k, ‖((↑E⁻¹ : Matrix (Fin a) (Fin a) F) * (D : Matrix (Fin a) (Fin a) F))
            ((I.1.orderEmbOfFin I.2) (σ p)) ((J.1.orderEmbOfFin J.2) p)‖ *
            ‖π‖ ^ (w ((I.1.orderEmbOfFin I.2) (σ p)))
        ≤ ∏ p : Fin k, (d * ‖π‖ ^ (u ((J.1.orderEmbOfFin J.2) p))) := by
          have hpl : ∀ (s : Finset (Fin k)) (f g : Fin k → ℝ),
              (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ g p) → ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
            intro s f g hf hfg
            induction s using Finset.induction_on with
            | empty => simp
            | insert x s hx ih =>
              rw [Finset.prod_insert hx, Finset.prod_insert hx]
              exact mul_le_mul (hfg x (Finset.mem_insert_self x s))
                (ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
                  (fun p hp => hfg p (Finset.mem_insert_of_mem hp)))
                (Finset.prod_nonneg fun p hp => hf p (Finset.mem_insert_of_mem hp))
                ((hf x (Finset.mem_insert_self x s)).trans (hfg x (Finset.mem_insert_self x s)))
          exact hpl Finset.univ _ _ (fun p _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hπ.le _))
            (fun p _ => hentry _ _)
      _ = d ^ k * ∏ p : Fin k, ‖π‖ ^ (u ((J.1.orderEmbOfFin J.2) p)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : extNormRaw π A y k v ≤ c ^ k * extNormRaw π A' y' k v :=
    (extNormRaw_le_ratioM_mul hπ A' y' A y k v).trans
      (mul_le_mul_of_nonneg_right (hbound A' A y' y c hc (fun x => (h x).le)) (extNormRaw_nonneg _ _ _ _ _))
  have h2 : extNormRaw π A' y' k v ≤ c⁻¹ ^ k * extNormRaw π A y k v :=
    (extNormRaw_le_ratioM_mul hπ A y A' y' k v).trans
      (mul_le_mul_of_nonneg_right
        (hbound A A' y y' c⁻¹ (inv_pos.mpr hc) (fun x => by rw [h x, inv_mul_cancel_left₀ hc.ne']))
        (extNormRaw_nonneg _ _ _ _ _))
  refine le_antisymm h1 ?_
  have hmul := mul_le_mul_of_nonneg_left h2 (pow_nonneg hc.le k)
  rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_mul] at hmul

/-- Exact scaling of `ratioM` under homothety of `normAt`! -/
lemma ratioM_eq_of_normAt_smul {a : ℕ} {π : F} (hπ : 0 < ‖π‖)
    (A A' B B' : (Matrix (Fin a) (Fin a) F)ˣ) (y y' z z' : Fin a → ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA : ∀ v, normAt π A y v = c₁ * normAt π A' y' v)
    (hB : ∀ v, normAt π B z v = c₂ * normAt π B' z' v) (k : ℕ) :
    ratioM π A y B z k = (c₂ / c₁) ^ k * ratioM π A' y' B' z' k := by
  have hle : ∀ (D₁ D₂ E₁ E₂ : (Matrix (Fin a) (Fin a) F)ˣ) (u₁ u₂ w₁ w₂ : Fin a → ℝ) (d₁ d₂ : ℝ),
      0 < d₁ → 0 < d₂ →
      (∀ v, normAt π D₁ u₁ v = d₁ * normAt π D₂ u₂ v) →
      (∀ v, normAt π E₁ w₁ v = d₂ * normAt π E₂ w₂ v) →
      ratioM π D₁ u₁ E₁ w₁ k ≤ (d₂ / d₁) ^ k * ratioM π D₂ u₂ E₂ w₂ k := by
    intro D₁ D₂ E₁ E₂ u₁ u₂ w₁ w₂ d₁ d₂ hd₁ hd₂ hD hE
    rw [ratioM_le_iff π D₁ u₁ E₁ w₁ k (mul_nonneg (pow_nonneg (div_nonneg hd₂.le hd₁.le) k) (ratioM_nonneg _ _ _ _ _ _))]
    intro I J
    let v : Fin k → (Fin a → F) := fun r i => (D₁ : Matrix (Fin a) (Fin a) F) i ((J.1.orderEmbOfFin J.2) r)
    have hv_D1 : extNormRaw π D₁ u₁ k v = ∏ j ∈ J.1, ‖π‖ ^ (u₁ j) := extNormRaw_cols_self hπ D₁ u₁ J
    have hprod_pos : 0 < ∏ j ∈ J.1, ‖π‖ ^ (u₁ j) := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ _
    rw [div_le_iff₀ hprod_pos, ← hv_D1]
    have hleft : ‖(((↑E₁⁻¹ : Matrix (Fin a) (Fin a) F) * (D₁ : Matrix (Fin a) (Fin a) F)).submatrix
          (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖ * (∏ i ∈ I.1, ‖π‖ ^ (w₁ i)) ≤
        extNormRaw π E₁ w₁ k v := by
      have hsub : (((↑E₁⁻¹ : Matrix (Fin a) (Fin a) F) * (D₁ : Matrix (Fin a) (Fin a) F)).submatrix
          (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)) =
          fun p r => ((↑E₁⁻¹ : Matrix (Fin a) (Fin a) F).mulVec (v r)) ((I.1.orderEmbOfFin I.2) p) := by
        ext p r; rfl
      rw [hsub]; exact le_extNormRaw π E₁ w₁ k v I
    refine hleft.trans ?_
    rw [extNormRaw_eq_of_normAt_smul hπ E₁ E₂ w₁ w₂ hd₂ hE k v,
      extNormRaw_eq_of_normAt_smul hπ D₁ D₂ u₁ u₂ hd₁ hD k v]
    have hmain := extNormRaw_le_ratioM_mul hπ D₂ u₂ E₂ w₂ k v
    calc d₂ ^ k * extNormRaw π E₂ w₂ k v
        ≤ d₂ ^ k * (ratioM π D₂ u₂ E₂ w₂ k * extNormRaw π D₂ u₂ k v) :=
          mul_le_mul_of_nonneg_left hmain (pow_nonneg hd₂.le k)
      _ = (d₂ / d₁) ^ k * ratioM π D₂ u₂ E₂ w₂ k * (d₁ ^ k * extNormRaw π D₂ u₂ k v) := by
          rw [div_pow]; field_simp [pow_ne_zero k hd₁.ne']
  refine le_antisymm (hle A A' B B' y y' z z' c₁ c₂ hc₁ hc₂ hA hB) ?_
  have hrev := hle A' A B' B y' y z' z c₁⁻¹ c₂⁻¹ (inv_pos.mpr hc₁) (inv_pos.mpr hc₂)
    (fun v => by rw [hA v, inv_mul_cancel_left₀ hc₁.ne'])
    (fun v => by rw [hB v, inv_mul_cancel_left₀ hc₂.ne'])
  have hmul := mul_le_mul_of_nonneg_left hrev (pow_nonneg (div_nonneg hc₂.le hc₁.le) k)
  have hinv_cancel : (c₂ / c₁) ^ k * (c₂⁻¹ / c₁⁻¹) ^ k = 1 := by
    rw [← mul_pow]; field_simp [hc₁.ne', hc₂.ne']; simp
  rwa [← mul_assoc, hinv_cancel, one_mul] at hmul

/-- Submultiplicativity of `ratioM`! -/
lemma ratioM_mul_le {a : ℕ} {π : F} (hπ : 0 < ‖π‖)
    (A B C : (Matrix (Fin a) (Fin a) F)ˣ) (y z w : Fin a → ℝ) (k : ℕ) :
    ratioM π A y C w k ≤ ratioM π A y B z k * ratioM π B z C w k := by
  rw [ratioM_le_iff π A y C w k (mul_nonneg (ratioM_nonneg _ _ _ _ _ _) (ratioM_nonneg _ _ _ _ _ _))]
  intro I J
  let v : Fin k → (Fin a → F) := fun r i => (A : Matrix (Fin a) (Fin a) F) i ((J.1.orderEmbOfFin J.2) r)
  have hprod_pos : 0 < ∏ j ∈ J.1, ‖π‖ ^ (y j) := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ _
  rw [div_le_iff₀ hprod_pos, ← extNormRaw_cols_self hπ A y J]
  have hleft : ‖(((↑C⁻¹ : Matrix (Fin a) (Fin a) F) * (A : Matrix (Fin a) (Fin a) F)).submatrix
        (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖ * (∏ i ∈ I.1, ‖π‖ ^ (w i)) ≤
      extNormRaw π C w k v := by
    have hsub : (((↑C⁻¹ : Matrix (Fin a) (Fin a) F) * (A : Matrix (Fin a) (Fin a) F)).submatrix
        (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)) =
        fun p r => ((↑C⁻¹ : Matrix (Fin a) (Fin a) F).mulVec (v r)) ((I.1.orderEmbOfFin I.2) p) := by
      ext p r; rfl
    rw [hsub]; exact le_extNormRaw π C w k v I
  calc _ ≤ extNormRaw π C w k v := hleft
    _ ≤ ratioM π B z C w k * extNormRaw π B z k v := extNormRaw_le_ratioM_mul hπ B z C w k v
    _ ≤ ratioM π B z C w k * (ratioM π A y B z k * extNormRaw π A y k v) :=
        mul_le_mul_of_nonneg_left (extNormRaw_le_ratioM_mul hπ A y B z k v) (ratioM_nonneg _ _ _ _ _ _)
    _ = ratioM π A y B z k * ratioM π B z C w k * extNormRaw π A y k v := by ring

omit [IsUltrametricDist F] in
/-- Exact formula for `ratioM` in a common adapted basis `(E, y)` and `(E, z)`! -/
lemma ratioM_same_basis {a : ℕ} {π : F} (hπ : 0 < ‖π‖)
    (E : (Matrix (Fin a) (Fin a) F)ˣ) (y z : Fin a → ℝ) (k : ℕ) :
    ratioM π E y E z k =
      ‖fun I : {I : Finset (Fin a) // I.card = k} => ∏ i ∈ I.1, ‖π‖ ^ (z i - y i)‖ := by
  have hdet : ∀ I J : {I : Finset (Fin a) // I.card = k},
      (((↑E⁻¹ : Matrix (Fin a) (Fin a) F) * (E : Matrix (Fin a) (Fin a) F)).submatrix
        (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det = if I = J then 1 else 0 := by
    intro I J
    rw [Units.inv_mul]
    by_cases hIJ : I = J
    · subst hIJ; simp only [↓reduceIte]
      have h1 : (1 : Matrix (Fin a) (Fin a) F).submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) = 1 := by
        ext p r; simp only [Matrix.submatrix_apply, Matrix.one_apply]
        by_cases hpr : p = r
        · subst hpr; simp
        · have hne : (I.1.orderEmbOfFin I.2) p ≠ (I.1.orderEmbOfFin I.2) r :=
            fun h => hpr ((I.1.orderEmbOfFin I.2).injective h)
          simp [hpr, hne]
      rw [h1, Matrix.det_one]
    · simp only [hIJ, ↓reduceIte]
      have hex : ∃ p : Fin k, (I.1.orderEmbOfFin I.2) p ∉ J.1 := by
        by_contra hall; push Not at hall
        have hsub : I.1 ⊆ J.1 := fun x hx => by
          have : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨p, rfl⟩ := this; exact hall p
        exact hIJ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2])))
      obtain ⟨p₀, hp₀⟩ := hex
      refine Matrix.det_eq_zero_of_row_eq_zero p₀ fun r => ?_
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      have hne : (I.1.orderEmbOfFin I.2) p₀ ≠ (J.1.orderEmbOfFin J.2) r := fun h =>
        hp₀ (h ▸ Finset.orderEmbOfFin_mem J.1 J.2 r)
      simp [hne]
  refine le_antisymm ?_ ?_
  · rw [ratioM_le_iff π E y E z k (norm_nonneg _)]
    intro I J; rw [hdet I J]
    by_cases hIJ : I = J
    · subst hIJ
      simp only [↓reduceIte, norm_one, one_mul, ← Finset.prod_div_distrib]
      have heq : (∏ i ∈ I.1, ‖π‖ ^ (z i) / ‖π‖ ^ (y i)) = ∏ i ∈ I.1, ‖π‖ ^ (z i - y i) :=
        Finset.prod_congr rfl fun i _ => (Real.rpow_sub hπ _ _).symm
      rw [heq]
      have hle := norm_le_pi_norm
        (fun K : {K : Finset (Fin a) // K.card = k} => ∏ i ∈ K.1, ‖π‖ ^ (z i - y i)) I
      rwa [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg hπ.le _)] at hle
    · simp only [hIJ, ↓reduceIte, norm_zero, zero_mul, zero_div]; exact norm_nonneg _
  · rw [pi_norm_le_iff_of_nonneg (ratioM_nonneg _ _ _ _ _ _)]
    intro I
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg hπ.le _)]
    have hle := le_ratioM π E y E z k I I
    rw [hdet I I] at hle
    simp only [↓reduceIte, norm_one, one_mul, ← Finset.prod_div_distrib] at hle
    have heq : (∏ i ∈ I.1, ‖π‖ ^ (z i) / ‖π‖ ^ (y i)) = ∏ i ∈ I.1, ‖π‖ ^ (z i - y i) :=
      Finset.prod_congr rfl fun i _ => (Real.rpow_sub hπ _ _).symm
    rwa [heq] at hle

omit [IsUltrametricDist F] in
/-- Exact formula for `ratioM` at top degree `k = a`! -/
lemma ratioM_top {a : ℕ} {π : F} (hπ : 0 < ‖π‖)
    (A B : (Matrix (Fin a) (Fin a) F)ˣ) (y z : Fin a → ℝ) :
    ratioM π A y B z a =
      ‖((↑B⁻¹ : Matrix (Fin a) (Fin a) F) * (A : Matrix (Fin a) (Fin a) F)).det‖ *
        (∏ i : Fin a, ‖π‖ ^ (z i)) / (∏ j : Fin a, ‖π‖ ^ (y j)) := by
  let U : {I : Finset (Fin a) // I.card = a} := ⟨Finset.univ, by simp⟩
  have huniq : ∀ I : {I : Finset (Fin a) // I.card = a}, I = U := fun I =>
    Subtype.ext (Finset.eq_univ_of_card I.1 (by simpa using I.2))
  have hemb : ∀ i : Fin a, U.1.orderEmbOfFin U.2 i = i := by
    let f := U.1.orderEmbOfFin U.2
    have hge : ∀ i : Fin a, i ≤ f i := by
      have hup : ∀ k : ℕ, (hk : k < a) → k ≤ (f ⟨k, hk⟩).val := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have hlt : (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val :=
            f.strictMono (show (⟨k, by omega⟩ : Fin a) < ⟨k + 1, hk⟩ by simp [Fin.lt_def])
          have hprev := ih (by omega)
          omega
      intro i
      change i.val ≤ (f i).val
      exact hup i.val i.isLt
    have hle : ∀ i : Fin a, f i ≤ i := fun i => by
      have hdown : ∀ k : ℕ, (hk : k < a) → (f ⟨a - 1 - k, by omega⟩).val ≤ a - 1 - k := by
        intro k
        induction k with
        | zero => intro _; exact Nat.le_sub_one_of_lt (f _).isLt
        | succ k ih =>
          intro hk
          have hlt : (f ⟨a - 1 - (k + 1), by omega⟩).val < (f ⟨a - 1 - k, by omega⟩).val :=
            f.strictMono (show (⟨a - 1 - (k + 1), by omega⟩ : Fin a) < ⟨a - 1 - k, by omega⟩ by
              simp [Fin.lt_def]; omega)
          have hprev := ih (by omega)
          omega
      have h := hdown (a - 1 - i.val) (by omega)
      have heq : (⟨a - 1 - (a - 1 - i.val), by omega⟩ : Fin a) = i := by
        ext; dsimp; omega
      rw [heq] at h
      change (f i).val ≤ i.val
      omega
    exact fun i => le_antisymm (hle i) (hge i)
  have hsub : (((↑B⁻¹ : Matrix (Fin a) (Fin a) F) * (A : Matrix (Fin a) (Fin a) F)).submatrix
      (U.1.orderEmbOfFin U.2) (U.1.orderEmbOfFin U.2)) =
      (↑B⁻¹ : Matrix (Fin a) (Fin a) F) * (A : Matrix (Fin a) (Fin a) F) := by
    ext i j; simp [Matrix.submatrix, hemb]
  refine le_antisymm ?_ ?_
  · rw [ratioM_le_iff π A y B z a (div_nonneg (mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg hπ.le _))
      (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg hπ.le _))]
    intro I J
    rw [huniq I, huniq J, hsub]
  · have h := le_ratioM π A y B z a U U
    rwa [hsub] at h

omit [IsUltrametricDist F] in
/-- Exact formula for `ratioM` at degree `k = 0` (`= 1`)! -/
lemma ratioM_zero {a : ℕ} (π : F)
    (A B : (Matrix (Fin a) (Fin a) F)ˣ) (y z : Fin a → ℝ) :
    ratioM π A y B z 0 = 1 := by
  let E0 : {I : Finset (Fin a) // I.card = 0} := ⟨∅, rfl⟩
  have huniq : ∀ I : {I : Finset (Fin a) // I.card = 0}, I = E0 := fun I =>
    Subtype.ext (Finset.card_eq_zero.mp I.2)
  refine le_antisymm ?_ ?_
  · rw [ratioM_le_iff π A y B z 0 zero_le_one]
    intro I J; rw [huniq I, huniq J]; simp [E0]
  · have h := le_ratioM π A y B z 0 E0 E0
    simpa [E0] using h

omit [IsUltrametricDist F] in
/-- Real power of a finite product of nonnegative reals equals the product of real powers. -/
lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (t : ℝ) :
    (∏ i ∈ s, f i) ^ t = ∏ i ∈ s, f i ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

omit [IsUltrametricDist F] in
/-- Log-convexity of `ratioM` along a flat segment `y(t) = (1 - t) • y + t • z`! -/
lemma ratioM_convex {a : ℕ} {π : F} (hπ : 0 < ‖π‖)
    (D E : (Matrix (Fin a) (Fin a) F)ˣ) (w y z : Fin a → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    ratioM π D w E (fun i => (1 - t) * y i + t * z i) k ≤
      ratioM π D w E y k ^ (1 - t) * ratioM π D w E z k ^ t := by
  rw [ratioM_le_iff π D w E _ k (mul_nonneg (Real.rpow_nonneg (ratioM_nonneg _ _ _ _ _ _) _)
    (Real.rpow_nonneg (ratioM_nonneg _ _ _ _ _ _) _))]
  intro I J
  set c : ℝ := ‖(((↑E⁻¹ : Matrix (Fin a) (Fin a) F) * (D : Matrix (Fin a) (Fin a) F)).submatrix
      (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖
  set py : ℝ := ∏ i ∈ I.1, ‖π‖ ^ (y i)
  set pz : ℝ := ∏ i ∈ I.1, ‖π‖ ^ (z i)
  set pw : ℝ := ∏ j ∈ J.1, ‖π‖ ^ (w j)
  have hpy : 0 < py := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ _
  have hpz : 0 < pz := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ _
  have hpw : 0 < pw := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ _
  have hpt : (∏ i ∈ I.1, ‖π‖ ^ ((1 - t) * y i + t * z i)) = py ^ (1 - t) * pz ^ t := by
    have h1 : ∀ i ∈ I.1, ‖π‖ ^ ((1 - t) * y i + t * z i) =
        (‖π‖ ^ (y i)) ^ (1 - t) * (‖π‖ ^ (z i)) ^ t := fun i _ => by
      rw [Real.rpow_add hπ, ← Real.rpow_mul hπ.le, ← Real.rpow_mul hπ.le, mul_comm (y i), mul_comm (z i)]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib,
      ← finset_prod_rpow I.1 _ (fun _ _ => Real.rpow_nonneg hπ.le _),
      ← finset_prod_rpow I.1 _ (fun _ _ => Real.rpow_nonneg hπ.le _)]
  rw [hpt]
  have hval : c * (py ^ (1 - t) * pz ^ t) / pw = (c * py / pw) ^ (1 - t) * (c * pz / pw) ^ t := by
    by_cases hc : c = 0
    · simp only [hc, zero_mul, zero_div]
      by_cases ht0' : t = 0
      · subst ht0'; simp
      · by_cases ht1' : t = 1
        · subst ht1'; simp
        · rw [Real.zero_rpow (sub_ne_zero.mpr (Ne.symm ht1')), zero_mul]
    · have hc_pos : 0 < c := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc)
      rw [Real.div_rpow (mul_nonneg hc_pos.le hpy.le) hpw.le,
        Real.div_rpow (mul_nonneg hc_pos.le hpz.le) hpw.le,
        Real.mul_rpow hc_pos.le hpy.le, Real.mul_rpow hc_pos.le hpz.le]
      have hc_eq : c ^ (1 - t) * c ^ t = c := by
        rw [← Real.rpow_add hc_pos, sub_add_cancel, Real.rpow_one]
      have hpw_eq : pw ^ (1 - t) * pw ^ t = pw := by
        rw [← Real.rpow_add hpw, sub_add_cancel, Real.rpow_one]
      calc c * (py ^ (1 - t) * pz ^ t) / pw
          = (c ^ (1 - t) * c ^ t) * (py ^ (1 - t) * pz ^ t) / (pw ^ (1 - t) * pw ^ t) := by
              rw [hc_eq, hpw_eq]
        _ = (c ^ (1 - t) * py ^ (1 - t) / pw ^ (1 - t)) * (c ^ t * pz ^ t / pw ^ t) := by ring
  rw [hval]
  exact mul_le_mul
    (Real.rpow_le_rpow (div_nonneg (mul_nonneg (norm_nonneg _) hpy.le) hpw.le)
      (le_ratioM π D w E y k I J) (by linarith))
    (Real.rpow_le_rpow (div_nonneg (mul_nonneg (norm_nonneg _) hpz.le) hpw.le)
      (le_ratioM π D w E z k I J) ht0)
    (Real.rpow_nonneg (div_nonneg (mul_nonneg (norm_nonneg _) hpz.le) hpw.le) _)
    (Real.rpow_nonneg (ratioM_nonneg _ _ _ _ _ _) _)

omit [IsUltrametricDist F] in
/-- Left `Mˣ`-invariance of `ratioM`! -/
lemma ratioM_mul_left {a : ℕ} (π : F) (g A B : (Matrix (Fin a) (Fin a) F)ˣ)
    (y z : Fin a → ℝ) (k : ℕ) :
    ratioM π (g * A) y (g * B) z k = ratioM π A y B z k := by
  unfold ratioM
  have heq : ((↑(g * B)⁻¹ : Matrix (Fin a) (Fin a) F) * ((g * A : (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F)) =
      (↑B⁻¹ : Matrix (Fin a) (Fin a) F) * (A : Matrix (Fin a) (Fin a) F) := by
    simp [Matrix.mul_assoc]
  rw [heq]

end ExtNorm

/-! #### Perturbed Goldman-Iwahori Common Adapted Basis Theorem -/

section GoldmanIwahori

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]

private lemma annulus_isCompact {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖)
    (A E : (Matrix (Fin a) (Fin a) F)ˣ) (w : Fin a → ℝ) (S : Finset (Fin a)) :
    IsCompact {v : Fin a → F |
      (∀ i ∉ S, ((↑E⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) i = 0) ∧
      ‖π‖ ≤ normAt π A w v ∧ normAt π A w v ≤ 1} := by
  let M := Matrix (Fin a) (Fin a) F
  let W : Set (Fin a → F) := {v | ∀ i ∉ S, ((↑E⁻¹ : M).mulVec v) i = 0}
  have hW_cl : IsClosed W := by
    have : W = ⋂ i ∈ (Finset.univ \ S), {v : Fin a → F | ((↑E⁻¹ : M).mulVec v) i = 0} := by
      ext v; simp [W]
    rw [this]
    refine isClosed_biInter fun i _ => isClosed_eq ?_ continuous_const
    have heq : (fun v : Fin a → F => ((↑E⁻¹ : M).mulVec v) i) =
        fun v => ∑ j : Fin a, (↑E⁻¹ : M) i j * v j := rfl
    rw [heq]
    exact continuous_sum_finset Finset.univ _ fun j _ => continuous_const.mul (continuous_apply j)
  have hK_cl : IsClosed {v : Fin a → F | v ∈ W ∧ ‖π‖ ≤ normAt π A w v ∧ normAt π A w v ≤ 1} :=
    hW_cl.inter ((isClosed_le continuous_const (continuous_normAt π A w)).inter
      (isClosed_le (continuous_normAt π A w) continuous_const))
  let fA : Fin a → ℝ := fun i => ∑ j : Fin a, ‖(A : M) i j‖ * ‖π‖ ^ (-w j)
  let C_A : ℝ := ∑ i : Fin a, fA i
  have hfA_nn : ∀ i : Fin a, 0 ≤ fA i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hπ0.le _)
  have hCA_nn : 0 ≤ C_A := Finset.sum_nonneg fun i _ => hfA_nn i
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin a → F) C_A) hK_cl ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hCA_nn]
  intro i
  have hv_eq : v i = ∑ j : Fin a, (A : M) i j * ((↑A⁻¹ : M).mulVec v) j := by
    have h1 : (A : M).mulVec ((↑A⁻¹ : M).mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    exact (congrFun h1 i).symm
  rw [hv_eq]
  have hle_i : ‖∑ j : Fin a, (A : M) i j * ((↑A⁻¹ : M).mulVec v) j‖ ≤ fA i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hle : ‖((↑A⁻¹ : M).mulVec v) j‖ * ‖π‖ ^ (w j) ≤ 1 := (le_normAt π A w v j).trans hv.2.2
    rw [Real.rpow_neg hπ0.le]
    have hpos : 0 < ‖π‖ ^ (w j) := Real.rpow_pos_of_pos hπ0 _
    have hmul : ‖((↑A⁻¹ : M).mulVec v) j‖ ≤ 1 / ‖π‖ ^ (w j) := (le_div_iff₀ hpos).mpr hle
    simpa [one_div] using hmul
  exact hle_i.trans (Finset.single_le_sum (fun i' _ => hfA_nn i') (Finset.mem_univ i))

omit [IsUltrametricDist F] [ProperSpace F] in
private lemma scale_into_annulus {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (w : Fin a → ℝ) (v : Fin a → F) (hv : v ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ‖π‖ ≤ normAt π A w (c • v) ∧ normAt π A w (c • v) ≤ 1 := by
  have hq : 1 < ‖π‖⁻¹ := (one_lt_inv₀ hπ0).mpr hπ1
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp hπ0.ne'
  have hα_pos : 0 < normAt π A w v := lt_of_le_of_ne (normAt_nonneg _ _ _ _)
    (Ne.symm ((normAt_eq_zero_iff hπ0 A w v).not.mpr hv))
  let q : ℝ := ‖π‖⁻¹
  have hq_pos : 0 < q := inv_pos.mpr hπ0
  have hlogq : 0 < Real.log q := Real.log_pos hq
  let k : ℤ := ⌊Real.log (normAt π A w v) / Real.log q⌋
  have hk_le : (k : ℝ) ≤ Real.log (normAt π A w v) / Real.log q := Int.floor_le _
  have hk_gt : Real.log (normAt π A w v) / Real.log q < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hlow : q ^ (k : ℝ) ≤ normAt π A w v := by
    rw [Real.rpow_def_of_pos hq_pos, ← Real.le_log_iff_exp_le hα_pos, mul_comm]
    exact (le_div_iff₀ hlogq).mp hk_le
  have hhigh : normAt π A w v ≤ q ^ ((k : ℝ) + 1) := by
    rw [Real.rpow_def_of_pos hq_pos, ← Real.log_le_iff_le_exp hα_pos, mul_comm]
    exact ((div_lt_iff₀ hlogq).mp hk_gt).le
  refine ⟨π ^ (k + 1), zpow_ne_zero _ hπ_ne, ?_, ?_⟩
  · rw [normAt_smul, norm_zpow]
    have h1 : ‖π‖ ^ (k + 1) = q ^ (-(k : ℝ) - 1) := by
      rw [← Real.rpow_intCast]; dsimp [q]
      rw [Real.inv_rpow hπ0.le, ← Real.rpow_neg hπ0.le]; congr 1; push_cast; ring
    rw [h1]
    calc ‖π‖ = q ^ (-1 : ℝ) := by dsimp [q]; rw [Real.rpow_neg_one, inv_inv]
      _ = q ^ (-(k : ℝ) - 1) * q ^ (k : ℝ) := by rw [← Real.rpow_add hq_pos]; ring_nf
      _ ≤ q ^ (-(k : ℝ) - 1) * normAt π A w v := mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hq_pos.le _)
  · rw [normAt_smul, norm_zpow]
    have h1 : ‖π‖ ^ (k + 1) = q ^ (-((k : ℝ) + 1)) := by
      rw [← Real.rpow_intCast]; dsimp [q]
      rw [Real.inv_rpow hπ0.le, ← Real.rpow_neg hπ0.le]; congr 1; push_cast; ring
    rw [h1]
    calc q ^ (-((k : ℝ) + 1)) * normAt π A w v ≤ q ^ (-((k : ℝ) + 1)) * q ^ ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hhigh (Real.rpow_nonneg hq_pos.le _)
      _ = 1 := by rw [← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero]

/-- Perturbed Goldman-Iwahori: given `A, E : Mˣ`, `w, y, s : Fin a → ℝ`, there exist `h₀ > 0`,
a basis matrix `D : Mˣ`, a permutation `perm : Equiv.Perm (Fin a)`, and weights `uA, uE : Fin a → ℝ`
such that `D` is adapted to `normAt π A w` AND simultaneously adapted to
`normAt π E (fun i => y i - h * s i)` with exact linear weights `uE i - h * s (perm i)`
for ALL `0 ≤ h ≤ h₀`! (Setting `s = 0` gives standard Goldman-Iwahori!) -/
theorem exists_perturbed_common_basis {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (A E : (Matrix (Fin a) (Fin a) F)ˣ) (w y s : Fin a → ℝ) :
    ∃ (h₀ : ℝ) (D : (Matrix (Fin a) (Fin a) F)ˣ) (perm : Equiv.Perm (Fin a))
      (uA uE : Fin a → ℝ),
      0 < h₀ ∧
      (∀ v, normAt π A w v = normAt π D uA v) ∧
      (∀ h : ℝ, 0 ≤ h → h ≤ h₀ →
        ∀ v, normAt π E (fun i => y i - h * s i) v =
          normAt π D (fun i => uE i - h * s (perm i)) v) := by
  let M := Matrix (Fin a) (Fin a) F
  let α : (Fin a → F) → ℝ := normAt π A w
  let β : ℝ → (Fin a → F) → ℝ := fun h => normAt π E (fun i => y i - h * s i)
  have hq : 1 < ‖π‖⁻¹ := one_lt_inv₀ hπ0 |>.mpr hπ1
  have hlog_neg : Real.log ‖π‖ < 0 := Real.log_neg hπ0 hπ1
  -- Coordinate subspace `W S := {v | ∀ i ∉ S, (E⁻¹ v) i = 0}`!
  let W : Finset (Fin a) → Set (Fin a → F) :=
    fun S => {v : Fin a → F | ∀ i ∉ S, ((↑E⁻¹ : M).mulVec v) i = 0}
  have hscale_annulus : ∀ v : Fin a → F, v ≠ 0 →
      ∃ c : F, c ≠ 0 ∧ ‖π‖ ≤ α (c • v) ∧ α (c • v) ≤ 1 :=
    scale_into_annulus hπ0 hπ1 A w
  -- Strong induction on `n = S.card`!
  have hind : ∀ (n : ℕ) (S : Finset (Fin a)), S.card = n →
      ∃ (h₀ : ℝ) (b : Fin n → (Fin a → F)) (p : Fin n → Fin a),
        0 < h₀ ∧
        (∀ k, p k ∈ S) ∧ Function.Injective p ∧
        (∀ k, b k ∈ W S ∧ b k ≠ 0) ∧
        (∀ v ∈ W S, ∃ c : Fin n → F, v = ∑ k : Fin n, c k • b k) ∧
        (∀ c : Fin n → F, α (∑ k : Fin n, c k • b k) = ‖fun k : Fin n => ‖c k‖ * α (b k)‖) ∧
        (∀ h : ℝ, 0 ≤ h → h ≤ h₀ → ∀ c : Fin n → F,
          β h (∑ k : Fin n, c k • b k) =
            ‖fun k : Fin n => ‖c k‖ * β 0 (b k) * ‖π‖ ^ (-h * s (p k))‖) := by
    intro n
    induction n with
    | zero =>
      intro S hS
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hS
      refine ⟨1, Fin.elim0, Fin.elim0, zero_lt_one, fun k => Fin.elim0 k, fun k => Fin.elim0 k,
        fun k => Fin.elim0 k, ?_, ?_, ?_⟩
      · intro v hv
        refine ⟨Fin.elim0, ?_⟩
        rw [Finset.univ_eq_empty, Finset.sum_empty]
        have hmv0 : (↑E⁻¹ : M).mulVec v = 0 := funext fun i => hv i (by simp [hS0])
        calc v = ((E : M) * (↑E⁻¹ : M)).mulVec v := by rw [Units.mul_inv, Matrix.one_mulVec]
          _ = (E : M).mulVec ((↑E⁻¹ : M).mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hmv0, Matrix.mulVec_zero]
      · intro c
        have h0a : (fun _ : Fin a => (0 : ℝ)) = 0 := rfl
        have h00 : (fun k : Fin 0 => ‖c k‖ * α (Fin.elim0 k)) = 0 := Subsingleton.elim _ _
        rw [Finset.univ_eq_empty, Finset.sum_empty, h00, norm_zero]
        exact (normAt_eq_zero_iff hπ0 A w 0).mpr rfl
      · intro h _ _ c
        have h00 : (fun k : Fin 0 => ‖c k‖ * β 0 (Fin.elim0 k) * ‖π‖ ^ (-h * s (Fin.elim0 k))) = 0 :=
          Subsingleton.elim _ _
        rw [Finset.univ_eq_empty, Finset.sum_empty, h00, norm_zero]
        exact (normAt_eq_zero_iff hπ0 E _ 0).mpr rfl
    | succ m ih =>
      intro S hS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      -- Compact nonempty annulus `K := {v ∈ W S | ‖π‖ ≤ α v ∧ α v ≤ 1}`!
      let K : Set (Fin a → F) := {v | v ∈ W S ∧ ‖π‖ ≤ α v ∧ α v ≤ 1}
      have hK_ne : K.Nonempty := by
        obtain ⟨i_any, hi_any⟩ := hSne
        let v₀ : Fin a → F := fun j => (E : M) j i_any
        have hv₀_W : v₀ ∈ W S := fun i hi => by
          have h1 : ((↑E⁻¹ : M) * (E : M)) i i_any = (1 : M) i i_any := by rw [Units.inv_mul]
          change ((↑E⁻¹ : M) * (E : M)) i i_any = 0
          rw [h1, Matrix.one_apply_ne (show i ≠ i_any from fun h => hi (h ▸ hi_any))]
        have hv₀_ne : v₀ ≠ 0 := by
          intro h0
          have h1 := normAt_col π E (fun _ => 0) i_any
          rw [show (fun j => (E : M) j i_any) = 0 from h0, (normAt_eq_zero_iff hπ0 E _ _).mpr rfl,
            Real.rpow_zero] at h1
          norm_num at h1
        obtain ⟨c, hc0, hc1, hc2⟩ := hscale_annulus v₀ hv₀_ne
        refine ⟨c • v₀, fun i hi => ?_, hc1, hc2⟩
        rw [Matrix.mulVec_smul, Pi.smul_apply, hv₀_W i hi, smul_zero]
      have hK_compact : IsCompact K := annulus_isCompact hπ0 A E w S
      -- Maximize continuous `v ↦ β 0 v / α v` on compact nonempty `K`!
      have hratio_cont : ContinuousOn (fun v => β 0 v / α v) K :=
        (continuous_normAt π E _).continuousOn.div (continuous_normAt π A w).continuousOn
          fun v hv => (lt_of_lt_of_le hπ0 hv.2.1).ne'
      obtain ⟨v_max, hv_max_K, hv_max⟩ := hK_compact.exists_isMaxOn hK_ne hratio_cont
      set μ₀ : ℝ := β 0 v_max / α v_max
      have hμ₀_pos : 0 < μ₀ := by
        have hα_pos : 0 < α v_max := lt_of_lt_of_le hπ0 hv_max_K.2.1
        have hv_ne : v_max ≠ 0 := (normAt_eq_zero_iff hπ0 A w v_max).not.mp hα_pos.ne'
        have hβ_pos : 0 < β 0 v_max := lt_of_le_of_ne (normAt_nonneg _ _ _ _)
          (Ne.symm ((normAt_eq_zero_iff hπ0 E _ v_max).not.mpr hv_ne))
        exact div_pos hβ_pos hα_pos
      -- Global bound `β 0 v ≤ μ₀ * α v` for ALL `v ∈ W S`!
      have hglobal : ∀ v ∈ W S, β 0 v ≤ μ₀ * α v := by
        intro v hvW
        by_cases hv0 : v = 0
        · subst hv0
          have h0 : (fun _ : Fin a => (0 : ℝ)) = 0 := rfl
          simp [α, β, normAt, h0]
        · obtain ⟨c, hc0, hc1, hc2⟩ := hscale_annulus v hv0
          have hcvK : c • v ∈ K := ⟨fun i hi => by
            rw [Matrix.mulVec_smul, Pi.smul_apply, hvW i hi, smul_zero], hc1, hc2⟩
          have hmax := hv_max hcvK
          change β 0 (c • v) / α (c • v) ≤ μ₀ at hmax
          dsimp only [α, β] at hmax
          rw [normAt_smul, normAt_smul, mul_div_mul_left _ _ (norm_pos_iff.mpr hc0).ne'] at hmax
          have hα_pos : 0 < α v := lt_of_le_of_ne (normAt_nonneg _ _ _ _)
            (Ne.symm ((normAt_eq_zero_iff hπ0 A w v).not.mpr hv0))
          exact (div_le_iff₀ hα_pos).mp hmax
      -- Among `i ∈ S` that achieve `β 0 v` for SOME `v ∈ K` with `β 0 v = μ₀ * α v`, maximize `s i`!
      let Good : Finset (Fin a) := S.filter fun i =>
        ∃ v ∈ K, β 0 v = μ₀ * α v ∧ ‖((↑E⁻¹ : M).mulVec v) i‖ * ‖π‖ ^ (y i) = β 0 v
      have hGood_ne : Good.Nonempty := by
        have hβ_eq : β 0 v_max = μ₀ * α v_max := by
          dsimp [μ₀]
          exact (div_mul_cancel₀ _ (lt_of_lt_of_le hπ0 hv_max_K.2.1).ne').symm
        obtain ⟨i_m, hi_mS, hi_max⟩ := Finset.exists_max_image S
          (fun i => ‖((↑E⁻¹ : M).mulVec v_max) i‖ * ‖π‖ ^ (y i)) hSne
        have hval_eq : ‖((↑E⁻¹ : M).mulVec v_max) i_m‖ * ‖π‖ ^ (y i_m) = β 0 v_max := by
          refine le_antisymm ?_ ?_
          · have hle := le_normAt π E (fun i => y i - 0 * s i) v_max i_m
            simpa [β] using hle
          · rw [normAt_le_iff π E _ v_max (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hπ0.le _))]
            intro i
            simp only [zero_mul, sub_zero]
            by_cases hiS : i ∈ S
            · exact hi_max i hiS
            · rw [hv_max_K.1 i hiS, norm_zero, zero_mul]
              exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hπ0.le _)
        exact ⟨i_m, Finset.mem_filter.mpr ⟨hi_mS, v_max, hv_max_K, hβ_eq, hval_eq⟩⟩
      obtain ⟨i₀, hi₀_G, hi₀_max⟩ := Finset.exists_max_image Good s hGood_ne
      have hi₀_S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_G).1
      obtain ⟨e₁, he₁_K, he₁_eq, he₁_i₀⟩ := (Finset.mem_filter.mp hi₀_G).2
      have he₁_α_pos : 0 < α e₁ := lt_of_lt_of_le hπ0 he₁_K.2.1
      have he₁_ne : e₁ ≠ 0 := (normAt_eq_zero_iff hπ0 A w e₁).not.mp he₁_α_pos.ne'
      have he₁_β_pos : 0 < β 0 e₁ := by rw [he₁_eq]; exact mul_pos hμ₀_pos he₁_α_pos
      have hc₀_ne : ((↑E⁻¹ : M).mulVec e₁) i₀ ≠ 0 := by
        intro h0; rw [h0, norm_zero, zero_mul] at he₁_i₀; linarith
      -- Find `h₁ > 0` so that for all `0 ≤ h ≤ h₁`, `β h e₁ = β 0 e₁ * ‖π‖^(-h * s i₀)`!
      let q_inv : ℝ := ‖π‖⁻¹
      have hq_inv_pos : 0 < q_inv := inv_pos.mpr hπ0
      have hlog_qinv : 0 < Real.log q_inv := Real.log_pos hq
      have hex_h₁ : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ h₁ →
          ∀ i ∈ S, ‖((↑E⁻¹ : M).mulVec e₁) i‖ * ‖π‖ ^ (y i - h * s i) ≤
            β 0 e₁ * ‖π‖ ^ (-h * s i₀) := by
        have hstep : ∀ i ∈ S, ∃ hi : ℝ, 0 < hi ∧ ∀ h : ℝ, 0 ≤ h → h ≤ hi →
            ‖((↑E⁻¹ : M).mulVec e₁) i‖ * ‖π‖ ^ (y i - h * s i) ≤ β 0 e₁ * ‖π‖ ^ (-h * s i₀) := by
          intro i hiS
          have hle0 : ‖((↑E⁻¹ : M).mulVec e₁) i‖ * ‖π‖ ^ (y i) ≤ β 0 e₁ := by
            have := le_normAt π E (fun j => y j - 0 * s j) e₁ i; simpa [β] using this
          rcases hle0.eq_or_lt with heq_i | hlt_i
          · have hi_G : i ∈ Good := Finset.mem_filter.mpr ⟨hiS, e₁, he₁_K, he₁_eq, heq_i⟩
            have hs_le : s i ≤ s i₀ := hi₀_max i hi_G
            refine ⟨1, zero_lt_one, fun h hh0 _ => ?_⟩
            rw [sub_eq_add_neg, Real.rpow_add hπ0, ← mul_assoc, heq_i]
            refine mul_le_mul_of_nonneg_left ?_ he₁_β_pos.le
            have hexp : -(h * s i₀) ≤ -(h * s i) := by nlinarith
            have hpow := Real.rpow_le_rpow_of_exponent_ge hπ0 hπ1.le hexp
            simpa [neg_mul] using hpow
          · by_cases h0 : ((↑E⁻¹ : M).mulVec e₁) i = 0
            · refine ⟨1, zero_lt_one, fun h _ _ => ?_⟩
              rw [h0, norm_zero, zero_mul]; exact mul_nonneg he₁_β_pos.le (Real.rpow_nonneg hπ0.le _)
            · set t_i : ℝ := (‖((↑E⁻¹ : M).mulVec e₁) i‖ * ‖π‖ ^ (y i)) / β 0 e₁
              have ht_pos : 0 < t_i := div_pos (mul_pos (norm_pos_iff.mpr h0) (Real.rpow_pos_of_pos hπ0 _)) he₁_β_pos
              have ht_lt1 : t_i < 1 := (div_lt_one he₁_β_pos).mpr hlt_i
              have hlog_pos : 0 < Real.log (t_i⁻¹) := Real.log_pos ((one_lt_inv₀ ht_pos).mpr ht_lt1)
              let hi : ℝ := Real.log (t_i⁻¹) / (Real.log q_inv * (|s i - s i₀| + 1))
              have hhi_pos : 0 < hi := div_pos hlog_pos (mul_pos hlog_qinv (by positivity))
              refine ⟨hi, hhi_pos, fun h hh0 hhi => ?_⟩
              rw [sub_eq_add_neg, Real.rpow_add hπ0, ← mul_assoc]
              have hmul_ti : ‖((↑E⁻¹ : M).mulVec e₁) i‖ * ‖π‖ ^ (y i) = t_i * β 0 e₁ :=
                (div_mul_cancel₀ _ he₁_β_pos.ne').symm
              rw [hmul_ti, mul_right_comm, mul_comm (β 0 e₁)]
              refine mul_le_mul_of_nonneg_right ?_ he₁_β_pos.le
              rw [show ‖π‖ ^ (-(h * s i)) = q_inv ^ (h * s i) from by
                dsimp [q_inv]; rw [Real.inv_rpow hπ0.le, ← Real.rpow_neg hπ0.le],
                show ‖π‖ ^ (-h * s i₀) = q_inv ^ (h * s i₀) from by
                dsimp [q_inv]; rw [Real.inv_rpow hπ0.le, ← Real.rpow_neg hπ0.le, neg_mul]]
              have hdiv_le : q_inv ^ (h * s i) / q_inv ^ (h * s i₀) ≤ t_i⁻¹ := by
                rw [← Real.rpow_sub hq_inv_pos, ← mul_sub, Real.rpow_def_of_pos hq_inv_pos,
                  ← Real.le_log_iff_exp_le (inv_pos.mpr ht_pos)]
                calc Real.log q_inv * (h * (s i - s i₀))
                    ≤ Real.log q_inv * (h * (|s i - s i₀| + 1)) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                        ((le_abs_self _).trans (by linarith)) hh0) hlog_qinv.le
                  _ = h * (Real.log q_inv * (|s i - s i₀| + 1)) := by ring
                  _ ≤ hi * (Real.log q_inv * (|s i - s i₀| + 1)) :=
                      mul_le_mul_of_nonneg_right hhi (mul_nonneg hlog_qinv.le (by positivity))
                  _ = Real.log (t_i⁻¹) := div_mul_cancel₀ _ (mul_pos hlog_qinv (by positivity)).ne'
              have hmul_le := mul_le_mul_of_nonneg_left hdiv_le ht_pos.le
              rw [mul_inv_cancel₀ ht_pos.ne', ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hq_inv_pos _),
                one_mul] at hmul_le
              exact hmul_le
        choose hi hhi_pos hhi_le using hstep
        obtain ⟨i_min, hi_minS, hi_min⟩ := Finset.exists_min_image S (fun i => if h : i ∈ S then hi i h else 1) hSne
        refine ⟨hi i_min hi_minS, hhi_pos i_min hi_minS, fun h hh0 hhle i hiS => ?_⟩
        have hle_i : hi i_min hi_minS ≤ hi i hiS := by
          have := hi_min i hiS
          simpa [hi_minS, hiS] using this
        exact hhi_le i hiS h hh0 (hhle.trans hle_i)
      obtain ⟨h₁, hh₁_pos, hh₁_le⟩ := hex_h₁
      -- Exact formula for `β h e₁` when `0 ≤ h ≤ h₁`!
      have hβ_e1 : ∀ h : ℝ, 0 ≤ h → h ≤ h₁ → β h e₁ = β 0 e₁ * ‖π‖ ^ (-h * s i₀) := by
        intro h hh0 hh1
        refine le_antisymm ?_ ?_
        · rw [normAt_le_iff π E _ e₁ (mul_nonneg he₁_β_pos.le (Real.rpow_nonneg hπ0.le _))]
          intro i
          by_cases hiS : i ∈ S
          · exact hh₁_le h hh0 hh1 i hiS
          · rw [he₁_K.1 i hiS, norm_zero, zero_mul]
            exact mul_nonneg he₁_β_pos.le (Real.rpow_nonneg hπ0.le _)
        · have hle := le_normAt π E (fun i => y i - h * s i) e₁ i₀
          rw [sub_eq_add_neg, Real.rpow_add hπ0, ← mul_assoc, he₁_i₀, ← neg_mul] at hle
          exact hle
      -- Apply IH to `S' := S.erase i₀`!
      let S' : Finset (Fin a) := S.erase i₀
      have hS'_card : S'.card = m := by rw [Finset.card_erase_of_mem hi₀_S, hS]; omega
      obtain ⟨h'₀, b', p', hh'₀_pos, hp'_mem, hp'_inj, hb'_W, hb'_span, hb'_α, hb'_β⟩ := ih S' hS'_card
      -- Combine `e₁` (index `0`) with `b'` (indices `Fin.succ k`)!
      let h₀ : ℝ := min h₁ h'₀
      have hh₀_pos : 0 < h₀ := lt_min hh₁_pos hh'₀_pos
      let b : Fin (m + 1) → (Fin a → F) := Fin.cons e₁ b'
      let p : Fin (m + 1) → Fin a := Fin.cons i₀ p'
      -- Orthogonality of `F • e₁ ⊕ W S'` for BOTH `β h` (`0 ≤ h ≤ h₁`) AND `α`!
      have horth_β : ∀ h : ℝ, 0 ≤ h → h ≤ h₁ → ∀ (c : F) (v : Fin a → F), v ∈ W S' →
          β h (c • e₁ + v) = max (‖c‖ * (β 0 e₁ * ‖π‖ ^ (-h * s i₀))) (β h v) := by
        intro h hh0 hh1 c v hv
        have hce1 : β h (c • e₁) = ‖c‖ * (β 0 e₁ * ‖π‖ ^ (-h * s i₀)) := by
          rw [show β h (c • e₁) = ‖c‖ * β h e₁ from normAt_smul _ _ _ _ _, hβ_e1 h hh0 hh1]
        have hge1 : β h (c • e₁) ≤ β h (c • e₁ + v) := by
          have hv0 : ((↑E⁻¹ : M).mulVec v) i₀ = 0 := hv i₀ (Finset.notMem_erase i₀ S)
          have hle := le_normAt π E (fun i => y i - h * s i) (c • e₁ + v) i₀
          rw [Matrix.mulVec_add, Pi.add_apply, hv0, add_zero, Matrix.mulVec_smul, Pi.smul_apply,
            smul_eq_mul, norm_mul, sub_eq_add_neg, Real.rpow_add hπ0] at hle
          rw [hce1]
          calc ‖c‖ * (β 0 e₁ * ‖π‖ ^ (-h * s i₀))
              = ‖c‖ * ‖((↑E⁻¹ : M).mulVec e₁) i₀‖ * (‖π‖ ^ y i₀ * ‖π‖ ^ (-(h * s i₀))) := by
                  rw [← he₁_i₀, neg_mul]; ring
            _ ≤ β h (c • e₁ + v) := hle
        have hge2 : β h v ≤ β h (c • e₁ + v) := by
          have hsplit : v = (c • e₁ + v) + (-(c • e₁)) := by abel
          calc β h v = β h ((c • e₁ + v) + (-(c • e₁))) := by rw [← hsplit]
            _ ≤ max (β h (c • e₁ + v)) (β h (-(c • e₁))) := normAt_add_le_max _ _ _ _ _
            _ = max (β h (c • e₁ + v)) (β h (c • e₁)) := by
                rw [show β h (-(c • e₁)) = β h (c • e₁) from normAt_neg _ _ _ _]
            _ = β h (c • e₁ + v) := max_eq_left hge1
        rw [← hce1]
        exact le_antisymm (normAt_add_le_max _ _ _ _ _) (max_le hge1 hge2)
      have horth_α : ∀ (c : F) (v : Fin a → F), v ∈ W S' →
          α (c • e₁ + v) = max (‖c‖ * α e₁) (α v) := by
        intro c v hv
        have hce1 : α (c • e₁) = ‖c‖ * α e₁ := normAt_smul π A w c e₁
        have hge1 : α (c • e₁) ≤ α (c • e₁ + v) := by
          by_contra hlt; push Not at hlt
          have hvW : c • e₁ + v ∈ W S := fun i hi => by
            rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply,
              he₁_K.1 i hi, smul_zero, zero_add]
            exact hv i (fun hmem => hi (Finset.mem_of_mem_erase hmem))
          have hβ_ge : β 0 (c • e₁) ≤ β 0 (c • e₁ + v) := by
            have h0 := horth_β 0 le_rfl hh₁_pos.le c v hv
            rw [show β 0 (c • e₁) = ‖c‖ * β 0 e₁ from normAt_smul _ _ _ _ _]
            rw [neg_zero, zero_mul, Real.rpow_zero, mul_one] at h0
            rw [h0]; exact le_max_left _ _
          have hcontra : μ₀ * α (c • e₁ + v) < β 0 (c • e₁ + v) := by
            calc μ₀ * α (c • e₁ + v) < μ₀ * α (c • e₁) := mul_lt_mul_of_pos_left hlt hμ₀_pos
              _ = ‖c‖ * (μ₀ * α e₁) := by rw [hce1]; ring
              _ = ‖c‖ * β 0 e₁ := by rw [he₁_eq]
              _ = β 0 (c • e₁) := (normAt_smul π E _ c e₁).symm
              _ ≤ β 0 (c • e₁ + v) := hβ_ge
          exact (hglobal (c • e₁ + v) hvW).not_gt hcontra
        have hge2 : α v ≤ α (c • e₁ + v) := by
          have hsplit : v = (c • e₁ + v) + (-(c • e₁)) := by abel
          calc α v = α ((c • e₁ + v) + (-(c • e₁))) := by rw [← hsplit]
            _ ≤ max (α (c • e₁ + v)) (α (-(c • e₁))) := normAt_add_le_max _ _ _ _ _
            _ = max (α (c • e₁ + v)) (α (c • e₁)) := by
                rw [show α (-(c • e₁)) = α (c • e₁) from normAt_neg _ _ _ _]
            _ = α (c • e₁ + v) := max_eq_left hge1
        rw [← hce1]
        exact le_antisymm (normAt_add_le_max _ _ _ _ _) (max_le hge1 hge2)
      -- Helper: any linear combination of `b'` lies in `W S'`!
      have hcomb_W' : ∀ c' : Fin m → F, (∑ k : Fin m, c' k • b' k) ∈ W S' := by
        intro c' i hi
        change ((Matrix.mulVecLin (↑E⁻¹ : M)) (∑ k : Fin m, c' k • b' k)) i = 0
        rw [map_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun k _ => by
          change ((↑E⁻¹ : M).mulVec (c' k • b' k)) i = 0
          rw [Matrix.mulVec_smul, Pi.smul_apply, (hb'_W k).1 i hi, smul_zero]
      -- Helper: `‖Fin.cons x f‖ = max |x| ‖f‖` for nonnegative entries!
      have hnorm_cons : ∀ (x : ℝ) (f : Fin m → ℝ), 0 ≤ x → (∀ k, 0 ≤ f k) →
          ‖(Fin.cons x f : Fin (m + 1) → ℝ)‖ = max x ‖f‖ := by
        intro x f hx hf
        let g : Fin (m + 1) → ℝ := Fin.cons x f
        change ‖g‖ = max x ‖f‖
        refine le_antisymm ?_ ?_
        · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left hx)]
          intro k
          refine Fin.cases ?_ (fun k' => ?_) k
          · change ‖(Fin.cons x f : Fin (m + 1) → ℝ) 0‖ ≤ max x ‖f‖
            rw [Fin.cons_zero, Real.norm_of_nonneg hx]; exact le_max_left _ _
          · change ‖(Fin.cons x f : Fin (m + 1) → ℝ) k'.succ‖ ≤ max x ‖f‖
            rw [Fin.cons_succ]
            exact (norm_le_pi_norm f k').trans (le_max_right _ _)
        · refine max_le ?_ ?_
          · have h := norm_le_pi_norm g 0
            change ‖(Fin.cons x f : Fin (m + 1) → ℝ) 0‖ ≤ ‖g‖ at h
            rwa [Fin.cons_zero, Real.norm_of_nonneg hx] at h
          · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
            intro k'
            have h := norm_le_pi_norm g k'.succ
            change ‖(Fin.cons x f : Fin (m + 1) → ℝ) k'.succ‖ ≤ ‖g‖ at h
            rwa [Fin.cons_succ] at h
      refine ⟨h₀, b, p, hh₀_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k; refine Fin.cases hi₀_S (fun k' => Finset.mem_of_mem_erase (hp'_mem k')) k
      · intro k₁ k₂
        refine Fin.cases ?_ (fun k₁' => ?_) k₁ <;> refine Fin.cases ?_ (fun k₂' => ?_) k₂
        · intro _; rfl
        · intro heq
          change i₀ = p' k₂' at heq
          have hm : p' k₂' ∈ S.erase i₀ := hp'_mem k₂'
          rw [← heq] at hm
          exact absurd hm (Finset.notMem_erase i₀ S)
        · intro heq
          change p' k₁' = i₀ at heq
          have hm : p' k₁' ∈ S.erase i₀ := hp'_mem k₁'
          rw [heq] at hm
          exact absurd hm (Finset.notMem_erase i₀ S)
        · intro heq
          change p' k₁' = p' k₂' at heq
          exact congrArg Fin.succ (hp'_inj heq)
      · intro k
        refine Fin.cases ⟨he₁_K.1, he₁_ne⟩ (fun k' => ⟨fun i hi => (hb'_W k').1 i
          (fun hmem => hi (Finset.mem_of_mem_erase hmem)), (hb'_W k').2⟩) k
      · intro v hvW
        let c₀ : F := ((↑E⁻¹ : M).mulVec v) i₀ / ((↑E⁻¹ : M).mulVec e₁) i₀
        let v' : Fin a → F := v - c₀ • e₁
        have hv'_W : v' ∈ W S' := fun i hi => by
          rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          by_cases hii₀ : i = i₀
          · subst hii₀; dsimp [c₀]; rw [div_mul_cancel₀ _ hc₀_ne, sub_self]
          · have hiS : i ∉ S := fun hm => hi (Finset.mem_erase.mpr ⟨hii₀, hm⟩)
            rw [hvW i hiS, he₁_K.1 i hiS, mul_zero, sub_self]
        obtain ⟨c', hc'⟩ := hb'_span v' hv'_W
        refine ⟨Fin.cons c₀ c', ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [b, Fin.cons_zero, Fin.cons_succ]
        rw [← hc']
        dsimp [v']; abel
      · intro c
        rw [Fin.sum_univ_succ]
        simp only [b, Fin.cons_zero, Fin.cons_succ]
        rw [horth_α (c 0) _ (hcomb_W' (fun k => c k.succ)), hb'_α (fun k => c k.succ)]
        have heq : (fun k : Fin (m + 1) => ‖c k‖ * α (b k)) =
            Fin.cons (‖c 0‖ * α e₁) (fun k : Fin m => ‖c k.succ‖ * α (b' k)) := by
          funext k; refine Fin.cases rfl (fun _ => rfl) k
        rw [heq, hnorm_cons _ _ (mul_nonneg (norm_nonneg _) (normAt_nonneg _ _ _ _))
          (fun _ => mul_nonneg (norm_nonneg _) (normAt_nonneg _ _ _ _))]
      · intro h hh0 hhle c
        rw [Fin.sum_univ_succ]
        simp only [b, Fin.cons_zero, Fin.cons_succ]
        rw [horth_β h hh0 (hhle.trans (min_le_left _ _)) (c 0) _ (hcomb_W' (fun k => c k.succ)),
          hb'_β h hh0 (hhle.trans (min_le_right _ _)) (fun k => c k.succ)]
        have heq : (fun k : Fin (m + 1) => ‖c k‖ * β 0 (b k) * ‖π‖ ^ (-h * s (p k))) =
            Fin.cons (‖c 0‖ * (β 0 e₁ * ‖π‖ ^ (-h * s i₀)))
              (fun k : Fin m => ‖c k.succ‖ * β 0 (b' k) * ‖π‖ ^ (-h * s (p' k))) := by
          funext k; refine Fin.cases (by simp [b, p, mul_assoc]) (fun _ => rfl) k
        rw [heq, hnorm_cons _ _ (mul_nonneg (norm_nonneg _) (mul_nonneg (normAt_nonneg _ _ _ _)
          (Real.rpow_nonneg hπ0.le _))) (fun _ => mul_nonneg (mul_nonneg (norm_nonneg _)
          (normAt_nonneg _ _ _ _)) (Real.rpow_nonneg hπ0.le _))]
  -- Apply `hind` to `S = Finset.univ`!
  obtain ⟨h₀, b, p, hh₀_pos, _, hp_inj, hb_W, hb_span, hb_α, hb_β⟩ := hind a Finset.univ (by simp)
  let perm : Equiv.Perm (Fin a) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp_inj)
  -- Build basis matrix `D : Mˣ` with columns `b k`!
  let Dmat : M := fun i k => b k i
  have hD_mulVec : ∀ c : Fin a → F, Dmat.mulVec c = ∑ k : Fin a, c k • b k := fun c => by
    funext i
    simp only [Matrix.mulVec, dotProduct, Dmat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hD_inj : Function.Injective Dmat.mulVec := by
    intro c₁ c₂ heq
    have hdiff : Dmat.mulVec (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    rw [hD_mulVec] at hdiff
    have h0 : α (∑ k : Fin a, (c₁ - c₂) k • b k) = 0 := by rw [hdiff]; exact (normAt_eq_zero_iff hπ0 A w 0).mpr rfl
    rw [hb_α] at h0
    funext k
    have hk := norm_le_pi_norm (fun j : Fin a => ‖(c₁ - c₂) j‖ * α (b j)) k
    rw [h0, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (normAt_nonneg _ _ _ _))] at hk
    have hα_pos : 0 < α (b k) := lt_of_le_of_ne (normAt_nonneg _ _ _ _)
      (Ne.symm ((normAt_eq_zero_iff hπ0 A w (b k)).not.mpr (hb_W k).2))
    have hn0 : ‖(c₁ - c₂) k‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_left hk hα_pos) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  have hD_surj : Function.Surjective Dmat.mulVec := fun v => by
    obtain ⟨c, hc⟩ := hb_span v (fun i hi => absurd (Finset.mem_univ i) hi)
    exact ⟨c, by rw [hD_mulVec, ← hc]⟩
  have hD_unit : IsUnit Dmat := by
    let eLin : (Fin a → F) ≃ₗ[F] (Fin a → F) :=
      LinearEquiv.ofBijective (Matrix.mulVecLin Dmat) ⟨hD_inj, hD_surj⟩
    let Dinv : M := LinearMap.toMatrix' eLin.symm.toLinearMap
    refine ⟨⟨Dmat, Dinv, ?_, ?_⟩, rfl⟩
    · apply Matrix.toLin'.injective
      apply LinearMap.ext; intro v
      have h := eLin.apply_symm_apply v
      change (Matrix.toLin' (Dmat * Dinv)) v = (Matrix.toLin' 1) v
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply]
      dsimp only [Dinv]
      rw [Matrix.toLin'_toMatrix']
      exact h
    · apply Matrix.toLin'.injective
      apply LinearMap.ext; intro v
      have h := eLin.symm_apply_apply v
      change (Matrix.toLin' (Dinv * Dmat)) v = (Matrix.toLin' 1) v
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply]
      dsimp only [Dinv]
      rw [Matrix.toLin'_toMatrix']
      exact h
  let D : Mˣ := hD_unit.unit
  have hD_val : (D : M) = Dmat := hD_unit.unit_spec
  let uA : Fin a → ℝ := fun k => Real.log (α (b k)) / Real.log ‖π‖
  let uE : Fin a → ℝ := fun k => Real.log (β 0 (b k)) / Real.log ‖π‖
  have huA_pow : ∀ k, ‖π‖ ^ (uA k) = α (b k) := fun k => by
    have hα_pos : 0 < α (b k) := lt_of_le_of_ne (normAt_nonneg _ _ _ _)
      (Ne.symm ((normAt_eq_zero_iff hπ0 A w (b k)).not.mpr (hb_W k).2))
    rw [Real.rpow_def_of_pos hπ0]; dsimp [uA]
    rw [mul_div_cancel₀ _ hlog_neg.ne, Real.exp_log hα_pos]
  have huE_pow : ∀ k, ‖π‖ ^ (uE k) = β 0 (b k) := fun k => by
    have hβ_pos : 0 < β 0 (b k) := lt_of_le_of_ne (normAt_nonneg _ _ _ _)
      (Ne.symm ((normAt_eq_zero_iff hπ0 E _ (b k)).not.mpr (hb_W k).2))
    rw [Real.rpow_def_of_pos hπ0]; dsimp [uE]
    rw [mul_div_cancel₀ _ hlog_neg.ne, Real.exp_log hβ_pos]
  refine ⟨h₀, D, perm, uA, uE, hh₀_pos, ?_, ?_⟩
  · intro v
    let c : Fin a → F := (↑D⁻¹ : M).mulVec v
    have hv : v = ∑ k : Fin a, c k • b k := by
      rw [← hD_mulVec, ← hD_val]; dsimp [c]
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    change α v = normAt π D uA v
    conv_lhs => rw [hv]
    rw [hb_α]
    unfold normAt
    congr 1; funext k; rw [huA_pow k]
  · intro h hh0 hhle v
    let c : Fin a → F := (↑D⁻¹ : M).mulVec v
    have hv : v = ∑ k : Fin a, c k • b k := by
      rw [← hD_mulVec, ← hD_val]; dsimp [c]
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    change β h v = normAt π D (fun i => uE i - h * s (perm i)) v
    conv_lhs => rw [hv]
    rw [hb_β h hh0 hhle]
    unfold normAt
    congr 1; funext k
    dsimp only
    rw [sub_eq_add_neg, Real.rpow_add hπ0, huE_pow k, ← neg_mul, mul_assoc]
    rfl

end GoldmanIwahori

end HcMatFourier
