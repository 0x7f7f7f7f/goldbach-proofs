import Conjectures.EdgePublic.HcConeGapsAndExactDistantCosetCancellation
import Conjectures.EdgePublic.HcLargeDirectionsAndGlobalZeroAverage
import Conjectures.EdgePublic.HcLieAffineImagesAndGapVanishing
import Conjectures.EdgePublic.HcMatrixFourierIntegrabilityAndFiniteRank.P4TemplatesAndSupport

open scoped BigOperators Pointwise ENNReal
open MeasureTheory

namespace HcMatFourier

/-! ### Universal `σ` and `ε` depending ONLY on `a` -/

noncomputable def universalSigma (a : ℕ) : ℝ :=
  (a : ℝ) ^ 3 * (2 * (a : ℝ) + 1) ^ a

noncomputable def universalEps (a : ℕ) : ℝ :=
  1 / (2 * ((a * (a - 1) : ℕ) : ℝ) * (1 + universalSigma a))

lemma universal_eps_sigma_spec {a : ℕ} (ha : 1 < a) :
    0 < universalEps a ∧ 0 ≤ universalSigma a ∧
    (1 + universalSigma a) * universalEps a < 1 / ((a * (a - 1) : ℕ) : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < ((a * (a - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hσ_nn : 0 ≤ universalSigma a := by unfold universalSigma; positivity
  have h1σ : 0 < 1 + universalSigma a := by linarith
  have hε_pos : 0 < universalEps a := by unfold universalEps; positivity
  refine ⟨hε_pos, hσ_nn, ?_⟩
  unfold universalEps
  have heq : (1 + universalSigma a) * (1 / (2 * ((a * (a - 1) : ℕ) : ℝ) * (1 + universalSigma a))) =
      1 / (2 * ((a * (a - 1) : ℕ) : ℝ)) := by
    field_simp [hd_pos.ne', h1σ.ne']
  rw [heq]
  exact one_div_lt_one_div_of_lt hd_pos (by linarith)

section UnipSubgroup

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

omit [IsUltrametricDist F] in
/-- Every strictly `w`-upper-triangular matrix has `a`-th power `0`. -/
lemma strict_upper_pow_eq_zero {a : ℕ} (w : Fin a → ℤ) (N : Matrix (Fin a) (Fin a) F)
    (hN : ∀ i j : Fin a, w i ≤ w j → N i j = 0) : N ^ a = 0 := by
  classical
  let S : Fin a → Finset (Fin a) := fun i => Finset.univ.filter fun t => w t < w i
  have hcount : ∀ (k : ℕ) (i j : Fin a), (N ^ k) i j ≠ 0 → k ≤ (S i).card := by
    intro k
    induction k with
    | zero => intro _ _ _; exact Nat.zero_le _
    | succ k ih =>
      intro i j h
      rw [pow_succ', Matrix.mul_apply] at h
      obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hti : w t < w i := lt_of_not_ge fun hle => left_ne_zero_of_mul ht (hN i t hle)
      have hsub : S t ⊂ S i := by
        refine Finset.ssubset_iff_of_subset (fun u hu => ?_) |>.mpr ⟨t, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans hti⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩
        · intro ht'; exact lt_irrefl _ (Finset.mem_filter.mp ht').2
      exact Nat.succ_le_of_lt ((ih t j (right_ne_zero_of_mul ht)).trans_lt (Finset.card_lt_card hsub))
  ext i j
  by_contra hne
  have hle := hcount a i j hne
  have hss : S i ⊂ Finset.univ := by
    refine Finset.ssubset_univ_iff.mpr fun huniv => ?_
    have hi : i ∈ S i := huniv.symm ▸ Finset.mem_univ i
    exact lt_irrefl _ (Finset.mem_filter.mp hi).2
  have hlt : (S i).card < a := by simpa using Finset.card_lt_card hss
  omega

omit [IsUltrametricDist F] in
/-- Product of two strictly `w`-upper-triangular matrices is strictly `w`-upper-triangular. -/
lemma strict_upper_mul {a : ℕ} (w : Fin a → ℤ) (A B : Matrix (Fin a) (Fin a) F)
    (hA : ∀ i j, w i ≤ w j → A i j = 0) (hB : ∀ i j, w i ≤ w j → B i j = 0) :
    ∀ i j : Fin a, w i ≤ w j → (A * B) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : w i ≤ w k
  · rw [hA i k hik, zero_mul]
  · have hkj : w k ≤ w j := (not_le.mp hik).le.trans hij
    rw [hB k j hkj, mul_zero]

/-- Powers `k ≥ 1` of `-H16.inc w x` remain strictly `w`-upper-triangular and bounded by `r` when `‖x‖ ≤ r ≤ 1`. -/
lemma inc_pow_bounds {a : ℕ} (w : Fin a → ℤ) (x : H16.E F w) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : ‖x‖ ≤ r) :
    ∀ k : ℕ, 1 ≤ k →
      (∀ i j : Fin a, w i ≤ w j → ((-H16.inc w x) ^ k) i j = 0) ∧
      (∀ i j : Fin a, ‖((-H16.inc w x) ^ k) i j‖ ≤ r) := by
  have h1_zero : ∀ i j : Fin a, w i ≤ w j → (-H16.inc w x) i j = 0 := fun i j hij => by
    simp [H16.inc, not_lt.mpr hij]
  have h1_norm : ∀ i j : Fin a, ‖(-H16.inc w x) i j‖ ≤ r := fun i j => by
    rw [Matrix.neg_apply, norm_neg]
    by_cases hij : w i > w j
    · simp only [H16.inc, hij, ↓reduceDIte]
      exact (norm_le_pi_norm x ⟨(i, j), hij⟩).trans hx
    · simp only [H16.inc, hij, ↓reduceDIte, norm_zero]; exact hr0
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; rw [pow_one]; exact ⟨h1_zero, h1_norm⟩
    · obtain ⟨ihz, ihn⟩ := ih (by omega)
      rw [pow_succ]
      refine ⟨strict_upper_mul w _ _ ihz h1_zero, fun i j => ?_⟩
      rw [Matrix.mul_apply]
      refine ultrametric_norm_sum_le Finset.univ _ hr0 fun l _ => ?_
      rw [norm_mul]
      exact (mul_le_mul (ihn i l) ((h1_norm l j).trans hr1) (norm_nonneg _) hr0).trans (by rw [mul_one])

/-- Unit matrix `etaUnit w x : Mˣ` for `H16.eta w x = 1 + H16.inc w x`. -/
noncomputable def etaUnit {a : ℕ} (w : Fin a → ℤ) (x : H16.E F w) :
    (Matrix (Fin a) (Fin a) F)ˣ where
  val := H16.eta w x
  inv := ∑ k : Fin a, (-H16.inc w x) ^ k.val
  val_inv := by
    let N : Matrix (Fin a) (Fin a) F := -H16.inc w x
    have hNa : N ^ a = 0 := strict_upper_pow_eq_zero w N fun i j hij => by
      simp [N, H16.inc, not_lt.mpr hij]
    have heta : H16.eta w x = 1 - N := by unfold H16.eta; simp [N, sub_neg_eq_add]
    rw [heta, sub_mul, one_mul, Finset.mul_sum]
    have htele : ∀ m : ℕ, (∑ k ∈ Finset.range m, N ^ k) - (∑ k ∈ Finset.range m, N * N ^ k) = 1 - N ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← pow_succ']
        have : (∑ k ∈ Finset.range m, N ^ k) + N ^ m - ((∑ k ∈ Finset.range m, N * N ^ k) + N ^ (m + 1)) =
            ((∑ k ∈ Finset.range m, N ^ k) - ∑ k ∈ Finset.range m, N * N ^ k) + N ^ m - N ^ (m + 1) := by abel
        rw [this, ih]; abel
    have hfin : (∑ k : Fin a, N ^ k.val) = ∑ k ∈ Finset.range a, N ^ k := Fin.sum_univ_eq_sum_range (fun k => N ^ k) a
    have hfin2 : (∑ k : Fin a, N * N ^ k.val) = ∑ k ∈ Finset.range a, N * N ^ k := Fin.sum_univ_eq_sum_range (fun k => N * N ^ k) a
    rw [hfin, hfin2, htele a, hNa, sub_zero]
  inv_val := by
    let N : Matrix (Fin a) (Fin a) F := -H16.inc w x
    have hNa : N ^ a = 0 := strict_upper_pow_eq_zero w N fun i j hij => by
      simp [N, H16.inc, not_lt.mpr hij]
    have heta : H16.eta w x = 1 - N := by unfold H16.eta; simp [N, sub_neg_eq_add]
    rw [heta, mul_sub, mul_one, Finset.sum_mul]
    have htele : ∀ m : ℕ, (∑ k ∈ Finset.range m, N ^ k) - (∑ k ∈ Finset.range m, N ^ k * N) = 1 - N ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← pow_succ]
        have : (∑ k ∈ Finset.range m, N ^ k) + N ^ m - ((∑ k ∈ Finset.range m, N ^ k * N) + N ^ (m + 1)) =
            ((∑ k ∈ Finset.range m, N ^ k) - ∑ k ∈ Finset.range m, N ^ k * N) + N ^ m - N ^ (m + 1) := by abel
        rw [this, ih]; abel
    have hfin : (∑ k : Fin a, N ^ k.val) = ∑ k ∈ Finset.range a, N ^ k := Fin.sum_univ_eq_sum_range (fun k => N ^ k) a
    have hfin2 : (∑ k : Fin a, N ^ k.val * N) = ∑ k ∈ Finset.range a, N ^ k * N := Fin.sum_univ_eq_sum_range (fun k => N ^ k * N) a
    rw [hfin, hfin2, htele a, hNa, sub_zero]

omit [IsUltrametricDist F] in
lemma etaUnit_inv_eq {a : ℕ} (w : Fin a → ℤ) (x : H16.E F w) :
    (↑(etaUnit w x)⁻¹ : Matrix (Fin a) (Fin a) F) = (H16.eta w x)⁻¹ :=
  (Matrix.inv_eq_right_inv (Units.mul_inv (etaUnit w x))).symm

lemma unitO_etaUnit {a : ℕ} (w : Fin a → ℤ) (x : H16.E F w) (hx : ‖x‖ ≤ 1) :
    unitO (etaUnit w x) := by
  intro i j
  constructor
  · change ‖(1 : Matrix (Fin a) (Fin a) F) i j + H16.inc w x i j‖ ≤ 1
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    · by_cases hij : w i > w j
      · simp only [H16.inc, hij, ↓reduceDIte]; exact (norm_le_pi_norm x ⟨(i, j), hij⟩).trans hx
      · simp [H16.inc, hij]
  · change ‖(∑ k : Fin a, (-H16.inc w x) ^ k.val) i j‖ ≤ 1
    rw [Matrix.sum_apply]
    refine ultrametric_norm_sum_le Finset.univ _ zero_le_one fun k _ => ?_
    by_cases hk0 : k.val = 0
    · rw [hk0, pow_zero]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    · exact (inc_pow_bounds w x zero_le_one le_rfl hx k.val (by omega)).2 i j

omit [IsUltrametricDist F] in
lemma eta_mul_eq {a : ℕ} (w : Fin a → ℤ) (x y : H16.E F w) :
    H16.eta w x * H16.eta w y = H16.eta w (x + y + H16.pr w (H16.inc w x * H16.inc w y)) := by
  have hmul : H16.eta w x * H16.eta w y = 1 + (H16.inc w x + H16.inc w y + H16.inc w x * H16.inc w y) := by
    unfold H16.eta; noncomm_ring
  rw [hmul]
  ext i j
  change (1 : Matrix (Fin a) (Fin a) F) i j + (H16.inc w x i j + H16.inc w y i j + (H16.inc w x * H16.inc w y) i j) =
    (1 : Matrix (Fin a) (Fin a) F) i j + H16.inc w (x + y + H16.pr w (H16.inc w x * H16.inc w y)) i j
  congr 1
  by_cases hij : w i > w j
  · simp [H16.inc, H16.pr, hij]
  · have hprod0 : (H16.inc w x * H16.inc w y) i j = 0 :=
      strict_upper_mul w _ _ (fun p q hpq => by simp [H16.inc, not_lt.mpr hpq])
        (fun p q hpq => by simp [H16.inc, not_lt.mpr hpq]) i j (not_lt.mp hij)
    simp [H16.inc, hij, hprod0]

omit [IsUltrametricDist F] in
lemma eta_inv_eq_eta {a : ℕ} (ha0 : 0 < a) (w : Fin a → ℤ) (x : H16.E F w) :
    (↑(etaUnit w x)⁻¹ : Matrix (Fin a) (Fin a) F) =
      H16.eta w (H16.pr w (∑ k ∈ Finset.univ.filter (fun k : Fin a => 1 ≤ k.val), (-H16.inc w x) ^ k.val)) := by
  have hsplit : (∑ k : Fin a, (-H16.inc w x) ^ k.val) =
      1 + ∑ k ∈ Finset.univ.filter (fun k : Fin a => 1 ≤ k.val), (-H16.inc w x) ^ k.val := by
    have huniv : (Finset.univ : Finset (Fin a)) =
        insert ⟨0, ha0⟩ (Finset.univ.filter (fun k : Fin a => 1 ≤ k.val)) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
      omega
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert (by simp), pow_zero]
  change (∑ k : Fin a, (-H16.inc w x) ^ k.val) = _
  rw [hsplit]
  ext i j
  change (1 : Matrix (Fin a) (Fin a) F) i j +
      (∑ k ∈ Finset.univ.filter (fun k : Fin a => 1 ≤ k.val), (-H16.inc w x) ^ k.val) i j =
    (1 : Matrix (Fin a) (Fin a) F) i j + H16.inc w _ i j
  congr 1
  by_cases hij : w i > w j
  · simp [H16.inc, H16.pr, hij]
  · simp only [H16.inc, hij, ↓reduceDIte]
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k.val := (Finset.mem_filter.mp hk).2
    have hmul0 : ∀ m : ℕ, 1 ≤ m → ((-H16.inc w x) ^ m) i j = 0 := fun m hm => by
      have h1 : ∀ p q, w p ≤ w q → (-H16.inc w x) p q = 0 := fun p q hpq => by simp [H16.inc, not_lt.mpr hpq]
      induction m generalizing i j with
      | zero => omega
      | succ m ihm =>
        by_cases hm0 : m = 0
        · subst hm0; simpa using h1 i j (not_lt.mp hij)
        · rw [pow_succ]; exact strict_upper_mul w _ _ (fun p q hpq => ihm p q (not_lt.mpr hpq) (by omega)) h1 i j (not_lt.mp hij)
    exact hmul0 k.val hk1

/-- The compact unipotent subgroup `H_r = {etaUnit w x | ‖x‖ ≤ r} ≤ unitOSubgroup F a` for `0 < r ≤ 1`. -/
noncomputable def unipSubgroup {a : ℕ} (ha0 : 0 < a) (w : Fin a → ℤ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Subgroup (unitOSubgroup F a) where
  carrier := {k | ∃ x : H16.E F w, ‖x‖ ≤ r ∧ ((k : (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F) = H16.eta w x}
  one_mem' := ⟨0, by simp [hr0.le], by ext i j; simp [H16.eta, H16.inc]⟩
  mul_mem' := by
    rintro k₁ k₂ ⟨x₁, hx₁, hk₁⟩ ⟨x₂, hx₂, hk₂⟩
    refine ⟨x₁ + x₂ + H16.pr w (H16.inc w x₁ * H16.inc w x₂), ?_, ?_⟩
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx₁ hx₂)) ?_)
      rw [pi_norm_le_iff_of_nonneg hr0.le]
      rintro ⟨⟨i, j⟩, hij⟩
      change ‖(H16.inc w x₁ * H16.inc w x₂) i j‖ ≤ r
      rw [Matrix.mul_apply]
      refine ultrametric_norm_sum_le Finset.univ _ hr0.le fun l _ => ?_
      rw [norm_mul]
      have h1 : ‖H16.inc w x₁ i l‖ ≤ r := by
        by_cases h : w i > w l
        · simp only [H16.inc, h, ↓reduceDIte]; exact (norm_le_pi_norm x₁ ⟨(i, l), h⟩).trans hx₁
        · simp [H16.inc, h, hr0.le]
      have h2 : ‖H16.inc w x₂ l j‖ ≤ 1 := by
        by_cases h : w l > w j
        · simp only [H16.inc, h, ↓reduceDIte]; exact (norm_le_pi_norm x₂ ⟨(l, j), h⟩).trans (hx₂.trans hr1)
        · simp [H16.inc, h]
      exact (mul_le_mul h1 h2 (norm_nonneg _) hr0.le).trans (by rw [mul_one])
    · change ((k₁ : (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F) *
        ((k₂ : (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F) = _
      rw [hk₁, hk₂, eta_mul_eq]
  inv_mem' := by
    rintro k ⟨x, hx, hk⟩
    refine ⟨H16.pr w (∑ l ∈ Finset.univ.filter (fun l : Fin a => 1 ≤ l.val), (-H16.inc w x) ^ l.val), ?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg hr0.le]
      rintro ⟨⟨i, j⟩, hij⟩
      change ‖(∑ l ∈ Finset.univ.filter (fun l : Fin a => 1 ≤ l.val), (-H16.inc w x) ^ l.val) i j‖ ≤ r
      rw [Matrix.sum_apply]
      refine ultrametric_norm_sum_le _ _ hr0.le fun l hl =>
        (inc_pow_bounds w x hr0.le hr1 hx l.val (Finset.mem_filter.mp hl).2).2 i j
    · have hk_eq : (k : (Matrix (Fin a) (Fin a) F)ˣ) = etaUnit w x := by
        ext i j; exact congrFun (congrFun hk i) j
      change (↑((k : (Matrix (Fin a) (Fin a) F)ˣ)⁻¹) : Matrix (Fin a) (Fin a) F) = _
      rw [hk_eq]
      exact eta_inv_eq_eta ha0 w x

/-- Left-invariant probability measure on `unipSubgroup` pushing forward additive Haar measure on `B_r`! -/
lemma unipSubgroup_left_inv_prob [ProperSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {a : ℕ} (ha0 : 0 < a) (w : Fin a → ℤ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (μE : Measure (H16.E F w)) [μE.IsAddHaarMeasure] :
    let H := unipSubgroup (F := F) ha0 w hr0 hr1
    IsCompact (H : Set (unitOSubgroup F a)) ∧
    ∃ (νH : @Measure H (borel H)) (emb : H16.E F w → H),
      @IsProbabilityMeasure H (borel H) νH ∧
      (∀ (x : H16.E F w) (_hx : ‖x‖ ≤ r),
        (((emb x).val : (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F) = H16.eta w x) ∧
      ∀ (φ : unitOSubgroup F a → ℂ), Continuous φ →
        ∀ (g : unitOSubgroup F a),
          (∃ (c : ℝ), 0 < c ∧
            (@MeasureTheory.integral H ℂ _ _ (borel H) νH (fun h => φ (g * h.val))) =
              (c : ℂ) * ∫ x in {x : H16.E F w | ‖x‖ ≤ r}, φ (g * (emb x).val) ∂μE) ∧
          ∀ (x₀ : H16.E F w) (_hx₀ : ‖x₀‖ ≤ r),
            @MeasureTheory.integral H ℂ _ _ (borel H) νH (fun h => φ (g * h.val)) =
            @MeasureTheory.integral H ℂ _ _ (borel H) νH (fun h => φ (g * (emb x₀).val * h.val)) := by
  classical
  intro H
  let M := Matrix (Fin a) (Fin a) F
  let E := H16.E F w
  let Br : Set E := {x : E | ‖x‖ ≤ r}
  have hBr_eq : Br = Metric.closedBall (0 : E) r := by ext x; simp [Br]
  have hBr_comp : IsCompact Br := hBr_eq ▸ isCompact_closedBall (0 : E) r
  have hBr_open : IsOpen Br := by
    rw [hBr_eq]; exact IsUltrametricDist.isOpen_closedBall (0 : E) hr0.ne'
  have hBr_closed : IsClosed Br := hBr_comp.isClosed
  have hμBr_pos : 0 < μE Br := hBr_open.measure_pos μE ⟨0, by change ‖(0 : E)‖ ≤ r; rw [norm_zero]; exact hr0.le⟩
  have hμBr_ne_top : μE Br ≠ ⊤ := hBr_comp.measure_lt_top.ne
  have hetaM_cont : Continuous (etaUnit (F := F) w) := by
    rw [(Units.isEmbedding_embedProduct (M := M)).continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · change Continuous (fun x : E => H16.eta w x)
      refine continuous_pi fun i => continuous_pi fun j => continuous_const.add ?_
      by_cases hij : w i > w j
      · simp only [H16.inc, hij, ↓reduceDIte]; exact continuous_apply _
      · simp only [H16.inc, hij, ↓reduceDIte]; exact continuous_const
    · change Continuous (fun x : E => MulOpposite.op (∑ k : Fin a, (-H16.inc w x) ^ k.val))
      refine MulOpposite.continuous_op.comp ?_
      have hinc_cont : Continuous (fun x : E => -H16.inc w x) := by
        refine continuous_pi fun i => continuous_pi fun j => Continuous.neg ?_
        by_cases hij : w i > w j
        · simp only [H16.inc, hij, ↓reduceDIte]; exact continuous_apply _
        · simp only [H16.inc, hij, ↓reduceDIte]; exact continuous_const
      refine continuous_pi fun i => continuous_pi fun j => ?_
      have hsum : (fun x : E => (∑ k : Fin a, (-H16.inc w x) ^ k.val) i j) =
          fun x => ∑ k : Fin a, ((-H16.inc w x) ^ k.val) i j := funext fun x => Matrix.sum_apply _ _ _ _
      rw [hsum]
      exact continuous_sum_finset Finset.univ _ fun k _ =>
        let hpow : Continuous (fun x : E => (-H16.inc w x) ^ k.val) := hinc_cont.pow k.val
        (continuous_apply j).comp ((continuous_apply i).comp hpow)
  let emb : E → H := fun x =>
    if hx : ‖x‖ ≤ r then ⟨⟨etaUnit w x, unitO_etaUnit w x (hx.trans hr1)⟩, ⟨x, hx, rfl⟩⟩ else 1
  have hemb_val : ∀ (x : E) (hx : ‖x‖ ≤ r), (((emb x).val : Mˣ) : M) = H16.eta w x := fun x hx => by
    simp only [emb, hx, ↓reduceDIte]; rfl
  have hemb_cont : Continuous emb := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Br
    · have hcont_sub : Continuous (fun y : E => etaUnit w y) := hetaM_cont
      have heq_nhds : emb =ᶠ[nhds x] fun y =>
          if hy : ‖y‖ ≤ r then ⟨⟨etaUnit w y, unitO_etaUnit w y (hy.trans hr1)⟩, ⟨y, hy, rfl⟩⟩ else 1 :=
        Filter.Eventually.of_forall fun _ => rfl
      -- Continuity on open set `Br`: compose with `Subtype.val ∘ Subtype.val` (topological embedding)!
      have hemb_comp : ContinuousAt (fun y : E => ((emb y).val : Mˣ)) x := by
        refine (hetaM_cont.continuousAt (x := x)).congr ?_
        filter_upwards [hBr_open.mem_nhds hx] with y hy
        simp only [emb, show ‖y‖ ≤ r from hy, ↓reduceDIte]
      have h1 : ContinuousAt (fun y : E => (emb y).val) x :=
        Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr hemb_comp
      exact Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr h1
    · have hconst : emb =ᶠ[nhds x] fun _ => (1 : H) := by
        filter_upwards [hBr_closed.isOpen_compl.mem_nhds hx] with y hy
        have hnot : ¬‖y‖ ≤ r := hy
        simp only [emb, hnot, ↓reduceDIte]
      exact continuousAt_const.congr hconst.symm
  have hH_img : (H : Set (unitOSubgroup F a)) = (fun x : E => (emb x).val) '' Br := by
    ext k
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, hk⟩
      refine ⟨x, hx, ?_⟩
      ext i j; rw [hemb_val x hx, ← hk]
    · rintro ⟨x, hx, rfl⟩; exact (emb x).property
  have hH_comp : IsCompact (H : Set (unitOSubgroup F a)) := by
    rw [hH_img]
    exact hBr_comp.image (continuous_subtype_val.comp hemb_cont)
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let μ0 : Measure E := (μE Br)⁻¹ • μE.restrict Br
  let νH : Measure H := Measure.map emb μ0
  have hνH_prob : IsProbabilityMeasure νH := by
    refine ⟨?_⟩
    rw [Measure.map_apply hemb_cont.measurable MeasurableSet.univ, Set.preimage_univ]
    change ((μE Br)⁻¹ • μE.restrict Br) Set.univ = 1
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hμBr_pos.ne' hμBr_ne_top]
  refine ⟨hH_comp, νH, emb, hνH_prob, hemb_val, fun φ hφ g => ?_⟩
  have hc_pos : 0 < (μE Br).toReal⁻¹ := inv_pos.mpr (ENNReal.toReal_pos hμBr_pos.ne' hμBr_ne_top)
  have hφ_int : ∀ (k : unitOSubgroup F a),
      (∫ h : H, φ (k * h.val) ∂νH) = (((μE Br).toReal⁻¹ : ℝ) : ℂ) * ∫ x in Br, φ (k * (emb x).val) ∂μE := by
    intro k
    have hcont_h : Continuous (fun h : H => φ (k * h.val)) :=
      hφ.comp (continuous_const.mul continuous_subtype_val)
    rw [integral_map hemb_cont.measurable.aemeasurable hcont_h.aestronglyMeasurable]
    change (∫ x : E, φ (k * (emb x).val) ∂((μE Br)⁻¹ • μE.restrict Br)) = _
    rw [integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul]
  refine ⟨⟨(μE Br).toReal⁻¹, hc_pos, hφ_int g⟩, fun x₀ hx₀ => ?_⟩
  rw [hφ_int g, hφ_int (g * (emb x₀).val)]
  congr 1
  -- Left translation on `Br` via unitriangular linear equiv `L : E ≃L[F] E`!
  let Llin : E →ₗ[F] E :=
    { toFun := fun y => y + H16.pr w (H16.inc w x₀ * H16.inc w y)
      map_add' := fun y₁ y₂ => by
        ext ⟨⟨i, j⟩, hij⟩
        have hinc_add : H16.inc w (y₁ + y₂) = H16.inc w y₁ + H16.inc w y₂ := by
          ext p q; by_cases hpq : w p > w q
          · simp only [H16.inc, hpq, ↓reduceDIte, Matrix.add_apply]; rfl
          · simp only [H16.inc, hpq, ↓reduceDIte, Matrix.add_apply, add_zero]
        change (y₁ ⟨(i, j), hij⟩ + y₂ ⟨(i, j), hij⟩) + (H16.inc w x₀ * H16.inc w (y₁ + y₂)) i j =
          (y₁ ⟨(i, j), hij⟩ + (H16.inc w x₀ * H16.inc w y₁) i j) +
          (y₂ ⟨(i, j), hij⟩ + (H16.inc w x₀ * H16.inc w y₂) i j)
        rw [hinc_add, mul_add, Matrix.add_apply]; ring
      map_smul' := fun c y => by
        ext ⟨⟨i, j⟩, hij⟩
        have hinc_smul : H16.inc w (c • y) = c • H16.inc w y := by
          ext p q; by_cases hpq : w p > w q
          · simp only [H16.inc, hpq, ↓reduceDIte, Matrix.smul_apply]; rfl
          · simp only [H16.inc, hpq, ↓reduceDIte, Matrix.smul_apply, smul_zero]
        change c * y ⟨(i, j), hij⟩ + (H16.inc w x₀ * H16.inc w (c • y)) i j =
          c * (y ⟨(i, j), hij⟩ + (H16.inc w x₀ * H16.inc w y) i j)
        rw [hinc_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]; ring }
  let Linv_mat : M := (↑(etaUnit w x₀)⁻¹ : M) - 1
  let Llin_inv : E →ₗ[F] E :=
    { toFun := fun y => y + H16.pr w (Linv_mat * H16.inc w y)
      map_add' := fun y₁ y₂ => by
        ext ⟨⟨i, j⟩, hij⟩
        have hinc_add : H16.inc w (y₁ + y₂) = H16.inc w y₁ + H16.inc w y₂ := by
          ext p q; by_cases hpq : w p > w q
          · simp only [H16.inc, hpq, ↓reduceDIte, Matrix.add_apply]; rfl
          · simp only [H16.inc, hpq, ↓reduceDIte, Matrix.add_apply, add_zero]
        change (y₁ ⟨(i, j), hij⟩ + y₂ ⟨(i, j), hij⟩) + (Linv_mat * H16.inc w (y₁ + y₂)) i j =
          (y₁ ⟨(i, j), hij⟩ + (Linv_mat * H16.inc w y₁) i j) +
          (y₂ ⟨(i, j), hij⟩ + (Linv_mat * H16.inc w y₂) i j)
        rw [hinc_add, mul_add, Matrix.add_apply]; ring
      map_smul' := fun c y => by
        ext ⟨⟨i, j⟩, hij⟩
        have hinc_smul : H16.inc w (c • y) = c • H16.inc w y := by
          ext p q; by_cases hpq : w p > w q
          · simp only [H16.inc, hpq, ↓reduceDIte, Matrix.smul_apply]; rfl
          · simp only [H16.inc, hpq, ↓reduceDIte, Matrix.smul_apply, smul_zero]
        change c * y ⟨(i, j), hij⟩ + (Linv_mat * H16.inc w (c • y)) i j =
          c * (y ⟨(i, j), hij⟩ + (Linv_mat * H16.inc w y) i j)
        rw [hinc_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]; ring }
  have hinc_L : ∀ y : E, H16.inc w (Llin y) = H16.eta w x₀ * H16.inc w y := fun y => by
    ext i j
    have hmul : H16.eta w x₀ * H16.inc w y = H16.inc w y + H16.inc w x₀ * H16.inc w y := by
      unfold H16.eta; noncomm_ring
    rw [hmul, Matrix.add_apply]
    by_cases hij : w i > w j
    · simp only [Llin, H16.inc, hij, ↓reduceDIte]; rfl
    · have hprod0 : (H16.inc w x₀ * H16.inc w y) i j = 0 :=
        strict_upper_mul w _ _ (fun p q hpq => by simp [H16.inc, not_lt.mpr hpq])
          (fun p q hpq => by simp [H16.inc, not_lt.mpr hpq]) i j (not_lt.mp hij)
      simp [H16.inc, hij, hprod0]
  have hLinv_strict : ∀ i j : Fin a, w i ≤ w j → Linv_mat i j = 0 := fun i j hij => by
    dsimp only [Linv_mat]
    rw [eta_inv_eq_eta ha0 w x₀, H16.eta, Matrix.sub_apply, Matrix.add_apply, add_sub_cancel_left]
    simp [H16.inc, not_lt.mpr hij]
  have hinc_Linv : ∀ y : E, H16.inc w (Llin_inv y) = (↑(etaUnit w x₀)⁻¹ : M) * H16.inc w y := fun y => by
    ext i j
    have hmul : (↑(etaUnit w x₀)⁻¹ : M) * H16.inc w y = H16.inc w y + Linv_mat * H16.inc w y := by
      dsimp only [Linv_mat]; noncomm_ring
    rw [hmul, Matrix.add_apply]
    by_cases hij : w i > w j
    · simp only [Llin_inv, H16.inc, hij, ↓reduceDIte]; rfl
    · have hprod0 : (Linv_mat * H16.inc w y) i j = 0 :=
        strict_upper_mul w _ _ hLinv_strict (fun p q hpq => by simp [H16.inc, not_lt.mpr hpq]) i j (not_lt.mp hij)
      simp [H16.inc, hij, hprod0]
  have hinc_inj : Function.Injective (H16.inc (F := F) w) := fun y₁ y₂ heq => by
    ext ⟨⟨i, j⟩, hij⟩
    have := congrFun (congrFun heq i) j
    simpa [H16.inc, hij] using this
  let Leq : E ≃L[F] E :=
    { toLinearMap := Llin
      invFun := Llin_inv
      left_inv := fun y => hinc_inj (by
        change H16.inc w (Llin_inv (Llin y)) = H16.inc w y
        rw [hinc_Linv, hinc_L, ← mul_assoc]
        have h1 : (↑(etaUnit w x₀)⁻¹ : M) * H16.eta w x₀ = 1 := Units.inv_mul (etaUnit w x₀)
        rw [h1, one_mul])
      right_inv := fun y => hinc_inj (by
        change H16.inc w (Llin (Llin_inv y)) = H16.inc w y
        rw [hinc_L, hinc_Linv, ← mul_assoc]
        have h1 : H16.eta w x₀ * (↑(etaUnit w x₀)⁻¹ : M) = 1 := Units.mul_inv (etaUnit w x₀)
        rw [h1, one_mul])
      continuous_toFun := Llin.continuous_of_finiteDimensional
      continuous_invFun := Llin_inv.continuous_of_finiteDimensional }
  have hL_norm : ∀ y : E, ‖Llin y‖ ≤ ‖y‖ := fun y => by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    rintro ⟨⟨i, j⟩, hij⟩
    change ‖(H16.inc w x₀ * H16.inc w y) i j‖ ≤ ‖y‖
    rw [Matrix.mul_apply]
    refine ultrametric_norm_sum_le Finset.univ _ (norm_nonneg y) fun l _ => ?_
    rw [norm_mul]
    have h1 : ‖H16.inc w x₀ i l‖ ≤ 1 := by
      by_cases h : w i > w l
      · simp only [H16.inc, h, ↓reduceDIte]; exact (norm_le_pi_norm x₀ ⟨(i, l), h⟩).trans (hx₀.trans hr1)
      · simp [H16.inc, h]
    have h2 : ‖H16.inc w y l j‖ ≤ ‖y‖ := by
      by_cases h : w l > w j
      · simp only [H16.inc, h, ↓reduceDIte]; exact norm_le_pi_norm y ⟨(l, j), h⟩
      · simp [H16.inc, h]
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hLinv_norm : ∀ y : E, ‖Llin_inv y‖ ≤ ‖y‖ := fun y => by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    rintro ⟨⟨i, j⟩, hij⟩
    change ‖(Linv_mat * H16.inc w y) i j‖ ≤ ‖y‖
    rw [Matrix.mul_apply]
    refine ultrametric_norm_sum_le Finset.univ _ (norm_nonneg y) fun l _ => ?_
    rw [norm_mul]
    have h1 : ‖Linv_mat i l‖ ≤ 1 := by
      dsimp only [Linv_mat]
      rw [Matrix.sub_apply, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (unitO_etaUnit w x₀ (hx₀.trans hr1) i l).2 ?_)
      rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
    have h2 : ‖H16.inc w y l j‖ ≤ ‖y‖ := by
      by_cases h : w l > w j
      · simp only [H16.inc, h, ↓reduceDIte]; exact norm_le_pi_norm y ⟨(l, j), h⟩
      · simp [H16.inc, h]
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hL_pre : Leq ⁻¹' Br = Br := by
    ext y; simp only [Set.mem_preimage, Br, Set.mem_ofPred_eq]
    exact ⟨fun h => by
      have h2 : ‖Leq.symm (Leq y)‖ ≤ ‖Leq y‖ := hLinv_norm (Leq y)
      rw [Leq.symm_apply_apply] at h2; exact h2.trans h,
      fun h => (hL_norm y).trans h⟩
  have hμ_Leq : Measure.map Leq μE = μE := by
    have : (Measure.map Leq μE).IsAddHaarMeasure := Leq.isAddHaarMeasure_map μE
    have hsmul := Measure.isAddLeftInvariant_eq_smul (Measure.map Leq μE) μE
    have hBr_m := congrArg (fun m : Measure E => m Br) hsmul
    rw [Measure.map_apply Leq.continuous.measurable hBr_open.measurableSet, hL_pre, smul_apply, ENNReal.smul_def] at hBr_m
    have hsf : (Measure.addHaarScalarFactor (Measure.map Leq μE) μE : ℝ≥0∞) = 1 := by
      by_contra hne
      have h1 : (1 : ℝ≥0∞) * μE Br = Measure.addHaarScalarFactor (Measure.map Leq μE) μE * μE Br := by
        rwa [one_mul]
      exact hne ((ENNReal.mul_left_inj hμBr_pos.ne' hμBr_ne_top).mp h1).symm
    have hsf1 : Measure.addHaarScalarFactor (Measure.map Leq μE) μE = 1 := by exact_mod_cast hsf
    rw [hsmul, hsf1, one_smul]
  let Tmap : E → E := fun y => x₀ + Leq y
  have hT_meas : Measurable Tmap := (continuous_const.add Leq.continuous).measurable
  have hμ_T : Measure.map Tmap μE = μE := by
    have hcomp : Tmap = (fun z : E => x₀ + z) ∘ Leq := rfl
    have hadd_m : Measurable (fun z : E => x₀ + z) := (continuous_const.add continuous_id).measurable
    rw [hcomp, ← Measure.map_map hadd_m Leq.continuous.measurable,
      hμ_Leq, map_add_left_eq_self μE x₀]
  have hT_pre : Tmap ⁻¹' Br = Br := by
    ext y; simp only [Set.mem_preimage, Br, Set.mem_ofPred_eq, Tmap]
    constructor
    · intro h
      have h1 : ‖Leq y‖ ≤ r := by
        have hsub : Leq y = (x₀ + Leq y) + (-x₀) := by abel
        rw [hsub]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by rw [norm_neg]; exact hx₀))
      have h2 : ‖Leq.symm (Leq y)‖ ≤ ‖Leq y‖ := hLinv_norm (Leq y)
      rw [Leq.symm_apply_apply] at h2; exact h2.trans h1
    · intro hy
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx₀ ((hL_norm y).trans hy))
  have hmul_emb : ∀ y ∈ Br, (emb x₀).val * (emb y).val = (emb (Tmap y)).val := by
    intro y hy
    have hTy : ‖Tmap y‖ ≤ r := by rw [← hT_pre] at hy; exact hy
    ext i j
    change (((emb x₀).val : Mˣ) : M) * (((emb y).val : Mˣ) : M) |> fun A => A i j =
      (((emb (Tmap y)).val : Mˣ) : M) i j
    rw [hemb_val x₀ hx₀, hemb_val y hy, hemb_val (Tmap y) hTy, eta_mul_eq]
    have harg : x₀ + y + H16.pr w (H16.inc w x₀ * H16.inc w y) = Tmap y := add_assoc _ _ _
    rw [harg]
  have hcong : Set.EqOn (fun y : E => φ (g * (emb x₀).val * (emb y).val))
      (fun y : E => φ (g * (emb (Tmap y)).val)) Br := fun y hy => by
    change φ (g * (emb x₀).val * (emb y).val) = φ (g * (emb (Tmap y)).val)
    rw [mul_assoc, hmul_emb y hy]
  rw [setIntegral_congr_fun hBr_open.measurableSet hcong]
  have hmap_res : Measure.map Tmap (μE.restrict Br) = μE.restrict Br := by
    conv_lhs => rw [← hT_pre]
    rw [← Measure.restrict_map hT_meas hBr_open.measurableSet, hμ_T]
  have hcont_rhs : Continuous (fun z : E => φ (g * (emb z).val)) :=
    hφ.comp (continuous_const.mul (continuous_subtype_val.comp hemb_cont))
  have him := integral_map hT_meas.aemeasurable hcont_rhs.aestronglyMeasurable (μ := μE.restrict Br)
  rw [hmap_res] at him
  exact him

end UnipSubgroup

section AdditiveGapVanishing

variable {F : Type*} [NontriviallyNormedField F] [DecidableEq F] [IsUltrametricDist F]
  [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

omit [DecidableEq F] in
/-- Additive-shift Lie gap vanishing lemma with UNIVERSAL multiplicative constant `2 * a`! -/
lemma additive_unip_gap_vanishing {a : ℕ} {π : F} {q B₁ : ℝ}
    (ha : 1 < a) (hq : 1 < q) (hπq : ‖π‖ = q⁻¹) (hB₁ : 1 ≤ B₁)
    (w : Fin a → ℤ) (h_tpl R_K : ℕ)
    (ν₀ : Measure F) [ν₀.IsAddHaarMeasure] :
    let M := Matrix (Fin a) (Fin a) F
    ∃ C₁ C₂ : ℕ, 1 ≤ C₁ ∧
      ∀ (n s L : ℕ) (lam : Fin a → ℤ),
        2 * a * (n + C₂ + s + 1) < L →
        (∀ i j : Fin a, w i > w j → (L : ℤ) ≤ lam i - lam j) →
        (∀ i j : Fin a, w i = w j → |lam i - lam j| ≤ (a * s : ℤ)) →
        ∀ (instM_O : MeasurableSpace (unitOSubgroup F a))
          (_ : @BorelSpace (unitOSubgroup F a) _ instM_O)
          (μO : @Measure (unitOSubgroup F a) instM_O)
          (_ : @Measure.IsHaarMeasure (unitOSubgroup F a) _ _ instM_O μO)
          (_ : @Measure.IsMulRightInvariant (unitOSubgroup F a) instM_O _ μO)
          (K_M : AddSubgroup M)
          (νK : @Measure K_M (borel K_M))
          (_ : @IsProbabilityMeasure K_M (borel K_M) νK)
          (τ : M → ℂ),
        IsCompact (K_M : Set M) → IsLocallyConstant τ →
        (∀ U ∈ K_M, (∀ i j, w i ≤ w j → U i j = 0) ∧ ∀ i j, ‖U i j‖ ≤ q ^ (R_K : ℝ)) →
        (∀ X V : M, (∀ i j, ‖V i j‖ ≤ q ^ (-(h_tpl : ℝ))) → τ (X + V) = τ X) →
        (∀ X : M, @MeasureTheory.integral K_M ℂ _ _ (borel K_M) νK (fun U => τ (X + (U : M))) = 0) →
        ∀ (X : M), (∀ i j, ‖X i j‖ ≤ B₁) → q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
        let hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp (by rw [hπq]; exact inv_pos.mpr (zero_lt_one.trans hq) |>.ne')
        let t : M := (diagZpowUnit hπ_ne lam : M)
        let tinv : M := (↑(diagZpowUnit hπ_ne lam)⁻¹ : M)
        (∀ k : unitOSubgroup F a, τ (tinv * (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * t) ≠ 0 →
          ∀ i j, ‖(tinv * (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * t) i j‖ ≤ B₁) →
        @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ instM_O μO
          (fun k => τ (tinv * (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * t)) = 0 := by
  classical
  intro M
  have ha0 : 0 < a := by omega
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp (by rw [hπq]; exact (inv_pos.mpr hq0).ne')
  obtain ⟨C_mk, hC_mk⟩ := H16.mkEquiv F w hq hB₁
  obtain ⟨b_der, hb_der, hder⟩ := H16.deriv (F := F) w hB₁
  obtain ⟨N_b, hNb⟩ := pow_unbounded_of_one_lt (2 * b_der) hq
  let C₁ : ℕ := C_mk + N_b + h_tpl + 1
  let C₂ : ℕ := R_K + C₁ + C_mk + 1
  refine ⟨C₁, C₂, by omega, ?_⟩
  intro n s L lam hL hgap hsame instM_O instB_O μO hμO_haar hμO_right K_M νK hνK_prob τ
    hK_comp hτ_lc hK_spec hτ_shift hτ_zero X hX_le hDX hπ_ne' t tinv hbox
  let : CompactSpace (unitOSubgroup F a) := isCompact_iff_compactSpace.mp isCompact_unitOSubgroup
  let : MeasurableSpace (unitOSubgroup F a) := instM_O
  let : BorelSpace (unitOSubgroup F a) := instB_O
  let m : ℕ := n + a * s + C₁
  let r : ℝ := q ^ (-(m : ℝ))
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq.le (neg_nonpos.mpr (Nat.cast_nonneg _))
  let μE : Measure (H16.E F w) := Measure.pi (fun _ : H16.P w => ν₀)
  obtain ⟨hH_comp, νH, emb, hνH_prob, hemb_val, hνH_spec⟩ :=
    unipSubgroup_left_inv_prob ha0 w hr0 hr1 μE
  let H := unipSubgroup (F := F) ha0 w hr0 hr1
  let f : unitOSubgroup F a → ℂ := fun k => τ (tinv * (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * t)
  have hf_cont : Continuous f := by
    have hc1 : Continuous (fun k : unitOSubgroup F a => (↑(k : Mˣ)⁻¹ : M)) :=
      Units.continuous_coe_inv.comp continuous_subtype_val
    have hc2 : Continuous (fun k : unitOSubgroup F a => ((k : Mˣ) : M)) :=
      Units.continuous_val.comp continuous_subtype_val
    exact hτ_lc.continuous.comp ((((continuous_const.mul hc1).mul continuous_const).mul hc2).mul continuous_const)
  have hcb := Conjectures.EdgePublic.HcLieAffineImagesAndGapVanishing.{0, 0, 0, _}.2.2.2
    (unitOSubgroup F a) H μO νH f hH_comp hf_cont
  refine hcb fun g => ?_
  by_cases hall0 : ∀ x : H16.E F w, ‖x‖ ≤ r → f (g * (emb x).val) = 0
  · obtain ⟨⟨c, _, hc_eq⟩, _⟩ := hνH_spec f hf_cont g
    rw [hc_eq]
    have hzero : ∫ x in {x : H16.E F w | ‖x‖ ≤ r}, f (g * (emb x).val) ∂μE = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => hall0 x hx
    rw [hzero, mul_zero]
  · push Not at hall0
    obtain ⟨x₀, hx₀, hne0⟩ := hall0
    let g' : unitOSubgroup F a := g * (emb x₀).val
    rw [(hνH_spec f hf_cont g).2 x₀ hx₀]
    obtain ⟨⟨c, _, hc_eq⟩, _⟩ := hνH_spec f hf_cont g'
    rw [hc_eq]
    -- Establish bounds on `Z := g'⁻¹ * X * g'`!
    let Z : M := (↑(g' : Mˣ)⁻¹ : M) * X * ((g' : Mˣ) : M)
    have hZ_le : ∀ i j : Fin a, ‖Z i j‖ ≤ B₁ := fun i j => by
      dsimp only [Z]
      change ‖∑ l : Fin a, (∑ r' : Fin a, (↑(g' : Mˣ)⁻¹ : M) i r' * X r' l) * ((g' : Mˣ) : M) l j‖ ≤ B₁
      refine ultrametric_norm_sum_le Finset.univ _ (by linarith) fun l _ => ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (g'.property l j).1 (norm_nonneg _)).trans ?_
      rw [mul_one]
      refine ultrametric_norm_sum_le Finset.univ _ (by linarith) fun r' _ => ?_
      rw [norm_mul]
      exact (mul_le_mul (g'.property i r').2 (hX_le r' l) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have htZ_eq : H16.twist π lam Z = tinv * (↑(g' : Mˣ)⁻¹ : M) * X * ((g' : Mˣ) : M) * t := by
      have ht_inv : (Matrix.diagonal (fun i => π ^ (lam i)))⁻¹ = tinv :=
        Matrix.inv_eq_right_inv (Units.mul_inv (diagZpowUnit hπ_ne lam))
      unfold H16.twist
      rw [ht_inv]
      dsimp only [Z, t]; simp only [mul_assoc]; rfl
    have htZ_le : ∀ i j : Fin a, ‖H16.twist π lam Z i j‖ ≤ B₁ := by
      rw [htZ_eq]; exact hbox g' hne0
    have hZ_upper : ∀ i j : Fin a, w i > w j → ‖Z i j‖ ≤ B₁ * q ^ (-(L : ℝ)) := fun i j hij => by
      have htw := htZ_le i j
      rw [H16.twistNorm hq hπq] at htw
      have hqL : q ^ (L : ℝ) ≤ q ^ ((lam i : ℝ) - lam j) :=
        Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast hgap i j hij)
      have h1 : q ^ (L : ℝ) * ‖Z i j‖ ≤ B₁ :=
        (mul_le_mul_of_nonneg_right hqL (norm_nonneg _)).trans htw
      rw [Real.rpow_neg hq0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hq0 _), mul_comm]
      exact h1
    have hDZ_eq : H16.D Z = discD X := by
      -- Conjugation preserves `ad` up to similarity, hence preserves `charpoly` and `discD`!
      let P : Matrix (Fin a × Fin a) (Fin a × Fin a) F :=
        fun p q' => ((g' : Mˣ) : M) p.1 q'.1 * (↑(g' : Mˣ)⁻¹ : M) q'.2 p.2
      let Pinv : Matrix (Fin a × Fin a) (Fin a × Fin a) F :=
        fun p q' => (↑(g' : Mˣ)⁻¹ : M) p.1 q'.1 * ((g' : Mˣ) : M) q'.2 p.2
      have hPinvP : Pinv * P = 1 := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
        have hfac : (∑ r₁ : Fin a, ∑ r₂ : Fin a, Pinv (i₁, i₂) (r₁, r₂) * P (r₁, r₂) (j₁, j₂)) =
            (∑ r₁ : Fin a, (↑(g' : Mˣ)⁻¹ : M) i₁ r₁ * ((g' : Mˣ) : M) r₁ j₁) *
            (∑ r₂ : Fin a, (↑(g' : Mˣ)⁻¹ : M) j₂ r₂ * ((g' : Mˣ) : M) r₂ i₂) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          dsimp only [P, Pinv]; ring
        rw [hfac]
        have h1 : (∑ r₁ : Fin a, (↑(g' : Mˣ)⁻¹ : M) i₁ r₁ * ((g' : Mˣ) : M) r₁ j₁) =
            (1 : M) i₁ j₁ := by rw [← Matrix.mul_apply, Units.inv_mul]
        have h2 : (∑ r₂ : Fin a, (↑(g' : Mˣ)⁻¹ : M) j₂ r₂ * ((g' : Mˣ) : M) r₂ i₂) =
            (1 : M) j₂ i₂ := by rw [← Matrix.mul_apply, Units.inv_mul]
        rw [h1, h2, Matrix.one_apply, Matrix.one_apply]
        by_cases h11 : i₁ = j₁ <;> by_cases h22 : i₂ = j₂ <;> simp [h11, h22, eq_comm]
      have had_conj : P * H16.ad Z * Pinv = adMat X := by
        have hP_ad : ∀ Y : M, P.mulVec (fun p => Y p.1 p.2) = fun p => (((g' : Mˣ) : M) * Y * (↑(g' : Mˣ)⁻¹ : M)) p.1 p.2 := by
          intro Y; ext ⟨i₁, i₂⟩
          change ∑ q' : Fin a × Fin a, (((g' : Mˣ) : M) i₁ q'.1 * (↑(g' : Mˣ)⁻¹ : M) q'.2 i₂) * Y q'.1 q'.2 = _
          rw [Fintype.sum_prod_type, Matrix.mul_apply]
          conv_rhs => arg 2; ext r₂; rw [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
        have hPinv_ad : ∀ Y : M, Pinv.mulVec (fun p => Y p.1 p.2) = fun p => ((↑(g' : Mˣ)⁻¹ : M) * Y * ((g' : Mˣ) : M)) p.1 p.2 := by
          intro Y; ext ⟨i₁, i₂⟩
          change ∑ q' : Fin a × Fin a, ((↑(g' : Mˣ)⁻¹ : M) i₁ q'.1 * ((g' : Mˣ) : M) q'.2 i₂) * Y q'.1 q'.2 = _
          rw [Fintype.sum_prod_type, Matrix.mul_apply]
          conv_rhs => arg 2; ext r₂; rw [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
        have had_mulVec : ∀ (A Y : M), (adMat A).mulVec (fun p => Y p.1 p.2) = fun p => (A * Y - Y * A) p.1 p.2 := by
          intro A Y; ext ⟨i₁, i₂⟩
          change ∑ q' : Fin a × Fin a, (A i₁ q'.1 * (if q'.2 = i₂ then 1 else 0) -
            (if i₁ = q'.1 then 1 else 0) * A q'.2 i₂) * Y q'.1 q'.2 = (A * Y - Y * A) i₁ i₂
          rw [Fintype.sum_prod_type, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.sum_eq_single i₂]
            · simp
            · intro r₂ _ hr₂; simp [hr₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₂ _ => ?_
            rw [Finset.sum_eq_single i₁]
            · simp [mul_comm]
            · intro r₁ _ hr₁; simp [Ne.symm hr₁]
            · intro h; exact absurd (Finset.mem_univ _) h
        ext p q'
        have hcol := congrFun (show (P * H16.ad Z * Pinv).mulVec (Pi.single q' 1) = (adMat X).mulVec (Pi.single q' 1) by
          let E_q : M := fun r₁ r₂ => if (r₁, r₂) = q' then 1 else 0
          have hEq_vec : (fun s => E_q s.1 s.2) = Pi.single q' (1 : F) := by
            ext s; simp [E_q, Pi.single_apply]
          rw [← hEq_vec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPinv_ad]
          change P.mulVec ((adMat Z).mulVec _) = _
          rw [had_mulVec, hP_ad, had_mulVec]
          ext s
          dsimp only [Z]
          simp only [mul_sub, sub_mul, mul_assoc]
          rw [← mul_assoc ((g' : Mˣ) : M) (↑(g' : Mˣ)⁻¹ : M), Units.mul_inv, one_mul,
            ← mul_assoc ((g' : Mˣ) : M) (↑(g' : Mˣ)⁻¹ : M), Units.mul_inv, one_mul,
            ← mul_assoc ((g' : Mˣ) : M) (↑(g' : Mˣ)⁻¹ : M), Units.mul_inv, one_mul,
            ← mul_assoc ((g' : Mˣ) : M) (↑(g' : Mˣ)⁻¹ : M), Units.mul_inv, one_mul,
            mul_one, mul_one]) p
        simpa [Matrix.mulVec_single] using hcol
      change (Matrix.charpoly (H16.ad Z)).coeff a = (Matrix.charpoly (adMat X)).coeff a
      rw [← had_conj, Matrix.charpoly_mul_comm, ← mul_assoc, hPinvP, one_mul]
    have hDZ : q ^ (-(n : ℝ)) ≤ ‖H16.D Z‖ := by rw [hDZ_eq]; exact hDX
    -- Apply PUBLIC `H16.mkEquiv`, `H16.deriv`, `H16.bijBall`, `H16.pushIso`, `H16.twistSmall`, `H16.smallShift`, `H16.pushZero`!
    have hL_mk : n + C_mk < L := by
      have ha2 : 2 ≤ a := ha
      have h1 : n + C_mk ≤ 2 * a * (n + C₂ + s + 1) := by dsimp only [C₂]; nlinarith
      omega
    obtain ⟨A, hA_eq, hA_norm⟩ := hC_mk n L Z hL_mk hZ_le hZ_upper hDZ
    have hq_exp : q ^ (n + C_mk) * (b_der * r) ≤ 1 / 2 := by
      have hm_ge : n + C_mk + N_b ≤ m := by dsimp only [m, C₁]; omega
      dsimp only [r]
      rw [Real.rpow_neg hq0.le, Real.rpow_natCast, ← mul_assoc, ← div_eq_mul_inv,
        div_le_iff₀ (pow_pos hq0 m)]
      have h1 : 2 * (q ^ (n + C_mk) * b_der) ≤ q ^ m := by
        calc 2 * (q ^ (n + C_mk) * b_der) = q ^ (n + C_mk) * (2 * b_der) := by ring
          _ ≤ q ^ (n + C_mk) * q ^ N_b := mul_le_mul_of_nonneg_left hNb.le (pow_nonneg hq0.le _)
          _ = q ^ (n + C_mk + N_b) := (pow_add q _ _).symm
          _ ≤ q ^ m := pow_le_pow_right₀ hq.le hm_ge
      linarith
    have hr_le_invb : r ≤ 1 / b_der := by
      have h1 : 1 ≤ q ^ (n + C_mk) := one_le_pow₀ hq.le
      rw [le_div_iff₀ (by linarith : 0 < b_der), mul_comm]
      have h2 : b_der * r ≤ q ^ (n + C_mk) * (b_der * r) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) hr0.le) h1
      linarith
    obtain ⟨hd, _, _, hd'⟩ := hder Z hZ_le r hr0 hr_le_invb
    have hball_contr : ∀ x : H16.E F w, ‖x‖ ≤ r → ∀ y : H16.E F w, ‖y‖ ≤ r →
        ‖A.symm (H16.f w Z x - H16.f w Z y) - (x - y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      intro x hx y hy
      have hl := hd' x hx y hy
      rw [← hA_eq] at hl
      have heq : A.symm (H16.f w Z x - H16.f w Z y) - (x - y) =
          A.symm (H16.f w Z x - H16.f w Z y - A (x - y)) := by
        rw [map_sub A.symm _ (A (x - y)), A.symm_apply_apply]
      rw [heq]
      refine (A.symm.toContinuousLinearMap.le_opNorm _).trans ?_
      refine (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hA_norm (by positivity)).trans hq_exp) (norm_nonneg _)
    obtain ⟨_, him, hiso⟩ := H16.bijBall A (H16.f w Z) r hr0 hball_contr
    have hin : ∀ y : H16.E F w, ‖y - H16.f w Z 0‖ ≤ q ^ (-((m + n + C_mk : ℕ) : ℝ)) →
        y ∈ H16.f w Z '' {x | ‖x‖ ≤ r} := by
      intro y hy
      rw [him]
      refine ⟨A.symm (y - H16.f w Z 0), ?_, by rw [A.apply_symm_apply, add_sub_cancel]⟩
      refine (A.symm.toContinuousLinearMap.le_opNorm _).trans ?_
      refine (mul_le_mul hA_norm hy (norm_nonneg _) (by positivity)).trans ?_
      dsimp only [r]
      rw [Real.rpow_neg hq0.le, Real.rpow_neg hq0.le, Real.rpow_natCast, Real.rpow_natCast,
        Nat.add_assoc m n C_mk, pow_add q m (n + C_mk), mul_inv, mul_left_comm,
        mul_inv_cancel₀ (pow_ne_zero _ hq0.ne'), mul_one]
    have hsmall : ∀ U ∈ K_M, ∃ v : H16.E F w,
        ‖v‖ ≤ q ^ (-((m + n + C_mk : ℕ) : ℝ)) ∧ H16.twist π lam (H16.inc w v) = U := fun U hU => by
      have hRL : R_K + (m + n + C_mk) ≤ L := by
        have ha2 : 2 ≤ a := ha
        have h1 : R_K + (m + n + C_mk) ≤ 2 * a * (n + C₂ + s + 1) := by dsimp only [m, C₂]; nlinarith
        omega
      exact H16.smallShift hq hπq hRL hgap (hK_spec U hU).1 (hK_spec U hU).2
    have hbound : ∀ x : H16.E F w, ‖x‖ ≤ r → ∀ i j : Fin a, w i ≤ w j →
        ‖H16.twist π lam (H16.conj w Z x - Z) i j‖ ≤ q ^ (-(h_tpl : ℝ)) := by
      intro x hx i j hij
      refine (H16.twistSmall hq hπq hgap hsame (hd x hx).2 i j hij).trans ?_
      have h1 : b_der * r ≤ q ^ (-((h_tpl + a * s : ℕ) : ℝ)) := by
        have hm_ge : h_tpl + a * s + N_b ≤ m := by dsimp only [m, C₁]; omega
        dsimp only [r]
        rw [Real.rpow_neg hq0.le, Real.rpow_neg hq0.le, Real.rpow_natCast, Real.rpow_natCast,
          ← div_eq_mul_inv, div_le_iff₀ (pow_pos hq0 m), mul_comm, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hq0 _)]
        calc b_der * q ^ (h_tpl + a * s) ≤ (2 * b_der) * q ^ (h_tpl + a * s) :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq0.le _)
          _ ≤ q ^ N_b * q ^ (h_tpl + a * s) := mul_le_mul_of_nonneg_right hNb.le (pow_nonneg hq0.le _)
          _ = q ^ (N_b + (h_tpl + a * s)) := (pow_add q _ _).symm
          _ ≤ q ^ m := pow_le_pow_right₀ hq.le (by omega)
      refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hq0.le _)).trans ?_
      rw [← Real.rpow_add hq0]
      exact Real.rpow_le_rpow_of_exponent_le hq.le (by push_cast; linarith)
    have hf_contOn : ContinuousOn (H16.f w Z) {x | ‖x‖ ≤ r} :=
      fun x hx => (hd x hx).1.continuousAt.continuousWithinAt
    let : MeasurableSpace K_M := borel K_M
    let : BorelSpace K_M := ⟨rfl⟩
    have hpush := H16.pushZero hπ_ne lam Z K_M νK hK_comp τ hτ_lc
      (Real.rpow_nonneg hq0.le _) hτ_shift hτ_zero r (q ^ (-((m + n + C_mk : ℕ) : ℝ))) A
      hsmall hbound μE him hin hf_contOn (H16.pushIso A (H16.f w Z) r hr0 hiso him μE)
    have hcong : Set.EqOn (fun x : H16.E F w => f (g' * (emb x).val))
        (fun x : H16.E F w => τ (H16.twist π lam (H16.conj w Z x))) {x : H16.E F w | ‖x‖ ≤ r} := by
      intro x hx
      dsimp only [f]
      congr 1
      have ht_inv : (Matrix.diagonal (fun i => π ^ (lam i)))⁻¹ = tinv :=
        Matrix.inv_eq_right_inv (Units.mul_inv (diagZpowUnit hπ_ne lam))
      unfold H16.twist H16.conj
      rw [ht_inv]
      have hemb_unit : ((emb x).val : Mˣ) = etaUnit w x := by
        ext i j; exact congrFun (congrFun (hemb_val x hx) i) j
      have h1 : (↑((g' * (emb x).val : unitOSubgroup F a) : Mˣ)⁻¹ : M) =
          (H16.eta w x)⁻¹ * (↑(g' : Mˣ)⁻¹ : M) := by
        change (↑(((g' : Mˣ) * ((emb x).val : Mˣ))⁻¹) : M) = _
        rw [mul_inv_rev, Units.val_mul, hemb_unit, etaUnit_inv_eq]
      have h2 : (((g' * (emb x).val : unitOSubgroup F a) : Mˣ) : M) =
          ((g' : Mˣ) : M) * H16.eta w x := by
        change (((g' : Mˣ) * ((emb x).val : Mˣ) : Mˣ) : M) = _
        rw [Units.val_mul, hemb_unit]; rfl
      rw [h1, h2]; dsimp only [Z, t]; simp only [mul_assoc]; rfl
    have hBr_meas : MeasurableSet {x : H16.E F w | ‖x‖ ≤ r} := by
      have : {x : H16.E F w | ‖x‖ ≤ r} = Metric.closedBall (0 : H16.E F w) r := by ext x; simp
      rw [this]; exact measurableSet_closedBall
    rw [setIntegral_congr_fun hBr_meas hcong, hpush, mul_zero]

end AdditiveGapVanishing

section P5aMaster

variable {F : Type*} [NontriviallyNormedField F] [DecidableEq F] [IsUltrametricDist F]
  [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

/-- Bundled P5a output: active cone bound, stabilization threshold `c_stab`,
local constancy threshold `c_loc`, and universal root-sum bound `σ * n + C_σ`! -/
structure P5aBundle {a : ℕ} {π : F} {q : ℝ}
    {χ : Matrix (Fin a) (Fin a) F → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ}
    {FT : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ]
          LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ}
    {g : ℕ → (Matrix (Fin a) (Fin a) F)ˣ} {y : ℕ → Fin a → ℤ}
    {hfin : ∀ H : NNReal,
      {n : ℕ | Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y n i - y n j : ℤ) : ℝ) ^ 2) ≤ (H : ℝ)}.Finite}
    {m : ℕ} {K C_fat : Set (Matrix (Fin a) (Fin a) F)}
    (p4 : P4Bundle π q χ FT g y hfin m K C_fat)
    (C : Set (Matrix (Fin a) (Fin a) F)) where
  C_gap : ℕ
  c_stab : ℕ
  hc_stab : 0 < c_stab
  c_loc : ℕ
  hc_loc : 0 < c_loc
  C_σ : ℝ
  hC_σ : 0 ≤ C_σ
  hactive : ∀ (hπ_ne : π ≠ 0) (ha : 1 < a)
      (W : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ),
    (∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      ∀ f' : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      (∀ Z, f' Z = f ((A : Matrix (Fin a) (Fin a) F) * Z * (↑A⁻¹ : Matrix (Fin a) (Fin a) F))) → W f' = W f) →
    ∀ (n : ℕ) (X : Matrix (Fin a) (Fin a) F), X ∈ C_fat → q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
    ∀ (v : ℕ),
      @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
        (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : Matrix (Fin a) (Fin a) F) *
          (↑(k : (Matrix (Fin a) (Fin a) F)ˣ)⁻¹ : Matrix (Fin a) (Fin a) F) * X *
          ((k : (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F) *
          (diagZpowUnit hπ_ne (p4.lam v) : Matrix (Fin a) (Fin a) F)))) ≠ 0 →
      (∀ k : Fin (a - 1), (p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩).toNat ≤
        (2 * a + 1) ^ (a - 1) * (n + C_gap + 1)) ∧
      Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y v i - y v j : ℤ) : ℝ) ^ 2) ≤ ((c_stab * (n + 1) : ℕ) : ℝ) ∧
      (∑ i : Fin a, ∑ j ∈ Finset.univ.filter (fun j : Fin a => i < j),
        ((|p4.lam v i - p4.lam v j| : ℤ) : ℝ)) ≤ universalSigma a * (n : ℝ) + C_σ
  hstab : ∀ (W : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ),
    (∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      ∀ f' : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      (∀ Z, f' Z = f ((A : Matrix (Fin a) (Fin a) F) * Z * (↑A⁻¹ : Matrix (Fin a) (Fin a) F))) → W f' = W f) →
    ∀ (n : ℕ) (X : Matrix (Fin a) (Fin a) F), X ∈ C_fat → q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
    ∀ (H₁ H₂ : NNReal),
      ((c_stab * (n + 1) : ℕ) : ℝ) ≤ (H₁ : ℝ) → ((c_stab * (n + 1) : ℕ) : ℝ) ≤ (H₂ : ℝ) →
      W (p4.cut H₁ * χ X) = W (p4.cut H₂ * χ X)
  hloc : ∀ (W : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ),
    (∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      ∀ f' : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      (∀ Z, f' Z = f ((A : Matrix (Fin a) (Fin a) F) * Z * (↑A⁻¹ : Matrix (Fin a) (Fin a) F))) → W f' = W f) →
    ∀ (n : ℕ) (X : Matrix (Fin a) (Fin a) F), X ∈ C → q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
    ∀ (Y : Matrix (Fin a) (Fin a) F), (∀ i j, ‖Y i j - X i j‖ ≤ q ^ (-((c_loc * (n + 1) : ℕ) : ℝ))) →
      Y ∈ C_fat ∧ ‖discD Y‖ = ‖discD X‖ ∧
      ∀ (H : NNReal), W (p4.cut H * χ Y) = W (p4.cut H * χ X)

omit [DecidableEq F] [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F] in
/-- Helper lemma: local constancy of `W (p4.cut H * χ X)` on `C` from gap bounds `hactive_ns`. -/
private lemma p5a_local_constancy {a : ℕ} {π : F} {q : ℝ}
    (ha : 1 < a) (hq : 1 < q) (hπq : ‖π‖ = q⁻¹)
    {χ : Matrix (Fin a) (Fin a) F → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ}
    {FT : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ]
          LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ}
    {g : ℕ → (Matrix (Fin a) (Fin a) F)ˣ} {y : ℕ → Fin a → ℤ}
    {hfin : ∀ H : NNReal,
      {n : ℕ | Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y n i - y n j : ℤ) : ℝ) ^ 2) ≤ (H : ℝ)}.Finite}
    {m : ℕ} {K C C_fat : Set (Matrix (Fin a) (Fin a) F)}
    (hC_sub : C ⊆ C_fat)
    (hC_fat : ∀ X ∈ C, ∀ Y : Matrix (Fin a) (Fin a) F, (∀ i j, ‖Y i j - X i j‖ ≤ 1) → Y ∈ C_fat)
    (p4 : P4Bundle π q χ FT g y hfin m K C_fat)
    (C_gap : ℕ)
    (hactive_ns : ∀ (W : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ),
      (∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
        HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
        ∀ f' : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
        (∀ Z, f' Z = f ((A : Matrix (Fin a) (Fin a) F) * Z * (↑A⁻¹ : Matrix (Fin a) (Fin a) F))) → W f' = W f) →
      ∀ (n : ℕ) (X : Matrix (Fin a) (Fin a) F), X ∈ C_fat → q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
      ∀ (v : ℕ),
        @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
          (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit
            (norm_ne_zero_iff.mp (by rw [hπq]; exact (inv_pos.mpr (zero_lt_one.trans hq)).ne'))
            (p4.lam v))⁻¹ : Matrix (Fin a) (Fin a) F) *
            (↑(k : (Matrix (Fin a) (Fin a) F)ˣ)⁻¹ : Matrix (Fin a) (Fin a) F) * X *
            ((k : (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F) *
            (diagZpowUnit
              (norm_ne_zero_iff.mp (by rw [hπq]; exact (inv_pos.mpr (zero_lt_one.trans hq)).ne'))
              (p4.lam v) : Matrix (Fin a) (Fin a) F)))) ≠ 0 →
        ∀ k : Fin (a - 1), (p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩).toNat ≤
          (2 * a + 1) ^ (a - 1) * (n + C_gap + 1)) :
    ∃ c_loc : ℕ, 0 < c_loc ∧
      ∀ (W : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ),
        (∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
          HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
          ∀ f' : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
          (∀ Z, f' Z = f ((A : Matrix (Fin a) (Fin a) F) * Z * (↑A⁻¹ : Matrix (Fin a) (Fin a) F))) → W f' = W f) →
        ∀ (n : ℕ) (X : Matrix (Fin a) (Fin a) F), X ∈ C → q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
        ∀ (Y : Matrix (Fin a) (Fin a) F), (∀ i j, ‖Y i j - X i j‖ ≤ q ^ (-((c_loc * (n + 1) : ℕ) : ℝ))) →
          Y ∈ C_fat ∧ ‖discD Y‖ = ‖discD X‖ ∧
          ∀ (H : NNReal), W (p4.cut H * χ Y) = W (p4.cut H * χ X) := by
  classical
  let M := Matrix (Fin a) (Fin a) F
  let LC := LocallyConstant M ℂ
  have ha0 : 0 < a := by omega
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp (by rw [hπq]; exact (inv_pos.mpr hq0).ne')
  let B₁ : ℝ := q ^ (p4.B_box : ℝ)
  have hB₁ : 1 ≤ B₁ := Real.one_le_rpow hq.le (Nat.cast_nonneg _)
  let N_max : ℕ → ℕ := fun n => (2 * a + 1) ^ (a - 1) * (n + C_gap + 1)
  let c_stab : ℕ := a ^ 2 * (2 * a + 1) ^ (a - 1) * (C_gap + 2) + 1
  obtain ⟨c_D, hc_D, hD_lip⟩ := H16.estD (F := F) a hB₁
  obtain ⟨N_D, hND⟩ := pow_unbounded_of_one_lt c_D hq
  let c_loc : ℕ := p4.h_tpl + N_D + c_stab + 2
  refine ⟨c_loc, by dsimp only [c_loc]; omega, ?_⟩
  intro W hWinv n X hXC hDX Y hYX
  have hX_fat : X ∈ C_fat := hC_sub hXC
  have hYX_1 : ∀ i j, ‖Y i j - X i j‖ ≤ 1 := fun i j =>
    (hYX i j).trans (Real.rpow_le_one_of_one_le_of_nonpos hq.le (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have hY_fat : Y ∈ C_fat := hC_fat X hXC Y hYX_1
  have hD_eq : ‖discD Y‖ = ‖discD X‖ := by
    have hdiff_lt : ‖discD Y - discD X‖ < ‖discD X‖ := by
      have hlip := (hD_lip Y (p4.hC_box Y hY_fat)).2 X (p4.hC_box X hX_fat)
        (q ^ (-((c_loc * (n + 1) : ℕ) : ℝ))) (Real.rpow_nonneg hq0.le _) hYX
      refine hlip.trans_lt (lt_of_lt_of_le ?_ hDX)
      have hexp : N_D + n < c_loc * (n + 1) := by dsimp only [c_loc]; nlinarith
      calc c_D * q ^ (-((c_loc * (n + 1) : ℕ) : ℝ))
          < q ^ (N_D : ℝ) * q ^ (-((c_loc * (n + 1) : ℕ) : ℝ)) := by
            rw [Real.rpow_natCast]
            exact mul_lt_mul_of_pos_right hND (Real.rpow_pos_of_pos hq0 _)
        _ = q ^ ((N_D : ℝ) + -((c_loc * (n + 1) : ℕ) : ℝ)) := (Real.rpow_add hq0 _ _).symm
        _ < q ^ (-(n : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hq (by
            have : (N_D : ℝ) + (n : ℝ) < ((c_loc * (n + 1) : ℕ) : ℝ) := by exact_mod_cast hexp
            linarith)
    have hsplit : discD Y = discD X + (discD Y - discD X) := by ring
    rw [hsplit]
    exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hdiff_lt.ne' |>.trans (max_eq_left hdiff_lt.le)
  refine ⟨hY_fat, hD_eq, fun H => ?_⟩
  rw [p4.heq54 hπ_ne W hWinv H Y, p4.heq54 hπ_ne W hWinv H X]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hact : ∀ k : Fin (a - 1),
      (p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩).toNat ≤ N_max n
  · have hspan : p4.lam v ⟨0, ha0⟩ - p4.lam v ⟨a - 1, by omega⟩ ≤ (c_stab * (n + 1) : ℤ) := by
      have hdesc : ∀ t : ℕ, t ≤ a - 1 →
          p4.lam v ⟨a - 1 - t, by omega⟩ - p4.lam v ⟨a - 1, by omega⟩ ≤ (t : ℤ) * (N_max n : ℤ) := by
        intro t
        induction t with
        | zero =>
          intro _
          have h0 : (⟨a - 1 - 0, by omega⟩ : Fin a) = ⟨a - 1, by omega⟩ := Fin.ext (Nat.sub_zero _)
          rw [h0, sub_self]; simp
        | succ t ih =>
          intro ht
          have hstep : p4.lam v ⟨a - 1 - (t + 1), by omega⟩ - p4.lam v ⟨a - 1 - t, by omega⟩ ≤ (N_max n : ℤ) := by
            let k₀ : Fin (a - 1) := ⟨a - 1 - (t + 1), by omega⟩
            have h1 : (p4.lam v ⟨k₀.val, by omega⟩ - p4.lam v ⟨k₀.val + 1, by omega⟩).toNat ≤ N_max n := hact k₀
            have hnn : 0 ≤ p4.lam v ⟨k₀.val, by omega⟩ - p4.lam v ⟨k₀.val + 1, by omega⟩ :=
              sub_nonneg.mpr (p4.hlam_anti v (Fin.mk_le_mk.mpr (Nat.le_succ _)))
            have hle : p4.lam v ⟨k₀.val, by omega⟩ - p4.lam v ⟨k₀.val + 1, by omega⟩ ≤ (N_max n : ℤ) := by
              rw [← Int.toNat_of_nonneg hnn]; exact_mod_cast h1
            have hmk : (⟨k₀.val + 1, by omega⟩ : Fin a) = ⟨a - 1 - t, by omega⟩ := Fin.ext (by dsimp only [k₀]; omega)
            rwa [hmk] at hle
          have hprev := ih (by omega)
          push_cast; linarith
      have hspec := hdesc (a - 1) le_rfl
      have h0 : (⟨a - 1 - (a - 1), by omega⟩ : Fin a) = ⟨0, ha0⟩ := Fin.ext (Nat.sub_self _)
      rw [h0] at hspec
      refine hspec.trans ?_
      have hN_le : N_max n ≤ (2 * a + 1) ^ (a - 1) * (C_gap + 2) * (n + 1) := by
        dsimp only [N_max]
        have : n + C_gap + 1 ≤ (C_gap + 2) * (n + 1) := by nlinarith
        nlinarith [Nat.mul_le_mul_left ((2 * a + 1) ^ (a - 1)) this]
      have hnat : (a - 1) * N_max n ≤ c_stab * (n + 1) := by
        have ha_le : a - 1 ≤ a ^ 2 := le_trans (Nat.sub_le a 1) (by rw [sq]; exact Nat.le_mul_self a)
        have h1 : (a - 1) * N_max n ≤ a ^ 2 * ((2 * a + 1) ^ (a - 1) * (C_gap + 2) * (n + 1)) :=
          Nat.mul_le_mul ha_le hN_le
        dsimp only [c_stab]; nlinarith
      exact_mod_cast hnat
    have heq_k : ∀ k : unitOSubgroup F a,
        W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
          (↑(k : Mˣ)⁻¹ : M) * Y * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M))) =
        W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
          (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M))) := by
      intro k
      let V : M := (↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
        (↑(k : Mˣ)⁻¹ : M) * (Y - X) * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M)
      have hadd : (↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
          (↑(k : Mˣ)⁻¹ : M) * Y * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M) =
          (↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
            (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M) + V := by
        dsimp only [V]; noncomm_ring
      rw [hadd]
      refine congrArg W (p4.htpl_shift (p4.idx v) _ V fun i j => ?_)
      have hconj_YX : ∀ p q' : Fin a,
          ‖((↑(k : Mˣ)⁻¹ : M) * (Y - X) * ((k : Mˣ) : M)) p q'‖ ≤ q ^ (-((c_loc * (n + 1) : ℕ) : ℝ)) := by
        intro p q'
        change ‖∑ l : Fin a, (∑ r' : Fin a, (↑(k : Mˣ)⁻¹ : M) p r' * (Y - X) r' l) * ((k : Mˣ) : M) l q'‖ ≤ _
        refine ultrametric_norm_sum_le Finset.univ _ (Real.rpow_nonneg hq0.le _) fun l _ => ?_
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (k.property l q').1 (norm_nonneg _)).trans ?_
        rw [mul_one]
        refine ultrametric_norm_sum_le Finset.univ _ (Real.rpow_nonneg hq0.le _) fun r' _ => ?_
        rw [norm_mul]
        exact (mul_le_mul (k.property p r').2 (hYX r' l) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      have hV_tw : V = H16.twist π (p4.lam v) ((↑(k : Mˣ)⁻¹ : M) * (Y - X) * ((k : Mˣ) : M)) := by
        have ht_inv : (Matrix.diagonal (fun i => π ^ (p4.lam v i)))⁻¹ =
            (↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) :=
          Matrix.inv_eq_right_inv (Units.mul_inv (diagZpowUnit hπ_ne (p4.lam v)))
        unfold H16.twist; rw [ht_inv]; dsimp only [V]; simp only [mul_assoc]; rfl
      rw [hV_tw, H16.twistNorm hq hπq]
      have hdiff_ij : (p4.lam v i : ℝ) - p4.lam v j ≤ ((c_stab * (n + 1) : ℕ) : ℝ) := by
        have h1 : p4.lam v i ≤ p4.lam v ⟨0, ha0⟩ := p4.hlam_anti v (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have h2 : p4.lam v ⟨a - 1, by omega⟩ ≤ p4.lam v j := p4.hlam_anti v (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))
        have h3 : p4.lam v i - p4.lam v j ≤ (c_stab * (n + 1) : ℤ) := by linarith
        exact_mod_cast h3
      calc q ^ ((p4.lam v i : ℝ) - p4.lam v j) * ‖((↑(k : Mˣ)⁻¹ : M) * (Y - X) * ((k : Mˣ) : M)) i j‖
          ≤ q ^ (((c_stab * (n + 1) : ℕ) : ℝ)) * q ^ (-((c_loc * (n + 1) : ℕ) : ℝ)) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq.le hdiff_ij) (hconj_YX i j)
              (norm_nonneg _) (Real.rpow_nonneg hq0.le _)
        _ = q ^ (((c_stab * (n + 1) : ℕ) : ℝ) + -((c_loc * (n + 1) : ℕ) : ℝ)) := (Real.rpow_add hq0 _ _).symm
        _ ≤ q ^ (-(p4.h_tpl : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq.le (by
            have : p4.h_tpl + c_stab * (n + 1) ≤ c_loc * (n + 1) := by dsimp only [c_loc]; nlinarith
            have hR : (p4.h_tpl : ℝ) + ((c_stab * (n + 1) : ℕ) : ℝ) ≤ ((c_loc * (n + 1) : ℕ) : ℝ) := by
              exact_mod_cast this
            linarith)
    simp_rw [heq_k]
  · have h0Y : @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
        (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
          (↑(k : Mˣ)⁻¹ : M) * Y * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M)))) = 0 := by
      by_contra hneY
      exact hact (hactive_ns W hWinv n Y hY_fat (hD_eq ▸ hDX) v hneY)
    have h0X : @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
        (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
          (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M)))) = 0 := by
      by_contra hneX
      exact hact (hactive_ns W hWinv n X hX_fat hDX v hneX)
    rw [h0Y, h0X]

omit [DecidableEq F] in
/-- Main P5a theorem: constructs `P5aBundle` from `P4Bundle` on `C_fat`! -/
theorem exists_p5a_bundle {a : ℕ} {π : F} {q : ℝ}
    (ha : 1 < a) (hq : 1 < q) (hπq : ‖π‖ = q⁻¹)
    (ν₀ : Measure F) [ν₀.IsAddHaarMeasure]
    (ψ : F → ℂ) (χ : Matrix (Fin a) (Fin a) F → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (hψ_lc : IsLocallyConstant ψ) (hψ0 : ψ 0 = 1) (hψ_add : ∀ x y, ψ (x + y) = ψ x * ψ y)
    (hψ_nontriv : ∃ x, ψ x ≠ 1) (hχ : ∀ X Z, χ X Z = ψ (Matrix.trace (Z * X)))
    {FT : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ]
          LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ}
    {g : ℕ → (Matrix (Fin a) (Fin a) F)ˣ} {y : ℕ → Fin a → ℤ}
    {hfin : ∀ H : NNReal,
      {n : ℕ | Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y n i - y n j : ℤ) : ℝ) ^ 2) ≤ (H : ℝ)}.Finite}
    {m : ℕ} {K C C_fat : Set (Matrix (Fin a) (Fin a) F)}
    (hC_sub : C ⊆ C_fat)
    (hC_fat : ∀ X ∈ C, ∀ Y : Matrix (Fin a) (Fin a) F, (∀ i j, ‖Y i j - X i j‖ ≤ 1) → Y ∈ C_fat)
    (p4 : P4Bundle π q χ FT g y hfin m K C_fat) :
    Nonempty (P5aBundle p4 C) := by
  classical
  let M := Matrix (Fin a) (Fin a) F
  let LC := LocallyConstant M ℂ
  have ha0 : 0 < a := by omega
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hπ0 : 0 < ‖π‖ := by rw [hπq]; exact inv_pos.mpr hq0
  have hπ1 : ‖π‖ < 1 := by rw [hπq]; exact inv_lt_one_of_one_lt₀ hq
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp hπ0.ne'
  -- Step 1: Fundamental rays `ray k i = if i.val ≤ k.val then 1 else 0` and nonempty subsets `B`!
  let rayZ : Fin (a - 1) → Fin a → ℤ := fun k i => if i.val ≤ k.val then 1 else 0
  let rayR : Fin (a - 1) → Fin a → ℝ := fun k i => (rayZ k i : ℝ)
  let BType := {B : Finset (Fin (a - 1)) // B.Nonempty}
  let wB : BType → Fin a → ℤ := fun B i => ∑ k ∈ B.val, rayZ k i
  let NB : BType → Submodule F M := fun B =>
    { carrier := {U : M | ∀ i j : Fin a, wB B i ≤ wB B j → U i j = 0}
      zero_mem' := fun _ _ _ => rfl, add_mem' := fun h1 h2 i j hij => by rw [Matrix.add_apply, h1 i j hij, h2 i j hij, add_zero]
      smul_mem' := fun c _ h1 i j hij => by rw [Matrix.smul_apply, h1 i j hij, smul_zero] }
  -- Step 2: Uniform `R_K` and compact open `K_{p}` across ALL valid pairs `(j : Fin p4.r, B : BType)`!
  let ValidPair := {p : Fin p4.r × BType // ∀ Z ∈ tsupport (p4.tpl p.1 : M → ℂ),
    ∃ U : NB p.2, Matrix.trace (Z * (U : M)) ≠ 0}
  let rV : ℕ := Fintype.card ValidPair
  let eV : Fin rV ≃ ValidPair := (Fintype.equivFin ValidPair).symm
  have h14p2 := Conjectures.EdgePublic.HcLargeDirectionsAndGlobalZeroAverage.{0, _, 0}.2.2.1
    F a rV π hπ0 hπ1 (fun l => NB (eV l).val.2) (fun l => tsupport (p4.tpl (eV l).val.1 : M → ℂ)) ψ
    hψ_lc hψ0 hψ_add hψ_nontriv (fun l => p4.htpl_supp (eV l).val.1) (fun l => (eV l).property)
  obtain ⟨R_K, K_sub, hK_top, hK_ball, hK_nontriv⟩ := h14p2
  -- Step 3: Additive-shift gap constants `C₁, C₂` across ALL `B : BType`!
  let B₁ : ℝ := q ^ (p4.B_box : ℝ)
  have hB₁ : 1 ≤ B₁ := Real.one_le_rpow hq.le (Nat.cast_nonneg _)
  choose C₁_B C₂_B _ hvan_B using fun B : BType =>
    additive_unip_gap_vanishing ha hq hπq hB₁ (wB B) p4.h_tpl R_K ν₀
  let C_gap : ℕ := Finset.univ.sup C₂_B
  -- Step 4: Active cone bound!
  let N_max : ℕ → ℕ := fun n => (2 * a + 1) ^ (a - 1) * (n + C_gap + 1)
  have hray_gram : ∀ k l : Fin (a - 1),
      0 ≤ ∑ i : Fin a, ∑ j : Fin a, (rayR k i - rayR k j) * (rayR l i - rayR l j) := fun k l => by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    dsimp only [rayR, rayZ]
    by_cases h1 : i.val ≤ k.val <;> by_cases h2 : j.val ≤ k.val <;>
      by_cases h3 : i.val ≤ l.val <;> by_cases h4 : j.val ≤ l.val <;>
      simp [h1, h2, h3, h4] <;> omega
  have hlam_decomp : ∀ (v : ℕ) (i : Fin a),
      p4.lam v i = ∑ k : Fin (a - 1),
        ((p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩).toNat : ℤ) * rayZ k i := by
    intro v i
    have htele : ∀ (m₀ : ℕ) (hm₀ : m₀ < a),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (a - 1) => m₀ ≤ k.val),
          (p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩) =
        p4.lam v ⟨m₀, hm₀⟩ - p4.lam v ⟨a - 1, by omega⟩ := by
      intro m₀ hm₀
      have hdesc : ∀ t : ℕ, t ≤ a - 1 - m₀ →
          ∑ k ∈ Finset.univ.filter (fun k : Fin (a - 1) => a - 1 - t ≤ k.val),
            (p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩) =
          p4.lam v ⟨a - 1 - t, by omega⟩ - p4.lam v ⟨a - 1, by omega⟩ := by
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
          rw [hfilt, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega),
            ih (by omega)]
          have hmk : (⟨a - 1 - (t + 1) + 1, by omega⟩ : Fin a) = ⟨a - 1 - t, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hmk]; ring
      have hspec := hdesc (a - 1 - m₀) le_rfl
      have heq_sub : a - 1 - (a - 1 - m₀) = m₀ := by omega
      have hmk : (⟨a - 1 - (a - 1 - m₀), by omega⟩ : Fin a) = ⟨m₀, hm₀⟩ := Fin.ext (by dsimp only; omega)
      have hfilt_eq : Finset.univ.filter (fun k : Fin (a - 1) => a - 1 - (a - 1 - m₀) ≤ k.val) =
          Finset.univ.filter (fun k : Fin (a - 1) => m₀ ≤ k.val) := by
        congr 1; ext k; rw [heq_sub]
      rw [hfilt_eq, hmk] at hspec
      exact hspec
    have hsplit : ∑ k : Fin (a - 1),
        ((p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩).toNat : ℤ) * rayZ k i =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (a - 1) => i.val ≤ k.val),
          (p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (a - 1) => i.val ≤ k.val)]
      have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (a - 1) => i.val ≤ k.val),
          ((p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩).toNat : ℤ) * rayZ k i =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (a - 1) => i.val ≤ k.val),
            (p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hik : i.val ≤ k.val := (Finset.mem_filter.mp hk).2
        have hnn : 0 ≤ p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩ :=
          sub_nonneg.mpr (p4.hlam_anti v (Fin.mk_le_mk.mpr (Nat.le_succ _)))
        simp only [rayZ, hik, ↓reduceIte, mul_one, Int.toNat_of_nonneg hnn]
      have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (a - 1) => ¬i.val ≤ k.val),
          ((p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩).toNat : ℤ) * rayZ k i = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnot : ¬i.val ≤ k.val := (Finset.mem_filter.mp hk).2
        simp [rayZ, hnot]
      rw [h1, h2, add_zero]
    rw [hsplit, htele i.val i.isLt, p4.hlam_last ha0 v, sub_zero]
  have hactive_ns : ∀ (W : LC →ₗ[ℂ] ℂ),
      (∀ A : Mˣ, ∀ f : LC, HasCompactSupport (f : M → ℂ) →
        ∀ f' : LC, (∀ Z, f' Z = f ((A : M) * Z * (↑A⁻¹ : M))) → W f' = W f) →
      ∀ (n : ℕ) (X : M), X ∈ C_fat → q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
      ∀ (v : ℕ),
        @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
          (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
            (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M)))) ≠ 0 →
        ∀ k : Fin (a - 1), (p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩).toNat ≤ N_max n := by
    intro W hWinv n X hX hDX v hne
    let ns : Fin (a - 1) → ℕ := fun k => (p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩).toNat
    by_contra hnot; push Not at hnot
    obtain ⟨k_big, hk_big⟩ := hnot
    have hsup : (2 * a + 1) ^ (a - 1) * ((n + C_gap) + 1) < Finset.univ.sup ns :=
      lt_of_lt_of_le hk_big (Finset.le_sup (f := ns) (Finset.mem_univ k_big))
    let ePair : Fin (a * a) ≃ Fin a × Fin a := finProdFinEquiv.symm
    let wPair : Fin (a * a) → Fin (a - 1) → ℤ := fun p k =>
      rayZ k (ePair p).1 - rayZ k (ePair p).2
    have hsign : ∀ p : Fin (a * a), (∀ k, 0 ≤ wPair p k) ∨ (∀ k, wPair p k ≤ 0) := fun p => by
      by_cases hle : (ePair p).1.val ≤ (ePair p).2.val
      · left; intro k; dsimp only [wPair, rayZ]
        by_cases h1 : (ePair p).1.val ≤ k.val <;> by_cases h2 : (ePair p).2.val ≤ k.val
        · simp [h1, h2]
        · simp [h1, h2]
        · omega
        · simp [h1, h2]
      · right; intro k; dsimp only [wPair, rayZ]
        by_cases h1 : (ePair p).1.val ≤ k.val <;> by_cases h2 : (ePair p).2.val ≤ k.val
        · simp [h1, h2]
        · omega
        · simp [h1, h2]
        · simp [h1, h2]
    obtain ⟨B, hB_ne, hL_gt, hpos_w, hzero_w⟩ :=
      Distant22.partTwo (a - 1) (a * a) wPair hsign (2 * a) (n + C_gap) (by omega) ns hsup
    set L : ℕ := B.inf' hB_ne ns
    set s : ℕ := (Finset.univ \ B).sup ns
    let Bp : BType := ⟨B, hB_ne⟩
    have hpair_eval : ∀ i j : Fin a,
        ∑ k : Fin (a - 1), (rayZ k i - rayZ k j) * (ns k : ℤ) = p4.lam v i - p4.lam v j := fun i j => by
      rw [hlam_decomp v i, hlam_decomp v j, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hgap_B : ∀ i j : Fin a, wB Bp i > wB Bp j → (L : ℤ) ≤ p4.lam v i - p4.lam v j := fun i j hij => by
      let p := ePair.symm (i, j)
      have hp : ePair p = (i, j) := Equiv.apply_symm_apply _ _
      have hpos : 0 < ∑ k ∈ B, wPair p k := by
        dsimp only [wPair]; rw [hp, Finset.sum_sub_distrib]
        exact sub_pos.mpr hij
      have h1 := hpos_w p hpos
      dsimp only [wPair] at h1; rw [hp, hpair_eval i j] at h1; exact h1
    have hsame_B : ∀ i j : Fin a, wB Bp i = wB Bp j → |p4.lam v i - p4.lam v j| ≤ (a * s : ℤ) := fun i j hij => by
      let p := ePair.symm (i, j)
      have hp : ePair p = (i, j) := Equiv.apply_symm_apply _ _
      have hzero : ∑ k ∈ B, wPair p k = 0 := by
        dsimp only [wPair]; rw [hp, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hij
      have h1 := hzero_w p hzero
      dsimp only [wPair] at h1; rw [hp, hpair_eval i j] at h1
      have hsum_abs : ∑ k : Fin (a - 1), |rayZ k i - rayZ k j| ≤ (a : ℤ) := by
        calc ∑ k : Fin (a - 1), |rayZ k i - rayZ k j|
            ≤ ∑ _k : Fin (a - 1), (1 : ℤ) := Finset.sum_le_sum fun k _ => by
              dsimp only [rayZ]; split_ifs <;> norm_num
          _ = ((a - 1 : ℕ) : ℤ) := by simp
          _ ≤ (a : ℤ) := by omega
      have hs_nn : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg s
      calc |p4.lam v i - p4.lam v j| ≤ (s : ℤ) * ∑ k : Fin (a - 1), |rayZ k i - rayZ k j| := h1
        _ ≤ (s : ℤ) * (a : ℤ) := mul_le_mul_of_nonneg_left hsum_abs hs_nn
        _ = (a * s : ℤ) := by ring
    -- Prove `(p4.idx v, Bp)` is a `ValidPair` via `HcLargeDirectionsAndGlobalZeroAverage` Parts 1 & 2!
    have hvalid : ∀ Z ∈ tsupport (p4.tpl (p4.idx v) : M → ℂ),
        ∃ U : NB Bp, Matrix.trace (Z * (U : M)) ≠ 0 := by
      have hw_sq_pos : 0 < ∑ i : Fin a, ∑ j : Fin a, ((wB Bp i : ℝ) - (wB Bp j : ℝ)) ^ 2 := by
        obtain ⟨k₀, hk₀⟩ := hB_ne
        have hlt_w : wB Bp ⟨a - 1, by omega⟩ < wB Bp ⟨0, ha0⟩ := by
          dsimp only [wB]
          refine Finset.sum_lt_sum (fun k _ => by dsimp only [rayZ]; split_ifs <;> omega)
            ⟨k₀, hk₀, by
              dsimp only [rayZ]
              have hnot : ¬a - 1 ≤ k₀.val := by omega
              simp only [hnot, Nat.zero_le, ↓reduceIte]; norm_num⟩
        have hterm_pos : 0 < ((wB Bp ⟨0, ha0⟩ : ℝ) - (wB Bp ⟨a - 1, by omega⟩ : ℝ)) ^ 2 :=
          sq_pos_of_pos (by exact_mod_cast sub_pos.mpr hlt_w)
        have h1 : ((wB Bp ⟨0, ha0⟩ : ℝ) - (wB Bp ⟨a - 1, by omega⟩ : ℝ)) ^ 2 ≤
            ∑ j : Fin a, ((wB Bp ⟨0, ha0⟩ : ℝ) - (wB Bp j : ℝ)) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin a => ((wB Bp ⟨0, ha0⟩ : ℝ) - (wB Bp j : ℝ)) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ (⟨a - 1, by omega⟩ : Fin a))
        have h2 : (∑ j : Fin a, ((wB Bp ⟨0, ha0⟩ : ℝ) - (wB Bp j : ℝ)) ^ 2) ≤
            ∑ i : Fin a, ∑ j : Fin a, ((wB Bp i : ℝ) - (wB Bp j : ℝ)) ^ 2 :=
          Finset.single_le_sum
            (f := fun i : Fin a => ∑ j : Fin a, ((wB Bp i : ℝ) - (wB Bp j : ℝ)) ^ 2)
            (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ (⟨0, ha0⟩ : Fin a))
        linarith
      have h14p0 := Conjectures.EdgePublic.HcLargeDirectionsAndGlobalZeroAverage.{0, 0, 0}.1
        a (a - 1) rayR B (fun k => (ns k : ℝ)) (L : ℝ) (Nat.cast_nonneg L)
        (fun k => Nat.cast_nonneg _)
        (fun k hk => by exact_mod_cast Finset.inf'_le ns hk) hray_gram
      have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by
        have : 1 ≤ L := by omega
        exact_mod_cast this
      have hlam_eqR : (fun i : Fin a => ∑ k : Fin (a - 1), (ns k : ℝ) * rayR k i) =
          fun i => (p4.lam v i : ℝ) := funext fun i => by
        rw [hlam_decomp v i]; push_cast; rfl
      have hw_eqR : (fun i : Fin a => ∑ k ∈ B, rayR k i) = fun i => (wB Bp i : ℝ) := funext fun i => by
        dsimp only [wB, rayR]; push_cast; rfl
      have hinner_lt : (∑ i : Fin a, ∑ j : Fin a, ((wB Bp i : ℝ) - (wB Bp j : ℝ)) ^ 2) <
          2 * (∑ i : Fin a, ∑ j : Fin a, ((p4.lam v i - p4.lam v j : ℤ) : ℝ) * ((wB Bp i - wB Bp j : ℤ) : ℝ)) := by
        have h := h14p0.2 (by rw [hw_eqR]; simpa [sq] using hw_sq_pos) hL_ge1
        rw [hlam_eqR, hw_eqR] at h
        simpa [sq, Int.cast_sub] using h
      have h14p1 := Conjectures.EdgePublic.HcLargeDirectionsAndGlobalZeroAverage.{_, 0, 0}.2.1
        F a π m hπ0 hπ1 (p4.tpl (p4.idx v)) (p4.lam v) (wB Bp)
        (fun Z hZ => ⟨fun i j => by simpa using (p4.htpl_avoid v Z hZ).1 i j,
          fun w₀ hw₀ => (p4.htpl_avoid v Z hZ).2 w₀ (by
            have : (∑ i : Fin a, ∑ j : Fin a, (((p4.lam v i - w₀ i : ℤ) : ℝ) - ((p4.lam v j - w₀ j : ℤ) : ℝ)) ^ 2) =
                ∑ i : Fin a, ∑ j : Fin a, (((p4.lam v i - w₀ i) - (p4.lam v j - w₀ j) : ℤ) : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
            have h2 : (∑ i : Fin a, ∑ j : Fin a, ((p4.lam v i : ℝ) - (p4.lam v j : ℝ)) ^ 2) =
                ∑ i : Fin a, ∑ j : Fin a, ((p4.lam v i - p4.lam v j : ℤ) : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
            rw [← this, ← h2]; exact hw₀)⟩)
        hw_sq_pos hinner_lt
      intro Z hZ
      obtain ⟨U, hU_upper, hU_tr⟩ := h14p1 Z hZ
      exact ⟨⟨U, hU_upper⟩, hU_tr⟩
    -- Build `K_M ≤ M` and probability Haar measure `νK` from `eV.symm ⟨(p4.idx v, Bp), hvalid⟩`!
    let l₀ : Fin rV := eV.symm ⟨(p4.idx v, Bp), hvalid⟩
    have hl₀_eq : (eV l₀).val = (p4.idx v, Bp) := congrArg Subtype.val (Equiv.apply_symm_apply eV _)
    have h1_eq : (eV l₀).val.1 = p4.idx v := congrArg Prod.fst hl₀_eq
    have h2_eq : (eV l₀).val.2 = Bp := congrArg Prod.snd hl₀_eq
    let K_sub0 : AddSubgroup (NB Bp) :=
      { carrier := {U : NB Bp | ∀ i j, ‖(U : M) i j‖ ≤ ‖π‖ ^ (-(R_K : ℤ))}
        zero_mem' := fun _ _ => by
          change ‖(0 : F)‖ ≤ ‖π‖ ^ (-(R_K : ℤ))
          rw [norm_zero]; exact zpow_nonneg hπ0.le _, add_mem' := fun h1 h2 i j =>
          (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 i j) (h2 i j))
        neg_mem' := fun {U} h1 i j => by
          change ‖-(U : M) i j‖ ≤ ‖π‖ ^ (-(R_K : ℤ))
          rw [norm_neg]; exact h1 i j }
    have hK0_ball : ∀ U : NB Bp, U ∈ K_sub0 ↔ ∀ i j, ‖(U : M) i j‖ ≤ ‖π‖ ^ (-(R_K : ℤ)) :=
      fun _ => Iff.rfl
    have hK0_comp : IsCompact (K_sub0 : Set (NB Bp)) := by
      have hNB_closed : IsClosed (NB Bp : Set M) := by
        have h1 : (NB Bp : Set M) = ⋂ p : {p : Fin a × Fin a // wB Bp p.1 ≤ wB Bp p.2},
            {Z : M | Z p.val.1 p.val.2 = 0} := by
          ext Z
          change (∀ i j, wB Bp i ≤ wB Bp j → Z i j = 0) ↔ _
          simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, Prod.forall]
        rw [h1]
        exact isClosed_iInter fun p => isClosed_eq ((continuous_apply p.val.2).comp (continuous_apply p.val.1)) continuous_const
      have hball_eq : (fun U : NB Bp => (U : M)) '' (K_sub0 : Set (NB Bp)) =
          (NB Bp : Set M) ∩ ballM q (R_K : ℤ) := by
        ext Z
        simp only [Set.mem_image, SetLike.mem_coe, Set.mem_inter_iff, ballM]
        have hqR : q ^ ((R_K : ℤ) : ℝ) = ‖π‖ ^ (-(R_K : ℤ)) := by
          rw [hπq, inv_zpow, zpow_neg, inv_inv, Real.rpow_intCast]
        constructor
        · rintro ⟨U, hU, rfl⟩
          exact ⟨U.property, fun i j => by rw [hqR]; exact hU i j⟩
        · rintro ⟨hZNB, hZb⟩
          exact ⟨⟨Z, hZNB⟩, fun i j => by rw [← hqR]; exact hZb i j, rfl⟩
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, hball_eq]
      exact (isCompact_ballM (F := F) q (R_K : ℤ)).inter_left hNB_closed
    have hK0_nontriv : ∀ Z ∈ tsupport (p4.tpl (p4.idx v) : M → ℂ),
        ∃ U : K_sub0, ψ (Matrix.trace (Z * ((U : NB Bp) : M))) ≠ 1 := by
      intro Z hZ
      have hZ' : Z ∈ tsupport (p4.tpl (eV l₀).val.1 : M → ℂ) := h1_eq.symm ▸ hZ
      obtain ⟨U, hU_mem, hU_ne⟩ := hK_nontriv l₀ Z hZ'
      have hU_b : ∀ i j, ‖(U : M) i j‖ ≤ ‖π‖ ^ (-(R_K : ℤ)) := (hK_ball l₀ U).mp hU_mem
      have hU_NB : (U : M) ∈ NB Bp := fun i j hij => U.property i j (by rwa [h2_eq])
      exact ⟨⟨⟨(U : M), hU_NB⟩, hU_b⟩, hU_ne⟩
    let : CompactSpace K_sub0 := isCompact_iff_compactSpace.mp hK0_comp
    let : MeasurableSpace K_sub0 := borel K_sub0
    let : BorelSpace K_sub0 := ⟨rfl⟩
    let K_pos : TopologicalSpace.PositiveCompacts K_sub0 :=
      ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
    let μK0 : Measure K_sub0 := Measure.addHaarMeasure K_pos
    have hμK0_prob : IsProbabilityMeasure μK0 := ⟨Measure.addHaarMeasure_self (K₀ := K_pos)⟩
    have h14p3 := Conjectures.EdgePublic.HcLargeDirectionsAndGlobalZeroAverage.{0, 0, _}.2.2.2
      F a (NB Bp) K_sub0 μK0 ψ χ (p4.tpl (p4.idx v)) hK0_comp (p4.htpl_supp (p4.idx v))
      hψ_lc hψ0 hψ_add hχ hK0_nontriv
    -- Transport `K_sub0` to `K_M : AddSubgroup M` via the homeomorphism `K_sub0 ≃ₜ K_M`!
    let K_M : AddSubgroup M := K_sub0.map (NB Bp).subtype.toAddMonoidHom
    let embK : K_sub0 → K_M := fun U => ⟨((U : NB Bp) : M), ⟨U.val, U.property, rfl⟩⟩
    have hembK_cont : Continuous embK :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hKM_comp : IsCompact (K_M : Set M) := by
      have himg : (K_M : Set M) = (fun U : K_sub0 => ((U : NB Bp) : M)) '' Set.univ := by
        ext Z; simp [K_M]
      rw [himg]
      exact isCompact_univ.image (continuous_subtype_val.comp continuous_subtype_val)
    let : MeasurableSpace K_M := borel K_M
    let : BorelSpace K_M := ⟨rfl⟩
    let νK : Measure K_M := Measure.map embK μK0
    have hνK_prob : IsProbabilityMeasure νK := by
      refine ⟨?_⟩
      rw [Measure.map_apply hembK_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]
    let τ : M → ℂ := fun Y => W (p4.tpl (p4.idx v) * χ Y)
    have hτ_lc : IsLocallyConstant τ := by
      have h1 := Conjectures.EdgePublic.HcFiniteTestAveragesAndEscapingFrequency.{0, _, 0, 0, 0, 0, 0, 0}.2.1
        F a ψ χ hψ_lc hψ0 hψ_add hχ (p4.tpl (p4.idx v)) (p4.htpl_supp (p4.idx v))
      obtain ⟨_, _, _, hcov⟩ := h1
      exact (hcov ∅ isCompact_empty).choose_spec.choose_spec.choose_spec.2.2 W |>.1
    have hτ_zero : ∀ Y : M, (∫ U : K_M, τ (Y + (U : M)) ∂νK) = 0 := by
      intro Y
      have hcont_Y : Continuous (fun U : K_M => τ (Y + (U : M))) :=
        hτ_lc.continuous.comp (continuous_const.add continuous_subtype_val)
      rw [integral_map hembK_cont.measurable.aemeasurable hcont_Y.aestronglyMeasurable]
      exact (h14p3 Y).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2 W |>.2
    have hKM_spec : ∀ U ∈ K_M, (∀ i j, wB Bp i ≤ wB Bp j → U i j = 0) ∧ ∀ i j, ‖U i j‖ ≤ q ^ (R_K : ℝ) := by
      rintro U ⟨U₀, hU₀, rfl⟩
      refine ⟨U₀.property, fun i j => ?_⟩
      have h1 := (hK0_ball U₀).mp hU₀ i j
      have hqR : ‖π‖ ^ (-(R_K : ℤ)) = q ^ (R_K : ℝ) := by
        rw [hπq, inv_zpow, zpow_neg, inv_inv, zpow_natCast, Real.rpow_natCast]
      rwa [hqR] at h1
    have hL_B : 2 * a * (n + C₂_B Bp + s + 1) < L := by
      have hle : C₂_B Bp ≤ C_gap := Finset.le_sup (Finset.mem_univ Bp)
      have : 2 * a * (n + C₂_B Bp + s + 1) ≤ 2 * a * (n + C_gap + s + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hμO_right_inst : @Measure.IsMulRightInvariant (unitOSubgroup F a) p4.instM_O _ p4.μO :=
      @Measure.IsMulRightInvariant.mk (unitOSubgroup F a) p4.instM_O _ p4.μO p4.hμO_right
    have hzero := hvan_B Bp n s L (p4.lam v) hL_B hgap_B hsame_B
      p4.instM_O p4.instB_O p4.μO p4.hμO_haar hμO_right_inst
      K_M νK hνK_prob τ hKM_comp hτ_lc hKM_spec
      (fun Y V hV => congrArg W (p4.htpl_shift (p4.idx v) Y V hV))
      hτ_zero X (p4.hC_box X hX) hDX
      (fun k hk => p4.hK'_box _ (p4.heq55 hπ_ne W hWinv v k X hX hk))
    exact hne hzero
  -- Step 5: Deduce `c_stab`, `C_σ`, `c_loc`, stabilization, and local constancy!
  let c_stab : ℕ := a ^ 2 * (2 * a + 1) ^ (a - 1) * (C_gap + 2) + 1
  let C_σ : ℝ := universalSigma a * ((C_gap + 1 : ℕ) : ℝ)
  have hactive : ∀ (hπ_ne' : π ≠ 0) (_ : 1 < a) (W : LC →ₗ[ℂ] ℂ),
      (∀ A : Mˣ, ∀ f : LC, HasCompactSupport (f : M → ℂ) →
        ∀ f' : LC, (∀ Z, f' Z = f ((A : M) * Z * (↑A⁻¹ : M))) → W f' = W f) →
      ∀ (n : ℕ) (X : M), X ∈ C_fat → q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
      ∀ (v : ℕ),
        @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
          (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne' (p4.lam v))⁻¹ : M) *
            (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne' (p4.lam v) : M)))) ≠ 0 →
        (∀ k : Fin (a - 1), (p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩).toNat ≤ N_max n) ∧
        Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y v i - y v j : ℤ) : ℝ) ^ 2) ≤ ((c_stab * (n + 1) : ℕ) : ℝ) ∧
        (∑ i : Fin a, ∑ j ∈ Finset.univ.filter (fun j : Fin a => i < j),
          ((|p4.lam v i - p4.lam v j| : ℤ) : ℝ)) ≤ universalSigma a * (n : ℝ) + C_σ := by
    intro hπ_ne' _ W hWinv n X hX hDX v hne
    have hns := hactive_ns W hWinv n X hX hDX v hne
    have hdiff_le : ∀ i j : Fin a, (|p4.lam v i - p4.lam v j| : ℤ) ≤ (a : ℤ) * (N_max n : ℤ) := by
      intro i j
      have hlam_bound : ∀ l : Fin a, 0 ≤ p4.lam v l ∧ p4.lam v l ≤ (a : ℤ) * (N_max n : ℤ) := fun l => by
        rw [hlam_decomp v l]
        refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (Int.natCast_nonneg _) (by dsimp only [rayZ]; split_ifs <;> omega), ?_⟩
        calc ∑ k : Fin (a - 1), ((p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩).toNat : ℤ) * rayZ k l
            ≤ ∑ _k : Fin (a - 1), (N_max n : ℤ) := Finset.sum_le_sum fun k _ => by
              have h1 : ((p4.lam v ⟨k.val, by omega⟩ - p4.lam v ⟨k.val + 1, by omega⟩).toNat : ℤ) ≤ (N_max n : ℤ) :=
                by exact_mod_cast hns k
              dsimp only [rayZ]; split_ifs <;> linarith [Int.natCast_nonneg (N_max n)]
          _ = ((a - 1 : ℕ) : ℤ) * (N_max n : ℤ) := by simp
          _ ≤ (a : ℤ) * (N_max n : ℤ) := mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
      rw [abs_le]
      exact ⟨by linarith [(hlam_bound i).1, (hlam_bound j).2], by linarith [(hlam_bound i).2, (hlam_bound j).1]⟩
    refine ⟨hns, ?_, ?_⟩
    · have hN_le : N_max n ≤ (2 * a + 1) ^ (a - 1) * (C_gap + 2) * (n + 1) := by
        dsimp only [N_max]
        have : n + C_gap + 1 ≤ (C_gap + 2) * (n + 1) := by nlinarith
        nlinarith [Nat.mul_le_mul_left ((2 * a + 1) ^ (a - 1)) this]
      have hsq : ∑ i : Fin a, ∑ j : Fin a, ((y v i - y v j : ℤ) : ℝ) ^ 2 ≤ ((c_stab * (n + 1) : ℕ) : ℝ) ^ 2 := by
        rw [← p4.hlam_sq v]
        calc ∑ i : Fin a, ∑ j : Fin a, ((p4.lam v i - p4.lam v j : ℤ) : ℝ) ^ 2
            ≤ ∑ _i : Fin a, ∑ _j : Fin a, (((a : ℝ) * (N_max n : ℝ)) ^ 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                rw [← sq_abs]
                refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                have := hdiff_le i j; exact_mod_cast this
          _ = ((a * a * N_max n : ℕ) : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ((c_stab * (n + 1) : ℕ) : ℝ) ^ 2 := by
              refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
              have hnat : a * a * N_max n ≤ c_stab * (n + 1) := by
                have h1 : a * a * N_max n ≤ a ^ 2 * ((2 * a + 1) ^ (a - 1) * (C_gap + 2) * (n + 1)) := by
                  rw [sq]; exact Nat.mul_le_mul_left (a * a) hN_le
                dsimp only [c_stab]; nlinarith
              exact_mod_cast hnat
      exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hsq⟩
    · calc ∑ i : Fin a, ∑ j ∈ Finset.univ.filter (fun j : Fin a => i < j), ((|p4.lam v i - p4.lam v j| : ℤ) : ℝ)
          ≤ ∑ _i : Fin a, ∑ _j : Fin a, ((a : ℝ) * (N_max n : ℝ)) :=
            Finset.sum_le_sum fun i _ => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by exact_mod_cast abs_nonneg _).trans
              (Finset.sum_le_sum fun j _ => by exact_mod_cast hdiff_le i j)
        _ = (a : ℝ) ^ 3 * (N_max n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ universalSigma a * ((n : ℝ) + ((C_gap + 1 : ℕ) : ℝ)) := by
            unfold universalSigma N_max
            have hpow : ((2 * (a : ℝ) + 1) ^ (a - 1)) ≤ (2 * (a : ℝ) + 1) ^ a :=
              pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) (Nat.sub_le a 1)
            push_cast
            have h1 : (a : ℝ) ^ 3 * ((2 * (a : ℝ) + 1) ^ (a - 1) * ((n : ℝ) + (C_gap : ℝ) + 1)) ≤
                (a : ℝ) ^ 3 * ((2 * (a : ℝ) + 1) ^ a * ((n : ℝ) + (C_gap : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
            linarith
        _ = universalSigma a * (n : ℝ) + C_σ := by dsimp only [C_σ]; ring
  -- Stabilization!
  have hstab : ∀ (W : LC →ₗ[ℂ] ℂ),
      (∀ A : Mˣ, ∀ f : LC, HasCompactSupport (f : M → ℂ) →
        ∀ f' : LC, (∀ Z, f' Z = f ((A : M) * Z * (↑A⁻¹ : M))) → W f' = W f) →
      ∀ (n : ℕ) (X : M), X ∈ C_fat → q ^ (-(n : ℝ)) ≤ ‖discD X‖ →
      ∀ (H₁ H₂ : NNReal),
        ((c_stab * (n + 1) : ℕ) : ℝ) ≤ (H₁ : ℝ) → ((c_stab * (n + 1) : ℕ) : ℝ) ≤ (H₂ : ℝ) →
        W (p4.cut H₁ * χ X) = W (p4.cut H₂ * χ X) := by
    intro W hWinv n X hX hDX H₁ H₂ hH₁ hH₂
    rw [p4.heq54 hπ_ne W hWinv H₁ X, p4.heq54 hπ_ne W hWinv H₂ X]
    let H₀ : NNReal := ⟨((c_stab * (n + 1) : ℕ) : ℝ), Nat.cast_nonneg _⟩
    have hreduce : ∀ H : NNReal, ((c_stab * (n + 1) : ℕ) : ℝ) ≤ (H : ℝ) →
        (∑ v ∈ (hfin H).toFinset, @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
          (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
            (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M))))) =
        ∑ v ∈ (hfin H₀).toFinset, @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ p4.instM_O p4.μO
          (fun k => W (p4.tpl (p4.idx v) * χ ((↑(diagZpowUnit hπ_ne (p4.lam v))⁻¹ : M) *
            (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (p4.lam v) : M)))) := by
      intro H hH
      refine (Finset.sum_subset (fun v hv => ?_) (fun v _ hv_not => ?_)).symm
      · rw [Set.Finite.mem_toFinset] at hv ⊢; exact le_trans hv hH
      · by_contra hne
        have hht := (hactive hπ_ne ha W hWinv n X hX hDX v hne).2.1
        exact hv_not ((Set.Finite.mem_toFinset (hfin H₀)).mpr hht)
    rw [hreduce H₁ hH₁, hreduce H₂ hH₂]
  -- Local constancy via `p5a_local_constancy`!
  obtain ⟨c_loc, hc_loc, hloc⟩ :=
    p5a_local_constancy ha hq hπq hC_sub hC_fat p4 C_gap hactive_ns
  exact ⟨{
    C_gap := C_gap
    c_stab := c_stab
    hc_stab := by dsimp only [c_stab]; omega
    c_loc := c_loc
    hc_loc := hc_loc
    C_σ := C_σ
    hC_σ := by dsimp only [C_σ, universalSigma]; positivity
    hactive := hactive
    hstab := hstab
    hloc := hloc
  }⟩

end P5aMaster

end HcMatFourier
