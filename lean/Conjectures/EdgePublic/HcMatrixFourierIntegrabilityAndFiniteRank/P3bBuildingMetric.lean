import Conjectures.EdgePublic.HcFullIntrinsicNormMetricFourPoint
import Conjectures.EdgePublic.HcMatrixFourierIntegrabilityAndFiniteRank.P3aNormsAndBases

noncomputable section

open Filter Topology
open scoped Classical BigOperators NNReal

namespace HcMatFourier

/-! ### Module 3b: Bruhat-Tits CAT(0) space `BTNorm`, metric instantiation, and `ballBT` -/

section BTDefs

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]

abbrev NormRep (F : Type*) [NontriviallyNormedField F] (a : ℕ) :=
  (Matrix (Fin a) (Fin a) F)ˣ × (Fin a → ℝ)

def btRel {a : ℕ} (π : F) (p₁ p₂ : NormRep F a) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ v : Fin a → F, normAt π p₁.1 p₁.2 v = c * normAt π p₂.1 p₂.2 v

omit [IsUltrametricDist F] [ProperSpace F] in
lemma btRel_refl {a : ℕ} (π : F) (p : NormRep F a) : btRel π p p :=
  ⟨1, zero_lt_one, fun v => by rw [one_mul]⟩

omit [IsUltrametricDist F] [ProperSpace F] in
lemma btRel_symm {a : ℕ} (π : F) {p₁ p₂ : NormRep F a} (h : btRel π p₁ p₂) : btRel π p₂ p₁ := by
  obtain ⟨c, hc, hEq⟩ := h
  exact ⟨c⁻¹, inv_pos.mpr hc, fun v => by rw [hEq v, inv_mul_cancel_left₀ hc.ne']⟩

omit [IsUltrametricDist F] [ProperSpace F] in
lemma btRel_trans {a : ℕ} (π : F) {p₁ p₂ p₃ : NormRep F a}
    (h₁₂ : btRel π p₁ p₂) (h₂₃ : btRel π p₂ p₃) : btRel π p₁ p₃ := by
  obtain ⟨c₁, hc₁, h1⟩ := h₁₂
  obtain ⟨c₂, hc₂, h2⟩ := h₂₃
  exact ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun v => by rw [h1 v, h2 v, mul_assoc]⟩

def btSetoid {a : ℕ} (π : F) : Setoid (NormRep F a) where
  r := btRel π
  iseqv := ⟨btRel_refl π, btRel_symm π, btRel_trans π⟩

def BTNorm {F : Type*} [NontriviallyNormedField F] {a : ℕ} (π : F) : Type _ :=
  @Quotient (NormRep F a) (btSetoid π)

def btP {a : ℕ} (π : F) (A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℝ) :
    BTNorm (a := a) π :=
  @Quotient.mk (NormRep F a) (btSetoid π) (A, y)

omit [IsUltrametricDist F] [ProperSpace F] in
lemma btP_eq_iff {a : ℕ} (π : F) (A B : (Matrix (Fin a) (Fin a) F)ˣ) (y z : Fin a → ℝ) :
    btP π A y = btP π B z ↔
      ∃ c : ℝ, 0 < c ∧ ∀ v, normAt π A y v = c * normAt π B z v := by
  let : Setoid (NormRep F a) := btSetoid π
  exact Quotient.eq

instance btMulAction {a : ℕ} (π : F) :
    MulAction (Matrix (Fin a) (Fin a) F)ˣ (BTNorm (a := a) π) where
  smul g x :=
    @Quotient.liftOn (NormRep F a) _ (btSetoid π) x (fun p => btP π (g * p.1) p.2)
      (fun p₁ p₂ ⟨c, hc, h⟩ => by
        rw [btP_eq_iff]
        refine ⟨c, hc, fun v => ?_⟩
        have h1 : normAt π (g * p₁.1) p₁.2 v = normAt π p₁.1 p₁.2 ((↑g⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) := by
          have := normAt_mul_left π g p₁.1 p₁.2 ((↑g⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v)
          rwa [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this
        have h2 : normAt π (g * p₂.1) p₂.2 v = normAt π p₂.1 p₂.2 ((↑g⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v) := by
          have := normAt_mul_left π g p₂.1 p₂.2 ((↑g⁻¹ : Matrix (Fin a) (Fin a) F).mulVec v)
          rwa [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this
        rw [h1, h2, h])
  one_smul x := by
    let : Setoid (NormRep F a) := btSetoid π
    refine Quotient.inductionOn x fun ⟨A, y⟩ => ?_
    change btP π (1 * A) y = btP π A y
    rw [one_mul]
  mul_smul g₁ g₂ x := by
    let : Setoid (NormRep F a) := btSetoid π
    refine Quotient.inductionOn x fun ⟨A, y⟩ => ?_
    change btP π (g₁ * g₂ * A) y = btP π (g₁ * (g₂ * A)) y
    rw [mul_assoc]

omit [IsUltrametricDist F] [ProperSpace F] in
lemma bt_smul_P {a : ℕ} (π : F) (g A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℝ) :
    g • btP π A y = btP π (g * A) y := rfl

omit [IsUltrametricDist F] [ProperSpace F] in
lemma btP_add_const {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℝ) (c : ℝ) :
    btP π A (fun i => y i + c) = btP π A y := by
  rw [btP_eq_iff]
  exact ⟨‖π‖ ^ c, Real.rpow_pos_of_pos hπ0 _, fun v => normAt_add_const hπ0 A y c v⟩

omit [ProperSpace F] in
lemma btP_unitO_right {a : ℕ} (π : F) (A u : (Matrix (Fin a) (Fin a) F)ˣ) (hu : unitO u) :
    btP π (A * u) (fun _ => 0) = btP π A (fun _ => 0) := by
  rw [btP_eq_iff]
  exact ⟨1, zero_lt_one, fun v => by rw [one_mul]; exact normAt_unitO_right π A u hu v⟩

omit [IsUltrametricDist F] [ProperSpace F] in
lemma btP_diag_right {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (y : Fin a → ℤ)
    (d : (Matrix (Fin a) (Fin a) F)ˣ)
    (hd : (d : Matrix (Fin a) (Fin a) F) = Matrix.diagonal (fun i => π ^ (y i))) :
    btP π (A * d) (fun _ => 0) = btP π A (fun i => -((y i : ℤ) : ℝ)) := by
  rw [btP_eq_iff]
  exact ⟨1, zero_lt_one, fun v => by rw [one_mul]; exact normAt_diag_right hπ0 A y d hd v⟩

/-- Helper: cardinality of `{i : Fin a | i.val < k}` equals `k` when `k ≤ a`. -/
lemma card_filter_lt {a k : ℕ} (hk : k ≤ a) :
    (Finset.univ.filter (fun i : Fin a => i.val < k)).card = k := by
  let emb : Fin k → Fin a := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  have hemb_inj : Function.Injective emb := fun x y h =>
    Fin.ext (congrArg (Fin.val : Fin a → ℕ) h)
  have himg : Finset.univ.filter (fun i : Fin a => i.val < k) = Finset.univ.image emb := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb, Fin.ext_iff]
    exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
  rw [himg, Finset.card_image_of_injective Finset.univ hemb_inj, Finset.card_univ, Fintype.card_fin]

/-- Helper: sorted antitone rearrangement of a real tuple `d : Fin a → ℝ`! -/
lemma exists_antitone_perm {a : ℕ} (d : Fin a → ℝ) :
    ∃ σ : Equiv.Perm (Fin a), Antitone (fun i => d (σ i)) := by
  induction a with
  | zero => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1))) d
      Finset.univ_nonempty
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
    let d' : Fin m → ℝ := fun k => d (τ k.succ)
    obtain ⟨σ', hσ'⟩ := ih d'
    let σLift : Equiv.Perm (Fin (m + 1)) :=
      { toFun := Fin.cases 0 (fun k => (σ' k).succ)
        invFun := Fin.cases 0 (fun k => (σ'.symm k).succ)
        left_inv := fun i => Fin.cases rfl (fun k => by simp) i
        right_inv := fun i => Fin.cases rfl (fun k => by simp) i }
    refine ⟨σLift.trans τ, fun i j hij => ?_⟩
    revert hij
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · intro _; exact le_rfl
    · intro _
      change d (τ (σLift j'.succ)) ≤ d (τ (σLift 0))
      have h0 : τ (σLift 0) = i₀ := by simp [σLift, τ]
      rw [h0]; exact hi₀_max _ (Finset.mem_univ _)
    · intro h; exact absurd h (Nat.not_succ_le_zero i'.val)
    · intro h
      have hle : i' ≤ j' := Fin.succ_le_succ_iff.mp h
      change d' (σ' j') ≤ d' (σ' i')
      exact hσ' hle

/-- For an antitone function `f : Fin a → ℝ`, the maximum `k`-subset sum is the initial sum! -/
lemma max_k_sum_eq_prefix {a : ℕ} {f : Fin a → ℝ} (hf : Antitone f) {k : ℕ} (hk : k ≤ a) :
    ∀ I : Finset (Fin a), I.card = k →
      ∑ i ∈ I, f i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k), f i := by
  intro I hI
  let P : Finset (Fin a) := Finset.univ.filter (fun i : Fin a => i.val < k)
  have hP_card : P.card = k := card_filter_lt hk
  have hsplit_I : ∑ i ∈ I, f i = (∑ i ∈ I \ P, f i) + ∑ i ∈ I ∩ P, f i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I P), Finset.sdiff_union_inter]
  have hsplit_P : ∑ i ∈ P, f i = (∑ i ∈ P \ I, f i) + ∑ i ∈ I ∩ P, f i := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter P I), Finset.sdiff_union_inter]
  rw [hsplit_I, hsplit_P]
  refine add_le_add ?_ le_rfl
  have hcard_eq : (I \ P).card = (P \ I).card := by
    have h1 := Finset.card_sdiff_add_card_inter I P
    have h2 := Finset.card_sdiff_add_card_inter P I
    rw [Finset.inter_comm] at h2
    omega
  by_cases hemp : (I \ P).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hemp
    have hi₀_ge : k ≤ i₀.val := by
      have hnotP : i₀ ∉ P := (Finset.mem_sdiff.mp hi₀).2
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotP
      exact hnotP
    have hle_all : ∀ x ∈ I \ P, ∀ y ∈ P \ I, f x ≤ f y := fun x hx y hy => by
      have hx_ge : k ≤ x.val := by
        have h := (Finset.mem_sdiff.mp hx).2
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h; exact h
      have hy_lt : y.val < k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
      exact hf (le_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le hy_lt hx_ge)))
    have hPne : (P \ I).Nonempty := Finset.card_pos.mp (hcard_eq ▸ Finset.card_pos.mpr ⟨i₀, hi₀⟩)
    obtain ⟨y_min, hy_min, hy_le⟩ := Finset.exists_min_image (P \ I) f hPne
    calc ∑ x ∈ I \ P, f x
        ≤ ∑ _x ∈ I \ P, f y_min := Finset.sum_le_sum fun x hx => hle_all x hx y_min hy_min
      _ = ((I \ P).card : ℝ) * f y_min := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((P \ I).card : ℝ) * f y_min := by rw [hcard_eq]
      _ = ∑ _y ∈ P \ I, f y_min := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ P \ I, f y := Finset.sum_le_sum fun y hy => hy_le y hy
  · have h1 : I \ P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have h2 : P \ I = ∅ := Finset.card_eq_zero.mp (by rw [← hcard_eq, h1, Finset.card_empty])
    rw [h1, h2, Finset.sum_empty]

end BTDefs

/-! #### Intrinsic `btS`, `btSeg`, piecewise linearity, and CAT(0) MetricSpace on `BTNorm` -/

section BTMetric

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]

lemma ratioM_pos {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (A B : (Matrix (Fin a) (Fin a) F)ˣ) (y z : Fin a → ℝ) {k : ℕ} (hk : k ≤ a) :
    0 < ratioM π A y B z k := by
  obtain ⟨h₀, D, _, uA, uB, _, hA, hB⟩ :=
    exists_perturbed_common_basis hπ0 hπ1 A B y z (fun _ => 0)
  have hB0 : ∀ v, normAt π B z v = normAt π D uB v := fun v => by
    simpa using hB 0 le_rfl (by linarith) v
  have hEq : ratioM π A y B z k = ratioM π D uA D uB k := by
    have h := ratioM_eq_of_normAt_smul hπ0 A D B D y uA z uB zero_lt_one zero_lt_one
      (fun v => by rw [one_mul]; exact hA v) (fun v => by rw [one_mul]; exact hB0 v) k
    simpa using h
  rw [hEq, ratioM_same_basis hπ0]
  let P : Finset (Fin a) := Finset.univ.filter (fun i : Fin a => i.val < k)
  have hP_card : P.card = k := card_filter_lt hk
  have hpos : 0 < ∏ i ∈ P, ‖π‖ ^ (uB i - uA i) :=
    Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ0 _
  have hle := norm_le_pi_norm
    (fun I : {I : Finset (Fin a) // I.card = k} => ∏ i ∈ I.1, ‖π‖ ^ (uB i - uA i)) ⟨P, hP_card⟩
  rw [Real.norm_of_nonneg hpos.le] at hle
  exact lt_of_lt_of_le hpos hle

def btSRaw {a : ℕ} (π : F) (p₁ p₂ : NormRep F a) (k : ℕ) : ℝ :=
  (Real.log (ratioM π p₁.1 p₁.2 p₂.1 p₂.2 k) -
    ((k : ℝ) / (a : ℝ)) * Real.log (ratioM π p₁.1 p₁.2 p₂.1 p₂.2 a)) / Real.log ‖π‖⁻¹

lemma btSRaw_wd {a : ℕ} {π : F} (ha : 0 < a) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    {p₁ p₁' p₂ p₂' : NormRep F a} (h₁ : btRel π p₁ p₁') (h₂ : btRel π p₂ p₂')
    {k : ℕ} (hk : k ≤ a) :
    btSRaw π p₁ p₂ k = btSRaw π p₁' p₂' k := by
  obtain ⟨c₁, hc₁, hA⟩ := h₁
  obtain ⟨c₂, hc₂, hB⟩ := h₂
  have hq_pos : 0 < c₂ / c₁ := div_pos hc₂ hc₁
  have hrk : ratioM π p₁.1 p₁.2 p₂.1 p₂.2 k = (c₂ / c₁) ^ k * ratioM π p₁'.1 p₁'.2 p₂'.1 p₂'.2 k :=
    ratioM_eq_of_normAt_smul hπ0 p₁.1 p₁'.1 p₂.1 p₂'.1 p₁.2 p₁'.2 p₂.2 p₂'.2 hc₁ hc₂ hA hB k
  have hra : ratioM π p₁.1 p₁.2 p₂.1 p₂.2 a = (c₂ / c₁) ^ a * ratioM π p₁'.1 p₁'.2 p₂'.1 p₂'.2 a :=
    ratioM_eq_of_normAt_smul hπ0 p₁.1 p₁'.1 p₂.1 p₂'.1 p₁.2 p₁'.2 p₂.2 p₂'.2 hc₁ hc₂ hA hB a
  have hpk : 0 < ratioM π p₁'.1 p₁'.2 p₂'.1 p₂'.2 k := ratioM_pos hπ0 hπ1 _ _ _ _ hk
  have hpa : 0 < ratioM π p₁'.1 p₁'.2 p₂'.1 p₂'.2 a := ratioM_pos hπ0 hπ1 _ _ _ _ le_rfl
  unfold btSRaw
  rw [hrk, hra, Real.log_mul (pow_pos hq_pos k).ne' hpk.ne',
    Real.log_mul (pow_pos hq_pos a).ne' hpa.ne', Real.log_pow, Real.log_pow]
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  congr 1; field_simp [ha_ne]; ring

def btS {a : ℕ} {π : F} (ha : 0 < a) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (x y : BTNorm (a := a) π) (k : ℕ) : ℝ :=
  if hk : k ≤ a then
    @Quotient.liftOn₂ (NormRep F a) (NormRep F a) _ (btSetoid π) (btSetoid π) x y
      (fun p₁ p₂ => btSRaw π p₁ p₂ k)
      (fun _ _ _ _ h₁ h₂ => btSRaw_wd ha hπ0 hπ1 h₁ h₂ hk)
  else 0

lemma btS_P {a : ℕ} {π : F} (ha : 0 < a) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (A B : (Matrix (Fin a) (Fin a) F)ˣ) (y z : Fin a → ℝ) {k : ℕ} (hk : k ≤ a) :
    btS ha hπ0 hπ1 (btP π A y) (btP π B z) k = btSRaw π (A, y) (B, z) k := by
  simp [btS, hk, btP]

/-- Exact formula for `btS` in a common adapted basis `(E, y)` and `(E, z)`! -/
lemma btS_same_basis {a : ℕ} {π : F} (ha : 0 < a) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (E : (Matrix (Fin a) (Fin a) F)ˣ) (y z : Fin a → ℝ) {k : ℕ} (hk : k ≤ a)
    (σ : Equiv.Perm (Fin a)) (hσ : Antitone (fun i => y (σ i) - z (σ i))) :
    btS ha hπ0 hπ1 (btP π E y) (btP π E z) k =
      (∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k),
        ((y (σ i) - z (σ i)) - (∑ l : Fin a, (y l - z l)) / (a : ℝ))) := by
  have hq : 1 < ‖π‖⁻¹ := (one_lt_inv₀ hπ0).mpr hπ1
  have hq_pos : 0 < ‖π‖⁻¹ := inv_pos.mpr hπ0
  have hlogq : 0 < Real.log ‖π‖⁻¹ := Real.log_pos hq
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [btS_P ha hπ0 hπ1 E E y z hk]
  unfold btSRaw
  -- Compute `Real.log (ratioM E y E z k) / Real.log ‖π‖⁻¹`!
  let P : Finset (Fin a) := Finset.univ.filter (fun i : Fin a => i.val < k)
  have hP_card : P.card = k := card_filter_lt hk
  have hratio_k : ratioM π E y E z k = ‖π‖⁻¹ ^ (∑ i ∈ P, (y (σ i) - z (σ i))) := by
    rw [ratioM_same_basis hπ0]
    have hpow_I : ∀ I : Finset (Fin a),
        (∏ i ∈ I, ‖π‖ ^ (z i - y i)) = ‖π‖⁻¹ ^ (∑ i ∈ I, (y i - z i)) := fun I => by
      have h1 : ∀ i ∈ I, ‖π‖ ^ (z i - y i) = ‖π‖⁻¹ ^ (y i - z i) := fun i _ => by
        rw [Real.inv_rpow hπ0.le, ← Real.rpow_neg hπ0.le]; congr 1; ring
      rw [Finset.prod_congr rfl h1, ← Real.rpow_sum_of_pos hq_pos]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hq_pos.le _)]
      intro I
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg hπ0.le _), hpow_I]
      refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
      let I' : Finset (Fin a) := I.1.map σ.symm.toEmbedding
      have hI'_card : I'.card = k := by simp [I', I.2]
      have hsum_eq : ∑ i ∈ I.1, (y i - z i) = ∑ i ∈ I', (y (σ i) - z (σ i)) := by
        simp [I', Finset.sum_map]
      rw [hsum_eq]
      exact max_k_sum_eq_prefix hσ hk I' hI'_card
    · let I₀ : {I : Finset (Fin a) // I.card = k} := ⟨P.map σ.toEmbedding, by simp [hP_card]⟩
      have hle := norm_le_pi_norm
        (fun I : {I : Finset (Fin a) // I.card = k} => ∏ i ∈ I.1, ‖π‖ ^ (z i - y i)) I₀
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg hπ0.le _),
        hpow_I] at hle
      simpa [I₀, Finset.sum_map] using hle
  have hratio_a : ratioM π E y E z a = ‖π‖⁻¹ ^ (∑ l : Fin a, (y l - z l)) := by
    rw [ratioM_top hπ0, Units.inv_mul, Matrix.det_one, norm_one, one_mul, ← Finset.prod_div_distrib]
    have h1 : ∀ l : Fin a, ‖π‖ ^ (z l) / ‖π‖ ^ (y l) = ‖π‖⁻¹ ^ (y l - z l) := fun l => by
      rw [← Real.rpow_sub hπ0, Real.inv_rpow hπ0.le, ← Real.rpow_neg hπ0.le]; congr 1; ring
    rw [Finset.prod_congr rfl (fun l _ => h1 l), ← Real.rpow_sum_of_pos hq_pos]
  rw [hratio_k, hratio_a, Real.log_rpow hq_pos, Real.log_rpow hq_pos]
  change ((∑ i ∈ P, (y (σ i) - z (σ i))) * Real.log ‖π‖⁻¹ -
    (k : ℝ) / (a : ℝ) * ((∑ l : Fin a, (y l - z l)) * Real.log ‖π‖⁻¹)) / Real.log ‖π‖⁻¹ =
    ∑ i ∈ P, ((y (σ i) - z (σ i)) - (∑ l : Fin a, (y l - z l)) / (a : ℝ))
  conv_rhs => rw [Finset.sum_sub_distrib, Finset.sum_const, hP_card, nsmul_eq_mul]
  rw [sub_div, mul_div_cancel_right₀ _ hlogq.ne', ← mul_assoc, mul_div_cancel_right₀ _ hlogq.ne']
  ring

/-- Definition of the apartment segment `btSeg x y t` via a chosen common adapted basis! -/
def btSeg {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (x y : BTNorm (a := a) π) (t : ℝ) : BTNorm (a := a) π :=
  letI : Setoid (NormRep F a) := btSetoid π
  let rx := Quotient.out x
  let ry := Quotient.out y
  let hex := exists_perturbed_common_basis hπ0 hπ1 rx.1 ry.1 rx.2 ry.2 (fun _ => 0)
  let D := hex.choose_spec.choose
  let uA := hex.choose_spec.choose_spec.choose_spec.choose
  let uB := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  btP π D (fun i => (1 - t) * uA i + t * uB i)

lemma btSeg_spec {a : ℕ} {π : F} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (x y : BTNorm (a := a) π) :
    ∃ (D : (Matrix (Fin a) (Fin a) F)ˣ) (uA uB : Fin a → ℝ),
      x = btP π D uA ∧ y = btP π D uB ∧
      ∀ t : ℝ, btSeg hπ0 hπ1 x y t = btP π D (fun i => (1 - t) * uA i + t * uB i) := by
  let : Setoid (NormRep F a) := btSetoid π
  set rx := Quotient.out x
  set ry := Quotient.out y
  set hex := exists_perturbed_common_basis hπ0 hπ1 rx.1 ry.1 rx.2 ry.2 (fun _ => 0)
  set h₀ := hex.choose
  set D := hex.choose_spec.choose
  set perm := hex.choose_spec.choose_spec.choose
  set uA := hex.choose_spec.choose_spec.choose_spec.choose
  set uB := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨D, uA, uB, ?_, ?_, fun _ => rfl⟩
  · have hx : x = btP π rx.1 rx.2 := (Quotient.out_eq x).symm
    rw [hx, btP_eq_iff]
    exact ⟨1, zero_lt_one, fun v => by rw [one_mul]; exact hspec.2.1 v⟩
  · have hy : y = btP π ry.1 ry.2 := (Quotient.out_eq y).symm
    rw [hy, btP_eq_iff]
    refine ⟨1, zero_lt_one, fun v => ?_⟩
    rw [one_mul]
    have h0 := hspec.2.2 0 le_rfl hspec.1.le v
    have h1 : (fun i => ry.2 i - (0 : ℝ) * 0) = ry.2 := funext fun i => by ring
    have h2 : (fun i => uB i - (0 : ℝ) * 0) = uB := funext fun i => by ring
    change normAt π ry.1 (fun i => ry.2 i - (0 : ℝ) * 0) v =
      normAt π D (fun i => uB i - (0 : ℝ) * 0) v at h0
    rwa [h1, h2] at h0

/-- Helper: on any open subinterval `(t_lo, t_hi)` where `u B (seg A C t)` is affine with slope `β`,
the squared speed `∑ j, (β j)^2` equals `δ A C`! -/
private lemma bt_vel_slope {a : ℕ} {π : F} (ha : 0 < a) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (D E : (Matrix (Fin a) (Fin a) F)ˣ) (w y z : Fin a → ℝ)
    {t_lo t_hi : ℝ} (hlt : t_lo < t_hi) (α β : Fin a → ℝ)
    (haff : ∀ t : ℝ, t_lo ≤ t → t ≤ t_hi → ∀ j : Fin a,
      btS ha hπ0 hπ1 (btP π D w) (btP π E (fun i => (1 - t) * y i + t * z i)) (j.val + 1) -
      btS ha hπ0 hπ1 (btP π D w) (btP π E (fun i => (1 - t) * y i + t * z i)) j.val =
        α j + t * β j) :
    ∑ j : Fin a, (β j) ^ 2 =
      ∑ j : Fin a,
        (btS ha hπ0 hπ1 (btP π E y) (btP π E z) (j.val + 1) -
         btS ha hπ0 hπ1 (btP π E y) (btP π E z) j.val) ^ 2 := by
  let S := btS ha hπ0 hπ1
  let t_mid : ℝ := (t_lo + t_hi) / 2
  have ht_lo : t_lo < t_mid := by dsimp [t_mid]; linarith
  have ht_hi : t_mid < t_hi := by dsimp [t_mid]; linarith
  let y_mid : Fin a → ℝ := fun l => (1 - t_mid) * y l + t_mid * z l
  let s_dir : Fin a → ℝ := fun l => y l - z l
  obtain ⟨h₀, D', perm, uA, uE, hh₀_pos, hD'_A, hD'_E⟩ :=
    exists_perturbed_common_basis hπ0 hπ1 D E w y_mid s_dir
  let diff0 : Fin a → ℝ := fun l => uA l - uE l
  let slope0 : Fin a → ℝ := fun l => s_dir (perm l)
  let posCross : Finset ℝ :=
    ((Finset.univ : Finset (Fin a × Fin a)).filter (fun lr => slope0 lr.1 ≠ slope0 lr.2)).image
      (fun lr => (diff0 lr.2 - diff0 lr.1) / (slope0 lr.1 - slope0 lr.2)) |>.filter (fun h => 0 < h)
  let h_cap : ℝ := min h₀ ((t_hi - t_mid) / 2)
  have hh_cap_pos : 0 < h_cap := lt_min hh₀_pos (by linarith)
  let h_max : ℝ := if hne : posCross.Nonempty then min h_cap (posCross.min' hne / 2) else h_cap
  have hh_max_pos : 0 < h_max := by
    dsimp [h_max]
    split_ifs with hne
    · refine lt_min hh_cap_pos (div_pos ?_ two_pos)
      exact (Finset.mem_filter.mp (Finset.min'_mem posCross hne)).2
    · exact hh_cap_pos
  have hh_max_le_cap : h_max ≤ h_cap := by
    dsimp [h_max]; split_ifs with hne; exact min_le_left _ _; exact le_rfl
  have hh_max_no_cross : ∀ l r : Fin a, ∀ h : ℝ, 0 < h → h ≤ h_max →
      slope0 l ≠ slope0 r → diff0 l + h * slope0 l ≠ diff0 r + h * slope0 r := by
    intro l r h hh0 hhle hne heq
    have hval : h = (diff0 r - diff0 l) / (slope0 l - slope0 r) := by
      rw [eq_div_iff (sub_ne_zero.mpr hne)]; linarith
    have hmem : h ∈ posCross := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(l, r), ?_, hval.symm⟩, hh0⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hne_pc : posCross.Nonempty := ⟨h, hmem⟩
    have hmin_le : posCross.min' hne_pc ≤ h := Finset.min'_le posCross h hmem
    have hle_half : h ≤ posCross.min' hne_pc / 2 := by
      have : h_max ≤ posCross.min' hne_pc / 2 := by
        dsimp [h_max]; simp only [hne_pc, ↓reduceDIte]; exact min_le_right _ _
      exact hhle.trans this
    have hmin_pos : 0 < posCross.min' hne_pc :=
      (Finset.mem_filter.mp (Finset.min'_mem posCross hne_pc)).2
    linarith
  obtain ⟨σ, hσ_top⟩ := exists_antitone_perm (fun l => diff0 l + h_max * slope0 l)
  have hσ_half : Antitone (fun j => diff0 (σ j) + (h_max / 2) * slope0 (σ j)) := by
    intro j₁ j₂ hj
    have htop : diff0 (σ j₂) + h_max * slope0 (σ j₂) ≤ diff0 (σ j₁) + h_max * slope0 (σ j₁) :=
      hσ_top hj
    by_contra hlt'; push Not at hlt'
    have hne_sl : slope0 (σ j₁) ≠ slope0 (σ j₂) := fun heq => by rw [heq] at htop hlt'; linarith
    let h_c : ℝ := (diff0 (σ j₂) - diff0 (σ j₁)) / (slope0 (σ j₁) - slope0 (σ j₂))
    have hc_eq : diff0 (σ j₁) + h_c * slope0 (σ j₁) = diff0 (σ j₂) + h_c * slope0 (σ j₂) := by
      dsimp [h_c]; field_simp [sub_ne_zero.mpr hne_sl]; ring
    have hc_in : h_max / 2 < h_c ∧ h_c ≤ h_max := by
      rcases lt_or_gt_of_ne hne_sl with hsl | hsl
      · have hpos : 0 < slope0 (σ j₂) - slope0 (σ j₁) := sub_pos.mpr hsl
        nlinarith
      · have hpos : 0 < slope0 (σ j₁) - slope0 (σ j₂) := sub_pos.mpr hsl
        constructor <;> nlinarith
    exact hh_max_no_cross (σ j₁) (σ j₂) h_c (lt_trans (div_pos hh_max_pos two_pos) hc_in.1)
      hc_in.2 hne_sl hc_eq
  have hu_at : ∀ (h : ℝ), 0 ≤ h → h ≤ h_max →
      Antitone (fun j => diff0 (σ j) + h * slope0 (σ j)) →
      ∀ j : Fin a,
        S (btP π D w) (btP π E (fun i => (1 - (t_mid + h)) * y i + (t_mid + h) * z i)) (j.val + 1) -
        S (btP π D w) (btP π E (fun i => (1 - (t_mid + h)) * y i + (t_mid + h) * z i)) j.val =
          (diff0 (σ j) + h * slope0 (σ j)) -
            (∑ l : Fin a, (diff0 l + h * slope0 l)) / (a : ℝ) := by
    intro h hh0 hhle hanti j
    have hB_D' : btP π D w = btP π D' uA := by
      rw [btP_eq_iff]; exact ⟨1, zero_lt_one, fun v => by rw [one_mul]; exact hD'_A v⟩
    have hseg_D' : btP π E (fun i => (1 - (t_mid + h)) * y i + (t_mid + h) * z i) =
        btP π D' (fun l => uE l - h * s_dir (perm l)) := by
      rw [btP_eq_iff]
      refine ⟨1, zero_lt_one, fun v => ?_⟩
      rw [one_mul]
      have hlin_y : (fun l => (1 - (t_mid + h)) * y l + (t_mid + h) * z l) =
          fun l => y_mid l - h * s_dir l := funext fun l => by dsimp [y_mid, s_dir]; ring
      rw [hlin_y]
      exact hD'_E h hh0 (hhle.trans (hh_max_le_cap.trans (min_le_left _ _))) v
    have hdiff_eq : ∀ l, uA l - (uE l - h * s_dir (perm l)) = diff0 l + h * slope0 l := fun l => by
      dsimp [diff0, slope0]; ring
    have hS1 := btS_same_basis ha hπ0 hπ1 D' uA (fun l => uE l - h * s_dir (perm l))
      j.isLt σ (by simpa only [hdiff_eq] using hanti)
    have hS0 := btS_same_basis ha hπ0 hπ1 D' uA (fun l => uE l - h * s_dir (perm l))
      j.isLt.le σ (by simpa only [hdiff_eq] using hanti)
    dsimp only [S]
    rw [hB_D', hseg_D', hS1, hS0]
    simp_rw [hdiff_eq]
    have hfilt : (Finset.univ.filter (fun l : Fin a => l.val < j.val + 1)) =
        insert j (Finset.univ.filter (fun l : Fin a => l.val < j.val)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]
  have hhalf_in : t_lo ≤ t_mid + h_max / 2 ∧ t_mid + h_max / 2 ≤ t_hi :=
    ⟨by linarith, by linarith [hh_max_le_cap.trans (min_le_right h₀ _)]⟩
  have htop_in : t_lo ≤ t_mid + h_max ∧ t_mid + h_max ≤ t_hi :=
    ⟨by linarith, by linarith [hh_max_le_cap.trans (min_le_right h₀ _)]⟩
  have hβ_eq : ∀ j : Fin a, β j = slope0 (σ j) - (∑ l : Fin a, slope0 l) / (a : ℝ) := fun j => by
    have h1 := (haff (t_mid + h_max / 2) hhalf_in.1 hhalf_in.2 j).symm.trans
      (hu_at (h_max / 2) (div_pos hh_max_pos two_pos).le (by linarith) hσ_half j)
    have h2 := (haff (t_mid + h_max) htop_in.1 htop_in.2 j).symm.trans
      (hu_at h_max hh_max_pos.le le_rfl hσ_top j)
    have hsum_split : ∀ h : ℝ, (∑ l : Fin a, (diff0 l + h * slope0 l)) / (a : ℝ) =
        (∑ l : Fin a, diff0 l) / (a : ℝ) + h * ((∑ l : Fin a, slope0 l) / (a : ℝ)) := fun h => by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
    rw [hsum_split] at h1 h2
    have hsub : (h_max / 2) * β j = (h_max / 2) * (slope0 (σ j) - (∑ l : Fin a, slope0 l) / (a : ℝ)) := by
      linarith
    exact mul_left_cancel₀ (div_pos hh_max_pos two_pos).ne' hsub
  obtain ⟨σ₀, hσ₀⟩ := exists_antitone_perm s_dir
  have huAC : ∀ j : Fin a,
      S (btP π E y) (btP π E z) (j.val + 1) - S (btP π E y) (btP π E z) j.val =
        s_dir (σ₀ j) - (∑ l : Fin a, s_dir l) / (a : ℝ) := fun j => by
    dsimp only [S]
    rw [btS_same_basis ha hπ0 hπ1 E y z j.isLt σ₀ hσ₀,
      btS_same_basis ha hπ0 hπ1 E y z j.isLt.le σ₀ hσ₀]
    have hfilt : (Finset.univ.filter (fun l : Fin a => l.val < j.val + 1)) =
        insert j (Finset.univ.filter (fun l : Fin a => l.val < j.val)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]
  have hmean_eq : (∑ l : Fin a, slope0 l) = ∑ l : Fin a, s_dir l :=
    Fintype.sum_equiv perm _ _ fun _ => rfl
  dsimp only [S] at huAC
  simp_rw [hβ_eq, hmean_eq, huAC]
  have hL : (∑ j : Fin a, (slope0 (σ j) - (∑ l : Fin a, s_dir l) / (a : ℝ)) ^ 2) =
      ∑ l : Fin a, (s_dir l - (∑ r : Fin a, s_dir r) / (a : ℝ)) ^ 2 :=
    Fintype.sum_equiv (σ.trans perm) _ _ fun _ => rfl
  have hR : (∑ j : Fin a, (s_dir (σ₀ j) - (∑ l : Fin a, s_dir l) / (a : ℝ)) ^ 2) =
      ∑ l : Fin a, (s_dir l - (∑ r : Fin a, s_dir r) / (a : ℝ)) ^ 2 :=
    Fintype.sum_equiv σ₀ _ _ fun _ => rfl
  rw [hL, hR]

/-- Exact piecewise linearity of `u B (btSeg A C t)` with squared speed `δ A C`! -/
lemma bt_vel {a : ℕ} {π : F} (ha : 0 < a) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (B A C : BTNorm (a := a) π) :
    let S := btS ha hπ0 hπ1
    let seg := btSeg hπ0 hπ1
    let u : BTNorm (a := a) π → BTNorm (a := a) π → Fin a → ℝ :=
      fun X Y i => S X Y (i.val + 1) - S X Y i.val
    let δ : BTNorm (a := a) π → BTNorm (a := a) π → ℝ :=
      fun X Y => ∑ i : Fin a, (u X Y i) ^ 2
    ∃ N : ℕ, 0 < N ∧ ∃ τ : Fin (N + 1) → ℝ,
      τ 0 = 0 ∧ τ (Fin.last N) = 1 ∧ StrictMono τ ∧
      ∃ α β : Fin N → Fin a → ℝ,
        (∀ i : Fin N, ∑ j : Fin a, (β i j) ^ 2 = δ A C) ∧
        (∀ (i : Fin N) (t : ℝ), τ i.castSucc ≤ t → t ≤ τ i.succ →
          ∀ j : Fin a, u B (seg A C t) j = α i j + t * β i j) := by
  intro S seg u δ
  let : Setoid (NormRep F a) := btSetoid π
  have hq : 1 < ‖π‖⁻¹ := (one_lt_inv₀ hπ0).mpr hπ1
  have hq_pos : 0 < ‖π‖⁻¹ := inv_pos.mpr hπ0
  have hlogq : 0 < Real.log ‖π‖⁻¹ := Real.log_pos hq
  obtain ⟨E, y, z, hA_eq, hC_eq, hseg_eq⟩ := btSeg_spec hπ0 hπ1 A C
  obtain ⟨D, w, hB_eq⟩ : ∃ (D : (Matrix (Fin a) (Fin a) F)ˣ) (w : Fin a → ℝ), B = btP π D w :=
    ⟨(Quotient.out B).1, (Quotient.out B).2, (Quotient.out_eq B).symm⟩
  let M_ED : Matrix (Fin a) (Fin a) F := (↑E⁻¹ : Matrix (Fin a) (Fin a) F) * (D : Matrix (Fin a) (Fin a) F)
  let affs : (k : ℕ) → Finset (ℝ × ℝ) := fun k =>
    (Finset.univ : Finset ({I : Finset (Fin a) // I.card = k} × {J : Finset (Fin a) // J.card = k})).filter
      (fun IJ => (M_ED.submatrix (IJ.1.1.orderEmbOfFin IJ.1.2) (IJ.2.1.orderEmbOfFin IJ.2.2)).det ≠ 0) |>.image
      (fun IJ =>
        (Real.log ‖(M_ED.submatrix (IJ.1.1.orderEmbOfFin IJ.1.2) (IJ.2.1.orderEmbOfFin IJ.2.2)).det‖ /
            Real.log ‖π‖⁻¹ - (∑ i ∈ IJ.1.1, y i) + (∑ j ∈ IJ.2.1, w j),
         ∑ i ∈ IJ.1.1, (y i - z i)))
  have haffs_ne : ∀ k ≤ a, (affs k).Nonempty := by
    intro k hk
    have hpos := ratioM_pos hπ0 hπ1 D E w y hk
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ratioM π D w E y k ≤ 0 := by
      rw [ratioM_le_iff π D w E y k le_rfl]
      intro I J
      have hdet0 : (M_ED.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det = 0 := by
        by_contra hne
        have hmem : (Real.log ‖(M_ED.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖ /
            Real.log ‖π‖⁻¹ - (∑ i ∈ I.1, y i) + (∑ j ∈ J.1, w j),
            ∑ i ∈ I.1, (y i - z i)) ∈ affs k :=
          Finset.mem_image.mpr ⟨(I, J), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      dsimp only [M_ED] at hdet0
      rw [hdet0, norm_zero, zero_mul, zero_div]
    linarith
  have hlog_eq_max : ∀ (k : ℕ) (hk : k ≤ a) (t : ℝ),
      Real.log (ratioM π D w E (fun i => (1 - t) * y i + t * z i) k) / Real.log ‖π‖⁻¹ =
        (affs k).sup' (haffs_ne k hk) (fun p => p.1 + t * p.2) := by
    intro k hk t
    set val := (affs k).sup' (haffs_ne k hk) (fun p => p.1 + t * p.2)
    have hterm_log : ∀ (I J : {I : Finset (Fin a) // I.card = k}),
        (M_ED.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det ≠ 0 →
        ‖(M_ED.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖ *
          (∏ i ∈ I.1, ‖π‖ ^ ((1 - t) * y i + t * z i)) / (∏ j ∈ J.1, ‖π‖ ^ (w j)) =
        ‖π‖⁻¹ ^ ((Real.log ‖(M_ED.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖ /
            Real.log ‖π‖⁻¹ - (∑ i ∈ I.1, y i) + (∑ j ∈ J.1, w j)) + t * (∑ i ∈ I.1, (y i - z i))) := by
      intro I J hdet_ne
      have hd_pos : 0 < ‖(M_ED.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖ :=
        norm_pos_iff.mpr hdet_ne
      have h1 : ∏ i ∈ I.1, ‖π‖ ^ ((1 - t) * y i + t * z i) =
          ‖π‖⁻¹ ^ (-(∑ i ∈ I.1, y i) + t * (∑ i ∈ I.1, (y i - z i))) := by
        have hp : ∀ i ∈ I.1, ‖π‖ ^ ((1 - t) * y i + t * z i) = ‖π‖⁻¹ ^ (-y i + t * (y i - z i)) :=
          fun i _ => by
            rw [Real.inv_rpow hπ0.le, ← Real.rpow_neg hπ0.le]; congr 1; ring
        rw [Finset.prod_congr rfl hp, ← Real.rpow_sum_of_pos hq_pos, Finset.sum_add_distrib,
          Finset.sum_neg_distrib, ← Finset.mul_sum]
      have h2 : ∏ j ∈ J.1, ‖π‖ ^ (w j) = ‖π‖⁻¹ ^ (-(∑ j ∈ J.1, w j)) := by
        have hp : ∀ j ∈ J.1, ‖π‖ ^ (w j) = ‖π‖⁻¹ ^ (-w j) := fun j _ => by
          rw [Real.inv_rpow hπ0.le, ← Real.rpow_neg hπ0.le, neg_neg]
        rw [Finset.prod_congr rfl hp, ← Real.rpow_sum_of_pos hq_pos, Finset.sum_neg_distrib]
      have h3 : ‖(M_ED.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖ =
          ‖π‖⁻¹ ^ (Real.log ‖(M_ED.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det‖ /
            Real.log ‖π‖⁻¹) := by
        rw [Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ hlogq.ne', Real.exp_log hd_pos]
      conv_lhs => rw [h1, h2, h3]
      rw [← Real.rpow_add hq_pos, ← Real.rpow_sub hq_pos]
      congr 1; ring
    have hrm_eq : ratioM π D w E (fun i => (1 - t) * y i + t * z i) k = ‖π‖⁻¹ ^ val := by
      refine le_antisymm ?_ ?_
      · rw [ratioM_le_iff π D w E _ k (Real.rpow_nonneg hq_pos.le _)]
        intro I J
        by_cases hdet0 : (M_ED.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det = 0
        · dsimp only [M_ED] at hdet0; rw [hdet0, norm_zero, zero_mul, zero_div]
          exact Real.rpow_nonneg hq_pos.le _
        · rw [hterm_log I J hdet0]
          refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
          exact Finset.le_sup' (fun p : ℝ × ℝ => p.1 + t * p.2)
            (Finset.mem_image.mpr ⟨(I, J), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdet0⟩, rfl⟩)
      · obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' (haffs_ne k hk) (fun p : ℝ × ℝ => p.1 + t * p.2)
        obtain ⟨⟨I, J⟩, hIJ_f, rfl⟩ := Finset.mem_image.mp hp
        have hdet_ne := (Finset.mem_filter.mp hIJ_f).2
        rw [show val = _ from hpeq, ← hterm_log I J hdet_ne]
        exact le_ratioM π D w E _ k I J
    rw [hrm_eq, Real.log_rpow hq_pos, mul_div_cancel_right₀ _ hlogq.ne']
  -- Collect all pairwise crossing points in `(0, 1)` across all `k ≤ a`, plus `0` and `1`!
  let allAff : Finset (ℝ × ℝ) := (Finset.range (a + 1)).biUnion affs
  let crossings : Finset ℝ :=
    ((allAff ×ˢ allAff).filter (fun pq => pq.1.2 ≠ pq.2.2)).image
      (fun pq => (pq.2.1 - pq.1.1) / (pq.1.2 - pq.2.2)) |>.filter (fun t => 0 < t ∧ t < 1)
  let BP : Finset ℝ := insert 0 (insert 1 crossings)
  have hBP_card_ge2 : 2 ≤ BP.card := by
    have h0_mem : (0 : ℝ) ∈ BP := Finset.mem_insert_self 0 _
    have h1_mem : (1 : ℝ) ∈ BP := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
    have hsub : ({0, 1} : Finset ℝ) ⊆ BP := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h0_mem
      · rw [Finset.mem_singleton.mp hx]; exact h1_mem
    calc 2 = ({0, 1} : Finset ℝ).card := by simp
      _ ≤ BP.card := Finset.card_le_card hsub
  let N : ℕ := BP.card - 1
  have hN_pos : 0 < N := by omega
  have hN1 : BP.card = N + 1 := by omega
  let τ : Fin (N + 1) → ℝ := BP.orderEmbOfFin hN1
  have hτ_strict : StrictMono τ := (BP.orderEmbOfFin hN1).strictMono
  have hBP_bounds : ∀ x ∈ BP, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact ⟨zero_le_one, le_rfl⟩
      · have h := (Finset.mem_filter.mp hx2).2
        exact ⟨h.1.le, h.2.le⟩
  have hτ0 : τ 0 = 0 := by
    have h0_mem : (0 : ℝ) ∈ BP := Finset.mem_insert_self 0 _
    have h0_le : 0 ≤ τ 0 := (hBP_bounds (τ 0) (Finset.orderEmbOfFin_mem BP hN1 0)).1
    have hτ0_le : τ 0 ≤ 0 := by
      have hrange : (0 : ℝ) ∈ Set.range τ := by rw [Finset.range_orderEmbOfFin]; exact h0_mem
      obtain ⟨i, hi⟩ := hrange
      rw [← hi]; exact hτ_strict.monotone (Fin.zero_le i)
    exact le_antisymm hτ0_le h0_le
  have hτ1 : τ (Fin.last N) = 1 := by
    have h1_mem : (1 : ℝ) ∈ BP := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
    have hτ1_le : τ (Fin.last N) ≤ 1 := (hBP_bounds _ (Finset.orderEmbOfFin_mem BP hN1 _)).2
    have h1_le : 1 ≤ τ (Fin.last N) := by
      have hrange : (1 : ℝ) ∈ Set.range τ := by rw [Finset.range_orderEmbOfFin]; exact h1_mem
      obtain ⟨i, hi⟩ := hrange
      rw [← hi]; exact hτ_strict.monotone (Fin.le_last i)
    exact le_antisymm hτ1_le h1_le
  have hlin_k : ∀ (i : Fin N) (k : ℕ) (hk : k ≤ a),
      ∃ p ∈ affs k, ∀ t : ℝ, τ i.castSucc ≤ t → t ≤ τ i.succ →
        (affs k).sup' (haffs_ne k hk) (fun q => q.1 + t * q.2) = p.1 + t * p.2 := by
    intro i k hk
    have hlt_i : τ i.castSucc < τ i.succ := hτ_strict Fin.castSucc_lt_succ
    let t_mid : ℝ := (τ i.castSucc + τ i.succ) / 2
    have ht_lo : τ i.castSucc < t_mid := by dsimp [t_mid]; linarith
    have ht_hi : t_mid < τ i.succ := by dsimp [t_mid]; linarith
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' (haffs_ne k hk) (fun q : ℝ × ℝ => q.1 + t_mid * q.2)
    refine ⟨p, hp, fun t htl htr => ?_⟩
    refine le_antisymm ?_ (Finset.le_sup' (fun q : ℝ × ℝ => q.1 + t * q.2) hp)
    rw [Finset.sup'_le_iff]
    intro q hq_mem
    by_contra hgt; push Not at hgt
    have hmid_le : q.1 + t_mid * q.2 ≤ p.1 + t_mid * p.2 := by
      rw [← hpeq]; exact Finset.le_sup' (fun r : ℝ × ℝ => r.1 + t_mid * r.2) hq_mem
    have hne_slope : p.2 ≠ q.2 := fun heq => by rw [heq] at hgt hmid_le; linarith
    let t_star : ℝ := (q.1 - p.1) / (p.2 - q.2)
    have hstar_eq : p.1 + t_star * p.2 = q.1 + t_star * q.2 := by
      dsimp [t_star]; field_simp [sub_ne_zero.mpr hne_slope]; ring
    have hstar_between : τ i.castSucc < t_star ∧ t_star < τ i.succ := by
      have hg_mid : (q.1 - p.1) + t_mid * (q.2 - p.2) ≤ 0 := by linarith
      have hg_t : 0 < (q.1 - p.1) + t * (q.2 - p.2) := by linarith
      have hg_star : (q.1 - p.1) + t_star * (q.2 - p.2) = 0 := by linarith
      rcases lt_or_gt_of_ne hne_slope with hsl | hsl
      · have hpos : 0 < q.2 - p.2 := sub_pos.mpr hsl
        have h1 : t_mid ≤ t_star := by nlinarith
        have h2 : t_star < t := by nlinarith
        exact ⟨lt_of_lt_of_le ht_lo h1, lt_of_lt_of_le h2 htr⟩
      · have hneg : q.2 - p.2 < 0 := sub_neg.mpr hsl
        have h1 : t < t_star := by nlinarith
        have h2 : t_star ≤ t_mid := by nlinarith
        exact ⟨lt_of_le_of_lt htl h1, lt_of_le_of_lt h2 ht_hi⟩
    have hstar_01 : 0 < t_star ∧ t_star < 1 := by
      have h0le : 0 ≤ τ i.castSucc := hτ0 ▸ hτ_strict.monotone (Fin.zero_le _)
      have hle1 : τ i.succ ≤ 1 := hτ1 ▸ hτ_strict.monotone (Fin.le_last _)
      exact ⟨lt_of_le_of_lt h0le hstar_between.1, lt_of_lt_of_le hstar_between.2 hle1⟩
    have hstar_BP : t_star ∈ BP := by
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p, q), ?_, rfl⟩, hstar_01⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hne_slope⟩
      · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hp⟩
      · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hq_mem⟩
    have hrange : t_star ∈ Set.range τ := by rw [Finset.range_orderEmbOfFin]; exact hstar_BP
    obtain ⟨j, hj⟩ := hrange
    have hj_gt : i.castSucc < j := hτ_strict.lt_iff_lt.mp (hj.symm ▸ hstar_between.1)
    have hj_lt : j < i.succ := hτ_strict.lt_iff_lt.mp (hj.symm ▸ hstar_between.2)
    have : i.val < j.val ∧ j.val < i.val + 1 := ⟨hj_gt, hj_lt⟩
    omega
  choose pk hpk_mem hpk_eq using hlin_k
  let A_coef : Fin N → (k : ℕ) → k ≤ a → ℝ := fun i k hk =>
    (pk i k hk).1 - ((k : ℝ) / (a : ℝ)) * (pk i a le_rfl).1
  let B_coef : Fin N → (k : ℕ) → k ≤ a → ℝ := fun i k hk =>
    (pk i k hk).2 - ((k : ℝ) / (a : ℝ)) * (pk i a le_rfl).2
  have hS_aff : ∀ (i : Fin N) (k : ℕ) (hk : k ≤ a) (t : ℝ),
      τ i.castSucc ≤ t → t ≤ τ i.succ →
      S B (seg A C t) k = A_coef i k hk + t * B_coef i k hk := by
    intro i k hk t htl htr
    dsimp only [S, seg]
    rw [hB_eq, hseg_eq t, btS_P ha hπ0 hπ1 D E w _ hk]
    unfold btSRaw
    rw [sub_div, mul_div_assoc, hlog_eq_max k hk t, hlog_eq_max a le_rfl t,
      hpk_eq i k hk t htl htr, hpk_eq i a le_rfl t htl htr]
    dsimp [A_coef, B_coef]; ring
  let α : Fin N → Fin a → ℝ := fun i j => A_coef i (j.val + 1) j.isLt - A_coef i j.val j.isLt.le
  let β : Fin N → Fin a → ℝ := fun i j => B_coef i (j.val + 1) j.isLt - B_coef i j.val j.isLt.le
  have hu_aff : ∀ (i : Fin N) (t : ℝ), τ i.castSucc ≤ t → t ≤ τ i.succ →
      ∀ j : Fin a, u B (seg A C t) j = α i j + t * β i j := by
    intro i t htl htr j
    dsimp [u, α, β]
    rw [hS_aff i (j.val + 1) j.isLt t htl htr, hS_aff i j.val j.isLt.le t htl htr]
    ring
  refine ⟨N, hN_pos, τ, hτ0, hτ1, hτ_strict, α, β, ?_, hu_aff⟩
  intro i
  have haff_i : ∀ t : ℝ, τ i.castSucc ≤ t → t ≤ τ i.succ → ∀ j : Fin a,
      btS ha hπ0 hπ1 (btP π D w) (btP π E (fun l => (1 - t) * y l + t * z l)) (j.val + 1) -
      btS ha hπ0 hπ1 (btP π D w) (btP π E (fun l => (1 - t) * y l + t * z l)) j.val =
        α i j + t * β i j := fun t htl htr j => by
    have h := hu_aff i t htl htr j
    dsimp only [u, S, seg] at h
    rwa [hB_eq, hseg_eq t] at h
  have hspeed := bt_vel_slope ha hπ0 hπ1 D E w y z (hτ_strict Fin.castSucc_lt_succ) (α i) (β i) haff_i
  dsimp only [δ, u, S]
  rwa [hA_eq, hC_eq]

/-- Convexity of `btS` along any apartment segment `y(t) = (1 - t) y + t z`! -/
lemma btS_apt_convex {a : ℕ} {π : F} (ha : 0 < a) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (D E : (Matrix (Fin a) (Fin a) F)ˣ) (w y z : Fin a → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {k : ℕ} (hk : k ≤ a) :
    btS ha hπ0 hπ1 (btP π D w) (btP π E (fun i => (1 - t) * y i + t * z i)) k ≤
      (1 - t) * btS ha hπ0 hπ1 (btP π D w) (btP π E y) k +
      t * btS ha hπ0 hπ1 (btP π D w) (btP π E z) k := by
  let M := Matrix (Fin a) (Fin a) F
  have hlogq : 0 < Real.log ‖π‖⁻¹ := Real.log_pos ((one_lt_inv₀ hπ0).mpr hπ1)
  rw [btS_P ha hπ0 hπ1 _ _ _ _ hk, btS_P ha hπ0 hπ1 _ _ _ _ hk, btS_P ha hπ0 hπ1 _ _ _ _ hk]
  unfold btSRaw
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hlogq.le
  have hcv := ratioM_convex hπ0 D E w y z ht0 ht1 k
  have hlog_k : Real.log (ratioM π D w E (fun i => (1 - t) * y i + t * z i) k) ≤
      (1 - t) * Real.log (ratioM π D w E y k) + t * Real.log (ratioM π D w E z k) := by
    have hp1 := ratioM_pos hπ0 hπ1 D E w y hk
    have hp2 := ratioM_pos hπ0 hπ1 D E w z hk
    have hlog_rhs : (1 - t) * Real.log (ratioM π D w E y k) + t * Real.log (ratioM π D w E z k) =
        Real.log (ratioM π D w E y k ^ (1 - t) * ratioM π D w E z k ^ t) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hp1 _).ne' (Real.rpow_pos_of_pos hp2 _).ne',
        Real.log_rpow hp1, Real.log_rpow hp2]
    rw [hlog_rhs]
    exact Real.log_le_log (ratioM_pos hπ0 hπ1 D E w _ hk) hcv
  have hlog_a : Real.log (ratioM π D w E (fun i => (1 - t) * y i + t * z i) a) =
      (1 - t) * Real.log (ratioM π D w E y a) + t * Real.log (ratioM π D w E z a) := by
    have hpow_eq : ratioM π D w E (fun i => (1 - t) * y i + t * z i) a =
        ratioM π D w E y a ^ (1 - t) * ratioM π D w E z a ^ t := by
      rw [ratioM_top hπ0, ratioM_top hπ0, ratioM_top hπ0]
      set c := ‖((↑E⁻¹ : M) * (D : M)).det‖
      have hc_pos : 0 < c := by
        have hdet_u : IsUnit ((↑E⁻¹ : M) * (D : M)).det := by
          have hu : IsUnit ((↑E⁻¹ : M) * (D : M)) := (E⁻¹ * D).isUnit
          exact (Matrix.isUnit_iff_isUnit_det _).mp hu
        exact norm_pos_iff.mpr (isUnit_iff_ne_zero.mp hdet_u)
      have hpy : 0 < ∏ i : Fin a, ‖π‖ ^ (y i) := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ0 _
      have hpz : 0 < ∏ i : Fin a, ‖π‖ ^ (z i) := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ0 _
      have hpw : 0 < ∏ j : Fin a, ‖π‖ ^ (w j) := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ0 _
      have hpt : (∏ i : Fin a, ‖π‖ ^ ((1 - t) * y i + t * z i)) =
          (∏ i : Fin a, ‖π‖ ^ (y i)) ^ (1 - t) * (∏ i : Fin a, ‖π‖ ^ (z i)) ^ t := by
        have h1 : ∀ i : Fin a, ‖π‖ ^ ((1 - t) * y i + t * z i) =
            (‖π‖ ^ (y i)) ^ (1 - t) * (‖π‖ ^ (z i)) ^ t := fun i => by
          rw [Real.rpow_add hπ0, ← Real.rpow_mul hπ0.le, ← Real.rpow_mul hπ0.le, mul_comm (y i), mul_comm (z i)]
        rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib,
          ← finset_prod_rpow _ _ (fun _ _ => Real.rpow_nonneg hπ0.le _),
          ← finset_prod_rpow _ _ (fun _ _ => Real.rpow_nonneg hπ0.le _)]
      rw [hpt, Real.div_rpow (mul_nonneg hc_pos.le hpy.le) hpw.le,
        Real.div_rpow (mul_nonneg hc_pos.le hpz.le) hpw.le,
        Real.mul_rpow hc_pos.le hpy.le, Real.mul_rpow hc_pos.le hpz.le]
      have hc_eq : c ^ (1 - t) * c ^ t = c := by rw [← Real.rpow_add hc_pos, sub_add_cancel, Real.rpow_one]
      have hpw_eq : (∏ j : Fin a, ‖π‖ ^ (w j)) ^ (1 - t) * (∏ j : Fin a, ‖π‖ ^ (w j)) ^ t =
          ∏ j : Fin a, ‖π‖ ^ (w j) := by rw [← Real.rpow_add hpw, sub_add_cancel, Real.rpow_one]
      calc c * ((∏ i, ‖π‖ ^ y i) ^ (1 - t) * (∏ i, ‖π‖ ^ z i) ^ t) / ∏ j, ‖π‖ ^ w j
          = (c ^ (1 - t) * c ^ t) * ((∏ i, ‖π‖ ^ y i) ^ (1 - t) * (∏ i, ‖π‖ ^ z i) ^ t) /
              ((∏ j, ‖π‖ ^ w j) ^ (1 - t) * (∏ j, ‖π‖ ^ w j) ^ t) := by rw [hc_eq, hpw_eq]
        _ = _ := by ring
    have hp1 := ratioM_pos hπ0 hπ1 D E w y le_rfl
    have hp2 := ratioM_pos hπ0 hπ1 D E w z le_rfl
    rw [hpow_eq, Real.log_mul (Real.rpow_pos_of_pos hp1 _).ne' (Real.rpow_pos_of_pos hp2 _).ne',
      Real.log_rpow hp1, Real.log_rpow hp2]
  rw [hlog_a]; linarith

/-- Main Bruhat-Tits CAT(0) MetricSpace package bundling EVERY geometric property needed by
`HcFlagRayAnglesAndDoubleCompactness` Part 4 and vertex/ball geometry! -/
theorem exists_bt_metric_space {a : ℕ} {π : F} (ha : 1 < a) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) :
    let M := Matrix (Fin a) (Fin a) F
    ∃ (instM : MetricSpace (BTNorm (a := a) π)) (ballBT : ℕ → BTNorm (a := a) π → Set M) (κ : ℝ),
      0 < κ ∧
      (∀ (g : Mˣ) (X Y : BTNorm (a := a) π), @dist _ instM.toDist (g • X) (g • Y) = @dist _ instM.toDist X Y) ∧
      (∀ (A : Mˣ) (y z : Fin a → ℝ),
        (@dist _ instM.toDist (btP π A y) (btP π A z)) ^ 2 =
          ∑ i : Fin a, ∑ l : Fin a, ((y i - y l) - (z i - z l)) ^ 2) ∧
      (∀ (A : Mˣ) (y z : Fin a → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ q : BTNorm (a := a) π,
        (@dist _ instM.toDist (btP π A (fun i => (1 - t) * y i + t * z i)) q) ^ 2 ≤
          (1 - t) * (@dist _ instM.toDist (btP π A y) q) ^ 2 +
          t * (@dist _ instM.toDist (btP π A z) q) ^ 2 -
          t * (1 - t) * (@dist _ instM.toDist (btP π A y) (btP π A z)) ^ 2) ∧
      (∀ (A B : Mˣ) (y z : Fin a → ℝ) (c : ℝ), 1 ≤ c →
        (∀ v, normAt π A y v ≤ c * normAt π B z v ∧ normAt π B z v ≤ c * normAt π A y v) →
        @dist _ instM.toDist (btP π A y) (btP π B z) ≤ κ * Real.log c) ∧
      (∀ (m : ℕ) (A : Mˣ) (y : Fin a → ℝ) (Z : M),
        Z ∈ ballBT m (btP π A y) ↔
          ∀ i l, ‖((↑A⁻¹ : M) * Z * (A : M)) i l‖ * ‖π‖ ^ (y i - y l) ≤ ‖π‖ ^ (-(m : ℤ))) ∧
      (∀ (m : ℕ) (g : Mˣ) (X : BTNorm (a := a) π),
        (fun Z : M => (g : M) * Z * (↑g⁻¹ : M)) '' ballBT m X = ballBT m (g • X)) := by
  intro M
  have ha0 : 0 < a := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha0
  have hq : 1 < ‖π‖⁻¹ := (one_lt_inv₀ hπ0).mpr hπ1
  have hq_pos : 0 < ‖π‖⁻¹ := inv_pos.mpr hπ0
  have hlogq : 0 < Real.log ‖π‖⁻¹ := Real.log_pos hq
  let S := btS (a := a) ha0 hπ0 hπ1
  let seg := btSeg (a := a) hπ0 hπ1
  -- Verify ALL 10 hypotheses of `HcFullIntrinsicNormMetricFourPoint`!
  have hS0a : ∀ X Y : BTNorm (a := a) π, S X Y 0 = 0 ∧ S X Y a = 0 := by
    intro X Y
    let : Setoid (NormRep F a) := btSetoid π
    refine Quotient.inductionOn₂ X Y fun ⟨A, y⟩ ⟨B, z⟩ => ?_
    constructor
    · change btS ha0 hπ0 hπ1 (btP π A y) (btP π B z) 0 = 0
      rw [btS_P ha0 hπ0 hπ1 A B y z (Nat.zero_le a)]
      unfold btSRaw; rw [ratioM_zero, Real.log_one]; simp
    · change btS ha0 hπ0 hπ1 (btP π A y) (btP π B z) a = 0
      rw [btS_P ha0 hπ0 hπ1 A B y z le_rfl]
      unfold btSRaw; rw [div_self ha_pos.ne', one_mul, sub_self, zero_div]
  have hSself : ∀ (X : BTNorm (a := a) π) (k : ℕ), k ≤ a → S X X k = 0 := by
    intro X k hk
    let : Setoid (NormRep F a) := btSetoid π
    refine Quotient.inductionOn X fun ⟨A, y⟩ => ?_
    change btS ha0 hπ0 hπ1 (btP π A y) (btP π A y) k = 0
    rw [btS_same_basis ha0 hπ0 hπ1 A y y hk (Equiv.refl _) (fun _ _ _ => by simp)]
    simp
  have hSsym : ∀ (X Y : BTNorm (a := a) π) (k : ℕ), k ≤ a → S Y X k = S X Y (a - k) := by
    intro X Y k hk
    obtain ⟨E, y, z, hX, hY, _⟩ := btSeg_spec hπ0 hπ1 X Y
    obtain ⟨σ, hσ⟩ := exists_antitone_perm (fun i => y i - z i)
    let σ' : Equiv.Perm (Fin a) := Fin.revPerm.trans σ
    have hσ' : Antitone (fun i => z (σ' i) - y (σ' i)) := fun i j hij => by
      have hrev : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.mpr hij
      have h := hσ hrev
      dsimp [σ', Fin.revPerm] at h ⊢; linarith
    dsimp only [S]
    rw [hX, hY, btS_same_basis ha0 hπ0 hπ1 E z y hk σ' hσ',
      btS_same_basis ha0 hπ0 hπ1 E y z (Nat.sub_le a k) σ hσ]
    -- Use `∑_{i < k} (-d_{rev i}) = ∑_{i < a - k} d_i` since `∑_i d_i = 0`!
    let d : Fin a → ℝ := fun i => (y (σ i) - z (σ i)) - (∑ l : Fin a, (y l - z l)) / (a : ℝ)
    have hsum0 : ∑ i : Fin a, d i = 0 := by
      dsimp [d]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ ha_pos.ne']
      have hperm : ∑ i : Fin a, (y (σ i) - z (σ i)) = ∑ l : Fin a, (y l - z l) :=
        Fintype.sum_equiv σ _ _ fun _ => rfl
      rw [hperm, sub_self]
    have hneg : ∀ i : Fin a, (z (σ' i) - y (σ' i)) - (∑ l : Fin a, (z l - y l)) / (a : ℝ) =
        -d (Fin.rev i) := fun i => by
      dsimp [d, σ', Fin.revPerm]
      have h1 : ∑ l : Fin a, (z l - y l) = -(∑ l : Fin a, (y l - z l)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1]; ring
    simp_rw [hneg]
    have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin a => i.val < k), -d (Fin.rev i)) =
        -(∑ i ∈ Finset.univ.filter (fun i : Fin a => ¬ i.val < a - k), d i) := by
      rw [Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_bij (fun i _ => Fin.rev i)
        (fun i hi => by
          have := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev, not_lt]; omega)
        (fun _ _ _ _ h => Fin.rev_injective h)
        (fun i hi => ⟨Fin.rev i, by
          have := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]; omega, Fin.rev_rev i⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin a)) (fun i : Fin a => i.val < a - k) d
    linarith
  have hSanti : ∀ X Y : BTNorm (a := a) π, Antitone (fun i : Fin a => S X Y (i.val + 1) - S X Y i.val) := by
    intro X Y
    obtain ⟨E, y, z, hX, hY, _⟩ := btSeg_spec hπ0 hπ1 X Y
    obtain ⟨σ, hσ⟩ := exists_antitone_perm (fun i => y i - z i)
    have hu_eq : ∀ i : Fin a, S X Y (i.val + 1) - S X Y i.val =
        (y (σ i) - z (σ i)) - (∑ l : Fin a, (y l - z l)) / (a : ℝ) := fun i => by
      dsimp only [S]
      rw [hX, hY, btS_same_basis ha0 hπ0 hπ1 E y z i.isLt σ hσ,
        btS_same_basis ha0 hπ0 hπ1 E y z i.isLt.le σ hσ]
      have hfilt : (Finset.univ.filter (fun l : Fin a => l.val < i.val + 1)) =
          insert i (Finset.univ.filter (fun l : Fin a => l.val < i.val)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]
    intro i j hij
    change S X Y (j.val + 1) - S X Y j.val ≤ S X Y (i.val + 1) - S X Y i.val
    rw [hu_eq i, hu_eq j]
    linarith [hσ hij]
  have hSsep : ∀ X Y : BTNorm (a := a) π, (∀ i : Fin a, S X Y (i.val + 1) - S X Y i.val = 0) → X = Y := by
    intro X Y h0
    obtain ⟨E, y, z, hX, hY, _⟩ := btSeg_spec hπ0 hπ1 X Y
    obtain ⟨σ, hσ⟩ := exists_antitone_perm (fun i => y i - z i)
    have hconst : ∀ i : Fin a, y i - z i = (∑ l : Fin a, (y l - z l)) / (a : ℝ) := by
      intro i
      have hi := h0 (σ.symm i)
      dsimp only [S] at hi
      rw [hX, hY, btS_same_basis ha0 hπ0 hπ1 E y z (σ.symm i).isLt σ hσ,
        btS_same_basis ha0 hπ0 hπ1 E y z (σ.symm i).isLt.le σ hσ] at hi
      have hfilt : (Finset.univ.filter (fun l : Fin a => l.val < (σ.symm i).val + 1)) =
          insert (σ.symm i) (Finset.univ.filter (fun l : Fin a => l.val < (σ.symm i).val)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right] at hi
      simp only [Equiv.apply_symm_apply] at hi
      linarith
    set c : ℝ := (∑ l : Fin a, (y l - z l)) / (a : ℝ)
    rw [hX, hY]
    have hy_eq : y = fun i => z i + c := funext fun i => by linarith [hconst i]
    rw [hy_eq]
    exact btP_add_const hπ0 E z c
  have hSinv : ∀ (g : Mˣ) (X Y : BTNorm (a := a) π) (k : ℕ), k ≤ a → S (g • X) (g • Y) k = S X Y k := by
    intro g X Y k hk
    let : Setoid (NormRep F a) := btSetoid π
    refine Quotient.inductionOn₂ X Y fun ⟨A, y⟩ ⟨B, z⟩ => ?_
    change btS ha0 hπ0 hπ1 (btP π (g * A) y) (btP π (g * B) z) k =
      btS ha0 hπ0 hπ1 (btP π A y) (btP π B z) k
    rw [btS_P ha0 hπ0 hπ1 _ _ _ _ hk, btS_P ha0 hπ0 hπ1 _ _ _ _ hk]
    unfold btSRaw
    rw [ratioM_mul_left, ratioM_mul_left]
  have hStri : ∀ (X Y Z : BTNorm (a := a) π) (k : ℕ), k ≤ a → S X Z k ≤ S X Y k + S Y Z k := by
    intro X Y Z k hk
    let : Setoid (NormRep F a) := btSetoid π
    refine Quotient.inductionOn₃ X Y Z fun ⟨A, y⟩ ⟨B, z⟩ ⟨C, w⟩ => ?_
    change btS ha0 hπ0 hπ1 (btP π A y) (btP π C w) k ≤
      btS ha0 hπ0 hπ1 (btP π A y) (btP π B z) k + btS ha0 hπ0 hπ1 (btP π B z) (btP π C w) k
    rw [btS_P ha0 hπ0 hπ1 _ _ _ _ hk, btS_P ha0 hπ0 hπ1 _ _ _ _ hk, btS_P ha0 hπ0 hπ1 _ _ _ _ hk]
    unfold btSRaw
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hlogq.le
    have hmul_k := ratioM_mul_le hπ0 A B C y z w k
    have hlog_k : Real.log (ratioM π A y C w k) ≤
        Real.log (ratioM π A y B z k) + Real.log (ratioM π B z C w k) := by
      rw [← Real.log_mul (ratioM_pos hπ0 hπ1 A B y z hk).ne' (ratioM_pos hπ0 hπ1 B C z w hk).ne']
      exact Real.log_le_log (ratioM_pos hπ0 hπ1 A C y w hk) hmul_k
    -- Exact multiplicativity at `k = a`!
    have hmul_a : ratioM π A y C w a = ratioM π A y B z a * ratioM π B z C w a := by
      rw [ratioM_top hπ0, ratioM_top hπ0, ratioM_top hπ0]
      have hdet : ((↑C⁻¹ : M) * (A : M)).det = ((↑C⁻¹ : M) * (B : M)).det * ((↑B⁻¹ : M) * (A : M)).det := by
        rw [← Matrix.det_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B : M), Units.mul_inv, Matrix.one_mul]
      rw [hdet, norm_mul]
      have hpz : (∏ j : Fin a, ‖π‖ ^ (z j)) ≠ 0 :=
        (Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ0 _).ne'
      have hpy : (∏ j : Fin a, ‖π‖ ^ (y j)) ≠ 0 :=
        (Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hπ0 _).ne'
      field_simp [hpz, hpy]
    have hlog_a : Real.log (ratioM π A y C w a) =
        Real.log (ratioM π A y B z a) + Real.log (ratioM π B z C w a) := by
      rw [hmul_a, Real.log_mul (ratioM_pos hπ0 hπ1 A B y z le_rfl).ne' (ratioM_pos hπ0 hπ1 B C z w le_rfl).ne']
    rw [hlog_a]; linarith
  have hSegEnd : ∀ X Z : BTNorm (a := a) π, seg X Z 0 = X ∧ seg X Z 1 = Z := by
    intro X Z
    obtain ⟨E, y, z, hX, hZ, hseg⟩ := btSeg_spec hπ0 hπ1 X Z
    exact ⟨by dsimp only [seg]; rw [hseg 0, hX]; congr 1; funext i; ring,
      by dsimp only [seg]; rw [hseg 1, hZ]; congr 1; funext i; ring⟩
  have hSegCv : ∀ (B X Z : BTNorm (a := a) π) (t : ℝ) (k : ℕ), 0 ≤ t → t ≤ 1 → k ≤ a →
      S B (seg X Z t) k ≤ (1 - t) * S B X k + t * S B Z k := by
    intro B X Z t k ht0 ht1 hk
    obtain ⟨E, y, z, hX, hZ, hseg⟩ := btSeg_spec hπ0 hπ1 X Z
    let : Setoid (NormRep F a) := btSetoid π
    obtain ⟨D, w, hB⟩ : ∃ (D : Mˣ) (w : Fin a → ℝ), B = btP π D w :=
      ⟨(Quotient.out B).1, (Quotient.out B).2, (Quotient.out_eq B).symm⟩
    dsimp only [S, seg]
    rw [hseg t, hB, hX, hZ]
    exact btS_apt_convex ha0 hπ0 hπ1 D E w y z ht0 ht1 hk
  -- Invoke `HcFullIntrinsicNormMetricFourPoint`!!
  have hMain := Conjectures.EdgePublic.HcFullIntrinsicNormMetricFourPoint Mˣ (BTNorm (a := a) π) a S seg
    hS0a hSself hSsym hSanti hSsep hSinv hStri hSegEnd hSegCv (bt_vel ha0 hπ0 hπ1)
  obtain ⟨_, _, hd_metric, hd_inv, hd_tri, hδ_cat, _⟩ := hMain
  let u : BTNorm (a := a) π → BTNorm (a := a) π → Fin a → ℝ :=
    fun X Y i => S X Y (i.val + 1) - S X Y i.val
  let δ : BTNorm (a := a) π → BTNorm (a := a) π → ℝ := fun X Y => ∑ i : Fin a, (u X Y i) ^ 2
  let d0 : BTNorm (a := a) π → BTNorm (a := a) π → ℝ := fun X Y => Real.sqrt (δ X Y)
  -- Scale metric by `sc := Real.sqrt (2 * a)` so `dist^2 = 2 * a * δ`!
  let sc : ℝ := Real.sqrt (2 * (a : ℝ))
  have hsc_pos : 0 < sc := Real.sqrt_pos.mpr (by positivity)
  have hsc_sq : sc ^ 2 = 2 * (a : ℝ) := Real.sq_sqrt (by positivity)
  let instM : MetricSpace (BTNorm (a := a) π) :=
    { dist := fun X Y => sc * d0 X Y
      dist_self := fun X => by
        have h0 : d0 X X = 0 := (hd_metric X X).2.1.mpr rfl
        rw [h0, mul_zero]
      dist_comm := fun X Y => by
        have hc : d0 X Y = d0 Y X := (hd_metric X Y).2.2
        rw [hc]
      dist_triangle := fun X Y Z => by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hd_tri X Y Z) hsc_pos.le
      eq_of_dist_eq_zero := fun h =>
        (hd_metric _ _).2.1.mp ((mul_eq_zero.mp h).resolve_left hsc_pos.ne') }
  have hdist_sq : ∀ X Y : BTNorm (a := a) π, (@dist _ instM.toDist X Y) ^ 2 = 2 * (a : ℝ) * δ X Y := fun X Y => by
    change (sc * Real.sqrt (δ X Y)) ^ 2 = _
    rw [mul_pow, hsc_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  -- Exact squared distance in any apartment `A`: `2 * a * δ (P A y) (P A z) = ∑ i, ∑ l, ((y i - y l) - (z i - z l))^2`!
  have hdist_apt : ∀ (A : Mˣ) (y z : Fin a → ℝ),
      (@dist _ instM.toDist (btP π A y) (btP π A z)) ^ 2 =
        ∑ i : Fin a, ∑ l : Fin a, ((y i - y l) - (z i - z l)) ^ 2 := by
    intro A y z
    rw [hdist_sq]
    obtain ⟨σ, hσ⟩ := exists_antitone_perm (fun i => y i - z i)
    set d : Fin a → ℝ := fun i => y i - z i
    set μ : ℝ := (∑ i : Fin a, d i) / (a : ℝ)
    have hδ_eq : δ (btP π A y) (btP π A z) = ∑ i : Fin a, (d i - μ) ^ 2 := by
      have hu : ∀ j : Fin a, u (btP π A y) (btP π A z) j = d (σ j) - μ := fun j => by
        dsimp only [u, S]
        rw [btS_same_basis ha0 hπ0 hπ1 A y z j.isLt σ hσ,
          btS_same_basis ha0 hπ0 hπ1 A y z j.isLt.le σ hσ]
        have hfilt : (Finset.univ.filter (fun l : Fin a => l.val < j.val + 1)) =
            insert j (Finset.univ.filter (fun l : Fin a => l.val < j.val)) := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]
      dsimp [δ]; simp_rw [hu]
      exact Fintype.sum_equiv σ _ _ fun _ => rfl
    rw [hδ_eq]
    have hsum_zero : ∑ i : Fin a, (d i - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ ha_pos.ne', sub_self]
    have hpair : ∑ i : Fin a, ∑ l : Fin a, ((y i - y l) - (z i - z l)) ^ 2 =
        ∑ i : Fin a, ∑ l : Fin a, ((d i - μ) ^ 2 + (d l - μ) ^ 2 - 2 * (d i - μ) * (d l - μ)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      dsimp [d]; ring
    rw [hpair]
    have hinner : ∀ i : Fin a,
        ∑ l : Fin a, ((d i - μ) ^ 2 + (d l - μ) ^ 2 - 2 * (d i - μ) * (d l - μ)) =
          (a : ℝ) * (d i - μ) ^ 2 + ∑ l : Fin a, (d l - μ) ^ 2 := fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_zero, mul_zero, sub_zero]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Uniqueness of `btSeg`: `btSeg (P A y) (P A z) t = P A ((1 - t) y + t z)` for `0 ≤ t ≤ 1`!
  have hseg_apt : ∀ (A : Mˣ) (y z : Fin a → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      seg (btP π A y) (btP π A z) t = btP π A (fun i => (1 - t) * y i + t * z i) := by
    intro A y z t ht0 ht1
    set M₁ := btP π A (fun i => (1 - t) * y i + t * z i)
    set M₂ := seg (btP π A y) (btP π A z) t
    have hcat : δ M₁ M₂ ≤ (1 - t) * δ M₁ (btP π A y) + t * δ M₁ (btP π A z) -
        t * (1 - t) * δ (btP π A y) (btP π A z) := hδ_cat M₁ (btP π A y) (btP π A z) t ht0 ht1
    have h1 : (@dist _ instM.toDist M₁ (btP π A y)) ^ 2 = t ^ 2 * (@dist _ instM.toDist (btP π A y) (btP π A z)) ^ 2 := by
      rw [hdist_apt, hdist_apt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    have h2 : (@dist _ instM.toDist M₁ (btP π A z)) ^ 2 = (1 - t) ^ 2 * (@dist _ instM.toDist (btP π A y) (btP π A z)) ^ 2 := by
      rw [hdist_apt, hdist_apt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [hdist_sq, hdist_sq] at h1 h2
    have hδ1 : δ M₁ (btP π A y) = t ^ 2 * δ (btP π A y) (btP π A z) :=
      mul_left_cancel₀ (by positivity : (2 * (a : ℝ)) ≠ 0) (by linarith)
    have hδ2 : δ M₁ (btP π A z) = (1 - t) ^ 2 * δ (btP π A y) (btP π A z) :=
      mul_left_cancel₀ (by positivity : (2 * (a : ℝ)) ≠ 0) (by linarith)
    rw [hδ1, hδ2] at hcat
    have hle0 : δ M₁ M₂ ≤ 0 := by linarith
    have hge0 : 0 ≤ δ M₁ M₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hδ0 : δ M₁ M₂ = 0 := le_antisymm hle0 hge0
    have hd0 : d0 M₁ M₂ = 0 := by dsimp [d0]; rw [hδ0, Real.sqrt_zero]
    exact ((hd_metric M₁ M₂).2.1.mp hd0).symm
  -- Define `ballBT m X` intrinsically via operator norm `∀ v, normAt (Z v) ≤ ‖π‖^(-m) * normAt v`!
  let ballBT : ℕ → BTNorm (a := a) π → Set M := fun m X =>
    @Quotient.liftOn (NormRep F a) _ (btSetoid π) X
      (fun p => {Z : M | ∀ v : Fin a → F, normAt π p.1 p.2 (Z.mulVec v) ≤ ‖π‖ ^ (-(m : ℤ)) * normAt π p.1 p.2 v})
      (fun p₁ p₂ ⟨c, hc, h⟩ => by
        ext Z
        simp only [Set.mem_ofPred_eq]
        refine forall_congr' fun v => ?_
        rw [h (Z.mulVec v), h v, ← mul_assoc, mul_comm (‖π‖ ^ (-(m : ℤ))) c, mul_assoc]
        exact mul_le_mul_iff_right₀ hc)
  have hball_char : ∀ (m : ℕ) (A : Mˣ) (y : Fin a → ℝ) (Z : M),
      Z ∈ ballBT m (btP π A y) ↔
        ∀ i l, ‖((↑A⁻¹ : M) * Z * (A : M)) i l‖ * ‖π‖ ^ (y i - y l) ≤ ‖π‖ ^ (-(m : ℤ)) := by
    intro m A y Z
    change (∀ v : Fin a → F, normAt π A y (Z.mulVec v) ≤ ‖π‖ ^ (-(m : ℤ)) * normAt π A y v) ↔ _
    constructor
    · intro h i l
      let v : Fin a → F := fun k => (A : M) k l
      have hv := h v
      rw [normAt_col] at hv
      have hle := (le_normAt π A y (Z.mulVec v) i).trans hv
      have hmv : ((↑A⁻¹ : M).mulVec (Z.mulVec v)) i = ((↑A⁻¹ : M) * Z * (A : M)) i l := by
        rw [Matrix.mulVec_mulVec]
        change ∑ k, ((↑A⁻¹ : M) * Z) i k * (A : M) k l = _
        rw [Matrix.mul_apply]
      rw [hmv] at hle
      rw [Real.rpow_sub hπ0, ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hπ0 _)]
      exact hle
    · intro h v
      rw [normAt_le_iff π A y (Z.mulVec v) (mul_nonneg (zpow_nonneg hπ0.le _) (normAt_nonneg _ _ _ _))]
      intro i
      have hmv : ((↑A⁻¹ : M).mulVec (Z.mulVec v)) i =
          ∑ l : Fin a, ((↑A⁻¹ : M) * Z * (A : M)) i l * ((↑A⁻¹ : M).mulVec v) l := by
        have h1 : (↑A⁻¹ : M) * Z = ((↑A⁻¹ : M) * Z * (A : M)) * (↑A⁻¹ : M) := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        conv_lhs => rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec]
        rfl
      rw [hmv]
      have hpos_i : 0 < ‖π‖ ^ (y i) := Real.rpow_pos_of_pos hπ0 _
      rw [← le_div_iff₀ hpos_i]
      refine ultrametric_norm_sum_le Finset.univ _ (div_nonneg (mul_nonneg (zpow_nonneg hπ0.le _)
        (normAt_nonneg _ _ _ _)) hpos_i.le) fun l _ => ?_
      rw [le_div_iff₀ hpos_i, norm_mul]
      have hl1 := h i l
      rw [Real.rpow_sub hπ0, ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hπ0 _)] at hl1
      have hl2 := le_normAt π A y v l
      calc ‖((↑A⁻¹ : M) * Z * (A : M)) i l‖ * ‖((↑A⁻¹ : M).mulVec v) l‖ * ‖π‖ ^ (y i)
          = (‖((↑A⁻¹ : M) * Z * (A : M)) i l‖ * ‖π‖ ^ (y i)) * ‖((↑A⁻¹ : M).mulVec v) l‖ := by ring
        _ ≤ (‖π‖ ^ (-(m : ℤ)) * ‖π‖ ^ (y l)) * ‖((↑A⁻¹ : M).mulVec v) l‖ :=
            mul_le_mul_of_nonneg_right hl1 (norm_nonneg _)
        _ = ‖π‖ ^ (-(m : ℤ)) * (‖((↑A⁻¹ : M).mulVec v) l‖ * ‖π‖ ^ (y l)) := by ring
        _ ≤ ‖π‖ ^ (-(m : ℤ)) * normAt π A y v :=
            mul_le_mul_of_nonneg_left hl2 (zpow_nonneg hπ0.le _)
  -- Define `κ := 2 * a / Real.log ‖π‖⁻¹ > 0`!
  let κ : ℝ := 2 * (a : ℝ) / Real.log ‖π‖⁻¹
  have hκ_pos : 0 < κ := div_pos (by positivity) hlogq
  refine ⟨instM, ballBT, κ, hκ_pos, ?_, hdist_apt, ?_, ?_, hball_char, ?_⟩
  · intro g X Y
    change sc * d0 (g • X) (g • Y) = sc * d0 X Y
    have hinv : d0 (g • X) (g • Y) = d0 X Y := hd_inv g X Y
    rw [hinv]
  · intro A y z t ht0 ht1 q
    rw [← hseg_apt A y z t ht0 ht1]
    have hcomm : ∀ X Y : BTNorm (a := a) π, (@dist _ instM.toDist X Y) ^ 2 = 2 * (a : ℝ) * δ Y X := fun X Y => by
      rw [instM.dist_comm X Y, hdist_sq]
    rw [hcomm, hcomm, hcomm, hdist_sq]
    have hcat := hδ_cat q (btP π A y) (btP π A z) t ht0 ht1
    nlinarith [ha_pos]
  · -- Norm comparison bound: `dist (P A y) (P B z) ≤ κ * Real.log c`!
    intro A B y z c hc hcomp
    obtain ⟨E, y', z', hA', hB', _⟩ := btSeg_spec hπ0 hπ1 (btP π A y) (btP π B z)
    obtain ⟨c₁, hc₁, hAy'⟩ := (btP_eq_iff π A E y y').mp hA'
    obtain ⟨c₂, hc₂, hBz'⟩ := (btP_eq_iff π B E z z').mp hB'
    have hratio : ∀ i : Fin a,
        |((y' i - z' i) + Real.log (c₂ / c₁) / Real.log ‖π‖⁻¹)| ≤ Real.log c / Real.log ‖π‖⁻¹ := by
      intro i
      let v : Fin a → F := fun k => (E : M) k i
      have h1 := (hcomp v).1
      have h2 := (hcomp v).2
      rw [hAy' v, hBz' v, normAt_col, normAt_col] at h1 h2
      have h1' : ‖π‖ ^ (y' i - z' i) ≤ c * (c₂ / c₁) := by
        rw [Real.rpow_sub hπ0, div_le_iff₀ (Real.rpow_pos_of_pos hπ0 _)]
        have hdiv : ‖π‖ ^ y' i ≤ c * c₂ * ‖π‖ ^ z' i / c₁ :=
          (le_div_iff₀ hc₁).mpr (by linarith : ‖π‖ ^ y' i * c₁ ≤ c * c₂ * ‖π‖ ^ z' i)
        calc ‖π‖ ^ y' i ≤ c * c₂ * ‖π‖ ^ z' i / c₁ := hdiv
          _ = c * (c₂ / c₁) * ‖π‖ ^ z' i := by ring
      have h2' : (c₂ / c₁) / c ≤ ‖π‖ ^ (y' i - z' i) := by
        rw [Real.rpow_sub hπ0, le_div_iff₀ (Real.rpow_pos_of_pos hπ0 _)]
        have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
        have hmul : c₂ * ‖π‖ ^ z' i ≤ c * c₁ * ‖π‖ ^ y' i := by linarith
        have hdiv := div_le_div_of_nonneg_right hmul (mul_pos hc_pos hc₁).le
        calc c₂ / c₁ / c * ‖π‖ ^ z' i = c₂ * ‖π‖ ^ z' i / (c * c₁) := by ring
          _ ≤ c * c₁ * ‖π‖ ^ y' i / (c * c₁) := hdiv
          _ = ‖π‖ ^ y' i := mul_div_cancel_left₀ _ (mul_pos hc_pos hc₁).ne'
      have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
      have hdiv_pos : 0 < c₂ / c₁ := div_pos hc₂ hc₁
      have hlog1 := Real.log_le_log (Real.rpow_pos_of_pos hπ0 _) h1'
      have hlog2 := Real.log_le_log (div_pos hdiv_pos hc_pos) h2'
      rw [Real.log_rpow hπ0, Real.log_mul hc_pos.ne' hdiv_pos.ne'] at hlog1
      rw [Real.log_rpow hπ0, Real.log_div hdiv_pos.ne' hc_pos.ne'] at hlog2
      have hlog_inv : Real.log ‖π‖ = -Real.log ‖π‖⁻¹ := by rw [Real.log_inv, neg_neg]
      rw [hlog_inv] at hlog1 hlog2
      rw [abs_le]
      constructor
      · rw [← mul_le_mul_iff_right₀ hlogq, mul_neg, mul_div_cancel₀ _ hlogq.ne', mul_add,
          mul_div_cancel₀ _ hlogq.ne']; linarith
      · rw [← mul_le_mul_iff_right₀ hlogq, mul_add, mul_div_cancel₀ _ hlogq.ne',
          mul_div_cancel₀ _ hlogq.ne']; linarith
    have hsq_le : (@dist _ instM.toDist (btP π A y) (btP π B z)) ^ 2 ≤ (κ * Real.log c) ^ 2 := by
      rw [hA', hB', hdist_apt]
      have hterm : ∀ i l : Fin a, ((y' i - y' l) - (z' i - z' l)) ^ 2 ≤
          (2 * Real.log c / Real.log ‖π‖⁻¹) ^ 2 := fun i l => by
        set shift := Real.log (c₂ / c₁) / Real.log ‖π‖⁻¹
        have habs : |(y' i - y' l) - (z' i - z' l)| ≤ 2 * Real.log c / Real.log ‖π‖⁻¹ := by
          have hsplit : (y' i - y' l) - (z' i - z' l) =
              ((y' i - z' i) + shift) - ((y' l - z' l) + shift) := by ring
          rw [hsplit]
          calc |((y' i - z' i) + shift) - ((y' l - z' l) + shift)|
              ≤ |(y' i - z' i) + shift| + |(y' l - z' l) + shift| := abs_sub _ _
            _ ≤ Real.log c / Real.log ‖π‖⁻¹ + Real.log c / Real.log ‖π‖⁻¹ := by
                exact add_le_add (hratio i) (hratio l)
            _ = 2 * Real.log c / Real.log ‖π‖⁻¹ := by ring
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc ∑ i : Fin a, ∑ l : Fin a, ((y' i - y' l) - (z' i - z' l)) ^ 2
          ≤ ∑ _i : Fin a, ∑ _l : Fin a, (2 * Real.log c / Real.log ‖π‖⁻¹) ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hterm i l
        _ = (a : ℝ) * ((a : ℝ) * (2 * Real.log c / Real.log ‖π‖⁻¹) ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (κ * Real.log c) ^ 2 := by dsimp [κ]; ring
    have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg hc
    have hdist_nn : 0 ≤ @dist _ instM.toDist (btP π A y) (btP π B z) := @dist_nonneg _ instM.toPseudoMetricSpace _ _
    nlinarith [sq_nonneg (@dist _ instM.toDist (btP π A y) (btP π B z) - κ * Real.log c),
      mul_nonneg hκ_pos.le hlogc_nn]
  · -- Equivariance of `ballBT` under `Mˣ` conjugation!
    intro m g X
    let : Setoid (NormRep F a) := btSetoid π
    refine Quotient.inductionOn X fun ⟨A, y⟩ => ?_
    ext Z
    simp only [Set.mem_image]
    change (∃ W ∈ ballBT m (btP π A y), (g : M) * W * (↑g⁻¹ : M) = Z) ↔ Z ∈ ballBT m (btP π (g * A) y)
    rw [hball_char m (g * A) y Z]
    constructor
    · rintro ⟨W, hW, rfl⟩ i l
      rw [hball_char m A y W] at hW
      have hconj : (↑(g * A)⁻¹ : M) * ((g : M) * W * (↑g⁻¹ : M)) * ((g * A : Mˣ) : M) =
          (↑A⁻¹ : M) * W * (A : M) := by
        rw [mul_inv_rev, Units.val_mul, Units.val_mul]
        simp only [mul_assoc]
        rw [← mul_assoc (↑g⁻¹ : M) (g : M), Units.inv_mul, one_mul,
          ← mul_assoc (↑g⁻¹ : M) (g : M), Units.inv_mul, one_mul]
      rw [hconj]; exact hW i l
    · intro hZ
      refine ⟨(↑g⁻¹ : M) * Z * (g : M), (hball_char m A y _).mpr fun i l => ?_, ?_⟩
      · have hconj : (↑A⁻¹ : M) * ((↑g⁻¹ : M) * Z * (g : M)) * (A : M) =
            (↑(g * A)⁻¹ : M) * Z * ((g * A : Mˣ) : M) := by
          rw [mul_inv_rev, Units.val_mul, Units.val_mul]
          simp only [mul_assoc]
        rw [hconj]; exact hZ i l
      · simp only [mul_assoc]
        rw [← mul_assoc (g : M) (↑g⁻¹ : M), Units.mul_inv, one_mul, mul_one]

end BTMetric

end HcMatFourier
