import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace MFreq

open Matrix hiding zpow_neg
variable {F : Type*} [NontriviallyNormedField F] {a : ℕ}
private abbrev EM (F : Type*) (a : ℕ) := Matrix (Fin a) (Fin a) F

private def eSpan (O : Subring F) (g : Fin a → Fin a → F) :=
  Submodule.span O {v : Fin a → F | ∃ i, v = g i}

private theorem eGen (O : Subring F) (g : Fin a → Fin a → F) (j : Fin a) :
    g j ∈ eSpan O g := Submodule.subset_span ⟨j, rfl⟩

private theorem eTest (O : Subring F) (g : Fin a → Fin a → F) (Z : EM F a) :
    (∀ v ∈ eSpan O g, Z *ᵥ v ∈ eSpan O g) ↔ ∀ j, Z *ᵥ g j ∈ eSpan O g := by
  refine ⟨fun h j => h _ (eGen O g j), fun h => ?_⟩
  change eSpan O g ≤ (eSpan O g).comap (Z.mulVecLin.restrictScalars O)
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact h j

private theorem eCol (B : (EM F a)ˣ) (j : Fin a) :
    (↑B⁻¹ : EM F a) *ᵥ (B : EM F a).col j = Pi.single j 1 := by
  rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

private theorem eMem (O : Subring F) (B : (EM F a)ˣ) (d : Fin a → F)
    (hd : ∀ i, d i ≠ 0) (v : Fin a → F) :
    v ∈ eSpan O (fun i => d i • (B : EM F a).col i) ↔
      ∀ i, ((↑B⁻¹ : EM F a) *ᵥ v) i / d i ∈ O := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro i
      rw [Matrix.mulVec_smul, eCol, Pi.smul_apply, smul_eq_mul]
      by_cases h : i = j
      · subst i
        simp [hd]
      · simp [Pi.single_eq_of_ne h]
    | zero => simp
    | add x y _ _ hx hy =>
      intro i
      rw [Matrix.mulVec_add, Pi.add_apply, add_div]
      exact O.add_mem (hx i) (hy i)
    | smul c x _ hx =>
      intro i
      rw [Subring.smul_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
      exact O.mul_mem c.property (hx i)
  · intro h
    let w := (↑B⁻¹ : EM F a) *ᵥ v
    have hv : v = ∑ i, w i • (B : EM F a).col i := by
      calc
        v = (B : EM F a) *ᵥ w := by
          dsimp [w]
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
        _ = _ := by
          ext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
            Matrix.mulVec, dotProduct, mul_comm]
    rw [hv]
    apply Submodule.sum_mem
    intro i _
    have hi := (eSpan O (fun k => d k • (B : EM F a).col k)).smul_mem
      (⟨w i / d i, h i⟩ : O) (eGen O (fun k => d k • (B : EM F a).col k) i)
    rw [Subring.smul_def, smul_smul] at hi
    simpa only [div_mul_cancel₀ _ (hd i)] using hi

private theorem eMap (O : Subring F) (g : Fin a → Fin a → F) (c : F) :
    Submodule.map ((c • (LinearMap.id : (Fin a → F) →ₗ[F] (Fin a → F))).restrictScalars O)
      (eSpan O g) = eSpan O (fun i => c • g i) := by
  unfold eSpan
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨g i, ⟨i, rfl⟩, rfl⟩

private theorem eAction (A : (EM F a)ˣ) (k i : Fin a) (v : Fin a → F) :
    vecMulVec ((A : EM F a).col k) ((↑A⁻¹ : EM F a) i) *ᵥ v =
      ((↑A⁻¹ : EM F a) *ᵥ v) i • (A : EM F a).col k := by
  ext j
  change (∑ t, ((A : EM F a) j k * (↑A⁻¹ : EM F a) i t) * v t) =
    (∑ t, (↑A⁻¹ : EM F a) i t * v t) * (A : EM F a) j k
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro _ _
  ring

private theorem eHomo (O : Subring F) (hO : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (ha : 0 < a)
    (A B : (EM F a)ˣ) :
    {Z : EM F a | ∀ v ∈ eSpan O (A : EM F a).col, Z *ᵥ v ∈ eSpan O (A : EM F a).col} =
    {Z : EM F a | ∀ v ∈ eSpan O (B : EM F a).col, Z *ᵥ v ∈ eSpan O (B : EM F a).col} ↔
    ∃ c : F, c ≠ 0 ∧ eSpan O (B : EM F a).col =
      Submodule.map ((c • (LinearMap.id : (Fin a → F) →ₗ[F] (Fin a → F))).restrictScalars O)
        (eSpan O (A : EM F a).col) := by
  constructor
  · intro he
    have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
    let D := (↑A⁻¹ : EM F a) * (B : EM F a)
    obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin a × Fin a => ‖D p.1 p.2‖) Finset.univ_nonempty
    let c := D i j
    have hm (k l : Fin a) : ‖D k l‖ ≤ ‖c‖ := hmax (k,l) (Finset.mem_univ _)
    have hc : c ≠ 0 := by
      intro h
      have hz : D = 0 := by
        ext k l
        apply norm_le_zero_iff.mp
        simpa only [h, norm_zero] using hm k l
      exact (A⁻¹ * B).ne_zero hz
    refine ⟨c, hc, ?_⟩
    rw [eMap]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨l, rfl⟩
      apply (eMem O A (fun _ => c) (fun _ => hc) _).mpr
      intro k
      rw [hO, norm_div, div_le_iff₀ (norm_pos_iff.mpr hc), one_mul]
      exact hm k l
    · apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      let Z := vecMulVec ((A : EM F a).col k) ((↑A⁻¹ : EM F a) i)
      have hz : Z ∈ {T : EM F a | ∀ v ∈ eSpan O (A : EM F a).col,
          T *ᵥ v ∈ eSpan O (A : EM F a).col} := by
        apply (eTest O _ Z).mpr
        intro l
        dsimp only [Z]
        rw [eAction, eCol]
        by_cases h : i = l
        · subst l
          simpa using eGen O (A : EM F a).col k
        · simp [Pi.single_eq_of_ne h]
      rw [he] at hz
      have hmem := hz _ (eGen O (B : EM F a).col j)
      dsimp only [Z] at hmem
      rw [eAction] at hmem
      exact hmem
  · rintro ⟨c, hc, h⟩
    ext Z
    simp only [Set.mem_ofPred_eq, h]
    constructor
    · intro hz v hv
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      apply Submodule.mem_map.mpr
      exact ⟨Z *ᵥ w, hz w hw, (Matrix.mulVec_smul Z c w).symm⟩
    · intro hz v hv
      have hv' := hz _ (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
      obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp hv'
      change c • w = Z *ᵥ (c • v) at hwv
      rw [Matrix.mulVec_smul] at hwv
      rwa [← smul_right_injective _ hc hwv]

private theorem eReal (r t : ℝ) (hr : 0 < r) (m : ℕ) (x y : ℤ) :
    r ^ m * (r ^ (-y) * t) / r ^ (-x) ≤ 1 ↔
      t * r ^ (x-y) ≤ r ^ (-(m : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_sub₀ hr.ne',
    ← one_div (r ^ m), le_div_iff₀ (pow_pos hr m)]
  have he : r ^ m * ((r ^ y)⁻¹ * t) / (r ^ x)⁻¹ = t * (r ^ x / r ^ y) * r ^ m := by
    rw [div_inv_eq_mul, div_eq_mul_inv]
    ring
  rw [he]

theorem endo : ∀ (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
 [ProperSpace F] (O : Subring F) (π : F),
 (∀ x, x∈O ↔ ‖x‖≤1) → 0<‖π‖ → ‖π‖<1 →
 (∀ x:F, x≠0 → ∃ k:ℤ, ‖x‖=‖π‖^k) →
 ∀ a : ℕ, 0<a →
 let M := Matrix (Fin a) (Fin a) F
 let lat := fun B:Mˣ => Submodule.span O
   {v : Fin a → F | ∃ i, v=fun j => (B:M) j i}
 let endo := fun B:Mˣ => {Z:M | ∀ v∈lat B, Z.mulVec v∈lat B}
 (∀ A B:Mˣ, endo A=endo B ↔ ∃ c:F, c≠0 ∧
   lat B=Submodule.map ((c • (LinearMap.id : (Fin a → F) →ₗ[F] (Fin a → F))).restrictScalars O) (lat A)) ∧
  ∀ (B:Mˣ) (y:Fin a → ℤ) (m:ℕ),
 let L := Submodule.span O {v : Fin a → F | ∃ i,
   v=fun j => π^(-y i)*(B:M) j i}
 ∀ Z:M,
 ((∀ v∈L, (π^m • Z).mulVec v∈L) ↔
 ∀ i j, ‖((↑B⁻¹:M)*Z*(B:M)) i j‖*‖π‖^(y i-y j)≤‖π‖^(-(m:ℤ))) := by
  intro F _ _ _ O π hO hπ _ _ a ha M lat endo
  refine ⟨eHomo O hO ha, ?_⟩
  intro B y m L Z
  let d : Fin a → F := fun i => π ^ (-y i)
  have hd : ∀ i, d i ≠ 0 := fun i => zpow_ne_zero _ (norm_pos_iff.mp hπ)
  let g := fun i => d i • (B : M).col i
  change (∀ v ∈ eSpan O g, (π^m • Z) *ᵥ v ∈ eSpan O g) ↔ _
  rw [eTest]
  unfold g
  simp only [eMem O B d hd]
  rw [forall_comm]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.mulVec_mulVec, hO, norm_div, norm_mul, norm_mul, norm_pow]
  simp only [d, norm_zpow]
  exact eReal ‖π‖ ‖((↑B⁻¹ : M)*Z*(B:M)) i j‖ hπ m (y i) (y j)

end MFreq
