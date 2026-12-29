import Conjectures.EdgePublic.HcFirstVertexPiecesAndFiniteTemplates
import Conjectures.EdgePublic.HcFiniteTestAveragesAndEscapingFrequency
import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness
import Conjectures.EdgePublic.HcMatrixFrequencyBallsAndVertices
import Conjectures.EdgePublic.HcMatrixFourierIntegrabilityAndFiniteRank.P2FourierTransform
import Conjectures.EdgePublic.HcMatrixFourierIntegrabilityAndFiniteRank.P3dVertexGeometry

open scoped BigOperators Pointwise ENNReal
open MeasureTheory

namespace HcMatFourier

section P4Helpers

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

/-- The compact open subgroup `GL_a(O_F) = {g : Mˣ | unitO g}`. -/
def unitOSubgroup (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] (a : ℕ) :
    Subgroup (Matrix (Fin a) (Fin a) F)ˣ where
  carrier := {g | unitO g}
  mul_mem' := fun hA hB => unitO_mul _ _ hA hB
  one_mem' := unitO_one
  inv_mem' := fun hA => unitO_inv _ hA

lemma mem_unitOSubgroup {a : ℕ} (g : (Matrix (Fin a) (Fin a) F)ˣ) :
    g ∈ unitOSubgroup F a ↔ unitO g := Iff.rfl

lemma isClopen_unitOSubgroup {a : ℕ} :
    IsClopen (unitOSubgroup F a : Set (Matrix (Fin a) (Fin a) F)ˣ) := by
  let M := Matrix (Fin a) (Fin a) F
  have hB : IsClopen (ballM (F := F) (a := a) 2 0) := isClopen_ballM one_lt_two 0
  have hBop : IsClopen (MulOpposite.unop ⁻¹' ballM (F := F) (a := a) 2 0 : Set Mᵐᵒᵖ) :=
    hB.preimage MulOpposite.continuous_unop
  have hprod : IsClopen (ballM (F := F) (a := a) 2 0 ×ˢ
      (MulOpposite.unop ⁻¹' ballM (F := F) (a := a) 2 0 : Set Mᵐᵒᵖ)) := hB.prod hBop
  have heq : (unitOSubgroup F a : Set Mˣ) =
      (Units.embedProduct M) ⁻¹' (ballM (F := F) (a := a) 2 0 ×ˢ
        (MulOpposite.unop ⁻¹' ballM (F := F) (a := a) 2 0 : Set Mᵐᵒᵖ)) := by
    ext g
    change unitO g ↔ (∀ i j, ‖(g : M) i j‖ ≤ (2 : ℝ) ^ ((0 : ℤ) : ℝ)) ∧
      (∀ i j, ‖(↑g⁻¹ : M) i j‖ ≤ (2 : ℝ) ^ ((0 : ℤ) : ℝ))
    simp only [Int.cast_zero, Real.rpow_zero]
    unfold unitO
    exact ⟨fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩,
      fun ⟨h1, h2⟩ i j => ⟨h1 i j, h2 i j⟩⟩
  rw [heq]
  exact hprod.preimage (Units.isEmbedding_embedProduct (M := M)).continuous

lemma isCompact_unitOSubgroup [ProperSpace F] {a : ℕ} :
    IsCompact (unitOSubgroup F a : Set (Matrix (Fin a) (Fin a) F)ˣ) := by
  let M := Matrix (Fin a) (Fin a) F
  let homeoOp : M ≃ₜ Mᵐᵒᵖ :=
    { toFun := MulOpposite.op
      invFun := MulOpposite.unop
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := MulOpposite.continuous_op
      continuous_invFun := MulOpposite.continuous_unop }
  have hB : IsCompact (ballM (F := F) (a := a) 2 0) := isCompact_ballM 2 0
  have hBop : IsCompact (MulOpposite.unop ⁻¹' ballM (F := F) (a := a) 2 0 : Set Mᵐᵒᵖ) :=
    homeoOp.symm.isCompact_preimage.mpr hB
  have hK : IsCompact (ballM (F := F) (a := a) 2 0 ×ˢ
      (MulOpposite.unop ⁻¹' ballM (F := F) (a := a) 2 0 : Set Mᵐᵒᵖ)) := hB.prod hBop
  have hcl : IsClosed {p : M × Mᵐᵒᵖ | p.1 * p.2.unop = 1 ∧ p.2.unop * p.1 = 1} :=
    (isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd)) continuous_const).inter
      (isClosed_eq ((MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst) continuous_const)
  have hcomp_img : IsCompact ((ballM (F := F) (a := a) 2 0 ×ˢ
      (MulOpposite.unop ⁻¹' ballM (F := F) (a := a) 2 0 : Set Mᵐᵒᵖ)) ∩
      {p : M × Mᵐᵒᵖ | p.1 * p.2.unop = 1 ∧ p.2.unop * p.1 = 1}) := hK.inter_right hcl
  have himg : (Units.embedProduct M) '' (unitOSubgroup F a : Set Mˣ) =
      (ballM (F := F) (a := a) 2 0 ×ˢ
        (MulOpposite.unop ⁻¹' ballM (F := F) (a := a) 2 0 : Set Mᵐᵒᵖ)) ∩
        {p : M × Mᵐᵒᵖ | p.1 * p.2.unop = 1 ∧ p.2.unop * p.1 = 1} := by
    ext ⟨A, Bop⟩
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage, ballM,
      Set.mem_ofPred_eq, Int.cast_zero, Real.rpow_zero]
    constructor
    · rintro ⟨g, hg, heq⟩
      have h1 : (g : M) = A := congrArg Prod.fst heq
      have h2 : MulOpposite.op (↑g⁻¹ : M) = Bop := congrArg Prod.snd heq
      have h2' : (↑g⁻¹ : M) = Bop.unop := by rw [← h2]; rfl
      subst h1
      exact ⟨⟨fun i j => (hg i j).1, fun i j => h2' ▸ (hg i j).2⟩,
        h2' ▸ Units.mul_inv g, h2' ▸ Units.inv_mul g⟩
    · rintro ⟨⟨hA, hB⟩, h1, h2⟩
      exact ⟨⟨A, Bop.unop, h1, h2⟩, fun i j => ⟨hA i j, hB i j⟩,
        Prod.ext rfl (MulOpposite.op_unop Bop)⟩
  rw [(Units.isEmbedding_embedProduct (M := M)).isCompact_iff, himg]
  exact hcomp_img

/-- Conjugating a matrix ball `ballM q m` by `A : Mˣ` yields a clopen compact set. -/
lemma ballG_clopen_compact [ProperSpace F] {a : ℕ} {q : ℝ} (hq : 1 < q)
    (A : (Matrix (Fin a) (Fin a) F)ˣ) (m : ℕ) :
    let M := Matrix (Fin a) (Fin a) F
    let S := {Z : M | ∀ i j, ‖((↑A⁻¹ : M) * Z * (A : M)) i j‖ ≤ q ^ (m : ℝ)}
    IsOpen S ∧ IsCompact S ∧ IsClosed S := by
  intro M S
  let h : M ≃ₜ M :=
    { toFun := fun Z => (↑A⁻¹ : M) * Z * (A : M)
      invFun := fun Z => (A : M) * Z * (↑A⁻¹ : M)
      left_inv := fun Z => by simp only [mul_assoc, Units.mul_inv, mul_one]; rw [← mul_assoc, Units.mul_inv, one_mul]
      right_inv := fun Z => by simp only [mul_assoc, Units.inv_mul, mul_one]; rw [← mul_assoc, Units.inv_mul, one_mul]
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  have hS : S = h ⁻¹' ballM (F := F) (a := a) q (m : ℤ) := by
    ext Z
    change (∀ i j, ‖((↑A⁻¹ : M) * Z * (A : M)) i j‖ ≤ q ^ (m : ℝ)) ↔
      ∀ i j, ‖((↑A⁻¹ : M) * Z * (A : M)) i j‖ ≤ q ^ ((m : ℤ) : ℝ)
    simp only [Int.cast_natCast]
  have hcl : IsClopen (ballM (F := F) (a := a) q (m : ℤ)) := isClopen_ballM hq (m : ℤ)
  have hcp : IsCompact (ballM (F := F) (a := a) q (m : ℤ)) := isCompact_ballM q (m : ℤ)
  rw [hS]
  exact ⟨hcl.isOpen.preimage h.continuous, h.isCompact_preimage.mpr hcp, hcl.isClosed.preimage h.continuous⟩

omit [IsUltrametricDist F] in
/-- Continuity of every coefficient of `Z.charpoly` as a function of `Z : Matrix (Fin a) (Fin a) F`. -/
lemma continuous_charpoly_coeff {a : ℕ} (k : ℕ) :
    Continuous (fun Z : Matrix (Fin a) (Fin a) F => Z.charpoly.coeff k) := by
  let M := Matrix (Fin a) (Fin a) F
  have hmul : ∀ (p q : M → Polynomial F),
      (∀ n, Continuous (fun Z => (p Z).coeff n)) →
      (∀ n, Continuous (fun Z => (q Z).coeff n)) →
      ∀ n, Continuous (fun Z => (p Z * q Z).coeff n) := by
    intro p q hp hq n
    simp_rw [Polynomial.coeff_mul]
    exact continuous_sum_finset _ _ fun x _ => (hp x.1).mul (hq x.2)
  have hprod : ∀ (s : Finset (Fin a)) (f : Fin a → M → Polynomial F),
      (∀ i ∈ s, ∀ n, Continuous (fun Z => (f i Z).coeff n)) →
      ∀ n, Continuous (fun Z => (∏ i ∈ s, f i Z).coeff n) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      intro f _ n
      simp only [Finset.prod_empty]
      exact continuous_const
    | cons j s hj ih =>
      intro f hf n
      simp_rw [Finset.prod_cons]
      exact hmul (f j) (fun Z => ∏ i ∈ s, f i Z)
        (hf j (Finset.mem_cons_self j s))
        (ih f (fun i hi => hf i (Finset.mem_cons_of_mem hi))) n
  have hchar_entry : ∀ (i j : Fin a) (n : ℕ), Continuous (fun Z : M => (Matrix.charmatrix Z i j).coeff n) := by
    intro i j n
    have heq : (fun Z : M => (Matrix.charmatrix Z i j).coeff n) =
        fun Z => (if i = j then (Polynomial.X : Polynomial F).coeff n else 0) -
          (Polynomial.C (Z i j)).coeff n := funext fun Z => by
      by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix_apply_eq]
      · rw [Matrix.charmatrix_apply_ne _ _ _ hij]; simp [hij]
    rw [heq]
    refine continuous_const.sub ?_
    cases n with
    | zero =>
      simp only [Polynomial.coeff_C_zero]
      exact (continuous_apply j).comp (continuous_apply i)
    | succ m =>
      simp only [Polynomial.coeff_C_succ]
      exact continuous_const
  have hdet : (fun Z : M => Z.charpoly.coeff k) =
      fun Z => ∑ σ : Equiv.Perm (Fin a),
        ((Equiv.Perm.sign σ : ℤ) : F) * (∏ i : Fin a, Matrix.charmatrix Z (σ i) i).coeff k := by
    funext Z
    rw [Matrix.charpoly, Matrix.det_apply]
    change (Polynomial.lcoeff F k) (∑ σ : Equiv.Perm (Fin a), _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Polynomial.lcoeff_apply, Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  rw [hdet]
  exact continuous_sum_finset Finset.univ _ fun σ _ =>
    continuous_const.mul (hprod Finset.univ (fun i Z => Matrix.charmatrix Z (σ i) i)
      (fun i _ n => hchar_entry (σ i) i n) k)

/-- Exact characterization of `⋃ n, ball (g n) m` via bounded charpoly coefficients of `π^m • Z`!
It is CLOSED and `Mˣ`-conjugation-invariant! -/
lemma union_ballG_eq_charpoly [ProperSpace F] {a : ℕ} {π : F} {q : ℝ}
    (ha : 1 < a) (hq : 1 < q) (hπq : ‖π‖ = q⁻¹)
    (hval : ∀ r : F, r ≠ 0 → ∃ k : ℤ, ‖r‖ = ‖π‖ ^ k)
    (g : ℕ → (Matrix (Fin a) (Fin a) F)ˣ)
    (hrep : ∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∃ n : ℕ, ∃ k : (Matrix (Fin a) (Fin a) F)ˣ, ∃ c : Fˣ,
      unitO k ∧ (A : Matrix (Fin a) (Fin a) F) =
        (g n : Matrix (Fin a) (Fin a) F) * (k : Matrix (Fin a) (Fin a) F) *
          Matrix.diagonal (fun _ => (c : F)))
    (m : ℕ) :
    let M := Matrix (Fin a) (Fin a) F
    let ball := fun (A : Mˣ) => {Z : M | ∀ i j, ‖((↑A⁻¹ : M) * Z * (A : M)) i j‖ ≤ q ^ (m : ℝ)}
    let U := ⋃ n : ℕ, ball (g n)
    U = {Z : M | ∀ k < a, ‖(π ^ m • Z).charpoly.coeff k‖ ≤ 1} ∧
    IsClosed U ∧
    ∀ (A : Mˣ) (Z : M), Z ∈ U → (A : M) * Z * (↑A⁻¹ : M) ∈ U := by
  intro M ball U
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hπ0 : 0 < ‖π‖ := by rw [hπq]; exact inv_pos.mpr hq0
  have hπ1 : ‖π‖ < 1 := by rw [hπq]; exact inv_lt_one_of_one_lt₀ hq
  have ha0 : 0 < a := by omega
  let O_ring : Subring F :=
    { carrier := {x : F | ‖x‖ ≤ 1}
      mul_mem' := fun hx hy => by
        rw [Set.mem_ofPred_eq, norm_mul]
        exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans (by norm_num)
      one_mem' := by simp
      zero_mem' := by simp
      neg_mem' := fun hx => by simpa using hx, add_mem' := fun hx hy => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy) }
  have hO_mem : ∀ x : F, x ∈ O_ring ↔ ‖x‖ ≤ 1 := fun _ => Iff.rfl
  have hpart4 := Conjectures.EdgePublic.HcMatrixFrequencyBallsAndVertices.{0, 0, _}.2.2.2.1
    F O_ring π hO_mem hπ0 hπ1 hval a ha0
  have hqm_eq : q ^ (m : ℝ) = ‖π‖ ^ (-(m : ℤ)) := by
    rw [hπq, inv_zpow, zpow_neg, inv_inv, zpow_natCast, Real.rpow_natCast]
  have hU_eq : U = {Z : M | ∀ k < a, ‖(π ^ m • Z).charpoly.coeff k‖ ≤ 1} := by
    ext Z
    simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩ k _
      let Z' : M := (↑(g n)⁻¹ : M) * Z * (g n : M)
      have hchar_eq : (π ^ m • Z).charpoly = (π ^ m • Z').charpoly := by
        have hconj : π ^ m • Z' = (↑(g n)⁻¹ : M) * (π ^ m • Z) * (g n : M) := by
          dsimp [Z']; rw [Matrix.mul_smul, Matrix.smul_mul]
        rw [hconj, Matrix.charpoly_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
      rw [hchar_eq]
      have hZ'_le : ∀ i j : Fin a, ‖(π ^ m • Z') i j‖ ≤ 1 := fun i j => by
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, hπq, inv_pow]
        have h1 : ‖Z' i j‖ ≤ q ^ m := by
          have := hn i j
          rwa [Real.rpow_natCast] at this
        have h2 : (q ^ m)⁻¹ * ‖Z' i j‖ ≤ (q ^ m)⁻¹ * q ^ m :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hq0.le m))
        rwa [inv_mul_cancel₀ (pow_ne_zero m hq0.ne')] at h2
      let M_O : Matrix (Fin a) (Fin a) O_ring := Matrix.of fun i j => ⟨(π ^ m • Z') i j, hZ'_le i j⟩
      have hmap : M_O.map O_ring.subtype = π ^ m • Z' := by ext i j; rfl
      rw [← hmap, Matrix.charpoly_map, Polynomial.coeff_map]
      exact (M_O.charpoly.coeff k).property
    · intro hZ
      obtain ⟨hstab, A, hA_lat⟩ := hpart4.1 Z m 1 hZ
      rw [hA_lat] at hstab
      have hA_ball := (hpart4.2.2.2.2 A (fun _ => 0) m Z).mp (by
        have hset : {v : Fin a → F | ∃ i, v = fun j => π ^ (-(0 : ℤ)) * (A : M) j i} =
            {v : Fin a → F | ∃ i, v = fun j => (A : M) j i} := by
          ext v; simp
        rw [hset]; exact hstab)
      obtain ⟨n, k, c, hk, hA_rep⟩ := hrep A
      refine ⟨n, fun i j => ?_⟩
      have hA_unit : A = g n * k * diagScalarUnit (a := a) c := by
        ext p q'; exact congrFun (congrFun hA_rep p) q'
      have hconj_eq : (↑(g n)⁻¹ : M) * Z * (g n : M) =
          (k : M) * ((↑A⁻¹ : M) * Z * (A : M)) * (↑k⁻¹ : M) := by
        let W : Matrix (Fin a) (Fin a) F := (↑k⁻¹ : M) * (↑(g n)⁻¹ : M) * Z * (g n : M) * (k : M)
        have hS_inv : (↑(diagScalarUnit (a := a) c)⁻¹ : M) * W * (diagScalarUnit (a := a) c : M) = W := by
          ext p q'
          change (Matrix.diagonal (fun _ : Fin a => (↑c⁻¹ : F)) * W *
            Matrix.diagonal (fun _ : Fin a => (c : F))) p q' = W p q'
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
          have hc_mul : (↑c⁻¹ : F) * (c : F) = 1 := Units.inv_mul c
          calc (↑c⁻¹ : F) * W p q' * (c : F) = ((↑c⁻¹ : F) * (c : F)) * W p q' := by ring
            _ = W p q' := by rw [hc_mul, one_mul]
        have hA_inv : (↑A⁻¹ : M) * Z * (A : M) = (↑k⁻¹ : M) * ((↑(g n)⁻¹ : M) * Z * (g n : M)) * (k : M) := by
          rw [hA_unit]
          simp only [mul_inv_rev, Units.val_mul, mul_assoc]
          have h1 : (↑(diagScalarUnit (a := a) c)⁻¹ : M) * ((↑k⁻¹ : M) * ((↑(g n)⁻¹ : M) *
              (Z * ((g n : M) * ((k : M) * (diagScalarUnit (a := a) c : M)))))) =
              (↑(diagScalarUnit (a := a) c)⁻¹ : M) * W * (diagScalarUnit (a := a) c : M) := by
            dsimp only [W]; simp only [mul_assoc]
          rw [h1, hS_inv]
          dsimp only [W]; simp only [mul_assoc]
        rw [hA_inv]
        simp only [mul_assoc]
        rw [← mul_assoc (k : M) (↑k⁻¹ : M), Units.mul_inv, one_mul, mul_one]
      rw [hconj_eq, hqm_eq]
      change ‖∑ l : Fin a, (∑ r : Fin a, (k : M) i r * ((↑A⁻¹ : M) * Z * (A : M)) r l) * (↑k⁻¹ : M) l j‖ ≤ _
      refine ultrametric_norm_sum_le Finset.univ _ (zpow_nonneg hπ0.le _) fun l _ => ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (hk l j).2 (norm_nonneg _)).trans ?_
      rw [mul_one]
      refine ultrametric_norm_sum_le Finset.univ _ (zpow_nonneg hπ0.le _) fun r _ => ?_
      rw [norm_mul]
      have hrl : ‖((↑A⁻¹ : M) * Z * (A : M)) r l‖ ≤ ‖π‖ ^ (-(m : ℤ)) := by
        have h := hA_ball r l
        rwa [sub_self, zpow_zero, mul_one] at h
      refine (mul_le_mul (hk i r).1 hrl (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
  refine ⟨hU_eq, ?_, ?_⟩
  · rw [hU_eq]
    have hset : {Z : M | ∀ k < a, ‖(π ^ m • Z).charpoly.coeff k‖ ≤ 1} =
        ⋂ k : Fin a, (fun Z : M => ‖(π ^ m • Z).charpoly.coeff k.val‖) ⁻¹' Set.Iic 1 := by
      ext Z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
      exact ⟨fun h k => h k.val k.isLt, fun h k hk => h ⟨k, hk⟩⟩
    have hsmul_cont : Continuous (fun Z : M => π ^ m • Z) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
    rw [hset]
    exact isClosed_iInter fun k =>
      isClosed_Iic.preimage (((continuous_charpoly_coeff k.val).comp hsmul_cont).norm)
  · intro A Z hZ
    rw [hU_eq] at hZ ⊢
    intro k hk
    have hconj : π ^ m • ((A : M) * Z * (↑A⁻¹ : M)) = (A : M) * (π ^ m • Z) * (↑A⁻¹ : M) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hconj, Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    exact hZ k hk

omit [IsUltrametricDist F] in
/-- Probability Haar measure on a compact second-countable topological group is right-invariant! -/
lemma haarProb_map_mul_right {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (u : G) :
    Measure.map (fun k : G => k * u) μ = μ := by
  let ν : Measure G := Measure.map (fun k : G => k * u) μ
  have hcont : Continuous (fun k : G => k * u) := continuous_id.mul continuous_const
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.map_apply hcont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hfin : IsFiniteMeasureOnCompacts ν := inferInstance
  have hleft : ν.IsMulLeftInvariant := ⟨fun g => by
    have hmulg : Continuous (fun x : G => g * x) := continuous_const.mul continuous_id
    change Measure.map (fun x : G => g * x) (Measure.map (fun k : G => k * u) μ) =
      Measure.map (fun k : G => k * u) μ
    rw [Measure.map_map hmulg.measurable hcont.measurable]
    have hcomp : ((fun k : G => g * k) ∘ (fun k : G => k * u)) = (fun k : G => k * u) ∘ (fun k : G => g * k) :=
      funext fun k => by simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hcont.measurable hmulg.measurable,
      map_mul_left_eq_self μ g]⟩
  have hsmul : ν = Measure.haarScalarFactor ν μ • μ := Measure.isMulLeftInvariant_eq_smul ν μ
  have h1 : (1 : ℝ≥0∞) = (Measure.haarScalarFactor ν μ : ℝ≥0∞) := by
    have hu := congrArg (fun m : Measure G => m Set.univ) hsmul
    simpa [smul_apply, measure_univ] using hu
  have hsf : Measure.haarScalarFactor ν μ = 1 := by exact_mod_cast h1.symm
  change ν = μ
  rw [hsmul, hsf, one_smul]

omit [IsUltrametricDist F] in
/-- Locally constant `{0, 1}` indicator of a clopen compact set `S ⊆ M`. -/
noncomputable def clopenIndicator {a : ℕ} {S : Set (Matrix (Fin a) (Fin a) F)} (hS : IsClopen S) :
    LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ :=
  letI : DecidablePred (· ∈ S) := Classical.decPred _
  ⟨fun Z => if Z ∈ S then (1 : ℂ) else 0, by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro c
    by_cases hc1 : c = 1
    · subst hc1
      have heq : (fun Z => if Z ∈ S then (1 : ℂ) else 0) ⁻¹' {1} = S := by
        ext Z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        by_cases hZ : Z ∈ S <;> simp [hZ]
      rw [heq]; exact hS.isOpen
    · by_cases hc0 : c = 0
      · subst hc0
        have heq : (fun Z => if Z ∈ S then (1 : ℂ) else 0) ⁻¹' {0} = Sᶜ := by
          ext Z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
          by_cases hZ : Z ∈ S <;> simp [hZ]
        rw [heq]; exact hS.isClosed.isOpen_compl
      · have heq : (fun Z => if Z ∈ S then (1 : ℂ) else 0) ⁻¹' {c} = ∅ := by
          ext Z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          by_cases hZ : Z ∈ S <;> simp [hZ, Ne.symm hc1, Ne.symm hc0]
        rw [heq]; exact isOpen_empty⟩

omit [IsUltrametricDist F] in
lemma clopenIndicator_apply_eq_one {a : ℕ} {S : Set (Matrix (Fin a) (Fin a) F)} (hS : IsClopen S)
    (Z : Matrix (Fin a) (Fin a) F) : clopenIndicator hS Z = 1 ↔ Z ∈ S := by
  unfold clopenIndicator
  simp only [LocallyConstant.coe_mk]
  split_ifs with hZ <;> simp [hZ]

omit [IsUltrametricDist F] in
lemma clopenIndicator_apply_eq_zero {a : ℕ} {S : Set (Matrix (Fin a) (Fin a) F)} (hS : IsClopen S)
    (Z : Matrix (Fin a) (Fin a) F) : clopenIndicator hS Z = 0 ↔ Z ∉ S := by
  unfold clopenIndicator
  simp only [LocallyConstant.coe_mk]
  split_ifs with hZ <;> simp [hZ]

omit [IsUltrametricDist F] in
lemma hasCompactSupport_clopenIndicator {a : ℕ} {S : Set (Matrix (Fin a) (Fin a) F)}
    (hS : IsClopen S) (hcomp : IsCompact S) :
    HasCompactSupport (clopenIndicator hS : Matrix (Fin a) (Fin a) F → ℂ) := by
  have hsupp : Function.support (clopenIndicator hS : Matrix (Fin a) (Fin a) F → ℂ) = S := by
    ext Z; simp only [Function.mem_support, ne_eq, clopenIndicator_apply_eq_zero, not_not]
  rw [HasCompactSupport, tsupport, hsupp, hS.isClosed.closure_eq]
  exact hcomp

/-- Abstract linear algebra for Clause 7: if a finite list `test : Fin N → LC` separates
`W ↦ W (FT f)` on `InvDist` for all `f` supported in `C`, then there exist linear maps
`coef : Fin N → LC →ₗ[ℂ] ℂ` with `W (FT f) = ∑ i, coef i f * W (test i)`! -/
lemma exists_finite_rank_coef {a : ℕ} {K_typ : Type*} [TopologicalSpace K_typ]
    (K C : Set (Matrix (Fin a) (Fin a) K_typ))
    [Ring K_typ]
    (FT : LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ →ₗ[ℂ]
          LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ)
    {N : ℕ} (test : Fin N → LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ)
    (hsep : ∀ W : LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ →ₗ[ℂ] ℂ,
      (∀ A : (Matrix (Fin a) (Fin a) K_typ)ˣ, ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ,
        HasCompactSupport (f : Matrix (Fin a) (Fin a) K_typ → ℂ) →
        ∀ f' : LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ,
        (∀ Z, f' Z = f ((A : Matrix (Fin a) (Fin a) K_typ) * Z * (↑A⁻¹ : Matrix (Fin a) (Fin a) K_typ))) →
        W f' = W f) →
      (∀ f : LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ,
        HasCompactSupport (f : Matrix (Fin a) (Fin a) K_typ → ℂ) →
        (∀ Z ∈ tsupport (f : Matrix (Fin a) (Fin a) K_typ → ℂ),
          ¬∃ A : (Matrix (Fin a) (Fin a) K_typ)ˣ, ∃ Y ∈ K,
            Z = (A : Matrix (Fin a) (Fin a) K_typ) * Y * (↑A⁻¹ : Matrix (Fin a) (Fin a) K_typ)) →
        W f = 0) →
      (∀ i : Fin N, W (test i) = 0) →
      ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ,
        HasCompactSupport (f : Matrix (Fin a) (Fin a) K_typ → ℂ) →
        tsupport (f : Matrix (Fin a) (Fin a) K_typ → ℂ) ⊆ C → W (FT f) = 0) :
    ∃ coef : Fin N → LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ →ₗ[ℂ] ℂ,
      ∀ W : LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ →ₗ[ℂ] ℂ,
        (∀ A : (Matrix (Fin a) (Fin a) K_typ)ˣ, ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ,
          HasCompactSupport (f : Matrix (Fin a) (Fin a) K_typ → ℂ) →
          ∀ f' : LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ,
          (∀ Z, f' Z = f ((A : Matrix (Fin a) (Fin a) K_typ) * Z * (↑A⁻¹ : Matrix (Fin a) (Fin a) K_typ))) →
          W f' = W f) →
        (∀ f : LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ,
          HasCompactSupport (f : Matrix (Fin a) (Fin a) K_typ → ℂ) →
          (∀ Z ∈ tsupport (f : Matrix (Fin a) (Fin a) K_typ → ℂ),
            ¬∃ A : (Matrix (Fin a) (Fin a) K_typ)ˣ, ∃ Y ∈ K,
              Z = (A : Matrix (Fin a) (Fin a) K_typ) * Y * (↑A⁻¹ : Matrix (Fin a) (Fin a) K_typ)) →
          W f = 0) →
        ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) K_typ) ℂ,
          HasCompactSupport (f : Matrix (Fin a) (Fin a) K_typ → ℂ) →
          tsupport (f : Matrix (Fin a) (Fin a) K_typ → ℂ) ⊆ C →
          W (FT f) = ∑ i : Fin N, coef i f * W (test i) := by
  classical
  let M := Matrix (Fin a) (Fin a) K_typ
  let LC := LocallyConstant M ℂ
  let InvDist : Submodule ℂ (LC →ₗ[ℂ] ℂ) :=
    { carrier := {W |
        (∀ A : Mˣ, ∀ f : LC, HasCompactSupport (f : M → ℂ) →
          ∀ f' : LC, (∀ Z, f' Z = f ((A : M) * Z * (↑A⁻¹ : M))) → W f' = W f) ∧
        (∀ f : LC, HasCompactSupport (f : M → ℂ) →
          (∀ Z ∈ tsupport (f : M → ℂ), ¬∃ A : Mˣ, ∃ Y ∈ K, Z = (A : M) * Y * (↑A⁻¹ : M)) → W f = 0)}
      zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, add_mem' := fun {W₁ W₂} h1 h2 => ⟨fun A f hf f' hf' => by
          change W₁ f' + W₂ f' = W₁ f + W₂ f; rw [h1.1 A f hf f' hf', h2.1 A f hf f' hf'],
        fun f hf hs => by change W₁ f + W₂ f = 0; rw [h1.2 f hf hs, h2.2 f hf hs, add_zero]⟩
      smul_mem' := fun c {W} hW => ⟨fun A f hf f' hf' => by
          change c * W f' = c * W f; rw [hW.1 A f hf f' hf'],
        fun f hf hs => by change c * W f = 0; rw [hW.2 f hf hs, mul_zero]⟩ }
  let S_C : Submodule ℂ LC :=
    { carrier := {f : LC | HasCompactSupport (f : M → ℂ) ∧ tsupport (f : M → ℂ) ⊆ C}
      zero_mem' := ⟨HasCompactSupport.zero, by
        have h0 : ((0 : LC) : M → ℂ) = 0 := rfl
        rw [h0, tsupport_zero]; exact Set.empty_subset C⟩, add_mem' := fun {f₁ f₂} h1 h2 =>
        ⟨h1.1.add h2.1, (tsupport_add (f₁ : M → ℂ) (f₂ : M → ℂ)).trans (Set.union_subset h1.2 h2.2)⟩
      smul_mem' := fun c {f} hf =>
        ⟨hf.1.smul_left, (tsupport_smul_subset_right (fun _ : M => c) (f : M → ℂ)).trans hf.2⟩ }
  let ev : InvDist →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun W i => W.val (test i)
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  let R_ev : Submodule ℂ (Fin N → ℂ) := LinearMap.range ev
  obtain ⟨Q_ev, hQ_ev⟩ := Submodule.exists_isCompl R_ev
  let projR : (Fin N → ℂ) →ₗ[ℂ] R_ev := R_ev.projectionOnto Q_ev hQ_ev
  obtain ⟨Q_S, hQ_S⟩ := Submodule.exists_isCompl S_C
  let projS : LC →ₗ[ℂ] S_C := S_C.projectionOnto Q_S hQ_S
  have hwd : ∀ (f : S_C) (W₁ W₂ : InvDist), ev W₁ = ev W₂ → W₁.val (FT f.val) = W₂.val (FT f.val) := by
    intro f W₁ W₂ heq
    have h0 : ∀ i : Fin N, (W₁ - W₂).val (test i) = 0 := fun i => by
      have hi := congrFun heq i
      change W₁.val (test i) - W₂.val (test i) = 0
      exact sub_eq_zero.mpr hi
    have hres := hsep (W₁ - W₂).val (W₁ - W₂).property.1 (W₁ - W₂).property.2 h0 f.val f.property.1 f.property.2
    exact sub_eq_zero.mp hres
  let liftVal : S_C → R_ev → ℂ := fun f y => (Classical.choose y.property).val (FT f.val)
  have hlift_spec : ∀ (f : S_C) (W : InvDist), liftVal f ⟨ev W, ⟨W, rfl⟩⟩ = W.val (FT f.val) := by
    intro f W
    exact hwd f (Classical.choose (⟨W, rfl⟩ : ev W ∈ R_ev)) W (Classical.choose_spec (⟨W, rfl⟩ : ev W ∈ R_ev))
  let ψ_lin : S_C → R_ev →ₗ[ℂ] ℂ := fun f =>
    { toFun := liftVal f
      map_add' := fun y₁ y₂ => by
        obtain ⟨W₁, hW₁⟩ := y₁.property
        obtain ⟨W₂, hW₂⟩ := y₂.property
        have hy1 : y₁ = ⟨ev W₁, ⟨W₁, rfl⟩⟩ := Subtype.ext hW₁.symm
        have hy2 : y₂ = ⟨ev W₂, ⟨W₂, rfl⟩⟩ := Subtype.ext hW₂.symm
        have hy12 : y₁ + y₂ = ⟨ev (W₁ + W₂), ⟨W₁ + W₂, rfl⟩⟩ := Subtype.ext (by simp [hy1, hy2])
        rw [hy12, hy1, hy2, hlift_spec, hlift_spec, hlift_spec]; rfl
      map_smul' := fun c y => by
        obtain ⟨W, hW⟩ := y.property
        have hy : y = ⟨ev W, ⟨W, rfl⟩⟩ := Subtype.ext hW.symm
        have hcy : c • y = ⟨ev (c • W), ⟨c • W, rfl⟩⟩ := Subtype.ext (by simp [hy])
        rw [hcy, hy, hlift_spec, hlift_spec]; rfl }
  let coef_sub : Fin N → S_C →ₗ[ℂ] ℂ := fun i =>
    { toFun := fun f => ψ_lin f (projR (Pi.single i 1))
      map_add' := fun f₁ f₂ => by
        obtain ⟨W, hW⟩ := (projR (Pi.single i 1)).property
        have hq : projR (Pi.single i 1) = ⟨ev W, ⟨W, rfl⟩⟩ := Subtype.ext hW.symm
        change liftVal (f₁ + f₂) _ = liftVal f₁ _ + liftVal f₂ _
        rw [hq, hlift_spec, hlift_spec, hlift_spec]
        change W.val (FT (f₁.val + f₂.val)) = W.val (FT f₁.val) + W.val (FT f₂.val)
        rw [map_add, map_add]
      map_smul' := fun c f => by
        obtain ⟨W, hW⟩ := (projR (Pi.single i 1)).property
        have hq : projR (Pi.single i 1) = ⟨ev W, ⟨W, rfl⟩⟩ := Subtype.ext hW.symm
        change liftVal (c • f) _ = c * liftVal f _
        rw [hq, hlift_spec, hlift_spec]
        change W.val (FT (c • f.val)) = c * W.val (FT f.val)
        rw [map_smul, map_smul, smul_eq_mul] }
  refine ⟨fun i => (coef_sub i).comp projS, fun W hWinv hWsupp f hf hsub => ?_⟩
  let W' : InvDist := ⟨W, hWinv, hWsupp⟩
  let f' : S_C := ⟨f, hf, hsub⟩
  have hprojS : projS f = f' := Submodule.projectionOnto_apply_left hQ_S f'
  have hdecomp : ev W' = ∑ i : Fin N, (ev W' i) • Pi.single i (1 : ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hprojR : projR (ev W') = ⟨ev W', ⟨W', rfl⟩⟩ :=
    Submodule.projectionOnto_apply_left hQ_ev ⟨ev W', ⟨W', rfl⟩⟩
  calc W (FT f)
      = ψ_lin f' ⟨ev W', ⟨W', rfl⟩⟩ := (hlift_spec f' W').symm
    _ = ψ_lin f' (projR (ev W')) := by rw [hprojR]
    _ = ψ_lin f' (projR (∑ i : Fin N, (ev W' i) • Pi.single i (1 : ℂ))) := by rw [← hdecomp]
    _ = ∑ i : Fin N, (ev W' i) * ψ_lin f' (projR (Pi.single i 1)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, smul_eq_mul]
    _ = ∑ i : Fin N, ((coef_sub i).comp projS) f * W (test i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.comp_apply, hprojS, mul_comm]; rfl

end P4Helpers

section P4Master

variable {F : Type*} [NontriviallyNormedField F] [DecidableEq F] [IsUltrametricDist F]
  [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

/-- Conjugation pullback linear map `pull g f Z = f (g * Z * g⁻¹)` on `LocallyConstant M ℂ`. -/
def conjPull {a : ℕ} (g : (Matrix (Fin a) (Fin a) F)ˣ) :
    LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ]
    LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ where
  toFun f := ⟨fun Z => f ((g : Matrix (Fin a) (Fin a) F) * Z * (↑g⁻¹ : Matrix (Fin a) (Fin a) F)),
    f.isLocallyConstant.comp_continuous ((continuous_const.mul continuous_id).mul continuous_const)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bundled P4 output: cutoffs, finite templates, dominant coordinates, Equation (5.4),
Equation (5.5) uniform box `K'`, uniform translation precision `h_tpl`, finite test list `test`,
Clause 7 (`coef`), and Clause 10! -/
structure P4Bundle {a : ℕ} (π : F) (q : ℝ)
    (χ : Matrix (Fin a) (Fin a) F → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (FT : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ]
          LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (g : ℕ → (Matrix (Fin a) (Fin a) F)ˣ) (y : ℕ → Fin a → ℤ)
    (hfin : ∀ H : NNReal,
      {n : ℕ | Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y n i - y n j : ℤ) : ℝ) ^ 2) ≤ (H : ℝ)}.Finite)
    (m : ℕ) (K C : Set (Matrix (Fin a) (Fin a) F)) where
  cut : NNReal → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ
  hcut : ∀ H : NNReal, HasCompactSupport (cut H : Matrix (Fin a) (Fin a) F → ℂ) ∧
    ∀ Z : Matrix (Fin a) (Fin a) F,
      (cut H Z = 1 ↔ ∃ n : ℕ, Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y n i - y n j : ℤ) : ℝ) ^ 2) ≤ (H : ℝ) ∧
        ∀ i j, ‖((↑(g n)⁻¹ : Matrix (Fin a) (Fin a) F) * Z * (g n : Matrix (Fin a) (Fin a) F)) i j‖ ≤ q ^ (m : ℝ)) ∧
      (cut H Z = 0 ↔ ¬∃ n : ℕ, Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y n i - y n j : ℤ) : ℝ) ^ 2) ≤ (H : ℝ) ∧
        ∀ i j, ‖((↑(g n)⁻¹ : Matrix (Fin a) (Fin a) F) * Z * (g n : Matrix (Fin a) (Fin a) F)) i j‖ ≤ q ^ (m : ℝ))
  r : ℕ
  tpl : Fin r → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ
  htpl_supp : ∀ j : Fin r, HasCompactSupport (tpl j : Matrix (Fin a) (Fin a) F → ℂ)
  lam : ℕ → Fin a → ℤ
  idx : ℕ → Fin r
  k_rep : ℕ → unitOSubgroup F a
  hlam_anti : ∀ n : ℕ, Antitone (lam n)
  hlam_last : ∀ (ha : 0 < a) (n : ℕ), lam n ⟨a - 1, by omega⟩ = 0
  hlam_sq : ∀ n : ℕ, (∑ i : Fin a, ∑ j : Fin a, ((lam n i - lam n j : ℤ) : ℝ) ^ 2) =
    ∑ i : Fin a, ∑ j : Fin a, ((y n i - y n j : ℤ) : ℝ) ^ 2
  hgn_rep : ∀ (hπ_ne : π ≠ 0) (n : ℕ),
    btP π (g n) (fun _ => 0) = btP π ((k_rep n : (Matrix (Fin a) (Fin a) F)ˣ) * diagZpowUnit hπ_ne (lam n)) (fun _ => 0)
  htpl_avoid : ∀ (n : ℕ) (Z : Matrix (Fin a) (Fin a) F), tpl (idx n) Z ≠ 0 →
    (∀ i j, ‖Z i j‖ ≤ ‖π‖ ^ (-(m : ℤ))) ∧
    ∀ w : Fin a → ℤ,
      (∑ i : Fin a, ∑ j : Fin a, (((lam n i - w i) - (lam n j - w j) : ℤ) : ℝ) ^ 2) <
        (∑ i : Fin a, ∑ j : Fin a, ((lam n i - lam n j : ℤ) : ℝ) ^ 2) →
      ¬(∀ i j, ‖Z i j‖ * ‖π‖ ^ ((w i - w j : ℤ) : ℝ) ≤ ‖π‖ ^ (-(m : ℤ)))
  instM_O : MeasurableSpace (unitOSubgroup F a)
  instB_O : @BorelSpace (unitOSubgroup F a) _ instM_O
  μO : @Measure (unitOSubgroup F a) instM_O
  hμO_haar : @Measure.IsHaarMeasure (unitOSubgroup F a) _ _ instM_O μO
  hμO_prob : @IsProbabilityMeasure (unitOSubgroup F a) instM_O μO
  hμO_right : ∀ u : unitOSubgroup F a, @Measure.map _ _ instM_O instM_O (fun k => k * u) μO = μO
  heq54 : ∀ (hπ_ne : π ≠ 0) (W : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ),
    (∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      ∀ f' : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      (∀ Z, f' Z = f ((A : Matrix (Fin a) (Fin a) F) * Z * (↑A⁻¹ : Matrix (Fin a) (Fin a) F))) → W f' = W f) →
    ∀ (H : NNReal) (X : Matrix (Fin a) (Fin a) F),
      W (cut H * χ X) = ∑ n ∈ (hfin H).toFinset,
        @MeasureTheory.integral (unitOSubgroup F a) ℂ _ _ instM_O μO
          (fun k => W (tpl (idx n) * χ ((↑(diagZpowUnit hπ_ne (lam n))⁻¹ : Matrix (Fin a) (Fin a) F) *
            (↑(k : (Matrix (Fin a) (Fin a) F)ˣ)⁻¹ : Matrix (Fin a) (Fin a) F) * X *
            ((k : (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F) *
            (diagZpowUnit hπ_ne (lam n) : Matrix (Fin a) (Fin a) F))))
  K' : Set (Matrix (Fin a) (Fin a) F)
  hK'_comp : IsCompact K'
  B_box : ℕ
  hC_box : ∀ X ∈ C, ∀ i j, ‖X i j‖ ≤ q ^ (B_box : ℝ)
  hK'_box : ∀ Z ∈ K', ∀ i j, ‖Z i j‖ ≤ q ^ (B_box : ℝ)
  heq55 : ∀ (hπ_ne : π ≠ 0) (W : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ),
    (∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      ∀ f' : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      (∀ Z, f' Z = f ((A : Matrix (Fin a) (Fin a) F) * Z * (↑A⁻¹ : Matrix (Fin a) (Fin a) F))) → W f' = W f) →
    ∀ (n : ℕ) (k : unitOSubgroup F a) (X : Matrix (Fin a) (Fin a) F), X ∈ C →
      let Y : Matrix (Fin a) (Fin a) F :=
        (↑(diagZpowUnit hπ_ne (lam n))⁻¹ : Matrix (Fin a) (Fin a) F) *
        (↑(k : (Matrix (Fin a) (Fin a) F)ˣ)⁻¹ : Matrix (Fin a) (Fin a) F) * X *
        ((k : (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F) *
        (diagZpowUnit hπ_ne (lam n) : Matrix (Fin a) (Fin a) F)
      W (tpl (idx n) * χ Y) ≠ 0 → Y ∈ K'
  h_tpl : ℕ
  htpl_shift : ∀ (j : Fin r) (X V : Matrix (Fin a) (Fin a) F),
    (∀ i l, ‖V i l‖ ≤ q ^ (-(h_tpl : ℝ))) → tpl j * χ (X + V) = tpl j * χ X
  N : ℕ
  test : Fin N → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ
  htest_supp : ∀ l : Fin N, HasCompactSupport (test l : Matrix (Fin a) (Fin a) F → ℂ)
  htest_cov : ∀ (j : Fin r) (Y : Matrix (Fin a) (Fin a) F), Y ∈ K' →
    ∃ l : Fin N, tpl j * χ Y = test l
  coef : Fin N → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ
  hclause7 : ∀ W : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ,
    (∀ A : (Matrix (Fin a) (Fin a) F)ˣ, ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      ∀ f' : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      (∀ Z, f' Z = f ((A : Matrix (Fin a) (Fin a) F) * Z * (↑A⁻¹ : Matrix (Fin a) (Fin a) F))) → W f' = W f) →
    (∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      (∀ Z ∈ tsupport (f : Matrix (Fin a) (Fin a) F → ℂ),
        ¬∃ A : (Matrix (Fin a) (Fin a) F)ˣ, ∃ Y ∈ K,
          Z = (A : Matrix (Fin a) (Fin a) F) * Y * (↑A⁻¹ : Matrix (Fin a) (Fin a) F)) → W f = 0) →
    ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      tsupport (f : Matrix (Fin a) (Fin a) F → ℂ) ⊆ C →
      W (FT f) = ∑ l : Fin N, coef l f * W (test l)
  hclause10 : ∀ W : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ,
    (∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      (∀ Z ∈ tsupport (f : Matrix (Fin a) (Fin a) F → ℂ),
        ¬∃ A : (Matrix (Fin a) (Fin a) F)ˣ, ∃ Y ∈ K,
          Z = (A : Matrix (Fin a) (Fin a) F) * Y * (↑A⁻¹ : Matrix (Fin a) (Fin a) F)) → W f = 0) →
    ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      ∃ H : NNReal, ∀ H' : NNReal, H ≤ H' → W (cut H' * FT f) = W (FT f)

omit [DecidableEq F] [MeasurableSpace F] [BorelSpace F] in
/-- Main P4 construction theorem: builds the entire `P4Bundle` from `P2`, `P3d`, and verified community `Hc*`! -/
theorem exists_p4_bundle {a : ℕ} {π : F} {q : ℝ}
    (ha : 1 < a) (hq : 1 < q) (hπq : ‖π‖ = q⁻¹)
    (hval : ∀ r : F, r ≠ 0 → ∃ k : ℤ, ‖r‖ = ‖π‖ ^ k)
    (μ : @Measure (Matrix (Fin a) (Fin a) F) (borel (Matrix (Fin a) (Fin a) F)))
    (ψ : F → ℂ) (χ : Matrix (Fin a) (Fin a) F → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (hψ_lc : IsLocallyConstant ψ) (hψ0 : ψ 0 = 1) (hψ_add : ∀ x y, ψ (x + y) = ψ x * ψ y)
    (hψ_norm : ∀ x, ‖ψ x‖ = 1) (hψ_nontriv : ∃ x, ψ x ≠ 1)
    (hχ : ∀ X Z, χ X Z = ψ (Matrix.trace (Z * X)))
    (FT : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ]
          LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (hFT : ∀ f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ,
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      HasCompactSupport (FT f : Matrix (Fin a) (Fin a) F → ℂ) ∧
      (∀ X, FT f X = @MeasureTheory.integral _ _ _ _ (borel (Matrix (Fin a) (Fin a) F)) μ
        (fun Z => f Z * ψ (Matrix.trace (Z * X)))))
    (hW_FT : ∀ (W : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ)
      (b f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ),
      HasCompactSupport (b : Matrix (Fin a) (Fin a) F → ℂ) →
      HasCompactSupport (f : Matrix (Fin a) (Fin a) F → ℂ) →
      W (b * FT f) = @MeasureTheory.integral _ _ _ _ (borel (Matrix (Fin a) (Fin a) F)) μ
        (fun X : Matrix (Fin a) (Fin a) F => W (b * χ X) * f X))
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
          Matrix.diagonal (fun _ => (c : F))) → i = j)
    (m : ℕ) (K C : Set (Matrix (Fin a) (Fin a) F))
    (hC_comp : IsCompact C)
    (hK_cov : ∀ Z ∈ K, ∃ n : ℕ, ∀ i j,
      ‖((↑(g n)⁻¹ : Matrix (Fin a) (Fin a) F) * Z * (g n : Matrix (Fin a) (Fin a) F)) i j‖ ≤ q ^ (m : ℝ)) :
    Nonempty (P4Bundle π q χ FT g y hfin m K C) := by
  classical
  let M := Matrix (Fin a) (Fin a) F
  let : MeasurableSpace M := borel M
  let LC := LocallyConstant M ℂ
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hπ0 : 0 < ‖π‖ := by rw [hπq]; exact inv_pos.mpr hq0
  have hπ1 : ‖π‖ < 1 := by rw [hπq]; exact inv_lt_one_of_one_lt₀ hq
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp hπ0.ne'
  have ha0 : 0 < a := by omega
  let ht : ℕ → ℝ := fun n => Real.sqrt (∑ i : Fin a, ∑ j : Fin a, ((y n i - y n j : ℤ) : ℝ) ^ 2)
  have hfinR : ∀ H : ℝ, {n : ℕ | ht n ≤ H}.Finite := fun H => by
    let H' : NNReal := ⟨max H 0, le_max_right _ _⟩
    exact (hfin H').subset fun n hn => by
      change ht n ≤ (H' : ℝ)
      exact le_trans hn (le_max_left H 0)
  -- Step 1: Building metric & vertex geometry (`P3b` + `P3d`)!
  obtain ⟨instM, ballBT, κ, hκ0, hdist_inv, hdist_apt, hcat, hnorm_lip, hball_char, hball_equiv⟩ :=
    exists_bt_metric_space (F := F) ha hπ0 hπ1
  obtain ⟨instAct, nb, hht_eq, hbtP_g0, hact_spec, hact_ball, hact_ht_unitO, hact_trans, hnb_equiv, hnb_red⟩ :=
    bt_vertex_geometry ha hπ0 hπ1 hval instM ballBT hdist_inv hdist_apt hball_char hball_equiv
      g y u v hdecomp hmono hfin hrep huniq
  have hqm_eq : q ^ (m : ℝ) = ‖π‖ ^ (-(m : ℤ)) := by
    rw [hπq, inv_zpow, zpow_neg, inv_inv, zpow_natCast, Real.rpow_natCast]
  let B : ℕ → Set M := fun n => {Z : M | ∀ i j, ‖((↑(g n)⁻¹ : M) * Z * (g n : M)) i j‖ ≤ q ^ (m : ℝ)}
  have hB_eq_ballBT : ∀ n : ℕ, B n = ballBT m (btP π (g n) (fun _ => 0)) := fun n => by
    ext Z
    dsimp only [B]
    rw [hball_char m (g n) (fun _ => 0) Z, hqm_eq]
    simp only [Set.mem_ofPred_eq, sub_self, Real.rpow_zero, mul_one]
  have hB_clopen : ∀ n : ℕ, IsOpen (B n) ∧ IsCompact (B n) ∧ IsClosed (B n) := fun n =>
    ballG_clopen_compact hq (g n) m
  -- Step 2: Pieces, `pre H`, `cut H`, and `O_sub`-invariance (`HcFirstVertexPiecesAndFiniteTemplates` Part 1 & 2)!
  have hp1 := Conjectures.EdgePublic.HcFirstVertexPiecesAndFiniteTemplates.{_, _, 0, 0, 0}.1 M B ht hmono hfinR hB_clopen
  let piece : ℕ → Set M := fun n => B n \ ⋃ j < n, B j
  let U : Set M := ⋃ n : ℕ, B n
  let pre : ℝ → Set M := fun H => ⋃ n, ⋃ (_ : ht n ≤ H), piece n
  have hpiece_disj : ∀ n k : ℕ, n ≠ k → Disjoint (piece n) (piece k) := hp1.1
  have hpiece_top : ∀ n : ℕ, IsOpen (piece n) ∧ IsCompact (piece n) ∧ IsClosed (piece n) := hp1.2.1
  have hpre_cov : ∀ S : Set M, IsCompact S → S ⊆ U → ∃ H : ℝ, ∀ H' ≥ H, S ⊆ pre H' := hp1.2.2.2.2.1
  have hpre_eq : ∀ H : ℝ, pre H = ⋃ n, ⋃ (_ : ht n ≤ H), B n := hp1.2.2.2.2.2.1
  have hpre_top : ∀ H : NNReal, IsClopen (pre (H : ℝ)) ∧ IsCompact (pre (H : ℝ)) := by
    intro H
    have heq : pre (H : ℝ) = ⋃ n ∈ (hfin H).toFinset, piece n := by
      ext Z
      simp only [pre, Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rfl
    rw [heq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact isClosed_biUnion_finset fun n _ => (hpiece_top n).2.2
    · exact isOpen_biUnion fun n _ => (hpiece_top n).1
    · exact (hfin H).toFinset.isCompact_biUnion fun n _ => (hpiece_top n).2.1
  let cut : NNReal → LC := fun H => clopenIndicator (hpre_top H).1
  have hcut_spec : ∀ H : NNReal, HasCompactSupport (cut H : M → ℂ) ∧
      ∀ Z : M,
        (cut H Z = 1 ↔ ∃ n : ℕ, ht n ≤ (H : ℝ) ∧ Z ∈ B n) ∧
        (cut H Z = 0 ↔ ¬∃ n : ℕ, ht n ≤ (H : ℝ) ∧ Z ∈ B n) := by
    intro H
    refine ⟨hasCompactSupport_clopenIndicator (hpre_top H).1 (hpre_top H).2, fun Z => ?_⟩
    have hmem : Z ∈ pre (H : ℝ) ↔ ∃ n : ℕ, ht n ≤ (H : ℝ) ∧ Z ∈ B n := by
      rw [hpre_eq (H : ℝ)]; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨(clopenIndicator_apply_eq_one (hpre_top H).1 Z).trans hmem,
      (clopenIndicator_apply_eq_zero (hpre_top H).1 Z).trans hmem.not⟩
  -- Step 3: Clause 10 via `union_ballG_eq_charpoly`!
  obtain ⟨_, hU_closed, hU_inv⟩ := union_ballG_eq_charpoly ha hq hπq hval g hrep m
  have hclause10 : ∀ W : LC →ₗ[ℂ] ℂ,
      (∀ f : LC, HasCompactSupport (f : M → ℂ) →
        (∀ Z ∈ tsupport (f : M → ℂ), ¬∃ A : Mˣ, ∃ Y ∈ K, Z = (A : M) * Y * (↑A⁻¹ : M)) → W f = 0) →
      ∀ f : LC, HasCompactSupport (f : M → ℂ) →
        ∃ H : NNReal, ∀ H' : NNReal, H ≤ H' → W (cut H' * FT f) = W (FT f) := by
    intro W hWsupp f hf
    have hFT_comp : HasCompactSupport (FT f : M → ℂ) := (hFT f hf).1
    let Kf : Set M := tsupport (FT f : M → ℂ) ∩ U
    have hKf_comp : IsCompact Kf := hFT_comp.isCompact.inter_right hU_closed
    obtain ⟨H₀, hH₀⟩ := hpre_cov Kf hKf_comp Set.inter_subset_right
    let H : NNReal := ⟨max H₀ 0, le_max_right _ _⟩
    refine ⟨H, fun H' hHH' => ?_⟩
    have hH'_ge : H₀ ≤ (H' : ℝ) := (le_max_left H₀ 0).trans (by exact_mod_cast hHH')
    have hKf_sub : Kf ⊆ pre (H' : ℝ) := hH₀ (H' : ℝ) hH'_ge
    have hdiff_comp : HasCompactSupport ((FT f - cut H' * FT f : LC) : M → ℂ) := by
      have h1 : HasCompactSupport ((cut H' * FT f : LC) : M → ℂ) := hFT_comp.mul_left
      exact hFT_comp.sub h1
    have hdiff_zero : W (FT f - cut H' * FT f) = 0 := by
      refine hWsupp _ hdiff_comp fun Z hZ hconj => ?_
      obtain ⟨A, Y, hY, rfl⟩ := hconj
      have hY_U : Y ∈ U := by
        obtain ⟨n, hn⟩ := hK_cov Y hY
        exact Set.mem_iUnion.mpr ⟨n, hn⟩
      have hZ_U : (A : M) * Y * (↑A⁻¹ : M) ∈ U := hU_inv A Y hY_U
      have hZ_ft : (A : M) * Y * (↑A⁻¹ : M) ∈ tsupport (FT f : M → ℂ) := by
        refine closure_mono (fun X hX => ?_) hZ
        intro h0
        apply hX
        change FT f X - cut H' X * FT f X = 0
        simp [h0]
      have hZ_pre : (A : M) * Y * (↑A⁻¹ : M) ∈ pre (H' : ℝ) := hKf_sub ⟨hZ_ft, hZ_U⟩
      obtain ⟨X, hXpre, hXsupp⟩ := mem_closure_iff.mp hZ (pre (H' : ℝ)) (hpre_top H').1.isOpen hZ_pre
      apply hXsupp
      change FT f X - cut H' X * FT f X = 0
      have h1 : cut H' X = 1 := (clopenIndicator_apply_eq_one (hpre_top H').1 X).mpr hXpre
      rw [h1, one_mul, sub_self]
    have hsub := map_sub W (FT f) (cut H' * FT f)
    rw [hdiff_zero] at hsub
    exact (sub_eq_zero.mp hsub.symm).symm
  -- Step 4: Neighbor reduction for `piece n` (`HcFirstVertexPiecesAndFiniteTemplates` Part 2)!
  have hp2 := Conjectures.EdgePublic.HcFirstVertexPiecesAndFiniteTemplates.{0, 0, _, 0, 0}.2.1
    F a π (m : ℤ) hπ0 hπ1 hval
  have hpiece_nb : ∀ n : ℕ, piece n = B n \ ⋃ z ∈ nb n, ⋃ (_ : z < n), B z := by
    have hred := (hp2.2.2 B nb fun y₀ z₀ hzlt => by
      obtain ⟨A, pos, t, S, ht0, ht1, hyB, hzB, hSsub, hSlt, hSmem⟩ := hnb_red m y₀ z₀ hzlt
      refine ⟨A, pos, t, S, ht0, ht1, ?_, ?_, hSsub, hSlt, fun u₀ hu₀ => ?_⟩
      · rw [hB_eq_ballBT y₀, hyB]; ext Z; simp
      · rw [hB_eq_ballBT z₀, hzB]; ext Z; simp
      · refine ⟨?_, (hSmem u₀ hu₀).2⟩
        rw [hB_eq_ballBT u₀, (hSmem u₀ hu₀).1]; ext Z; simp).2
    exact hred
  -- Step 5: Dominant coordinates `(k_rep n, lam n)` and finite templates `tpl : Fin r → LC`!
  choose k_raw lam_n hk_unitO hlam_anti hlam_last hgn_rep hlam_sq using fun n : ℕ =>
    exists_dominant_vertex_rep ha hπ0 (g n) (u n) (v n) (y n)
      (hdecomp n).1 (hdecomp n).2.1 (hdecomp n).2.2
  let k_rep : ℕ → unitOSubgroup F a := fun n => ⟨k_raw n, hk_unitO n⟩
  let g_dom : ℕ → Mˣ := fun n => (k_rep n : Mˣ) * diagZpowUnit hπ_ne (lam_n n)
  have hact_gdom_zero : ∀ n : ℕ, @SMul.smul Mˣ ℕ instAct.toSMul (g_dom n)⁻¹ n = 0 := by
    intro n
    have hinj := (btP_gn_inj ha hπ0 hval g hrep huniq).1
    refine hinj _ 0 ?_
    rw [hact_spec, hbtP_g0]
    have h1 : btP π ((g_dom n)⁻¹ * g n) (fun _ => 0) = (g_dom n)⁻¹ • btP π (g n) (fun _ => 0) := rfl
    rw [h1, hgn_rep n]
    change btP π ((g_dom n)⁻¹ * g_dom n) (fun _ => 0) = btP π 1 (fun _ => 0)
    rw [inv_mul_cancel]
  let S_n : ℕ → Finset ℕ := fun n => (nb 0).filter (fun u₀ => @SMul.smul Mˣ ℕ instAct.toSMul (g_dom n) u₀ < n)
  have hS_sub : ∀ n : ℕ, S_n n ⊆ nb 0 := fun n => Finset.filter_subset _ _
  let T_set : Finset ℕ → Set M := fun S => B 0 \ ⋃ u₀ ∈ S, B u₀
  have hT_clopen : ∀ S : Finset ℕ, IsClopen (T_set S) ∧ IsCompact (T_set S) := by
    intro S
    have hUo : IsOpen (⋃ u₀ ∈ S, B u₀) := isOpen_biUnion fun u₀ _ => (hB_clopen u₀).1
    have hUc : IsClosed (⋃ u₀ ∈ S, B u₀) := isClosed_biUnion_finset fun u₀ _ => (hB_clopen u₀).2.2
    exact ⟨⟨(hB_clopen 0).2.2.sdiff hUo, (hB_clopen 0).1.sdiff hUc⟩, (hB_clopen 0).2.1.diff hUo⟩
  have hpiece_conj : ∀ (n : ℕ) (Z : M),
      Z ∈ piece n ↔ (↑(g_dom n)⁻¹ : M) * Z * (g_dom n : M) ∈ T_set (S_n n) := by
    intro n Z
    have hconj_B : ∀ (A : Mˣ) (k : ℕ) (W : M),
        (A : M) * W * (↑A⁻¹ : M) ∈ B (@SMul.smul Mˣ ℕ instAct.toSMul A k) ↔ W ∈ B k := fun A k W => by
      rw [hB_eq_ballBT, hB_eq_ballBT, ← hact_ball m A k]
      constructor
      · rintro ⟨W', hW', hW'eq⟩
        have hEq : W' = W := by
          have h1 := congrArg (fun X => (↑A⁻¹ : M) * X * (A : M)) hW'eq
          simp only [mul_assoc, Units.inv_mul, mul_one] at h1
          rwa [← mul_assoc (↑A⁻¹ : M) (A : M), Units.inv_mul, one_mul,
            ← mul_assoc (↑A⁻¹ : M) (A : M), Units.inv_mul, one_mul] at h1
        rwa [← hEq]
      · intro hW; exact ⟨W, hW, rfl⟩
    have hconj_inv : ∀ (k : ℕ),
        (↑(g_dom n)⁻¹ : M) * Z * (g_dom n : M) ∈ B (@SMul.smul Mˣ ℕ instAct.toSMul (g_dom n)⁻¹ k) ↔ Z ∈ B k := by
      intro k
      have h := hconj_B (g_dom n)⁻¹ k Z
      rwa [inv_inv] at h
    rw [hpiece_nb n]
    simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, T_set]
    have hB0 : (↑(g_dom n)⁻¹ : M) * Z * (g_dom n : M) ∈ B 0 ↔ Z ∈ B n := by
      rw [← hact_gdom_zero n]; exact hconj_inv n
    rw [hB0]
    refine and_congr_right fun _ => not_congr ?_
    constructor
    · rintro ⟨z, hznb, hzlt, hzB⟩
      refine ⟨@SMul.smul Mˣ ℕ instAct.toSMul (g_dom n)⁻¹ z, ?_, (hconj_inv z).mpr hzB⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · have h1 := (hnb_equiv (g_dom n)⁻¹ n z).mp hznb
        rwa [hact_gdom_zero n] at h1
      · have hcancel : @SMul.smul Mˣ ℕ instAct.toSMul (g_dom n)
            (@SMul.smul Mˣ ℕ instAct.toSMul (g_dom n)⁻¹ z) = z := by
          change (g_dom n) • ((g_dom n)⁻¹ • z) = z
          rw [← mul_smul, mul_inv_cancel, one_smul]
        rwa [hcancel]
    · rintro ⟨u₀, hu₀, hu₀B⟩
      have hu₀_nb0 : u₀ ∈ nb 0 := (Finset.mem_filter.mp hu₀).1
      have hu₀_lt : @SMul.smul Mˣ ℕ instAct.toSMul (g_dom n) u₀ < n := (Finset.mem_filter.mp hu₀).2
      refine ⟨@SMul.smul Mˣ ℕ instAct.toSMul (g_dom n) u₀, ?_, hu₀_lt, ?_⟩
      · have h1 := (hnb_equiv (g_dom n) 0 u₀).mp hu₀_nb0
        have h2 : @SMul.smul Mˣ ℕ instAct.toSMul (g_dom n) 0 = n := by
          rw [← hact_gdom_zero n]
          change (g_dom n) • ((g_dom n)⁻¹ • n) = n
          rw [← mul_smul, mul_inv_cancel, one_smul]
        rwa [h2] at h1
      · rw [← hconj_inv]
        have hcancel : @SMul.smul Mˣ ℕ instAct.toSMul (g_dom n)⁻¹
            (@SMul.smul Mˣ ℕ instAct.toSMul (g_dom n) u₀) = u₀ := by
          change (g_dom n)⁻¹ • ((g_dom n) • u₀) = u₀
          rw [← mul_smul, inv_mul_cancel, one_smul]
        rwa [hcancel]
  -- Enumerate `{S : Finset ℕ // S ⊆ nb 0}`!
  let SubT := {S : Finset ℕ // S ⊆ nb 0}
  have hSubT_fin : Fintype SubT :=
    Fintype.ofEquiv (nb 0).powerset
      { toFun := fun S => ⟨S.val, Finset.mem_powerset.mp S.property⟩
        invFun := fun S => ⟨S.val, Finset.mem_powerset.mpr S.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let r : ℕ := @Fintype.card SubT hSubT_fin
  let eS : Fin r ≃ SubT := (@Fintype.equivFin SubT hSubT_fin).symm
  let tpl : Fin r → LC := fun j => clopenIndicator (hT_clopen (eS j).val).1
  let idx : ℕ → Fin r := fun n => eS.symm ⟨S_n n, hS_sub n⟩
  have htpl_supp : ∀ j : Fin r, HasCompactSupport (tpl j : M → ℂ) := fun j =>
    hasCompactSupport_clopenIndicator (hT_clopen (eS j).val).1 (hT_clopen (eS j).val).2
  have htpl_idx_mem : ∀ (n : ℕ) (Z : M), tpl (idx n) Z ≠ 0 ↔ Z ∈ T_set (S_n n) := by
    intro n Z
    dsimp only [tpl, idx]
    rw [Equiv.apply_symm_apply, ne_eq, clopenIndicator_apply_eq_zero, not_not]
  -- Step 6: Template avoidance property (for BOTH `HcFlagRayAnglesAndDoubleCompactness` AND `HcLargeDirectionsAndGlobalZeroAverage`)!
  have htpl_avoid_full : ∀ (n : ℕ) (Z : M), tpl (idx n) Z ≠ 0 →
      Z ∈ ballBT m (btP π 1 (fun _ => 0)) ∧
      ∀ (A : Mˣ) (w : Fin a → ℤ),
        (@dist _ instM.toDist (btP π 1 (fun i => (lam_n n i : ℝ))) (btP π A (fun i => (w i : ℝ)))) ^ 2 <
        (@dist _ instM.toDist (btP π 1 (fun i => (lam_n n i : ℝ))) (btP π 1 (fun _ => 0))) ^ 2 →
        Z ∉ ballBT m (btP π A (fun i => (w i : ℝ))) := by
    intro n Z hZ
    have hZT : Z ∈ T_set (S_n n) := (htpl_idx_mem n Z).mp hZ
    have hZ_B0 : Z ∈ ballBT m (btP π 1 (fun _ => 0)) := by
      have h1 : Z ∈ B 0 := hZT.1
      rwa [hB_eq_ballBT 0, hbtP_g0] at h1
    refine ⟨hZ_B0, fun A w hlt hZ_in => ?_⟩
    have hZ_piece : (g_dom n : M) * Z * (↑(g_dom n)⁻¹ : M) ∈ piece n := by
      rw [hpiece_conj n]
      have hcancel : (↑(g_dom n)⁻¹ : M) * ((g_dom n : M) * Z * (↑(g_dom n)⁻¹ : M)) * (g_dom n : M) = Z := by
        simp only [mul_assoc, Units.inv_mul, mul_one]; rw [← mul_assoc, Units.inv_mul, one_mul]
      rwa [hcancel]
    have hP_shift : (g_dom n) • btP π 1 (fun i => (lam_n n i : ℝ)) = btP π 1 (fun _ => 0) := by
      have hlam_eq : btP π 1 (fun i => (lam_n n i : ℝ)) = btP π (diagZpowUnit hπ_ne (-lam_n n)) (fun _ => 0) := by
        rw [btP_eq_iff]; refine ⟨1, zero_lt_one, fun x => ?_⟩
        rw [one_mul]
        have hshift := normAt_shift_int hπ0 (1 : Mˣ) (fun i => (lam_n n i : ℝ)) (-lam_n n) x
        have hz : (fun i : Fin a => (lam_n n i : ℝ) + ((-lam_n n) i : ℝ)) = fun _ => 0 := funext fun i => by simp
        rw [one_mul, hz] at hshift
        exact hshift.symm
      rw [hlam_eq]
      change btP π (g_dom n * diagZpowUnit hπ_ne (-lam_n n)) (fun _ => 0) = btP π 1 (fun _ => 0)
      have hmul : g_dom n * diagZpowUnit hπ_ne (-lam_n n) = (k_rep n : Mˣ) := by
        dsimp only [g_dom]
        have hinv : diagZpowUnit hπ_ne (lam_n n) * diagZpowUnit hπ_ne (-lam_n n) = 1 := by
          ext i j
          change (Matrix.diagonal (fun l => π ^ (lam_n n l)) * Matrix.diagonal (fun l => π ^ (-lam_n n l))) i j = _
          rw [Matrix.diagonal_mul_diagonal]
          simp [Matrix.diagonal_apply, Matrix.one_apply, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hπ_ne)]
        rw [mul_assoc, hinv, mul_one]
      rw [hmul]
      have := btP_unitO_right π 1 (k_rep n : Mˣ) (k_rep n).property
      rwa [one_mul] at this
    have hP_0 : (g_dom n) • btP π 1 (fun _ => 0) = btP π (g n) (fun _ => 0) := by
      change btP π (g_dom n * 1) (fun _ => 0) = _
      rw [mul_one, hgn_rep n]
    have hY_shift : btP π A (fun i => (w i : ℝ)) = btP π (A * diagZpowUnit hπ_ne (-w)) (fun _ => 0) := by
      rw [btP_eq_iff]; refine ⟨1, zero_lt_one, fun x => ?_⟩
      rw [one_mul, ← normAt_shift_int hπ0 A (fun i => (w i : ℝ)) (-w) x]
      have hz : (fun i : Fin a => (w i : ℝ) + ((-w) i : ℝ)) = fun _ => 0 := funext fun i => by simp
      rw [hz]
    obtain ⟨j, hj, _⟩ := (btP_gn_inj ha hπ0 hval g hrep huniq).2 (g_dom n * (A * diagZpowUnit hπ_ne (-w)))
    have hP_Y : (g_dom n) • btP π A (fun i => (w i : ℝ)) = btP π (g j) (fun _ => 0) := by
      rw [hY_shift]; exact hj
    rw [← hdist_inv (g_dom n) (btP π 1 (fun i => (lam_n n i : ℝ))) (btP π A (fun i => (w i : ℝ))),
      ← hdist_inv (g_dom n) (btP π 1 (fun i => (lam_n n i : ℝ))) (btP π 1 (fun _ => 0)),
      hP_shift, hP_0, hP_Y, ← hht_eq j, ← hht_eq n] at hlt
    have hht_lt : ht j < ht n := by
      have h1 : 0 ≤ ht j := Real.sqrt_nonneg _
      have h2 : 0 ≤ ht n := Real.sqrt_nonneg _
      nlinarith
    have hj_lt_n : j < n := by
      by_contra hge; push Not at hge
      exact not_le_of_gt hht_lt (hmono hge)
    have hZ_Bj : (g_dom n : M) * Z * (↑(g_dom n)⁻¹ : M) ∈ B j := by
      rw [hB_eq_ballBT j, ← hP_Y, ← hball_equiv m (g_dom n)]
      exact ⟨Z, hZ_in, rfl⟩
    exact hZ_piece.2 (Set.mem_iUnion₂.mpr ⟨j, hj_lt_n, hZ_Bj⟩)
  have htpl_avoid : ∀ (n : ℕ) (Z : M), tpl (idx n) Z ≠ 0 →
      (∀ i j, ‖Z i j‖ ≤ ‖π‖ ^ (-(m : ℤ))) ∧
      ∀ w : Fin a → ℤ,
        (∑ i : Fin a, ∑ j : Fin a, (((lam_n n i - w i) - (lam_n n j - w j) : ℤ) : ℝ) ^ 2) <
          (∑ i : Fin a, ∑ j : Fin a, ((lam_n n i - lam_n n j : ℤ) : ℝ) ^ 2) →
        ¬(∀ i j, ‖Z i j‖ * ‖π‖ ^ ((w i - w j : ℤ) : ℝ) ≤ ‖π‖ ^ (-(m : ℤ))) := by
    intro n Z hZ
    obtain ⟨hZ0, hZav⟩ := htpl_avoid_full n Z hZ
    refine ⟨fun i j => by
      have h := (hball_char m 1 (fun _ => 0) Z).mp hZ0 i j
      simpa using h, fun w hlt hball_w => ?_⟩
    have hlt_dist :
        (@dist _ instM.toDist (btP π 1 (fun i => (lam_n n i : ℝ))) (btP π 1 (fun i => (w i : ℝ)))) ^ 2 <
        (@dist _ instM.toDist (btP π 1 (fun i => (lam_n n i : ℝ))) (btP π 1 (fun _ => 0))) ^ 2 := by
      rw [hdist_apt 1, hdist_apt 1]
      have hL : (∑ i : Fin a, ∑ j : Fin a, (((lam_n n i : ℝ) - (lam_n n j : ℝ)) - ((w i : ℝ) - (w j : ℝ))) ^ 2) =
          ∑ i : Fin a, ∑ j : Fin a, (((lam_n n i - w i) - (lam_n n j - w j) : ℤ) : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
      have hR : (∑ i : Fin a, ∑ j : Fin a, (((lam_n n i : ℝ) - (lam_n n j : ℝ)) - (0 - 0)) ^ 2) =
          ∑ i : Fin a, ∑ j : Fin a, ((lam_n n i - lam_n n j : ℤ) : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
      rw [hL, hR]; exact hlt
    apply hZav 1 w hlt_dist
    rw [hball_char m 1 (fun i => (w i : ℝ)) Z]
    intro i j
    have := hball_w i j
    simpa [Int.cast_sub] using this
  -- Step 7: Haar measure `μO` on `unitOSubgroup F a` and Equation (5.4)!
  let : CompactSpace (unitOSubgroup F a) := isCompact_iff_compactSpace.mp isCompact_unitOSubgroup
  let : SecondCountableTopology M := show SecondCountableTopology (Fin a → Fin a → F) from inferInstance
  let homeoOp : M ≃ₜ Mᵐᵒᵖ :=
    { toFun := MulOpposite.op
      invFun := MulOpposite.unop
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := MulOpposite.continuous_op
      continuous_invFun := MulOpposite.continuous_unop }
  let : SecondCountableTopology Mᵐᵒᵖ := homeoOp.symm.isEmbedding.secondCountableTopology
  let : SecondCountableTopology (Matrix (Fin a) (Fin a) F)ˣ :=
    (Units.isEmbedding_embedProduct (M := M)).secondCountableTopology
  let : SecondCountableTopology (unitOSubgroup F a) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let instM_O : MeasurableSpace (unitOSubgroup F a) := borel (unitOSubgroup F a)
  let instB_O : @BorelSpace (unitOSubgroup F a) _ instM_O := ⟨rfl⟩
  let : MeasurableSpace (unitOSubgroup F a) := instM_O
  let : BorelSpace (unitOSubgroup F a) := instB_O
  let μO : Measure (unitOSubgroup F a) := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (unitOSubgroup F a))
  have hμO_haar : μO.IsHaarMeasure := inferInstance
  have hμO_prob : IsProbabilityMeasure μO := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  have hμO_right : ∀ u : unitOSubgroup F a, Measure.map (fun k : unitOSubgroup F a => k * u) μO = μO :=
    fun u => haarProb_map_mul_right μO u
  have heq54 : ∀ (hπ_ne' : π ≠ 0) (W : LC →ₗ[ℂ] ℂ),
      (∀ A : Mˣ, ∀ f : LC, HasCompactSupport (f : M → ℂ) →
        ∀ f' : LC, (∀ Z, f' Z = f ((A : M) * Z * (↑A⁻¹ : M))) → W f' = W f) →
      ∀ (H : NNReal) (X : M),
        W (cut H * χ X) = ∑ n ∈ (hfin H).toFinset,
          ∫ k : unitOSubgroup F a,
            W (tpl (idx n) * χ ((↑(diagZpowUnit hπ_ne' (lam_n n))⁻¹ : M) *
              (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne' (lam_n n) : M))) ∂μO := by
    intro hπ_ne' W hWinv H X
    let V := {n : ℕ // n ∈ (hfin H).toFinset}
    let bV : V → LC := fun v => clopenIndicator ⟨(hpiece_top v.val).2.2, (hpiece_top v.val).1⟩
    let tplV : V → LC := fun v => tpl (idx v.val)
    let gV : V → Mˣ := fun v => g_dom v.val
    let tV : V → Mˣ := fun v => diagZpowUnit hπ_ne' (lam_n v.val)
    let ivV : V → unitOSubgroup F a := fun v => k_rep v.val
    have hsum_eq : ∑ v : V, bV v = cut H := by
      ext Z
      have heval_sum : ∀ s : Finset V, (∑ v ∈ s, bV v) Z = ∑ v ∈ s, bV v Z := fun s => by
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact congrArg (bV a Z + ·) ih
      rw [heval_sum Finset.univ]
      by_cases hZ : Z ∈ pre (H : ℝ)
      · rw [(clopenIndicator_apply_eq_one (hpre_top H).1 Z).mpr hZ]
        obtain ⟨n₀, hn₀_le, hn₀_Z⟩ := Set.mem_iUnion₂.mp hZ
        have hn₀_mem : n₀ ∈ (hfin H).toFinset := (Set.Finite.mem_toFinset (hfin H)).mpr hn₀_le
        let v₀ : V := ⟨n₀, hn₀_mem⟩
        rw [Finset.sum_eq_single v₀]
        · exact (clopenIndicator_apply_eq_one ⟨(hpiece_top n₀).2.2, (hpiece_top n₀).1⟩ Z).mpr hn₀_Z
        · intro v _ hv
          have hne : v.val ≠ n₀ := fun h => hv (Subtype.ext h)
          have hnot : Z ∉ piece v.val := Set.disjoint_right.mp (hpiece_disj v.val n₀ hne) hn₀_Z
          exact (clopenIndicator_apply_eq_zero ⟨(hpiece_top v.val).2.2, (hpiece_top v.val).1⟩ Z).mpr hnot
        · intro h; exact absurd (Finset.mem_univ v₀) h
      · rw [(clopenIndicator_apply_eq_zero (hpre_top H).1 Z).mpr hZ]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hnot : Z ∉ piece v.val := fun hmem =>
          hZ (Set.mem_iUnion₂.mpr ⟨v.val, (Set.Finite.mem_toFinset (hfin H)).mp v.property, hmem⟩)
        exact (clopenIndicator_apply_eq_zero ⟨(hpiece_top v.val).2.2, (hpiece_top v.val).1⟩ Z).mpr hnot
    have hO_inv_cut : ∀ k : unitOSubgroup F a, conjPull (k : Mˣ) (cut H) = cut H := by
      intro k
      let : MulAction (unitOSubgroup F a) M :=
        { smul := fun h Z => ((h : Mˣ) : M) * Z * (↑(h : Mˣ)⁻¹ : M)
          one_smul := fun Z => by
            change ((1 : Mˣ) : M) * Z * (↑(1 : Mˣ)⁻¹ : M) = Z
            simp
          mul_smul := fun h₁ h₂ Z => by
            change (((h₁ * h₂ : Mˣ) : M) * Z * (↑(h₁ * h₂ : Mˣ)⁻¹ : M)) =
              ((h₁ : Mˣ) : M) * (((h₂ : Mˣ) : M) * Z * (↑(h₂ : Mˣ)⁻¹ : M)) * (↑(h₁ : Mˣ)⁻¹ : M)
            simp only [Units.val_mul, mul_inv_rev, mul_assoc] }
      let : MulAction (unitOSubgroup F a) ℕ :=
        { smul := fun h n => @SMul.smul Mˣ ℕ instAct.toSMul (h : Mˣ) n
          one_smul := fun n => instAct.one_smul n
          mul_smul := fun h₁ h₂ n => instAct.mul_smul (h₁ : Mˣ) (h₂ : Mˣ) n }
      have hpre_img := hp1.2.2.2.2.2.2.2 (unitOSubgroup F a)
        (fun h n => hact_ht_unitO (h : Mˣ) h.property n)
        (fun h n => by
          change (fun Z : M => ((h : Mˣ) : M) * Z * (↑(h : Mˣ)⁻¹ : M)) '' B n =
            B (@SMul.smul Mˣ ℕ instAct.toSMul (h : Mˣ) n)
          rw [hB_eq_ballBT n, hB_eq_ballBT, hact_ball m (h : Mˣ) n]) k (H : ℝ)
      ext Z
      change cut H (((k : Mˣ) : M) * Z * (↑(k : Mˣ)⁻¹ : M)) = cut H Z
      have hiff : ((k : Mˣ) : M) * Z * (↑(k : Mˣ)⁻¹ : M) ∈ pre (H : ℝ) ↔ Z ∈ pre (H : ℝ) := by
        have hpre_img' : (fun X : M => ((k : Mˣ) : M) * X * (↑(k : Mˣ)⁻¹ : M)) '' pre (H : ℝ) = pre (H : ℝ) :=
          hpre_img
        conv_lhs => rw [← hpre_img']
        constructor
        · rintro ⟨W, hW, hWeq⟩
          have h1 := congrArg (fun X => (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M)) hWeq
          simp only [mul_assoc, Units.inv_mul, mul_one] at h1
          rw [← mul_assoc (↑(k : Mˣ)⁻¹ : M) ((k : Mˣ) : M), Units.inv_mul, one_mul,
            ← mul_assoc (↑(k : Mˣ)⁻¹ : M) ((k : Mˣ) : M), Units.inv_mul, one_mul] at h1
          rwa [← h1]
        · intro hZ; exact ⟨Z, hZ, rfl⟩
      by_cases hZ : Z ∈ pre (H : ℝ)
      · rw [(clopenIndicator_apply_eq_one (hpre_top H).1 _).mpr (hiff.mpr hZ),
          (clopenIndicator_apply_eq_one (hpre_top H).1 _).mpr hZ]
      · rw [(clopenIndicator_apply_eq_zero (hpre_top H).1 _).mpr (mt hiff.mp hZ),
          (clopenIndicator_apply_eq_zero (hpre_top H).1 _).mpr hZ]
    have hpart3 := Conjectures.EdgePublic.HcFiniteTestAveragesAndEscapingFrequency.{0, 0, 0, 0, _, _, _, 0}.2.2.2.1
      F (unitOSubgroup F a) V a ψ χ conjPull (unitOSubgroup F a).subtype μO
      continuous_subtype_val hψ_lc hχ (fun _ _ _ => rfl) hμO_right
      W bV tplV gV tV ivV
      (fun h f hf => hWinv h f hf (conjPull h f) fun _ => rfl)
      (fun v => htpl_supp (idx v.val))
      (fun v Z => by
        by_cases hZ : Z ∈ piece v.val
        · rw [(clopenIndicator_apply_eq_one ⟨(hpiece_top v.val).2.2, (hpiece_top v.val).1⟩ Z).mpr hZ]
          have hT := (hpiece_conj v.val Z).mp hZ
          dsimp only [tplV, tpl, idx, gV]
          rw [Equiv.apply_symm_apply]
          exact ((clopenIndicator_apply_eq_one (hT_clopen (S_n v.val)).1 _).mpr hT).symm
        · rw [(clopenIndicator_apply_eq_zero ⟨(hpiece_top v.val).2.2, (hpiece_top v.val).1⟩ Z).mpr hZ]
          have hT : (↑(g_dom v.val)⁻¹ : M) * Z * (g_dom v.val : M) ∉ T_set (S_n v.val) :=
            mt (hpiece_conj v.val Z).mpr hZ
          dsimp only [tplV, tpl, idx, gV]
          rw [Equiv.apply_symm_apply]
          exact ((clopenIndicator_apply_eq_zero (hT_clopen (S_n v.val)).1 _).mpr hT).symm)
      (fun v => rfl)
      (fun k => by rw [hsum_eq]; exact hO_inv_cut k) X
    rw [hsum_eq] at hpart3
    rw [hpart3]
    exact Finset.sum_attach (hfin H).toFinset (fun n =>
      ∫ k : unitOSubgroup F a, W (tpl (idx n) * χ ((↑(diagZpowUnit hπ_ne' (lam_n n))⁻¹ : M) *
        (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne' (lam_n n) : M))) ∂μO)
  -- Step 8: Uniform compact box `K'` (Equation 5.5) via `HcFlagRayAnglesAndDoubleCompactness` Part 4!
  let O_ring : Subring F :=
    { carrier := {x : F | ‖x‖ ≤ 1}
      mul_mem' := fun hx hy => by
        rw [Set.mem_ofPred_eq, norm_mul]
        exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans (by norm_num)
      one_mem' := by simp
      zero_mem' := by simp
      neg_mem' := fun hx => by simpa using hx, add_mem' := fun hx hy => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy) }
  let K_C : Set M :=
    (fun p : unitOSubgroup F a × M =>
      (↑(p.1 : Mˣ)⁻¹ : M) * p.2 * ((p.1 : Mˣ) : M)) '' (Set.univ ×ˢ C)
  have hKC_comp : IsCompact K_C := by
    refine (isCompact_univ.prod hC_comp).image ?_
    have hc1 : Continuous (fun p : unitOSubgroup F a × M => (↑(p.1 : Mˣ)⁻¹ : M)) :=
      (Units.continuous_coe_inv).comp (continuous_subtype_val.comp continuous_fst)
    have hc2 : Continuous (fun p : unitOSubgroup F a × M => ((p.1 : Mˣ) : M)) :=
      Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
    exact (hc1.mul continuous_snd).mul hc2
  let b_ext : Fin (r + 1) → LC := Fin.snoc tpl 0
  let sel : ℕ → (Fin a → ℤ) → Fin (r + 1) :=
    fun n lam' => if lam' = lam_n n then (idx n).castSucc else Fin.last r
  have hb_ext_supp : ∀ i : Fin (r + 1), HasCompactSupport (b_ext i : M → ℂ) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [b_ext, Fin.snoc_last]; exact HasCompactSupport.zero
    · simp only [b_ext, Fin.snoc_castSucc]; exact htpl_supp j
  have hsel_cond : ∀ (n : ℕ) (lam' : Fin a → ℤ) (Z : M), b_ext (sel n lam') Z ≠ 0 →
      Z ∈ ballBT m (btP π 1 (fun _ => 0)) ∧ ∀ (A : Mˣ) (w : Fin a → ℤ),
        (@dist _ instM.toDist (btP π 1 (fun i => (lam' i : ℝ))) (btP π A (fun i => (w i : ℝ)))) ^ 2 <
        (@dist _ instM.toDist (btP π 1 (fun i => (lam' i : ℝ))) (btP π 1 (fun _ => 0))) ^ 2 →
        Z ∉ ballBT m (btP π A (fun i => (w i : ℝ))) := by
    intro n lam' Z hZ
    by_cases hlam_eq : lam' = lam_n n
    · subst hlam_eq
      simp only [sel, ↓reduceIte, b_ext, Fin.snoc_castSucc] at hZ
      exact htpl_avoid_full n Z hZ
    · simp only [sel, hlam_eq, ↓reduceIte, b_ext, Fin.snoc_last] at hZ
      exact absurd rfl hZ
  obtain ⟨K', hK'_comp, hK'_spec⟩ :=
    Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.{0, 0, 0, 0, _, _, _}.2.2.2
      F (BTNorm (a := a) π) ℕ a (r + 1) m O_ring π ha (fun _ => Iff.rfl) hπ0 hπ1 hval
      (btP π) (ballBT m) κ hκ0 hdist_apt hcat hnorm_lip (hball_char m)
      b_ext sel ψ χ conjPull hb_ext_supp hψ_lc hψ0 hψ_add hψ_norm hψ_nontriv
      (fun Z Y => hχ Y Z) (fun _ _ _ => rfl) hsel_cond K_C hKC_comp
  have heq55 : ∀ (hπ_ne' : π ≠ 0) (W : LC →ₗ[ℂ] ℂ),
      (∀ A : Mˣ, ∀ f : LC, HasCompactSupport (f : M → ℂ) →
        ∀ f' : LC, (∀ Z, f' Z = f ((A : M) * Z * (↑A⁻¹ : M))) → W f' = W f) →
      ∀ (n : ℕ) (k : unitOSubgroup F a) (X : M), X ∈ C →
        let Y : M := (↑(diagZpowUnit hπ_ne' (lam_n n))⁻¹ : M) *
          (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne' (lam_n n) : M)
        W (tpl (idx n) * χ Y) ≠ 0 → Y ∈ K' := by
    intro hπ_ne' W hWinv n k X hX Y hne
    let Z_K : M := (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M)
    have hZK_mem : Z_K ∈ K_C := ⟨(k, X), ⟨Set.mem_univ k, hX⟩, rfl⟩
    let D : M := Matrix.diagonal (fun i => π ^ (lam_n n i))
    have hD_inv : D⁻¹ = (↑(diagZpowUnit hπ_ne' (lam_n n))⁻¹ : M) := by
      have h1 : D * (↑(diagZpowUnit hπ_ne' (lam_n n))⁻¹ : M) = 1 :=
        Units.mul_inv (diagZpowUnit hπ_ne' (lam_n n))
      exact Matrix.inv_eq_right_inv h1
    have hY_eq : D⁻¹ * Z_K * D = Y := by
      rw [hD_inv]; dsimp only [Y, Z_K, D]; simp only [mul_assoc]; rfl
    have hb_eq : b_ext (sel n (lam_n n)) = tpl (idx n) := by
      simp [sel, b_ext]
    rw [← hY_eq]
    refine hK'_spec W n (lam_n n) Z_K (fun A f hf => hWinv A f hf (conjPull A f) fun _ => rfl)
      hZK_mem ?_
    rwa [hb_eq, hY_eq]
  -- Step 9: Bounding box `B_box`, translation precision `h_tpl`, finite test list `test`, and Clause 7!
  have hentry_bdd : ∀ i j : Fin a, ∃ R : ℝ, ∀ Z ∈ C ∪ K', ‖Z i j‖ ≤ R := fun i j => by
    have hcont : Continuous (fun Z : M => ‖Z i j‖) :=
      ((continuous_apply j).comp (continuous_apply i)).norm
    obtain ⟨R, hR⟩ := ((hC_comp.union hK'_comp).image hcont).bddAbove
    exact ⟨R, fun Z hZ => hR ⟨Z, hZ, rfl⟩⟩
  choose R_ij hR_ij using hentry_bdd
  let R_box : ℝ := ∑ i : Fin a, ∑ j : Fin a, max 0 (R_ij i j)
  obtain ⟨B_box, hB_box⟩ := pow_unbounded_of_one_lt R_box hq
  have hCK'_le : ∀ Z ∈ C ∪ K', ∀ i j : Fin a, ‖Z i j‖ ≤ q ^ (B_box : ℝ) := fun Z hZ i j => by
    have h1 : ‖Z i j‖ ≤ max 0 (R_ij i j) := (hR_ij i j Z hZ).trans (le_max_right 0 _)
    have h2 : max 0 (R_ij i j) ≤ ∑ l : Fin a, max 0 (R_ij i l) :=
      Finset.single_le_sum (fun l _ => le_max_left 0 (R_ij i l)) (Finset.mem_univ j)
    have h3 : (∑ l : Fin a, max 0 (R_ij i l)) ≤ R_box :=
      Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun l _ => le_max_left 0 (R_ij r l)) (Finset.mem_univ i)
    rw [Real.rpow_natCast]
    exact h1.trans (h2.trans (h3.trans hB_box.le))
  have hp45_1 := Conjectures.EdgePublic.HcFiniteTestAveragesAndEscapingFrequency.{0, _, 0, 0, 0, 0, 0, 0}.2.1 F a ψ χ hψ_lc hψ0 hψ_add hχ
  choose L_tpl hL_open hL_shift hL_cov using fun j : Fin r => hp45_1 (tpl j) (htpl_supp j)
  have hrad_ex : ∀ j : Fin r, ∃ N_j : ℕ, ∀ V : M, (∀ i l, ‖V i l‖ ≤ q ^ (-(N_j : ℝ))) → V ∈ L_tpl j := by
    intro j
    have hnhds : (L_tpl j : Set M) ∈ nhds (fun _ : Fin a => (0 : Fin a → F)) :=
      (hL_open j).mem_nhds (L_tpl j).zero_mem
    rw [nhds_pi] at hnhds
    obtain ⟨_, U_row, hU_row, hrow_sub⟩ := Filter.mem_pi'.mp hnhds
    have hrow_rad : ∀ i : Fin a, ∃ N_i : ℕ, ∀ v : Fin a → F,
        (∀ l : Fin a, ‖v l‖ ≤ q ^ (-(N_i : ℝ))) → v ∈ U_row i := by
      intro i
      have hi : U_row i ∈ nhds (fun _ : Fin a => (0 : F)) := hU_row i
      rw [nhds_pi] at hi
      obtain ⟨_, U_col, hU_col, hcol_sub⟩ := Filter.mem_pi'.mp hi
      have hcol_rad : ∀ l : Fin a, ∃ N_il : ℕ, ∀ x : F, ‖x‖ ≤ q ^ (-(N_il : ℝ)) → x ∈ U_col l := by
        intro l
        obtain ⟨δ, hδ0, hδsub⟩ := Metric.mem_nhds_iff.mp (hU_col l)
        obtain ⟨N_il, hNil⟩ := pow_unbounded_of_one_lt (δ⁻¹) hq
        refine ⟨N_il, fun x hx => hδsub ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        refine hx.trans_lt ?_
        rw [Real.rpow_neg hq0.le, Real.rpow_natCast]
        exact (inv_lt_comm₀ hδ0 (pow_pos hq0 N_il)).mp hNil
      choose N_il hNil using hcol_rad
      refine ⟨Finset.univ.sup N_il, fun v hv => hcol_sub fun l _ => hNil l (v l) ((hv l).trans ?_)⟩
      have hle : N_il l ≤ Finset.univ.sup N_il := Finset.le_sup (Finset.mem_univ l)
      exact Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast (Int.neg_le_neg (Int.ofNat_le.mpr hle)))
    choose N_i hNi using hrow_rad
    refine ⟨Finset.univ.sup N_i, fun V hV => hrow_sub fun i _ => hNi i (V i) fun l => (hV i l).trans ?_⟩
    have hle : N_i i ≤ Finset.univ.sup N_i := Finset.le_sup (Finset.mem_univ i)
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast (Int.neg_le_neg (Int.ofNat_le.mpr hle)))
  choose N_rad hN_rad using hrad_ex
  let h_tpl : ℕ := Finset.univ.sup N_rad
  have htpl_shift : ∀ (j : Fin r) (X V : M), (∀ i l, ‖V i l‖ ≤ q ^ (-(h_tpl : ℝ))) →
      tpl j * χ (X + V) = tpl j * χ X := by
    intro j X V hV
    refine hL_shift j X V (hN_rad j V fun i l => (hV i l).trans ?_)
    have hle : N_rad j ≤ h_tpl := Finset.le_sup (Finset.mem_univ j)
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast (Int.neg_le_neg (Int.ofNat_le.mpr hle)))
  choose N_j ξ_j idx_j _ hξ_eq _ using fun j : Fin r => hL_cov j K' hK'_comp
  let TestIdx := Σ j : Fin r, Fin (N_j j)
  let N : ℕ := Fintype.card TestIdx
  let e_test : Fin N ≃ TestIdx := (Fintype.equivFin TestIdx).symm
  let test : Fin N → LC := fun l => tpl (e_test l).1 * χ (ξ_j (e_test l).1 (e_test l).2)
  have htest_supp : ∀ l : Fin N, HasCompactSupport (test l : M → ℂ) := fun l =>
    (htpl_supp (e_test l).1).mul_right
  have htest_cov : ∀ (j : Fin r) (Y : M), Y ∈ K' → ∃ l : Fin N, tpl j * χ Y = test l := fun j Y hY =>
    ⟨e_test.symm ⟨j, idx_j j ⟨Y, hY⟩⟩, by
      dsimp only [test]; rw [Equiv.apply_symm_apply]; exact hξ_eq j ⟨Y, hY⟩⟩
  have hsep : ∀ W : LC →ₗ[ℂ] ℂ,
      (∀ A : Mˣ, ∀ f : LC, HasCompactSupport (f : M → ℂ) →
        ∀ f' : LC, (∀ Z, f' Z = f ((A : M) * Z * (↑A⁻¹ : M))) → W f' = W f) →
      (∀ f : LC, HasCompactSupport (f : M → ℂ) →
        (∀ Z ∈ tsupport (f : M → ℂ), ¬∃ A : Mˣ, ∃ Y ∈ K, Z = (A : M) * Y * (↑A⁻¹ : M)) → W f = 0) →
      (∀ l : Fin N, W (test l) = 0) →
      ∀ f : LC, HasCompactSupport (f : M → ℂ) → tsupport (f : M → ℂ) ⊆ C → W (FT f) = 0 := by
    intro W hWinv hWsupp hWtest f hf hsub
    obtain ⟨H, hH⟩ := hclause10 W hWsupp f hf
    rw [← hH H le_rfl]
    have hint := hW_FT W (cut H) f (hcut_spec H).1 hf
    rw [hint]
    have hzero : ∀ X : M, W (cut H * χ X) * f X = 0 := by
      intro X
      by_cases hXC : X ∈ C
      · have hWcut0 : W (cut H * χ X) = 0 := by
          rw [heq54 hπ_ne W hWinv H X]
          refine Finset.sum_eq_zero fun n _ => ?_
          have hfn0 : ∀ k : unitOSubgroup F a,
              W (tpl (idx n) * χ ((↑(diagZpowUnit hπ_ne (lam_n n))⁻¹ : M) *
                (↑(k : Mˣ)⁻¹ : M) * X * ((k : Mˣ) : M) * (diagZpowUnit hπ_ne (lam_n n) : M))) = 0 := by
            intro k
            by_contra hne
            have hY_K' := heq55 hπ_ne W hWinv n k X hXC hne
            obtain ⟨l, hl⟩ := htest_cov (idx n) _ hY_K'
            rw [hl] at hne
            exact hne (hWtest l)
          simp_rw [hfn0]
          simp
        rw [hWcut0, zero_mul]
      · have hf0 : f X = 0 := by
          by_contra hne
          exact hXC (hsub (subset_tsupport (f : M → ℂ) hne))
        rw [hf0, mul_zero]
    simp [hzero]
  obtain ⟨coef, hclause7⟩ := exists_finite_rank_coef K C FT test hsep
  exact ⟨{
    cut := cut
    hcut := hcut_spec
    r := r
    tpl := tpl
    htpl_supp := htpl_supp
    lam := lam_n
    idx := idx
    k_rep := k_rep
    hlam_anti := hlam_anti
    hlam_last := fun _ n => hlam_last n
    hlam_sq := hlam_sq
    hgn_rep := fun _ n => hgn_rep n
    htpl_avoid := htpl_avoid
    instM_O := instM_O
    instB_O := instB_O
    μO := μO
    hμO_haar := hμO_haar
    hμO_prob := hμO_prob
    hμO_right := hμO_right
    heq54 := heq54
    K' := K'
    hK'_comp := hK'_comp
    B_box := B_box
    hC_box := fun X hX => hCK'_le X (Or.inl hX)
    hK'_box := fun Z hZ => hCK'_le Z (Or.inr hZ)
    heq55 := heq55
    h_tpl := h_tpl
    htpl_shift := htpl_shift
    N := N
    test := test
    htest_supp := htest_supp
    htest_cov := htest_cov
    coef := coef
    hclause7 := hclause7
    hclause10 := hclause10
  }⟩

end P4Master

end HcMatFourier
