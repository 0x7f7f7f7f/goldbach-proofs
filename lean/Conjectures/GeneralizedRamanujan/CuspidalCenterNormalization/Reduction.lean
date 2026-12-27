import Mathlib
import Conjectures.GeneralizedRamanujan.CuspidalCenterNormalization.Arithmetic
import Conjectures.GeneralizedRamanujan.CuspidalCenterNormalization.Bounds

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan

/-- A single scalar normalizes all coordinates. The compact set of
    resulting vectors meets the rational diagonal in a finite set. -/
theorem scaled_vectors {F : Type} [Field F] (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] {d : ℕ} (v₀ : Place F)
    (C : Set (Fin d → Adeles F)) (hC : IsCompact C) :
    ∃ B : Set (Fin d → Adeles F), B.Finite ∧
      ∀ (o : C3.NormalizedOrders F) (a : (Adeles F)ˣ),
        (∑ᶠ v, (C3.placeDegree k v : ℤ) *
          (o.ord v (Units.map (RestrictedProduct.evalRingHom
            (B := LocalIntegers) LocalField v).toMonoidHom a)).toAdd = 0) →
        ∀ x ∈ C, (∀ i, ∃ r : F, globalDiagonal k r = a.val * x i) →
          ∃ t : F, t ≠ 0 ∧ (fun i => globalDiagonal k t * (a.val * x i)) ∈ B := by
  obtain ⟨S,hS,short⟩ := scalar_short k v₀
  let f : Adeles F × (Fin d → Adeles F) → Fin d → Adeles F :=
    fun p i => p.1 * p.2 i
  have hf : Continuous f :=
    continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd)
  let D : Set (Fin d → Adeles F) := {y | ∀ i, ∃ r : F, globalDiagonal k r = y i}
  obtain ⟨closed,disc⟩ := rat_disc k v₀ D (fun _ h => h)
  refine ⟨f '' (S ×ˢ C) ∩ D, (((hS.prod hC).image hf).inter_right closed).finite
    (disc.mono Set.inter_subset_right), ?_⟩
  intro o a ha x hx hr
  obtain ⟨t,ht,hshort⟩ := short o a ha
  refine ⟨t,ht,⟨(a.val * globalDiagonal k t,x),⟨hshort,hx⟩,?_⟩,?_⟩
  · funext i
    exact (congrArg (· * x i) (mul_comm a.val (globalDiagonal k t))).trans (mul_assoc _ _ _)
  · intro i
    obtain ⟨r,he⟩ := hr i
    exact ⟨t*r,by rw [map_mul, he]⟩

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Descent using a line stabilizer. Compactness of affine rational
orbit coordinates is obtained by rescaling with a short scalar. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix
variable {F : Type} [Field F] {n : ℕ} (G : C3.QuasiSplitModel F n)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem projective_cover {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (ρ : G.group.adelic →* A) (emb : Topology.IsClosedEmbedding ρ)
    (Γ : Subgroup A) (diag : Γ.comap ρ = (G.group.diagonal k).range)
    {m : ℕ} (f : A → Fin m → Adeles F) (cont : Continuous f)
    (rat : ∀ a ∈ Γ, ∀ i, ∃ t : F, globalDiagonal k t = f a i)
    (sep : ∀ a ∈ Γ, ∀ b ∈ Γ, ∀ u v : F, u ≠ 0 → v ≠ 0 →
      (∀ i, globalDiagonal k u * f a i = globalDiagonal k v * f b i) → a * b⁻¹ ∈ ρ.range)
    (χ : C3.RationalCharacter G.group)
    (line : ∀ z a i, f (ρ z * a) i = (charIdele G.group k χ z).val * f a i)
    (o : C3.NormalizedOrders F) (D : ℕ) (K : Set A) (hK : IsCompact K)
    (bounded : ∀ z ∈ Subgroup.center G.group.adelic,
      (∀ ψ : C3.RationalCharacter G.group, ψ.p.totalDegree ≤ D →
        C3.characterDegree k o ψ z = 0) → ∃ a ∈ Γ, ∃ b ∈ K, ρ z = a*b) :
    CoversCenter G k := by
  let d := max D χ.p.totalDegree
  apply bounded_to_cover G k (o := o) (D := d)
  rcases isEmpty_or_nonempty (Place F) with h0 | hv
  · refine ⟨{1},isCompact_singleton,fun z _ _ => ⟨1,Subgroup.one_mem _,1,rfl,?_⟩⟩
    apply RestrictedProduct.ext
    intro w
    exact isEmptyElim w
  obtain ⟨v₀⟩ := hv
  obtain ⟨B,hB,hs⟩ := scaled_vectors k v₀ _ (hK.inv.image cont)
  let Z := {z | z ∈ Subgroup.center G.group.adelic ∧ ∀ ψ : C3.RationalCharacter G.group,
    ψ.p.totalDegree ≤ d → C3.characterDegree k o ψ z = 0}
  let R := fun (a : A) (w : Fin m → Adeles F) =>
    ∃ u : F, u ≠ 0 ∧ ∀ i, globalDiagonal k u * f a i = w i
  have se : ∀ a ∈ Γ, ∀ b ∈ Γ, ∀ w ∈ B, R a w → R b w → a*b⁻¹ ∈ ρ.range := by
    rintro a ha b hb w _ ⟨u,hu,he⟩ ⟨v,hv,hh⟩
    exact sep a ha b hb u v hu hv fun i => (he i).trans (hh i).symm
  have cov : ∀ z ∈ Z, ∃ a ∈ Γ, ∃ b ∈ K, ρ z = a*b ∧ ∃ w ∈ B, R a w := by
    rintro z ⟨hz,h⟩
    obtain ⟨a,ha,b,hb,e⟩ := bounded z hz fun ψ hψ => h ψ (hψ.trans (le_max_left _ _))
    refine ⟨a,ha,b,hb,e,?_⟩
    have eq (i) : (charIdele G.group k χ z).val * f b⁻¹ i = f a i := by
      rw [← line,e,mul_inv_cancel_right]
    obtain ⟨t,ht,ht'⟩ := hs o (charIdele G.group k χ z)
      (by simp only [charIdele_component];exact h χ (le_max_right _ _))
      (f b⁻¹) ⟨_,by simpa using hb,rfl⟩ (fun i => by rw [eq]; exact rat a ha i)
    exact ⟨_,ht',t,ht,fun i => congrArg (globalDiagonal k t * ·) (eq i).symm⟩
  obtain ⟨C,hC,h⟩ := finite_descent ρ emb Γ K hK Z B hB R se cov
  rw [diag] at h
  exact ⟨C,hC,fun z hz hdeg => h z ⟨hz,hdeg⟩⟩
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Use the integral compact open subgroup to compare the adelic topology
with the topology on the units in the matrix algebra of adeles. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix
variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
include k in
theorem matrix_closed_embedding : Topology.IsClosedEmbedding (adeleGL H) := by
  let _ := Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n H
  exact ⟨group_embedding _ (continuous_adeleGL H) (adeleGL_injective H)
    _ integralBi_open integralBi_one (full_preimage k H _ (adeleGL_apply H)),adeleGL_closed H⟩

theorem eval_det_adeleGL (g : H.adelic) (v : Place F) :
    Units.map (RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v).toMonoidHom
      (GeneralLinearGroup.det (adeleGL H g)) = GeneralLinearGroup.det (g v).val := by
  rw [← adeleGL_eval H g v]
  apply Units.ext
  exact (RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v).map_det _

omit [Algebra (RatFunc k) F] [FunctionField k F] in
theorem matrixDegree_adeleGL (o : C3.NormalizedOrders F) (g : H.adelic) :
    matrixDegree k o (adeleGL H g) = C3.characterDegree k o (determinantCharacter H) g := by
  simp only [matrixDegree,C3.characterDegree,C3.orderAt,eval_det_adeleGL,determinant_component]
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
   The components of an adelic unit and its inverse are integral off
   a common finite exceptional set. Apply this to the determinant. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix Filter
noncomputable section
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] {n : ℕ}

private def unitEval (v : Place F) : (Adeles F)ˣ →* (LocalField v)ˣ :=
  Units.map (RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v).toMonoidHom

theorem matrixDegree_finite_support (o : C3.NormalizedOrders F) (x : AdeleGL F n) :
    (Function.support fun v : Place F => (C3.placeDegree k v : ℤ) *
      (o.ord v (unitEval v (GeneralLinearGroup.det x))).toAdd).Finite := by
  let u := GeneralLinearGroup.det x
  have hz : ∀ᶠ v : Place F in cofinite, (o.ord v (unitEval v u)).toAdd = 0 := by
    filter_upwards [u.val.property, (u⁻¹).val.property] with v hv hi
    have h₁ := (o.integral v (unitEval v u)).mpr hv
    have h₂ := (o.integral v (unitEval v u⁻¹)).mpr hi
    rw [map_inv, map_inv] at h₂
    change 0 ≤ -(o.ord v (unitEval v u)).toAdd at h₂
    exact le_antisymm (neg_nonneg.mp h₂) h₁
  refine (eventually_cofinite.mp hz).subset ?_
  intro v hv he
  exact hv (mul_eq_zero_of_right _ he)

theorem matrixDegree_mul (o : C3.NormalizedOrders F) (x y : AdeleGL F n) :
    matrixDegree k o (x*y) = matrixDegree k o x + matrixDegree k o y := by
  unfold matrixDegree
  simp only [map_mul, toAdd_mul, mul_add]
  exact finsum_add_distrib (matrixDegree_finite_support k o x)
    (matrixDegree_finite_support k o y)

theorem matrixDegree_one (o : C3.NormalizedOrders F) :
    matrixDegree k o (1 : AdeleGL F n) = 0 := by
  have h := matrixDegree_mul k o (1 : AdeleGL F n) 1
  rw [one_mul] at h
  omega

theorem matrixDegree_inv (o : C3.NormalizedOrders F) (x : AdeleGL F n) :
    matrixDegree k o x⁻¹ = -matrixDegree k o x := by
  have h := matrixDegree_mul k o x x⁻¹
  rw [mul_inv_cancel, matrixDegree_one] at h
  omega

variable [Algebra (RatFunc k) F] [FunctionField k F]

theorem matrixDegree_diagonal (o : C3.NormalizedOrders F) (a : C3.MatGroup n F) :
    matrixDegree k o (GeneralLinearGroup.map (globalDiagonal k) a) = 0 := by
  let _ : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let _ : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have he (v : Place F) : unitEval v (GeneralLinearGroup.det
      (GeneralLinearGroup.map (globalDiagonal k) a)) =
      Units.map (embedLocal v).toMonoidHom (GeneralLinearGroup.det a) := by
    apply Units.ext
    change ((globalDiagonal k).mapMatrix a.val).det v = embedLocal v a.val.det
    rw [← RingHom.map_det]
    rfl
  change (∑ᶠ v : Place F, (C3.placeDegree k v : ℤ) * (o.ord v (unitEval v
    (GeneralLinearGroup.det (GeneralLinearGroup.map (globalDiagonal k) a)))).toAdd) = 0
  simp_rw [he]
  exact principal_product k o (GeneralLinearGroup.det a)

end
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
A linear subquotient of the original matrix presentation. -/
namespace GRNormalization
open Matrix ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F : Type} [Field F] {n d : ℕ} {H : C3.GroupModel F n}

abbrev Sq (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

structure Piece (H : C3.GroupModel F n) (d : ℕ) where
  L : Matrix (Fin d) (Fin n) F
  R : Matrix (Fin n) (Fin d) F
  lr : L * R = 1
  mul : ∀ (K : Type) [Field K] [Algebra F K] (a b : H.points K),
    let l := L.map (algebraMap F K)
    let r := R.map (algebraMap F K)
    l * (a*b).val.val * r = (l*a.val.val*r) * (l*b.val.val*r)

namespace Piece
variable (P : Piece H d)
def act {K : Type} [Field K] [Algebra F K] (a : H.points K) : Sq d K :=
  P.L.map (algebraMap F K) * a.val.val * P.R.map (algebraMap F K)

theorem act_mul {K : Type} [Field K] [Algebra F K] (a b : H.points K) :
    P.act (a*b) = P.act a * P.act b := P.mul K a b

theorem act_one (K : Type) [Field K] [Algebra F K] :
    P.act (1 : H.points K) = 1 := by
  unfold act
  rw [Subgroup.coe_one,Units.val_one,Matrix.mul_one,← Matrix.map_mul,P.lr]
  exact Matrix.map_one _ (map_zero _) (map_one _)

def test (g : H.geom) (ℓ : AlgebraicClosure F →ₗ[F] F) : Sq d F :=
  (P.act g).map ℓ

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
def ad (z : H.adelic) : Sq d (Adeles F) :=
  P.L.map (globalDiagonal k) * (adeleGL H z).val * P.R.map (globalDiagonal k)

def Commutes : Prop :=
  ∀ z ∈ Subgroup.center H.adelic, ∀ (g : H.geom) (ℓ : AlgebraicClosure F →ₗ[F] F),
    Commute (P.ad k z) ((P.test g ℓ).map (globalDiagonal k))

def Centralizer (a : Sq d F) : Prop :=
  ∀ z ∈ Subgroup.center H.adelic, Commute (P.ad k z) (a.map (globalDiagonal k))

def Bounded : Prop :=
  ∃ C : Set (Sq d (Adeles F)), IsCompact C ∧
    ∀ (o : C3.NormalizedOrders F) (z : H.adelic), z ∈ Subgroup.center H.adelic →
    (∀ χ : C3.RationalCharacter H, χ.p.totalDegree ≤ n → C3.characterDegree k o χ z = 0) →
    ∃ a : C3.MatGroup d F, P.ad k z * a.val.map (globalDiagonal k) ∈ C
end Piece
end
end GRNormalization
end

section
namespace GRNormalization.Piece
open ResearchSupport.Defs.Ramanujan Matrix Filter
noncomputable section
variable {F : Type} [Field F] {n d p q : ℕ} {H : C3.GroupModel F n} (P : Piece H d)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

def ev (v : Place F) : Adeles F →+* LocalField v :=
  RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v

theorem matrix_ext {ι κ : Type} {M N : Matrix ι κ (Adeles F)}
    (h : ∀ v : Place F, M.map (ev v) = N.map (ev v)) : M = N := by
  apply Matrix.ext
  intro i j
  apply RestrictedProduct.ext
  intro v
  exact congrArg (fun D => D i j) (h v)

theorem ad_eval (z : H.adelic) (v : Place F) :
    letI : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    (P.ad k z).map (ev v) = P.act (z v) := by
  unfold ad
  rw [Matrix.map_mul,Matrix.map_mul]
  rfl

theorem ad_mul (z w : H.adelic) : P.ad k (z*w) = P.ad k z * P.ad k w := by
  apply matrix_ext
  intro v
  let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  rw [Matrix.map_mul,P.ad_eval,P.ad_eval,P.ad_eval]
  exact P.act_mul (z v) (w v)

theorem ad_one : P.ad k 1 = 1 := by
  apply matrix_ext
  intro v
  let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  rw [P.ad_eval,Matrix.map_one _ (map_zero _) (map_one _)]
  exact P.act_one _

def adUnit (z : H.adelic) : AdeleGL F d where
  val := P.ad k z
  inv := P.ad k z⁻¹
  val_inv := by rw [← ad_mul,mul_inv_cancel,ad_one]
  inv_val := by rw [← ad_mul,inv_mul_cancel,ad_one]

def locUnit (z : H.adelic) (v : Place F) : C3.MatGroup d (LocalField v) :=
  GeneralLinearGroup.map (ev v) (P.adUnit k z)

theorem loc_integral (z : H.adelic) :
    ∀ᶠ v in cofinite, P.locUnit k z v ∈ C3.integralGL (LocalIntegers v) d := by
  have h (a : Sq d (Adeles F)) : ∀ᶠ v : Place F in cofinite, ∀ i j, a i j v ∈ LocalIntegers v := by
    simp only [eventually_all]
    exact fun i j => (a i j).property
  filter_upwards [h (P.ad k z),h (P.ad k z⁻¹)] with v hv hi
  exact ⟨hv,hi⟩

theorem ad_vec_eval (z : H.adelic) (x : Fin d → F) (v : Place F) (j : Fin d) :
    (P.ad k z).mulVec (adelicVector k d x) j v =
      (P.locUnit k z v).val.mulVec (fun i => embedLocal v (x i)) j := by
  change ev v ((P.ad k z).mulVec (adelicVector k d x) j) = _
  rw [RingHom.map_mulVec]
  rfl

theorem ad_vector_rational (z : H.adelic) (a : Sq d F) (ha : P.Centralizer k a)
    (hz : z ∈ Subgroup.center H.adelic) (x : Fin d → F) :
    (P.ad k z).mulVec (adelicVector k d (a.mulVec x)) =
    (a.map (globalDiagonal k)).mulVec ((P.ad k z).mulVec (adelicVector k d x)) := by
  have eq : adelicVector k d (a.mulVec x) = (a.map (globalDiagonal k)).mulVec (adelicVector k d x) := by
    funext i
    change globalDiagonal k (a.mulVec x i) = _
    rw [RingHom.map_mulVec]
    rfl
  rw [eq,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,(ha z hz).eq]

end
end GRNormalization.Piece
end

section
/- SPDX-License-Identifier: Apache-2.0
   A block equation detected by all ground-field functionals is first
   recovered over the algebraic closure and then descended using the
   geometric vanishing ideal. The polynomial transport follows RowInvariantGR. -/
namespace GRNormalization.Piece
open Matrix MvPolynomial ResearchSupport.Defs.Ramanujan
noncomputable section

variable {F : Type} [Field F] {n d p q : ℕ} {H : C3.GroupModel F n}
    (P : Piece H d)
    (T : Matrix (Fin p ⊕ Fin q) (Fin d) F)
    (S : Matrix (Fin d) (Fin p ⊕ Fin q) F)

theorem test_blocks (g : H.geom) (ℓ : AlgebraicClosure F →ₗ[F] F) :
    let j := algebraMap F (AlgebraicClosure F)
    (T.map j * P.act g * S.map j).map ℓ = T * P.test g ℓ * S := by
  intro j
  have left : (T.map j * P.act g).map ℓ = T * P.test g ℓ := by
    ext i r
    simp only [test, Matrix.map_apply, Matrix.mul_apply, map_sum, j]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [← left]
  apply Matrix.ext
  intro i r
  exact congrFun (linear_comp_vecMul_map ℓ ((T.map j * P.act g) i) S) r

def blockPolynomial : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) (C3.Reg n F) :=
  let c : F →+* C3.Reg n F := MvPolynomial.C
  let Y : Matrix (Fin n) (Fin n) (C3.Reg n F) := Matrix.of (fun i j => X (true,i,j))
  T.map c * (P.L.map c * Y * P.R.map c) * S.map c

theorem eval_blockPolynomial {K : Type} [Field K] [Algebra F K] (a : H.points K) :
    let j := algebraMap F K
    (P.blockPolynomial T S).map (eval₂Hom j (C3.entriesInv a.val)) =
      T.map j * P.act a * S.map j := by
  intro j
  let f := eval₂Hom j (C3.entriesInv a.val)
  have ev {I J : Type} (A : Matrix I J F) :
      (A.map (C : F →+* C3.Reg n F)).map f = A.map j := by
    ext i l
    simp [f]
  have gen : (Matrix.of (fun i l => (X (true,i,l) : C3.Reg n F))).map f = a.val.val := by
    ext i l
    simp [f, C3.entriesInv]
  dsimp only [blockPolynomial]
  erw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul]
  rw [ev,ev,ev,ev,gen]
  rfl

theorem block_vanish
    (h : ∀ (g : H.geom) (ℓ : AlgebraicClosure F →ₗ[F] F),
      (T * P.test g ℓ * S).toBlocks₂₁ = 0)
    {K : Type} [Field K] [Algebra F K] (a : H.points K) :
    (T.map (algebraMap F K) * P.act a * S.map (algebraMap F K)).toBlocks₂₁ = 0 := by
  have he (g : H.geom) :
      let j := algebraMap F (AlgebraicClosure F)
      (T.map j * P.act g * S.map j).toBlocks₂₁ = 0 := by
    intro j
    ext i l
    apply (Module.forall_dual_apply_eq_zero_iff F _).mp
    intro ℓ
    have hh := h g ℓ
    rw [← P.test_blocks T S g ℓ] at hh
    exact congrArg (fun M => M i l) hh
  rw [← P.eval_blockPolynomial T S a]
  ext i l
  change eval₂ (algebraMap F K) (C3.entriesInv a.val)
      (P.blockPolynomial T S (.inr i) (.inl l)) = 0
  apply GRNormalization.eval_vanishes H _ _ K a
  intro g
  have hzero := he g
  dsimp only at hzero
  rw [← P.eval_blockPolynomial T S g] at hzero
  exact congrArg (fun M => M i l) hzero

end
end GRNormalization.Piece
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix
noncomputable section
variable {F : Type} [Field F] {n d p q : ℕ} {H : C3.GroupModel F n} {P : Piece H d}

structure Split (P : Piece H d) (p q : ℕ) where
  S : Matrix (Fin d) (Fin p ⊕ Fin q) F
  T : Matrix (Fin p ⊕ Fin q) (Fin d) F
  st : S * T = 1
  ts : T * S = 1
  test : ∀ g ℓ, (T * P.test g ℓ * S).toBlocks₂₁ = 0

namespace Split
variable (E : Split P p q)

theorem blocks_mul {R : Type} [CommRing R] (x y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R)
    (hx : x.toBlocks₂₁ = 0) (hy : y.toBlocks₂₁ = 0) :
    (x*y).toBlocks₁₁ = x.toBlocks₁₁ * y.toBlocks₁₁ ∧
    (x*y).toBlocks₂₂ = x.toBlocks₂₂ * y.toBlocks₂₂ := by
  have h : x*y = fromBlocks x.toBlocks₁₁ x.toBlocks₁₂ 0 x.toBlocks₂₂ *
                 fromBlocks y.toBlocks₁₁ y.toBlocks₁₂ 0 y.toBlocks₂₂ := by
    rw [← hx]
    congr 1
    · exact (fromBlocks_toBlocks x).symm
    · rw [hx,← hy,fromBlocks_toBlocks]
  rw [h,fromBlocks_multiply]
  simp

variable {K : Type} [Field K] [Algebra F K]
def act (a : H.points K) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) K :=
  E.T.map (algebraMap F K) * P.act a * E.S.map (algebraMap F K)

theorem low (a : H.points K) : (E.act a).toBlocks₂₁ = 0 :=
  P.block_vanish E.T E.S E.test a

theorem act_mul (a b : H.points K) : E.act (a*b) = E.act a * E.act b := by
  unfold act
  have h : E.S.map (algebraMap F K) * E.T.map (algebraMap F K) = 1 := by
    rw [← Matrix.map_mul,E.st]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [P.act_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E.S.map _) (E.T.map _),h,Matrix.one_mul]

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
def ad (z : H.adelic) := E.T.map (globalDiagonal k) * P.ad k z * E.S.map (globalDiagonal k)
theorem low_ad (z : H.adelic) : (E.ad k z).toBlocks₂₁ = 0 := by
  apply Piece.matrix_ext
  intro v
  let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  have e : (E.ad k z).map (Piece.ev v) = E.act (z v) := by
    unfold ad
    rw [Matrix.map_mul,Matrix.map_mul,P.ad_eval]
    rfl
  ext i j
  change (E.ad k z).map (Piece.ev v) (Sum.inr i) (Sum.inl j) = Piece.ev v 0
  rw [e,map_zero]
  exact congrArg (fun M => M i j) (E.low (z v))

theorem conjugate_commute (a : Sq d F) (z : H.adelic)
    (h : Commute (P.ad k z) (a.map (globalDiagonal k))) :
    Commute (E.ad k z) ((E.T * a * E.S).map (globalDiagonal k)) := by
  have est : E.S.map (globalDiagonal k) * E.T.map (globalDiagonal k) = 1 := by
    rw [← Matrix.map_mul,E.st]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  unfold ad
  rw [Matrix.map_mul,Matrix.map_mul]
  unfold Commute SemiconjBy
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E.S.map _) (E.T.map _),est,Matrix.one_mul,
      ← Matrix.mul_assoc (E.S.map _) (E.T.map _),est,Matrix.one_mul,
      ← Matrix.mul_assoc (P.ad k z) (a.map _),h.eq,Matrix.mul_assoc]
end Split
end
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
   The two factors in a split filtration are obtained by taking
   diagonal submatrices of one and the same change of coordinates. -/
namespace GRNormalization.Split
open Matrix ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F : Type} [Field F] {n d p q m : ℕ} {H : C3.GroupModel F n}
  {P : Piece H d} (E : Split P p q)

private theorem slice_lr (i : Fin m → Fin p ⊕ Fin q) (hi : Function.Injective i) :
    (E.T * P.L).submatrix i id * (P.R * E.S).submatrix id i = 1 := by
  rw [← Matrix.submatrix_mul _ _ i id i Function.bijective_id]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc P.L, P.lr, Matrix.one_mul, E.ts]
  exact Matrix.submatrix_one i hi

private theorem slice_eval {R : Type} [CommRing R] (f : F →+* R)
    (i : Fin m → Fin p ⊕ Fin q) (A : Sq n R) :
    ((E.T * P.L).submatrix i id).map f * A * ((P.R * E.S).submatrix id i).map f =
      (E.T.map f * (P.L.map f * A * P.R.map f) * E.S.map f).submatrix i i := by
  change ((E.T * P.L).map f).submatrix i id * A * ((P.R * E.S).map f).submatrix id i = _
  have h := Matrix.submatrix_mul ((E.T * P.L).map f * A) ((P.R * E.S).map f)
    i id i Function.bijective_id
  rw [Matrix.submatrix_mul _ _ i id id Function.bijective_id, Matrix.submatrix_id_id] at h
  rw [← h, Matrix.map_mul, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

def left : Piece H p where
  L := (E.T * P.L).submatrix Sum.inl id
  R := (P.R * E.S).submatrix id Sum.inl
  lr := E.slice_lr _ Sum.inl_injective
  mul K _ _ a b := by
    dsimp only
    rw [E.slice_eval, E.slice_eval, E.slice_eval]
    change (E.act (a*b)).toBlocks₁₁ = (E.act a).toBlocks₁₁ * (E.act b).toBlocks₁₁
    rw [E.act_mul]
    exact (blocks_mul _ _ (E.low a) (E.low b)).1

def right : Piece H q where
  L := (E.T * P.L).submatrix Sum.inr id
  R := (P.R * E.S).submatrix id Sum.inr
  lr := E.slice_lr _ Sum.inr_injective
  mul K _ _ a b := by
    dsimp only
    rw [E.slice_eval, E.slice_eval, E.slice_eval]
    change (E.act (a*b)).toBlocks₂₂ = (E.act a).toBlocks₂₂ * (E.act b).toBlocks₂₂
    rw [E.act_mul]
    exact (blocks_mul _ _ (E.low a) (E.low b)).2

variable {K : Type} [Field K] [Algebra F K]

theorem left_act (a : H.points K) : E.left.act a = (E.act a).toBlocks₁₁ :=
  E.slice_eval (algebraMap F K) Sum.inl a.val.val

theorem right_act (a : H.points K) : E.right.act a = (E.act a).toBlocks₂₂ :=
  E.slice_eval (algebraMap F K) Sum.inr a.val.val

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem left_ad (z : H.adelic) : E.left.ad k z = (E.ad k z).toBlocks₁₁ :=
  E.slice_eval (globalDiagonal k) Sum.inl (adeleGL H z).val

theorem right_ad (z : H.adelic) : E.right.ad k z = (E.ad k z).toBlocks₂₂ :=
  E.slice_eval (globalDiagonal k) Sum.inr (adeleGL H z).val

end
end GRNormalization.Split
end

section
/- SPDX-License-Identifier: Apache-2.0
A rational upper off-diagonal block reduces to a bounded additive error.
Multiplication by the bounded leading block keeps that error compact. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix

theorem block_error {F : Type} [Field F] (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] {p q : ℕ}
    (C : Set (Matrix (Fin p) (Fin p) (Adeles F))) (hc : IsCompact C) :
    ∃ D : Set (Matrix (Fin p) (Fin q) (Adeles F)), IsCompact D ∧
      ∀ a : AdeleGL F p, a.val ∈ C →
      ∀ b : Matrix (Fin p) (Fin q) (Adeles F), ∃ x : Matrix (Fin p) (Fin q) F,
        a.val * x.map (globalDiagonal k) + b ∈ D := by
  obtain ⟨K, hK, h⟩ := additive_compact_cover (F := F) k
  let E : Set (Matrix (Fin p) (Fin q) (Adeles F)) := {Y | ∀ i j, Y i j ∈ K}
  have hE : IsCompact E :=
    isCompact_pi_infinite (s := fun _ : Fin p => {r : Fin q → Adeles F | ∀ j, r j ∈ K})
      (fun _ => isCompact_pi_infinite (s := fun _ : Fin q => K) (fun _ => hK))
  let mul : Matrix (Fin p) (Fin p) (Adeles F) × Matrix (Fin p) (Fin q) (Adeles F) →
      Matrix (Fin p) (Fin q) (Adeles F) := fun z => z.1 * z.2
  have hmul : Continuous mul := continuous_fst.matrix_mul continuous_snd
  refine ⟨mul '' (C ×ˢ E), (hc.prod hE).image hmul, ?_⟩
  intro a ha b
  let Y := (a⁻¹).val * b
  choose r hr using fun i j => h (Y i j)
  let x : Matrix (Fin p) (Fin q) F := Matrix.of fun i j => -r i j
  refine ⟨x, (a.val, x.map (globalDiagonal k) + Y), ⟨ha, ?_⟩, ?_⟩
  · intro i j
    change globalDiagonal k (-r i j) + Y i j ∈ K
    rw [map_neg, neg_add_eq_sub]
    exact hr i j
  · change a.val * (x.map (globalDiagonal k) + Y) = _
    have e : a.val * (a⁻¹).val = 1 := a.val_inv
    rw [Matrix.mul_add]
    unfold Y
    rw [← Matrix.mul_assoc, e, Matrix.one_mul]

theorem compact_blocks {R ι κ : Type} [CommRing R] [TopologicalSpace R]
    (C : Set (Matrix ι ι R)) (D : Set (Matrix ι κ R)) (E : Set (Matrix κ κ R))
    (hc : IsCompact C) (hd : IsCompact D) (he : IsCompact E) :
    ∃ K : Set (Matrix (ι ⊕ κ) (ι ⊕ κ) R), IsCompact K ∧
      ∀ a ∈ C, ∀ b ∈ D, ∀ d ∈ E, Matrix.fromBlocks a b 0 d ∈ K := by
  let f : Matrix ι ι R × Matrix ι κ R × Matrix κ κ R → Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
    fun z => Matrix.fromBlocks z.1 z.2.1 0 z.2.2
  have hf : Continuous f := continuous_fst.matrix_fromBlocks continuous_snd.fst
    continuous_const continuous_snd.snd
  refine ⟨f '' (C ×ˢ D ×ˢ E), (hc.prod (hd.prod he)).image hf, ?_⟩
  intro a ha b hb d hd
  exact ⟨(a, b, d), ⟨ha, hb, hd⟩, rfl⟩

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Adelic boundedness modulo the rational points of a block upper triangular group.
The off-diagonal block requires only additive compactness. -/
namespace GRNormalization
open Matrix ResearchSupport.Defs.Ramanujan
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] {p q : ℕ}

theorem upper_compact
    (C : Set (Matrix (Fin p) (Fin p) (Adeles F))) (hc : IsCompact C)
    (D : Set (Matrix (Fin q) (Fin q) (Adeles F))) (hd : IsCompact D) :
    ∃ K : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) (Adeles F)), IsCompact K ∧
      ∀ (a : AdeleGL F p) (d : AdeleGL F q) (b : Matrix (Fin p) (Fin q) (Adeles F)),
        (∃ x : GL (Fin p) F, (a * GeneralLinearGroup.map (globalDiagonal k) x).val ∈ C) →
        (∃ y : GL (Fin q) F, (d * GeneralLinearGroup.map (globalDiagonal k) y).val ∈ D) →
        ∃ g : GL (Fin p ⊕ Fin q) F,
          (upperUnit a d b * GeneralLinearGroup.map (globalDiagonal k) g).val ∈ K := by
  obtain ⟨E,he,h⟩ := block_error (q := q) k C hc
  obtain ⟨K,hK,hb⟩ := compact_blocks C E D hc he hd
  refine ⟨K,hK,?_⟩
  rintro a d b ⟨x,hx⟩ ⟨y,hy⟩
  let f := globalDiagonal k (F := F)
  obtain ⟨w,hw⟩ := h _ hx (b * (GeneralLinearGroup.map f y).val)
  refine ⟨upperUnit x y (x.val*w),?_⟩
  rw [upper_map,upper_mul,upperUnit_val]
  refine hb _ hx _ ?_ _ hy
  rw [Matrix.map_mul,← Matrix.mul_assoc]
  exact hw

end GRNormalization
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix

theorem change_compact {F : Type} [Field F] (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] {d p q : ℕ}
    (S : Matrix (Fin d) (Fin p ⊕ Fin q) F)
    (T : Matrix (Fin p ⊕ Fin q) (Fin d) F)
    (hst : S*T = 1) (hts : T*S = 1)
    (C : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) (Adeles F))) (hc : IsCompact C) :
    ∃ D : Set (Matrix (Fin d) (Fin d) (Adeles F)), IsCompact D ∧
      ∀ (x : Matrix (Fin d) (Fin d) (Adeles F)) (b : GL (Fin p ⊕ Fin q) F),
        T.map (globalDiagonal k) * x * S.map (globalDiagonal k) *
          b.val.map (globalDiagonal k) ∈ C →
        ∃ a : GL (Fin d) F, x * a.val.map (globalDiagonal k) ∈ D := by
  let f := globalDiagonal k (F := F)
  let transport := fun z : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) (Adeles F) =>
    S.map f * z * T.map f
  have cont : Continuous transport :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have cancel (b c : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) F) (h : b*c = 1) :
      (S*b*T) * (S*c*T) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ T S, hts,
      Matrix.mul_one, Matrix.mul_assoc S, h, Matrix.mul_one, hst]
  refine ⟨transport '' C, hc.image cont, ?_⟩
  intro x b hb
  let a : GL (Fin d) F := ⟨S*b.val*T, S*(b⁻¹).val*T,
    cancel _ _ b.mul_inv, cancel _ _ b.inv_mul⟩
  refine ⟨a,_,hb,?_⟩
  have he : S.map f * T.map f = 1 := by
    rw [← Matrix.map_mul, hst]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  change S.map f * (T.map f * x * S.map f * b.val.map f) * T.map f =
    x * (S*b.val*T).map f
  rw [← Matrix.mul_assoc (S.map f), ← Matrix.mul_assoc (S.map f),
    ← Matrix.mul_assoc (S.map f), he, Matrix.one_mul]
  simp only [Matrix.map_mul, Matrix.mul_assoc]

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Combine compact reductions of the two diagonal blocks, use additive
reduction for the off-diagonal block, then undo the change of basis. -/
namespace GRNormalization.Split
open ResearchSupport.Defs.Ramanujan Matrix

variable {F : Type} [Field F] {n d p q : ℕ} {H : C3.GroupModel F n}
    {P : Piece H d} (E : Split P p q)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem ad_cancel {z w : H.adelic} (hzw : z * w = 1) : E.ad k z * E.ad k w = 1 := by
  have e : E.S.map (globalDiagonal k) * E.T.map (globalDiagonal k) = 1 := by
    rw [← Matrix.map_mul, E.st]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  unfold ad
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E.S.map _) (E.T.map _), e, Matrix.one_mul,
    ← Matrix.mul_assoc (P.ad k z) (P.ad k w), ← P.ad_mul, hzw, P.ad_one, Matrix.one_mul,
    ← Matrix.map_mul, E.ts]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem bound
    (hl : ∃ C : Set (Sq p (Adeles F)), IsCompact C ∧
      ∀ (o : C3.NormalizedOrders F) (z : H.adelic), z ∈ Subgroup.center H.adelic →
        (∀ χ : C3.RationalCharacter H, χ.p.totalDegree ≤ n → C3.characterDegree k o χ z = 0) →
        ∃ a : C3.MatGroup p F, (E.ad k z).toBlocks₁₁ * a.val.map (globalDiagonal k) ∈ C)
    (hr : ∃ C : Set (Sq q (Adeles F)), IsCompact C ∧
      ∀ (o : C3.NormalizedOrders F) (z : H.adelic), z ∈ Subgroup.center H.adelic →
        (∀ χ : C3.RationalCharacter H, χ.p.totalDegree ≤ n → C3.characterDegree k o χ z = 0) →
        ∃ a : C3.MatGroup q F, (E.ad k z).toBlocks₂₂ * a.val.map (globalDiagonal k) ∈ C) :
    P.Bounded k := by
  obtain ⟨C, hc, left⟩ := hl
  obtain ⟨D, hd, right⟩ := hr
  obtain ⟨K, hK, combine⟩ := upper_compact k C hc D hd
  obtain ⟨L, hL, back⟩ := change_compact k E.S E.T E.st E.ts K hK
  refine ⟨L, hL, ?_⟩
  intro o z hz hχ
  let g : GL (Fin p ⊕ Fin q) (Adeles F) :=
    ⟨E.ad k z, E.ad k z⁻¹, E.ad_cancel k (mul_inv_cancel z), E.ad_cancel k (inv_mul_cancel z)⟩
  have l : g.val.toBlocks₂₁ = 0 := E.low_ad k z
  have r : (g⁻¹).val.toBlocks₂₁ = 0 := E.low_ad k z⁻¹
  obtain ⟨a, ha⟩ := combine (upperLeft g l r) (upperRight g l r) g.val.toBlocks₁₂
    (left o z hz hχ) (right o z hz hχ)
  rw [upper_decomp] at ha
  exact back (P.ad k z) a ha

end GRNormalization.Split
end

section
/- SPDX-License-Identifier: Apache-2.0
Each matrix entry of a linear subquotient is a linear combination of
the forward coordinate slots. Its determinant has total degree at most
the dimension of the subquotient, including dimension zero.
DetCharacterGR is already imported through ClosedMatrixGR. -/
namespace GRNormalization.Piece
open ResearchSupport.Defs.Ramanujan Matrix
noncomputable section

variable {F : Type} [Field F] {n d : ℕ} {H : C3.GroupModel F n} (P : Piece H d)

def actPoly : Sq d (C3.Reg n F) :=
  P.L.map (MvPolynomial.C : F →+* C3.Reg n F) *
    (Matrix.of fun i j : Fin n => (MvPolynomial.X (true, i, j) : C3.Reg n F)) *
      P.R.map (MvPolynomial.C : F →+* C3.Reg n F)

theorem actPoly_eval {K : Type} [Field K] [Algebra F K] (g : H.points K) :
    (MvPolynomial.eval₂Hom (algebraMap F K) (C3.entriesInv g.val)).mapMatrix
      P.actPoly = P.act g := by
  let ev := MvPolynomial.eval₂Hom (algebraMap F K) (C3.entriesInv g.val)
  ext i j
  change ev (P.actPoly i j) = P.act g i j
  simp only [actPoly, act, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
    map_sum, map_mul, ev, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  rfl

theorem actPoly_degree (i j : Fin d) : (P.actPoly i j).totalDegree ≤ 1 := by
  simp only [actPoly, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun u _ => ?_
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, add_zero]
  refine MvPolynomial.totalDegree_finsetSum_le fun v _ => ?_
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]

def char : C3.RationalCharacter H where
  p := P.actPoly.det
  χ K _ _ :=
    let f : H.points K →* K :=
      { toFun := fun g => (P.act g).det
        map_one' := by rw [P.act_one, Matrix.det_one]
        map_mul' := by intro a b; rw [P.act_mul, Matrix.det_mul] }
    f.toHomUnits
  value K _ _ g := by
    change (P.act g).det =
      MvPolynomial.eval₂Hom (algebraMap F K) (C3.entriesInv g.val) P.actPoly.det
    rw [RingHom.map_det, P.actPoly_eval]

theorem char_degree : P.char.p.totalDegree ≤ d := by
  change P.actPoly.det.totalDegree ≤ d
  rw [Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
  rw [Units.smul_def]
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _ : Fin d, 1 := Finset.sum_le_sum fun i _ => P.actPoly_degree (σ i) i
    _ = d := by simp

theorem char_eval {K : Type} [Field K] [Algebra F K] (g : H.points K) :
    (P.char.χ K g).val = (P.act g).det := rfl

end
end GRNormalization.Piece
end

section
/- SPDX-License-Identifier: Apache-2.0
Reindex a rational basis, put it in the columns of a matrix, and
transpose the compact product of admissible columns. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix

theorem basis_matrix {F : Type} [Field F] (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] {n : ℕ}
    (C : Set (Fin n → Adeles F)) (hc : IsCompact C) :
    ∃ D : Set (Matrix (Fin n) (Fin n) (Adeles F)), IsCompact D ∧
      ∀ (g : AdeleGL F n)
        (b : Module.Basis (Fin (Module.finrank F (Fin n → F))) F (Fin n → F)),
        (∀ i, g.val.mulVec (adelicVector k n (b i)) ∈ C) →
        ∃ a : C3.MatGroup n F,
          (g * GeneralLinearGroup.map (globalDiagonal k) a).val ∈ D := by
  let B : Set (Matrix (Fin n) (Fin n) (Adeles F)) := {M | ∀ i, M i ∈ C}
  have hB : IsCompact B :=
    isCompact_pi_infinite (s := fun _ : Fin n => C) (fun _ => hc)
  refine ⟨Matrix.transpose '' B, hB.image continuous_id.matrix_transpose, ?_⟩
  intro g b hb
  let e : Fin (Module.finrank F (Fin n → F)) ≃ Fin n := finCongr (by simp)
  let β := b.reindex e
  let s := Pi.basisFun F (Fin n)
  let a : C3.MatGroup n F :=
    ⟨s.toMatrix β, β.toMatrix s, s.toMatrix_mul_toMatrix_flip β, β.toMatrix_mul_toMatrix_flip s⟩
  let M := GeneralLinearGroup.map (globalDiagonal k) a
  have hcol (i : Fin n) : M.val.col i = adelicVector k n (b (e.symm i)) := by
    funext j
    change globalDiagonal k ((s.toMatrix β) j i) = globalDiagonal k (b (e.symm i) j)
    rw [Module.Basis.toMatrix_apply]
    simp [s, β]
  refine ⟨a, (g.val * M.val).transpose, ?_, Matrix.transpose_transpose _⟩
  intro i
  change (g.val * M.val).col i ∈ C
  rw [Matrix.col_mul_eq_mulVec_col, hcol]
  exact hb _

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
For a cyclic family, the determinant character gives a short vector.
Finitely many commuting operators carry it to a uniformly bounded basis. -/
namespace GRNormalization.Piece
open ResearchSupport.Defs.Ramanujan Matrix

variable {F : Type} [Field F] {n d : ℕ} {H : C3.GroupModel F n} (P : Piece H d)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem loc_det (z : H.adelic) (v : Place F) :
    GeneralLinearGroup.det (P.locUnit k z v) = P.char.component v (z v) := by
  let : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  apply Units.ext
  change ((P.ad k z).map (ev v)).det = (P.char.χ (LocalField v) (z v)).val
  rw [P.ad_eval]
  rfl

theorem bounded_zero (hz : d = 0) : P.Bounded k := by
  subst d
  refine ⟨{0}, isCompact_singleton, fun _ _ _ _ => ⟨1, ?_⟩⟩
  exact Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)

theorem bounded_of_cyclic (v₀ : Place F) (hd : d ≤ n) {m : ℕ}
    (b : Fin m → Sq d F) (hb : ∀ i, P.Centralizer k (b i))
    (hx : ∀ x : Fin d → F, x ≠ 0 →
      Submodule.span F (Set.range fun i => (b i).mulVec x) = ⊤) :
    P.Bounded k := by
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · exact P.bounded_zero k h0
  obtain ⟨C, hc, short⟩ := short_of_degree_zero k hpos v₀
  let B (i : Fin m) : Module.End F (Fin d → F) := (b i).mulVecLin
  let U (i : Fin m) (v : Fin d → Adeles F) := ((b i).map (globalDiagonal k)).mulVec v
  have cont (i : Fin m) : Continuous (U i) := continuous_const.matrix_mulVec continuous_id
  obtain ⟨K, hK, basis⟩ := cyclic_basis B U cont hx C hc
  obtain ⟨D, hD, mat⟩ := basis_matrix k K hK
  refine ⟨D, hD, ?_⟩
  intro o z hz hχ
  have hdeg : ∑ᶠ v, (C3.placeDegree k v : ℤ) *
      (o.ord v (GeneralLinearGroup.det (P.locUnit k z v))).toAdd = 0 := by
    simp only [P.loc_det]
    exact hχ P.char (P.char_degree.trans hd)
  obtain ⟨x, hne, y, hy, he⟩ := short o (P.locUnit k z) (P.loc_integral k z) hdeg
  let f (r : Fin d → F) := (P.ad k z).mulVec (adelicVector k d r)
  have fe : f x = y := by
    funext j
    apply RestrictedProduct.ext
    intro v
    exact (P.ad_vec_eval k z x v j).trans (he v j).symm
  have hf (i : Fin m) (r : Fin d → F) : f (B i r) = U i (f r) :=
    P.ad_vector_rational k z (b i) (hb i) hz r
  obtain ⟨s, hs⟩ := basis f hf ⟨x, hne, fe.symm ▸ hy⟩
  exact mat (P.adUnit k z) s hs

end GRNormalization.Piece
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapt the finite spanning argument of IrredTestsGR to the rational
   matrices commuting with the action of the adelic center. -/
namespace GRNormalization.Piece
open Matrix ResearchSupport.Defs.Ramanujan

variable {F : Type} [Field F] {n d : ℕ} {H : C3.GroupModel F n}

theorem orbit_dichotomy (P : Piece H d) (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] :
    (∃ (m : ℕ) (b : Fin m → Sq d F), (∀ i, P.Centralizer k (b i)) ∧
      ∀ x : Fin d → F, x ≠ 0 → Submodule.span F (Set.range fun i => (b i).mulVec x) = ⊤) ∨
    (∃ W : Submodule F (Fin d → F), W ≠ ⊥ ∧ W ≠ ⊤ ∧
      ∀ a : Sq d F, P.Centralizer k a → ∀ x ∈ W, a.mulVec x ∈ W) := by
  classical
  let C := {a : Sq d F // P.Centralizer k a}
  let M : C → Sq d F := Subtype.val
  let W (x : Fin d → F) := Submodule.span F (Set.range fun a : C => (M a).mulVec x)
  by_cases h : ∀ x, x ≠ 0 → W x = ⊤
  · left
    obtain ⟨ι,a,_,hs,hi⟩ := exists_linearIndependent' F M
    have : Finite ι := hi.finite
    let _ : Fintype ι := Fintype.ofFinite ι
    let e := Fintype.equivFin ι
    let b := fun j => M (a (e.symm j))
    refine ⟨Fintype.card ι,b,fun i => (a (e.symm i)).property,fun x hx => ?_⟩
    apply top_unique
    rw [← h x hx]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    have hm : M g ∈ Submodule.span F (Set.range (M ∘ a)) := by
      rw [hs]
      exact Submodule.subset_span (Set.mem_range_self g)
    change (M g).mulVec x ∈ _
    generalize M g = A at hm ⊢
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      apply Submodule.subset_span
      exact ⟨e i,by simp [b]⟩
    | zero => rw [zero_mulVec]; exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      rw [add_mulVec]
      exact Submodule.add_mem _ hu hv
    | smul c u _ hu =>
      rw [smul_mulVec]
      exact Submodule.smul_mem _ c hu
  · right
    push Not at h
    obtain ⟨x,hx,hW⟩ := h
    have one : P.Centralizer k 1 := by
      intro z _
      rw [Matrix.map_one _ (map_zero _) (map_one _)]
      exact Commute.one_right _
    have mul (a b : Sq d F) (ha : P.Centralizer k a) (hb : P.Centralizer k b) :
        P.Centralizer k (a*b) := by
      intro z hz
      rw [Matrix.map_mul]
      exact (ha z hz).mul_right (hb z hz)
    refine ⟨W x,?_,hW,?_⟩
    · intro he
      have hm : x ∈ W x := Submodule.subset_span ⟨⟨1,one⟩,one_mulVec x⟩
      rw [he,Submodule.mem_bot] at hm
      exact hx hm
    · intro a ha y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b,rfl⟩ := hy
        apply Submodule.subset_span
        exact ⟨⟨a * M b,mul _ _ ha b.property⟩,(mulVec_mulVec x a (M b)).symm⟩
      | zero => rw [mulVec_zero]; exact (W x).zero_mem
      | add u v _ _ hu hv =>
        rw [mulVec_add]
        exact (W x).add_mem hu hv
      | smul c u _ hu =>
        rw [mulVec_smul]
        exact (W x).smul_mem c hu

end GRNormalization.Piece
end

section
/- SPDX-License-Identifier: Apache-2.0
Induction on the dimension. At every split, restrictions of the
geometric coefficient operators remain centralizing. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix
variable {F : Type} [Field F] {n d p q : ℕ} {H : C3.GroupModel F n}

namespace Split
variable {P : Piece H d} (E : Split P p q)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem left_test (g : H.geom) (ℓ : AlgebraicClosure F →ₗ[F] F) :
    E.left.test g ℓ = (E.T * P.test g ℓ * E.S).toBlocks₁₁ := by
  unfold Piece.test
  rw [E.left_act]
  have h : (E.act g).map ℓ = E.T * P.test g ℓ * E.S := P.test_blocks E.T E.S g ℓ
  unfold Piece.test at h
  rw [← h]
  rfl

theorem right_test (g : H.geom) (ℓ : AlgebraicClosure F →ₗ[F] F) :
    E.right.test g ℓ = (E.T * P.test g ℓ * E.S).toBlocks₂₂ := by
  unfold Piece.test
  rw [E.right_act]
  have h : (E.act g).map ℓ = E.T * P.test g ℓ * E.S := P.test_blocks E.T E.S g ℓ
  unfold Piece.test at h
  rw [← h]
  rfl

theorem sub_commutes (h : P.Commutes k) : E.left.Commutes k ∧ E.right.Commutes k := by
  have aux (z : H.adelic) (hz : z ∈ Subgroup.center H.adelic)
      (g : H.geom) (ℓ : AlgebraicClosure F →ₗ[F] F) :
      let X := E.ad k z
      let Y := (E.T * P.test g ℓ * E.S).map (globalDiagonal k)
      Commute X.toBlocks₁₁ Y.toBlocks₁₁ ∧ Commute X.toBlocks₂₂ Y.toBlocks₂₂ := by
    intro X Y
    have heq : X * Y = Y * X :=
      (E.conjugate_commute k _ z (h z hz g ℓ)).eq
    have hx : X.toBlocks₂₁ = 0 := E.low_ad k z
    have hy : Y.toBlocks₂₁ = 0 := by
      change (E.T * P.test g ℓ * E.S).toBlocks₂₁.map (globalDiagonal k) = 0
      rw [E.test g ℓ]
      ext
      simp
    obtain ⟨a,b⟩ := blocks_mul X Y hx hy
    obtain ⟨c,d⟩ := blocks_mul Y X hy hx
    rw [heq] at a b
    exact ⟨a.symm.trans c,b.symm.trans d⟩
  constructor
  · intro z hz g ℓ
    rw [E.left_ad,E.left_test]
    exact (aux z hz g ℓ).1
  · intro z hz g ℓ
    rw [E.right_ad,E.right_test]
    exact (aux z hz g ℓ).2

theorem lift_bounds (hl : E.left.Bounded k) (hr : E.right.Bounded k) :
    P.Bounded k := by
  obtain ⟨C,hC,h₁⟩ := hl
  obtain ⟨D,hD,h₂⟩ := hr
  apply E.bound k
  · refine ⟨C,hC,fun o z hz hd => ?_⟩
    rw [← E.left_ad]
    exact h₁ o z hz hd
  · refine ⟨D,hD,fun o z hz hd => ?_⟩
    rw [← E.right_ad]
    exact h₂ o z hz hd
end Split

theorem bounded_piece (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F]
    (v₀ : Place F) (P : Piece H d) (hd : d ≤ n) (hc : P.Commutes k) :
    P.Bounded k := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases P.orbit_dichotomy k with ⟨m,b,hb,hx⟩|⟨W,h0,h1,stable⟩
    · exact P.bounded_of_cyclic k v₀ hd b hb hx
    obtain ⟨p,q,hp,hq,S,T,st,ts,block⟩ := space_split W h0 h1
    let E : Split P p q := ⟨S,T,st,ts,fun g ℓ => block _ (stable _ (fun z hz => hc z hz g ℓ))⟩
    obtain ⟨hl,hr⟩ := E.sub_commutes k hc
    exact E.lift_bounds k (ih p hp E.left (hp.le.trans hd) hl)
      (ih q hq E.right (hq.le.trans hd) hr)
end GRNormalization
end

section
namespace GRNormalization
open Matrix ResearchSupport.Defs.Ramanujan
noncomputable section

variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n)

def standardPiece : Piece H n where
  L := 1
  R := 1
  lr := Matrix.one_mul _
  mul K _ _ a b := by
    have e : (1 : Sq n F).map (algebraMap F K) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    dsimp only
    rw [e, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
    rfl

def LocalLinear : Prop :=
  ∀ (v : Place F) (M : Sq n (LocalField v)),
    (∀ a : H.localPoints v, Commute M a.val.val) →
    ∀ g : H.geom, ∀ ℓ : AlgebraicClosure F →ₗ[F] F,
      Commute M (((g.val.val).map ℓ).map (embedLocal v))

theorem standard_test (g : H.geom) (ℓ : AlgebraicClosure F →ₗ[F] F) :
    (standardPiece H).test g ℓ = g.val.val.map ℓ := by
  unfold Piece.test Piece.act
  dsimp only [standardPiece]
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one]

private theorem center_component (z : H.adelic) (hz : z ∈ Subgroup.center H.adelic)
    (v : Place F) (a : H.localPoints v) : Commute (z v).val.val a.val.val := by
  classical
  let u : H.adelic := RestrictedProduct.mulSingle H.level v a
  have hu : u v = a := RestrictedProduct.mulSingle_eq_same H.level v a
  have h := congrArg (fun w : H.adelic => w v) (Subgroup.mem_center_iff.mp hz u).symm
  change z v * u v = u v * z v at h
  rw [hu] at h
  exact congrArg (fun w : H.localPoints v => w.val.val) h

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem standard_ad (z : H.adelic) :
    (standardPiece H).ad k z = (adeleGL H z).val := by
  unfold Piece.ad
  dsimp only [standardPiece]
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one]

theorem commutes_of_local (h : LocalLinear H) : (standardPiece H).Commutes k := by
  intro z hz g ℓ
  rw [standard_ad, standard_test]
  apply Matrix.ext
  intro i j
  apply RestrictedProduct.ext
  intro v
  let ev : Adeles F →+* LocalField v :=
    RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v
  have he : ev.mapMatrix ((adeleGL H z).val * ((g.val.val.map ℓ).map (globalDiagonal k))) =
      ev.mapMatrix (((g.val.val.map ℓ).map (globalDiagonal k)) * (adeleGL H z).val) := by
    rw [map_mul, map_mul]
    exact (h v (z v).val.val (center_component H z hz v) g ℓ).eq
  exact congrArg (fun M => M i j) he

end
end GRNormalization
end
