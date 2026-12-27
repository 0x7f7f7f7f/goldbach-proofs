import Mathlib
import Conjectures.GeneralizedRamanujan.CuspidalCenterNormalization.Arithmetic
import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity.StandardLevi

section
namespace NatRepCoeffGR
private theorem reverseInverse {G : Type} [Group G] (x y : G) :
    (x*y)⁻¹ = y⁻¹*x⁻¹ := mul_inv_rev x y
end NatRepCoeffGR
open NatRepCoeffGR

/- SPDX-License-Identifier: Apache-2.0
   Matrix coefficients for polynomial expressions in entries and inverse
   entries. The same polynomial matrix works over every extension field. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan.C3
open Matrix MvPolynomial
open scoped Kronecker
noncomputable section

structure PolynomialRep (F : Type) [Field F] (n : ℕ) where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  M : Matrix I I (Reg n F)
  one : ∀ (K : Type) [Field K] [Algebra F K],
    M.map (eval₂ (algebraMap F K) (entriesInv (1 : MatGroup n K))) = 1
  mul : ∀ (K : Type) [Field K] [Algebra F K] (g h : MatGroup n K),
    M.map (eval₂ (algebraMap F K) (entriesInv (g*h))) =
      M.map (eval₂ (algebraMap F K) (entriesInv g)) *
        M.map (eval₂ (algebraMap F K) (entriesInv h))

instance {K : Type} [Field K] {d : ℕ} (p : PolynomialRep K d) : Fintype p.I := p.fin
instance {K : Type} [Field K] {d : ℕ} (p : PolynomialRep K d) : DecidableEq p.I := p.dec

variable {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ}

def PolynomialRep.eval (P : PolynomialRep F n) (g : MatGroup n K) : Matrix P.I P.I K :=
  P.M.map (eval₂ (algebraMap F K) (entriesInv g))

theorem PolynomialRep.eval_apply (P : PolynomialRep F n) (g : MatGroup n K) (i j : P.I) :
    P.eval g i j = eval₂ (algebraMap F K) (entriesInv g) (P.M i j) := rfl

@[simp] theorem PolynomialRep.eval_one (P : PolynomialRep F n) :
    P.eval (1 : MatGroup n K) = 1 := P.one K

theorem PolynomialRep.eval_mul (P : PolynomialRep F n) (g h : MatGroup n K) :
    P.eval (g*h) = P.eval g * P.eval h := P.mul K g h

def Realizes (P : PolynomialRep F n) (e : P.I → F) (p : Reg n F) : Prop :=
  ∃ l : P.I → F, ∀ (K : Type) [Field K] [Algebra F K] (g : MatGroup n K),
    eval₂ (algebraMap F K) (entriesInv g) p =
      ∑ i, algebraMap F K (l i) * (P.eval g).mulVec (fun j => algebraMap F K (e j)) i

namespace PolynomialRep

def trivial (F : Type) [Field F] (n : ℕ) : PolynomialRep F n where
  I := Unit
  M := 1
  one K _ _ := by ext i j; simp
  mul K _ _ g h := by
    have hm (x : MatGroup n K) :
        (1 : Matrix Unit Unit (Reg n F)).map (eval₂ (algebraMap F K) (entriesInv x)) = 1 := by
      ext i j
      simp
    rw [hm,hm,hm,one_mul]

def standard (F : Type) [Field F] (n : ℕ) : PolynomialRep F n where
  I := Fin n
  M := Matrix.of fun i j => X (true,i,j)
  one K _ _ := by ext i j; simp [entriesInv]
  mul K _ _ g h := by
    have hm (x : MatGroup n K) :
        (Matrix.of fun i j => (X (true,i,j) : Reg n F)).map
          (eval₂ (algebraMap F K) (entriesInv x)) = x.val := by
      ext i j
      simp [entriesInv]
    rw [hm,hm,hm,Units.val_mul]

def dual (F : Type) [Field F] (n : ℕ) : PolynomialRep F n where
  I := Fin n
  M := Matrix.of fun i j => X (false,j,i)
  one K _ _ := by ext i j; simp [entriesInv,Matrix.one_apply,eq_comm]
  mul K _ _ g h := by
    have hm (x : MatGroup n K) :
        (Matrix.of fun i j => (X (false,j,i) : Reg n F)).map
          (eval₂ (algebraMap F K) (entriesInv x)) = (x⁻¹).valᵀ := by
      ext i j
      simp [entriesInv]
    rw [hm,hm,hm,reverseInverse,Units.val_mul,transpose_mul]

variable (P Q : PolynomialRep F n)

theorem coordinate (i j : P.I) :
    Realizes P (fun u => if u = j then 1 else 0) (P.M i j) := by
  refine ⟨fun u => if u = i then 1 else 0, ?_⟩
  intro K _ _ g
  simp [Matrix.mulVec, dotProduct, apply_ite, eval_apply]

private theorem block_eval (g : MatGroup n K) :
    (fromBlocks P.M 0 0 Q.M).map (eval₂ (algebraMap F K) (entriesInv g)) =
      fromBlocks (P.eval g) 0 0 (Q.eval g) := by
  ext (i | i) (j | j) <;> simp [eval_apply]

def sumRep : PolynomialRep F n where
  I := P.I ⊕ Q.I
  M := fromBlocks P.M 0 0 Q.M
  one K _ _ := by rw [block_eval,eval_one,eval_one,fromBlocks_one]
  mul K _ _ g h := by
    rw [block_eval,block_eval,block_eval,eval_mul,eval_mul,fromBlocks_multiply]
    simp

theorem eval_sumRep (g : MatGroup n K) :
    (P.sumRep Q).eval g = fromBlocks (P.eval g) 0 0 (Q.eval g) :=
  block_eval P Q g

private theorem tensor_eval (g : MatGroup n K) :
    (P.M ⊗ₖ Q.M).map (eval₂ (algebraMap F K) (entriesInv g)) =
      (P.eval g) ⊗ₖ (Q.eval g) := by
  ext i j
  simp only [Matrix.map_apply,kroneckerMap_apply,eval₂_mul,eval_apply]

def tensorRep : PolynomialRep F n where
  I := P.I × Q.I
  M := P.M ⊗ₖ Q.M
  one K _ _ := by rw [tensor_eval,eval_one,eval_one,one_kronecker_one]
  mul K _ _ g h := by
    rw [tensor_eval,tensor_eval,tensor_eval,eval_mul,eval_mul,mul_kronecker_mul]

theorem eval_tensorRep (g : MatGroup n K) :
    (P.tensorRep Q).eval g = (P.eval g) ⊗ₖ (Q.eval g) :=
  tensor_eval P Q g

end PolynomialRep

section Coefficients

variable {I J : Type} [Fintype I] [Fintype J]

private def coeffValue (M : Matrix I I K) (l e : I → F) : K :=
  ∑ i, algebraMap F K (l i) * M.mulVec (fun j => algebraMap F K (e j)) i

private theorem coeffBlock (M : Matrix I I K) (N : Matrix J J K)
    (l e : I → F) (r u : J → F) :
    coeffValue (fromBlocks M 0 0 N) (Sum.elim l r) (Sum.elim e u) =
      coeffValue M l e + coeffValue N r u := by
  simp [coeffValue, Fintype.sum_sum_type, fromBlocks_mulVec, Function.comp_def]

private theorem coeffTensor (M : Matrix I I K) (N : Matrix J J K)
    (l e : I → F) (r u : J → F) :
    coeffValue (M ⊗ₖ N) (fun i => l i.1 * r i.2) (fun j => e j.1 * u j.2) =
      coeffValue M l e * coeffValue N r u := by
  have vec (i : I) (j : J) :
      (M ⊗ₖ N).mulVec (fun t => algebraMap F K (e t.1 * u t.2)) (i,j) =
        M.mulVec (fun k => algebraMap F K (e k)) i *
        N.mulVec (fun k => algebraMap F K (u k)) j := by
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
      map_mul,Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [coeffValue,Fintype.sum_prod_type,vec]
  simp only [map_mul,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

variable {P Q : PolynomialRep F n} {e : P.I → F} {u : Q.I → F} {p q : Reg n F}

theorem Realizes.zero (P : PolynomialRep F n) (e : P.I → F) : Realizes P e 0 := by
  refine ⟨fun _ => 0,?_⟩
  intro K _ _ g
  simp

theorem Realizes.add (hp : Realizes P e p) (hq : Realizes Q u q) :
    Realizes (P.sumRep Q) (Sum.elim e u) (p + q) := by
  obtain ⟨l,hl⟩ := hp
  obtain ⟨r,hr⟩ := hq
  refine ⟨Sum.elim l r,?_⟩
  intro K _ _ g
  rw [eval₂_add,hl K g,hr K g,P.eval_sumRep Q]
  exact (coeffBlock (P.eval g) (Q.eval g) l e r u).symm

theorem Realizes.mul (hp : Realizes P e p) (hq : Realizes Q u q) :
    Realizes (P.tensorRep Q) (fun i : P.I × Q.I => e i.1 * u i.2) (p * q) := by
  obtain ⟨l,hl⟩ := hp
  obtain ⟨r,hr⟩ := hq
  refine ⟨fun i : P.I × Q.I => l i.1 * r i.2,?_⟩
  intro K _ _ g
  rw [eval₂_mul,hl K g,hr K g,P.eval_tensorRep Q]
  exact (coeffTensor (P.eval g) (Q.eval g) l e r u).symm

end Coefficients

theorem realize_slot (i : MatrixSlot n) :
    ∃ (P : PolynomialRep F n) (e : P.I → F), Realizes P e (X i) := by
  rcases i with ⟨b,u,v⟩
  cases b
  · exact ⟨PolynomialRep.dual F n, _, (PolynomialRep.dual F n).coordinate v u⟩
  · exact ⟨PolynomialRep.standard F n, _, (PolynomialRep.standard F n).coordinate u v⟩

theorem realize_one (p : Reg n F) :
    ∃ (P : PolynomialRep F n) (e : P.I → F), Realizes P e p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨PolynomialRep.trivial F n, fun _ => 1, fun _ => c, ?_⟩
    intro K _ _ g
    change eval₂ (algebraMap F K) (entriesInv g) (C c) =
      ∑ i : Unit, algebraMap F K c *
        ((PolynomialRep.trivial F n).eval g).mulVec (fun _ => algebraMap F K (1 : F)) i
    rw [Fintype.sum_unique,eval₂_C]
    change _ = _ * (((1 : Matrix Unit Unit (Reg n F)).map
      (eval₂ (algebraMap F K) (entriesInv g))).mulVec (fun _ => algebraMap F K 1) ())
    simp [mulVec,dotProduct]
  | add p q hp hq =>
    obtain ⟨P,e,he⟩ := hp
    obtain ⟨Q,u,hu⟩ := hq
    exact ⟨P.sumRep Q, _, he.add hu⟩
  | mul_X p i hp =>
    obtain ⟨P,e,he⟩ := hp
    obtain ⟨Q,u,hu⟩ := realize_slot (F := F) i
    exact ⟨P.tensorRep Q, _, he.mul hu⟩

/-- One vector and one polynomial representation realize all requested
tests, with only the final linear functional depending on the test. -/
theorem realize_finite (s : Finset (Reg n F)) :
    ∃ (P : PolynomialRep F n) (e : P.I → F), ∀ p ∈ s, Realizes P e p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨PolynomialRep.trivial F n, fun _ => 1, by simp⟩
  | insert p s _ ih =>
    obtain ⟨P,e,he⟩ := realize_one p
    obtain ⟨Q,u,hu⟩ := ih
    refine ⟨P.sumRep Q, Sum.elim e u, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · simpa only [add_zero] using he.add (Realizes.zero Q u)
    · simpa only [zero_add] using (Realizes.zero P e).add (hu q h)

end
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
The linear equations of a polynomial orbit descend: contraction with
any base-linear functional preserves the defining ideal. -/
namespace GRNormalization
open Matrix MvPolynomial ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)
    (P : PolynomialRep F n) (e : P.I → F)

def orbPoly (i : P.I) : Reg n F := ∑ j, P.M i j * C (e j)

def orbVec {K : Type} [Field K] [Algebra F K] (g : MatGroup n K) : P.I → K :=
  (P.eval g).mulVec (fun j => algebraMap F K (e j))

theorem orb_eval {K : Type} [Field K] [Algebra F K] (g : MatGroup n K) (i : P.I) :
    eval₂ (algebraMap F K) (entriesInv g) (orbPoly P e i) = orbVec P e g i := by
  change eval₂Hom (algebraMap F K) (entriesInv g) (orbPoly P e i) = _
  simp only [orbPoly,map_sum,map_mul,eval₂Hom_C]
  rfl

def orbitFunctional : (P.I → F) →ₗ[F] (H.geom → AlgebraicClosure F) where
  toFun a g := ∑ i, algebraMap F (AlgebraicClosure F) (a i) * orbVec P e g.val i
  map_add' a b := by
    funext g
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' a b := by
    funext g
    simp [Algebra.smul_def,Finset.mul_sum,mul_assoc]

def orbitRelations : Submodule F (P.I → F) := LinearMap.ker (orbitFunctional H P e)

theorem relation_iff (a : P.I → F) :
    a ∈ orbitRelations H P e ↔
      ∀ g : H.geom, ∑ i, algebraMap F (AlgebraicClosure F) (a i) * orbVec P e g.val i = 0 :=
  LinearMap.mem_ker.trans funext_iff

theorem ideal_zero (g : H.geom) (p : Reg n F) (h : p ∈ Ideal.span H.equations) :
    eval₂ (algebraMap F (AlgebraicClosure F)) (entriesInv g.val) p = 0 := by
  have inc : Ideal.span H.equations ≤ RingHom.ker
      (eval₂Hom (algebraMap F (AlgebraicClosure F)) (entriesInv g.val)) :=
    Ideal.span_le.mpr fun q hq => (H.cut _ _).mp g.property q hq
  exact inc h

theorem descend_relation (a : P.I → AlgebraicClosure F)
    (ha : ∀ g : H.geom, ∑ i, a i * orbVec P e g.val i = 0)
    (ℓ : AlgebraicClosure F →ₗ[F] F) : ℓ ∘ a ∈ orbitRelations H P e := by
  let q : Reg n (AlgebraicClosure F) :=
    ∑ i, C (a i) * MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (orbPoly P e i)
  have ev (g : H.geom) : eval (entriesInv g.val) q = 0 := by
    simp only [q,map_sum,map_mul,eval_C,← eval₂_eq_eval_map,orb_eval]
    exact ha g
  have hq := H.geometricIdeal q (fun g hg => ev ⟨g,hg⟩)
  apply (relation_iff H P e _).mpr
  intro g
  have z := ideal_zero H g _ (coefficientMap_mem_span ℓ hq)
  change eval₂Hom _ _ _ = 0 at z
  have ev' (i : P.I) :
      eval₂Hom (algebraMap F (AlgebraicClosure F)) (entriesInv g.val) (orbPoly P e i) =
        orbVec P e g.val i := orb_eval P e g.val i
  simp only [q,map_sum,coefficientMap_C_mul_map,map_mul,eval₂Hom_C,ev'] at z
  exact z

theorem relation_translated (r : P.I → F) (hr : r ∈ orbitRelations H P e)
    (g : H.geom) (ℓ : AlgebraicClosure F →ₗ[F] F) :
    ℓ ∘ ((fun i => algebraMap F (AlgebraicClosure F) (r i)) ᵥ* P.eval g.val) ∈
      orbitRelations H P e := by
  apply descend_relation
  intro h
  have eq := (relation_iff H P e r).mp hr (g*h)
  change (fun i => algebraMap F (AlgebraicClosure F) (r i)) ⬝ᵥ
    ((P.eval (g.val*h.val)) *ᵥ _) = 0 at eq
  rw [P.eval_mul,← mulVec_mulVec,dotProduct_mulVec] at eq
  exact eq

end
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Preservation of a space of relations is a polynomial identity.
We first test it over the algebraic closure and then descend it. -/
namespace GRNormalization
open Matrix MvPolynomial ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)
    (P : PolynomialRep F n) (e : P.I → F) {m : ℕ}
    (R : Matrix (Fin m) P.I F) (B : Matrix P.I (Fin m) F)
    (rows : ∀ i, R i ∈ orbitRelations H P e)
    (frame : ∀ r ∈ orbitRelations H P e, r ᵥ* B ᵥ* R = r)

include rows frame in
theorem preserved_geom (g : H.geom) :
    let i := algebraMap F (AlgebraicClosure F)
    R.map i * P.eval g.val * B.map i * R.map i = R.map i * P.eval g.val := by
  intro i
  apply Matrix.ext
  intro a j
  have eq := row_descend R B ((R.map i * P.eval g.val) a) (by
    rw [mul_apply_eq_vecMul]
    exact fun ℓ => frame _ (relation_translated H P e _ (rows a) g ℓ))
  rw [mul_apply_eq_vecMul,mul_apply_eq_vecMul]
  exact congrFun eq j

variable {K : Type} [Field K] [Algebra F K]
def matrixPoly : Matrix (Fin m) P.I (Reg n F) := R.map (C : F →+* Reg n F) * P.M

theorem eval_matrixPoly (g : MatGroup n K) :
    (matrixPoly P R).map (eval₂Hom (algebraMap F K) (entriesInv g)) =
      R.map (algebraMap F K) * P.eval g := by
  unfold matrixPoly
  erw [Matrix.map_mul]
  have h : (R.map (C : F →+* Reg n F)).map (eval₂Hom (algebraMap F K) (entriesInv g)) =
      R.map (algebraMap F K) := by ext; simp
  rw [h]
  rfl

def actionPoly : Matrix (Fin m) (Fin m) (Reg n F) := matrixPoly P R * B.map (C : F →+* Reg n F)

theorem eval_actionPoly (g : MatGroup n K) :
    (actionPoly P R B).map (eval₂Hom (algebraMap F K) (entriesInv g)) =
      R.map (algebraMap F K) * P.eval g * B.map (algebraMap F K) := by
  unfold actionPoly
  erw [Matrix.map_mul,eval_matrixPoly]
  congr 1
  ext; simp

set_option maxHeartbeats 1800000 in
include rows frame in
theorem preserved_all (g : H.points K) :
    let i := algebraMap F K
    R.map i * P.eval g.val * B.map i * R.map i = R.map i * P.eval g.val := by
  let D := actionPoly P R B * R.map (C : F →+* Reg n F) - matrixPoly P R
  have ev (L : Type) [Field L] [Algebra F L] (a : H.points L) :
      let j := algebraMap F L
      D.map (eval₂Hom j (entriesInv a.val)) =
        R.map j * P.eval a.val * B.map j * R.map j - R.map j * P.eval a.val := by
    intro j
    unfold D
    erw [Matrix.map_sub,Matrix.map_mul]
    rw [eval_actionPoly,eval_matrixPoly]
    have h : (R.map (C : F →+* Reg n F)).map (eval₂Hom j (entriesInv a.val)) =
        R.map j := by ext; simp
    rw [h]
    exact map_sub _
  intro i
  apply sub_eq_zero.mp
  rw [← ev K g]
  ext s t
  change eval₂ (algebraMap F K) (entriesInv g.val) (D s t) = 0
  apply eval_vanishes H (D s t) _ K g
  intro a
  have h := ev (AlgebraicClosure F) a
  dsimp only at h
  rw [preserved_geom H P e R B rows frame a,sub_self] at h
  exact congrArg (fun M => M s t) h
end
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Plücker coordinates for the translated relation space carry the
determinant character of the stabilizer. -/
namespace GRNormalization
open Matrix MvPolynomial ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)
    (P : PolynomialRep F n) (e : P.I → F) {m : ℕ}
    (R : Matrix (Fin m) P.I F) (B : Matrix P.I (Fin m) F)
    (rb : R * B = 1) (rows : ∀ i, R i ∈ orbitRelations H P e)
    (frame : ∀ r ∈ orbitRelations H P e, r ᵥ* B ᵥ* R = r)

variable {K : Type} [Field K] [Algebra F K]
def frameMat (g : H.points K) : Matrix (Fin m) (Fin m) K :=
  R.map (algebraMap F K) * P.eval g.val * B.map (algebraMap F K)

include rows frame in
theorem frame_transform (g : H.points K) (a : MatGroup n K) :
    R.map (algebraMap F K) * P.eval (g.val * a) =
      frameMat H P R B g * (R.map (algebraMap F K) * P.eval a) := by
  unfold frameMat
  rw [P.eval_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    preserved_all H P e R B rows frame g]

include rb rows frame in
theorem frame_character :
    ∃ χ : RationalCharacter H,
      ∀ (L : Type) [Field L] [Algebra F L] (g : H.points L),
      (χ.χ L g).val = (frameMat H P R B g).det := by
  let ρ (L : Type) [Field L] [Algebra F L] :
      H.points L →* Matrix (Fin m) (Fin m) L :=
    { toFun := frameMat H P R B
      map_one' := by
        unfold frameMat
        rw [Subgroup.coe_one,P.eval_one,Matrix.mul_one,← Matrix.map_mul,rb]
        exact Matrix.map_one _ (map_zero _) (map_one _)
      map_mul' := by
        intro g h
        change R.map (algebraMap F L) * P.eval (g.val * h.val) * B.map (algebraMap F L) =
          frameMat H P R B g * (R.map (algebraMap F L) * P.eval h.val * B.map (algebraMap F L))
        rw [frame_transform H P e R B rows frame g h.val,Matrix.mul_assoc] }
  refine ⟨⟨(actionPoly P R B).det,fun L _ _ =>
    GeneralLinearGroup.det.comp (ρ L).toHomUnits,?_⟩,fun L _ _ g => rfl⟩
  intro L _ _ g
  let ev := eval₂Hom (algebraMap F L) (entriesInv g.val)
  change (frameMat H P R B g).det = ev (actionPoly P R B).det
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  exact (eval_actionPoly P R B g.val).symm

def plucker (t : Fin m → P.I) : Reg n F := ((matrixPoly P R).submatrix id t).det

theorem plucker_eval (t : Fin m → P.I) (a : MatGroup n K) :
    eval₂ (algebraMap F K) (entriesInv a) (plucker P R t) =
      ((R.map (algebraMap F K) * P.eval a).submatrix id t).det := by
  change eval₂Hom (algebraMap F K) (entriesInv a) ((matrixPoly P R).submatrix id t).det = _
  rw [RingHom.map_det_submatrix,eval_matrixPoly]

include rows frame in
theorem plucker_action (χ : RationalCharacter H)
    (hc : ∀ (L : Type) [Field L] [Algebra F L] (g : H.points L),
      (χ.χ L g).val = (frameMat H P R B g).det)
    (t : Fin m → P.I) (g : H.points K) (a : MatGroup n K) :
    eval₂ (algebraMap F K) (entriesInv (g.val * a)) (plucker P R t) =
      (χ.χ K g).val * eval₂ (algebraMap F K) (entriesInv a) (plucker P R t) := by
  rw [hc K g,plucker_eval,plucker_eval,frame_transform H P e R B rows frame g a,
    Matrix.submatrix_mul _ _ id id t Function.bijective_id,Matrix.det_mul]
  rfl
end
end GRNormalization
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan

theorem finite_equations {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n) :
    ∃ s : Finset (C3.Reg n F), (∀ p ∈ s, p ∈ H.equations) ∧
      ∀ g : C3.MatGroup n F,
        (∀ p ∈ s, MvPolynomial.eval (C3.entriesInv g) p = 0) → g ∈ H.points F := by
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := C3.Reg n F) H.equations).mp (Ideal.fg_of_isNoetherianRing (Ideal.span H.equations))
  refine ⟨s,fun _ hp => hs hp,fun g hg => (H.cut F g).mpr ?_⟩
  let ev := MvPolynomial.eval (C3.entriesInv g)
  have hk : Ideal.span H.equations ≤ RingHom.ker ev := by
    change Ideal.span H.equations = Ideal.span (s : Set (C3.Reg n F)) at he
    rw [he]
    exact Ideal.span_le.mpr (fun p hp => RingHom.mem_ker.mpr (hg p hp))
  intro p hp
  exact RingHom.mem_ker.mp (hk (Ideal.subset_span hp))

end GRNormalization
end

section
namespace GRNormalization
open Matrix

variable {F ι : Type} [Field F] [Fintype ι] {m : ℕ}

/-- Evaluate the determinant on a family of proposed columns. -/
private def columnDet (A : Matrix (Fin m) ι F) :
    MultilinearMap (RingHom.id F) (fun _ : Fin m => ι → F) F :=
  Matrix.detRowAlternating.toMultilinearMap.compLinearMap (fun _ => A.mulVecLin)

private lemma columnDet_single [DecidableEq ι] (A : Matrix (Fin m) ι F) (t : Fin m → ι) :
    columnDet A (fun i => Pi.single (t i) 1) = (A.submatrix id t).det := by
  change (Matrix.of fun i j => (A *ᵥ Pi.single (t i) 1) j).det = _
  rw [← Matrix.det_transpose (A.submatrix id t)]
  apply congrArg Matrix.det
  ext i j
  simp

private lemma columnDet_apply (A : Matrix (Fin m) ι F)
    (C : Matrix ι (Fin m) F) :
    columnDet A (fun i j => C j i) = (A * C).det := by
  rw [← Matrix.det_transpose (A * C)]
  rfl

/-- Equality of the scaled maximal minors implies equality on arbitrary
    column tuples by multilinearity. -/
theorem minors_det_mul (A B : Matrix (Fin m) ι F) (u v : F)
    (e : ∀ t : Fin m → ι, u * (A.submatrix id t).det = v * (B.submatrix id t).det)
    (C : Matrix ι (Fin m) F) : u * (A*C).det = v * (B*C).det := by
  classical
  have h : u • columnDet A = v • columnDet B := by
    apply MultilinearMap.pi_ext
    intro t
    apply MultilinearMap.ext_ring
    change u * columnDet A (fun i => Pi.single (t i) 1) =
      v * columnDet B (fun i => Pi.single (t i) 1)
    rw [columnDet_single, columnDet_single, e]
  rw [← columnDet_apply, ← columnDet_apply]
  exact DFunLike.congr_fun h (fun i j => C j i)

theorem minors_separate (A B : Matrix (Fin m) ι F)
    (hA : ∃ C : Matrix ι (Fin m) F, A*C = 1)
    (u v : F) (hu : u ≠ 0) (_hv : v ≠ 0)
    (e : ∀ t : Fin m → ι, u * (A.submatrix id t).det = v * (B.submatrix id t).det)
    (x : ι → F) (hx : B.mulVec x = 0) : A.mulVec x = 0 := by
  obtain ⟨C,hC⟩ := hA
  funext i
  have he := minors_det_mul A B u v e (C.updateCol i x)
  rw [Matrix.mul_updateCol, Matrix.mul_updateCol, hC, hx,
    ← Matrix.cramer_apply, ← Matrix.cramer_apply, Matrix.cramer_one,
    map_zero, Pi.zero_apply, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hu

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Proportional maximal minors identify the relevant kernels. Evaluating
the relation space at the identity then separates the rational cosets. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix

theorem relation_at_identity {F : Type} [Field F] {n : ℕ}
    (H : C3.GroupModel F n) (P : PolynomialRep F n) (e : P.I → F)
    (r : P.I → F) (hr : r ∈ orbitRelations H P e) : r ⬝ᵥ e = 0 := by
  have h := (relation_iff H P e r).mp hr 1
  simp only [orbVec, Subgroup.coe_one, P.eval_one, Matrix.one_mulVec] at h
  apply (algebraMap F (AlgebraicClosure F)).injective
  simp only [map_zero, dotProduct, map_sum, map_mul]
  exact h

theorem separate_orbit {F : Type} [Field F] {n : ℕ}
    (H : C3.GroupModel F n) (P : PolynomialRep F n) (e : P.I → F)
    (s : Finset (C3.Reg n F))
    (hs : ∀ g : C3.MatGroup n F,
      (∀ p ∈ s, MvPolynomial.eval (C3.entriesInv g) p = 0) → g ∈ H.points F)
    (inc : ∀ p ∈ s, p ∈ H.equations) (realize : ∀ p ∈ s, Realizes P e p)
    {m : ℕ} (R : Matrix (Fin m) P.I F) (B : Matrix P.I (Fin m) F)
    (rb : R * B = 1) (rows : ∀ i, R i ∈ orbitRelations H P e)
    (frame : ∀ r ∈ orbitRelations H P e, r ᵥ* B ᵥ* R = r)
    (a b : C3.MatGroup n F) (u v : F) (hu : u ≠ 0) (hv : v ≠ 0)
    (eq : ∀ t : Fin m → P.I, u * ((R * P.eval a).submatrix id t).det =
      v * ((R * P.eval b).submatrix id t).det) : a * b⁻¹ ∈ H.points F := by
  have hzero : R *ᵥ e = 0 :=
    funext fun i => relation_at_identity H P e (R i) (rows i)
  have hinv : ∃ C : Matrix P.I (Fin m) F, (R * P.eval a) * C = 1 := by
    refine ⟨P.eval a⁻¹ * B, ?_⟩
    rw [← Matrix.mul_assoc, Matrix.mul_assoc R, ← P.eval_mul, mul_inv_cancel,
      P.eval_one, Matrix.mul_one, rb]
  let x := P.eval b⁻¹ *ᵥ e
  have hx : (R * P.eval b) *ᵥ x = 0 := by
    unfold x
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← P.eval_mul, mul_inv_cancel,
      P.eval_one, Matrix.mul_one, hzero]
  have hsep := minors_separate (R * P.eval a) (R * P.eval b) hinv u v hu hv eq x hx
  have hvan : R *ᵥ (P.eval (a * b⁻¹) *ᵥ e) = 0 := by
    rw [P.eval_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact hsep
  apply hs
  intro p hp
  obtain ⟨l, hl⟩ := realize p hp
  have hr : l ∈ orbitRelations H P e := by
    apply (relation_iff H P e l).mpr
    intro g
    exact (hl (AlgebraicClosure F) g.val).symm.trans
      ((H.cut _ _).mp g.property p (inc p hp))
  change MvPolynomial.eval₂ (algebraMap F F) (C3.entriesInv (a * b⁻¹)) p = 0
  rw [hl F]
  change l ⬝ᵥ (P.eval (a * b⁻¹) *ᵥ e) = 0
  rw [← frame l hr, ← Matrix.dotProduct_mulVec, hvan, dotProduct_zero]

end GRNormalization
end
