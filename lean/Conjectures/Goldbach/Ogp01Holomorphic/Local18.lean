import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book002Stickelberger
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Ogp01Holomorphic.Local02
import Conjectures.Goldbach.Ogp01Holomorphic.Local03
import Conjectures.Goldbach.Ogp01Holomorphic.Local04
import Conjectures.Goldbach.Ogp01Holomorphic.Local05
import Conjectures.Goldbach.Ogp01Holomorphic.Local06
import Conjectures.Goldbach.Ogp01Holomorphic.Local07
import Conjectures.Goldbach.Ogp01Holomorphic.Local08
import Conjectures.Goldbach.Ogp01Holomorphic.Local09
import Conjectures.Goldbach.Ogp01Holomorphic.Local10
import Conjectures.Goldbach.Ogp01Holomorphic.Local11
import Conjectures.Goldbach.Ogp01Holomorphic.Local12
import Conjectures.Goldbach.Ogp01Holomorphic.Local13
import Conjectures.Goldbach.Ogp01Holomorphic.Local14
import Conjectures.Goldbach.Ogp01Holomorphic.Local15
import Conjectures.Goldbach.Ogp01Holomorphic.Local16
import Conjectures.Goldbach.Ogp01Holomorphic.Local17
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Lib.ClassField.Places.DecompositionCompletion
import Lib.GaloisRep.Main.LocalConditions
import Lib.General.Geometry.GaloisCovers
import Lib.General.NumberTheory.ImaginaryQuadraticField
import Lib.PadicHodge.PeriodRings.Ainf
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- QuarticField.Rank
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable [Fact p.Prime]
namespace Point
lemma unramified (u : Point K p) (hp : (discr K).natAbs < p) :
    u.v.asIdeal.ramificationIdx ℤ = 1 := by
  have hn : ¬ (p:ℤ) ∣ discr K := by
    rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (discr_ne_zero _)) hp
  rw [Ideal.ramificationIdx_eq_one_iff]
  exact (not_dvd_discr_iff_forall_mem K (𝓞 K) (Nat.prime_iff_prime_int.mp Fact.out)).mp hn
    _ u.v.isPrime (by simpa using u.belongs)
lemma sum_degree (hp : (discr K).natAbs < p) :
    ∑ u : Point K p, u.degree = Module.finrank ℚ K := by
  rw [← RingOfIntegers.rank,← Ideal.sum_ramification_inertia_eq_finrank (baseIdeal p) (𝓞 K)]
  apply Fintype.sum_equiv (equiv K p)
  intro u
  change _ = u.v.asIdeal.ramificationIdx ℤ * u.degree
  rw [unramified u hp,one_mul]
end Point
end GLPrime.QuarticField
end
end
-- QuarticField.Products
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable [Fact p.Prime]
variable {B : Type} [CommRing B] {t : ℂ}
def localDen (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (z : B) :=
  ∏ u : Point K p, (1 - z ^ u.degree)
end GLPrime.QuarticField
end
end
-- Eich.Slash
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
def slash (w : ℕ) (F : ℂ → ℂ) (U : Mat2) (z : ℂ) := jj U z ^ w * F (mob U z)
lemma slash_mul (w : ℕ) (F : ℂ → ℂ) (U R : Mat2) (hR : 0 < R.det) (hz : 0 < z.im) :
    slash w F (U*R) z = slash w (slash w F U) R z := by
  have hj := jj_ne_zero hR hz
  simp only [slash,An4.mob_mul U R z hj,jj_mul U R z hj,mul_pow]
  unfold mob
  ring
lemma slash_poly (hP : P ∈ degreeLT ℂ (w+1)) (hR : 0 < R.det) (hz : 0 < z.im) :
    slash w (fun z => P.eval z) R z = (polyActW w R P).eval z :=
  (eval_polyActW_an3 w R hP (jj_ne_zero hR hz)).symm
lemma poly_ext (h : ∀ z : ℂ, 0 < z.im → P.eval z = Q.eval z) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f:=fun i : ℕ => Complex.I + (i:ℂ))
  · intro a b e
    exact_mod_cast add_left_cancel e
  exact fun i => h _ (by simp)
lemma slash_one (w : ℕ) (F : ℂ → ℂ) (z : ℂ) : slash w F 1 z = F z := by
  simp [slash,mob,jj]
lemma slash_neg (w : ℕ) (F : ℂ → ℂ) (z : ℂ) :
    slash w F (-1) z = (-1:ℂ)^w * F z := by
  rw [slash,An4.mob_neg,An4.jj_neg]
  simp [mob,jj]
lemma sl_pos (A : DM.SL) : 0 < A.val.det := by rw [A.property];exact one_pos
lemma row_mul (x : PVec N) (A B : DM.SL) :
    rowAct N (rowAct N x A.val) B.val = rowAct N x (A*B).val := rowAct_mul_an3 _ _ _ _
lemma row_one (x : PVec N) : rowAct N x (1:DM.SL).val = x := rowAct_one _ _
end GLPrime.Eich
end
end
-- Eich.Errors
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
structure DefinedOver (S : Subring ℂ) (w : ℕ) (P : ℂ[X]) : Prop where
  degree : P ∈ degreeLT ℂ (w+1)
  coeff : ∀ i, P.coeff i ∈ S
namespace DefinedOver
lemma zero (S : Subring ℂ) (w : ℕ) : DefinedOver S w 0 :=
  ⟨zero_mem _,fun _ => by simp⟩
lemma add (h : DefinedOver S w P) (g : DefinedOver S w Q) : DefinedOver S w (P+Q) :=
  ⟨add_mem h.degree g.degree,fun i => by rw [coeff_add];exact S.add_mem (h.coeff i) (g.coeff i)⟩
lemma neg (h : DefinedOver S w P) : DefinedOver S w (-P) :=
  ⟨neg_mem h.degree,fun i => by rw [coeff_neg];exact S.neg_mem (h.coeff i)⟩
lemma of_lifts (h : P ∈ degreeLT ℂ (w+1)) (hP : P ∈ lifts S.subtype) :
    DefinedOver S w P := by
  rw [lifts_iff_coeff_lifts] at hP
  refine ⟨h,fun i => ?_⟩
  obtain ⟨x,hx⟩ := hP i
  rw [← hx]
  exact x.property
lemma act (h : DefinedOver S w P) (U : Mat2) : DefinedOver S w (polyActW w U P) := by
  apply of_lifts (polyActW_mem _ _ _)
  let L := lifts S.subtype
  have hC (z : ℂ) (hz : z ∈ S) : C z ∈ L := C_mem_lifts S.subtype ⟨z,hz⟩
  have hL (i : Fin 2) : C (U i 0 : ℂ)*X + C (U i 1 : ℂ) ∈ L :=
    L.add_mem (L.mul_mem (hC _ (intCast_mem S _)) (X_mem_lifts _)) (hC _ (intCast_mem S _))
  simp only [polyActW,LinearMap.coe_mk,AddHom.coe_mk]
  exact L.sum_mem (fun i _ => L.mul_mem (L.mul_mem (hC _ (h.coeff i)) (L.pow_mem (hL 0) i))
    (L.pow_mem (hL 1) (w-i)))
end DefinedOver
end GLPrime.Eich
end
end
-- Eich.Defect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable {H : ℂ → ℂ}
structure Defect (S : Subring ℂ) (w : ℕ) (F G : ℂ → ℂ) (U : Mat2) (P : ℂ[X]) : Prop where
  integral : DefinedOver S w P
  eqn : ∀ z : ℂ, 0 < z.im → slash w F U z = G z + P.eval z
namespace Defect
lemma unique (h : Defect S w F G U P) (h' : Defect S w F G U Q) : P = Q :=
  poly_ext fun z hz => add_left_cancel ((h.eqn z hz).symm.trans (h'.eqn z hz))
lemma one (S : Subring ℂ) (w : ℕ) (F : ℂ → ℂ) : Defect S w F F 1 0 :=
  ⟨DefinedOver.zero _ _,fun z _ => by rw [slash_one,eval_zero,add_zero]⟩
lemma transport (h : Defect S w F G U P) (hR : 0 < R.det) (hz : 0 < z.im) :
    slash w F (U*R) z = slash w G R z + (polyActW w R P).eval z := by
  rw [slash_mul _ _ _ _ hR hz,← slash_poly h.integral.degree hR hz]
  rw [slash,h.eqn _ (mob_im hR hz),mul_add]
  rfl
lemma mul (h : Defect S w F G U P) (g : Defect S w G H R Q) (hR : 0 < R.det) :
    Defect S w F H (U*R) (polyActW w R P+Q) := by
  refine ⟨(h.integral.act R).add g.integral,fun z hz => ?_⟩
  rw [h.transport hR hz,g.eqn z hz,eval_add]
  abel
lemma inv (h : Defect S w F G A.val P) :
    Defect S w G F (A⁻¹).val (-polyActW w (A⁻¹).val P) := by
  refine ⟨(h.integral.act _).neg,fun z hz => ?_⟩
  have he := h.transport (sl_pos A⁻¹) hz
  rw [← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one,
    slash_one] at he
  rw [eval_neg,he]
  abel
end Defect
end GLPrime.Eich
end
end
-- Eich.Period
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
abbrev E (f : NebentypusCuspForm N ((w:ℤ)+2) χ) := eichFam₁ N w f.toCuspForm
def PeriodAt (S : Subring ℂ) (f : NebentypusCuspForm N ((w:ℤ)+2) χ) (A : DM.SL) :=
  ∀ x : PVec N, IsPrimAn3 N x →
    ∃ P, Defect S w (E f x) (E f (rowAct N x A.val)) A.val P
def Includes (S : Subring ℂ) (f : NebentypusCuspForm N ((w:ℤ)+2) χ) :=
  ∀ x, DefinedOver S w (Pfam₁ w f x)
lemma period_S (hf : Includes S f) : PeriodAt S f ModularGroup.S := by
  intro x hx
  let y := rowAct N x ModularGroup.S.val
  have hy := isPrim_rowAct_an3 ModularGroup.S hx
  have hm : ModularGroup.S.val = matS := by rw [ModularGroup.coe_S]; rfl
  refine ⟨-Pfam₁ w f y,(hf _).neg,fun z hz => ?_⟩
  have he := Pfam₁_spec w f y hy z hz
  rw [← hm,actF_fiber_an3] at he
  change E f y z - slash w (E f x) ModularGroup.S.val z = _ at he
  rw [eval_neg]
  change _ = E f y z + - (Pfam₁ w f y).eval z
  linear_combination -he
lemma period_T (S : Subring ℂ) (f : NebentypusCuspForm N ((w:ℤ)+2) χ) :
    PeriodAt S f ModularGroup.T := by
  intro x hx
  have hy := isPrim_rowAct_an3 ModularGroup.T hx
  have hm : ModularGroup.T.val = matT := by rw [ModularGroup.coe_T]; rfl
  refine ⟨0,DefinedOver.zero _ _,fun z hz => ?_⟩
  rw [eval_zero,add_zero]
  have he := actF_T_eichFam₁ N w f.toCuspForm _ hy z hz
  rw [← hm,actF_fiber_an3] at he
  exact he
omit [NeZero N] in
lemma PeriodAt.mul (ha : PeriodAt S f A) (hb : PeriodAt S f B) : PeriodAt S f (A*B) := by
  intro x hx
  obtain ⟨P,hP⟩ := ha x hx
  obtain ⟨Q,hQ⟩ := hb _ (isPrim_rowAct_an3 A hx)
  rw [row_mul] at hQ
  exact ⟨_,hP.mul hQ (sl_pos B)⟩
omit [NeZero N] in
lemma PeriodAt.inv (ha : PeriodAt S f A) : PeriodAt S f A⁻¹ := by
  intro x hx
  obtain ⟨P,hP⟩ := ha _ (isPrim_rowAct_an3 A⁻¹ hx)
  rw [row_mul,inv_mul_cancel,row_one] at hP
  exact ⟨_,hP.inv⟩
lemma Includes.all (hf : Includes S f) (A : DM.SL) : PeriodAt S f A := by
  have hA : A ∈ Subgroup.closure {ModularGroup.S,ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hA using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl|rfl
    · exact period_S hf
    exact period_T S f
  | one =>
    intro x _
    rw [row_one]
    exact ⟨0,Defect.one _ _ _⟩
  | mul a b _ _ ha hb => exact ha.mul hb
  | inv a _ ha => exact ha.inv
end GLPrime.Eich
end
end
-- Eich.Row
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
abbrev row (N : ℕ) (A : DM.SL) := rowAct N (e1_an2 N) A.val
lemma row_val (N : ℕ) (A : DM.SL) (i : Fin 2) : row N A i = A 1 i := by
  simp [row,rowAct,e1_an2,matN,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
lemma row_product (N : ℕ) (A B : DM.SL) :
    row N (A*B) = rowAct N (row N A) B.val := (row_mul _ _ _).symm
lemma row_stable : row N A = e1_an2 N ↔ A ∈ Gamma1 N := by
  constructor
  · intro h
    have h₀ : (A 1 0 : ZMod N) = 0 := (row_val N A 0).symm.trans (congrFun h 0)
    have h₁ : (A 1 1 : ZMod N) = 1 := (row_val N A 1).symm.trans (congrFun h 1)
    let D : Gamma0 N := ⟨A,Gamma0_mem.mpr h₀⟩
    exact (Gamma1_mem N A).mpr ((Gamma1_to_Gamma0_mem D).mp h₁)
  intro h
  obtain ⟨_,h₁,h₀⟩ := (Gamma1_mem N A).mp h
  funext i
  rw [row_val]
  fin_cases i
  · exact h₀
  exact h₁
lemma row_eq (h : row N A = row N B) : A*B⁻¹ ∈ Gamma1 N := by
  rw [← row_stable,row_product,h,← row_product,mul_inv_cancel]
  exact row_one _
lemma row_diag (h : A ∈ Gamma0 N) :
    row N A = (fun i => (Gamma0Map N ⟨A,h⟩) * e1_an2 N i) := by
  funext i
  rw [row_val]
  fin_cases i
  · change (A 1 0 : ZMod N) = _ * 0
    rw [Gamma0_mem.mp h,mul_zero]
  change (A 1 1 : ZMod N) = (A 1 1 : ZMod N) * 1
  rw [mul_one]
variable [NeZero N]
lemma row_lift (hx : IsPrimAn3 N x) : row N (liftSL N x) = x :=
  rowAct_e1_liftSL_an2 _ _ hx
lemma row_prim (hN : 5 ≤ N) (A : DM.SL) : IsPrimAn3 N (row N A) :=
  isPrim_rowAct_an3 A (isPrim_e0_an3 N (by omega))
lemma E_diag (hN : 5 ≤ N) (h : A ∈ Gamma0 N) :
    E f (row N A) = χ (A 1 1 : ZMod N) • E f (e1_an2 N) := by
  have hu := (Group.isUnit (⟨A,h⟩ : Gamma0 N)).map (Gamma0Map N)
  rw [row_diag h]
  exact eichFam₁_unit_smul f hu.unit (e1_an2 N) (isPrim_e0_an3 N (by omega))
end GLPrime.Eich
end
end
-- Eich.Base
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
def Periods (S : Subring ℂ) (f : NebentypusCuspForm N ((w:ℤ)+2) χ)
    (C₀ : DM.SL → ℂ[X]) :=
  ∀ A, Defect S w (E f (e1_an2 N)) (E f (row N A)) A.val (C₀ A)
lemma Includes.periods (h : Includes S f) (hN : 5 ≤ N) :
    ∃ C₀, Periods S f C₀ := by
  exact Classical.axiomOfChoice fun A => h.all A (e1_an2 N) (isPrim_e0_an3 N (by omega))
omit [NeZero N] in
lemma Periods.column (h : Periods S f C₀) (hA : A ∈ Gamma1 N) :
    Defect S w (E f (e1_an2 N)) (E f (e1_an2 N)) A.val (C₀ A) := by
  have h' := h A
  rwa [row_stable.mpr hA] at h'
lemma Periods.upper (h : Periods S f C₀) (hN : 5 ≤ N) (hA : A ∈ Gamma0 N) :
    Defect S w (E f (e1_an2 N)) (χ (A 1 1 : ZMod N) • E f (e1_an2 N)) A.val (C₀ A) := by
  have h' := h A
  rwa [E_diag hN hA] at h'
omit [NeZero N] in
lemma Periods.law (h : Periods S f C₀) (hA : A ∈ Gamma1 N) (B : DM.SL) :
    C₀ (A*B) = polyActW w B.val (C₀ A) + C₀ B := by
  have he := h (A*B)
  rw [row_product,row_stable.mpr hA] at he
  exact he.unique ((h.column hA).mul (h B) (sl_pos B))
lemma Periods.twist (h : Periods S f C₀) (hN : 5 ≤ N) (hA : A ∈ Gamma0 N)
    (B : DM.SL) (hB : B ∈ Gamma1 N) :
    C₀ (A*B) = polyActW w B.val (C₀ A) + χ (A 1 1 : ZMod N) • C₀ B := by
  apply poly_ext
  intro z hz
  have ht := (h.upper hN hA).transport (sl_pos B) hz
  have hs := (h (A*B)).eqn z hz
  have hb := (h.column hB).eqn (z:=z) hz
  have hr : row N (A*B) = row N A := by
    rw [row_product,row_diag hA]
    have he := row_stable.mpr hB
    unfold row at he
    change rowAct N (Gamma0Map N ⟨A,hA⟩ • e1_an2 N) B.val = Gamma0Map N ⟨A,hA⟩ • e1_an2 N
    rw [rowAct,Matrix.smul_vecMul,← rowAct,he]
  rw [hr,E_diag hN hA,Matrix.SpecialLinearGroup.coe_mul,ht,Pi.smul_apply,smul_eq_mul] at hs
  have hh (x : ℂ) (g : ℂ → ℂ) : slash w (x • g) B.val z = x * slash w g B.val z := by
    simp only [slash,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  rw [hh,hb] at hs
  rw [eval_add,smul_eq_C_mul,eval_mul,eval_C]
  linear_combination -hs
end GLPrime.Eich
end
end
-- Eich.Induce
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
def Coboundary (N w : ℕ) (C₀ : DM.SL → ℂ[X]) (P : ℂ[X]) :=
  P ∈ degreeLT ℂ (w+1) ∧ ∀ A ∈ Gamma1 N, C₀ A = polyActW w A.val P - P
def extendPoly (N w : ℕ) (C₀ : DM.SL → ℂ[X]) (P : ℂ[X]) (x : PVec N) :=
  if addOrderOf x = N then
    C₀ (liftSL N x) - polyActW w (liftSL N x).val P
  else 0
omit [NeZero N] in
lemma Coboundary.same (h : Coboundary N w C₀ P) (hh : Periods S f C₀)
    (he : row N A = row N B) :
    C₀ A - polyActW w A.val P = C₀ B - polyActW w B.val P := by
  have hm := row_eq he
  have hn := hh.law hm B
  rw [h.2 _ hm,map_sub,← polyActW_mul,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel_right] at hn
  rw [hn]
  abel
lemma Coboundary.at_row (h : Coboundary N w C₀ P) (hh : Periods S f C₀) (hN : 5 ≤ N)
    (A : DM.SL) : extendPoly N w C₀ P (row N A) = C₀ A - polyActW w A.val P := by
  rw [extendPoly,ite_eq_left (show addOrderOf (row N A) = N from row_prim hN A)]
  exact h.same hh (row_lift (row_prim hN A))
omit [NeZero N] in
lemma extended_degree (hh : Periods S f C₀) (P : ℂ[X]) (x : PVec N) :
    extendPoly N w C₀ P x ∈ degreeLT ℂ (w+1) := by
  rw [extendPoly]
  split
  · exact sub_mem (hh _).integral.degree (polyActW_mem _ _ _)
  exact zero_mem _
def correctedFamily (f : NebentypusCuspForm N ((w:ℤ)+2) χ)
    (C₀ : DM.SL → ℂ[X]) (P : ℂ[X]) (x : PVec N) (z : ℂ) :=
  E f x z + (extendPoly N w C₀ P x).eval z
lemma Coboundary.translated (h : Coboundary N w C₀ P) (hh : Periods S f C₀) (hN : 5 ≤ N)
    (A : DM.SL) (hz : 0 < z.im) :
    correctedFamily f C₀ P (row N A) z =
      slash w (fun t => E f (e1_an2 N) t - P.eval t) A.val z := by
  rw [correctedFamily,h.at_row hh hN,eval_sub,← slash_poly h.1 (sl_pos A) hz]
  rw [← add_sub_assoc,← (hh A).eqn z hz]
  simp only [slash,mul_sub]
end GLPrime.Eich
end
end
-- Eich.Invariant
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
lemma Coboundary.at_product (h : Coboundary N w C₀ P) (hh : Periods S f C₀) (hN : 5 ≤ N)
    (A B : DM.SL) (hz : 0 < z.im) :
    correctedFamily f C₀ P (row N (A*B)) z =
      slash w (correctedFamily f C₀ P (row N A)) B.val z := by
  rw [h.translated hh hN _ hz,Matrix.SpecialLinearGroup.coe_mul,slash_mul _ _ _ _ (sl_pos B) hz]
  conv_rhs => rw [slash,h.translated hh hN A (mob_im (sl_pos B) hz)]
  rfl
lemma Coboundary.at_label (h : Coboundary N w C₀ P) (hh : Periods S f C₀) (hN : 5 ≤ N)
    (hx : IsPrimAn3 N x) (B : DM.SL) (hz : 0 < z.im) :
    correctedFamily f C₀ P (rowAct N x B.val) z =
      slash w (correctedFamily f C₀ P x) B.val z := by
  have he := h.at_product hh hN (liftSL N x) B hz
  rwa [row_product,row_lift hx] at he
lemma Coboundary.invariant (h : Coboundary N w C₀ P) (hh : Periods S f C₀) (hN : 5 ≤ N)
    (B : DM.SL) : FamInvAn3 N w (correctedFamily f C₀ P) B := by
  intro x hx z hz
  let y := rowAct N x (B⁻¹).val
  have he : rowAct N y B.val = x := by unfold y;rw [row_mul,inv_mul_cancel,row_one]
  have hy := h.at_label hh hN (isPrim_rowAct_an3 B⁻¹ hx) B hz
  change correctedFamily f C₀ P (rowAct N y B.val) z = slash w (correctedFamily f C₀ P y) _ _ at hy
  rw [← he,actF_fiber_an3]
  exact hy.symm
lemma Coboundary.eqn (h : Coboundary N w C₀ P) (hh : Periods S f C₀) (hN : 5 ≤ N)
    (hx : IsPrimAn3 N x) (B : DM.SL) (hz : 0 < z.im) :
    actF N w B.val (E f) x z + (actN N w B.val (extendPoly N w C₀ P) x).eval z =
      E f x z + (extendPoly N w C₀ P x).eval z := by
  have he := h.invariant hh hN B x hx z hz
  unfold correctedFamily at he
  rw [actF_add_an3,actF_poly_an3 _ _ (sl_pos B) _ (extended_degree hh P) _ hz] at he
  exact he
end GLPrime.Eich
end
end
-- Eich.Parity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
omit [NeZero N] in
lemma absent_label (C₀ : DM.SL → ℂ[X]) (P : ℂ[X]) (hx : addOrderOf x ≠ N) :
    extendPoly N w C₀ P x = 0 := by rw [extendPoly,ite_eq_right hx]
lemma Coboundary.neg (h : Coboundary N w C₀ P) (hh : Periods S f C₀) (hN : 5 ≤ N)
    (hf : f.toCuspForm ≠ 0) (x : PVec N) :
    extendPoly N w C₀ P (-x) = centralScalar w • extendPoly N w C₀ P x := by
  by_cases hx : addOrderOf x = N
  · apply poly_ext
    intro z hz
    have he := h.at_label hh hN hx (-1) hz
    have hu : (-1 : DM.SL).val = -1 := by simp
    rw [hu,rowAct_neg_mat,rowAct_one,slash_neg] at he
    have hχ := character_neg_one_eq_centralScalar w f hf
    unfold correctedFamily E at he
    rw [eichFam₁_neg_of_parity w f hχ x hx,Pi.smul_apply,smul_eq_mul,mul_add] at he
    rw [smul_eq_C_mul,eval_mul,eval_C]
    exact add_left_cancel he
  rw [absent_label _ _ hx,absent_label _ _ (by rwa [addOrderOf_neg]),smul_zero]
lemma act_absent (C₀ : DM.SL → ℂ[X]) (P : ℂ[X]) (hx : addOrderOf x ≠ N) (A : DM.SL) :
    actN N w A.val (extendPoly N w C₀ P) x = 0 := by
  rw [actN_apply]
  apply sum_eq_zero
  intro y hy
  have hne : addOrderOf y ≠ N := by
    intro ht
    apply hx
    rw [← (mem_filter.mp hy).2]
    exact isPrim_rowAct_an3 A ht
  rw [absent_label _ _ hne,map_zero]
lemma Coboundary.translate (h : Coboundary N w C₀ P) (hh : Periods S f C₀) (hN : 5 ≤ N) :
    actN N w matT (extendPoly N w C₀ P) = extendPoly N w C₀ P := by
  funext x
  by_cases hx : addOrderOf x = N
  · apply poly_ext
    intro z hz
    have he := h.eqn hh hN hx ModularGroup.T hz
    rw [show ModularGroup.T.val = matT by rw [ModularGroup.coe_T];rfl] at he
    unfold E at he
    rw [actF_T_eichFam₁ _ _ _ x hx z hz] at he
    exact add_left_cancel he
  rw [absent_label _ _ hx,← show ModularGroup.T.val = matT by rw [ModularGroup.coe_T];rfl]
  exact act_absent _ _ hx _
end GLPrime.Eich
end
end
-- Eich.Nonzero
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
lemma Coboundary.induced (h : Coboundary N w C₀ P) (hh : Periods S f C₀) (hN : 5 ≤ N)
    (hf : f.toCuspForm ≠ 0) : extendPoly N w C₀ P ∈ IndTParity N w := by
  refine ⟨fun x => ⟨extended_degree hh P x,absent_label C₀ P,h.neg hh hN hf x⟩,?_⟩
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h.translate hh hN))
theorem Periods.nontrivial (hh : Periods S f C₀) (hN : 5 ≤ N) (hf : f.toCuspForm ≠ 0) :
    ∀ P, ¬ Coboundary N w C₀ P := by
  intro P h
  refine eichFam₁_not_coboundary N hN w f.toCuspForm hf _ (h.induced hh hN hf)
    (fun x hx z hz => ?_)
  have he := h.eqn hh hN hx ModularGroup.S hz
  rw [show ModularGroup.S.val = matS by rw [ModularGroup.coe_S];rfl] at he
  rw [algActN_S_an3 _ _ (extended_degree hh P),Pi.sub_apply,eval_sub]
  unfold E at he
  linear_combination -he
end GLPrime.Eich
end
end
-- Eich.Raw
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (rep Lifts mulLift corrected adjust BaseAt Covers indexPerm)
variable [Fact p.Prime] {J : ZMod p → ℤ} {t : Option (ZMod p)} {a : ℂ}
def residues (p : ℕ) (i : ZMod p) : ℤ := i.val
lemma hecke_sum (p : ℕ) [Fact p.Prime] :
    heckeInfty p = ∑ t : Option (ZMod p), hk (rep p (residues p) t) := by
  rw [heckeInfty_prime p Fact.out,Fintype.sum_option,add_comm]
  congr 1
  symm
  apply sum_bij (fun i _ => i.val)
  · exact fun i _ => mem_range.mpr i.val_lt
  · intro i _ j _ he
    exact ZMod.val_injective p he
  · intro i hi
    exact ⟨(i:ZMod p),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  intro i _
  simp [Gm,rep,residues]
lemma actF_unique (h : IsUnit (U.det : ZMod N)) (h₁ : rowAct N x U = y)
    (w : ℕ) (Φ : PVec N → ℂ → ℂ) (z : ℂ) :
    actF N w U Φ y z = slash w (Φ x) U z := by
  have he : (univ.filter fun t : PVec N => rowAct N t U = y) = {x} := by
    ext t
    simp only [mem_filter,mem_singleton,mem_univ,true_and,← h₁]
    exact (rowAct_inj N U h).eq_iff
  rw [actF,he,sum_singleton]
  rfl
def shiftedRow (N p : ℕ) (i : Fin 2) := (p:ZMod N) * e1_an2 N i
omit [NeZero N] [Fact p.Prime] in
lemma shifted_finite (N : ℕ) (J : ZMod p → ℤ) (i : ZMod p) :
    rowAct N (e1_an2 N) (rep p J (some i)) = shiftedRow N p := by
  funext j
  fin_cases j <;> simp [shiftedRow,e1_an2,rowAct,matN,rep,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
omit [NeZero N] [Fact p.Prime] in
lemma shifted_infty (N : ℕ) (J : ZMod p → ℤ) :
    rowAct N (shiftedRow N p) (rep p J none) = shiftedRow N p := by
  funext j
  fin_cases j <;> simp [shiftedRow,e1_an2,rowAct,matN,rep,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
omit [NeZero N] [Fact p.Prime] in
lemma det_unit (h : p.Coprime N) (J : ZMod p → ℤ) (t : Option (ZMod p)) :
    IsUnit ((rep p J t).det : ZMod N) := by
  rw [ModularField.rep_det,Int.cast_natCast]
  exact (ZMod.isUnit_iff_coprime _ _).mpr h
lemma shifted_prim (hN : 5 ≤ N) (h : p.Coprime N) : IsPrimAn3 N (shiftedRow N p) := by
  rw [← shifted_finite N (residues p) 0]
  unfold IsPrimAn3
  rw [rowAct_addOrderOf _ _ (det_unit h _ _)]
  exact isPrim_e0_an3 N (by omega)
end GLPrime.Eich
end
end
-- Eich.Hecke
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (rep Lifts mulLift corrected adjust BaseAt Covers indexPerm)
variable [Fact p.Prime] {J : ZMod p → ℤ} {t : Option (ZMod p)} {a : ℂ}
omit [Fact p.Prime] in
lemma E_shifted (hN : 5 ≤ N) (hc : p.Coprime N) :
    E f (shiftedRow N p) = χ p • E f (e1_an2 N) :=
  eichFam₁_unit_smul f (ZMod.unitOfCoprime p hc) _ (isPrim_e0_an3 N (by omega))
lemma raw_identity (hN : 5 ≤ N) (hc : p.Coprime N)
    (hf : IsHeckeEigenformAtχ f p a) (hz : 0 < z.im) :
    χ p * slash w (E f (e1_an2 N)) (rep p (residues p) none) z +
      (∑ i, slash w (E f (e1_an2 N)) (rep p (residues p) (some i)) z) =
        a * E f (e1_an2 N) z := by
  have hpn := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hc
  have he := algActF_heckeInfty_eichFam₁ N hN w p hpn f a hf _ (shifted_prim hN hc) z hz
  rw [hecke_sum,algActF_sum_hk_an2,Fintype.sum_option] at he
  have hs (i : ZMod p) :
      actF N w (rep p (residues p) (some i)) (E f) (shiftedRow N p) z =
        slash w (E f (e1_an2 N)) (rep p (residues p) (some i)) z :=
    actF_unique (det_unit hc _ _) (shifted_finite N _ i) _ _ _
  have hi := actF_unique (det_unit hc (residues p) none) (shifted_infty N _) w (E f) z
  have ht := E_shifted (f:=f) hN hc
  have hu : χ p ≠ 0 := (isUnit_iff_ne_zero.mp ((ZMod.unitOfCoprime p hc).isUnit.map χ))
  rw [show eichFam₁ N w f.toCuspForm = E f from rfl] at he
  simp only [hi,hs,ht,Pi.smul_apply,smul_eq_mul] at he
  have hnone (U : Mat2) : slash w (χ p • E f (e1_an2 N)) U z =
      χ p * slash w (E f (e1_an2 N)) U z := by
    simp only [slash,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  rw [hnone] at he
  rw [he]
  field_simp
end GLPrime.Eich
end
end
-- Eich.Translation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (rep Lifts mulLift corrected adjust BaseAt Covers indexPerm)
variable [Fact p.Prime] {J : ZMod p → ℤ} {t : Option (ZMod p)} {a : ℂ}
omit [Fact p.Prime] in
lemma E_trans (hN : 5 ≤ N) (f : NebentypusCuspForm N ((w:ℤ)+2) χ)
    (i : ℤ) (hz : 0 < z.im) :
    slash w (E f (e1_an2 N)) (ModularGroup.T^i).val z = E f (e1_an2 N) z := by
  have ht : FamInvAn3 N w (E f) ModularGroup.T :=
    famInv_T_of_an3 (actF_T_eichFam₁ N w f.toCuspForm)
  have hu : FamInvAn3 N w (E f) (ModularGroup.T^i) := by
    cases i with
    | ofNat n => simpa using ht.pow_an3 n
    | negSucc n => simpa using (ht.pow_an3 (n+1)).inv_an3
  have hs : row N (ModularGroup.T^i) = e1_an2 N := by
    apply row_stable.mpr
    exact (Gamma1 N).zpow_mem (by simp [Gamma1_mem,ModularGroup.coe_T]) i
  have he := hu _ (row_prim hN (ModularGroup.T^i)) z hz
  rw [actF_fiber_an3] at he
  change slash w _ _ _ = E f (row N (ModularGroup.T^i)) _ at he
  rwa [hs] at he
omit [NeZero N] in
lemma translate_rep (hl : Lifts J) (i : ZMod p) :
    ∃ n : ℤ, rep p J (some i) = (ModularGroup.T^n).val * rep p (residues p) (some i) := by
  have hd : (p:ℤ) ∣ J i - residues p i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hl i,residues]
    simp
  obtain ⟨n,hn⟩ := hd
  refine ⟨n,?_⟩
  rw [ModularGroup.coe_T_zpow]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [rep,Matrix.mul_apply,Fin.sum_univ_two]
  linear_combination hn
lemma change_finite (hN : 5 ≤ N) (hl : Lifts J) (i : ZMod p)
    (f : NebentypusCuspForm N ((w:ℤ)+2) χ) (hz : 0 < z.im) :
    slash w (E f (e1_an2 N)) (rep p J (some i)) z =
      slash w (E f (e1_an2 N)) (rep p (residues p) (some i)) z := by
  obtain ⟨n,hn⟩ := translate_rep hl i
  have hR : 0 < (rep p (residues p) (some i)).det := by rw [ModularField.rep_det];exact_mod_cast NeZero.pos p
  rw [hn,slash_mul _ _ _ _ hR hz,slash,E_trans hN f n (mob_im hR hz)]
  rfl
end GLPrime.Eich
end
end
-- Eich.Sum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (rep Lifts mulLift corrected adjust BaseAt Covers indexPerm)
variable [Fact p.Prime] {J : ZMod p → ℤ} {t : Option (ZMod p)} {a : ℂ}
def SumLaw (S : Subring ℂ) (w : ℕ) (F : ℂ → ℂ) (J : ZMod p → ℤ) (B : DM.SL)
    (a : ℂ) (Q : ℂ[X]) :=
  DefinedOver S w Q ∧ ∀ z : ℂ, 0 < z.im →
    ∑ t, slash w F (corrected J B t) z = a * F z + Q.eval z
omit [NeZero N] in
lemma positive_rep (J : ZMod p → ℤ) (t : Option (ZMod p)) : 0 < (rep p J t).det := by
  rw [ModularField.rep_det]
  exact_mod_cast NeZero.pos p
omit [NeZero N] in
lemma positive_corr (J : ZMod p → ℤ) (B : DM.SL) (t : Option (ZMod p)) :
    0 < (corrected J B t).det := by
  rw [corrected,Matrix.det_mul,(adjust B t).property,one_mul]
  exact positive_rep J t
def correction (w : ℕ) (J : ZMod p → ℤ) (P : ℂ[X]) := polyActW w (rep p J none) P
lemma Periods.sum (h : Periods S f C₀) (hN : 5 ≤ N) (hc : p.Coprime N)
    (hf : IsHeckeEigenformAtχ f p a) (hl : Lifts J)
    (hb : B ∈ Gamma0 N) (hd : (B 1 1 : ZMod N) = p) :
    SumLaw S w (E f (e1_an2 N)) J B a (correction w J (C₀ B)) := by
  refine ⟨(h B).integral.act _,fun z hz => ?_⟩
  have h₀ := (h.upper hN hb).transport (positive_rep J none) hz
  have h₁ : slash w (χ p • E f (e1_an2 N)) (rep p J none) z =
      χ p * slash w (E f (e1_an2 N)) (rep p (residues p) none) z := by
    simp only [slash,rep,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  rw [hd,h₁] at h₀
  have h₂ (i : ZMod p) : corrected J B (some i) = rep p J (some i) := by
    simp [corrected,adjust]
  rw [Fintype.sum_option,show corrected J B none = B.val * rep p J none from rfl,h₀]
  simp only [h₂,change_finite hN hl _ f hz]
  rw [add_right_comm,raw_identity hN hc hf hz]
  rfl
end GLPrime.Eich
end
end
-- Eich.Intertwine
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (rep Lifts mulLift corrected adjust BaseAt Covers indexPerm)
variable [Fact p.Prime] {J : ZMod p → ℤ} {t : Option (ZMod p)} {a : ℂ}
variable {T₀ : Option (ZMod p) → DM.SL}
omit [NeZero N] in
lemma SumLaw.right (h : SumLaw S w F J B a Q) (A : DM.SL) (hz : 0 < z.im) :
    ∑ t, slash w F (corrected J B t * A.val) z =
      a * slash w F A.val z + (polyActW w A.val Q).eval z := by
  have hu (t) : slash w F (corrected J B t * A.val) z =
      jj A.val z ^ w * slash w F (corrected J B t) (mob A.val z) :=
    slash_mul _ _ _ _ (sl_pos A) hz
  simp only [hu,← mul_sum,h.2 _ (mob_im (sl_pos A) hz)]
  rw [eval_polyActW_an3 w _ h.1.degree (jj_ne_zero (sl_pos A) hz),slash]
  ring
omit [NeZero N] in
lemma SumLaw.left (h : SumLaw S w F J B a Q) (A : DM.SL)
    (he : ∀ t, corrected J B t * A.val = (T₀ t).val * corrected J B (indexPerm p A t))
    (ht : ∀ t, Defect S w F F (T₀ t).val (C₀ (T₀ t))) (hz : 0 < z.im) :
    ∑ t, slash w F (corrected J B t * A.val) z =
      a * F z + Q.eval z +
        (∑ t, polyActW w (corrected J B (indexPerm p A t)) (C₀ (T₀ t))).eval z := by
  have hu (t) := (ht t).transport (positive_corr J B (indexPerm p A t)) hz
  rw [eval_finsetSum,← h.2 z hz]
  simp only [he,hu,sum_add_distrib]
  rw [Equiv.sum_comp (indexPerm p A) (fun i => slash w F (corrected J B i) z)]
omit [NeZero N] in
lemma SumLaw.poly (h : SumLaw S w F J B a Q) (ha : Defect S w F F A.val (C₀ A))
    (he : ∀ t, corrected J B t * A.val = (T₀ t).val * corrected J B (indexPerm p A t))
    (ht : ∀ t, Defect S w F F (T₀ t).val (C₀ (T₀ t))) :
    ∑ t, polyActW w (corrected J B (indexPerm p A t)) (C₀ (T₀ t)) =
      a • C₀ A + (polyActW w A.val Q - Q) := by
  apply poly_ext
  intro z hz
  have hv := (h.left A he ht hz).symm.trans (h.right A hz)
  rw [ha.eqn z hz] at hv
  rw [eval_add,eval_sub,smul_eq_C_mul,eval_mul,eval_C]
  linear_combination hv
end GLPrime.Eich
end
end
-- Eich.Equations
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (rep Lifts mulLift corrected adjust BaseAt Covers indexPerm)
variable [Fact p.Prime] {J : ZMod p → ℤ} {t : Option (ZMod p)} {a : ℂ}
open GLPrime.ModularField (column_anti diamondConj)
variable {A₀ : Gamma1 M} {B₀ : Gamma0 M} {T₀ : Option (ZMod p) → Gamma1 M}
omit [NeZero N] [Fact p.Prime] in
lemma lower_base (hm : N ∣ M) (hb : BaseAt p B₀) :
    B₀.val ∈ Gamma0 N ∧ (B₀.val 1 1 : ZMod N) = p := by
  have hl := congrArg (ZMod.castHom hm (ZMod N)) (Gamma0_mem.mp B₀.property)
  unfold BaseAt at hb
  have hr := congrArg (ZMod.castHom hm (ZMod N)) hb
  rw [map_intCast,map_zero] at hl
  rw [map_intCast,map_natCast] at hr
  exact ⟨Gamma0_mem.mpr hl,hr⟩
theorem Periods.hecke (h : Periods S f C₀) (hN : 5 ≤ N) (hm : N ∣ M) (hc : p.Coprime N)
    (hf : IsHeckeEigenformAtχ f p a) (hl : Lifts J) (hb : BaseAt p B₀)
    (ht : Covers J B₀ A₀ T₀) :
    ∑ t, polyActW w (corrected J B₀.val (indexPerm p A₀.val t)) (C₀ (T₀ t).val) =
      a • C₀ A₀.val + (polyActW w A₀.val.val (correction w J (C₀ B₀.val)) -
        correction w J (C₀ B₀.val)) := by
  obtain ⟨hu,hd⟩ := lower_base hm hb
  exact (h.sum hN hc hf hl hu hd).poly (h.column (column_anti hm A₀.property))
    (T₀:=fun t => (T₀ t).val) ht (fun t => h.column (column_anti hm (T₀ t).property))
omit [Fact p.Prime] in
theorem Periods.diamond (h : Periods S f C₀) (hN : 5 ≤ N) (hm : N ∣ M)
    (hb : BaseAt p B₀) (A₀ : Gamma1 M) :
    polyActW w B₀.val.val (C₀ (diamondConj B₀ A₀).val) =
      χ p • C₀ A₀.val + (polyActW w A₀.val.val (C₀ B₀.val) - C₀ B₀.val) := by
  obtain ⟨hu,hd⟩ := lower_base hm hb
  have he : (diamondConj B₀ A₀).val * B₀.val = B₀.val * A₀.val := by
    change B₀.val * A₀.val * B₀.val⁻¹ * B₀.val = _
    group
  have hh := h.law (column_anti hm (diamondConj B₀ A₀).property) B₀.val
  rw [he,h.twist hN hu _ (column_anti hm A₀.property),hd] at hh
  rw [← eq_sub_iff_add_eq] at hh
  rw [hh]
  abel
end GLPrime.Eich
end
end
-- Eich.Column
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
def slice (w : ℕ) (U : Mat2) : ℂ[X] →ₗ[ℂ] ℂ :=
  (Polynomial.aeval (0:ℂ)).toLinearMap.comp (hom w (C (U 0 0 : ℂ)) (C (U 1 0 : ℂ)))
lemma slice_def (w : ℕ) (U : Mat2) (P : ℂ[X]) :
    slice w U P = (hom w (C (U 0 0 : ℂ)) (C (U 1 0 : ℂ)) P).eval 0 := by
  simp [slice]
def mono (w i : ℕ) (U : Mat2) : ℤ := U 0 0 ^ i * U 1 0 ^ (w-i)
lemma slice_sum (w : ℕ) (U : Mat2) (P : ℂ[X]) :
    slice w U P = ∑ i ∈ range (w+1), P.coeff i * (mono w i U : ℂ) := by
  rw [slice_def,hom_apply,eval_finsetSum]
  simp only [mono,Int.cast_mul,Int.cast_pow,eval_mul,eval_pow,eval_C]
lemma slice_act (w : ℕ) (R U : Mat2) (P : ℂ[X]) :
    slice w U (polyActW w R P) = slice w (R*U) P := by
  rw [slice_def,hom_polyActW,slice_def]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul,map_mul,map_add]
lemma DefinedOver.slice_mem (h : DefinedOver S w P) (U : Mat2) : slice w U P ∈ S := by
  rw [slice_sum]
  exact S.sum_mem fun i _ => S.mul_mem (h.coeff i) (intCast_mem S _)
end GLPrime.Eich
end
end
-- Eich.Separate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
lemma slice_value (hP : P ∈ degreeLT ℂ (w+1)) (hU : (U 1 0 : ℂ) ≠ 0) :
    slice w U P = (U 1 0 : ℂ)^w * P.eval ((U 0 0 : ℂ) / U 1 0) := by
  let R : Mat2 := !![0,U 0 0;0,U 1 0]
  have hv := eval_polyActW_an3 w R hP (z:=0) (by simpa [R,jj] using hU)
  rw [slice_def]
  simpa [R,polyActW_eq_hom,jj,mob] using hv
def slope (N t : ℕ) : DM.SL :=
  ⟨!![1+(t:ℤ)*N,t;N,1],by simp [Matrix.det_fin_two]⟩
lemma slope_mem (N t : ℕ) : slope N t ∈ Gamma1 N := by
  rw [Gamma1_mem]
  simp [slope,ZMod.natCast_self]
lemma slope_value (N t : ℕ) [NeZero N] (hP : P ∈ degreeLT ℂ (w+1)) :
    slice w (slope N t).val P = (N:ℂ)^w * P.eval ((N:ℂ)⁻¹+t) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [slice_value hP (by simpa [slope] using hn)]
  simp [slope,add_div,mul_div_cancel_right₀ _ hn]
theorem slice_ext [NeZero N] (hP : P ∈ degreeLT ℂ (w+1)) (hQ : Q ∈ degreeLT ℂ (w+1))
    (h : ∀ A ∈ Gamma1 N, slice w A.val P = slice w A.val Q) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f:=fun i : ℕ => (N:ℂ)⁻¹+i)
  · intro a b e
    exact_mod_cast add_left_cancel e
  intro i
  have he := h _ (slope_mem N i)
  rw [slope_value _ _ hP,slope_value _ _ hQ] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast NeZero.ne N)) he
end GLPrime.Eich
end
end
-- Eich.Functional
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
theorem finite_separation {ι W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (L : ι → Module.Dual ℂ W) (g : Module.Dual ℂ W)
    (h : ∀ x : W, (∀ i, L i x = 0) → g x = 0) :
    ∃ s : Finset ι, ∃ c : ι → ℂ, ∀ x, ∑ i ∈ s, c i * L i x = g x := by
  let U := Submodule.span ℂ (Set.range L)
  have hu : g ∈ U := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := U),
      Submodule.mem_dualAnnihilator]
    intro x hx
    exact h x fun i => (Submodule.mem_dualCoannihilator x).mp hx (L i)
      (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
  refine ⟨c.support,c,fun x => ?_⟩
  rw [← hc]
  simp [Finsupp.sum, LinearMap.sum_apply]
end GLPrime.Eich
end
end
-- Eich.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
abbrev Pairs (N : ℕ) := Gamma1 N × Gamma1 N
def diff (w : ℕ) (i : Pairs N) : ℂ[X] →ₗ[ℂ] ℂ :=
  slice w (i.1.val.val * i.2.val.val) - slice w i.2.val.val
omit [NeZero N] in
lemma diff_eq (w : ℕ) (i : Pairs N) (P : ℂ[X]) :
    diff w i P = slice w i.2.val.val (polyActW w i.1.val.val P - P) := by
  rw [map_sub,slice_act]
  rfl
def value (w : ℕ) (C₀ : DM.SL → ℂ[X]) (i : Pairs N) : ℂ := slice w i.2.val.val (C₀ i.1.val)
def detector (w : ℕ) (C₀ : DM.SL → ℂ[X]) (i : Pairs N) :
    Module.Dual ℂ (ℂ × degreeLT ℂ (w+1)) where
  toFun x := x.1 * value w C₀ i + diff w i x.2.val
  map_add' x y := by simp [add_mul]; ring
  map_smul' x y := by simp; ring
structure Pairing (N w : ℕ) (C₀ : DM.SL → ℂ[X]) where
  s : Finset (Pairs N)
  c : Pairs N → ℂ
  norm : ∑ i ∈ s, c i * value w C₀ i = 1
  kill : ∀ P ∈ degreeLT ℂ (w+1), ∑ i ∈ s, c i * diff w i P = 0
lemma Periods.kernel (h : Periods S f C₀) (hN : 5 ≤ N) (hf : f.toCuspForm ≠ 0)
    (u : ℂ × degreeLT ℂ (w+1)) (hu : ∀ i : Pairs N, detector w C₀ i u = 0) : u.1 = 0 := by
  by_contra hc
  refine h.nontrivial hN hf (-u.1⁻¹ • u.2.val) ⟨Submodule.smul_mem _ _ u.2.property,?_⟩
  intro A hA
  apply slice_ext (N:=N) (h A).integral.degree
    (sub_mem (polyActW_mem _ _ _) (Submodule.smul_mem _ _ u.2.property))
  intro B hB
  let i : Pairs N := (⟨A,hA⟩,⟨B,hB⟩)
  have he : u.1 * value w C₀ i + diff w i u.2.val = 0 := hu i
  change value w C₀ i = slice w i.2.val.val (polyActW w i.1.val.val _ - _)
  rw [← diff_eq,map_smul,smul_eq_mul]
  field_simp
  linear_combination he
theorem Periods.pairing (h : Periods S f C₀) (hN : 5 ≤ N) (hf : f.toCuspForm ≠ 0) :
    Nonempty (Pairing N w C₀) := by
  obtain ⟨s,c,hc⟩ := finite_separation (detector (N:=N) w C₀)
    (LinearMap.fst ℂ ℂ _) (h.kernel hN hf)
  refine ⟨⟨s,c,?_,?_⟩⟩
  · simpa [detector] using hc (1,0)
  intro P hP
  simpa [detector] using hc (0,⟨P,hP⟩)
end GLPrime.Eich
end
end
-- Eich.Entry
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (rep Lifts mulLift corrected adjust BaseAt Covers indexPerm)
variable [Fact p.Prime] {J : ZMod p → ℤ} {t : Option (ZMod p)} {a : ℂ}
open GLPrime.ModularField (column_anti diamondConj)
variable {A₀ : Gamma1 M} {B₀ : Gamma0 M} {T₀ : Option (ZMod p) → Gamma1 M}
open GLPrime.ModularField (base_exists lift_exists covers_exists)
theorem Periods.entry (h : Periods S f C₀) (hN : 5 ≤ N) (hc : p.Coprime N)
    (hf : IsHeckeEigenformAtχ f p a) (i : Pairs N) :
    a * value w C₀ i ∈ S := by
  obtain ⟨B,hb⟩ := base_exists hc
  obtain ⟨J,hl⟩ := lift_exists hc
  obtain ⟨T,ht⟩ := covers_exists hl hb i.1
  have he := congrArg (slice w i.2.val.val) (h.hecke hN (dvd_refl N) hc hf hl hb ht)
  rw [map_sum,map_add,map_smul,smul_eq_mul,map_sub] at he
  rw [← sub_eq_iff_eq_add] at he
  unfold value
  rw [← he]
  have hq : DefinedOver S w (correction w (mulLift N J) (C₀ B.val)) :=
    (h _).integral.act _
  exact S.sub_mem (S.sum_mem fun t _ => ((h _).integral.act _).slice_mem _)
    (S.sub_mem ((hq.act _).slice_mem _) (hq.slice_mem _))
def Pairing.over (e : Pairing N w C₀) (S : Subring ℂ) := ∀ i ∈ e.s, e.c i ∈ S
theorem Pairing.eigen_mem (e : Pairing N w C₀) (he : e.over S) (h : Periods S f C₀)
    (hN : 5 ≤ N) (hc : p.Coprime N) (hf : IsHeckeEigenformAtχ f p a) : a ∈ S := by
  have ha : a = ∑ i ∈ e.s, e.c i * (a * value w C₀ i) := by
    conv => lhs; rw [← mul_one a,← e.norm,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [ha]
  exact S.sum_mem fun i hi => S.mul_mem (he i hi) (h.entry hN hc hf i)
end GLPrime.Eich
end
end
-- Eich.Generate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
lemma finite_ring {s : Set ℂ} (hs : s.Finite) :
    ∃ S : Subring ℂ, Algebra.FiniteType ℤ S ∧ s ⊆ S := by
  exact ⟨(Algebra.adjoin ℤ s).toSubring,Algebra.FiniteType.adjoin_of_finite (R:=ℤ) hs,
    Algebra.subset_adjoin⟩
lemma unit_subring (a : ℕ) (ha : a ≠ 0) (hs : (a:ℂ)⁻¹ ∈ S) : IsUnit (a:S) := by
  have he : (a:ℂ) ≠ 0 := by exact_mod_cast ha
  refine IsUnit.of_mul_eq_one (⟨_,hs⟩:S) ?_
  apply Subtype.ext
  simp [he]
lemma periods_top (f : NebentypusCuspForm N ((w:ℤ)+2) χ) (hN : 5 ≤ N) :
    ∃ C₀, Periods ⊤ f C₀ := by
  exact Includes.periods (fun x => ⟨Pfam₁_mem_degree w f x,fun _ => trivial⟩) hN
lemma Periods.restrict (h : Periods ⊤ f C₀) (hN : 5 ≤ N) (hs : Includes S f) :
    Periods S f C₀ := by
  obtain ⟨C',h'⟩ := hs.periods hN
  intro A
  have he : C₀ A = C' A := poly_ext fun z hz => add_left_cancel (((h A).eqn z hz).symm.trans ((h' A).eqn z hz))
  rw [he]
  exact h' A
end GLPrime.Eich
end
end
-- Eich.Cut
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
namespace DefinedOver
def cut (h : DefinedOver S w P) (U : Mat2) : S := ⟨slice w U P,h.slice_mem U⟩
lemma cut_val (h : DefinedOver S w P) (U : Mat2) : (h.cut U).val = slice w U P := rfl
lemma cut_sum (h : DefinedOver S w P) (U : Mat2) :
    h.cut U = ∑ i ∈ range (w+1), (⟨P.coeff i,h.coeff i⟩ : S) *
      (U 0 0 : S)^i * (U 1 0 : S)^(w-i) := by
  apply S.subtype_injective
  rw [map_sum]
  change slice w U P = _
  rw [slice_sum]
  refine sum_congr rfl (fun i _ => ?_)
  simp [GLPrime.Eich.mono,mul_assoc]
lemma cut_map (h : DefinedOver S w P) (φ : S →+* K) (U : Mat2) :
    φ (h.cut U) = ∑ i ∈ range (w+1), φ ⟨P.coeff i,h.coeff i⟩ *
      (U 0 0 : K)^i * (U 1 0 : K)^(w-i) := by
  rw [cut_sum,map_sum]
  simp only [map_mul,map_pow,map_intCast]
lemma cut_scale (h : DefinedOver S w P) (φ : S →+* K) (r : K)
    (hu : ∀ i, (U i 0 : K) = r * (T i 0 : K)) :
    φ (h.cut U) = r^w * φ (h.cut T) := by
  rw [cut_map,cut_map,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [hu 0,hu 1,mul_pow,mul_pow,show r^w = r^i*r^(w-i) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  ring
lemma cut_congr (h : DefinedOver S w P) (φ : S →+* K)
    (hu : ∀ i, (U i 0 : K) = (T i 0 : K)) :
    φ (h.cut U) = φ (h.cut T) := by
  simpa using h.cut_scale (U:=U) (T:=T) φ 1 (fun i => by rw [one_mul,hu i])
lemma cut_stable (h : DefinedOver S w P) (φ : S →+* K)
    (hm : (M:K) = 0) (hu : stable M U) : φ (h.cut U) = φ (h.cut 1) := by
  let g := ZMod.castHom (ringChar.dvd hm) K
  have h0 := congrArg g hu.1
  have h1 := congrArg g hu.2
  rw [map_intCast,map_one] at h0
  rw [map_intCast,map_zero] at h1
  apply cut_congr
  intro i
  fin_cases i <;> simp [Matrix.one_apply,h0,h1]
end DefinedOver
end GLPrime.Eich
end
end
-- GalChar.Tower
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New CongruenceSubgroup GLPrime.ModularField GLPrime.PlaceTheory
open scoped MatrixGroups
variable {M d p : ℕ} {k : Ω →+* ℂ} {g y : GQ}
variable {S : Type} [CommRing S]
open Additive (ofMul toMul)
open CubicTrace
variable {W : Type} [AddCommGroup W] [Module S W] {ρ : GQ →* Module.End S W}
  {δ : GQ →* S} {v : W} {H L : Subgroup GQ} {a : S}
variable {u : V M S} {c : GQ} {N ℓ r m : ℕ}
variable {a b : ℕ → S} {J : Ideal S} {P : ℕ}
lemma Packet.mono (hp : Packet M c N a b) (hn : N ≤ P) : Packet M c P a b := by
  obtain ⟨v,δ,hv,hδ,hd,he⟩ := hp
  exact ⟨v,δ,hv,hδ,hd,fun p h => he p (hn.trans h)⟩
variable [Algebra.FiniteType ℤ S] [IsDomain S] [J.IsMaximal]
end GLPrime.GalChar
end
end
-- Eich.Vector
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
open GLPrime.ModularField (column_anti diamondConj)
open GLPrime.GalChar (V ev ev_mul ev_ext ev_smul)
namespace Periods
variable (h : Periods S f C₀) (φ : S →+* K)
def reduced (h : Periods S f C₀) (φ : S →+* K) (A : DM.SL) (U : Mat2) :=
  φ ((h A).integral.cut U)
lemma reduced_law (ha : A ∈ Gamma1 N) (B : DM.SL) (U : Mat2) :
    h.reduced φ (A*B) U = h.reduced φ A (B.val * U) + h.reduced φ B U := by
  unfold reduced
  rw [← map_add]
  congr 1
  apply S.subtype_injective
  rw [map_add]
  change slice w U (C₀ (A*B)) = slice w (B.val*U) (C₀ A) + slice w U (C₀ B)
  rw [h.law ha,map_add,slice_act]
lemma reduced_stable (hm : (M:K) = 0) (hu : stable M U) (A : DM.SL) :
    h.reduced φ A U = h.reduced φ A 1 := (h A).integral.cut_stable φ hm hu
lemma reduced_mul (hm : (M:K) = 0) (hn : N ∣ M) (A B : Gamma1 M) :
    h.reduced φ (A*B : Gamma1 M).val 1 =
      h.reduced φ A.val 1 + h.reduced φ B.val 1 := by
  rw [Subgroup.coe_mul,h.reduced_law φ (column_anti hn A.property),mul_one]
  rw [h.reduced_stable φ hm (stable.of_mem B.property)]
def vec (h : Periods S f C₀) (φ : S →+* K) (hm : (M:K) = 0) (hn : N ∣ M) : V M K where
  toFun A := h.reduced φ A.toMul.val 1
  map_add' A B := h.reduced_mul φ hm hn A.toMul B.toMul
  map_zero' := by
    have he := h.reduced_mul φ hm hn 1 1
    rw [one_mul] at he
    exact (add_left_cancel (show h.reduced φ 1 1 + h.reduced φ 1 1 = h.reduced φ 1 1 + 0 by
      rw [add_zero]; exact he.symm))
end Periods
end GLPrime.Eich
end
end
-- Eich.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable [NeZero N]
open GLPrime.ModularField (column_anti diamondConj)
open GLPrime.GalChar (V ev ev_mul ev_ext ev_smul)
namespace Periods
variable (h : Periods S f C₀) (φ : S →+* K)
open GLPrime.ModularField (rep Lifts mulLift corrected adjust BaseAt Covers indexPerm)
variable {J : ZMod p → ℤ} {t : Option (ZMod p)}
variable {A₀ : Gamma1 M} {B₀ : Gamma0 M} {T₀ : Option (ZMod p) → Gamma1 M}
variable (hm : (M:K) = 0) (hn : N ∣ M) (hN : 5 ≤ N)
variable [Fact p.Prime] {a : S}
include hN hn in
lemma integral_hecke (hc : p.Coprime N)
    (hf : IsHeckeEigenformAtχ f p a.val) (hl : Lifts J) (hb : BaseAt p B₀)
    (ht : Covers J B₀ A₀ T₀) :
    ∑ t, (h (T₀ t).val).integral.cut (corrected J B₀.val (indexPerm p A₀.val t)) =
      a * (h A₀.val).integral.cut 1 +
      (((h B₀.val).integral.act (rep p J none)).cut A₀.val.val -
        ((h B₀.val).integral.act (rep p J none)).cut 1) := by
  have he := congrArg (slice w 1) (h.hecke hN hn hc hf hl hb ht)
  rw [map_sum,map_add,map_smul,smul_eq_mul,map_sub] at he
  unfold correction at he
  simp only [slice_act,mul_one] at he
  apply S.subtype_injective
  simp only [map_sum,map_add,map_mul,map_sub,Subring.subtype_apply,DefinedOver.cut_val,slice_act,
    mul_one]
  exact he
include hN in
lemma reduced_hecke (hc : p.Coprime N)
    (hf : IsHeckeEigenformAtχ f p a.val) (hl : Lifts J) (hb : BaseAt p B₀)
    (ht : Covers J B₀ A₀ T₀) :
    ∑ t, ev (h.vec φ hm hn) (T₀ t) = φ a * ev (h.vec φ hm hn) A₀ := by
  have he := congrArg φ (h.integral_hecke hn hN hc hf hl hb ht)
  rw [map_sum,map_add,map_mul,map_sub,
    DefinedOver.cut_stable _ φ hm (stable.of_mem A₀.property),sub_self,add_zero] at he
  refine Eq.trans (sum_congr rfl fun t _ => ?_) he
  exact ((h _).integral.cut_stable φ hm (hb.stable_rep J _)).symm
end Periods
end GLPrime.Eich
end
end
-- Eich.Diamond
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable [NeZero N]
open GLPrime.ModularField (column_anti diamondConj)
open GLPrime.GalChar (V ev ev_mul ev_ext ev_smul)
namespace Periods
variable (h : Periods S f C₀) (φ : S →+* K)
open GLPrime.ModularField (rep Lifts mulLift corrected adjust BaseAt Covers indexPerm)
variable {J : ZMod p → ℤ} {t : Option (ZMod p)}
variable {A₀ : Gamma1 M} {B₀ : Gamma0 M} {T₀ : Option (ZMod p) → Gamma1 M}
variable (hm : (M:K) = 0) (hn : N ∣ M) (hN : 5 ≤ N)
include hN hn in
lemma integral_diamond (hb : BaseAt p B₀) (A₀ : Gamma1 M) {b : S}
    (he : b.val = χ p) :
    (h (diamondConj B₀ A₀).val).integral.cut B₀.val.val =
      b * (h A₀.val).integral.cut 1 +
        ((h B₀.val).integral.cut A₀.val.val - (h B₀.val).integral.cut 1) := by
  have hd := congrArg (slice w 1) (h.diamond hN hn hb A₀)
  rw [map_add,map_smul,smul_eq_mul,map_sub] at hd
  simp only [slice_act,mul_one] at hd
  apply S.subtype_injective
  simp only [map_add,map_mul,map_sub,Subring.subtype_apply,DefinedOver.cut_val,he]
  exact hd
include hN in
lemma reduced_diamond (hb : BaseAt p B₀) {b : S} (he : b.val = χ p) :
    GalChar.diamond B₀ (h.vec φ hm hn) = ((φ b) * (p:K)^w) • h.vec φ hm hn := by
  apply ev_ext
  intro A₀
  let D := diamondConj B₀ A₀
  let J : ZMod p → ℤ := fun _ => 0
  have hd := congrArg φ (h.integral_diamond hn hN hb A₀ he)
  rw [map_add,map_mul,map_sub,
    DefinedOver.cut_stable _ φ hm (stable.of_mem A₀.property),sub_self,add_zero] at hd
  have hc : ∀ i, (corrected J B₀.val none i 0 : K) = (p:K) * (B₀.val.val i 0 : K) := by
    intro i
    simp [corrected,adjust,rep,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
  have hu := (h D.val).integral.cut_scale φ p hc
  rw [DefinedOver.cut_stable _ φ hm (hb.stable_rep _ _)] at hu
  rw [ev_smul]
  change φ ((h D.val).integral.cut 1) = _ * φ ((h A₀.val).integral.cut 1)
  rw [hu,hd]
  ring
end Periods
end GLPrime.Eich
end
end
-- Eich.Eigen
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable [NeZero N]
open GLPrime.ModularField (column_anti diamondConj)
open GLPrime.GalChar (V ev ev_mul ev_ext ev_smul)
namespace Periods
variable (h : Periods S f C₀) (φ : S →+* K)
open GLPrime.ModularField (rep Lifts mulLift corrected adjust BaseAt Covers indexPerm)
variable {J : ZMod p → ℤ} {t : Option (ZMod p)}
variable {A₀ : Gamma1 M} {B₀ : Gamma0 M} {T₀ : Option (ZMod p) → Gamma1 M}
variable (hm : (M:K) = 0) (hn : N ∣ M) (hN : 5 ≤ N)
open GLPrime.ModularField (base_exists lift_exists)
include hN in
theorem eigen [NeZero M] [Fact p.Prime] (hc : p.Coprime M)
    {a b : S} (ha : IsHeckeEigenformAtχ f p a.val) (hb : b.val = χ p) :
    GalChar.EigenAt p (h.vec φ hm hn) (φ a) ((φ b) * (p:K)^w) := by
  obtain ⟨B,hB⟩ := base_exists hc
  obtain ⟨J,hJ⟩ := lift_exists hc
  exact ⟨B,hB,h.reduced_diamond φ hm hn hN hB hb,J,hJ,
    fun _ _ ht => h.reduced_hecke φ hm hn hN (hc.of_dvd_right hn) ha hJ hB ht⟩
end Periods
end GLPrime.Eich
end
end
-- Eich.Center
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
lemma level_combine (hc : N.Coprime d) (ha : A ∈ Gamma1 N) (hd : reduce d A = 1) :
    A ∈ Gamma1 (N*d) := by
  have hb := stable.of_mem ha
  have hl : (A 0 0 : ZMod d) = 1 := by rw [← reduce_apply,hd]; rfl
  have hr : (A 1 0 : ZMod d) = 0 := by rw [← reduce_apply,hd]; rfl
  apply stable.mem
  constructor <;> apply (ZMod.chineseRemainder hc).injective <;>
    simp [Prod.ext_iff,hb.1,hb.2,hl,hr]
end GLPrime.Eich
end
end
-- Eich.Odd
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
variable {Z : DM.SL} {r : K}
namespace Periods
variable (h : Periods S f C₀) (φ : S →+* K)
lemma reduced_equivalent (hd : (d:K) = 0) (hc : N.Coprime d)
    (hv : ∀ X ∈ Gamma1 (N*d), r * h.reduced φ X 1 = 0)
    (ha : A ∈ Gamma1 N) (hb : B ∈ Gamma1 N) (he : reduce d A = reduce d B) :
    r * h.reduced φ A 1 = r * h.reduced φ B 1 := by
  have hx := level_combine (A:=B⁻¹*A) hc (mul_mem (inv_mem hb) ha) (by rw [map_mul,map_inv,he,inv_mul_cancel])
  have hm : ((N*d:ℕ):K) = 0 := by rw [Nat.cast_mul,hd,mul_zero]
  have ht := h.reduced_law φ hb (B⁻¹*A) 1
  rw [mul_inv_cancel_left,mul_one,h.reduced_stable φ hm (stable.of_mem hx)] at ht
  rw [ht,mul_add,hv _ hx,add_zero]
end Periods
end GLPrime.Eich
end
end
-- Eich.Twice
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
namespace Pairing
variable (e : Pairing N w C₀) (he : e.over S) (h : Periods S f C₀)
def weight (e : Pairing N w C₀) (he : e.over S) (i : Pairs N) : S :=
  if hi : i ∈ e.s then ⟨e.c i,he _ hi⟩ else 0
lemma weight_val (i : Pairs N) (hi : i ∈ e.s) : (e.weight he i).val = e.c i := by
  simp [weight,hi]
end Pairing
end GLPrime.Eich
end
end
-- Eich.Cyclotomy
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {d ℓ : ℕ}
open IsLocalRing
def cycl (N : ℕ) [NeZero N] : GQ →* (ZMod N)ˣ := cyclotomicCharMod Ω N
lemma cycl_quiet (N : ℕ) [NeZero N] : Quiet (cycl N) := by
  have ho : IsOpen ((cycl N).ker : Set GQ) :=
    (isOpen_ker_cyclotomicCharMod (Ω:=Ω) (Γ:=GQ) (K:=ℚ) (N:=N)).out
  exact ho.mem_nhds (show (1:GQ) ∈ (cycl N).ker from (cycl N).ker.one_mem)
lemma cycl_frob [NeZero N] [Fact p.Prime] (hg : Arithmetic p g) (hp : p.Coprime N) :
    (cycl N g).val = p := by
  obtain ⟨A,hpA,hf⟩ := hg
  have : CharP (ResidueField A) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),← map_natCast (residue A),
      residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
    simpa using hpA
  apply hf.cyclotomicCharMod_eq
  refine ((A.valuation_le_one_iff _).mpr (natCast_mem A N)).eq_or_lt.resolve_right ?_
  intro h
  have hv : residue A (N:A) = 0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    simpa using h
  rw [map_natCast,CharP.cast_eq_zero_iff _ p] at hv
  exact (Fact.out : p.Prime).not_dvd_one (by simpa [hp.gcd_eq_one] using Nat.dvd_gcd (dvd_refl p) hv)
lemma cycl_conj (N : ℕ) [NeZero N] (h : IsComplexConj c) : (cycl N c).val = -1 := by
  change (cyclotomicCharMod Ω N c).val = _
  rw [h.cyclotomicCharMod_eq_neg_one]
  rfl
lemma exists_conj : ∃ c : GQ, IsComplexConj c := by
  let w : NumberField.InfinitePlace ℚ := Classical.ofNonempty
  exact exists_isComplexConj GQ (NumberField.IsTotallyReal.isReal w)
end GLPrime.Eich
end
end
-- Eich.Det
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {d ℓ : ℕ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable [NeZero N] [NeZero d] (hχ : ∀ u, χ u ∈ S)
def integralChar (hχ : ∀ u, χ u ∈ S) : ZMod N →* S where
  toFun u := ⟨χ u,hχ u⟩
  map_one' := Subtype.ext (map_one χ)
  map_mul' u v := Subtype.ext (map_mul χ u v)
def factor (hχ : ∀ u, χ u ∈ S) (w p : ℕ) := integralChar hχ p * (p:S)^(w+1)
def detChar (hχ : ∀ u, χ u ∈ S) (w : ℕ) (φ : S →+* K) (hd : (d:K) = 0) : GQ →* K :=
  let t : ZMod d →+* K := ZMod.castHom (ringChar.dvd hd) K
  { toFun g := φ (integralChar hχ (cycl N g).val) * (t (cycl d g).val)^(w+1)
    map_one' := by simp
    map_mul' a b := by simp only [map_mul,Units.val_mul,mul_pow]; ring }
lemma det_apply (φ : S →+* K) (hd : (d:K) = 0) (g : GQ) :
    detChar hχ w φ hd g = φ (integralChar hχ (cycl N g).val) *
      (ZMod.castHom (ringChar.dvd hd) K (cycl d g).val)^(w+1) := rfl
lemma det_quiet (w : ℕ) (φ : S →+* K) (hd : (d:K) = 0) : Quiet (detChar hχ w φ hd) := by
  filter_upwards [cycl_quiet N,cycl_quiet d] with g h₁ h₂
  rw [det_apply,h₁,h₂,Units.val_one,Units.val_one,map_one,map_one,map_one,one_pow,one_mul]
lemma det_frob [Fact p.Prime] (φ : S →+* K) (hd : (d:K) = 0)
    (hg : Arithmetic p g) (hn : p.Coprime N) (hm : p.Coprime d) :
    detChar hχ w φ hd g = φ (factor hχ w p) := by
  rw [det_apply,cycl_frob hg hn,cycl_frob hg hm,map_natCast (ZMod.castHom _ _),factor,map_mul,map_pow,map_natCast φ]
lemma det_conj (φ : S →+* K) (hd : (d:K) = 0) (hc : IsComplexConj c)
    (hf : f.toCuspForm ≠ 0) :
    detChar hχ w φ hd c = -1 := by
  have he : integralChar hχ (-1) = (-1:S)^w := by
    apply S.subtype_injective
    rw [map_pow,map_neg S.subtype,map_one]
    exact character_neg_one_eq_centralScalar w f hf
  rw [det_apply,cycl_conj N hc,cycl_conj d hc,he,map_pow,map_neg,map_one,map_neg,map_one,
    pow_succ,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
end GLPrime.Eich
end
end
-- Coeff.Radical
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open IntermediateField
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K] {u v : K}
lemma square_factor (hp : p.Prime) (h : IsSquare (p*q)) : p ∣ q := by
  obtain ⟨r,hr⟩ := h
  have hd := hp.dvd_of_dvd_pow (n:=2) (m:=r) (by rw [sq,← hr];exact dvd_mul_right _ _)
  have ht : p*p ∣ p*q := hr.symm ▸ mul_dvd_mul hd hd
  exact Nat.dvd_of_mul_dvd_mul_left hp.pos ht
lemma prime_not_square (hp : p.Prime) : ¬ IsSquare (p:ℚ) := fun h =>
  hp.not_dvd_one (square_factor hp (by rw [mul_one]; exact Rat.isSquare_natCast_iff.mp h))
lemma coordinates (hu : u^2 = (p:K)) (hv : v ∈ ℚ⟮u⟯) :
    ∃ a b : ℚ, v = (a:K) + b*u := by
  have ha := Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) u
  change v ∈ (ℚ⟮u⟯).toSubalgebra at hv
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic ha] at hv
  induction hv using Algebra.adjoin_induction with
  | mem x h => exact ⟨0,1,by simp [Set.mem_singleton_iff.mp h]⟩
  | algebraMap a => exact ⟨a,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    refine ⟨a*c+b*d*p,a*d+b*c,?_⟩
    push_cast
    rw [← hu]
    ring
lemma same_radical (hp : p.Prime) (hq : q.Prime) (hu : u^2 = (p:K)) (hv : v^2 = (q:K))
    (he : ℚ⟮v⟯ = ℚ⟮u⟯) : p = q := by
  obtain ⟨a,b,rfl⟩ := coordinates hu (he.le (mem_adjoin_simple_self ℚ v))
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [Rat.cast_zero,zero_mul,add_zero] at hv
    exact prime_not_square hq ((isSquare_iff_exists_sq _).mpr
      ⟨a,by exact_mod_cast hv.symm⟩)
  have ha : a = 0 := by
    by_contra ha
    have ht : (((q - a^2 - b^2*p)/(2*a*b) : ℚ) : K) = u := by
      push_cast
      rw [div_eq_iff (by exact mul_ne_zero (mul_ne_zero (by norm_num)
        (Rat.cast_ne_zero.mpr ha)) (Rat.cast_ne_zero.mpr hb))]
      rw [← hv,← hu]
      ring
    apply prime_not_square hp
    refine (isSquare_iff_exists_sq _).mpr ⟨(q-a^2-b^2*p)/(2*a*b),?_⟩
    have he' := (congrArg (·^2) ht).trans hu
    exact_mod_cast he'.symm
  subst a
  rw [Rat.cast_zero,zero_add,mul_pow,hu] at hv
  have he' : b^2*(p:ℚ) = q := by exact_mod_cast hv
  have hs : IsSquare (p*q) := Rat.isSquare_natCast_iff.mp (by
    rw [isSquare_iff_exists_sq]
    exact ⟨b*p,by push_cast; rw [← he']; ring⟩)
  exact ((Nat.dvd_prime hq).mp (square_factor hp hs)).resolve_left hp.ne_one
end GLPrime.Eisen.Coeff
end
end
-- Coeff.Specialize
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open IntermediateField
variable {K : Type*} [Field K] [Algebra ℚ K] [Module.Finite ℚ K] {u v : K}
def rootPrimes (K : Type*) [Field K] := {p : ℕ | p.Prime ∧ ∃ u : K, u^2 = (p:K)}
theorem finite_roots (K : Type*) [Field K] [Algebra ℚ K] [Module.Finite ℚ K] :
    (rootPrimes K).Finite := by
  have hc : CharZero K := ⟨fun m n he => by
    have ht : (m:ℚ) = n := (algebraMap ℚ K).injective (by simpa using he)
    exact_mod_cast ht⟩
  let _ : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ K (Field.exists_primitive_element ℚ K)
  let f : rootPrimes K → IntermediateField ℚ K := fun x =>
    ℚ⟮x.property.2.choose⟯
  apply Set.finite_coe_iff.mp
  exact Finite.of_injective f fun x y he =>
    Subtype.ext (same_radical x.property.1 y.property.1
      x.property.2.choose_spec y.property.2.choose_spec he.symm)
lemma finite_bag (ha : A.FG) :
    {p : ℕ | p.Prime ∧ ∃ z : ℂ, z ∈ A ∧ z^2 = (p:ℂ)}.Finite := by
  have hft := A.fg_iff_finiteType.mp ha
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field I
  have hfin := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ I)
  have hs := finite_roots (A ⧸ I)
  apply hs.subset
  rintro p ⟨hp,z,hz,he⟩
  refine ⟨hp,Ideal.Quotient.mk I ⟨z,hz⟩,?_⟩
  have hh : (⟨z,hz⟩ : A)^2 = (p:A) := Subtype.ext (by simpa using he)
  rw [← map_pow,hh,map_natCast]
end GLPrime.Eisen.Coeff
end
end
-- Coeff.Symmetric
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {l : ℤ} {f g : ℍ → ℂ} {ι : Type*}
open GLPrime.Registry (Scalar slash_val slash_of limit_bdd)
open DM (label Label lift)
variable {S T : Finset (ℍ → ℂ)} {M L : DM.SL}
def element (S : Finset (ℍ → ℂ)) (j : ℕ) : ℍ → ℂ :=
  ∑ t ∈ S.powersetCard j, ∏ u ∈ t, u
lemma element_val (S : Finset (ℍ → ℂ)) (j : ℕ) (τ : ℍ) :
    element S j τ = ∑ t ∈ S.powersetCard j, ∏ u ∈ t, u τ := by
  simp only [element,Finset.sum_apply,Finset.prod_apply]
lemma element_map (S : Finset (ℍ → ℂ)) (l : ℤ) (M : DM.SL) (j : ℕ) (τ : ℍ) :
    element (S.map (rightBy l M)) j τ =
      ∑ t ∈ S.powersetCard j, ∏ u ∈ t, (u ∣[l] M) τ := by
  rw [element_val,powersetCard_map,sum_map]
  refine sum_congr rfl fun t _ => ?_
  exact prod_map t (rightBy l M) (fun u => u τ)
lemma element_slash (S : Finset (ℍ → ℂ)) (l : ℤ) (M : DM.SL) (j : ℕ) :
    element S j ∣[l*j] M = element (S.map (rightBy l M)) j := by
  apply slash_of
  intro τ
  rw [element_val,element_map,Registry.top_mul,zpow_natCast,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have he : t.card = j := (mem_powersetCard.mp ht).2
  calc
    _ = ∏ u ∈ t, Registry.top l M τ * (u ∣[l] M) τ :=
      prod_congr rfl fun u _ => slash_val rfl τ
    _ = _ := by rw [prod_mul_distrib,prod_const,he]
lemma element_expansion [NeZero N] (h : ∀ g ∈ S, Clean N g) (j : ℕ) :
    Clean N (element S j) ∧ qExpansion N (element S j) = (S.val.map (qExpansion N)).esymm j := by
  have ht (t) (ha : t ∈ S.powersetCard j) :=
    clean_prod t id fun u hu => h u ((mem_powersetCard.mp ha).1 hu)
  obtain ⟨hc,he⟩ := clean_sum (S.powersetCard j) (fun t => ∏ u ∈ t, u) (fun t ha => (ht t ha).1)
  refine ⟨hc,?_⟩
  rw [element,he,esymm_map_val]
  exact sum_congr rfl fun t ha => (ht t ha).2
lemma collected_full [NeZero N] (hc : Clean N f) (hs : ∀ M : DM.SL, f ∣[l] M = f) :
    qExpansion N f ∈ collected := by
  have hs' : Scalar 1 l f := by
    refine ⟨hc.2.1,fun M _ => hs M,fun M => ?_⟩
    rw [hs M]
    exact limit_bdd hc.2.2.choose_spec
  have h (Γ : Subgroup (GL (Fin 2) ℝ)) (he : Γ = 𝒮ℒ) (F : ModularForm Γ l) :
      qExpansion N F ∈ collected := by
    subst Γ
    exact full_width F
  exact h _ Gamma_one_coe_eq_SL hs'.pack
end GLPrime.Eisen.Coeff
end
end
-- Coeff.Collect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {l : ℤ} {f g : ℍ → ℂ} {ι : Type*}
open GLPrime.Registry (Scalar slash_val slash_of limit_bdd)
open DM (label Label lift)
variable {S T : Finset (ℍ → ℂ)} {M L : DM.SL}
theorem scalar_collected [NeZero N] (hf : Scalar N l f) : qExpansion N f ∈ collected := by
  let S := translates N l f
  have hf' : f ∈ S := (translates_iff hf).mpr ⟨1,SlashAction.slash_one _ _⟩
  have hinj : Set.InjOn (qExpansion N) S := fun _ h _ g =>
    expansion_injective (on_orbit hf h) (on_orbit hf g)
  apply split_collected (S.image (qExpansion N)) _ (mem_image_of_mem _ hf')
  rw [image_val_of_injOn hinj]
  intro j
  obtain ⟨hc,he⟩ := element_expansion (S:=S)
    (fun _ hg => clean (on_orbit hf hg)) j
  rw [← he]
  exact collected_full (l:=l*j) hc (fun M => by
    rw [element_slash,show S.map (rightBy l M) = S from permutes hf M])
open OGP (Form waveFun)
variable {ξ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
lemma scalar (hf : Form N k ξ a) : Scalar N k (waveFun a) where
  hol := hf.wave.holo
  law := by
    intro M h
    have he : M ∈ Gamma N := Gamma_mem'.mpr (congrArg Subtype.val h)
    obtain ⟨_,_,h₁,h₂⟩ := Gamma_mem.mp he
    rw [hf.slash_char M (Gamma0_mem.mpr h₁),h₂,map_one,one_smul]
  bdd M := (hf.vanishes M).isBoundedAtImInfty
theorem form_collected (hf : Form N k ξ a) :
    ∃ A : (Subalgebra ℚ ℂ), A.FG ∧ ∀ n, a n ∈ A := by
  let _ : NeZero N := ⟨hf.level.ne'⟩
  have hs : SeriesAt (waveFun a) (PowerSeries.mk a) 1 := by
    intro τ
    simpa only [PowerSeries.coeff_mk,Nat.cast_one] using hf.wave.fourier τ
  have hc := scalar_collected (scalar hf)
  obtain ⟨A,hA,ha⟩ := collected_iff.mp ((by_series (clean (scalar hf)).1 hs).mp hc)
  exact ⟨A,hA,fun n => by simpa only [PowerSeries.coeff_mk] using over_iff.mp ha n⟩
end GLPrime.Eisen.Coeff
end
end
-- Coeff.Even
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open OGP (Form wt)
variable {ξ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
lemma divide_bag (A : (Subalgebra ℚ ℂ)) (h : z ∈ A) (d : ℕ) : z / d ∈ A := by
  have hh := A.algebraMap_mem (d:ℚ)⁻¹
  rw [div_eq_mul_inv]
  exact A.mul_mem h (by simpa using hh)
end GLPrime.Eisen.Coeff
end
end
-- Eich.Form
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {d ℓ : ℕ}
variable {H L : Subgroup GQ} {P₀ : ℕ} {a : ℕ → ℂ}
open OGP (Form wt)
lemma raise_all (hf : Form N k χ a) (l : k = w+2) :
    ∃ (ψ : DirichletCharacter ℂ (5*N))
      (f : NebentypusCuspForm (5*N) ((w:ℤ)+2) ψ), f.toCuspForm ≠ 0 ∧
        ∀ p : ℕ, 5*N < p → p.Prime → IsHeckeEigenformAtχ f p (a p) ∧ ψ p = χ p := by
  have := hf.level
  have : NeZero (5*N) := ⟨by omega⟩
  have m : N ∣ 5*N := dvd_mul_left _ _
  have u : (w:ℤ)+2 = (k:ℤ) := by omega
  rw [u]
  refine ⟨DirichletCharacter.changeLevel m χ,restrictNebentypusCuspForm m hf.neb,?_,?_⟩
  · apply OGP.Form.nonzero
    rw [coeffχ_restrictNebentypusCuspForm,hf.coeff,hf.one]
  intro p hs hp
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hs)
  refine ⟨isHeckeEigenformAtχ_restrict m hf.neb p (a p) hc (hf.eigen hp),?_⟩
  have he := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ m
    (Nat.isCoprime_iff_coprime.mpr hc)
  exact_mod_cast he
end GLPrime.Eich
end
end
-- QuarticField.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable [Fact p.Prime]
open OGP (Form wt)
variable {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {P : ℕ}
  {B : Type} [CommRing B] {t : ℂ}
lemma weight_square (hf : Form N k χ a) (hd : p.Coprime N) :
    a p ^ 2 = (wt k a p : ℂ) * (χ p * (p:ℂ)^(k-1)) := by
  have he : (wt k a p : ℂ) * (p:ℂ)^(k-1) = a p * conj (a p) := by
    rw [OGP.wt_eq hf.weight,Complex.mul_conj,← Complex.sq_norm]
    push_cast
    exact div_mul_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast NeZero.ne p))
  rw [mul_left_comm,he]
  linear_combination a p * OGP.Model.self_dual hf Fact.out hd
end GLPrime.QuarticField
end
end
-- QuarticField.Evaluation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open PowerSeries
variable {F G : PowerSeries ℂ} {z w v : ℂ}
def Value (F : PowerSeries ℂ) (z w : ℂ) :=
  HasSum (fun n => coeff n F * z^n) w
namespace Value
lemma mul (hf : Value F z w) (hg : Value G z v) : Value (F*G) z (w*v) := by
  unfold Value at *
  have hs := summable_sum_mul_antidiagonal_of_summable_norm' hf.summable.norm hf.summable
    hg.summable.norm hg.summable
  rw [← hf.tsum_eq,← hg.tsum_eq,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    hf.summable.norm hg.summable.norm]
  refine hs.hasSum.congr_fun fun n => ?_
  rw [PowerSeries.coeff_mul,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← mem_antidiagonal.mp hi,pow_add]
  ring
lemma sub (hf : Value F z w) (hg : Value G z v) : Value (F-G) z (w-v) := by
  unfold Value at *
  apply (hf.sub hg).congr_fun
  intro n
  rw [map_sub,sub_mul]
lemma X_pow (z : ℂ) (n : ℕ) : Value (X^n) z (z^n) := by
  apply (hasSum_ite_eq' n (z^n)).congr_fun
  intro i
  by_cases he : i = n
  · simp [he,coeff_X_pow]
  simp [he,Ne.symm he,coeff_X_pow]
lemma one (z : ℂ) : Value 1 z 1 := by simpa using X_pow z 0
lemma product {ι : Type} {f : ι → PowerSeries ℂ} {g : ι → ℂ} (s : Finset ι)
    (h : ∀ i, Value (f i) z (g i)) : Value (∏ i ∈ s, f i) z (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one z
  | @insert i s hi ih => rw [prod_insert hi,prod_insert hi]; exact (h i).mul ih
end Value
end GLPrime.QuarticField
end
end
-- QuarticField.Current
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable [Fact p.Prime]
open OGP (Form wt)
variable {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {P : ℕ}
  {B : Type} [CommRing B] {t : ℂ}
open GLPrime.Eisen.RealTwist GLPrime.Eisen.Rankin
open PowerSeries
variable {q : ℕ} {s : ℂ} {σ : ℝ} {f : ArithmeticFunction ℂ}
omit [Fact p.Prime] in
lemma tower_power (p m : ℕ) (s : ℂ) :
    (↑(p^m:ℕ):ℂ)^s = ((p:ℂ)^s)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ p,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,ih,pow_succ]
def current (f : ArithmeticFunction ℂ) (p : ℕ) (s : ℂ) :=
  ∑' j : ℕ, LSeries.term f s (p^j)
lemma current_value (hf : LSeriesSummable f s) :
    Value (atPrime p f) ((p:ℂ)^(-s)) (current f p s) := by
  have hi : Function.Injective (fun j : ℕ => p^j) :=
    Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  apply (hf.comp_injective hi).hasSum.congr_fun
  intro j
  rw [Function.comp_apply,LSeries.term_of_ne_zero (pow_ne_zero _ (NeZero.ne p)),
    div_eq_mul_inv,← Complex.cpow_neg,tower_power,atPrime,coeff_mk]
lemma eval_den (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (z : ℂ) :
    Value (localDen K p (X:PowerSeries ℂ)) z (localDen K p z) :=
  Value.product _ (fun u => (Value.one z).sub (Value.X_pow z u.degree))
omit [Fact p.Prime] in
lemma hasProd_current (hm : f.IsMultiplicative) (hf : LSeriesSummable f s) :
    HasProd (fun p : Nat.Primes => current f p.val s) (LSeries f s) := by
  have h₁ : LSeries.term f s 1 = 1 := by simp [hm.map_one]
  have he {m n : ℕ} (h : m.Coprime n) :
      LSeries.term f s (m*n) = LSeries.term f s m * LSeries.term f s n := by
    simp only [LSeries.term_def₀ (show f 0 = 0 from ArithmeticFunction.map_zero),hm.map_mul_of_coprime h,
      Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
    ring
  exact EulerProduct.eulerProduct_hasProd h₁ he hf.norm (LSeries.term_zero _ _)
end GLPrime.QuarticField
end
end
-- QuarticField.Partition
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
local instance nat_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
def project (K : Type) [Field K] (t : Σ p : Nat.Primes, Point K p.val) : FinPlace K := t.2.v
lemma project_inj (K : Type) [Field K] [NumberField K] : Function.Injective (project K) := by
  rintro ⟨p,⟨v,hv⟩⟩ ⟨q,⟨w,hw⟩⟩ (h : v = w)
  subst w
  have he : p = q := Subtype.ext (Nat.dvd_antisymm
    ((v.natCast_mem_iff_dvd hv).mp hw) ((v.natCast_mem_iff_dvd hw).mp hv))
  subst p
  rfl
lemma project_onto (K : Type) [Field K] [NumberField K] : Function.Surjective (project K) := by
  intro v
  have : v.asIdeal.IsMaximal := v.isMaximal
  let p := ringChar (𝓞 K ⧸ v.asIdeal)
  have hp : p.Prime := CharP.prime_ringChar _
  have hm : (p:𝓞 K) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast,ringChar.spec]
  exact ⟨⟨⟨p,hp⟩,v,hm⟩,rfl⟩
def partition (K : Type) [Field K] [NumberField K] :
    (Σ p : Nat.Primes, Point K p.val) ≃ FinPlace K :=
  Equiv.ofBijective _ ⟨project_inj K,project_onto K⟩
lemma partition_norm (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (u : Point K p.val) : (partition K ⟨p,u⟩).q = p.val ^ u.degree := u.norm
end GLPrime.QuarticField
end
end
-- QuarticField.Zeta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
local instance natFactZeta (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {σ : ℝ} {s : ℂ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {q : ℕ}
open OGP (Form wt)
def zetaReal (K : Type) [Field K] [NumberField K] (σ : ℝ) :=
  eulerProd (fun _ : FinPlace K => 1) σ
def den (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (s : ℂ) :=
  localDen K p.val ((p.val:ℂ)^(-s))
lemma zeta_product (K : Type) [Field K] [NumberField K] (hs : 1 < σ) :
    HasProd (fun p : Nat.Primes => (den K p σ)⁻¹) (zetaReal K σ) := by
  have he := hasProd_eulerProd (a:=fun _ : FinPlace K => 1) (by simp) hs
  refine HasProd.sigma ((partition K).hasProd_iff.mpr he) (fun p => ?_)
  convert hasProd_fintype (fun u : Point K p.val =>
    (1 - (1:ℂ) * ((partition K ⟨p,u⟩).q:ℂ)^(-(σ:ℂ)))⁻¹) using 1
  · rfl
  simp only [partition_norm,tower_power,one_mul,prod_inv_distrib,den,localDen]
lemma zeta_series (K : Type) [Field K] [NumberField K] (hs : 1 < σ) :
    HasSum (fun I : Ideal (𝓞 K) => (I.absNorm:ℂ)^(-(σ:ℂ))) (zetaReal K σ) := by
  simpa only [MonoidHom.one_apply,one_mul,zetaReal] using
    hasSum_eulerProd (1 : Ideal (𝓞 K) →* ℂ) (by simp) hs
lemma den_ne (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (hs : 1 < σ) :
    den K p σ ≠ 0 := by
  unfold den localDen
  apply prod_ne_zero_iff.mpr
  intro u _
  rw [← tower_power,← u.norm]
  refine sub_ne_zero.mpr (Ne.symm ?_)
  apply ne_of_apply_ne norm
  rw [norm_one,Complex.norm_natCast_cpow_of_pos u.v.q_pos,Complex.neg_re,Complex.ofReal_re]
  exact (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast u.v.one_lt_q) (by linarith)).ne
end GLPrime.QuarticField
end
end
-- Quartet.Reassemble
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
open GLPrime.QuarticField Complex
omit [IsTotallyComplex K]
lemma nonzero_ideal_sum (K : Type) [Field K] [NumberField K] (hs : 1 < s) :
    HasSum (fun i : (Ideal (𝓞 K))⁰ => (i.val.absNorm:ℂ)^(-(s:ℂ))) (zetaReal K s) := by
  have hu : Function.support (fun I : Ideal (𝓞 K) => (I.absNorm:ℂ)^(-(s:ℂ))) ⊆
      (nonZeroDivisors (Ideal (𝓞 K)) : Set (Ideal (𝓞 K))) := by
    intro I hI
    apply mem_nonZeroDivisors_of_ne_zero
    rintro rfl
    change (Ideal.absNorm (0 : Ideal (𝓞 K)) : ℂ) ^ (-(s:ℂ)) ≠ 0 at hI
    have hn : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    exact hI (by rw [map_zero,Nat.cast_zero,zero_cpow (neg_ne_zero.mpr hn)])
  exact (hasSum_subtype_iff_of_support_subset hu).mpr (zeta_series K hs)
lemma class_sum (hs : 1 < s) (f : ClassGroup (𝓞 K) → ℂ)
    (h : ∀ C, HasSum (fun i : ClassFiber C => (i.val.val.absNorm:ℂ)^(-(s:ℂ))) (f C)) :
    ∑ C, f C = zetaReal K s := by
  have h₀ := nonzero_ideal_sum K hs
  have hh := (Equiv.sigmaFiberEquiv (ClassGroup.mk0 (R:=𝓞 K))).hasSum_iff.mpr h₀
  exact (hasSum_fintype f).unique (HasSum.sigma hh h)
end GLPrime.Four
end
end
-- Quartet.Complete
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
open GLPrime.QuarticField
def PositiveSeries (D : ℝ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (w : ι → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < w i) ∧
    ∀ s : ℝ, 1 < s → HasSum (fun i => (c:ℂ) * (w i : ℂ)^(-(s:ℂ))) (D s)
end GLPrime.Four
end
end
-- DirichletRay.Positive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
open GLPrime.Four
variable {c : ℝ}
lemma finite_bases (hc : 0 < c) (hw : ∀ i, 0 < w i)
    (h : Summable (fun i => (c:ℂ) * (w i : ℂ)^(-(2:ℂ)))) :
    Bases w := by
  refine ⟨hw,fun x => ?_⟩
  let y := |x|+1
  have hy : 0 < y := by unfold y; positivity
  have he : 0 < c * (y^2)⁻¹ := by positivity
  have hf : {i | ¬ ‖(c:ℂ) * (w i : ℂ)^(-(2:ℂ))‖ < c * (y^2)⁻¹}.Finite :=
    h.norm.tendsto_cofinite_zero.eventually (gt_mem_nhds he)
  refine hf.subset fun i hi => not_lt.mpr ?_
  have hi' : w i ≤ y := le_trans hi ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,cpow_neg,cpow_ofNat,norm_inv,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw _)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos (hw i))
    (pow_le_pow_left₀ (hw i).le hi' 2)) hc.le
lemma positive_expansion (h : PositiveSeries F) : Expansion F := by
  obtain ⟨ι,_,w,c,hc,hw,h⟩ := h
  have ht := (h 2 (by norm_num)).summable
  rw [ofReal_ofNat] at ht
  exact ⟨ι,fun _ => c,w,finite_bases hc hw ht,h⟩
open NumberField GLPrime.QuarticField
end GLPrime.DirichletRay
end
end
-- QuarticField.Missing
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable {σ : ℝ} {s : ℂ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {q : ℕ}
open OGP (Form wt)
open GLPrime.Eisen.RealTwist GLPrime.Eisen.Rankin
open PowerSeries
def bad (q : ℕ) : Finset Nat.Primes := q.primeFactors.subtype Nat.Prime
lemma bad_iff [NeZero q] (p : Nat.Primes) : p ∈ bad q ↔ p.val ∣ q := by
  change (⟨p.val,p.property⟩ : Subtype Nat.Prime) ∈ q.primeFactors.subtype Nat.Prime ↔ _
  rw [Finset.mem_subtype,Nat.mem_primeFactors]
  simp [p.property,NeZero.ne q]
def omitPrimes (K : Type) [Field K] [NumberField K] (q : ℕ) (s : ℂ) :=
  ∏ p ∈ bad q, den K p s
lemma omit_product (K : Type) [Field K] [NumberField K] (q : ℕ) (s : ℂ) :
    HasProd (fun p => if p ∈ bad q then den K p s else 1) (omitPrimes K q s) := by
  convert hasProd_prod_of_ne_finset_one (s:=bad q) (f:=fun p => if p ∈ bad q then den K p s else 1)
    (fun p hp => ite_eq_right hp) using 1
  exact prod_congr rfl (fun _ hp => (ite_eq_left hp).symm)
  infer_instance
lemma erased_product (K : Type) [Field K] [NumberField K] (q : ℕ) (hs : 1 < σ) :
    HasProd (fun p => if p ∈ bad q then 1 else (den K p σ)⁻¹)
      (omitPrimes K q σ * zetaReal K σ) := by
  refine ((omit_product K q σ).mul (zeta_product K hs)).congr_fun (fun p => ?_)
  split <;> simp [*,den_ne _ _ hs]
end GLPrime.QuarticField
end
end
-- Compare.Missing
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
open GLPrime.QuarticField NumberField
open GLPrime.Eisen GLPrime.Eisen.Rankin
open GLPrime.Eisen.General (regularizer archD)
variable {K : Type} [Field K] [NumberField K]
lemma omit_diff (K : Type) [Field K] [NumberField K] (q : ℕ) :
    Differentiable ℂ (omitPrimes K q) := by
  unfold omitPrimes
  refine Differentiable.fun_finsetProd fun p _ => ?_
  unfold den localDen
  refine Differentiable.fun_finsetProd fun u _ => ?_
  have hn : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  exact (differentiable_const _).sub
    ((differentiable_id.neg.const_cpow (.inl hn)).pow _)
lemma omit_left (K : Type) [Field K] [NumberField K] (q : ℕ) :
    Expansion fun x => omitPrimes K q (1-x) := by
  unfold omitPrimes
  refine Expansion.prod _ (fun p _ => ?_)
  unfold den localDen
  refine Expansion.prod _ (fun u _ => (Expansion.const 1).sub ?_)
  exact (nat_power p.property.pos (f:=fun x => -(1-(x:ℂ))) 1 (-1)
    (fun x => by simp;ring)).pow _
lemma omit_two (K : Type) [Field K] [NumberField K] (q : ℕ) :
    omitPrimes K q 2 ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro p _
  simpa only [ofReal_ofNat] using den_ne K p (by norm_num : (1:ℝ)<2)
lemma zeta_two (K : Type) [Field K] [NumberField K] : zetaReal K 2 ≠ 0 := by
  have hu := (zeta_series K (by norm_num : (1:ℝ)<2)).map reCLM reCLM.continuous
  have h : HasSum (fun I : Ideal (𝓞 K) => ((I.absNorm:ℝ)^2)⁻¹) (zetaReal K 2).re := by
    refine hu.congr_fun fun I => ?_
    rw [Function.comp_apply,reCLM_apply,ofReal_ofNat,cpow_neg,cpow_ofNat,
      ← ofReal_natCast,← ofReal_pow,← ofReal_inv,ofReal_re]
  have he := h.summable.le_tsum (1:Ideal (𝓞 K)) (fun _ _ => by positivity)
  rw [h.tsum_eq] at he
  intro hz
  norm_num [hz] at he
end GLPrime.RankComparison
end
end
-- SplitRep.Law
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Pseudo
open GLPrime.CubicTrace
open scoped Matrix
variable {G K : Type*} [Group G] [Field K] [CharZero K]
  {t : G → K} {d : G →* K} {c x y z : G}
structure OddLaw (t : G → K) (d : G →* K) (c : G) : Prop extends Law t d where
  invol : c^2 = 1
  sign : d c = -1
namespace OddLaw
variable (l : OddLaw t d c)
def up (c : G) (t : G → K) (x : G) : K := (t x + t (c*x))/2
def down (c : G) (t : G → K) (x : G) : K := (t x - t (c*x))/2
def link (c : G) (t : G → K) (x y : G) : K :=
  up c t (x*y) - up c t x * up c t y
include l
lemma inv_c : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by rw [← sq,l.invol])
lemma zero : t c = 0 := by
  have h := l.toLaw.flip c
  rw [l.inv_c,l.sign] at h
  linear_combination h / 2
lemma up_one : up c t 1 = 1 := by rw [up,mul_one,l.zero,l.one];norm_num
lemma down_one : down c t 1 = 1 := by rw [down,mul_one,l.zero,l.one];norm_num
lemma inverse (x : G) : down c t x = d x * up c t x⁻¹ := by
  have h := l.toLaw.flip (c*x)
  rw [map_mul,l.sign,mul_inv_rev,l.inv_c,l.central x⁻¹ c] at h
  rw [down,up]
  linear_combination (l.toLaw.flip x) / 2 - h / 2
lemma product_c (x y : G) :
    t x * t (c*y) = t (x*c*y) - d y * t (c*x*y⁻¹) := by
  rw [l.product,map_mul,l.sign,mul_inv_rev,l.inv_c,← mul_assoc,← mul_assoc x y⁻¹,l.central _ c]
  simp only [mul_assoc]
  ring
lemma plus (x y : G) :
    t (x*y) + t (c*x*y) + t (x*c*y) + t (c*x*c*y) =
      (t x + t (c*x)) * (t y + t (c*y)) := by
  have h := l.product_c (c*x) y
  rw [← mul_assoc c c,← sq,l.invol,one_mul] at h
  linear_combination - l.product x y - l.product (c*x) y - l.product_c x y - h
lemma minus (x y : G) :
    t (x*y) - t (c*x*y) - t (x*c*y) + t (c*x*c*y) =
      (t x - t (c*x)) * (t y - t (c*y)) := by
  have h := l.product_c (c*x) y
  rw [← mul_assoc c c,← sq,l.invol,one_mul] at h
  linear_combination - l.product x y + l.product (c*x) y + l.product_c x y - h
end OddLaw
end GLPrime.Pseudo
end
end
-- SplitRep.Three
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Pseudo
variable {G K : Type*} [Group G] [Field K] [CharZero K]
  {t : G → K} {d : G →* K} {c x y z : G}
open scoped Matrix
open GLPrime.CubicTrace
namespace OddLaw
variable (l : OddLaw t d c)
include l
lemma insert_plus (x y : G) :
    up c t (x*y) + up c t (x*c*y) = 2*up c t x*up c t y := by
  have h := l.plus x y
  simp only [up,← mul_assoc]
  linear_combination h/2
lemma insert_minus (x y z : G) :
    up c t (x*y*z) - up c t (x*c*y*z) - up c t (x*y*c*z) + up c t (x*c*y*c*z) =
      (up c t (x*z) - up c t (x*c*z)) * (t y - t (c*y)) := by
  have m (w : G) : t (w*y*z)-t (w*c*y*z)-t (w*y*c*z)+t (w*c*y*c*z) =
      (t (w*z)-t (w*c*z))*(t y-t (c*y)) := by
    have h := l.minus (z*w) y
    simp only [← mul_assoc] at h
    rw [l.central (w*y) z,l.central (w*c*y) z,
      mul_assoc (w*y) c z,l.central (w*y) (c*z),
      mul_assoc (w*c*y) c z,l.central (w*c*y) (c*z),
      l.central w z,mul_assoc w c z,l.central w (c*z)]
    simp only [← mul_assoc]
    linear_combination h
  simp only [up,← mul_assoc]
  linear_combination (m x)/2 + (m (c*x))/2
lemma link_right (x y z : G) : link c t x (y*z) =
    link c t x y * up c t z + down c t y * link c t x z := by
  have h := l.insert_plus x (y*z)
  have hu := l.insert_plus (x*c*y) z
  have hv := l.insert_plus (x*y) z
  have hm := l.insert_minus x y z
  simp only [← mul_assoc] at h
  rw [link,link,link,down,← mul_assoc]
  linear_combination hm/4 + h/2 + hv/4 - hu/4 - (up c t z)*(l.insert_plus x y)/2 -
    (t y-t (c*y))*(l.insert_plus x z)/4
lemma link_left (x y z : G) : link c t (x*y) z =
    up c t x * link c t y z + link c t x z * down c t y := by
  have h := l.link_right x y z
  simp only [link,mul_assoc] at h ⊢
  linear_combination h
lemma down_defect (x y z w : G) :
    link c t x y * link c t z w =
      (down c t (y*z) - down c t y * down c t z) * link c t x w := by
  have h := l.link_right x y (z*w)
  rw [← mul_assoc y,l.link_right x (y*z),l.link_right x y z,l.link_right x z] at h
  simp only [link] at h ⊢
  linear_combination -h
end OddLaw
end GLPrime.Pseudo
end
end
-- SplitRep.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Pseudo
variable {G K : Type*} [Group G] [Field K] [CharZero K]
  {t : G → K} {d : G →* K} {c x y z : G}
open scoped Matrix
open GLPrime.CubicTrace
namespace OddLaw
variable (l : OddLaw t d c)
variable {b e : G → K}
structure Rows (t : G → K) (c : G) (b e : G → K) : Prop where
  one_b : b 1 = 0
  one_e : e 1 = 0
  grow : ∀ x y, link c t x y = b x * e y
  left : ∀ x y, b (x*y) = up c t x * b y + b x * down c t y
  right : ∀ x y, e (x*y) = e x * up c t y + down c t x * e y
  diag : ∀ x y, down c t (x*y) = e x * b y + down c t x * down c t y
include l
lemma rows_zero (h : ∀ x y, link c t x y = 0) : Rows t c 0 0 := by
  refine ⟨rfl,rfl,fun x y => by simp [h],fun x y => by simp,fun x y => by simp,?_⟩
  intro x y
  have ht := sub_eq_zero.mp (show up c t (y⁻¹*x⁻¹) - up c t y⁻¹ * up c t x⁻¹ = 0 from h _ _)
  simp only [Pi.zero_apply,zero_mul,zero_add,l.inverse,mul_inv_rev,map_mul,ht]
  ring
lemma rows_ne {u v : G} (h : link c t u v ≠ 0) :
    Rows t c (fun x => link c t x v / link c t u v) (fun y => link c t u y) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [link,l.up_one]
  · simp [link,l.up_one]
  · intro x y
    have ha := l.down_defect u v x y
    have hb := l.down_defect u v x v
    rw [mul_comm (link c t u v)] at hb
    have he := mul_right_cancel₀ h hb
    rw [← he] at ha
    field_simp
    linear_combination ha
  · intro x y
    rw [l.link_left]
    ring
  · exact fun x y => l.link_right u x y
  · intro x y
    field_simp
    linear_combination -l.down_defect u x y v
lemma determinant (x : G) : up c t x * down c t x - link c t x x = d x := by
  have hx := l.product x x
  have hy := l.product (c*x) x
  rw [mul_inv_cancel,l.one] at hx
  rw [mul_assoc c x x⁻¹,mul_inv_cancel,mul_one,l.zero,mul_zero,add_zero] at hy
  simp only [link,up,down,← mul_assoc]
  linear_combination hx/2 + hy/2
end OddLaw
end GLPrime.Pseudo
end
end
-- SplitRep.Matrix
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Pseudo
variable {G K : Type*} [Group G] [Field K] [CharZero K]
  {t : G → K} {d : G →* K} {c x y z : G}
open scoped Matrix
open GLPrime.CubicTrace
namespace OddLaw
variable (l : OddLaw t d c)
variable {b e : G → K}
def rep (l : OddLaw t d c) (h : Rows t c b e) : G →* Matrix (Fin 2) (Fin 2) K where
  toFun x := !![up c t x,b x;e x,down c t x]
  map_one' := by
    rw [l.up_one,l.down_one,h.one_b,h.one_e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    have hu := h.grow x y
    rw [link,sub_eq_iff_eq_add] at hu
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,hu,h.left,h.right,h.diag] <;> ring
lemma trace_rep (h : Rows t c b e) (x : G) : (l.rep h x).trace = t x := by
  simp [rep,Matrix.trace,Fin.sum_univ_two,up,down]
  ring
lemma det_rep (h : Rows t c b e) (x : G) : (l.rep h x).det = d x := by
  simpa [rep,Matrix.det_fin_two,h.grow] using l.determinant x
variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace K] [IsTopologicalRing K]
lemma continuous_rep (h : Rows t c b e) (ht : Continuous t)
    (hb : Continuous b) (he : Continuous e) : Continuous (l.rep h) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · change Continuous (fun x => up c t x)
    unfold up
    simp only [div_eq_mul_inv]
    fun_prop
  · exact hb
  · exact he
  · change Continuous (fun x => down c t x)
    unfold down
    simp only [div_eq_mul_inv]
    fun_prop
def Depends (t : G → K) (f : G → K) :=
  ∀ g y, (∀ x z, t (x*g*z) = t (x*y*z)) → f g = f y
lemma up_dep (c : G) (t : G → K) (g y : G) (h : ∀ x z, t (x*g*z) = t (x*y*z))
    (x z : G) : up c t (x*g*z) = up c t (x*y*z) := by
  simp only [up,← mul_assoc,h]
lemma rep_dep (h : Rows t c b e) (hb : Depends t b) (he : Depends t e)
    (g y : G) (hu : ∀ x z, t (x*g*z) = t (x*y*z)) : l.rep h g = l.rep h y := by
  have hv : t g = t y := by simpa using hu 1 1
  have hw : t (c*g) = t (c*y) := by simpa using hu c 1
  simp [rep,up,down,hv,hw,hb g y hu,he g y hu]
include l in
theorem matrix (ht : Continuous t) :
    ∃ ρ : G →* Matrix (Fin 2) (Fin 2) K, Continuous ρ ∧
      (∀ x, (ρ x).trace = t x) ∧ (∀ x, (ρ x).det = d x) ∧
      ∀ g y, (∀ x z, t (x*g*z) = t (x*y*z)) → ρ g = ρ y := by
  have build (b e : G → K) (h : Rows t c b e) (hb : Continuous b) (he : Continuous e) (hb' : Depends t b) (he' : Depends t e) :
      ∃ ρ : G →* Matrix (Fin 2) (Fin 2) K, Continuous ρ ∧
        (∀ x, (ρ x).trace = t x) ∧ (∀ x, (ρ x).det = d x) ∧
      ∀ g y, (∀ x z, t (x*g*z) = t (x*y*z)) → ρ g = ρ y :=
    ⟨l.rep h,l.continuous_rep h ht hb he,l.trace_rep h,l.det_rep h,l.rep_dep h hb' he'⟩
  by_cases h : ∀ x y, link c t x y = 0
  · exact build 0 0 (l.rows_zero h) continuous_const continuous_const
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  push_neg at h
  obtain ⟨u,v,h⟩ := h
  exact build _ _ (l.rows_ne h)
    (by unfold link up;simp only [div_eq_mul_inv];fun_prop)
    (by unfold link up;simp only [div_eq_mul_inv];fun_prop)
    (by
      intro g y hg
      have hu : up c t g = up c t y := by simpa using up_dep c t _ _ hg 1 1
      have hv : up c t (g*v) = up c t (y*v) := by simpa using up_dep c t _ _ hg 1 v
      simp only [link,hu,hv])
    (by
      intro g y hg
      have hu : up c t g = up c t y := by simpa using up_dep c t _ _ hg 1 1
      have hv : up c t (u*g) = up c t (u*y) := by simpa using up_dep c t _ _ hg u 1
      simp only [link,hu,hv])
end OddLaw
end GLPrime.Pseudo
end
end
-- Double.Lift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
open Registry (shift shift_left diag diag_eq)
lemma lift_upper [NeZero M] {a b c : ZMod M} (h : a * c = 1) :
    ∃ X : DM.SL, (reduce M X).val = !![a,b;0,c] := by
  let u : (ZMod M)ˣ := ⟨c,a,by rw [mul_comm,h],h⟩
  let Y := shift (b * a) * diag u
  refine ⟨DM.lift Y,?_⟩
  change (DM.label M (DM.lift Y)).val.val = _
  rw [DM.label_lift]
  unfold Y
  rw [shift_left,diag_eq]
  change !![1,b*a;0,1] * !![a,0;0,c] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_assoc,h]
def Scaled (M p : ℕ) (R : Mat2) (A : DM.SL) :=
  ∀ i j, (R i j : ZMod M) = (p:ZMod M) * (A i j : ZMod M)
lemma scale_lift [NeZero M] (hu : p.Coprime M) (hr : R.det = (p:ℤ)^2) (hc : R 1 0 = 0) :
    ∃ X : DM.SL, Scaled M p R X := by
  let u := ZMod.unitOfCoprime p hu
  let v := (u⁻¹).val
  have hv : (p:ZMod M)*v = 1 := u.mul_inv
  have hs : (R 0 0 : ZMod M) * (R 1 1 : ZMod M) = (p:ZMod M)^2 := by
    rw [Matrix.det_fin_two,hc,mul_zero,sub_zero] at hr
    exact_mod_cast congrArg (Int.cast (R:=ZMod M)) hr
  have h : (v*(R 0 0:ZMod M))*(v*(R 1 1:ZMod M)) = 1 := by
    rw [mul_mul_mul_comm,hs,← sq,← mul_pow,mul_comm,hv,one_pow]
  obtain ⟨X,hX⟩ := lift_upper (b:=v*(R 0 1:ZMod M)) h
  refine ⟨X,fun i j => ?_⟩
  rw [← reduce_apply,hX]
  fin_cases i <;> fin_cases j <;> simp [← mul_assoc,hv,hc]
lemma Scaled.of_dvd (h : Scaled M p R A) (hn : N ∣ M) : Scaled N p R A := by
  intro i j
  simpa only [map_mul,map_intCast,map_natCast] using congrArg (ZMod.castHom hn (ZMod N)) (h i j)
lemma Scaled.member (h : Scaled (N*d) p R A)
    (hp : (p:ZMod N) = 1) (hs : stable N R) : A ∈ Gamma1 N := by
  have he := h.of_dvd (dvd_mul_right N d)
  exact stable.mem ⟨by simpa [hp] using (he 0 0).symm.trans hs.1,
    by simpa [hp] using (he 1 0).symm.trans hs.2⟩
end GLPrime.Eich
end
end
-- Double.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
namespace Scaled
lemma right (h : Scaled M p R A) (B : DM.SL) : Scaled M p (R*B.val) (A*B) := by
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,
    Int.cast_mul]
  unfold Scaled at h
  simp only [h]
  ring
lemma left (h : Scaled M p R A) (B : DM.SL) : Scaled M p (B.val*R) (B*A) := by
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,
    Int.cast_mul]
  unfold Scaled at h
  simp only [h]
  ring
lemma cancel (h : Scaled M p R A) (h' : Scaled M p R B) (hu : p.Coprime M) :
    reduce M A = reduce M B := by
  ext i j
  exact (ZMod.unitOfCoprime p hu).isUnit.mul_left_cancel ((h i j).symm.trans (h' i j))
lemma cut (h : Scaled M p R A) (hm : (M:K) = 0) (v : Periods S f C₀) (φ : S →+* K)
    (D : DM.SL) : v.reduced φ D R = (p:K)^w * v.reduced φ D A.val := by
  apply DefinedOver.cut_scale
  intro i
  simpa only [map_mul,map_intCast,map_natCast] using congrArg (ZMod.castHom (ringChar.dvd hm) K) (h i 0)
end Scaled
lemma rep_scaled [NeZero N] [NeZero d] (hu : p.Coprime (N*d)) (hp : (p:ZMod N) = 1)
    (J : ZMod p → ℤ) (s t : Option (ZMod p)) :
    ∃ X : Gamma1 N, Scaled d p (rep p J s * rep p J t) X.val := by
  have hs (i) : stable N (rep p J i) := by cases i <;> simp [stable,rep,hp]
  obtain ⟨X,hX⟩ := scale_lift (R:=rep p J s * rep p J t) hu
    (by rw [Matrix.det_mul,rep_det,rep_det,sq])
    (by cases s <;> cases t <;> simp [rep,Matrix.mul_apply,Fin.sum_univ_two])
  exact ⟨⟨X,hX.member hp ((hs _).mul (hs _))⟩,hX.of_dvd (dvd_mul_left d N)⟩
end GLPrime.Eich
end
end
-- Double.Single
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
variable [NeZero N] [Fact p.Prime] {a : S}
  {A₀ B₀ : Gamma1 N} {T₀ : Option (ZMod p) → Gamma1 N}
namespace Periods
variable (h : Periods S f C₀) (φ : S →+* K)
omit [NeZero N] in
lemma split (i : Option (ZMod p)) : corrected J (1:DM.SL) i = rep p J i := by
  cases i <;> simp [corrected,ModularField.adjust]
omit [NeZero N] in
include h in
lemma ident : C₀ 1 = 0 := by
  have ht := h.column (one_mem (Gamma1 N))
  rw [Matrix.SpecialLinearGroup.coe_one] at ht
  exact ht.unique (.one _ _ _)
lemma single (hN : 5 ≤ N) (hc : p.Coprime N) (hp : (p:ZMod N) = 1)
    (ha : IsHeckeEigenformAtχ f p a.val) (hl : Lifts J)
    (ht : Covers J 1 A₀ T₀) (U : Mat2) :
    ∑ t, h.reduced φ (T₀ t).val (rep p J (indexPerm p A₀.val t) * U) =
      φ a * h.reduced φ A₀.val U := by
  have hb : BaseAt p (1:Gamma0 N) := by simp [BaseAt,hp]
  have he := h.hecke hN (dvd_refl _) hc ha hl hb ht
  simp only [Subgroup.coe_one,split,h.ident,correction,map_zero,sub_zero,add_zero] at he
  have hv := congrArg (slice w U) he
  simp only [map_sum,slice_act,map_smul,smul_eq_mul] at hv
  unfold reduced
  rw [← map_sum,← map_mul]
  congr 1
  apply S.subtype_injective
  simp only [map_sum,map_mul,Subring.subtype_apply,DefinedOver.cut_val]
  exact hv
omit [NeZero N] in
lemma move (ht : Covers J 1 A₀ T₀) (i : Option (ZMod p)) :
    rep p J i * A₀.val.val =
      (T₀ i).val.val * rep p J (indexPerm p A₀.val i) := by
  simpa only [Subgroup.coe_one,split] using ht i
end Periods
end GLPrime.Eich
end
end
