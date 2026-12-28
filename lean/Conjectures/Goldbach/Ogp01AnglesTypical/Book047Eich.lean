import Conjectures.Goldbach.Ogp01AnglesTypical.Book042World
import Conjectures.Goldbach.Ogp01AnglesTypical.Book046Transfer
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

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
theorem Pairing.generate (e : Pairing N w C₀) (h : Periods ⊤ f C₀) (hN : 5 ≤ N) :
    ∃ S : Subring ℂ, Algebra.FiniteType ℤ S ∧ IsUnit (2:S) ∧ IsUnit (N:S) ∧
      (∀ u, χ u ∈ S) ∧ Periods S f C₀ ∧ e.over S := by
  let g : PVec N × Fin (w+1) → ℂ := fun i => (Pfam₁ w f i.1).coeff i.2.val
  have hs := (((Set.finite_range g).union (Set.finite_range (fun u : ZMod N => χ u))).union
    (e.s.finite_toSet.image e.c)).insert (N:ℂ)⁻¹
  obtain ⟨S,hS,ht⟩ := finite_ring (hs.insert (2:ℂ)⁻¹)
  refine ⟨S,hS,?_,unit_subring N (NeZero.ne N) (ht (.inr (.inl rfl))),
    fun u => ht (.inr (.inr (.inl (.inr ⟨u,rfl⟩)))),h.restrict hN ?_,
    fun i hi => ht (.inr (.inr (.inr ⟨i,hi,rfl⟩)))⟩
  · simpa using unit_subring 2 (by decide) (S:=S) (by simpa using ht (.inl rfl))
  intro x
  have hd := Pfam₁_mem_degree w f x
  refine ⟨hd,fun i => ?_⟩
  by_cases hi : i < w+1
  · exact ht (.inr (.inr (.inl (.inl ⟨(x,⟨i,hi⟩),rfl⟩))))
  rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp hd) (by exact_mod_cast le_of_not_gt hi : ((w+1:ℕ) : WithBot ℕ) ≤ i))]
  exact zero_mem _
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
def reduction (J : Ideal S) (r : ℕ) (x : ℕ → S) (p : ℕ) :=
  Ideal.Quotient.mk (J^r) (x p)
def Tower (J : Ideal S) (N ℓ : ℕ) (c : GQ) (P : ℕ) (a b : ℕ → S) :=
  ∀ r : ℕ, 0 < r → Packet (N*ℓ^r) c P (reduction J r a) (reduction J r b)
def reducedEntries (J : Ideal S) (H L : Subgroup GQ) (P : ℕ) (a b : ℕ → S) :=
  Entries H L P (fun p => Ideal.Quotient.mk J (a p)) (fun p => Ideal.Quotient.mk J (b p))
variable [Algebra.FiniteType ℤ S] [IsDomain S] [J.IsMaximal]
lemma lift_entries (hu : IsUnit (2:S)) (hb : ∀ p, P ≤ p → p.Prime → b p ∉ J)
    (h : ∀ r : ℕ, 0 < r → ∃ L : Subgroup GQ,
      QuotientData H c L ∧ Entries H L P (reduction J r a) (reduction J r b)) :
    ∃ L : Subgroup GQ, QuotientData H c L ∧ Entries H L P a b := by
  have := Algebra.FiniteType.isNoetherianRing ℤ S
  obtain ⟨L,hL,hh⟩ := h 1 one_pos
  change reducedEntries (J^1) H L P a b at hh
  rw [pow_one] at hh
  refine ⟨L,hL,fun p hp hpr g hg => ?_⟩
  apply lift_point (Ideal.IsMaximal.ne_top ‹_›) hu _ (hh p hp g hg)
  · intro n hn
    obtain ⟨T,_,ht⟩ := h n (Nat.pos_of_ne_zero hn)
    exact ⟨T,ht p hp g hg⟩
  let := Ideal.Quotient.field J
  exact isUnit_iff_ne_zero.mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp (hb p hp hpr.out))
omit [Algebra.FiniteType ℤ S] [IsDomain S] [J.IsMaximal] in
lemma zero_power (hℓ : (ℓ:S) ∈ J) (r : ℕ) : ((ℓ^r:ℕ) : S ⧸ J^r) = 0 := by
  rw [Nat.cast_pow,← map_natCast (Ideal.Quotient.mk (J^r)),← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow hℓ _
end GLPrime.GalChar
end
end

-- GalChar.Extract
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
  [Algebra.FiniteType ℤ S] [IsDomain S] [J.IsMaximal] [NeZero N] [Fact ℓ.Prime]
theorem Tower.extract (h : Tower J N ℓ c P a b)
    (hu : IsUnit (2:S)) (hℓ : (ℓ:S) ∈ J) (hn : 5 ≤ N) (hc : N.Coprime ℓ)
    (ch : Cubic H c) (hb : ∀ p, P ≤ p → p.Prime → b p ∉ J)
    (hs : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime] (g : GQ),
      Arithmetic p g → g ∉ H → a p ^ 2 = b p) :
    ∃ (L : Subgroup GQ) (P' : ℕ), QuotientData H c L ∧ Entries H L P' a b := by
  let k : Ω →+* ℂ := Classical.ofNonempty
  obtain ⟨P',hP'⟩ := eventually_atTop.1 ((uniform_hecke k N ℓ hc).and (eventually_ge_atTop P))
  obtain ⟨L,hL,hl⟩ : ∃ L, QuotientData H c L ∧ Entries H L P' a b := by
    have hP := (hP' _ le_rfl).2
    refine lift_entries (J:=J) hu (fun p hp => hb p (hP.trans hp)) (fun r hr => ?_)
    let := finite_power J r
    let := power_local J hr.ne'
    have hM : 5 ≤ N*ℓ^r := hn.trans (Nat.le_mul_of_pos_right N (pow_pos (NeZero.pos ℓ) _))
    have hu' : IsUnit (2 : S ⧸ J^r) := by
      simpa only [map_ofNat] using hu.map (Ideal.Quotient.mk (J^r))
    refine reduce hM k (zero_power hℓ r) hu' ch ((h r hr).mono hP) ?_ ?_
    · intro p hp _ g hg hx
      unfold reduction
      rw [← map_pow,hs p (hP.trans hp) g hg hx]
    exact fun p hp _ g hg => (hP' _ hp).1 g hg r hr r
  exact ⟨L,P',hL,hl⟩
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
lemma center [NeZero N] [NeZero d] (hc : N.Coprime d) :
    ∃ Z ∈ Gamma1 N, (reduce d Z).val = -1 := by
  let e := ZMod.chineseRemainder hc
  let a := e.symm (1,-1)
  have he : e a = (1,-1) := e.apply_symm_apply _
  have ha : a*a = 1 := by apply e.injective; rw [map_mul,he,map_one]; ext <;> simp
  let g : (ZMod (N*d))ˣ := ⟨a,a,ha,ha⟩
  let Z := DM.lift (Registry.diag g)
  have hv : (reduce (N*d) Z).val = !![a,0;0,a] := by
    change (DM.label (N*d) (DM.lift (Registry.diag g))).val.val = _
    rw [DM.label_lift,Registry.diag_eq]
    rfl
  have hu (i j) : ((Z i j : ZMod N),(Z i j : ZMod d)) =
      ((1 : Matrix (Fin 2) (Fin 2) (ZMod N)) i j,
        (-1 : Matrix (Fin 2) (Fin 2) (ZMod d)) i j) := by
    have hx := congrArg e (congrArg (fun C => C i j) hv)
    change e ((reduce (N*d) Z).val i j) = e (!![a,0;0,a] i j) at hx
    rw [reduce_apply,map_intCast] at hx
    refine hx.trans ?_
    fin_cases i <;> fin_cases j <;> simp [he] <;> rfl
  refine ⟨Z,stable.mem ⟨?_,?_⟩,?_⟩
  · exact congrArg Prod.fst (hu 0 0)
  · exact congrArg Prod.fst (hu 1 0)
  ext i j
  rw [reduce_apply]
  exact congrArg Prod.snd (hu i j)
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
lemma reduced_central (hd : (d:K) = 0) (hz : (reduce d Z).val = -1) (hw : Odd w)
    (A B : DM.SL) : h.reduced φ A (Z.val * B.val) = -h.reduced φ A B.val := by
  let g := ZMod.castHom (ringChar.dvd hd) K
  have hu : ∀ i, ((Z.val * B.val) i 0 : K) = (-1:K) * (B.val i 0 : K) := by
    intro i
    have he : ((Z.val * B.val) i 0 : ZMod d) = -(B.val i 0 : ZMod d) := by
      change ((Z*B : DM.SL) i 0 : ZMod d) = _
      rw [← reduce_apply,map_mul,Matrix.SpecialLinearGroup.coe_mul,hz,neg_mul,one_mul,Matrix.neg_apply,reduce_apply]
    simpa using congrArg g he
  unfold reduced
  rw [DefinedOver.cut_scale _ φ _ hu,hw.neg_one_pow,neg_one_mul]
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

-- Eich.Obstruction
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
def obstruction (h : Periods S f C₀) (Z : DM.SL) (i : Pairs N) : S :=
  2 * (h i.1.val).integral.cut i.2.val.val +
    ((h Z).integral.cut (i.1.val.val * i.2.val.val) - (h Z).integral.cut i.2.val.val)
lemma obstruction_val (Z : DM.SL) (i : Pairs N) :
    (h.obstruction Z i).val = 2 * value w C₀ i + diff w i (C₀ Z) := by
  change S.subtype (h.obstruction Z i) = _
  rw [obstruction,map_add,map_mul,map_ofNat,map_sub]
  rfl
lemma obstruction_annihilated (hd : (d:K) = 0) (hc : N.Coprime d)
    (hv : ∀ X ∈ Gamma1 (N*d), r * h.reduced φ X 1 = 0)
    (hz : (reduce d Z).val = -1) (hzN : Z ∈ Gamma1 N) (hw : Odd w) (i : Pairs N) :
    r * φ (h.obstruction Z i) = 0 := by
  let A := i.1.val
  let B := i.2.val
  have ha : A ∈ Gamma1 N := i.1.property
  have hb : B ∈ Gamma1 N := i.2.property
  have he : reduce d (Z*A*B) = reduce d (A*Z*B) := by
    simp only [map_mul]
    congr 1
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul,hz,neg_mul,mul_neg,one_mul,mul_one]
  have ht := h.reduced_equivalent φ hd hc hv (mul_mem (mul_mem hzN ha) hb)
    (mul_mem (mul_mem ha hzN) hb) he
  rw [h.reduced_law φ (mul_mem hzN ha),h.reduced_law φ (mul_mem ha hzN),mul_one,
    h.reduced_law φ hzN,h.reduced_law φ ha,h.reduced_central φ hd hz hw] at ht
  rw [obstruction,map_add,map_mul,map_ofNat,map_sub]
  change r * (2 * h.reduced φ A B.val +
    (h.reduced φ Z (A.val * B.val) - h.reduced φ Z B.val)) = 0
  linear_combination ht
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
lemma twice (Z : DM.SL) : ∑ i ∈ e.s, e.weight he i * h.obstruction Z i = 2 := by
  apply S.subtype_injective
  rw [map_sum,map_ofNat]
  have hd := e.kill (C₀ Z) (h _).integral.degree
  calc
    _ = ∑ i ∈ e.s, (2 * (e.c i * value w C₀ i) + e.c i * diff w i (C₀ Z)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [map_mul,Subring.subtype_apply,Subring.subtype_apply,e.weight_val he i hi,h.obstruction_val]
      ring
    _ = 2 := by rw [sum_add_distrib,← Finset.mul_sum,e.norm,hd,mul_one,add_zero]
end Pairing
end GLPrime.Eich
end
end

-- Eich.Faith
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
open GLPrime.GalChar (V ev ev_smul)
variable [NeZero N] [NeZero d] 
theorem Periods.faith (h : Periods S f C₀) (e : Pairing N w C₀) (he : e.over S)
    (φ : S →+* K) (hd : (d:K) = 0) (hc : N.Coprime d)
    (hw : Odd w) (h₂ : IsUnit (2:K)) {hm : ((N*d:ℕ):K) = 0} :
    CubicTrace.Faith K (h.vec φ hm (dvd_mul_right N d)) := by
  intro x y hxy
  have hv : ∀ X ∈ Gamma1 (N*d), (x-y) * h.reduced φ X 1 = 0 := by
    intro X hX
    have hv := congrArg (fun u => ev u (⟨X,hX⟩ : Gamma1 (N*d))) hxy
    rw [sub_mul,sub_eq_zero]
    exact hv
  obtain ⟨Z,hzN,hz⟩ := center hc
  have ht := congrArg φ (e.twice he h Z)
  rw [map_sum,map_ofNat] at ht
  apply sub_eq_zero.mp
  apply h₂.mul_right_cancel
  rw [zero_mul,← ht,Finset.mul_sum]
  refine sum_eq_zero (fun i _ => ?_)
  rw [map_mul,mul_left_comm,h.obstruction_annihilated φ hd hc hv hz hzN hw,mul_zero]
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

-- Eich.Packet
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
variable {P₀ : ℕ} {a : ℕ → S}
  (h : Periods S f C₀) (e : Pairing N w C₀) (he : e.over S)
  (hN : 5 ≤ N) (hw : Odd w) (h₂ : IsUnit (2:S)) (hf : f.toCuspForm ≠ 0)
  (ha : ∀ p, P₀ ≤ p → p.Prime → IsHeckeEigenformAtχ f p (a p).val)
  (hc : IsComplexConj c)
include he h hN hw h₂ hf ha hc in
theorem Periods.packet (φ : S →+* K) (hd : (d:K) = 0) (hn : N.Coprime d)
    (hg : ∀ p, P₀ ≤ p → p.Prime → p.Coprime (N*d)) :
    Packet (N*d) c P₀ (fun p => φ (a p)) (fun p => φ (factor hχ w p)) := by
  have hu : IsUnit (2:K) := by simpa only [map_ofNat] using h₂.map φ
  have hm : ((N*d:ℕ):K) = 0 := by rw [Nat.cast_mul,hd,mul_zero]
  refine ⟨_,detChar hχ w φ hd,h.faith e he φ hd hn hw hu (hm:=hm),det_quiet _ _ _ _,
    det_conj _ _ _ hc hf,?_⟩
  intro p hp _
  have hp' := (Fact.out : p.Prime)
  have hq := hg p hp hp'
  refine ⟨⟨_,h.eigen φ hm _ hN hq (ha p hp hp') (b:=integralChar hχ p) rfl,?_⟩,?_⟩
  · simp only [factor,map_mul,map_pow,map_natCast φ,pow_succ]
    ring
  exact fun g hfg => det_frob hχ φ hd hfg (hq.of_dvd_right (dvd_mul_right _ _))
    (hq.of_dvd_right (dvd_mul_left _ _))
end GLPrime.Eich
end
end

-- Eich.Maximal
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
variable {J : Ideal S}
lemma choose_residue [Algebra.FiniteType ℤ S] (hN : IsUnit (N:S)) :
    ∃ (J : Ideal S) (ℓ : ℕ), J.IsMaximal ∧ ℓ.Prime ∧ (ℓ:S) ∈ J ∧ N.Coprime ℓ := by
  obtain ⟨J,hJ⟩ := Ideal.exists_maximal S
  have := CubicTrace.finite_quotient J
  let ℓ := ringChar (S ⧸ J)
  have hp := CharP.prime_ringChar (S ⧸ J)
  refine ⟨J,ℓ,hJ,hp,?_,?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast,ringChar.spec]
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  have hu := (hN.map (Ideal.Quotient.mk J)).ne_zero
  rwa [map_natCast,Ne,ringChar.spec] at hu
lemma factor_good [J.IsMaximal] [NeZero N] (hχ : ∀ u, χ u ∈ S)
    [Fact ℓ.Prime] (hm : (ℓ:S) ∈ J) (hn : p.Coprime N) (hp : p.Coprime ℓ) :
    factor hχ w p ∉ J := by
  have : CharP (S ⧸ J) ℓ := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : ℓ.Prime),← map_natCast (Ideal.Quotient.mk J),
      Ideal.Quotient.eq_zero_iff_mem]
    exact hm
  have hx : IsUnit (integralChar hχ p) := (ZMod.unitOfCoprime p hn).isUnit.map _
  rw [← Ideal.Quotient.eq_zero_iff_mem,factor,map_mul,map_pow,map_natCast (Ideal.Quotient.mk J)]
  refine mul_ne_zero (hx.map _).ne_zero (pow_ne_zero _ ?_)
  rw [Ne,CharP.cast_eq_zero_iff _ ℓ]
  exact (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp hp.symm
end GLPrime.Eich
end
end

-- Eich.Full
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
variable [NeZero N] (hχ : ∀ u, χ u ∈ S)
variable {P₀ : ℕ} {a : ℕ → S}
  (h : Periods S f C₀) (e : Pairing N w C₀) (he : e.over S)
  (hN : 5 ≤ N) (hw : Odd w) (h₂ : IsUnit (2:S)) (hf : f.toCuspForm ≠ 0)
  (ha : ∀ p, P₀ ≤ p → p.Prime → IsHeckeEigenformAtχ f p (a p).val)
  (hc : IsComplexConj c)
variable {H L : Subgroup GQ} [Fact ℓ.Prime] {J : Ideal S}
include he h hN hw h₂ hf ha hc in
theorem Periods.tower (hm : (ℓ:S) ∈ J) (hn : N.Coprime ℓ)
    (hg : ∀ p, P₀ ≤ p → p.Prime → p.Coprime N ∧ p.Coprime ℓ) :
    Tower J N ℓ c P₀ a (factor hχ w) := by
  intro r _
  exact h.packet hχ e he hN hw h₂ hf ha hc (Ideal.Quotient.mk (J^r)) (zero_power hm r)
    (hn.pow_right r) fun p hp hp' => (hg p hp hp').1.mul_right ((hg p hp hp').2.pow_right r)
include he h hN hw h₂ hf ha hc in
theorem Periods.quotient [Algebra.FiniteType ℤ S] [J.IsMaximal]
    (hm : (ℓ:S) ∈ J) (hn : N.Coprime ℓ)
    (hg : ∀ p, P₀ ≤ p → p.Prime → p.Coprime N ∧ p.Coprime ℓ) (hH : Cubic H c)
    (hs : ∀ p : ℕ, P₀ ≤ p → ∀ [Fact p.Prime] (g : GQ),
      Arithmetic p g → g ∉ H → a p ^ 2 = factor hχ w p) :
    ∃ (L : Subgroup GQ) (P' : ℕ), QuotientData H c L ∧ Entries H L P' a (factor hχ w) := by
  exact (h.tower hχ e he hN hw h₂ hf ha hc hm hn hg).extract h₂ hm hN hn hH
    (fun p hp hp' => factor_good hχ hm (hg p hp hp').1 (hg p hp hp').2) hs
end GLPrime.Eich
end
end

-- Eich.Exact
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
variable [NeZero N] {H L : Subgroup GQ} {P₀ : ℕ} {a : ℕ → ℂ}
theorem exact_quotient (hN : 5 ≤ N) (hw : Odd w) (hf : f.toCuspForm ≠ 0)
    (ha : ∀ p, P₀ ≤ p → p.Prime → IsHeckeEigenformAtχ f p (a p))
    (hc : IsComplexConj c) (hH : Cubic H c)
    (hs : ∀ p : ℕ, P₀ ≤ p → ∀ [Fact p.Prime] (g : GQ), Arithmetic p g → g ∉ H →
      a p ^ 2 = χ p * (p:ℂ)^(w+1)) :
    ∃ (L : Subgroup GQ) (P' : ℕ), QuotientData H c L ∧
      Entries H L P' a (fun p => χ p * (p:ℂ)^(w+1)) := by
  obtain ⟨C₀,hc₀⟩ := periods_top f hN
  obtain ⟨e⟩ := hc₀.pairing hN hf
  obtain ⟨S,hS,h₂,h₁,hχ,h,he⟩ := e.generate hc₀ hN
  obtain ⟨J,ℓ,hJ,hℓ,hm,hn⟩ := choose_residue h₁
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  let b := P₀ + N + ℓ + 1
  have hb : P₀ ≤ b := by unfold b;omega
  have hg (p : ℕ) (hp : b ≤ p) (hp' : p.Prime) : p.Coprime N ∧ p.Coprime ℓ := by
    unfold b at hp
    exact ⟨hp'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),
      hp'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hℓ.pos (by omega))⟩
  have hu (p : ℕ) (hp : b ≤ p ∧ p.Prime) : a p ∈ S := by
    let _ : Fact p.Prime := ⟨hp.2⟩
    exact e.eigen_mem he h hN (hg p hp.1 hp.2).1 (ha _ (hb.trans hp.1) hp.2)
  let a' (p : ℕ) : S := if hp : b ≤ p ∧ p.Prime then ⟨a p,hu p hp⟩ else 0
  have hx (p) (hp : b ≤ p) (hp' : Nat.Prime p) : S.subtype (a' p) = a p := by
    simp [a',hp,hp']
  have hy (p) : S.subtype (factor hχ w p) = χ p * (p:ℂ)^(w+1) := by
    rw [factor,map_mul,map_pow,map_natCast S.subtype]
    rfl
  have ha' (p : ℕ) (hp : b ≤ p) (hp' : p.Prime) : IsHeckeEigenformAtχ f p (a' p).val := by
    change IsHeckeEigenformAtχ f p (S.subtype (a' p))
    rw [hx p hp hp']
    exact ha _ (hb.trans hp) hp'
  obtain ⟨L,P',hL,he'⟩ := h.quotient hχ e he hN hw h₂ hf ha' hc hm hn hg hH (by
    intro p hp _ g hfg hg'
    apply S.subtype_injective
    rw [map_pow,hx p hp Fact.out,hy]
    exact hs _ (hb.trans hp) _ hfg hg')
  refine ⟨L,max b P',hL,?_⟩
  intro p hp _ g hfg
  have ht := (he' p (le_of_max_le_right hp) g hfg).map S.subtype
  rw [hx p (le_of_max_le_left hp) Fact.out,hy] at ht
  exact ht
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
lemma eigen_square (hf : Form N k ξ a) (hp : p.Prime) (hd : p.Coprime N)
    (h : wt k a p = 1) :
    (a p)^2 = ξ p * (p:ℂ)^(k-1) := by
  rw [OGP.wt_eq hf.weight, div_eq_one_iff_eq (by have := hp.pos; positivity)] at h
  have hh : a p * conj (a p) = (p:ℂ)^(k-1) := by
    rw [Complex.mul_conj,← Complex.sq_norm,h]
    push_cast
    rfl
  rw [← hh]
  linear_combination a p * OGP.Model.self_dual hf hp hd
lemma divide_bag (A : (Subalgebra ℚ ℂ)) (h : z ∈ A) (d : ℕ) : z / d ∈ A := by
  have hh := A.algebraMap_mem (d:ℚ)⁻¹
  rw [div_eq_mul_inv]
  exact A.mul_mem h (by simpa using hh)
lemma radical (hf : Form N k ξ a) (hp : p.Prime) (hd : p.Coprime N)
    (h : wt k a p = 1) (hk : k-1 = 2*d+1)
    (hz : z^2 = (ξ p)⁻¹) : (a p*z/((p^d:ℕ):ℂ))^2 = (p:ℂ) := by
  have hξ : ξ p ≠ 0 := by
    have hu : ‖ξ p‖ = 1 := ξ.unit_norm_eq_one (ZMod.unitOfCoprime p hd)
    exact norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have h₀ : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [div_pow,mul_pow,hz,eigen_square hf hp hd h,hk,pow_succ,pow_mul,Nat.cast_pow]
  field_simp
  ring
theorem even_weight (hf : Form N k ξ a) (hk : Even k) :
    ∀ᶠ p : ℕ in atTop, p.Prime → wt k a p ≠ 1 := by
  let _ : NeZero N := ⟨hf.level.ne'⟩
  choose r hr using fun i : ZMod N => IsAlgClosed.exists_pow_nat_eq (ξ i)⁻¹ (by decide : 0 < 2)
  obtain ⟨A,hA,ha⟩ := form_collected hf
  let S := (univ : Finset (ZMod N)).image r
  let B := A ⊔ Algebra.adjoin ℚ (S : Set ℂ)
  obtain ⟨M,hM⟩ := (finite_bag (hA.sup (Subalgebra.fg_adjoin_finset S))).bddAbove
  obtain ⟨d,hd⟩ : ∃ d, k-1 = 2*d+1 := by obtain ⟨i,hi⟩ := hk; have := hf.weight; exact ⟨i-1,by omega⟩
  filter_upwards [eventually_gt_atTop M,eventually_gt_atTop N] with p hm hN hp h
  have he := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hf.level hN)
  refine hm.not_ge (hM (show p ∈ {p : ℕ | p.Prime ∧ ∃ z : ℂ, z ∈ B ∧ z^2 = (p:ℂ)} from
    ⟨hp,_,divide_bag B (mul_mem ((show A ≤ B from le_sup_left) (ha p)) ?_) (p^d),radical hf hp he h hd (hr p)⟩))
  exact (show Algebra.adjoin ℚ (S:Set ℂ) ≤ B from le_sup_right)
    (Algebra.subset_adjoin (mem_image_of_mem r (mem_univ (p:ZMod N))))
end GLPrime.Eisen.Coeff
end
end

end Ogp01AnglesTypicalProof
