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
import Conjectures.Goldbach.Ogp01Holomorphic.Local18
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
-- Double.Compare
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
namespace Periods
variable (h : Periods S f C₀) (φ : S →+* K)
  (hd : (d:K) = 0) (hc : N.Coprime d)
  (hv : ∀ X ∈ Gamma1 (N*d), r * h.reduced φ X 1 = 0)
  (hu : p.Coprime d)
include hd hc hv in
lemma equivalent_at (ha : A ∈ Gamma1 N) (hb : B ∈ Gamma1 N) (he : reduce d A = reduce d B)
    (X : Gamma1 N) : r * h.reduced φ A X.val.val = r * h.reduced φ B X.val.val := by
  have ht := h.reduced_equivalent φ hd hc hv (mul_mem ha X.property) (mul_mem hb X.property)
    (by rw [map_mul,map_mul,he])
  rw [h.reduced_law φ ha,h.reduced_law φ hb,mul_one,mul_add,mul_add] at ht
  exact add_right_cancel ht
include hd hc hv hu in
lemma scaled_move (X Y Z F G : Gamma1 N)
    (hx : Scaled d p R X.val) (hy : Scaled d p U Y.val)
    (he : R * F.val.val = Z.val.val * U) :
    r * h.reduced φ Z.val (U * G.val.val) =
      (p:K)^w * ((r * h.reduced φ X.val (F.val.val * G.val.val) -
      r * h.reduced φ Y.val G.val.val) + r * h.reduced φ F.val G.val.val) := by
  have hj := hx.right F.val
  rw [he] at hj
  have ht := h.equivalent_at φ hd hc hv (mul_mem X.property F.property)
    (mul_mem Z.property Y.property) (hj.cancel (hy.left Z.val) hu) G
  rw [h.reduced_law φ X.property,h.reduced_law φ Z.property,mul_add,mul_add] at ht
  rw [(hy.right G.val).cut hd h φ,Matrix.SpecialLinearGroup.coe_mul,mul_left_comm r]
  congr 1
  linear_combination -ht
end Periods
end GLPrime.Eich
end
end
-- Double.Square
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
variable {a : S} 
  {X : Option (ZMod p) → Option (ZMod p) → Gamma1 N}
  {F G : Gamma1 N}
  {Y : Option (ZMod p) → Gamma1 N}
  {Z : Option (ZMod p) → Option (ZMod p) → Gamma1 N}
namespace Periods
variable (h : Periods S f C₀) (φ : S →+* K)
  (hd : (d:K) = 0) (hc : N.Coprime d)
  (hv : ∀ X ∈ Gamma1 (N*d), r * h.reduced φ X 1 = 0)
  (hu : p.Coprime d)
def total [NeZero p] (h : Periods S f C₀) (φ : S →+* K) (r : K)
    (X : Option (ZMod p) → Option (ZMod p) → Gamma1 N) (B : Mat2) :=
  ∑ i, ∑ j, r * h.reduced φ (X i j).val B
variable [NeZero N] [Fact p.Prime]
  (hN : 5 ≤ N) (hp : (p:ZMod N) = 1) (hn : p.Coprime N)
  (ha : IsHeckeEigenformAtχ f p a.val) (hl : Lifts J)
  (hy : Covers J 1 F Y) (hz : ∀ i, Covers J 1 (Y i) (Z i))
include hN hp hn ha hl hy hz in
lemma repeat_single (B : Mat2) :
    ∑ i, ∑ j, r * h.reduced φ (Z i j).val
      (rep p J (indexPerm p (Y i).val j) * rep p J (indexPerm p F.val i) * B) =
      (φ a)^2 * (r * h.reduced φ F.val B) := by
  simp_rw [Matrix.mul_assoc,← Finset.mul_sum]
  have hi (i) := h.single φ hN hn hp ha hl (hz i) (rep p J (indexPerm p F.val i) * B)
  simp_rw [hi,← Finset.mul_sum,h.single φ hN hn hp ha hl hy]
  ring
include hd hc hv hu hy hz in
omit [NeZero N] in
lemma double_move (hx : ∀ i j, Scaled d p (rep p J j * rep p J i) (X i j).val)
    (G : Gamma1 N) (i j : Option (ZMod p)) :
    r * h.reduced φ (Z i j).val
      (rep p J (indexPerm p (Y i).val j) * rep p J (indexPerm p F.val i) * G.val.val) =
    (p:K)^w * ((r * h.reduced φ (X i j).val (F.val.val*G.val.val) -
      r * h.reduced φ (X (indexPerm p F.val i) (indexPerm p (Y i).val j)).val G.val.val) +
      r * h.reduced φ F.val G.val.val) := by
  exact h.scaled_move φ hd hc hv hu (X i j) _ (Z i j) F G (hx i j) (hx _ _) (by
    rw [Matrix.mul_assoc,move hy,← Matrix.mul_assoc,move (hz i),Matrix.mul_assoc])
end Periods
end GLPrime.Eich
end
end
-- Double.Score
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
  {X : Option (ZMod p) → Option (ZMod p) → Gamma1 N}
namespace Periods
variable (h : Periods S f C₀) (φ : S →+* K)
  (hd : (d:K) = 0) (hc : N.Coprime d)
  (hv : ∀ X ∈ Gamma1 (N*d), r * h.reduced φ X 1 = 0)
  (hu : p.Coprime d)
include hd hc hv hu in
lemma square_identity (hN : 5 ≤ N) (hp : (p:ZMod N) = 1) (hn : p.Coprime N)
    (ha : IsHeckeEigenformAtχ f p a.val) (hl : Lifts J)
    (hx : ∀ i j, Scaled d p (rep p J j * rep p J i) (X i j).val)
    (F G : Gamma1 N) :
    ((φ a)^2 - (p:K)^w * (p+1:K)^2) * (r * h.reduced φ F.val G.val.val) =
      (p:K)^w * (h.total φ r X (F.val.val*G.val.val) - h.total φ r X G.val.val) := by
  have hb : BaseAt p (1:Gamma0 N) := by simp [BaseAt,hp]
  obtain ⟨Y,hY⟩ := covers_exists hl hb F
  choose Z hZ using fun i => covers_exists hl hb (Y i)
  have ht := h.repeat_single (r:=r) φ hN hp hn ha hl hY hZ G.val.val
  simp_rw [h.double_move φ hd hc hv hu hY hZ hx G,← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib] at ht
  have hi (i : Option (ZMod p)) :
      (∑ j, r * h.reduced φ (X (indexPerm p F.val i) (indexPerm p (Y i).val j)).val G.val.val) =
      ∑ j, r * h.reduced φ (X (indexPerm p F.val i) j).val G.val.val :=
    Equiv.sum_comp (indexPerm p (Y i).val)
      (fun j => r * h.reduced φ (X (indexPerm p F.val i) j).val G.val.val)
  have ho :
      (∑ i, ∑ j, r * h.reduced φ (X (indexPerm p F.val i) j).val G.val.val) =
      h.total φ r X G.val.val :=
    Equiv.sum_comp (indexPerm p F.val)
      (fun i => ∑ j, r * h.reduced φ (X i j).val G.val.val)
  simp_rw [hi,ho] at ht
  simp only [sum_const,card_univ,Fintype.card_option,ZMod.card,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at ht
  unfold total at *
  linear_combination -ht
end Periods
end GLPrime.Eich
end
end
-- Double.Mean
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
namespace Pairing
variable (e : Pairing N w C₀) (he : e.over S) (h : Periods S f C₀) (φ : S →+* K)
lemma mean : ∑ i ∈ e.s, φ (e.weight he i) * h.reduced φ i.1.val i.2.val.val = 1 := by
  have hv : ∑ i ∈ e.s, e.weight he i * (h i.1.val).integral.cut i.2.val.val = 1 := by
    apply S.subtype_injective
    rw [map_sum,map_one,← e.norm]
    refine sum_congr rfl fun i hi => ?_
    rw [map_mul,Subring.subtype_apply,e.weight_val he i hi]
    rfl
  have ht := congrArg φ hv
  rw [map_sum,map_one] at ht
  simpa only [Periods.reduced,map_mul] using ht
lemma vanish (A : DM.SL) :
    ∑ i ∈ e.s, φ (e.weight he i) *
      (h.reduced φ A (i.1.val.val * i.2.val.val) - h.reduced φ A i.2.val.val) = 0 := by
  have hv : ∑ i ∈ e.s, e.weight he i *
      ((h A).integral.cut (i.1.val.val * i.2.val.val) - (h A).integral.cut i.2.val.val) = 0 := by
    apply S.subtype_injective
    rw [map_sum,map_zero,← e.kill (C₀ A) (h A).integral.degree]
    refine sum_congr rfl fun i hi => ?_
    rw [map_mul,map_sub,Subring.subtype_apply,e.weight_val he i hi]
    rfl
  have ht := congrArg φ hv
  rw [map_sum,map_zero] at ht
  simpa only [Periods.reduced,map_mul,map_sub] using ht
lemma sum_vanish [NeZero p] (r : K) (X : Option (ZMod p) → Option (ZMod p) → Gamma1 N) :
    ∑ i ∈ e.s, φ (e.weight he i) *
      (h.total φ r X (i.1.val.val * i.2.val.val) - h.total φ r X i.2.val.val) = 0 := by
  simp only [Periods.total,← Finset.sum_sub_distrib,Finset.mul_sum,← mul_sub]
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro u _
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro t _
  simp_rw [mul_left_comm _ r,← Finset.mul_sum,e.vanish he h φ,mul_zero]
end Pairing
end GLPrime.Eich
end
end
-- Double.Faith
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
open GLPrime.GalChar (V ev ev_smul)
variable [NeZero N] [NeZero d] [Fact p.Prime] {a : S}
theorem Periods.faith_square (h : Periods S f C₀) (e : Pairing N w C₀) (he : e.over S)
    (φ : S →+* K) (hd : (d:K) = 0) (hc : N.Coprime d)
    (hN : 5 ≤ N) (hp : (p:ZMod N) = 1) (hn : p.Coprime N) (hu : p.Coprime d)
    (ha : IsHeckeEigenformAtχ f p a.val)
    (hs : IsUnit ((φ a)^2 - (p:K)^w * (p+1:K)^2))
    {hm : ((N*d:ℕ):K) = 0} : CubicTrace.Faith K (h.vec φ hm (dvd_mul_right N d)) := by
  intro x y hxy
  have hv : ∀ X ∈ Gamma1 (N*d), (x-y) * h.reduced φ X 1 = 0 := by
    intro X hX
    have hv := congrArg (fun u => ev u (⟨X,hX⟩ : Gamma1 (N*d))) hxy
    rw [sub_mul,sub_eq_zero]
    exact hv
  obtain ⟨J,hl⟩ := ModularField.lift_exists hn
  choose X hx using fun i j => rep_scaled (hn.mul_right hu) hp (ModularField.mulLift N J) j i
  have ht := h.square_identity φ hd hc hv hu hN hp hn ha hl hx
  apply sub_eq_zero.mp
  apply hs.mul_left_cancel
  rw [mul_zero]
  have he' := e.mean he h φ
  calc
    _ = ∑ i ∈ e.s, φ (e.weight he i) * (((φ a)^2 - (p:K)^w * (p+1:K)^2) *
        ((x-y) * h.reduced φ i.1.val i.2.val.val)) := by
      conv => lhs; rw [← mul_one (_ * _)]; arg 2; rw [← he']
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = 0 := by
      simp_rw [ht,mul_left_comm _ ((p:K)^w),← Finset.mul_sum,e.sum_vanish he h φ,mul_zero]
end GLPrime.Eich
end
end
-- Double.Choose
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
open OGP (Form wt)
variable {a : ℕ → ℂ} [NeZero N]
lemma square_gap (hp : p.Prime) (h : wt (w+2) a p ≤ 4) :
    (a p)^2 - (p:ℂ)^w * (p+1:ℂ)^2 ≠ 0 := by
  have h₁ : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₂ : 0 < (p:ℝ)^w := pow_pos (by linarith) _
  rw [OGP.wt_eq (by omega),show w+2-1 = w+1 by omega,pow_succ (p:ℝ) w,
    div_le_iff₀ (mul_pos h₂ (by linarith))] at h
  intro he
  have hg := congrArg norm (sub_eq_zero.mp he)
  rw [norm_mul,norm_pow,norm_pow,norm_pow,Complex.norm_natCast] at hg
  have hr : ‖(p:ℂ)+1‖ = (p:ℝ)+1 := by
    simpa using Complex.norm_natCast (p+1)
  rw [hr] at hg
  have ht := mul_pos h₂ (sq_pos_of_pos (sub_pos.mpr h₁))
  linarith
lemma choose_prime (hf : Form N (w+2) χ a) (M B : ℕ) [NeZero M] :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p.Coprime M ∧ (p:ZMod M) = 1 ∧
      (a p)^2 - (p:ℂ)^w * (p+1:ℂ)^2 ≠ 0 := by
  obtain ⟨P,hP⟩ := hf.ramanujan
  obtain ⟨p,hp,h,hc⟩ := Nat.forall_exists_prime_gt_and_modEq (P+B+M) (NeZero.ne M)
    (Nat.coprime_one_left M)
  refine ⟨p,by omega,h,h.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos M) (by omega)),?_,square_gap h ?_⟩
  · simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ M).mpr hc
  · simpa using (show wt (w+2) a (p^1) ≤ 4 by
      exact (hP _ (by omega) h 1).trans (by norm_num))
theorem Pairing.generate_more (e : Pairing N w C₀) (h : Periods ⊤ f C₀) (hN : 5 ≤ N) {s : Set ℂ} (hs' : s.Finite) :
    ∃ S : Subring ℂ, Algebra.FiniteType ℤ S ∧ IsUnit (2:S) ∧ IsUnit (N:S) ∧
      (∀ u, χ u ∈ S) ∧ Periods S f C₀ ∧ e.over S ∧ s ⊆ S := by
  let g : PVec N × Fin (w+1) → ℂ := fun i => (Pfam₁ w f i.1).coeff i.2.val
  have hs := (((Set.finite_range g).union (Set.finite_range (fun u : ZMod N => χ u))).union
    (e.s.finite_toSet.image e.c)).insert (N:ℂ)⁻¹
  obtain ⟨S,hS,hu⟩ := finite_ring ((hs.insert (2:ℂ)⁻¹).union hs')
  have ht : insert (2:ℂ)⁻¹ (insert (N:ℂ)⁻¹
    ((Set.range g ∪ Set.range (fun u : ZMod N => χ u)) ∪ e.c '' (e.s : Set (Pairs N)))) ⊆ S := fun x hx => hu (.inl hx)
  refine ⟨S,hS,?_,unit_subring N (NeZero.ne N) (ht (.inr (.inl rfl))),
    fun u => ht (.inr (.inr (.inl (.inr ⟨u,rfl⟩)))),h.restrict hN ?_,
    fun i hi => ht (.inr (.inr (.inr ⟨i,hi,rfl⟩))),fun x hx => hu (.inr hx)⟩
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
-- Double.Packet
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
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable [NeZero N] [NeZero d] (hχ : ∀ u, χ u ∈ S)
variable {P₀ : ℕ} {a : ℕ → S}
  (h : Periods S f C₀) (e : Pairing N w C₀) (he : e.over S)
  (hN : 5 ≤ N) [Fact p.Prime] {z₀ : S}
  (hp : (p:ZMod N) = 1) (hn' : p.Coprime N)
  (ha₀ : IsHeckeEigenformAtχ f p z₀.val)
  (hs : IsUnit (z₀^2 - (p:S)^w * (p+1:S)^2)) (hf : f.toCuspForm ≠ 0)
  (ha : ∀ p, P₀ ≤ p → p.Prime → IsHeckeEigenformAtχ f p (a p).val)
  (hc : IsComplexConj c)
include he h hN hp hn' ha₀ hs hf ha hc in
theorem Periods.packet_any (φ : S →+* K) (hd : (d:K) = 0) (hn : N.Coprime d) (hu : p.Coprime d)
    (hg : ∀ p, P₀ ≤ p → p.Prime → p.Coprime (N*d)) :
    Packet (N*d) c P₀ (fun p => φ (a p)) (fun p => φ (factor hχ w p)) := by
  have hv : IsUnit ((φ z₀)^2 - (p:K)^w * (p+1:K)^2) := by
    simpa only [map_add,map_mul,map_sub,map_pow,map_natCast φ,map_one] using hs.map φ
  have hm : ((N*d:ℕ):K) = 0 := by rw [Nat.cast_mul,hd,mul_zero]
  refine ⟨_,detChar hχ w φ hd,h.faith_square e he φ hd hn hN hp hn' hu ha₀ hv (hm:=hm),det_quiet _ _ _ _,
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
-- Unramified.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
open IsLocalRing
variable {N M n p d ℓ : ℕ} {a b : E} {V : ValuationSubring ℂ} {X : PField}
  {σ τ : ℂ ≃+* ℂ} {χ ψ ρ : Gamma1 M →* ℂ}
variable [Fact p.Prime] [CharP (ResidueField V) p]
lemma ResidueFrob.equal_red (hs : ResidueFrob V p σ) (ht : ResidueFrob V p τ)
    (hx : X ∈ arithmeticField) (hn : X ≠ 0) :
    ∃ z : ℂ, Reduces V (constQ z * (expandQ ℂ p (qAct σ X) /
      expandQ ℂ p (qAct τ X))) 1 := by
  obtain ⟨x,_,X',hX,hr⟩ := arith_normalize V hx hn
  have hu := (hs.reduces hr).div (ht.reduces hr) (pow_ne_zero p hX)
  simp only [map_mul,qAct_const,expand_const,div_self (pow_ne_zero p hX)] at hu
  refine ⟨σ x/τ x,?_⟩
  rw [constQ_div,div_mul_div_comm]
  exact hu
variable [NeZero M] [NeZero d]
theorem DetectAt.same (hM : 5 ≤ M) (hd : DetectAt V M d)
    (hs : ResidueFrob V p σ) (ht : ResidueFrob V p τ)
    (hx : FiniteOrder d χ) (hy : FiniteOrder d ψ) (hz : FiniteOrder d ρ)
    (hu : Transport M d σ χ ψ) (hv : Transport M d τ χ ρ) : ψ = ρ := by
  obtain ⟨a,ha,he⟩ := hx.represent (principal_le_column _) (free_column hM)
  obtain ⟨b,_,hb,hs'⟩ := hu.apply (by omega) ha he
  obtain ⟨c,_,hc,ht'⟩ := hv.apply (by omega) ha he
  obtain ⟨X,hX,hn,hx'⟩ := arithmetic_col (by omega) ha hx he
  obtain ⟨z,hz'⟩ := hs.equal_red ht hX hn
  refine hd.eq hy hz hb hc (n:=M*p) ?_ hz'
  rw [div_pow,map_div₀]
  exact ((hs'.transforms hx').grow p).div ((ht'.transforms hx').grow p)
end GLPrime.ModularField
end
end
-- Unramified.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.ModularField GLPrime.CubicTrace
open CongruenceSubgroup
variable {N M n p d ℓ : ℕ} {k : Ω →+* ℂ} {g y c : GQ}
  {A : ClosurePlace} {S : Type} [CommRing S] {a b : ℕ → S}
def Agrees {T : Type*} (f : GQ → T) (p : ℕ) :=
  ∀ A : ClosurePlace, A.valuation (p:Ω) < 1 →
    ∀ g y : GQ, IsFrob A p g → IsFrob A p y → f g = f y
theorem pair_uniform (k : Ω →+* ℂ) (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] (hc : N.Coprime ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∀ (r : ℕ), 0 < r → ∀ hM : 5 ≤ N*ℓ^r,
        Agrees (galois hM (ℓ^r) k) p := by
  obtain ⟨s,hs⟩ := detectAt_all N ℓ hc
  filter_upwards [choose_over k s] with p h _ r hr hM A ha g y hg hy
  obtain ⟨e,he⟩ := exists_comap_intQpBar_eq ha
  obtain ⟨φ,hφ,hV⟩ := h e
  obtain ⟨σ,hσ,hf⟩ := lift_phi k e φ hφ he hg
  obtain ⟨τ,hτ,ht⟩ := lift_phi k e φ hφ he hy
  funext χ
  apply Subtype.ext
  exact (hs _ hV r hr r).same hM hf ht χ.property (galois hM _ k g χ).property
    (galois hM _ k y χ).property (galois_spec hM k g hσ χ) (galois_spec hM k y hτ χ)
theorem action_agrees [NeZero M] [NeZero d] [Finite S] (hM : 5 ≤ M) (hd : (d:S) = 0)
    (h : Agrees (galois hM d k) p) : Agrees (action hM hd k) p := by
  intro A ha g y hg hy
  apply LinearMap.ext
  intro v
  apply test_ext hd
  intro ψ
  rw [action_test,action_test,h A ha g y hg hy]
end GLPrime.GalChar
end
end
-- Unramified.Translate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.ModularField GLPrime.CubicTrace
open CongruenceSubgroup
variable {N M n p d ℓ : ℕ} {k : Ω →+* ℂ} {g y c : GQ}
  {A : ClosurePlace} {S : Type} [CommRing S] {a b : ℕ → S}
variable {W : Type} [AddCommGroup W] [Module S W] {ρ : GQ →* Module.End S W}
  {δ : GQ →* S} {v : W} {t : GQ → S}
def QuietAt {T : Type*} (t : GQ → T) (p : ℕ) :=
  ∀ x z : GQ, Agrees (fun g => t (x*g*z)) p
lemma quietAt_of_relation (hρ : Agrees ρ p) (hδ : Agrees δ p)
    (hv : Faith S v) (h : ∀ g, Frobenius ρ δ v g (t g)) :
    QuietAt t p := by
  intro x z A ha g y hg hy
  have he := hρ A ha g y hg hy
  have hf : ρ g⁻¹ = ρ y⁻¹ := by
    apply ((Group.isUnit g).map ρ).mul_left_cancel
    rw [← map_mul,mul_inv_cancel,map_one,he,← map_mul,mul_inv_cancel,map_one]
  have hh := hδ A ha g y hg hy
  apply hv
  change t (x*g*z) • v = t (x*y*z) • v
  rw [← (h _).relation.self,← (h _).relation.self]
  simp only [mul_inv_rev,map_mul,he,hf,hh]
end GLPrime.GalChar
end
end
-- Adic.Trace
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.CubicTrace
variable {R : Type} [CommRing R] {N P M p d ℓ n m : ℕ} {g y c : GQ}
  {a b : ℕ → R} {k : Ω →+* ℂ}
structure PrimeTrace (c : GQ) (P : ℕ) (a b : ℕ → R) where
  t : GQ → R
  δ : GQ →* R
  law : Law t δ
  near : ∀ g, ∀ᶠ y in 𝓝 g, t y = t g
  stable : Quiet δ
  odd : δ c = -1
  primes : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime] (g : GQ), Arithmetic p g →
    t g = a p ∧ δ g = b p
  unramified : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], QuietAt t p
theorem Packet.trace [NeZero M] [NeZero d] [Finite R]
    (hp : Packet M c P a b) (hM : 5 ≤ M) (k : Ω →+* ℂ) (hd : (d:R) = 0)
    (hu : IsUnit (2:R))
    (ht : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime] (g : GQ),
      Arithmetic p g → Correspondence k M d p g)
    (hi : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], Agrees (ModularField.galois hM d k) p) :
    Nonempty (PrimeTrace c P a b) := by
  obtain ⟨v,δ,hv,hδ,hcδ,h⟩ := hp
  let τ := action hM hd k
  have hτ : Quiet τ := action_open hM hd k
  have he (p : ℕ) (hn : P ≤ p) [Fact p.Prime] (g : GQ) (hg : Arithmetic p g) :
      Frobenius τ δ v g (a p) := by
    obtain ⟨⟨t,ha,hb⟩,hl⟩ := h p hn
    exact ha.all_conjugates hM hd k δ (ht p hn) hg ((hl g hg).trans hb)
  have hy : Dense {g | ∃ y, Frobenius τ δ v g y ∧ (g ∉ (⊤ : Subgroup GQ) → y^2 = δ g)} := by
    apply dense_arithmetic
    filter_upwards [eventually_ge_atTop P] with p hn _ g hg
    exact ⟨a p,he p hn g hg,fun h' => (h' (Subgroup.mem_top _)).elim⟩
  choose t h₁ _ using from_dense hτ hδ (by simp) hy
  refine ⟨⟨t,δ,Relation.law hv hu (fun g => (h₁ g).relation),?_,hδ,hcδ,?_,?_⟩⟩
  · intro g
    have hi := (continuous_inv.tendsto g).eventually (hτ.at_point g⁻¹)
    filter_upwards [hτ.at_point g,hδ.at_point g,hi] with y hy hd hi'
    exact (frob_congr (h₁ y) hy hi' hd).relation.unique hv (h₁ g).relation
  · intro p hn _ g hg
    exact ⟨(h₁ g).relation.unique hv (he p hn g hg).relation,(h p hn).2 g hg⟩
  · intro p hn _
    have ha : Agrees τ p := action_agrees hM hd (hi p hn)
    have hb : Agrees δ p := by
      intro A ha g y hg hy
      exact ((h p hn).2 g ⟨A,ha,hg⟩).trans ((h p hn).2 y ⟨A,ha,hy⟩).symm
    exact quietAt_of_relation ha hb hv h₁
end GLPrime.GalChar
end
end
-- Adic.Limits
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.CubicTrace
variable {R : Type} [CommRing R] {N P M p d ℓ n m : ℕ} {g y c : GQ}
  {a b : ℕ → R} {k : Ω →+* ℂ}
variable [Fact ℓ.Prime]
open PadicInt (toZModPow)
lemma precision_ext {x y : ℤ_[ℓ]} (h : ∀ n : ℕ, 0 < n → toZModPow n x = toZModPow n y) :
    x = y := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  by_cases hn : 0 < n
  · exact h _ hn
  have he : n = 0 := by omega
  subst n
  haveI : Subsingleton (ZMod (ℓ^0)) := by rw [pow_zero];infer_instance
  exact Subsingleton.elim _ _
lemma precision_near (n : ℕ) (x : ℤ_[ℓ]) :
    ∀ᶠ y in 𝓝 x, toZModPow n y = toZModPow n x := by
  have : 0 < (ℓ:ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  filter_upwards [Metric.ball_mem_nhds x (show 0 < (ℓ:ℝ)^(-(n:ℤ)) by positivity)] with y hy
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow,← dist_eq_norm]
  exact (Metric.mem_ball.mp hy).le
lemma lift_near (u : ∀ n : ℕ, 0 < n → GQ → ZMod (ℓ^n))
    (hu : ∀ n hn g, ∀ᶠ y in 𝓝 g, u n hn y = u n hn g)
    (hd : Dense {g | ∃ x : ℤ_[ℓ], ∀ n hn, toZModPow n x = u n hn g}) :
    ∃ t : GQ → ℤ_[ℓ], Continuous t ∧ ∀ n hn g, toZModPow n (t g) = u n hn g := by
  let E : Set (GQ × ℤ_[ℓ]) := {z | ∀ n hn, toZModPow n z.2 = u n hn z.1}
  have hc : IsClosed E := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    rintro ⟨g,x⟩ hx
    change ¬ (∀ n hn, toZModPow n x = u n hn g) at hx
    push_neg at hx
    obtain ⟨n,hn,he⟩ := hx
    change ∀ᶠ z in 𝓝 (g,x), z ∈ Eᶜ
    filter_upwards [(continuous_fst.tendsto (g,x)).eventually (hu n hn g),
      (continuous_snd.tendsto (g,x)).eventually (precision_near n x)] with z h₁ h₂
    exact fun h => he (h₂.symm.trans ((h n hn).trans h₁))
  have hm (g) : ∃ x : ℤ_[ℓ], (g,x) ∈ E := by
    have ht : g ∈ Prod.fst '' E := by
      refine closure_minimal ?_ (isClosedMap_fst_of_compactSpace E hc) (hd g)
      rintro g ⟨x,hx⟩
      exact ⟨(g,x),hx,rfl⟩
    obtain ⟨⟨y,x⟩,hy,rfl⟩ := ht
    exact ⟨x,hy⟩
  choose t ht using hm
  refine ⟨t,?_,fun n hn g => ht g n hn⟩
  rw [continuous_iff_isClosed]
  intro s hs
  have he : t ⁻¹' s = Prod.fst '' (E ∩ Prod.snd ⁻¹' s) := by
    ext g
    constructor
    · exact fun h => ⟨(g,t g),⟨ht g,h⟩,rfl⟩
    rintro ⟨⟨y,x⟩,⟨hy,hx⟩,rfl⟩
    have hy' : t y = x := precision_ext fun n hn => (ht y n hn).trans (hy n hn).symm
    change t y ∈ s
    rw [hy']
    exact hx
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hc.inter (hs.preimage continuous_snd))
end GLPrime.GalChar
end
end
-- Adic.Together
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.CubicTrace
variable {R : Type} [CommRing R] {N P M p d ℓ n m : ℕ} {g y c : GQ}
  {a b : ℕ → R} {k : Ω →+* ℂ}
variable [Fact ℓ.Prime]
open PadicInt (toZModPow)
structure AdicTrace (ℓ : ℕ) [Fact ℓ.Prime] (c : GQ) (P : ℕ) (a b : ℕ → ℤ_[ℓ]) where
  t : GQ → ℤ_[ℓ]
  δ : GQ →* ℤ_[ℓ]
  law : Law t δ
  cont : Continuous t
  cont_det : Continuous δ
  odd : δ c = -1
  primes : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime] (g : GQ), Arithmetic p g →
    t g = a p ∧ δ g = b p
  unramified : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], QuietAt t p
theorem assemble {a b : ℕ → ℤ_[ℓ]} (hu : IsUnit (2:ℤ_[ℓ]))
    (v : ∀ n : ℕ, 0 < n → PrimeTrace c P (fun p => toZModPow n (a p))
      (fun p => toZModPow n (b p))) : Nonempty (AdicTrace ℓ c P a b) := by
  obtain ⟨t,hc,ht⟩ := lift_near (ℓ:=ℓ) (fun n hn => (v n hn).t)
    (fun n hn => (v n hn).near) (by
      apply dense_arithmetic
      filter_upwards [eventually_ge_atTop P] with p hp h g hg
      exact ⟨a p,fun n hn => ((v n hn).primes p hp g hg).1.symm⟩)
  obtain ⟨d,hd,he⟩ := lift_near (ℓ:=ℓ) (fun n hn => (v n hn).δ)
    (fun n hn => (v n hn).stable.at_point) (by
      apply dense_arithmetic
      filter_upwards [eventually_ge_atTop P] with p hp h g hg
      exact ⟨b p,fun n hn => ((v n hn).primes p hp g hg).2.symm⟩)
  let δ : GQ →* ℤ_[ℓ] := {
    toFun := d
    map_one' := precision_ext fun n hn => by rw [he n hn,map_one,map_one]
    map_mul' := fun x y => precision_ext fun n hn => by
      rw [map_mul,he n hn,he n hn,he n hn,map_mul] }
  refine ⟨⟨t,δ,⟨hu,?_,?_,?_⟩,hc,hd,?_,?_,?_⟩⟩
  · exact precision_ext fun n hn => by rw [ht n hn,(v n hn).law.one,map_ofNat]
  · intro x y
    exact precision_ext fun n hn => by rw [ht n hn,ht n hn,(v n hn).law.central x y]
  · intro x y
    change t x * t y = t (x * y) + d y * t (x * y⁻¹)
    exact precision_ext fun n hn => by
      simp only [map_mul,map_add,ht n hn,he n hn,(v n hn).law.product]
  · change d c = -1
    exact precision_ext fun n hn => by rw [he n hn,(v n hn).odd,map_neg,map_one]
  · intro p hp _ g hg
    exact ⟨precision_ext fun n hn => (ht n hn g).trans ((v n hn).primes p hp g hg).1,
      precision_ext fun n hn => (he n hn g).trans ((v n hn).primes p hp g hg).2⟩
  · intro p hp _ x z A ha g y hg hy
    apply precision_ext
    intro n hn
    exact (ht n hn _).trans (((v n hn).unramified p hp x z A ha g y hg hy).trans
      (ht n hn _).symm)
end GLPrime.GalChar
end
end
-- Adic.Towers
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.CubicTrace
variable {R : Type} [CommRing R] {N P M p d ℓ n m : ℕ} {g y c : GQ}
  {a b : ℕ → R} {k : Ω →+* ℂ}
variable [Fact ℓ.Prime] [NeZero N]
open PadicInt (toZModPow)
theorem integral_tower {a b : ℕ → ℤ_[ℓ]} (hN : 5 ≤ N) (hu : IsUnit (2:ℤ_[ℓ]))
    (hc : N.Coprime ℓ)
    (h : ∀ n : ℕ, 0 < n → Packet (N*ℓ^n) c P (fun p => toZModPow n (a p))
      (fun p => toZModPow n (b p))) :
    ∃ P' ≥ P, Nonempty (AdicTrace ℓ c P' a b) := by
  let k : Ω →+* ℂ := Classical.ofNonempty
  obtain ⟨P',hP'⟩ := eventually_atTop.1 (((uniform_hecke k N ℓ hc).and
    (pair_uniform k N ℓ hc)).and (eventually_ge_atTop P))
  have hP := (hP' _ le_rfl).2
  refine ⟨P',hP,?_⟩
  have hv (n : ℕ) (hn : 0 < n) :
      Nonempty (PrimeTrace c P' (fun p => toZModPow n (a p)) (fun p => toZModPow n (b p))) := by
    have hM : 5 ≤ N*ℓ^n := hN.trans (Nat.le_mul_of_pos_right N (pow_pos (NeZero.pos ℓ) _))
    have hu' : IsUnit (2 : ZMod (ℓ^n)) := by simpa only [map_ofNat] using hu.map (toZModPow n)
    exact ((h n hn).mono hP).trace hM k (ZMod.natCast_self (ℓ^n)) hu'
      (fun p hp _ g hg => (hP' _ hp).1.1 g hg n hn n)
      (fun p hp _ => (hP' _ hp).1.2 n hn hM)
  exact assemble hu (fun n hn => Classical.choice (hv n hn))
end GLPrime.GalChar
end
end
-- Double.AtPrime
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
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable [NeZero N] (hχ : ∀ u, χ u ∈ S)
variable {P₀ : ℕ} {a : ℕ → S}
  (h : Periods S f C₀) (e : Pairing N w C₀) (he : e.over S)
  (hN : 5 ≤ N) [Fact p.Prime] {z₀ : S}
  (hp : (p:ZMod N) = 1) (hn' : p.Coprime N)
  (ha₀ : IsHeckeEigenformAtχ f p z₀.val)
  (hs : IsUnit (z₀^2 - (p:S)^w * (p+1:S)^2)) (hf : f.toCuspForm ≠ 0)
  (ha : ∀ p, P₀ ≤ p → p.Prime → IsHeckeEigenformAtχ f p (a p).val)
  (hc : IsComplexConj c)
variable [Fact ℓ.Prime]
open PadicInt (toZModPow)
include he h hN hp hn' ha₀ hs hf ha hc in
theorem Periods.adic (φ : S →+* ℤ_[ℓ]) (h₂ : IsUnit (2:S))
    (hl : N.Coprime ℓ) (hpℓ : p.Coprime ℓ)
    (hg : ∀ p, P₀ ≤ p → p.Prime → p.Coprime N ∧ p.Coprime ℓ) :
    ∃ P' ≥ P₀, Nonempty (AdicTrace ℓ c P' (fun p => φ (a p)) (fun p => φ (factor hχ w p))) := by
  have hu : IsUnit (2:ℤ_[ℓ]) := by simpa only [map_ofNat] using h₂.map φ
  refine integral_tower hN hu hl (fun r _ => ?_)
  exact h.packet_any hχ e he hN hp hn' ha₀ hs hf ha hc ((toZModPow r).comp φ)
    (ZMod.natCast_self (ℓ^r)) (hl.pow_right r) (hpℓ.pow_right r)
    (fun q hq hq' => (hg q hq hq').1.mul_right ((hg q hq hq').2.pow_right r))
end GLPrime.Eich
end
end
-- Double.Lattice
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
namespace Pairing
variable [NeZero N] (h : Periods S f C₀) (e : Pairing N w C₀)
  {L : Submodule ℤ ℂ} {a b : ℂ}
def Allowed (e : Pairing N w C₀) (L : Submodule ℤ ℂ) (a : ℂ) :=
  ∃ P ∈ degreeLT ℂ (w+1), ∀ i ∈ e.s, ∀ A : Gamma1 N, ∀ B : Mat2,
    e.c i * (a * slice w B (C₀ A.val) +
      (slice w (A.val.val * B) P - slice w B P)) ∈ L
include h in
lemma integral_values : ∃ L : Submodule ℤ ℂ, L.FG ∧ e.Allowed L 1 := by
  obtain ⟨s,hs,hg⟩ := Group.fg_iff.mp (ModularField.fg_sub (Gamma1 N))
  letI := hg.fintype
  let u : (↥(e.s) × ↥s × Fin (w+1)) → ℂ :=
    fun x => e.c x.1.val * (C₀ x.2.1.val.val).coeff x.2.2.val
  let L := Submodule.span ℤ (Set.range u)
  refine ⟨L,Submodule.fg_span (Set.finite_range u),0,zero_mem _,fun i hi A U => ?_⟩
  simp only [map_zero,one_mul,sub_zero,add_zero]
  revert U
  have hA : A ∈ Subgroup.closure s := by rw [hs];trivial
  induction hA using Subgroup.closure_induction with
  | mem x hx =>
    intro U
    rw [slice_sum,Finset.mul_sum]
    refine L.sum_mem (fun j hj => ?_)
    rw [← mul_assoc,mul_comm _ ((mono w j U:ℤ):ℂ),← zsmul_eq_mul]
    exact L.smul_mem _ (Submodule.subset_span
      ⟨(⟨i,hi⟩,⟨x,hx⟩,⟨j,mem_range.mp hj⟩),rfl⟩)
  | one =>
    intro U
    rw [Subgroup.coe_one,h.ident,map_zero,mul_zero]
    exact zero_mem _
  | mul x y _ _ hx hy =>
    intro U
    rw [Subgroup.coe_mul,h.law x.property,map_add,slice_act,mul_add]
    exact add_mem (hx _) (hy _)
  | inv x _ hx =>
    intro U
    have ht := h.law x.property x.val⁻¹
    rw [mul_inv_cancel,h.ident] at ht
    rw [Subgroup.coe_inv,eq_neg_of_add_eq_zero_right ht.symm,map_neg,slice_act,mul_neg]
    exact neg_mem (hx _)
omit [NeZero N] in
lemma Allowed.mem {e : Pairing N w C₀} (ha : e.Allowed L a) : a ∈ L := by
  obtain ⟨P,hP,hh⟩ := ha
  have he : ∑ i ∈ e.s, e.c i * (a * value w C₀ i + diff w i P) = a := by
    simp_rw [mul_add,mul_left_comm _ a,Finset.sum_add_distrib,← Finset.mul_sum,e.norm,e.kill P hP,
      mul_one,add_zero]
  rw [← he]
  exact L.sum_mem fun i hi => hh i hi i.1 i.2.val.val
end Pairing
end GLPrime.Eich
end
end
-- Double.Transfer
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
namespace Pairing
variable [NeZero N] (h : Periods S f C₀) (e : Pairing N w C₀)
  {L : Submodule ℤ ℂ} {a b : ℂ}
variable [Fact p.Prime] {B₀ : Gamma0 N} {A₀ : Gamma1 N}
  {T₀ : Option (ZMod p) → Gamma1 N}
omit [NeZero N] in
lemma commute_diff (ht : Covers J B₀ A₀ T₀) (U : Mat2) (P : ℂ[X]) :
    (∑ t, (slice w ((T₀ t).val.val *
      (corrected J B₀.val (indexPerm p A₀.val t) * U)) P -
      slice w (corrected J B₀.val (indexPerm p A₀.val t) * U) P)) =
    slice w (A₀.val.val * U) (∑ t, polyActW w (corrected J B₀.val t) P) -
      slice w U (∑ t, polyActW w (corrected J B₀.val t) P) := by
  have hl (t) : (T₀ t).val.val * (corrected J B₀.val (indexPerm p A₀.val t) * U) =
      corrected J B₀.val t * (A₀.val.val * U) := by
    rw [← Matrix.mul_assoc,← ht t,Matrix.mul_assoc]
  have ho := Equiv.sum_comp (indexPerm p A₀.val)
    (fun t => slice w (corrected J B₀.val t * U) P)
  simp only [hl,Finset.sum_sub_distrib,map_sum,slice_act]
  rw [ho]
include h in
lemma transfer (hN : 5 ≤ N) (hp : p.Coprime N) (ha : IsHeckeEigenformAtχ f p a)
    (hb : e.Allowed L b) : e.Allowed L (a*b) := by
  obtain ⟨P,hP,hh⟩ := hb
  obtain ⟨B,hB⟩ := ModularField.base_exists hp
  obtain ⟨J,hJ⟩ := ModularField.lift_exists hp
  let j := ModularField.mulLift N J
  let Q := ∑ t, polyActW w (corrected j B.val t) P
  refine ⟨b • correction w j (C₀ B.val) + Q,add_mem
    (Submodule.smul_mem _ _ (polyActW_mem _ _ _))
    (Submodule.sum_mem _ (fun _ _ => polyActW_mem _ _ _)),fun i hi A U => ?_⟩
  obtain ⟨T,hT⟩ := covers_exists hJ hB A
  have ht := L.sum_mem (t:=Finset.univ) (fun t _ =>
    hh i hi (T t) (corrected j B.val (indexPerm p A.val t) * U))
  have hd := commute_diff (w:=w) hT U P
  have he := congrArg (slice w U) (h.hecke hN (dvd_refl _) hp ha hJ hB hT)
  simp only [map_sum,slice_act,map_smul,smul_eq_mul,map_add,map_sub] at he
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at ht
  have hj : ModularField.mulLift N J = j := rfl
  rw [hj] at hd he
  rw [he,hd] at ht
  unfold Q
  simp only [map_smul,smul_eq_mul,map_add]
  convert ht using 1
  ring
end Pairing
end GLPrime.Eich
end
end
-- Double.Finite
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
variable [NeZero N]
def goodValues (f : NebentypusCuspForm N ((w:ℤ)+2) χ) : Set ℂ :=
  { a | ∃ p : ℕ, p.Prime ∧ p.Coprime N ∧ IsHeckeEigenformAtχ f p a }
theorem Pairing.finite (h : Periods S f C₀) (e : Pairing N w C₀) (hN : 5 ≤ N) :
    Module.Finite ℤ (Algebra.adjoin ℤ (goodValues f)) := by
  obtain ⟨L,hl,h₁⟩ := e.integral_values h
  suffices ht : (Algebra.adjoin ℤ (goodValues f)).toSubmodule.FG from
    Module.Finite.iff_fg.mpr ht
  apply hl.of_le
  rw [Algebra.adjoin_eq_span,Submodule.span_le]
  intro a ha
  apply Pairing.Allowed.mem (e:=e)
  change a ∈ Submonoid.closure (goodValues f) at ha
  induction ha using Submonoid.closure_induction_left with
  | one => exact h₁
  | mul_left a ha b _ hb =>
    obtain ⟨p,hp,hc,he⟩ := ha
    letI : Fact p.Prime := ⟨hp⟩
    exact e.transfer h hN hc he hb
end GLPrime.Eich
end
end
-- FieldLift.Schur
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Specialize
open Polynomial
variable {p ℓ n m : ℕ} {a x y b : ℤ} {P Q : ℤ[X]}
lemma avoid (hP : P.natDegree ≠ 0) (ha : a ≠ 0) (x b : ℤ) :
    ∃ t : ℤ, P.eval (x + a*t) ≠ 0 ∧ P.eval (x + a*t) ≠ b ∧ P.eval (x + a*t) ≠ -b := by
  have ht : Function.Injective (fun t : ℤ => x + a*t) :=
    fun _ _ h => mul_left_cancel₀ ha (add_left_cancel h)
  letI := Polynomial.tendstoCofinite_of_natDegree_ne_zero P hP
  have hh := TendstoCofinite.tendsto_cofinite P.eval
  exact ((hh.comp ht.tendsto_cofinite).eventually ((eventually_cofinite_ne 0).and
    ((eventually_cofinite_ne b).and (eventually_cofinite_ne (-b))))).exists
lemma large_divisor (hP : P.natDegree ≠ 0) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ y : ℤ, (p:ℤ) ∣ P.eval y := by
  obtain ⟨t,ht,_⟩ := avoid hP one_ne_zero 0 0
  let x := (0:ℤ)+1*t
  have hx : P.eval x ≠ 0 := ht
  have hf : (B.factorial:ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero B
  obtain ⟨r,h₁,h₂,h₃⟩ := avoid hP (mul_ne_zero hx hf) x (P.eval x)
  let y := x + P.eval x * (B.factorial:ℤ)*r
  obtain ⟨s,hs⟩ := Polynomial.sub_dvd_eval_sub y x P
  let c := 1+(B.factorial:ℤ)*r*s
  have he : P.eval y = P.eval x * c := by
    have hu : y-x = P.eval x * (B.factorial:ℤ)*r := by unfold y; ring
    rw [hu] at hs
    unfold c
    linear_combination hs
  have hm : c.natAbs ≠ 1 := by
    intro h
    have : c = 1 ∨ c = -1 := by omega
    rcases this with h|h
    · exact h₂ (by change P.eval y = _;rw [he,h,mul_one])
    exact h₃ (by change P.eval y = _;rw [he,h,mul_neg_one])
  obtain ⟨p,hp,hc⟩ := Nat.exists_prime_and_dvd hm
  have hd := Int.natCast_dvd.mpr hc
  refine ⟨p,?_,hp,y,by rw [he];exact dvd_mul_of_dvd_right hd _⟩
  by_contra! hv
  have hv' := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hv)
  have hz : (p:ℤ) ∣ 1 := by
    simpa [c] using dvd_sub hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv' r) s)
  exact hp.not_dvd_one (by exact_mod_cast hz)
end GLPrime.Specialize
end
end
-- FieldLift.Simple
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Specialize
open Polynomial
variable {p ℓ n m : ℕ} {a x y b : ℤ} {P Q : ℤ[X]}
lemma separates (hP : P.natDegree ≠ 0)
    (h : (P.map (algebraMap ℤ ℚ)).Separable) :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ p : ℕ, ∀ x : ℤ, (p:ℤ) ∣ P.eval x →
      (p:ℤ) ∣ P.derivative.eval x → (p:ℤ) ∣ z := by
  rw [separable_def,derivative_map] at h
  have hv := resultant_ne_zero _ _ h
  rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),resultant_map_map] at hv
  obtain ⟨A,B,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P P.derivative le_rfl le_rfl
    (Or.inl hP)
  refine ⟨P.resultant P.derivative,fun h => hv (by rw [h,map_zero]),fun p x hx hy => ?_⟩
  have he' := congrArg (eval x) he
  rw [eval_add,eval_C,eval_mul,eval_mul] at he'
  rw [← he']
  exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)
lemma simple_root (hP : P.natDegree ≠ 0) (h : (P.map (algebraMap ℤ ℚ)).Separable)
    (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ x : ℤ, (p:ℤ) ∣ P.eval x ∧ ¬ (p:ℤ) ∣ P.derivative.eval x := by
  obtain ⟨z,hz,hz'⟩ := separates hP h
  obtain ⟨p,hb,hp,x,he⟩ := large_divisor hP (B+z.natAbs)
  refine ⟨p,by omega,hp,x,he,fun hd => ?_⟩
  have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp (hz' p x he hd))
  omega
lemma padic_root [Fact p.Prime] (ha : (p:ℤ) ∣ P.eval x) (hb : ¬ (p:ℤ) ∣ P.derivative.eval x) :
    ∃ z : ℤ_[p], P.aeval z = 0 := by
  have he (A : ℤ[X]) : A.aeval (x:ℤ_[p]) = ((A.eval x:ℤ):ℤ_[p]) := by
    change A.aeval (algebraMap ℤ ℤ_[p] x) = algebraMap ℤ ℤ_[p] (A.eval x)
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  have hu : ‖P.derivative.aeval (x:ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (by
      rw [he,PadicInt.norm_int_lt_one_iff_dvd]
      exact hb))
  have ht : ‖P.aeval (x:ℤ_[p])‖ < ‖P.derivative.aeval (x:ℤ_[p])‖^2 := by
    rw [hu,one_pow,he,PadicInt.norm_int_lt_one_iff_dvd]
    exact ha
  obtain ⟨z,hz,_⟩ := hensels_lemma ht
  exact ⟨z,hz⟩
end GLPrime.Specialize
end
end
-- FieldLift.Denominator
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Specialize
open Polynomial
variable {p ℓ n m : ℕ} {a x y b : ℤ} {P Q : ℤ[X]}
open IsLocalization
variable {F : ℚ[X]} {a₀ : ℚ}
lemma separable_mul (ha : a₀ ≠ 0) (h : F.Separable) :
    (C a₀ * F).Separable := by
  rw [separable_def,derivative_C_mul]
  obtain ⟨A,B,h⟩ := (separable_def F).mp h
  refine ⟨C a₀⁻¹ * A,C a₀⁻¹ * B,?_⟩
  calc
    _ = (C a₀⁻¹ * C a₀) * (A*F+B*F.derivative) := by ring
    _ = 1 := by rw [← C_mul,inv_mul_cancel₀ ha,h,C_1,mul_one]
lemma rational_to_integral (hf : F.natDegree ≠ 0) (h : F.Separable) :
    ∃ P : ℤ[X], P.natDegree ≠ 0 ∧ (P.map (algebraMap ℤ ℚ)).Separable ∧
      ∃ a : ℚ, a ≠ 0 ∧ P.map (algebraMap ℤ ℚ) = C a * F := by
  let P := integerNormalization (nonZeroDivisors ℤ) F
  obtain ⟨b,hb,he⟩ := integerNormalization_spec (nonZeroDivisors ℤ) F
  have hu : algebraMap ℤ ℚ b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  rw [← algebraMap_smul ℚ,smul_eq_C_mul] at he
  refine ⟨P,?_,?_,_,hu,he⟩
  · rw [← natDegree_map_eq_of_injective (p:=P) (FaithfulSMul.algebraMap_injective ℤ ℚ)]
    unfold P
    rw [he,natDegree_C_mul hu]
    exact hf
  · unfold P
    rw [he]
    exact separable_mul hu h
lemma root_transfer [Fact p.Prime] {z : ℤ_[p]} (ha : a₀ ≠ 0)
    (he : P.map (algebraMap ℤ ℚ) = C a₀ * F)
    (hz : P.aeval z = 0) : F.aeval (z:ℚ_[p]) = 0 := by
  have hm : (algebraMap ℚ ℚ_[p]).comp (algebraMap ℤ ℚ) =
      (algebraMap ℤ_[p] ℚ_[p]).comp (algebraMap ℤ ℤ_[p]) :=
    Subsingleton.elim _ _
  have hu := map_aeval_eq_aeval_map hm P z
  rw [hz,map_zero,he,map_mul,aeval_C] at hu
  exact (mul_eq_zero.mp hu.symm).resolve_left ((map_ne_zero_iff _ (algebraMap ℚ ℚ_[p]).injective).mpr ha)
lemma padic_embedding (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] (B : ℕ) :
    ∃ p : ℕ, B < p ∧ ∃ hp : Fact p.Prime, Nonempty (K →ₐ[ℚ] ℚ_[p]) := by
  let e := Field.powerBasisOfFiniteOfSeparable ℚ K
  have hf := Algebra.IsIntegral.isIntegral (R:=ℚ) e.gen
  have hs : (minpoly ℚ e.gen).Separable := (minpoly.irreducible hf).separable
  obtain ⟨P,hP,h',a,ha,he⟩ := rational_to_integral (minpoly.natDegree_pos hf).ne' hs
  obtain ⟨p,hb,hp,x,hx,hx'⟩ := simple_root hP h' B
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := padic_root hx hx'
  exact ⟨p,hb,inferInstance,⟨e.lift (z:ℚ_[p]) (root_transfer ha he hz)⟩⟩
end GLPrime.Specialize
end
end
-- FieldLift.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Specialize
open Polynomial
variable {p ℓ n m : ℕ} {a x y b : ℤ} {P Q : ℤ[X]}
variable {S : Subring ℂ}
open Algebra
lemma generated (s : Finset S) (hs : adjoin ℤ (s:Set S) = ⊤)
    (R : Subring ℂ) (h : ∀ x ∈ s, S.subtype x ∈ R) : S ≤ R := by
  intro x hx
  let y : S := ⟨x,hx⟩
  have hy : y ∈ adjoin ℤ (s:Set S) := by rw [hs];trivial
  change S.subtype y ∈ R
  clear_value y
  induction hy using Algebra.adjoin_induction with
  | mem z hz => exact h z hz
  | algebraMap r =>
    change S.subtype (r:S) ∈ R
    rw [map_intCast]
    exact intCast_mem _ _
  | add x y _ _ hx hy => rw [map_add];exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul];exact mul_mem hx hy
theorem number_field (s : Finset S) (hs : adjoin ℤ (s:Set S) = ⊤) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K),
      Nonempty (S →+* K) := by
  let A := adjoin ℚ (S.subtype '' (s : Set S))
  have hf : FiniteType ℚ A := FiniteType.adjoin_of_finite (R:=ℚ) (s.finite_toSet.image S.subtype)
  have h : S ≤ A.toSubring :=
    generated s hs _ fun x hx => subset_adjoin ⟨x,hx,rfl⟩
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  let K := A ⧸ I
  letI : Field K := Ideal.Quotient.field I
  have hd : FiniteDimensional ℚ K := finite_of_finite_type_of_isJacobsonRing ℚ K
  exact ⟨K,inferInstance,inferInstance,hd,⟨(Ideal.Quotient.mk I).comp (Subring.inclusion h)⟩⟩
end GLPrime.Specialize
end
end
-- FieldLift.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Specialize
open Polynomial
variable {p ℓ n m : ℕ} {a x y b : ℤ} {P Q : ℤ[X]}
variable {S : Subring ℂ}
variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
lemma integral_norm [Fact p.Prime] {z : ℚ_[p]} (h : IsIntegral ℤ z) : ‖z‖ ≤ 1 := by
  have he : IsIntegral ℤ_[p] z := h.tower_top
  obtain ⟨t,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp he
  rw [PadicInt.algebraMap_apply,PadicInt.norm_coe]
  exact PadicInt.norm_le_one _
omit [FiniteDimensional ℚ K] in
lemma clear_norm [Fact p.Prime] (φ : K →ₐ[ℚ] ℚ_[p]) (z : K) (ha : a ≠ 0)
    (hp : a.natAbs < p) (h : IsIntegral ℤ (a • z)) : ‖φ z‖ ≤ 1 := by
  have he : IsIntegral ℤ (φ (a • z)) := h.map φ.toRingHom.toIntAlgHom
  have hu : ‖(a:ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_intCast,PadicInt.norm_coe]
    apply le_antisymm (PadicInt.norm_le_one _)
    rw [← not_lt,PadicInt.norm_intCast_lt_one_iff,Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha) hp
  have hv := integral_norm he
  rw [map_zsmul,zsmul_eq_mul,norm_mul,hu,one_mul] at hv
  exact hv
lemma bounded_map [Fact p.Prime] (φ : S →+* ℚ_[p]) (s : Finset S)
    (hs : Algebra.adjoin ℤ (s:Set S) = ⊤) (h : ∀ z ∈ s, ‖φ z‖ ≤ 1) :
    Nonempty (S →+* ℤ_[p]) := by
  have ht : ∀ z : S, φ z ∈ PadicInt.subring p := by
    intro z
    have hz : z ∈ Algebra.adjoin ℤ (s:Set S) := by rw [hs];trivial
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact h z hz
    | algebraMap r =>
      change φ (r:S) ∈ PadicInt.subring p
      rw [map_intCast]
      exact intCast_mem _ _
    | add x y _ _ hx hy => rw [map_add];exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul];exact mul_mem hx hy
  exact ⟨φ.codRestrict (PadicInt.subring p) ht⟩
theorem choose_map [hS : Algebra.FiniteType ℤ S] (B : ℕ) :
    ∃ p : ℕ, B < p ∧ ∃ hp : Fact p.Prime, Nonempty (S →+* ℤ_[p]) := by
  obtain ⟨s,hs⟩ := hS.out
  obtain ⟨K,hK,hQ,hf,⟨φ⟩⟩ := number_field s hs
  letI : Algebra.IsAlgebraic ℤ K :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsAlgebraic.of_finite ℚ x)⟩
  obtain ⟨a,ha,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (s.image φ)
  obtain ⟨p,hb,hp,⟨ψ⟩⟩ := padic_embedding K (B+a.natAbs)
  refine ⟨p,by omega,hp,bounded_map (ψ.toRingHom.comp φ) s hs (fun z hz => ?_)⟩
  exact clear_norm ψ (φ z) ha (by omega) (h _ (mem_image_of_mem φ hz))
end GLPrime.Specialize
end
end
-- FieldLift.Fraction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Specialize
open Polynomial
variable {p ℓ n m : ℕ} {a x y b : ℤ} {P Q : ℤ[X]}
variable {A : Type} [CommRing A] [IsDomain A] [CharZero A] [Module.Finite ℤ A]
lemma fraction_localization :
    IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) (FractionRing A) := by
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  have h₁ : M ≤ nonZeroDivisors A := by
    rintro x ⟨z,hz,rfl⟩
    apply mem_nonZeroDivisors_of_ne_zero
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ A)).mpr
      (nonZeroDivisors.ne_zero hz)
  have h₂ : ∀ x ∈ nonZeroDivisors A, ∃ m ∈ M, x ∣ m := by
    intro x hx
    obtain ⟨z,hz,h⟩ := (Algebra.IsAlgebraic.isAlgebraic (R:=ℤ) x).exists_ne_zero_dvd hx
    exact ⟨_,⟨z,mem_nonZeroDivisors_of_ne_zero hz,rfl⟩,h⟩
  exact (IsLocalization.iff_of_le_of_exists_dvd M (nonZeroDivisors A) h₁ h₂).mpr
    (inferInstance : IsFractionRing A (FractionRing A))
lemma int_tower (D E : Type) [CommRing D] [CommRing E] [Algebra D E] : IsScalarTower ℤ D E := by
  constructor
  intro r x y
  rw [Algebra.smul_def (r • x) y, Algebra.smul_def x y,map_zsmul,smul_mul_assoc]
lemma finite_fraction : NumberField (FractionRing A) := by
  letI : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) (FractionRing A) :=
    fraction_localization
  letI : FiniteDimensional ℚ (FractionRing A) :=
    @Module.Finite.of_isLocalization ℤ A ℚ (FractionRing A)
      _ _ _ _ _ _ _ _ _ _
      (IsScalarTower.of_algebraMap_eq' (R:=ℤ) (S:=ℚ) (A:=FractionRing A)
        (Subsingleton.elim _ _)) (nonZeroDivisors ℤ) _ _ _
  exact {}
omit [CharZero A] in
lemma faithful {K : Type} [Field K] [CharZero K] (φ : A →+* K) : Function.Injective φ := by
  letI : Algebra A K := φ.toAlgebra
  exact Algebra.IsAlgebraic.injective_tower_top A (FaithfulSMul.algebraMap_injective ℤ K)
end GLPrime.Specialize
end
end
-- Attach.Order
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
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable {q P₀ : ℕ} 
variable [NeZero N]
lemma chi_integral (χ : DirichletCharacter ℂ N) (x : ZMod N) : IsIntegral ℤ (χ x) := by
  by_cases hu : IsUnit x
  · have h : x ^ Fintype.card (ZMod N)ˣ = 1 :=
      by rw [← Nat.card_eq_fintype_card];exact congrArg Units.val (pow_card_eq_one' (x:=hu.unit))
    apply IsIntegral.of_pow (Fintype.card_pos (α:=(ZMod N)ˣ))
    rw [← map_pow,h,map_one]
    exact isIntegral_one
  rw [MulChar.map_nonunit χ hu]
  exact isIntegral_zero
theorem common_order (h : Periods S f C₀) (e : Pairing N w C₀) (he : e.over S)
    (hN : 5 ≤ N) (hχ : ∀ u, χ u ∈ S) :
    ∃ A : Subalgebra ℤ ℂ, Module.Finite ℤ A ∧ A.toSubring ≤ S ∧
      (∀ u, χ u ∈ A) ∧ goodValues f ⊆ A := by
  let T := Algebra.adjoin ℤ (goodValues f)
  have hf : Module.Finite ℤ T := e.finite h hN
  let B := Algebra.adjoin T (Set.range χ)
  have hg : Module.Finite T B := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range χ) (by
      rintro _ ⟨x,rfl⟩
      exact (chi_integral χ x).tower_top)
  have ht : T.toSubring ≤ S := by
    intro x hx
    change x ∈ Algebra.adjoin ℤ (goodValues f) at hx
    induction hx using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨p,hp,hc,ha⟩ := ha
      letI : Fact p.Prime := ⟨hp⟩
      exact e.eigen_mem he h hN hc ha
    | algebraMap r => exact intCast_mem _ _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  letI : IsScalarTower ℤ T B := Specialize.int_tower _ _
  have hfin : Module.Finite ℤ B := Module.Finite.trans T B
  refine ⟨B.restrictScalars ℤ,hfin,?_,
    fun u => Algebra.subset_adjoin (Set.mem_range_self u),?_⟩
  · intro x hx
    change x ∈ Algebra.adjoin T (Set.range χ) at hx
    induction hx using Algebra.adjoin_induction with
    | mem z hz => obtain ⟨u,rfl⟩ := hz;exact hχ u
    | algebraMap r => exact ht r.property
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro x hx
    exact B.algebraMap_mem (⟨x,Algebra.subset_adjoin hx⟩:T)
end GLPrime.Eich
end
end
-- Attach.Witness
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
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable {q P₀ : ℕ} 
structure Witness (ℓ : ℕ) [Fact ℓ.Prime] (c : GQ) (a b : ℕ → ℂ) where
  A : Subalgebra ℤ ℂ
  finite : Module.Finite ℤ A
  embedding : A →+* ℤ_[ℓ]
  P : ℕ
  u : ℕ → A
  v : ℕ → A
  agree : ∀ p : ℕ, P ≤ p → p.Prime → (u p).val = a p ∧ (v p).val = b p
  ρ : AdicTrace ℓ c P (fun p => embedding (u p)) (fun p => embedding (v p))
def gap (p w : ℕ) (z : ℂ) := z^2 - (p:ℂ)^w * (p+1:ℂ)^2
lemma invert_gap {u : S} (hne : gap p w u.val ≠ 0) (hs : (gap p w u.val)⁻¹ ∈ S) :
    IsUnit (u^2 - (p:S)^w * (p+1:S)^2) := by
  refine IsUnit.of_mul_eq_one (⟨_,hs⟩:S) ?_
  apply S.subtype_injective
  rw [map_mul,map_sub,map_mul,map_pow,map_pow,map_pow,map_add,map_natCast S.subtype,map_one]
  exact mul_inv_cancel₀ hne
lemma coprime_large (hn : 0 < N) (hp : p.Prime) (ht : N < p) : p.Coprime N :=
  hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn ht)
end GLPrime.Eich
end
end
-- Attach.Assemble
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
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable {q P₀ : ℕ} 
variable [NeZero N] [Fact p.Prime] {a : ℕ → ℂ}
theorem attach_aux (hN : 5 ≤ N) (hf : f.toCuspForm ≠ 0)
    (ha : ∀ p : ℕ, N < p → p.Prime → IsHeckeEigenformAtχ f p (a p))
    (hc : IsComplexConj c) (hp : (p:ZMod N) = 1) (hu : p.Coprime N) (ht : N < p)
    (hne : gap p w (a p) ≠ 0) (B : ℕ) :
    ∃ ℓ : ℕ, B < ℓ ∧ ∃ hℓ : Fact ℓ.Prime,
      Nonempty (Witness ℓ c a (fun q => χ q * (q:ℂ)^(w+1))) := by
  obtain ⟨C₀,hc₀⟩ := periods_top f hN
  obtain ⟨e⟩ := hc₀.pairing hN hf
  obtain ⟨S,hS,h₂,_,hχ,h,he,hi⟩ := e.generate_more hc₀ hN
    (Set.finite_singleton (gap p w (a p))⁻¹)
  let z : S := ⟨a p,e.eigen_mem he h hN hu (ha _ ht Fact.out)⟩
  have hs : IsUnit (z^2 - (p:S)^w * (p+1:S)^2) :=
    invert_gap hne (hi (Set.mem_singleton _))
  obtain ⟨A,hA,hle,hχA,hV⟩ := common_order h e he hN hχ
  let i := Subring.inclusion hle
  obtain ⟨ℓ,hl,hℓ,⟨φ⟩⟩ := Specialize.choose_map (S:=S) (B+N+p)
  have hℓ' : Nat.Prime ℓ := hℓ.out
  have hNℓ := (coprime_large (NeZero.pos N) hℓ' (by omega)).symm
  have hpℓ := (coprime_large (NeZero.pos p) hℓ' (by omega)).symm
  let P₀ := N+ℓ+1
  have hg (q : ℕ) (ht : P₀ ≤ q) (hq : q.Prime) : q.Coprime N ∧ q.Coprime ℓ := by
    unfold P₀ at ht
    exact ⟨coprime_large (NeZero.pos N) hq (by omega),coprime_large hℓ'.pos hq (by omega)⟩
  have hsmall (q) (ht : P₀ ≤ q) : N < q := by unfold P₀ at ht;omega
  have hv (q : ℕ) (ht : P₀ ≤ q ∧ q.Prime) : a q ∈ A :=
    hV ⟨q,ht.2,(hg q ht.1 ht.2).1,ha q (hsmall _ ht.1) ht.2⟩
  let u (q : ℕ) : A := if ht : P₀ ≤ q ∧ q.Prime then ⟨a q,hv q ht⟩ else 0
  let v (q : ℕ) : A := ⟨χ q * (q:ℂ)^(w+1),A.mul_mem (hχA _)
    (A.pow_mem (natCast_mem A _) _)⟩
  have hx (q) (ht : P₀ ≤ q) (hq : Nat.Prime q) : (u q).val = a q := by simp [u,ht,hq]
  have heig (q) (ht : P₀ ≤ q) (hq : Nat.Prime q) : IsHeckeEigenformAtχ f q (i (u q)).val := by
    change IsHeckeEigenformAtχ f q (u q).val
    rw [hx q ht hq]
    exact ha q (hsmall _ ht) hq
  obtain ⟨P',hP,⟨τ⟩⟩ := h.adic hχ e he hN hp hu (ha p ht Fact.out :
    IsHeckeEigenformAtχ f p z.val) hs hf heig hc φ h₂ hNℓ hpℓ hg
  have hm : (fun q => φ (factor hχ w q)) = (fun q => (φ.comp i) (v q)) := by
    funext q
    rw [RingHom.comp_apply]
    congr 1
  rw [hm] at τ
  exact ⟨ℓ,by omega,hℓ,⟨⟨A,hA,φ.comp i,P',u,v,
    fun q hq hq' => ⟨hx q (hP.trans hq) hq',rfl⟩,τ⟩⟩⟩
end GLPrime.Eich
end
end
-- Attach.Form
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
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable {q P₀ : ℕ} 
open OGP (Form)
variable {a : ℕ → ℂ}
theorem attach_form (hf : Form N k χ a) (hc : IsComplexConj c) (B : ℕ) :
    ∃ ℓ : ℕ, B < ℓ ∧ ∃ hℓ : Fact ℓ.Prime,
      Nonempty (Witness ℓ c a (fun q => χ q * (q:ℂ)^(k-1))) := by
  let w := k-2
  have hk : k = w+2 := (Nat.sub_add_cancel hf.weight).symm
  have hl : 0 < N := hf.level
  have hN : 5 ≤ 5*N := by omega
  letI : NeZero N := ⟨hl.ne'⟩
  letI : NeZero (5*N) := ⟨by omega⟩
  obtain ⟨ψ,f,h₀,ha⟩ := raise_all hf hk
  have hf' : Form N (w+2) χ a := hk ▸ hf
  obtain ⟨p,ht,hp,hu,he,hne⟩ := choose_prime hf' (5*N) (5*N)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨ℓ,hl,hℓ,⟨t⟩⟩ := attach_aux (a:=a) hN h₀
    (fun q hq hq' => (ha q hq hq').1) hc he hu ht hne B
  refine ⟨ℓ,hl,hℓ,?_⟩
  let P' := max t.P (5*N+1)
  let v : AdicTrace ℓ c P' (fun q => t.embedding (t.u q)) (fun q => t.embedding (t.v q)) :=
    { t.ρ with
      primes := fun q hq => t.ρ.primes q (le_of_max_le_left hq)
      unramified := fun q hq => t.ρ.unramified q (le_of_max_le_left hq) }
  refine ⟨⟨t.A,t.finite,t.embedding,P',t.u,t.v,?_,v⟩⟩
  intro q hq hq'
  have hh := t.agree q (le_of_max_le_left hq) hq'
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [(ha q (le_of_max_le_right hq) hq').2,show w+1 = k-1 by omega]
end GLPrime.Eich
end
end
-- Attach.Field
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
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable {q P₀ : ℕ} 
variable [Fact ℓ.Prime] {a b : ℕ → ℂ}
structure Common (ℓ : ℕ) [Fact ℓ.Prime] (c : GQ) (a b : ℕ → ℂ) where
  E : Type
  [field : Field E]
  [nf : NumberField E]
  arch : E →+* ℂ
  localMap : E →+* ℚ_[ℓ]
  A : ℕ → E
  B : ℕ → E
  integral : ∀ p, IsIntegral ℤ (A p) ∧ IsIntegral ℤ (B p)
  u : ℕ → ℤ_[ℓ]
  v : ℕ → ℤ_[ℓ]
  match_local : ∀ p, localMap (A p) = u p ∧ localMap (B p) = v p
  P : ℕ
  match_arch : ∀ p : ℕ, P ≤ p → p.Prime → arch (A p) = a p ∧ arch (B p) = b p
  ρ : AdicTrace ℓ c P u v
lemma integral_image {D F : Type} [CommRing D] [CommRing F] [Module.Finite ℤ D]
    (i : D →+* F) (x : D) : IsIntegral ℤ (i x) :=
  (Algebra.IsIntegral.isIntegral (R:=ℤ) x).map i.toIntAlgHom
theorem Witness.common (t : Witness ℓ c a b) : Nonempty (Common ℓ c a b) := by
  let A := t.A
  have : Module.Finite ℤ A := t.finite
  let E := FractionRing A
  letI : NumberField E := Specialize.finite_fraction
  let w : A →+* ℚ_[ℓ] := (algebraMap ℤ_[ℓ] ℚ_[ℓ]).comp t.embedding
  let ε : E →+* ℂ := IsFractionRing.lift (Specialize.faithful A.val.toRingHom)
  let θ : E →+* ℚ_[ℓ] := IsFractionRing.lift (Specialize.faithful w)
  let i := algebraMap A E
  have hε (x : A) : ε (i x) = x.val :=
    IsFractionRing.lift_algebraMap (Specialize.faithful A.val.toRingHom) _
  have hθ (x : A) : θ (i x) = t.embedding x :=
    IsFractionRing.lift_algebraMap (Specialize.faithful w) _
  have hi (x : A) : @IsIntegral ℤ E _ _ (Ring.toIntAlgebra E) (i x) :=
    integral_image i x
  exact ⟨⟨E,ε,θ,i ∘ t.u,i ∘ t.v,fun _ => ⟨hi _,hi _⟩,
    fun q => t.embedding (t.u q),fun q => t.embedding (t.v q),
    fun q => ⟨hθ _,hθ _⟩,t.P,fun q hq hp =>
      ⟨(hε _).trans (t.agree q hq hp).1,(hε _).trans (t.agree q hq hp).2⟩,t.ρ⟩⟩
theorem all_weights (hf : OGP.Form N k χ a) (hc : IsComplexConj c) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ ∃ hp : Fact p.Prime,
      Nonempty (Common p c a (fun q => χ q * (q:ℂ)^(k-1))) := by
  obtain ⟨p,hp,h,⟨t⟩⟩ := attach_form hf hc B
  exact ⟨p,hp,h,t.common⟩
end GLPrime.Eich
end
end
-- SplitRep.Field
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Pseudo
open New GLPrime.PlaceTheory GLPrime.GalChar GLPrime.Eich GLPrime.CubicTrace 
open scoped Matrix
variable {ℓ P N k : ℕ} [Fact ℓ.Prime] {c g : GQ}
  {u v : ℕ → ℤ_[ℓ]} {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K
theorem realize (hc : IsComplexConj c) (h : AdicTrace ℓ c P u v) :
    ∃ ρ : GQ →* Mat ℚ_[ℓ], Continuous ρ ∧ (ρ c).det = -1 ∧
      (∀ x, (ρ x).trace = h.t x) ∧ (∀ x, (ρ x).det = h.δ x) ∧
      ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], Agrees ρ p := by
  let i := algebraMap ℤ_[ℓ] ℚ_[ℓ]
  let t (x : GQ) := i (h.t x)
  let d := i.toMonoidHom.comp h.δ
  have hd : d c = -1 := by change i (h.δ c) = _;rw [h.odd,map_neg,map_one]
  have hl : OddLaw t d c := by
    refine ⟨⟨isUnit_iff_ne_zero.mpr (by norm_num),?_,?_,?_⟩,
      by rw [sq,hc.mul_self (K:=ℚ)],hd⟩
    · rw [show t 1 = i (h.t 1) from rfl,h.law.one,map_ofNat]
    · exact fun x y => congrArg i (h.law.central _ _)
    · intro x y
      have he := congrArg i (h.law.product x y)
      rw [map_mul,map_add,map_mul] at he
      exact he
  have ht : Continuous t := continuous_subtype_val.comp h.cont
  obtain ⟨ρ,hρ,ha,hb,hm⟩ := hl.matrix ht
  refine ⟨ρ,hρ,(hb c).trans hd,ha,hb,?_⟩
  intro p hp _ A hA g y hg hy
  apply hm
  exact fun x z => congrArg i (h.unramified p hp x z A hA g y hg hy)
def Realized (ℓ : ℕ) [Fact ℓ.Prime] (c : GQ) (a b : ℕ → ℂ) :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι : E →+* ℂ) (j : E →+* ℚ_[ℓ])
    (ρ : GQ →* Mat ℚ_[ℓ]), Continuous ρ ∧ (ρ c).det = -1 ∧
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Agrees ρ p ∧
      ∃ x y : E, IsIntegral ℤ x ∧ IsIntegral ℤ y ∧ ι x = a p ∧ ι y = b p ∧
        ∀ g : GQ, Arithmetic p g → (ρ g).trace = j x ∧ (ρ g).det = j y
theorem realization (hf : OGP.Form N k χ a) (hc : IsComplexConj c) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ ∃ hp : Fact p.Prime,
      Realized p c a (fun q => χ q * (q:ℂ)^(k-1)) := by
  obtain ⟨p,hp,hp',⟨t⟩⟩ := all_weights hf hc B
  obtain ⟨ρ,hρ,hd,ha,hb,hu⟩ := realize hc t.ρ
  letI := t.field
  letI := t.nf
  refine ⟨p,hp,hp',t.E,t.field,t.nf,t.arch,t.localMap,ρ,hρ,hd,?_⟩
  filter_upwards [eventually_ge_atTop t.P] with q hq hq'
  refine ⟨hu q hq,?_⟩
  obtain ⟨h₁,h₂⟩ := t.match_arch q hq hq'.out
  refine ⟨t.A q,t.B q,(t.integral q).1,(t.integral q).2,h₁,h₂,fun g hg => ?_⟩
  obtain ⟨ht,hδ⟩ := t.ρ.primes q hq g hg
  rw [ha,hb,ht,hδ,(t.match_local q).1,(t.match_local q).2]
  exact ⟨rfl,rfl⟩
end GLPrime.Pseudo
end
end
-- Unramified.Inertia
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.ModularField GLPrime.CubicTrace
open CongruenceSubgroup
variable {N M n p d ℓ : ℕ} {k : Ω →+* ℂ} {g y c : GQ}
  {A : ClosurePlace} {S : Type} [CommRing S] {a b : ℕ → S}
variable {T : Type*} [Monoid T] {ρ : GQ →* T}
theorem Agrees.inertia [Fact p.Prime] (h : Agrees ρ p) (ha : A.valuation (p:Ω) < 1)
    (hy : y ∈ inertiaGroup GQ A) : ρ y = 1 := by
  obtain ⟨g,hg⟩ := (isPlaceOver_ratPlace_of_valuation_lt_one (Fact.out : p.Prime) ha).exists_isFrob GQ
  rw [q_ratPlace] at hg
  have he : IsFrob A 1 y := hy
  have ht : IsFrob A p (g*y) := by simpa only [mul_one] using hg.mul_iff.mpr he
  have hm := h A ha (g*y) g ht hg
  apply ((Group.isUnit g).map ρ).mul_left_cancel
  rw [mul_one,← map_mul]
  exact hm
end GLPrime.GalChar
end
end
-- Growth.Complex
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Growth
open Cardinal IsAlgClosed
open scoped Cardinal
variable {E K L : Type} [Field E] [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
  [Algebra E K] [Algebra E L]
lemma move_base [Countable E] [Uncountable K] [Uncountable L] (h : #K = #L) :
    ∃ e : K ≃+* L, ∀ x : E, e (algebraMap E K x) = algebraMap E L x := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis E K
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis E L
  have he : #s = #t := by
    rw [← cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs mk_le_aleph0
        (aleph0_lt_mk_iff.mpr inferInstance),
      ← cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0
        (aleph0_lt_mk_iff.mpr inferInstance),h]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  letI := isAlgClosure_of_transcendence_basis _ hs
  letI := isAlgClosure_of_transcendence_basis _ ht
  let f : Algebra.adjoin E (Set.range ((↑) : s → K)) ≃ₐ[E]
      Algebra.adjoin E (Set.range ((↑) : t → L)) := by
    refine hs.1.aevalEquiv.symm.trans ?_
    refine (AlgEquiv.ofAlgHom (MvPolynomial.rename e)
      (MvPolynomial.rename e.symm) ?_ ?_).trans ?_
    · ext; simp
    · ext; simp
    exact ht.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K L f.toRingEquiv,fun x => ?_⟩
  have q := IsAlgClosure.equivOfEquiv_algebraMap K L f.toRingEquiv
    (algebraMap E (Algebra.adjoin E (Set.range ((↑) : s → K))) x)
  rw [AlgEquiv.coe_toRingEquiv,f.commutes] at q
  exact q
lemma move [NumberField E] (i j : E →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (i x) = j x := by
  haveI : Countable E := Countable.of_moduleFinite (R:=ℚ)
  haveI : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.mp (by
    rw [Cardinal.mk_complex];exact Cardinal.aleph0_lt_continuum)
  exact @move_base E ℂ ℂ _ _ _ _ _ i.toAlgebra j.toAlgebra _ _ _ rfl
end GLPrime.Growth
end
end
-- Growth.Trace
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Growth
open OGP OGP.Spec RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
variable {N k M p w : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
variable [NeZero N] [hp : Fact p.Prime] (σ : ℂ ≃+* ℂ)
omit hp in
lemma rational_nonell (hN : 5 ≤ N) (w s m : ℕ) (hm : 1 ≤ m) (hs : (s*m).Coprime N) :
    σ (nonEllParity N w s m) = nonEllParity N w s m := by
  rw [nonEllParity_formula N hN w s m hm ((ZMod.isUnit_iff_coprime _ _).mpr hs)]
  simp only [scalNParity,muNParity,fixNParity,centralScalar,apply_ite σ,map_sum,
    map_mul,map_neg,map_add,map_sub,map_div₀,map_pow,map_one,map_zero,map_natCast,
    map_intCast,map_ofNat]
lemma rational_bdry (hN : 5 ≤ N) (ht : ¬ p ∣ N) (w n : ℕ) :
    σ (bdryComboParity N w p n) = bdryComboParity N w p n := by
  have h := hp.out.coprime_iff_not_dvd.mpr ht
  have hu (s j : ℕ) (hs : s.Coprime N) :
      σ (nonEllParity N w s (p^j)) = nonEllParity N w s (p^j) :=
    rational_nonell σ hN w _ _ (one_le_pow₀ hp.out.one_le)
      (hs.mul_left (h.pow_left _))
  simp only [bdryComboParity,apply_ite σ,map_sub,map_mul,map_natCast,map_zero,
    hu 1 _ (Nat.coprime_one_left _),hu p _ h]
def elliptic (N : ℕ) [NeZero N] (w p n : ℕ) : ℂ :=
  ∑ t ∈ Finset.Icc (-(2*p^n:ℤ)) (2*p^n),
    (symTr ((w:ℤ)+2) (p^n) t:ℂ) * ellNParity N w p n t
omit hp in
lemma rational_ell (N : ℕ) [NeZero N] (w p n : ℕ) :
    σ (elliptic N w p n) = elliptic N w p n := by
  simp only [elliptic,← cast_ellNParityRat,map_sum,map_mul,map_intCast,map_ratCast]
lemma rational_sum {A : Multiset ℂ} (hN : 5 ≤ N) (ht : ¬ p ∣ N) {n : ℕ}
    (he : ps A n = -elliptic N w p n + bdryComboParity N w p n) :
    ps (A.map σ) n = -elliptic N w p n + bdryComboParity N w p n := by
  have hh : σ (ps A n) = ps (A.map σ) n := by
    clear he
    induction A using Multiset.induction_on with
    | empty => simp [ps]
    | @cons x xs ih =>
      unfold ps at *
      simp only [Multiset.map_cons,Multiset.sum_cons,map_add,map_pow,ih]
  rw [← hh,he,map_add,map_neg,rational_ell,rational_bdry σ hN ht]
end GLPrime.Growth
end
end
-- Growth.Fit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Growth
open OGP OGP.Spec RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
variable {N k M p w : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
variable [hp : Fact p.Prime] {A : Multiset ℂ}
open OGP.Spec
lemma small_any {u : ℕ → ℂ} {d : ℕ} {C : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → ‖u n‖ ≤ C*(n+1)^d * ramanujanRadius p ((w:ℤ)+2)^n) :
    Small (radius p w) u := by
  refine Small.poly (rad_pos w).le |C| (abs_nonneg _) d fun n hn => ?_
  have ht := h n hn
  rw [ram_radius] at ht
  refine ht.trans ?_
  have := rad_pos (p:=p) w
  gcongr
  exact le_abs_self _
lemma identity_main (p w : ℕ) : ∃ c : ℂ, ∀ n : ℕ,
    (if w = 0 then 2 * (p:ℂ)^n else 0) = c * pole p w ^ n := by
  by_cases h : w = 0
  · subst w
    have e : pole p 0 = (p:ℂ) := by
      change (Real.sqrt p:ℂ)^2 = _
      rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
    exact ⟨2,fun n => by simp [e]⟩
  exact ⟨0,fun n => by simp [h]⟩
lemma fits (m : 0 < M) (t : 5*M < p) [NeZero (5*M)]
    (h : ∀ n : ℕ, 1 ≤ n → ps A n = -elliptic (5*M) w p n + bdryComboParity (5*M) w p n) :
    Fits p w (moment p M 0 w) A := by
  have ht := nodiv m t
  obtain ⟨C,d,h₁⟩ := bdryComboParity_bound (5*M) (by omega) w p ht
  obtain ⟨D,e,h₂⟩ := sum_symTr_ellNParity (5*M) (by omega)
    (Or.inl (dvd_mul_right _ _)) w p ht
  have ha : Small (radius p w) (fun n =>
      bdryComboParity (5*M) w p n - if w = 0 then 2*(p:ℂ)^n else 0) :=
    small_any h₁
  have hb : Small (radius p w) (fun n =>
      elliptic (5*M) w p n - 2 * moment p M 0 w n) := by
    refine small_any (C:=D) (d:=e) fun n hn => ?_
    rw [← moment_eq m (by omega : M < p) w n hn]
    exact h₂ n hn
  obtain ⟨c,hc⟩ := identity_main p w
  refine ⟨c,(ha.add (hb.mul (-1))).congr fun n hn => ?_⟩
  rw [h n hn,hc]
  ring
lemma conjugate_pair (m : 0 < M) (t : 5*M < p)
    {ψ : DirichletCharacter ℂ (5*M)}
    (f : NebentypusCuspForm (5*M) (w+2) ψ) (b : f.toCuspForm ≠ 0)
    (z : ℂ) (hz : IsHeckeEigenformAtχ f p z) :
    ∃ x y : ℂ, x+y = (ψ p)⁻¹*z ∧ x*y = (p:ℂ)^(w+1:ℕ)*(ψ p)⁻¹ ∧
      ∀ σ : ℂ ≃+* ℂ, ∃ A : Multiset ℂ, Fits p w (raw p M w) A ∧ σ x ∈ A ∧ σ y ∈ A := by
  haveI : NeZero (5*M) := ⟨by omega⟩
  obtain ⟨V,i1,i2,i3,T,D,k,a,r⟩ :=
    exists_heckeModule_parity_raw (5*M) (by omega) w p (nodiv m t)
  obtain ⟨v,n,h₁,h₂⟩ := a ψ (character_neg_one_eq_centralScalar w f b) f z b hz
  obtain ⟨A,hA,x,y,j,l,q⟩ := RamanujanPeterssonNebentypus.exists_multiset_trace_heckeSeq
    T D k p (w+2) _ _ v n h₁ h₂
  rw [show (w:ℤ)+2-1 = (↑(w+1:ℕ):ℤ) by omega,zpow_natCast] at l
  refine ⟨x,y,j,l,fun σ => ?_⟩
  have h : Fits p w (moment p M 0 w) (A.map σ) := by
    refine fits m t fun n hn => rational_sum σ (by omega) (nodiv m t) ?_
    exact (hA n).symm.trans (r n hn)
  obtain ⟨B,u,hB⟩ := (rows m t).raw_sum h
  exact ⟨B,hB,Multiset.mem_of_le u (Multiset.mem_map_of_mem _ (Multiset.mem_of_le q (by simp))),
    Multiset.mem_of_le u (Multiset.mem_map_of_mem _ (Multiset.mem_of_le q (by simp)))⟩
end GLPrime.Growth
end
end
-- Growth.Pure
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Growth
open OGP OGP.Spec RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
variable {N k M p w : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
lemma away {x : ℂ} (σ : ℂ ≃+* ℂ) (h : ‖x‖^2 ≠ (p:ℝ)^(w+2)) :
    σ x ≠ pole p w := by
  intro hx
  have hs : x^2 = (p:ℂ)^(w+2) := by
    apply σ.injective
    rw [map_pow,map_pow,map_natCast,hx,pole,← pow_mul,mul_comm (w+2),pow_mul,
      ← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  apply h
  rw [← norm_pow,hs,norm_pow,Complex.norm_natCast]
lemma unit_norm [NeZero N] (χ : DirichletCharacter ℂ N) (h : p.Coprime N) (σ : ℂ ≃+* ℂ) :
    ‖σ (χ p)‖ = 1 := by
  have hu := (ZMod.isUnit_iff_coprime p N).mpr h
  have he : (p:ZMod N)^Nat.card (ZMod N)ˣ = 1 :=
    congrArg Units.val (pow_card_eq_one' (x:=hu.unit))
  apply Complex.norm_eq_one_of_pow_eq_one _ (Nat.card_pos (α:=(ZMod N)ˣ)).ne'
  rw [← map_pow,← map_pow,he,map_one,map_one]
def Pure (p k : ℕ) (z : ℂ) := ∀ σ : ℂ ≃+* ℂ, ‖σ z‖^2 = (p:ℝ)^(k-1)
def Pair (p k : ℕ) (t d : ℂ) :=
  ∃ x y : ℂ, x+y=t ∧ x*y=d ∧ Pure p k x ∧ Pure p k y
lemma both {A B r : ℝ} (hr : 0 < r) (hm : A*B = r^2) (ha : A ≤ r) (hb : B ≤ r) (hn : 0 ≤ A) :
    A = r ∧ B = r := by
  have he : A = r := by
    apply le_antisymm ha
    apply le_of_mul_le_mul_right _ hr
    rw [← sq,← hm]
    exact mul_le_mul_of_nonneg_left hb hn
  rw [he,sq] at hm
  exact ⟨he,mul_left_cancel₀ hr.ne' hm⟩
variable [hp : Fact p.Prime]
lemma pure_at {Z : Dw.Pencil} {j : ℤ}
    (g : Geo.Models Z j (Geo.cover N) (Geo.exclude N) Geo.fibre Geo.disc)
    (hf : OGP.Form N k χ a) (l : k = w+2) (t : 5*N < p) (d : Z.threshold w ≤ p) :
    Pair p k (a p) (χ p*(p:ℂ)^(k-1)) := by
  obtain ⟨ψ,G,n,h,v⟩ := hf.raise l hp.out t
  obtain ⟨x,y,e₁,e₂,b⟩ := conjugate_pair hf.level t G n (a p) h
  rw [v] at e₁ e₂
  obtain ⟨s,m,c,r⟩ := hf.unscale l t e₁ e₂
  haveI : NeZero N := ⟨hf.level.ne'⟩
  have hq := hf.level
  have hc : p.Coprime N := hp.out.coprime_iff_not_dvd.mpr
    (fun h => (show N < p by omega).not_ge (Nat.le_of_dvd hq h))
  have h₁ : ‖x‖^2 ≠ (p:ℝ)^(w+2) := by
    rw [← c,← l]
    exact hf.off_pole hp.out s m
  have h₂ : ‖y‖^2 ≠ (p:ℝ)^(w+2) := by
    rw [← r,← l]
    exact hf.off_pole hp.out ((add_comm _ _).trans s) ((mul_comm _ _).trans m)
  have he (σ : ℂ ≃+* ℂ) :
      ‖σ (χ p*x)‖ = radius p w ∧ ‖σ (χ p*y)‖ = radius p w := by
    obtain ⟨A,hA,ax,ay⟩ := b σ
    have hm : ‖σ (χ p*x)‖ * ‖σ (χ p*y)‖ = radius p w ^ 2 := by
      rw [← norm_mul,← map_mul,m,map_mul,map_pow,map_natCast σ,norm_mul,unit_norm _ hc,
        one_mul,norm_pow,Complex.norm_natCast,rad_sq,show k-1=w+1 by omega]
    refine both (rad_pos _) hm ?_ ?_ (norm_nonneg _)
    · rw [map_mul,norm_mul,unit_norm _ hc,one_mul]
      exact geom_bound g (by omega) d hA _ ax (away σ h₁)
    · rw [map_mul,norm_mul,unit_norm _ hc,one_mul]
      exact geom_bound g (by omega) d hA _ ay (away σ h₂)
  refine ⟨_,_,s,m,fun σ => ?_,fun σ => ?_⟩
  · rw [(he σ).1,rad_sq,show k-1=w+1 by omega]
  · rw [(he σ).2,rad_sq,show k-1=w+1 by omega]
omit hp in
theorem pure_pairs (hf : OGP.Form N k χ a) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Pair p k (a p) (χ p*(p:ℂ)^(k-1)) := by
  let w := k-2
  have l : k = w+2 := (Nat.sub_add_cancel hf.weight).symm
  obtain ⟨Z,j,g⟩ := Geo.labelled_exists hf.level
  filter_upwards [eventually_gt_atTop (5*N),eventually_ge_atTop (Z.threshold w)] with p hp hd _
  exact pure_at g hf l hp hd
end GLPrime.Growth
end
end
-- HighTrace.Recurrence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
variable {G K : Type*} [Group G] [Field K]
variable {t d x y : K} {m n p N k q : ℕ}
def H (t d : K) : ℕ → K
  | 0 => 1
  | 1 => t
  | m+2 => t * H t d (m+1) - d * H t d m
lemma H_sum (h : x+y=t) (e : x*y=d) (m : ℕ) :
    H t d (m+1) = x * H t d m + y^(m+1) := by
  subst t d
  induction m with
  | zero => simp [H]
  | succ m ih =>
    rw [show m.succ+1 = m+2 by rfl,H,ih,pow_succ y (m+1)]
    ring
lemma H_map {L : Type*} [Field L] (f : K →+* L) (t d : K) (m : ℕ) :
    f (H t d m) = H (f t) (f d) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [H]
  | one => simp [H]
  | more n hi hj => rw [H,H,map_sub,map_mul,map_mul,hi,hj]
lemma H_int (ht : IsIntegral ℤ t) (hd : IsIntegral ℤ d) (m : ℕ) :
    IsIntegral ℤ (H t d m) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [H];exact isIntegral_one
  | one => exact ht
  | more n hi hj => rw [H];exact (ht.mul hj).sub (hd.mul hi)
lemma H_norm {x y t d : ℂ} {r : ℝ} (hs : x+y=t) (hd : x*y=d)
    (hx : ‖x‖=r) (hy : ‖y‖=r) (m : ℕ) :
    ‖H t d m‖ ≤ (m+1:ℝ)*r^m := by
  induction m with
  | zero => simp [H]
  | succ m hi =>
    rw [H_sum hs hd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow,hx,hy]
    refine (add_le_add (mul_le_mul_of_nonneg_left hi (hx ▸ norm_nonneg x : 0 ≤ r)) (le_refl _)).trans ?_
    push_cast
    rw [pow_succ]
    exact le_of_eq (by ring)
end GLPrime.Harmonic
end
end
-- HighTrace.Arch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
variable {G K : Type*} [Group G] [Field K]
variable {t d x y : K} {m n p N k q : ℕ}
open OGP Growth GLPrime.Local
variable {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
lemma power (hf : OGP.Form N k χ a) (hp : p.Prime) (m : ℕ) :
    H (a p) (χ p*(p:ℂ)^(k-1)) m = a (p^m) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [H,pow_zero,hf.one]
  | one => rw [H,pow_one]
  | more m hi hj => rw [H,hi,hj,hf.recursion hp m]
lemma bound_all {E : Type} [Field E] [NumberField E] {u v : E} {i : E →+* ℂ}
    (h : Pair p k (i u) (i v)) (j : E →+* ℂ) (m : ℕ) :
    ‖j (H u v m)‖ ≤ (m+1:ℝ) * root k p ^ m := by
  obtain ⟨x,y,he,hm,hx,hy⟩ := h
  obtain ⟨σ,hσ⟩ := Growth.move i j
  have hn (z : ℂ) (hz : Pure p k z) : ‖σ z‖ = root k p := by
    rw [root,← hz σ,Real.sqrt_sq (norm_nonneg _)]
  rw [H_map,← hσ u,← hσ v,← he,← hm,map_add,map_mul]
  exact H_norm rfl rfl (hn _ hx) (hn _ hy) _
lemma sym_formula (hf : OGP.Form N k χ a) (hp : p.Prime) (hd : ¬p ∣ N) (m : ℕ)
    (ψ : DirichletCharacter ℂ q) :
    GLPrime.Line.Satake.sym N k a m ψ p =
      H (a p) (χ p*(p:ℂ)^(k-1)) m / (root k p:ℂ)^m * (χ p)⁻¹^(m/2) * ψ p := by
  have h : root k p = (p:ℝ)^(((k:ℝ)-1)/2) := by
    rw [root,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (by positivity),
      Nat.cast_sub (by have := hf.weight;omega),Nat.cast_one]
    congr 1;ring
  rw [GLPrime.Line.Series.sym_coefficient hf hp hd,GLPrime.Line.Series.normalized_power,power hf hp,h]
end GLPrime.Harmonic
end
end
-- HighTrace.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
variable {G K : Type*} [Group G] [Field K]
variable {t d x y : K} {m n p N k q : ℕ}
open scoped Matrix
abbrev M₂ (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev Exps (m : ℕ) := (Fin 2 × Fin 2) → Fin (m+1)
def mono (ρ : G →* M₂ K) (i : Exps m) (g : G) :=
  ∏ x : Fin 2 × Fin 2, ρ g x.1 x.2 ^ (i x).val
def space (ρ : G →* M₂ K) (m : ℕ) : Submodule K (G → K) :=
  Submodule.span K (Set.range (mono (m:=m) ρ))
variable {ρ : G →* M₂ K} {f : G → K}
lemma one_mem (ρ : G →* M₂ K) (m : ℕ) : (1:G → K) ∈ space ρ m := by
  exact Submodule.subset_span ⟨fun _ => 0,by ext g;simp [mono]⟩
lemma mul_entry (i j : Fin 2) (h : f ∈ space ρ m) :
    (fun g => ρ g i j) * f ∈ space ρ (m+1) := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,rfl⟩ := hu
    let b : Exps (m+1) := fun x => ⟨(a x).val + if x = (i,j) then 1 else 0,
      by have := (a x).isLt;split <;> omega⟩
    refine Submodule.subset_span ⟨b,?_⟩
    funext g
    change (∏ x : Fin 2 × Fin 2, ρ g x.1 x.2 ^ ((a x).val + if x = (i,j) then 1 else 0)) =
      ρ g i j * mono ρ a g
    rw [mul_comm]
    simp only [pow_add,prod_mul_distrib,mono]
    simp [ite_pow, apply_ite (fun n : ℕ => _ ^ n)]
  | zero => rw [mul_zero];exact (space ρ _).zero_mem
  | add x y _ _ hx hy => rw [mul_add];exact (space ρ _).add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm];exact (space ρ _).smul_mem c hx
lemma mul_trace (z : G) (h : f ∈ space ρ m) :
    (fun g => (ρ (z*g)).trace) * f ∈ space ρ (m+1) := by
  have h₀ (i : Fin 2) : (fun g => ρ (z*g) i i) * f ∈ space ρ (m+1) := by
    have h₁ : (fun g => ρ (z*g) i i) * f =
        ρ z i 0 • ((fun g => ρ g 0 i) * f) + ρ z i 1 • ((fun g => ρ g 1 i) * f) := by
      funext g
      simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_mul,
        Matrix.mul_apply,Fin.sum_univ_two,add_mul,mul_assoc]
    rw [h₁]
    exact (space ρ _).add_mem ((space ρ _).smul_mem _ (mul_entry _ _ h))
      ((space ρ _).smul_mem _ (mul_entry _ _ h))
  have he : (fun g => (ρ (z*g)).trace) = (fun g => ρ (z*g) 0 0) + (fun g => ρ (z*g) 1 1) := by
    ext g
    simp [Matrix.trace,Fin.sum_univ_two]
  rw [he,add_mul]
  exact add_mem (h₀ _) (h₀ _)
lemma mul_det (z : G) (h : f ∈ space ρ m) :
    (fun g => (ρ (z*g)).det) * f ∈ space ρ (m+2) := by
  have he : (fun g => (ρ (z*g)).det) * f =
      (ρ z).det • ((fun g => ρ g 0 0) * ((fun g => ρ g 1 1) * f) -
        (fun g => ρ g 0 1) * ((fun g => ρ g 1 0) * f)) := by
    funext g
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_mul,
      Matrix.det_mul,Matrix.det_fin_two]
    ring
  rw [he]
  exact (space ρ _).smul_mem _ (sub_mem (mul_entry _ _ (mul_entry _ _ h))
    (mul_entry _ _ (mul_entry _ _ h)))
end GLPrime.Harmonic
end
end
-- HighTrace.Translate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
variable {G K : Type*} [Group G] [Field K]
variable {t d x y : K} {m n p N k q : ℕ}
open scoped Matrix
variable {ρ : G →* M₂ K} {f : G → K}
def character (ρ : G →* M₂ K) (m : ℕ) (g : G) :=
  H (ρ g).trace (ρ g).det m
def translates (f : G → K) : Submodule K (G → K) :=
  Submodule.span K (Set.range fun g h => f (g*h))
lemma shift_mem (ρ : G →* M₂ K) (m : ℕ) (z : G) :
    (fun g => character ρ m (z*g)) ∈ space ρ m := by
  induction m using Nat.twoStepInduction with
  | zero => exact one_mem ρ 0
  | one => simpa only [mul_one,character,H] using mul_trace z (one_mem ρ 0)
  | more n hi hj => exact sub_mem (mul_trace z hj) (mul_det z hi)
lemma shift_le (ρ : G →* M₂ K) (m : ℕ) :
    translates (character ρ m) ≤ space ρ m := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact shift_mem ρ m g
theorem rank (ρ : G →* M₂ K) (m : ℕ) :
    Module.Finite K (translates (character ρ m)) ∧
      Module.finrank K (translates (character ρ m)) ≤ (m+1)^4 := by
  haveI hf : FiniteDimensional K (space ρ m) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have hu := shift_le ρ m
  refine ⟨Submodule.finiteDimensional_of_le hu,(Submodule.finrank_mono hu).trans ?_⟩
  have hcard : Fintype.card (Exps m) = (m+1)^4 := by
    simp [Exps,Fintype.card_fun]
  have hr := Fintype.card_range_le (mono (m:=m) ρ)
  unfold space
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card,← hcard]
  exact hr
end GLPrime.Harmonic
end
end
-- HighTrace.Central
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
variable {G K : Type*} [Group G] [Field K]
variable {t d x y : K} {m n p N k q : ℕ}
open scoped Matrix
variable {ρ : G →* M₂ K} {f : G → K}
theorem central (ρ : G →* M₂ K) (m : ℕ) (g h : G) :
    character ρ m (g*h) = character ρ m (h*g) := by
  rw [character,character,map_mul,map_mul,Matrix.trace_mul_comm,Matrix.det_mul,
    Matrix.det_mul,mul_comm (ρ g).det]
variable [TopologicalSpace G] [TopologicalSpace K] [IsTopologicalRing K]
lemma continuous_H {f g : G → K} (hf : Continuous f) (hg : Continuous g) (m : ℕ) :
    Continuous (fun x => H (f x) (g x) m) := by
  induction m using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact hf
  | more m hi hj => exact (hf.mul hj).sub (hg.mul hi)
lemma continuous (h : Continuous ρ) (m : ℕ) : Continuous (character ρ m) := by
  have he (i j : Fin 2) : Continuous (fun x => ρ x i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp h)
  apply continuous_H
  · simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
    exact (he 0 0).add (he 1 1)
  · simp only [Matrix.det_fin_two]
    exact ((he _ _).mul (he _ _)).sub ((he _ _).mul (he _ _))
end GLPrime.Harmonic
end
end
-- HighTrace.Data
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.GalChar GLPrime.CubicTrace GLPrime.Growth
open OGP GLPrime.Local
variable {p N k q m ℓ : ℕ} [Fact ℓ.Prime] {a b : ℕ → ℂ}
  {c g : GQ} {χ : DirichletCharacter ℂ N}
structure Table (ℓ : ℕ) [Fact ℓ.Prime] (c : GQ) (k : ℕ) (a : ℕ → ℂ) where
  E : Type
  [field : Field E]
  [nf : NumberField E]
  arch : E →+* ℂ
  localMap : E →+* ℚ_[ℓ]
  ρ : GQ →* M₂ ℚ_[ℓ]
  cont : Continuous ρ
  odd : (ρ c).det = -1
  primes : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    (∀ A : ClosurePlace, A.valuation (p:Ω) < 1 →
      ∀ i ∈ inertiaGroup GQ A, ρ i = 1) ∧
    ∀ m : ℕ, ∃ u : E, IsIntegral ℤ u ∧ arch u = a (p^m) ∧
      (∀ g : GQ, Arithmetic p g → character ρ m g = localMap u) ∧
      (∀ j : E →+* ℂ, ‖j u‖ ≤ (m+1:ℝ) * root k p ^ m)
instance coeffField (T : Table ℓ c k a) : Field T.E := T.field
instance coeffNumberField (T : Table ℓ c k a) : NumberField T.E := T.nf
theorem table (hf : OGP.Form N k χ a) (hc : IsComplexConj c) (B : ℕ) :
    ∃ ℓ : ℕ, B < ℓ ∧ ∃ hp : Fact ℓ.Prime, Nonempty (Table ℓ c k a) := by
  obtain ⟨ℓ,hℓ,hp,E,_,_,i,j,ρ,hρ,hd,hr⟩ := Pseudo.realization hf hc B
  refine ⟨ℓ,hℓ,hp,⟨⟨E,i,j,ρ,hρ,hd,?_⟩⟩⟩
  filter_upwards [hr,pure_pairs hf] with p he hq hpt
  obtain ⟨hu,x,y,hx,hy,h₁,h₂,hg⟩ := he
  refine ⟨fun _ ha _ hy => hu.inertia ha hy,fun m => ⟨H x y m,H_int hx hy _,?_,?_,?_⟩⟩
  · rw [H_map,h₁,h₂,power hf hpt.out]
  · intro g h
    rw [character,(hg g h).1,(hg g h).2,H_map]
  · have hh : Pair p k (i x) (i y) := by rw [h₁,h₂];exact hq
    exact fun f => bound_all hh f m
theorem Table.all (T : Table ℓ c k a) (m : ℕ) :
    Continuous (character T.ρ m) ∧
    (∀ g h, character T.ρ m (g*h) = character T.ρ m (h*g)) ∧
    Module.Finite ℚ_[ℓ] (translates (character T.ρ m)) ∧
    Module.finrank ℚ_[ℓ] (translates (character T.ρ m)) ≤ (m+1)^4 :=
  ⟨continuous T.cont m,central T.ρ m,rank T.ρ m⟩
end GLPrime.Harmonic
end
end
-- Powers.Forms
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open Polynomial
open scoped Matrix
variable {K G : Type*} [Field K] [Group G] {m n i j : ℕ} {x y z : K}
  {A B : M₂ K} {P Q : K[X]}
def affine (x y : K) := C x * X + C y
def row (A : M₂ K) (i j : ℕ) :=
  affine (A 0 0) (A 0 1)^i * affine (A 1 0) (A 1 1)^j
def act (m : ℕ) (A : M₂ K) : Matrix (Fin (m+1)) (Fin (m+1)) K :=
  fun i j => (row A i.val (m-i.val)).coeff j.val
lemma aff_degree (x y : K) : (affine x y).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le (by
    exact (natDegree_mul_le.trans (by simp))) (by simp)
lemma row_degree (A : M₂ K) (i j : ℕ) : (row A i j).natDegree ≤ i+j := by
  unfold row
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_pow]
  gcongr
  · simpa only [Nat.mul_one] using Nat.mul_le_mul_left i (aff_degree (A 0 0) (A 0 1))
  · simpa only [Nat.mul_one] using Nat.mul_le_mul_left j (aff_degree (A 1 0) (A 1 1))
lemma aff_zero (x y : K) (P : K[X]) :
    (affine x y * P).coeff 0 = y * P.coeff 0 := by
  simp [affine,add_mul,mul_assoc]
lemma aff_next (x y : K) (P : K[X]) (i : ℕ) :
    (affine x y * P).coeff (i+1) = x * P.coeff i + y * P.coeff (i+1) := by
  simp [affine,add_mul,mul_assoc]
lemma inc_left (A : M₂ K) (i j : ℕ) :
    row A (i+1) j = affine (A 0 0) (A 0 1) * row A i j := by
  rw [row,row,pow_succ',mul_assoc]
lemma inc_right (A : M₂ K) (i j : ℕ) :
    row A i (j+1) = affine (A 1 0) (A 1 1) * row A i j := by
  rw [row,row,pow_succ',mul_left_comm]
lemma row_top (A : M₂ K) (i : ℕ) : (row A i 0).coeff i = A 0 0 ^ i := by
  induction i with
  | zero => simp [row]
  | succ i h =>
    have he : (row A i 0).coeff (i+1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((row_degree _ _ _).trans_lt (by omega))
    rw [inc_left,aff_next,h,he,mul_zero,add_zero,pow_succ']
end GLPrime.Harmonic
end
end
-- Powers.Sum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open Polynomial
open scoped Matrix
variable {K G : Type*} [Field K] [Group G] {m n i j : ℕ} {x y z : K}
  {A B : M₂ K} {P Q : K[X]}
def diagonalSum (A : M₂ K) (n : ℕ) :=
  ∑ i ∈ range (n+1), (row A i (n-i)).coeff i
def below (A : M₂ K) (n : ℕ) :=
  ∑ i ∈ range n, (row A (i+1) (n-(i+1))).coeff i
lemma diagonal_next (A : M₂ K) (n : ℕ) :
    diagonalSum A (n+1) =
      A 1 1 * diagonalSum A n + (A 0 0)^(n+1) + A 1 0 * below A n := by
  rw [diagonalSum, sum_range_succ,tsub_self,row_top,diagonalSum,below,
    Finset.mul_sum,Finset.mul_sum, sum_range_succ' (fun i => (row A i (n+1-i)).coeff i),
    sum_range_succ' (fun i => A 1 1 * (row A i (n-i)).coeff i)]
  rw [tsub_zero,tsub_zero,inc_right,aff_zero]
  have he : (∑ i ∈ range n, (row A (i+1) (n+1-(i+1))).coeff (i+1)) =
      (∑ i ∈ range n, A 1 0 * (row A (i+1) (n-(i+1))).coeff i) +
      (∑ i ∈ range n, A 1 1 * (row A (i+1) (n-(i+1))).coeff (i+1)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show n+1-(i+1) = n-(i+1)+1 by omega,inc_right,aff_next]
  rw [he]
  ring
lemma below_next (A : M₂ K) (n : ℕ) :
    below A (n+1) = A 0 0 * below A n + A 0 1 * diagonalSum A n := by
  rw [below,below,diagonalSum,mul_sum,mul_sum,
    sum_range_succ' (fun i => (row A (i+1) (n+1-(i+1))).coeff i),
    sum_range_succ' (fun i => A 0 1 * (row A i (n-i)).coeff i)]
  rw [← add_assoc,← sum_add_distrib,inc_left,aff_zero,Nat.add_sub_add_right]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_add_right,inc_left,aff_next]
lemma diagonal_H (A : M₂ K) (m : ℕ) :
    diagonalSum A m = H A.trace A.det m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [diagonalSum,H,row]
  | one => rw [diagonal_next A 0];simp [diagonalSum,H,row,below,Matrix.trace,Fin.sum_univ_two, add_comm]
  | more n hi hj =>
    rw [H,← hi,← hj,diagonal_next A (n+1),below_next,diagonal_next A n,
      Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.diag_apply,
      pow_succ _ (n+1)]
    ring
lemma trace (A : M₂ K) (m : ℕ) :
    (act m A).trace = H A.trace A.det m := by
  rw [← diagonal_H,diagonalSum,Matrix.trace,Finset.sum_range]
  rfl
end GLPrime.Harmonic
end
end
-- Powers.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open Polynomial
open scoped Matrix
variable {K G : Type*} [Field K] [Group G] {m n i j : ℕ} {x y z : K}
  {A B : M₂ K} {P Q : K[X]}
def evaluate (m : ℕ) (P u v : K[X]) :=
  ∑ j ∈ range (m+1), C (P.coeff j) * u^j * v^(m-j)
lemma evaluate_affine (h : P.natDegree ≤ m) (a b : K) (u v : K[X]) :
    evaluate (m+1) (affine a b * P) u v =
      (C a * u + C b * v) * evaluate m P u v := by
  let w (r : ℕ) (c : K) := C c * u^r * v^(m+1-r)
  have hs (r : ℕ) : w r (b * P.coeff r) =
      (C b * v) * (C (P.coeff r) * u^r * v^(m-r)) := by
    by_cases hr : r ≤ m
    · unfold w
      rw [show m+1-r = m-r+1 by omega,pow_succ,map_mul]
      ring
    simp [w,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h (by omega : m < r))]
  have ht (r : ℕ) : w (r+1) (a * P.coeff r) =
      (C a * u) * (C (P.coeff r) * u^r * v^(m-r)) := by
    unfold w
    rw [Nat.add_sub_add_right,pow_succ,map_mul]
    ring
  have hu (r : ℕ) : w (r+1) ((affine a b * P).coeff (r+1)) =
      w (r+1) (a*P.coeff r) + w (r+1) (b*P.coeff (r+1)) := by
    simp only [w,aff_next,map_add,add_mul]
  have hv : (∑ r ∈ range (m+1), w (r+1) (b*P.coeff (r+1))) + w 0 (b*P.coeff 0) =
      ∑ r ∈ range (m+1), w r (b*P.coeff r) := by
    rw [← sum_range_succ' (fun r => w r (b*P.coeff r)),sum_range_succ]
    simp [w,coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega : m < m+1))]
  change (∑ r ∈ range (m+1+1), w r ((affine a b * P).coeff r)) = _
  rw [sum_range_succ',aff_zero]
  simp only [hu,sum_add_distrib]
  rw [add_assoc,hv]
  simp only [ht,hs,← Finset.mul_sum,← add_mul,evaluate]
def upper (A : M₂ K) := affine (A 0 0) (A 0 1)
def lower (A : M₂ K) := affine (A 1 0) (A 1 1)
lemma eval_row (A B : M₂ K) (i j : ℕ) :
    evaluate (i+j) (row A i j) (upper B) (lower B) = row (A*B) i j := by
  have he (k : Fin 2) : C (A k 0) * upper B + C (A k 1) * lower B =
      affine ((A*B) k 0) ((A*B) k 1) := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two,upper,lower,affine,map_add,map_mul]
    ring
  induction i with
  | zero =>
    induction j with
    | zero => simp [evaluate,row]
    | succ j hj =>
      rw [← Nat.add_assoc,inc_right,inc_right,evaluate_affine (row_degree _ _ _),hj,he]
  | succ i hi =>
    rw [Nat.succ_add,inc_left,inc_left,evaluate_affine (row_degree _ _ _),hi,he]
lemma act_mul (m : ℕ) (A B : M₂ K) : act m (A*B) = act m A * act m B := by
  ext i j
  have h := eval_row A B i.val (m-i.val)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] at h
  change (row (A*B) i.val (m-i.val)).coeff j.val = _
  rw [← h,evaluate,Finset.sum_range,← lcoeff_apply,map_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lcoeff_apply,mul_assoc,coeff_C_mul]
  rfl
end GLPrime.Harmonic
end
end
-- Powers.Diagonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open Polynomial
open scoped Matrix
variable {K G : Type*} [Field K] [Group G] {m n i j : ℕ} {x y z : K}
  {A B : M₂ K} {P Q : K[X]}
def spectral (m : ℕ) (a d : K) (i : Fin (m+1)) := a^i.val*d^(m-i.val)
lemma act_diagonal (a d : K) (m : ℕ) :
    act m !![a,0;0,d] = Matrix.diagonal (spectral m a d) := by
  ext i j
  change ((C a * X + C 0)^i.val * (C 0 * X + C d)^(m-i.val)).coeff j.val = _
  rw [map_zero,add_zero,zero_mul,zero_add,mul_pow,← map_pow,← map_pow,coeff_mul_C,coeff_C_mul,
    coeff_X_pow,Matrix.diagonal_apply]
  simp [Fin.val_inj,mul_ite,ite_mul,eq_comm,spectral]
lemma act_one (m : ℕ) : act m (1:M₂ K) = 1 := by
  have h : (1:M₂ K) = !![1,0;0,1] := by ext i j;fin_cases i <;> fin_cases j <;> simp
  rw [h,act_diagonal]
  ext i j
  simp [Matrix.diagonal_apply,spectral,Matrix.one_apply]
def representation (m : ℕ) (ρ : G →* M₂ K) : G →* Matrix (Fin (m+1)) (Fin (m+1)) K where
  toFun g := act m (ρ g)
  map_one' := by rw [map_one,act_one]
  map_mul' g h := by rw [map_mul,act_mul]
lemma corner_A (A : M₂ K) (i : Fin (m+1)) :
    act m A i 0 = A 0 1 ^ i.val * A 1 1 ^ (m-i.val) := by
  change (row A i.val (m-i.val)).coeff 0 = _
  rw [coeff_zero_eq_eval_zero]
  simp [row,affine]
lemma corner_B (hc : A 1 0 ≠ 0) (hd : A 1 1 ≠ 0) (i : Fin (m+1)) [CharZero K] :
    act m A 0 i ≠ 0 := by
  have he : affine (A 1 0) (A 1 1) =
      C (A 1 0) * (X + C (A 1 1 / A 1 0)) := by
    rw [affine,mul_add,← map_mul,mul_div_cancel₀ _ hc]
  change (row A 0 (m-0)).coeff i.val ≠ _
  rw [row,he,pow_zero,one_mul,tsub_zero,mul_pow,← map_pow,coeff_C_mul,coeff_X_add_C_pow]
  have hi : 0 < m.choose i.val := Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  exact mul_ne_zero (pow_ne_zero _ hc) (mul_ne_zero
    (pow_ne_zero _ (div_ne_zero hd hc)) (Nat.cast_ne_zero.mpr hi.ne'))
lemma corner_C (A : M₂ K) (m : ℕ) :
    act m A 0 (Fin.last m) = A 1 0 ^ m := by
  let B : M₂ K := !![A 1 0,A 1 1;0,0]
  simpa [act,row,B] using row_top B m
end GLPrime.Harmonic
end
end
-- Powers.Project
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open scoped Matrix
variable {K G : Type*} [Field K] [Group G] {m n : ℕ} {i j : Fin n} {b v : K}
  {A B : Matrix (Fin n) (Fin n) K} {S : G →* Matrix (Fin n) (Fin n) K}
  {ψ : G →* K} {q w : Fin n → K} {x y : G}
lemma isolate (hq : Function.Injective q)
    (h : ∀ r : ℕ, (∑ j, w j * q j ^ r) = v * b^r) (i : Fin n) :
    w i = 0 ∨ q i = b := by
  have hs : (fun j => w j * (q j - b)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hq
    intro r
    have he (j : Fin n) : w j * (q j - b) * q j ^ (r:ℕ) =
        w j * q j ^ (r.val+1) - b * (w j * q j ^ (r:ℕ)) := by rw [pow_succ];ring
    simp only [he,sum_sub_distrib,← Finset.mul_sum,h]
    ring
  simpa only [Pi.zero_apply,mul_eq_zero,sub_eq_zero] using congrFun hs i
lemma weight_only (hq : Function.Injective q) (hi : q i = b)
    (h : ∀ r : ℕ, (∑ j, w j * q j ^ r) = v * b^r) : v = w i := by
  have he : (∑ j, w j) = v := by simpa using h 0
  rw [← he]
  refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
  exact (isolate hq h j).resolve_right fun hh => hj (hq (hh.trans hi.symm))
lemma diag_pow (hx : S x = Matrix.diagonal q) (r : ℕ) :
    S (x^r) = Matrix.diagonal (fun j => q j ^ r) := by
  rw [map_pow,hx,Matrix.diagonal_pow]
  congr 1
lemma trace_diag (A : Matrix (Fin n) (Fin n) K) (q : Fin n → K) :
    (Matrix.diagonal q * A).trace = ∑ i, A i i * q i := by
  simp [Matrix.trace,Matrix.diagonal_mul,mul_comm]
lemma weight_expansion {M : Matrix (Fin n) (Fin n) K}
    (hpsi : ∀ g, ψ g = (S g * M).trace) (hx : S x = Matrix.diagonal q)
    (g : G) (r : ℕ) :
    (∑ j, (S g * M) j j * q j ^ r) = ψ g * ψ x^r := by
  rw [← trace_diag (S g * M) (fun j => q j ^ r),← diag_pow hx,← Matrix.mul_assoc,← map_mul,
    ← hpsi,map_mul,map_pow,mul_comm]
end GLPrime.Harmonic
end
end
-- Powers.Weight
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open scoped Matrix
variable {K G : Type*} [Field K] [Group G] {m n : ℕ} {i j : Fin n} {b v : K}
  {A B : Matrix (Fin n) (Fin n) K} {S : G →* Matrix (Fin n) (Fin n) K}
  {ψ : G →* K} {q w : Fin n → K} {x y : G}
lemma bridge (A B : Matrix (Fin n) (Fin n) K) (q : Fin n → K) (i : Fin n) :
    (A * Matrix.diagonal q * B) i i = ∑ j, (A i j * B j i) * q j := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]
  ring
lemma obtain_weight {M : Matrix (Fin n) (Fin n) K}
    (hpsi : ∀ g, ψ g = (S g * M).trace) (hx : S x = Matrix.diagonal q)
    (hq : Function.Injective q) :
    ∃ i : Fin n, q i = ψ x ∧ ∀ g, ψ g = S g i i := by
  obtain ⟨i,hi⟩ : ∃ i, (S 1 * M) i i ≠ 0 := by
    by_contra! he
    have h := hpsi 1
    rw [map_one] at h
    simp only [Matrix.trace,Matrix.diag_apply,he,Finset.sum_const_zero] at h
    exact one_ne_zero h
  have e := (isolate hq (weight_expansion hpsi hx 1) i).resolve_left hi
  have hh (g) : ψ g = (S g * M) i i := weight_only (w:=fun j => (S g * M) j j) hq e (weight_expansion hpsi hx g)
  have hu : M i i = 1 := by simpa using (hh 1).symm
  refine ⟨i,e,fun g => ?_⟩
  have ht (r : ℕ) : (∑ j, (S g i j * M j i) * q j ^ r) = ψ g * ψ x^r := by
    rw [← bridge (S g) M (fun j => q j ^ r) i,← diag_pow hx,← map_mul,← hh,map_mul,map_pow]
  simpa only [hu,mul_one] using weight_only hq e ht
lemma block_zero (hpsi : ∀ g, ψ g = S g i i) (hx : S x = Matrix.diagonal q)
    (hq : Function.Injective q) (hi : q i = ψ x) (hj : j ≠ i) (g h : G) :
    S g i j * S h j i = 0 := by
  have ht (r : ℕ) : (∑ j, (S g i j * S h j i) * q j ^ r) = (ψ g * ψ h) * ψ x^r := by
    rw [← bridge (S g) (S h) (fun j => q j ^ r) i,← diag_pow hx,← map_mul,← map_mul,← hpsi,
      map_mul,map_mul,map_pow]
    ring
  exact (isolate hq ht j).resolve_right (fun he => hj (hq (he.trans hi.symm)))
lemma factor {f : G → K} (h : f ∈ translates (fun g => (S g).trace)) :
    ∃ M : Matrix (Fin n) (Fin n) K, ∀ g, f g = (S g * M).trace := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x,rfl⟩ := hf
    exact ⟨S x,fun g => by dsimp;rw [map_mul,Matrix.trace_mul_comm]⟩
  | zero => exact ⟨0,fun g => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨A,ha⟩ := hf
    obtain ⟨B,hb⟩ := hg
    exact ⟨A+B,fun g => by rw [Pi.add_apply,ha,hb,mul_add,Matrix.trace_add]⟩
  | smul c f _ hf =>
    obtain ⟨A,ha⟩ := hf
    exact ⟨c • A,fun g => by rw [Pi.smul_apply,ha,Matrix.mul_smul,Matrix.trace_smul]⟩
end GLPrime.Harmonic
end
end
-- Powers.Large
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open Polynomial
open scoped Matrix
variable {K G : Type*} [Field K] [Group G] {m n i j : ℕ} {x y z : K}
  {A B : M₂ K} {P Q : K[X]}
variable {a d : K} {ρ : G →* M₂ K} {u v : G}
structure Pivot (ρ : G →* M₂ K) (u v : G) (a d : K) : Prop where
  first : ρ u = !![a,0;0,d]
  unit_a : a ≠ 0
  unit_d : d ≠ 0
  split : ∀ n : ℕ, 0 < n → a^n ≠ d^n
  upper : ρ v 0 1 ≠ 0
  lower : ρ v 1 0 ≠ 0
  last : ρ v 1 1 ≠ 0
def Large (ρ : G →* M₂ K) := ∃ u v a d, Pivot ρ u v a d
lemma Pivot.ne (h : Pivot ρ u v a d) {i j : Fin (m+1)} (ht : i < j) :
    spectral m a d i ≠ spectral m a d j := by
  intro he
  have hij : i.val < j.val := ht
  have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
  let t := j.val-i.val
  have e : m-i.val = t+(m-j.val) := by unfold t;omega
  have e' : j.val = i.val + t := by unfold t;omega
  unfold spectral at he
  rw [e,pow_add,show a^j.val = a^i.val * a^t from by rw [← pow_add,← e'],mul_assoc,
    mul_right_inj' (pow_ne_zero _ h.unit_a)] at he
  exact h.split t (Nat.sub_pos_of_lt hij) (mul_right_cancel₀ (pow_ne_zero _ h.unit_d) he.symm)
lemma Pivot.distinct (h : Pivot ρ u v a d) (m : ℕ) : Function.Injective (spectral m a d) := by
  intro i j he
  exact le_antisymm (not_lt.mp (fun ht => h.ne ht he.symm)) (not_lt.mp (fun ht => h.ne ht he))
theorem Large.excludes [CharZero K] (h : Large ρ) (hm : 0 < m) (ψ : G →* K) :
    (ψ : G → K) ∉ translates (character ρ m) := by
  rintro hf
  obtain ⟨u,v,a,d,h⟩ := h
  let S := representation m ρ
  have he : character ρ m = fun g => (S g).trace := funext fun g => (trace _ _).symm
  rw [he] at hf
  obtain ⟨M,hM⟩ := factor hf
  have hu : S u = Matrix.diagonal (spectral m a d) := by
    change act m (ρ u) = _
    rw [h.first,act_diagonal]
  obtain ⟨i,hi,hh⟩ := obtain_weight (ψ:=ψ) hM hu (h.distinct _)
  by_cases hi' : i = 0
  · subst i
    have hn : Fin.last m ≠ 0 := fun he => hm.ne' (congrArg Fin.val he)
    have hz := block_zero hh hu (h.distinct _) hi hn v v
    change act m (ρ v) _ _ * act m (ρ v) _ _ = _ at hz
    rw [corner_C,corner_A,Fin.val_last,tsub_self,pow_zero,mul_one] at hz
    exact mul_ne_zero (pow_ne_zero _ h.lower) (pow_ne_zero _ h.upper) hz
  have hz := block_zero hh hu (h.distinct _) hi (Ne.symm hi') v v
  change act m (ρ v) _ _ * act m (ρ v) _ _ = _ at hz
  rw [corner_A] at hz
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.upper) (pow_ne_zero _ h.last))
    (corner_B h.lower h.last i) hz
end GLPrime.Harmonic
end
end
-- MatrixImage.Mix
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open scoped Matrix
variable {K L G : Type*} [Field K] [Field L] [Group G] {a b c d : K} {ρ : G →* M₂ K} {u v : G}
def Commuting (ρ : G →* M₂ K) : Prop :=
  ∀ g h z, (ρ (g*h*z)).trace = (ρ (h*g*z)).trace
lemma commuting_of_zero (h : (∀ g, ρ g 0 1 = 0) ∨ (∀ g, ρ g 1 0 = 0)) : Commuting ρ := by
  intro g y z
  rcases h with h|h <;>
    simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,h] <;> ring
lemma det_ne (ρ : G →* M₂ K) (g : G) : (ρ g).det ≠ 0 :=
  isUnit_iff_ne_zero.mp (((Group.isUnit g).map ρ).map Matrix.detMonoidHom)
lemma endpoints (h : ρ v 0 1 = 0 ∨ ρ v 1 0 = 0) : ρ v 0 0 ≠ 0 ∧ ρ v 1 1 ≠ 0 := by
  have he := det_ne ρ v
  rw [Matrix.det_fin_two,mul_eq_zero.mpr h,sub_zero] at he
  exact mul_ne_zero_iff.mp he
def Mixed (ρ : G →* M₂ K) (v : G) := ρ v 0 1 ≠ 0 ∧ ρ v 1 0 ≠ 0
lemma mixed_exists (h : ¬Commuting ρ) : ∃ v, Mixed ρ v := by
  have ht := mt commuting_of_zero h
  push Not at ht
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := ht
  by_cases hu : ρ x 1 0 = 0
  · by_cases hv : ρ y 0 1 = 0
    · have h₁ := (endpoints (Or.inr hu)).2
      have h₂ := (endpoints (Or.inl hv)).2
      refine ⟨x*y,?_⟩
      simpa only [Mixed,map_mul,Matrix.mul_apply,Fin.sum_univ_two,hu,hv,zero_mul,mul_zero,
        zero_add] using And.intro (mul_ne_zero hx h₂) (mul_ne_zero h₁ hy)
    exact ⟨y,hv,hy⟩
  exact ⟨x,hx,hu⟩
lemma anti (h : ∀ g, Mixed ρ g → ρ g 1 1 = 0) (hv : Mixed ρ v) :
    ρ v 0 0 = 0 ∧ ρ v 1 1 = 0 := by
  have hd := h _ hv
  refine ⟨?_,hd⟩
  by_contra ha
  have hm : Mixed ρ (v*v) := by
    simpa only [Mixed,map_mul,Matrix.mul_apply,Fin.sum_univ_two,hd,zero_mul,mul_zero,add_zero]
      using And.intro (mul_ne_zero ha hv.1) (mul_ne_zero hv.2 ha)
  have he := h _ hm
  rw [map_mul,Matrix.mul_apply,Fin.sum_univ_two,hd,zero_mul,add_zero] at he
  exact mul_ne_zero hv.2 hv.1 he
end GLPrime.Harmonic
end
end
