import Conjectures.Goldbach.Ogp01AnglesTypical.Book009Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book011Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book016Orbit
import Conjectures.Goldbach.Ogp01AnglesTypical.Book043World
import Conjectures.Goldbach.Ogp01AnglesTypical.Book046Transfer
import Conjectures.Goldbach.Ogp01AnglesTypical.Book047Eich
import Conjectures.Goldbach.Ogp01AnglesTypical.Book054SmoothedMass
import Conjectures.Goldbach.Ogp01AnglesTypical.Book082HighTrace
import Conjectures.Goldbach.Ogp01AnglesTypical.Book083Exponents
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- AuxEis.Lattice
section
namespace GLPrime.BaseAuxEisLattice
alias zpow_negBase := zpow_neg
end GLPrime.BaseAuxEisLattice
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Complement
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
abbrev Cell := Fin 2 → ℤ
def piece (u : ℕ) (t : ZMod 3) (τ : ℍ) (r : Cell) : ℂ :=
  if (r 0:ZMod 3) = t then eisSummand (↑(u+1:ℕ)) r τ else 0
def gridSum (u : ℕ) (t : ZMod 3) (τ : ℍ) := ∑' r, piece u t τ r
def horizontal (u : ℕ) (t : ZMod 3) (τ : ℍ) (m : ℤ) :=
  ∑' y : ℤ, piece u t τ ![m,y]
lemma summed (hu : 2 ≤ u) (t : ZMod 3) (τ : ℍ) : Summable (piece u t τ) := by
  apply ((summable_eisSummand (k:=↑(u+1:ℕ)) (by omega) τ).indicator {r | (r 0:ZMod 3) = t}).congr
  intro r
  simp [Set.indicator,piece]
lemma negated (u : ℕ) (t : ZMod 3) (τ : ℍ) (r : Cell) :
    piece u t τ (-r) = (-1:ℂ)^(u+1) * piece u (-t) τ r := by
  simp only [piece,Pi.neg_apply,Int.cast_neg,neg_eq_iff_eq_neg]
  split
  · simp only [eisSummand,Pi.neg_apply,Int.cast_neg,neg_mul,← neg_add,
      GLPrime.BaseAuxEisLattice.zpow_negBase,zpow_natCast]
    rw [neg_eq_neg_one_mul (_ + _),mul_pow,mul_inv,← inv_pow]
    simp
  simp
lemma minus (u : ℕ) (t : ZMod 3) (τ : ℍ) :
    gridSum u t τ = (-1:ℂ)^(u+1) * gridSum u (-t) τ := by
  rw [gridSum,gridSum,← tsum_comp_neg,← tsum_mul_left]
  exact tsum_congr (negated _ _ _)
lemma split (hu : 2 ≤ u) (τ : ℍ) :
    gridSum u 1 τ = (∑' m : ℕ+, horizontal u 1 τ m) +
        (-1:ℂ)^(u+1) * ∑' m : ℕ+, horizontal u (-1) τ m := by
  have hs : Summable fun p : ℤ × ℤ => piece u 1 τ ![p.1,p.2] :=
    (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summed hu 1 τ)
  have h : gridSum u 1 τ = ∑' m, horizontal u 1 τ m := by
    rw [gridSum,← (finTwoArrowEquiv ℤ).symm.tsum_eq]
    exact hs.tsum_prod
  have ht : Summable (horizontal u 1 τ) := hs.prod
  have h₀ : horizontal u 1 τ 0 = 0 := by simp [horizontal,piece]
  rw [h,tsum_int_eq_zero_add_tsum_pnat ht,h₀,zero_add,← tsum_mul_left]
  congr 1
  exact tsum_congr fun m => by
    rw [horizontal,horizontal,← tsum_comp_neg,← tsum_mul_left]
    exact tsum_congr fun y => by
      rw [show ![-(m:ℤ),-y] = -![(m:ℤ),y] from by funext i;fin_cases i <;> rfl,negated]
end GLPrime.Complement
end
end

-- AuxEis.Expansion
section
namespace GLPrime.BaseAuxEisExpansion
alias zpow_negBase := zpow_neg
end GLPrime.BaseAuxEisExpansion
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Complement
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
def scale (u : ℕ) := ((-2 * π * Complex.I) ^ (u+1) / (u.factorial:ℂ))
lemma scale_ne (u : ℕ) : scale u ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero))
    (by exact_mod_cast Nat.factorial_ne_zero _)
def leg (u : ℕ) (t : ZMod 3) (m d : ℕ) : ℂ :=
  if (m:ZMod 3) = t then (d:ℂ)^u else 0
def charge (u : ℕ) (t : ZMod 3) (n : ℕ) :=
  ∑ r ∈ n.divisorsAntidiagonal, leg u t r.1 r.2
def tile (u : ℕ) (t : ZMod 3) (z : ℂ) (p : ℕ+ × ℕ+) :=
  leg u t p.1 p.2 * z ^ (p.1 * p.2 : ℕ)
lemma sum_tile (u : ℕ) (t : ZMod 3) (hz : ‖z‖ < 1) : Summable (tile u t z) := by
  refine Summable.of_norm_bounded (summable_prod_mul_pow u hz).norm (fun p => ?_)
  simp only [tile,leg,norm_mul,norm_pow]
  split
  · rw [norm_pow]
  simp only [norm_zero,zero_mul]
  positivity
lemma sum_charge (u : ℕ) (t : ZMod 3) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => charge u t n * z ^ n)
      (∑' m : ℕ+, ∑' d : ℕ+, tile u t z (m,d)) := by
  have hs := sum_tile u t hz
  rw [← hs.tsum_prod]
  have h : Summable (tile u t z ∘ sigmaAntidiagonalEquivProd) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hs
  have hh : HasSum (fun n : ℕ+ => charge u t n * z ^ (n:ℕ))
      (∑' p, tile u t z p) := by
    rw [← sigmaAntidiagonalEquivProd.tsum_eq (tile u t z)]
    apply h.hasSum.sigma
    intro n
    convert hasSum_fintype _ using 1
    rw [charge,sum_mul,← sum_attach]
    symm
    exact sum_congr rfl fun r _ => by
      change leg u t r.val.1 r.val.2 * z^(r.val.1*r.val.2) = _
      rw [(Nat.mem_divisorsAntidiagonal.mp r.property).1]
  simpa [charge] using (hasSum_pnat_iff (f:=fun n => charge u t n * z ^ n)).mp hh
def atMultiple (m : ℕ+) (τ : ℍ) : ℍ := ⟨(m:ℕ)*(τ:ℂ),by
  simpa using τ.im_pos⟩
lemma at_multiple (m : ℕ+) (τ : ℍ) :
    Complex.exp (2 * π * Complex.I * atMultiple m τ) = Registry.qt 1 τ ^ (m:ℕ) := by
  unfold Registry.qt Function.Periodic.qParam atMultiple
  rw [← Complex.exp_nat_mul]
  congr 1;push_cast;ring
lemma fourier (hu : 2 ≤ u) (t : ZMod 3) (τ : ℍ) (m : ℕ+) :
    horizontal u t τ m = scale u * ∑' d : ℕ+, tile u t (qt 1 τ) (m,d) := by
  by_cases h : ((m:ℕ):ZMod 3) = t
  · have he : horizontal u t τ m =
        ∑' d : ℤ, 1 / ((atMultiple m τ:ℂ) + d) ^ (u+1) := by
      exact tsum_congr fun i => by
        simp only [piece,cons_val_zero,Int.cast_natCast,h,ite_true,eisSummand,
          cons_val_one,GLPrime.BaseAuxEisExpansion.zpow_negBase,zpow_natCast,atMultiple,one_div]
    rw [he,qExpansion_identity_pnat (k:=u) (by omega),at_multiple]
    simp only [scale,tile,leg,h,ite_true,← pow_mul]
  have h0 (y : ℤ) : piece u t τ ![(m:ℤ),y] = 0 := by simp [piece,h]
  simp [horizontal,h0,tile,leg,h]
end GLPrime.Complement
end
end

-- AuxEis.Normalized
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Complement
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
open GLPrime.Eisen.Coeff
def coeff (u n : ℕ) := charge u 1 n + (-1:ℂ)^(u+1) * charge u (-1) n
def aux (u : ℕ) (τ : ℍ) := gridSum u 1 τ / scale u
lemma fixed (σ : ℂ ≃+* ℂ) (u n : ℕ) : σ (coeff u n) = coeff u n := by
  simp only [coeff,charge,leg,map_add,map_mul,map_pow,map_neg,map_one,map_sum,
    apply_ite σ,map_natCast,map_zero]
lemma first (u : ℕ) : coeff u 1 = 1 := by
  have he : (1:ZMod 3) ≠ -1 := by decide
  simp [coeff,charge,leg,he]
lemma disk (u : ℕ) : InDisk (coeff u) := by
  intro z hz
  simp only [coeff,add_mul,mul_assoc]
  exact (sum_charge u 1 hz).summable.add
    ((sum_charge u (-1) hz).summable.mul_left _)
lemma expansion (hu : 2 ≤ u) : SeriesAt (aux u) (PowerSeries.mk (coeff u)) 1 := by
  intro τ
  have h := (sum_charge u 1 (qt_inside (N:=1) τ)).add
    ((sum_charge u (-1) (qt_inside (N:=1) τ)).mul_left ((-1:ℂ)^(u+1)))
  have ha (t : ZMod 3) : (∑' m : ℕ+, horizontal u t τ m) / scale u =
      ∑' m : ℕ+, ∑' d : ℕ+, tile u t (qt 1 τ) (m,d) := by
    simp_rw [fourier hu,tsum_mul_left]
    rw [mul_div_cancel_left₀ _ (scale_ne u)]
  simp only [aux,split hu,add_div,mul_div_assoc,ha]
  simpa only [coeff,PowerSeries.coeff_mk,smul_eq_mul,add_mul,mul_assoc,Registry.qt] using h
lemma hol (hu : 2 ≤ u) : MDiff (aux u) := by
  have ha : aux u = fun τ => diskSum (coeff u) (qt 1 τ) := by
    funext τ
    simpa only [diskSum,PowerSeries.coeff_mk,smul_eq_mul,Registry.qt] using
      ((expansion hu) τ).tsum_eq.symm
  rw [ha];exact (disk u).hol 1
end GLPrime.Complement
end
end

-- AuxEis.Allowance
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Complement
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
def volume (u : ℕ) (τ : ℍ) : ℝ :=
  ∑' r : Cell, ‖eisSummand (↑(u+1:ℕ)) r τ‖
lemma volume_move (u : ℕ) (A : DM.SL) (τ : ℍ) :
    volume u (A • τ) = ‖Registry.top (↑(u+1:ℕ)) A τ‖ * volume u τ := by
  rw [volume,volume,← (pairChange A).tsum_eq (fun r => ‖eisSummand (↑(u+1:ℕ)) r τ‖),← tsum_mul_left]
  exact tsum_congr fun r => by
    rw [eisSummand_SL2_apply,norm_mul];rfl
lemma volume_normal (hu : 2 ≤ u) (τ : ℍ) :
    ‖aux u τ‖ ≤ volume u τ / ‖scale u‖ := by
  rw [aux,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply le_trans (norm_tsum_le_tsum_norm (summed hu 1 τ).norm)
  exact (summed hu 1 τ).norm.tsum_le_tsum (fun r => by
    unfold piece;split;exact le_rfl;rw [norm_zero];exact norm_nonneg _)
    (summable_norm_eisSummand (by omega) τ)
lemma volume_bound (hu : 2 ≤ u) : ∃ C : ℝ, ∀ τ : ℍ, 1 ≤ τ.im → volume u τ ≤ C := by
  let k : ℤ := (↑(u+1:ℕ))
  let a : ℍ := ⟨⟨1,1⟩,one_pos⟩
  refine ⟨∑' x : Cell, r a ^ (-k) * ‖x‖ ^ (-k),?_⟩
  intro τ ht
  obtain ⟨n,hn⟩ := ModularGroup_T_zpow_mem_verticalStrip τ (show 0 < (1:ℕ) by decide)
  simp only [Nat.cast_one,one_mul] at hn
  have h : trans n • τ ∈ verticalStrip 1 1 := verticalStrip_anti_right 1 ht hn
  have he : Registry.top k (trans n) τ = 1 := by
    rw [Registry.top,ModularGroup.denom_apply,DM.trans_eq];simp
  have hv : volume u (trans n • τ) = volume u τ := by
    rw [volume_move,he,norm_one,one_mul]
  rw [← hv]
  have hk : (3:ℤ) ≤ k := by unfold k;omega
  have hk' : (2:ℝ) < k := by norm_cast
  apply (summable_norm_eisSummand hk _).tsum_le_tsum
  · intro x
    simp_rw [eisSummand,norm_zpow]
    exact mod_cast summand_bound_of_mem_verticalStrip (lt_trans two_pos hk').le x one_pos h
  exact mod_cast (summable_one_div_norm_rpow hk').mul_left (r a ^ (-k))
end GLPrime.Complement
end
end

-- AuxEis.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Complement
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
lemma first_coord (hc : (A 1 0:ZMod 3) = 0) : (A 0 0:ZMod 3) ≠ 0 := by
  have h := A.property
  change Matrix.det A.val = 1 at h
  rw [Matrix.det_fin_two] at h
  have hz := congrArg (Int.cast (R:=ZMod 3)) h
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,hc,mul_zero,sub_zero,Int.cast_one] at hz
  exact left_ne_zero_of_mul (hz.trans_ne one_ne_zero)
lemma grid_law (u : ℕ) (τ : ℍ) (hc : (A 1 0:ZMod 3) = 0) :
    gridSum u 1 (A • τ) = Registry.top (↑(u+1:ℕ)) A τ * gridSum u (A 0 0) τ := by
  rw [gridSum,gridSum,← (pairChange A).tsum_eq (piece u (A 0 0) τ),← tsum_mul_left]
  exact tsum_congr fun r => by
    change piece u 1 (A • τ) r = _ * piece u (A 0 0) τ (r ᵥ* A.val)
    have he : (((r ᵥ* A.val) 0 : ℤ):ZMod 3) = (r 0:ZMod 3) * A 0 0 := by
      simp [vecMul,dotProduct,Fin.sum_univ_two,hc]
    simp only [piece,he,mul_eq_right₀ (first_coord hc),eisSummand_SL2_apply,Registry.top]
    split <;> simp
lemma signs (u : ℕ) (hc : (A 1 0:ZMod 3) = 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ τ : ℍ,
      aux u (A • τ) = Registry.top (↑(u+1:ℕ)) A τ * ε * aux u τ := by
  have h : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = -1 := by decide
  rcases h _ (first_coord hc) with he|he
  · refine ⟨1,Or.inl rfl,fun τ => ?_⟩
    rw [aux,grid_law _ _ hc,he,mul_one,aux,mul_div_assoc]
  refine ⟨(-1)^(u+1),?_,fun τ => ?_⟩
  · exact neg_one_pow_eq_or ℂ _
  rw [aux,grid_law _ _ hc,he,minus _ (-1),neg_neg,aux,mul_assoc,mul_div_assoc,mul_div_assoc]
end GLPrime.Complement
end
end

-- Conjugates.Balance
section
namespace GLPrime.BaseConjugatesBalance
alias zpow_negBase := zpow_neg
end GLPrime.BaseConjugatesBalance
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Conjugates
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
open OGP GLPrime.Eisen.Coeff GLPrime.Complement
variable {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {σ : ℂ ≃+* ℂ}
def index (k : ℕ) := 11*k+11
lemma index_min (k : ℕ) : 2 ≤ index k := by unfold index;omega
def quotient (k : ℕ) (f : ℍ → ℂ) (τ : ℍ) :=
  f τ * aux (index k) τ / discriminant τ^(k+1)
lemma balanced (k : ℕ) (A : DM.SL) (τ : ℍ) :
    Registry.top k A τ * Registry.top (↑(index k+1:ℕ)) A τ =
      Registry.top 12 A τ ^ (k+1) := by
  rw [← Registry.top_add,← zpow_natCast (Registry.top 12 A τ),
    ← Registry.top_mul]
  congr 1
  unfold index;push_cast;ring
lemma hol_quotient (hf : MDiff f) (k : ℕ) : MDiff (quotient k f) :=
  (hf.mul (hol (index_min k))).div (Registry.Level.delta.hol.pow _) (fun τ =>
    pow_ne_zero _ (discriminant_ne_zero τ))
lemma shift_quotient (k : ℕ) (f : ℍ → ℂ) (τ : ℍ) (A : DM.SL) :
    quotient k f (A • τ) =
      (f ∣[(k:ℤ)] A) τ * (aux (index k) ∣[(↑(index k+1:ℕ):ℤ)] A) τ /
      discriminant τ^(k+1) := by
  rw [quotient,Registry.slash_val (Registry.Level.delta.law A),mul_pow]
  rw [SL_slash_apply,SL_slash_apply,GLPrime.BaseConjugatesBalance.zpow_negBase,GLPrime.BaseConjugatesBalance.zpow_negBase]
  change _ = (f _ * (Registry.top k A τ)⁻¹) *
    (aux _ _ * (Registry.top (↑(index k+1:ℕ)) A τ)⁻¹) / _
  rw [mul_mul_mul_comm,← mul_inv,balanced]
  simp only [div_eq_mul_inv,mul_inv,mul_assoc]
lemma restrict_three (hN : 3 ∣ N) (h : A ∈ Gamma0 N) : (A 1 0:ZMod 3) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ((Int.natCast_dvd_natCast.mpr hN).trans
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma0_mem.mp h)))
lemma aux_slash (hN : 3 ∣ N) (h : A ∈ Gamma1 N) (u : ℕ) :
    aux u ∣[(↑(u+1:ℕ):ℤ)] A = aux u := by
  have hd : (A 0 0:ZMod 3) = 1 := by
    have h₀ := ((Gamma1_mem N A).mp h).1
    have hh : ((A 0 0 - 1:ℤ):ZMod N) = 0 := by rw [Int.cast_sub,h₀,Int.cast_one,sub_self]
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - 1) 3).mpr
      ((Int.natCast_dvd_natCast.mpr hN).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hh))
    rwa [Int.cast_sub,Int.cast_one,sub_eq_zero] at he
  apply Registry.slash_of
  intro τ
  rw [aux,grid_law _ _ (restrict_three hN (Gamma1_in_Gamma0 N h)),hd,mul_div_assoc]
  rfl
lemma column_quotient (hf : Form N k χ a) (hN : 3 ∣ N) (h : A ∈ Gamma1 N) :
    changeAt A (quotient k (waveFun a)) = quotient k (waveFun a) := by
  funext τ
  have he := (Gamma1 N).inv_mem h
  rw [changeAt,shift_quotient,hf.slash_char _ (Gamma1_in_Gamma0 N he),
    ((Gamma1_mem N _).mp he).2.1,map_one,one_smul,aux_slash hN he]
  rfl
end GLPrime.Conjugates
end
end

-- Conjugates.Orbit
section
namespace GLPrime.BaseConjugatesOrbit
alias zpow_negBase := zpow_neg
end GLPrime.BaseConjugatesOrbit
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Conjugates
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
open OGP GLPrime.Eisen.Coeff GLPrime.Complement
variable {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {σ : ℂ ≃+* ℂ}
lemma aux_at_cusp (k : ℕ) (A : DM.SL) :
    ∃ C : ℝ, ∀ τ : ℍ, 1 ≤ τ.im →
      ‖(aux (index k) ∣[(↑(index k+1:ℕ):ℤ)] A) τ‖ ≤ C := by
  obtain ⟨C,hC⟩ := volume_bound (index_min k)
  refine ⟨C / ‖scale (index k)‖,fun τ ht => ?_⟩
  rw [SL_slash_apply,GLPrime.BaseConjugatesOrbit.zpow_negBase,norm_mul,norm_inv]
  have hv := volume_normal (index_min k) (A • τ)
  rw [volume_move] at hv
  apply le_trans (mul_le_mul_of_nonneg_right hv (by positivity))
  change _ / _ * ‖Registry.top (↑(index k+1:ℕ)) A τ‖⁻¹ ≤ _
  rw [div_mul_eq_mul_div,mul_right_comm,mul_inv_cancel₀
    (norm_ne_zero_iff.mpr (Registry.top_ne _ _ _)),one_mul]
  exact div_le_div_of_nonneg_right (hC τ ht) (norm_nonneg _)
lemma boundary (hf : Form N k χ a) (A : DM.SL) :
    Growth (changeAt A (quotient k (waveFun a))) := by
  let B := A⁻¹
  let f := waveFun a ∣[(k:ℤ)] B
  let g := aux (index k) ∣[(↑(index k+1:ℕ):ℤ)] B
  have h : Leading 1 0 (f*g) 0 := by
    obtain ⟨C,hC⟩ := aux_at_cusp k B
    have hf' : Tendsto f atImInfty (𝓝 0) := hf.vanishes B
    apply Leading.zero.mpr
    refine squeeze_zero_norm' ?_ (show Tendsto (fun τ => ‖f τ‖ * C) atImInfty (𝓝 0) from ?_)
    · filter_upwards [show ∀ᶠ τ : ℍ in atImInfty, 1 ≤ τ.im from
        (atImInfty_mem _).mpr ⟨1,fun _ h => h⟩] with τ ht
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul_of_nonneg_left (hC τ ht) (norm_nonneg _)
    simpa using hf'.norm.mul_const C
  have hd := ((Registry.Level.delta.pow (k+1)).lead 1).inv one_ne_zero
  have he : changeAt A (quotient k (waveFun a)) =
      (f*g) * (fun τ => (discriminant τ ^ (k+1))⁻¹) := by
    funext τ
    rw [changeAt,shift_quotient,div_eq_mul_inv];rfl
  rw [he]
  exact growth_of (h.mul hd)
lemma weak_quotient (hf : Form N k χ a) (hN : 3 ∣ N) : Weak (quotient k (waveFun a)) where
  hol := hol_quotient hf.wave.holo k
  orb := by
    have : NeZero N := ⟨hf.level.ne'⟩
    have hs : HasType (1 : Gamma N →* ℂ) (quotient k (waveFun a)) := by
      intro A τ
      obtain ⟨u,_,v,w⟩ := Gamma_mem.mp A.property
      rw [column_quotient hf hN ((Gamma1_mem N A.val).mpr ⟨u,w,v⟩)]
      simp
    exact hs.finite (N:=N) le_rfl (d:=1) (by intro x;simp)
  cusp := boundary hf
def base (hf : Form N k χ a) (hN : 3 ∣ N) : R := ⟨_,weak_quotient hf hN⟩
lemma column_base (hf : Form N k χ a) (hN : 3 ∣ N) : liftR (base hf hN) ∈ column N := by
  intro A hA
  rw [act_lift]
  exact congrArg liftR (Subtype.ext (column_quotient hf hN hA))
end GLPrime.Conjugates
end
end

-- Conjugates.Pull
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Conjugates
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
open OGP GLPrime.Eisen.Coeff GLPrime.Complement
variable {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {σ : ℂ ≃+* ℂ}
def pull (A : DM.SL) : H →+* H where
  toFun h := keep (change_hol A (holo h))
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
lemma pull_injective (A : DM.SL) : Function.Injective (pull A) := by
  intro x y h
  refine eval_ext fun τ => ?_
  have he := congrArg (evalH (A • τ)) h
  change evalH (A⁻¹ • A • τ) x = evalH (A⁻¹ • A • τ) y at he
  simpa only [inv_smul_smul] using he
lemma move_ambient (A : DM.SL) (b : E) :
    extend (pull_injective A) (ambient b) = ambient (act A b) := by
  obtain ⟨u,v,_,hv⟩ := get_fraction b
  change liftR u / liftR v = b at hv
  rw [← hv,map_div₀,map_div₀,map_div₀,map_div₀,act_lift,act_lift,ambient_lift,
    ambient_lift,ambient_lift,ambient_lift,extend_inc,extend_inc]
  rfl
lemma recover {b : E} {h : H} (he : ambient b = inc H h)
    (hA : act A b = algebraMap ℂ E z * b) :
    changeAt A h.val = z • h.val := by
  have hh := move_ambient A b
  rw [hA,map_mul,he,extend_inc,IsScalarTower.algebraMap_apply ℂ R E,
    ambient_lift,← map_mul] at hh
  exact congrArg (fun v : H => v.val) (inc_inj _ hh)
end GLPrime.Conjugates
end
end

-- Conjugates.Chart
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Conjugates
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
open OGP GLPrime.Eisen.Coeff GLPrime.Complement
variable {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {σ : ℂ ≃+* ℂ}
variable [NeZero N]
def packet (N : ℕ) [NeZero N] (a : ℕ → ℂ) :=
  inc (PowerSeries ℂ) (PowerSeries.expand N (NeZero.ne N) (PowerSeries.mk a))
def conjugate (σ : ℂ ≃+* ℂ) (a : ℕ → ℂ) (n : ℕ) := σ (a n)
lemma move_packet (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (a : ℕ → ℂ) :
    qAct σ (packet N a) = packet N (conjugate σ a) := by
  rw [packet,qAct_inc,PowerSeries.map_expand]
  have h : PowerSeries.map σ.toRingHom (PowerSeries.mk a) = PowerSeries.mk (conjugate σ a) := by
    ext n
    rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
    rfl
  rw [h,packet]
def formula (N k : ℕ) [NeZero N] (a : ℕ → ℂ) :=
  packet N a * packet N (Complement.coeff (index k)) / deltaQ N ^ (k+1)
lemma formula_moved (N k : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (a : ℕ → ℂ) :
    qAct σ (formula N k a) = formula N k (conjugate σ a) := by
  have he : conjugate σ (Complement.coeff (index k)) = Complement.coeff (index k) :=
    funext fun n => Complement.fixed σ _ _
  rw [formula,map_div₀,map_mul,map_pow,qAct_delta,move_packet,move_packet,he]
  rfl
lemma formula_chart (N k : ℕ) [NeZero N] (hf : MDiff f)
    (he : SeriesAt f (PowerSeries.mk a) 1) :
    Chart N (inc H (keep (hol_quotient hf k))) (formula N k a) := by
  let g := keep (hol (index_min k))
  have hf' : Chart N (inc H (keep hf)) (packet N a) := Chart.series (expand_series he)
  have hg : Chart N (inc H g) (packet N (Complement.coeff (index k))) :=
    Chart.series (expand_series (Complement.expansion (index_min k)))
  have h : keep (hol_quotient hf k) * deltaH^(k+1) = keep hf * g := by
    apply eval_ext
    intro τ
    change quotient k f τ * discriminant τ^(k+1) = f τ * aux (index k) τ
    rw [quotient,div_mul_cancel₀ _ (pow_ne_zero _ (discriminant_ne_zero τ))]
  have hd : inc H (keep (hol_quotient hf k)) = inc H (keep hf) * inc H g / inc H deltaH^(k+1) := by
    rw [eq_div_iff (pow_ne_zero _ (inc_ne delta_ne)),← map_pow,← map_mul,h,map_mul]
  rw [hd]
  exact (hf'.mul hg).div ((deltaChart N).pow _)
lemma wave_series (hf : Form N k χ a) : SeriesAt (waveFun a) (PowerSeries.mk a) 1 := by
  intro τ
  simpa only [PowerSeries.coeff_mk,Nat.cast_one] using hf.wave.fourier τ
lemma transferred (hf : Form N k χ a) (hN : 3 ∣ N)
    (hg : MDiff g) (he : SeriesAt g (PowerSeries.mk (conjugate σ a)) 1)
    {b : E} (hs : Shift N σ (liftR (base hf hN)) b) :
    ambient b = inc H (keep (hol_quotient hg k)) := by
  have ht : Chart N (ambient (liftR (base hf hN))) (formula N k a) := by
    rw [ambient_lift]
    exact formula_chart N k hf.wave.holo (wave_series hf)
  exact ((hs.transforms ht).cancel (formula_chart N k hg he)).mpr (formula_moved N k σ a)
end GLPrime.Conjugates
end
end

-- Conjugates.Law
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Conjugates
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
open OGP GLPrime.Eisen.Coeff GLPrime.Complement
variable {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {σ : ℂ ≃+* ℂ}
lemma aux_ne (hu : 2 ≤ u) : aux u ≠ 0 := by
  intro h
  have hq : Chart 1 (inc H (keep (hol hu)))
      (inc (PowerSeries ℂ) (PowerSeries.mk (Complement.coeff u))) :=
    Chart.series (Complement.expansion hu)
  have hz : keep (hol hu) = 0 := Subtype.ext h
  have h₀ := (hq.cancel Chart.zero).mp (by rw [hz,map_zero])
  rw [← map_zero (inc (PowerSeries ℂ))] at h₀
  have hx := congrArg (PowerSeries.coeff 1) (inc_inj _ h₀)
  rw [PowerSeries.coeff_mk,Complement.first,map_zero] at hx
  exact one_ne_zero hx
lemma law (hf : Form N k χ a) (hN : 3 ∣ N) (hN' : 4 ≤ N)
    (hg : MDiff g) (he : SeriesAt g (PowerSeries.mk (conjugate σ a)) 1)
    (hA : A ∈ Gamma0 N) : g ∣[(k:ℤ)] A = σ (χ (A 1 1)) • g := by
  letI : NeZero N := ⟨hf.level.ne'⟩
  obtain ⟨b,_,hs⟩ := column_transport hN' σ (column_base hf hN)
  obtain ⟨ε,hε,hl⟩ := signs (index k) (restrict_three hN hA)
  have hl' : aux (index k) ∣[(↑(index k+1:ℕ):ℤ)] A = ε • aux (index k) := by
    apply Registry.slash_of
    intro τ
    rw [hl,Pi.smul_apply,smul_eq_mul,mul_assoc]
  let z := χ (A 1 1) * ε
  have hz : act A⁻¹ (liftR (base hf hN)) =
      algebraMap ℂ E z * liftR (base hf hN) := by
    rw [act_lift, IsScalarTower.algebraMap_apply ℂ R E,← map_mul]
    apply congrArg liftR
    apply values
    intro τ
    rw [move_at,inv_inv]
    change quotient k (waveFun a) (A • τ) = z * quotient k (waveFun a) τ
    rw [shift_quotient,hf.slash_char _ hA,hl']
    simp only [Pi.smul_apply,smul_eq_mul,quotient,z]
    ring
  have ht := hs.diamond hN' (column_base hf hN) ((Gamma0 N).inv_mem hA)
  rw [hz] at ht
  have hc := recover (transferred hf hN hg he hs) (ht.unique ((Shift.const N σ z).mul hs))
  have hm : MDiff (g ∣[(k:ℤ)] A - σ (χ (A 1 1)) • g) :=
    (hg.slash k (A : GL (Fin 2) ℝ)).sub (mdifferentiable_const.mul hg)
  apply sub_eq_zero.mp
  refine ((UpperHalfPlane.mul_eq_zero_iff hm (hol (index_min k))).mp ?_).resolve_right
    (aux_ne (index_min k))
  funext τ
  have hh := congrFun hc τ
  rw [changeAt,inv_inv] at hh
  change quotient k g (A • τ) = σ z * quotient k g τ at hh
  have hε' : σ ε = ε := by rcases hε with rfl|rfl <;> simp
  have hn : ε ≠ 0 := by rcases hε with rfl|rfl <;> simp
  rw [shift_quotient,hl',quotient,← mul_div_assoc,div_left_inj'
    (pow_ne_zero _ (discriminant_ne_zero τ))] at hh
  simp only [z,map_mul,hε',Pi.smul_apply,smul_eq_mul] at hh
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  apply mul_left_cancel₀ hn
  linear_combination hh
end GLPrime.Conjugates
end
end

-- Conjugates.Size
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Conjugates
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
open OGP GLPrime.Eisen.Coeff GLPrime.Complement
variable {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {σ : ℂ ≃+* ℂ}
open Harmonic Growth Local
variable {p j P : ℕ}
def Size (k : ℕ) (a : ℕ → ℂ) : Prop := ∀ n : ℕ, ‖a n‖^2 ≤ (n:ℝ)^k
lemma count_bound (h : 4 ≤ p) (j : ℕ) : (j+1:ℝ)^2 ≤ (p:ℝ)^j := by
  have hp : (4:ℝ) ≤ p := by exact_mod_cast h
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.cast_succ,pow_succ]
    refine le_trans ?_ (mul_le_mul ih hp (by norm_num) (pow_nonneg (Nat.cast_nonneg p) j))
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
lemma pair_size (hf : Form N k χ a) (hp : p.Prime) (h : 4 ≤ p)
    (hr : Pair p k (a p) (χ p*(p:ℂ)^(k-1))) (σ : ℂ ≃+* ℂ) (j : ℕ) :
    ‖σ (a (p^j))‖^2 ≤ ((p^j:ℕ):ℝ)^k := by
  obtain ⟨x,y,he,hm,hx,hy⟩ := hr
  have hn (z : ℂ) (hz : Pure p k z) : ‖σ z‖ = Local.root k p := by
    rw [Local.root,← hz σ,Real.sqrt_sq (norm_nonneg _)]
  rw [← power hf hp,← he,← hm] 
  change ‖σ.toRingHom (H (x+y) (x*y) j)‖^2 ≤ _
  rw [H_map,map_add,map_mul]
  have hb := H_norm rfl rfl (hn _ hx) (hn _ hy) j
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) hb 2) ?_
  rw [mul_pow,← pow_mul,Nat.mul_comm j 2,pow_mul,Local.root,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right (count_bound h j) (by positivity)).trans_eq ?_
  rw [Nat.cast_pow,← pow_mul,Nat.mul_comm (k-1),pow_mul,← pow_succ']
  congr 1
  have := hf.weight;omega
lemma size_remove (hf : Form N k χ a) [NeZero P]
    (hP : ∀ p : ℕ, p.Prime → ¬p ∣ P → 4 ≤ p ∧ Pair p k (a p) (χ p*(p:ℂ)^(k-1)))
    (σ : ℂ ≃+* ℂ) : Size k (conjugate σ (DM.Exclude.remove P a)) := by
  have hg := DM.Exclude.form (q:=P) hf
  intro n
  unfold conjugate
  induction n using Nat.recOnPrimeCoprime with
  | zero => rw [hg.zero,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)];positivity
  | prime_pow p j hp =>
    by_cases hj : j = 0
    · rw [hj,pow_zero,hg.one,map_one,norm_one,Nat.cast_one,one_pow,one_pow]
    by_cases hd : p ∣ P
    · rw [DM.Exclude.remove,DM.twist,Nat.cast_pow,map_pow,GLPrime.Line.Series.char_zero hp hd,
        zero_pow hj,mul_zero,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
    rw [DM.Exclude.value a ((hp.coprime_iff_not_dvd.mpr hd).pow_left _)]
    exact pair_size hf hp (hP p hp hd).1 (hP p hp hd).2 σ j
  | coprime n m _ _ hc ih jh =>
    rw [hg.mul n m hc,map_mul,norm_mul,mul_pow,Nat.cast_mul,mul_pow]
    exact mul_le_mul ih jh (by positivity) (by positivity)
theorem smooth (hf : Form N k χ a) :
    ∃ P : ℕ, 4 ≤ P ∧ 3 ∣ P ∧ ∀ σ : ℂ ≃+* ℂ, Size k (conjugate σ (DM.Exclude.remove P a)) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (pure_pairs hf)
  let P := Nat.factorial (max B 4)
  have : NeZero P := ⟨(Nat.factorial_pos _).ne'⟩
  refine ⟨P,Nat.le_of_dvd (NeZero.pos _) (Nat.dvd_factorial (by decide) (le_max_right _ _)),
    Nat.dvd_factorial (by decide) (by omega),size_remove hf ?_⟩
  intro p hp hd
  have : Fact p.Prime := ⟨hp⟩
  have hl : max B 4 < p := lt_of_not_ge fun h => hd (Nat.dvd_factorial hp.pos h)
  exact ⟨by omega,hB p (by omega)⟩
end GLPrime.Conjugates
end
end

-- Conjugates.Disk
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Conjugates
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
open OGP GLPrime.Eisen.Coeff GLPrime.Complement
variable {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {σ : ℂ ≃+* ℂ}
lemma Size.disk (h : Size k a) : InDisk a := by
  intro z hz
  have hu : Summable (fun n : ℕ => (n:ℝ)^k * ‖z‖^n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by simpa)
  have hg := summable_geometric_of_lt_one (norm_nonneg _) hz
  apply Summable.of_norm_bounded (hu.add hg)
  intro n
  rw [norm_mul,norm_pow,← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [h n,sq_nonneg (‖a n‖-1)]) (by positivity)
lemma term_disk (a : ℕ → ℂ) (τ : ℍ) :
    term a τ = fun n => a n * qt 1 τ ^ n := by
  funext n
  rw [term_eq,smul_eq_mul,Registry.qt,Nat.cast_one]
lemma Size.hol (h : Size k a) : MDiff (waveFun a) := by
  have he : waveFun a = fun τ => diskSum a (qt 1 τ) := by
    funext τ
    rw [waveFun,OGP.series,term_disk]
    rfl
  rw [he]
  exact h.disk.hol 1
lemma Size.summ (h : Size k a) (z : ℂ) (hz : 0 < z.im) : Summable (term a z) := by
  let τ : ℍ := ⟨z,hz⟩
  change Summable (term a τ)
  rw [term_disk]
  exact h.disk _ (qt_inside _)
lemma Size.series (h : Size k a) : SeriesAt (waveFun a) (PowerSeries.mk a) 1 := by
  intro τ
  simpa only [term_eq,PowerSeries.coeff_mk,Nat.cast_one] using
    (show HasSum (fun n => term a τ n) (waveFun a τ) from (h.summ _ τ.im_pos).hasSum)
end GLPrime.Conjugates
end
end

-- Conjugates.Decay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Conjugates
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
open OGP GLPrime.Eisen.Coeff GLPrime.Complement
variable {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {σ : ℂ ≃+* ℂ}
open Real (exp)
lemma Size.decay (h : Size k a) (τ : ℍ) (n : ℕ) :
    ‖term a τ n‖ ≤ Real.sqrt ((k.factorial:ℝ) / τ.im ^ k) * exp (-τ.im)^n := by
  have hy := τ.im_pos
  have hm : (n:ℝ)^k ≤ (k.factorial:ℝ) / τ.im^k * exp (n*τ.im) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),← mul_pow,mul_comm (k.factorial:ℝ)]
    exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (by positivity) k)
  apply le_of_sq_le_sq _ (by positivity)
  rw [term_eq,smul_eq_mul,norm_mul,norm_pow,Function.Periodic.norm_qParam,
    UpperHalfPlane.coe_im,div_one,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right ((h n).trans hm) (by positivity)) ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul,
    ← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  nlinarith only [mul_nonneg (show 0 ≤ π - 1 by linarith [Real.pi_gt_three])
    (show 0 ≤ (n:ℝ)*τ.im by positivity),show 0 ≤ (n:ℝ)*τ.im by positivity]
lemma exp_tail {y : ℝ} (hy : 0 < y) :
    (∑' n : ℕ, exp (-y)^(n+1)) ≤ 1/y := by
  have hu : exp (-y) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy)
  simp_rw [pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_lt_one (Real.exp_pos _).le hu,← div_eq_inv_mul,
    div_le_div_iff₀ (by linarith) hy]
  have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp y) (Real.exp_pos (-y)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hl
  nlinarith
lemma Size.height (h : Size k a) (ha : a 0 = 0) (τ : ℍ) :
    ‖waveFun a τ‖^2 * τ.im^(k+2) ≤ (k.factorial:ℝ) := by
  have hy := τ.im_pos
  let C := Real.sqrt ((k.factorial:ℝ) / τ.im ^ k)
  have hn : 0 ≤ C := Real.sqrt_nonneg _
  have hu : exp (-τ.im) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy)
  have hs := summable_geometric_of_lt_one (Real.exp_pos _).le hu
  have hb : ‖waveFun a τ‖ ≤ C / τ.im := by
    rw [waveFun,OGP.series,(h.summ _ hy).tsum_eq_zero_add,
      show term a τ 0 = 0 by rw [term,ha,zero_mul],zero_add]
    refine le_trans (norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr (h.summ _ hy)).norm) ?_
    refine le_trans (Summable.tsum_le_tsum (fun n => h.decay τ (n+1))
      ((summable_nat_add_iff 1).mpr (h.summ _ hy)).norm
      (((summable_nat_add_iff 1).mpr hs).mul_left C)) ?_
    rw [tsum_mul_left,div_eq_mul_one_div C τ.im]
    exact mul_le_mul_of_nonneg_left (exp_tail hy) hn
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    (by positivity)).trans_eq ?_
  rw [div_pow,pow_add,show C = Real.sqrt ((k.factorial:ℝ) / τ.im ^ k) from rfl,Real.sq_sqrt (by positivity)]
  field_simp
end GLPrime.Conjugates
end
end

-- Conjugates.Strip
section
namespace GLPrime.BaseConjugatesStrip
alias zpow_negBase := zpow_neg
end GLPrime.BaseConjugatesStrip
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Conjugates
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
open OGP GLPrime.Eisen.Coeff GLPrime.Complement
variable {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {σ : ℂ ≃+* ℂ}
lemma denom_strip (A : DM.SL) (N : ℕ) :
    ∃ C : ℝ, ∀ τ : ℍ, |τ.re| ≤ N → 1 ≤ τ.im → ‖denom A τ‖ ≤ C * τ.im := by
  let c := (A 1 0 : ℂ)
  let d := (A 1 1 : ℂ)
  refine ⟨‖c‖*(N+1) + ‖d‖,fun τ hx hy => ?_⟩
  have hz : ‖(τ:ℂ)‖ ≤ (N+1) * τ.im := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [UpperHalfPlane.coe_im,UpperHalfPlane.coe_re,abs_of_pos τ.im_pos]
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  rw [ModularGroup.denom_apply]
  refine (norm_add_le (c * τ) d).trans ?_
  rw [norm_mul,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    (le_mul_of_one_le_right (norm_nonneg _) hy)
lemma slash_height (f : ℍ → ℂ) (k : ℕ) (A : DM.SL) (τ : ℍ) :
    ‖(f ∣[(k:ℤ)] A) τ‖^2 * τ.im^(k+2) =
      (‖f (A • τ)‖^2 * (A • τ).im^(k+2)) * ‖denom A τ‖^4 := by
  rw [SL_slash_apply,GLPrime.BaseConjugatesStrip.zpow_negBase,zpow_natCast,norm_mul,norm_inv,norm_pow,
    ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,mul_pow,div_pow,
    ← pow_mul,Nat.mul_add,Nat.mul_comm 2 k,pow_add _ (k*2),pow_mul]
  have h := norm_ne_zero_iff.mpr (denom_ne_zero A τ)
  field_simp
lemma Size.strip (h : Size k a) (ha : a 0 = 0) (hk : 3 ≤ k)
    (A : DM.SL) (N : ℕ) :
    ∃ C : ℝ, ∀ τ : ℍ, |τ.re| ≤ N → 1 ≤ τ.im →
      ‖(waveFun a ∣[(k:ℤ)] A) τ‖^2 * τ.im ≤ C := by
  obtain ⟨C,hC⟩ := denom_strip A N
  refine ⟨(k.factorial:ℝ) * (C)^4,fun τ hx hy => ?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos τ.im_pos 4)
  rw [mul_assoc,← pow_succ',mul_assoc,← mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hy (by omega : 4+1 ≤ k+2)) (sq_nonneg _)) ?_
  rw [slash_height]
  exact mul_le_mul (h.height ha _) (pow_le_pow_left₀ (norm_nonneg _) (hC τ hx hy) 4)
    (by positivity) (by positivity)
lemma shift_to_strip (hN : 0 < N) (hf : ∀ B ∈ Gamma N, f ∣[(k:ℤ)] B = f)
    (A : DM.SL) (τ : ℍ) : ∃ υ : ℍ, |υ.re| ≤ N ∧ υ.im = τ.im ∧
      (f ∣[(k:ℤ)] A) υ = (f ∣[(k:ℤ)] A) τ := by
  obtain ⟨n,h⟩ := ModularGroup_T_zpow_mem_verticalStrip τ hN
  let m := (N:ℤ)*n
  let B := ModularGroup.T ^ m
  have hb : B ∈ Gamma N := by
    simpa only [Int.natAbs_natCast] using ModularGroup_T_pow_mem_Gamma N m (dvd_mul_right _ _)
  have he : (f ∣[(k:ℤ)] A) ∣[(k:ℤ)] B = f ∣[(k:ℤ)] A := by
    rw [← SlashAction.slash_mul,show A*B = (A*B*A⁻¹)*A by group,
      SlashAction.slash_mul,hf _ ((Gamma_normal N).conj_mem _ hb A)]
  refine ⟨B • τ,h.1,?_,?_⟩
  · rw [show B = ModularGroup.T^m from rfl,modular_T_zpow_smul,vadd_im]
  simpa only [B,modular_T_zpow_smul,Dihedral.slide_shift] using congrFun he τ
lemma Size.cusp (h : Size k a) (ha : a 0 = 0) (hk : 3 ≤ k)
    (hN : 0 < N) (hf : ∀ B ∈ Gamma N, waveFun a ∣[(k:ℤ)] B = waveFun a)
    (A : DM.SL) : IsZeroAtImInfty (waveFun a ∣[(k:ℤ)] A) := by
  obtain ⟨C,hC⟩ := h.strip ha hk A N
  have ht : Tendsto im atImInfty atTop := tendsto_comap
  have hv : Tendsto (fun τ : ℍ => Real.sqrt (C / τ.im)) atImInfty (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=C)).div_atTop ht).sqrt
  refine squeeze_zero_norm' ?_ hv
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with τ hτ
  obtain ⟨υ,hx,hy,he⟩ := shift_to_strip hN hf A τ
  rw [← he,← hy]
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ υ.im_pos).mpr (hC υ hx (hy.symm ▸ hτ)))
end GLPrime.Conjugates
end
end

-- Conjugates.Form
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Conjugates
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
open OGP GLPrime.Eisen.Coeff GLPrime.Complement
variable {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {σ : ℂ ≃+* ℂ}
def character (σ : ℂ ≃+* ℂ) (χ : DirichletCharacter ℂ N) : DirichletCharacter ℂ N :=
  χ.ringHomComp σ.toRingHom
lemma character_apply (σ : ℂ ≃+* ℂ) (χ : DirichletCharacter ℂ N) (x : ZMod N) :
    character σ χ x = σ (χ x) := rfl
lemma induced (hf : Form N k χ a) (hN : 3 ∣ N) (hN' : 4 ≤ N)
    (hs : Size k (conjugate σ a)) (hk : 3 ≤ k) :
    Form N k (character σ χ) (conjugate σ a) := by
  letI : NeZero N := ⟨hf.level.ne'⟩
  have ha : conjugate σ a 0 = 0 := by rw [conjugate,hf.zero,map_zero]
  have hl (A : DM.SL) (hA : A ∈ Gamma N) :
      waveFun (conjugate σ a) ∣[(k:ℤ)] A = waveFun (conjugate σ a) := by
    obtain ⟨_,_,hc,hd⟩ := Gamma_mem.mp hA
    rw [law hf hN hN' hs.hol hs.series (Gamma0_mem.mpr hc),hd,map_one,map_one,one_smul]
  have hv : Registry.Vanishing N k (waveFun (conjugate σ a)) :=
    ⟨hs.hol,fun A hA => hl A (Gamma_mem'.mpr (congrArg Subtype.val hA)),
      hs.cusp ha hk hf.level hl⟩
  refine ⟨hf.level,hf.weight,ha,by rw [conjugate,hf.one,map_one],hs.summ,?_,?_,?_⟩
  · obtain ⟨C,hC,h⟩ := hv.bound
    refine ⟨C,hC,fun z hz => ?_⟩
    have H := h ⟨z,hz⟩
    rw [Int.cast_natCast] at H
    exact H
  · intro u v w d hm hc z hz
    let A : DM.SL := ⟨!![u,v;w,d],by simp [Matrix.det_fin_two,hm]⟩
    have hw : A ∈ Gamma0 N := Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd w N).mpr hc)
    have he := Registry.slash_val (law hf hN hN' hs.hol hs.series hw) ⟨z,hz⟩
    rw [waveFun,DM.image_eq,DM.top,Registry.top,ModularGroup.denom_apply,zpow_natCast,
      Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_comm _ (σ _),← character_apply] at he
    exact he
  · intro m n hm hn
    simp only [conjugate,character_apply,← map_mul]
    rw [hf.hecke m n hm hn,map_sum]
    simp only [map_mul,map_pow,map_natCast]
theorem forms (hf : Form N k χ a) (hk : 3 ≤ k) :
    ∃ P : ℕ, 0 < P ∧ ∀ σ : ℂ ≃+* ℂ,
      Form (N*P^2) k (character σ (DM.Exclude.neu P χ))
        (conjugate σ (DM.Exclude.remove P a)) := by
  obtain ⟨P,hP,hd,hs⟩ := smooth hf
  have : NeZero P := ⟨by omega⟩
  refine ⟨P,by omega,fun σ => induced (DM.Exclude.form hf)
    (dvd_mul_of_dvd_right (hd.trans (dvd_pow_self _ (by decide))) _) ?_ (hs σ) hk⟩
  exact hP.trans (Nat.le_of_dvd (Nat.mul_pos hf.level (by positivity))
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _))
end GLPrime.Conjugates
end
end

-- Orbital.Projective
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Orbital
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
open GLPrime.Projective
variable {K L G : Type} [Field K] [Field L] [Group G] {n j : ℕ} {x y z : ℂ}
def Sequence (f : ℕ → K) : Prop :=
  f 0 = 4 ∧ ∀ n, f (n+2) - 2 = (f 1 - 2) * (f (n+1) - 2) - (f n - 2)
lemma Sequence.map {f : ℕ → K} (h : Sequence f) (i : K →+* L) :
    Sequence (fun n => i (f n)) := by
  constructor
  · simp [h.1,map_ofNat]
  intro n
  simpa [map_ofNat] using congrArg i (h.2 n)
lemma Sequence.of_map {f : ℕ → K} (i : K →+* L) (h : Sequence (fun n => i (f n))) :
    Sequence f := by
  constructor
  · apply i.injective
    simpa [map_ofNat] using h.1
  intro n
  apply i.injective
  simpa [map_ofNat] using h.2 n
lemma projective_square {A : M₂ K} (ha : A.det ≠ 0) :
    Q A - 2 = (A^2).trace / A.det := by
  unfold Q
  field_simp
  simp [Matrix.trace,Matrix.det_fin_two,sq,Matrix.mul_apply,Fin.sum_univ_two]
  ring
lemma trace_step (A B : M₂ K) :
    (B*A*A).trace = A.trace * (B*A).trace - A.det * B.trace := by
  simp [Matrix.trace,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring
lemma projective_power {A : M₂ K} (ha : A.det ≠ 0) (n : ℕ) :
    Q (A^n) - 2 = ((A^2)^n).trace / A.det^n := by
  rw [projective_square (by rw [Matrix.det_pow];exact pow_ne_zero _ ha),
    Matrix.det_pow,← pow_mul,Nat.mul_comm,pow_mul]
lemma sequence (ρ : G →* M₂ K) (g : G) : Sequence (fun n => Q (ρ (g^n))) := by
  constructor
  · simp [Q,Matrix.trace,Fin.sum_univ_two]
    norm_num
  intro n
  have hd := det_ne ρ g
  simp only [map_pow,projective_power hd]
  simp only [pow_one]
  rw [show n+2 = n+1+1 by rfl,pow_succ,pow_succ (ρ g ^ 2),trace_step,Matrix.det_pow,
    pow_succ,pow_succ (ρ g).det]
  field_simp
  ring
end GLPrime.Orbital
end
end

-- Orbital.Roots
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Orbital
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
open GLPrime.Projective
variable {K L G : Type} [Field K] [Field L] [Group G] {n j : ℕ} {x y z : ℂ}
def orbit (x : ℂ) (n : ℕ) := 2 + x^n + (x^n)⁻¹
lemma orbit_rec (hx : x ≠ 0) : Sequence (orbit x) := by
  constructor
  · norm_num [orbit]
  intro n
  simp only [orbit,pow_add,pow_one]
  field_simp
  ring
lemma Sequence.unique {f g : ℕ → ℂ} (hf : Sequence f) (hg : Sequence g)
    (h : f 1 = g 1) : f = g := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => rw [hf.1,hg.1]
  | one => exact h
  | more n hi hj =>
    have hq := hf.2 n
    rw [hi,hj,h] at hq
    linear_combination hq - hg.2 n
lemma exists_orbit {f : ℕ → ℂ} (hf : Sequence f) :
    ∃ x : ℂ, x ≠ 0 ∧ f = orbit x := by
  let t := f 1 - 2
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (t^2 - 4) (by decide : 0 < 2)
  let x := (t+u)/2
  have hh : x * ((t-u)/2) = 1 := by
    dsimp [x];linear_combination -hu/4
  have hx := left_ne_zero_of_mul_eq_one hh
  refine ⟨x,hx,hf.unique (orbit_rec hx) ?_⟩
  rw [orbit,pow_one,inv_eq_of_mul_eq_one_right hh]
  unfold x t;ring
lemma orbit_four (hx : x ≠ 0) : orbit x n = 4 ↔ x^n = 1 := by
  unfold orbit
  constructor
  · intro h
    have hn := pow_ne_zero n hx
    have hs : (x^n-1)^2 = 0 := by
      field_simp at h
      linear_combination h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  intro h
  rw [h];norm_num
lemma orbit_map (σ : ℂ ≃+* ℂ) (x : ℂ) (n : ℕ) :
    σ (orbit x n) = orbit (σ x) n := by simp [orbit,map_ofNat]
end GLPrime.Orbital
end
end

-- Orbital.Equivalence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Orbital
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
open GLPrime.Projective
variable {K L G : Type} [Field K] [Field L] [Group G] {n j : ℕ} {x y z : ℂ}
open IsCyclotomicExtension Polynomial
theorem exchange (hn : 0 < n) (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) :
    ∃ σ : ℂ ≃+* ℂ, σ x = y := by
  letI : NeZero n := ⟨hn.ne'⟩
  let E := CyclotomicField n ℚ
  letI : IsCyclotomicExtension {n} ℚ E := CyclotomicField.isCyclotomicExtension n ℚ
  let hζ := zeta_spec n ℚ E
  let e := hζ.embeddingsEquivPrimitiveRoots ℂ (cyclotomic.irreducible_rat hn)
  obtain ⟨i,hi⟩ := e.surjective ⟨x,(mem_primitiveRoots hn).mpr hx⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨y,(mem_primitiveRoots hn).mpr hy⟩
  obtain ⟨σ,hσ⟩ := Growth.move i.toRingHom j.toRingHom
  have hu : i (zeta n ℚ E) = x := congrArg Subtype.val hi
  have hv : j (zeta n ℚ E) = y := congrArg Subtype.val hj
  refine ⟨σ,?_⟩
  rw [← hu,← hv]
  exact hσ _
lemma exchange_of_four (hx : x ≠ 0) (hy : y ≠ 0)
    (hn : 0 < n) (ha : orbit x n = 4)
    (he : ∀ j, orbit x j = 4 ↔ orbit y j = 4) :
    ∃ σ : ℂ ≃+* ℂ, ∀ j, σ (orbit x j) = orbit y j := by
  have hd : ∀ j, x^j = 1 ↔ y^j = 1 := by
    intro j
    rw [← orbit_four hx,← orbit_four hy,he]
  have ho : 0 < orderOf x :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one ((orbit_four hx).mp ha)) hn
  have hm : orderOf y = orderOf x :=
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((hd _).mp (pow_orderOf_eq_one x)))
      (orderOf_dvd_of_pow_eq_one ((hd _).mpr (pow_orderOf_eq_one y)))
  obtain ⟨σ,hσ⟩ := exchange ho (IsPrimitiveRoot.orderOf x)
    (IsPrimitiveRoot.iff_orderOf.mpr hm)
  exact ⟨σ,fun j => by rw [orbit_map,hσ]⟩
end GLPrime.Orbital
end
end

-- Orbital.Average
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Orbital
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
open GLPrime.Projective
variable {K L G : Type} [Field K] [Field L] [Group G] {n j : ℕ} {x y z : ℂ}
variable [NumberField K]
open scoped IntermediateField
lemma same_trace (i : K →+* ℂ) {u v : K} {σ : ℂ ≃+* ℂ} (he : σ (i u) = i v) :
    Algebra.trace ℚ K u = Algebra.trace ℚ K v := by
  let j := i.toRatAlgHom
  let j' := σ.toRatAlgEquiv.toAlgHom.comp j
  have h : minpoly ℚ u = minpoly ℚ v := by
    rw [← minpoly.algHom_eq j' j'.injective u,show j' u = j v from he,
      minpoly.algHom_eq j j.injective v]
  have h' : Module.finrank ℚ ℚ⟮u⟯ = Module.finrank ℚ ℚ⟮v⟯ := by
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ u),
      IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ v),h]
  have hd : Module.finrank ℚ⟮u⟯ K = Module.finrank ℚ⟮v⟯ K := by
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R:=ℚ) (M:=ℚ⟮u⟯))
    rw [Module.finrank_mul_finrank,h',Module.finrank_mul_finrank]
  rw [trace_eq_finrank_mul_minpoly_nextCoeff,
    trace_eq_finrank_mul_minpoly_nextCoeff,hd,h]
structure Profile (f : G → K) : Prop where
  central : ∀ g h, f (g*h) = f (h*g)
  seq : ∀ g, Sequence (fun n => f (g^n))
variable {f : G → K} {r s : G}
lemma Profile.one (h : Profile f) : f 1 = 4 := by simpa using (h.seq 1).1
lemma Profile.orbits (h : Profile f) (i : K →+* ℂ) (g : G) :
    ∃ x : ℂ, x ≠ 0 ∧ ∀ n : ℕ, i (f (g^n)) = orbit x n := by
  obtain ⟨x,hx,he⟩ := exists_orbit ((h.seq g).map i)
  exact ⟨x,hx,congrFun he⟩
lemma Profile.full (h : Profile f) (i : K →+* ℂ) (g : G)
    (hg : i (f g) = 4) (n : ℕ) : i (f (g^n)) = 4 := by
  obtain ⟨x,hx,he⟩ := h.orbits i g
  have hh := he 1
  rw [pow_one,hg] at hh
  have hv := (orbit_four hx).mp hh.symm
  rw [pow_one] at hv
  rw [he,orbit_four hx,hv,one_pow]
lemma power_witness [Finite G] (h : s ∈ Subgroup.zpowers r) : ∃ m : ℕ, r^m = s := by
  obtain ⟨m,_,hm⟩ := mem_image.mp ((isOfFinOrder_of_finite r).mem_zpowers_iff_mem_range_orderOf.mp h)
  exact ⟨m,hm⟩
lemma Profile.cyclic_le [Finite G] (h : Profile f) (i : K →+* ℂ)
    (he : Subgroup.zpowers r ≤ Subgroup.zpowers s) (n : ℕ) :
    i (f (s^n)) = 4 → i (f (r^n)) = 4 := by
  obtain ⟨m,rfl⟩ := power_witness (he (Subgroup.mem_zpowers r))
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact fun hh => h.full i _ hh _
lemma Profile.cyclic [Finite G] (h : Profile f) (i : K →+* ℂ)
    (he : Subgroup.zpowers r = Subgroup.zpowers s) :
    Algebra.trace ℚ K (f r) = Algebra.trace ℚ K (f s) := by
  obtain ⟨x,hx,ha⟩ := h.orbits i r
  obtain ⟨y,hy,hb⟩ := h.orbits i s
  have hn : orbit x (orderOf r) = 4 := by
    rw [← ha,pow_orderOf_eq_one,h.one,map_ofNat]
  obtain ⟨σ,hσ⟩ := exchange_of_four hx hy (orderOf_pos r) hn (fun j => by
    rw [← ha,← hb]
    exact ⟨h.cyclic_le i he.ge j,h.cyclic_le i he.le j⟩)
  apply same_trace i (σ:=σ)
  simpa only [← ha,← hb,pow_one] using hσ 1
end GLPrime.Orbital
end
end

-- Orbital.Periods
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Orbital
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
open GLPrime.Projective
variable {K L G : Type} [Field K] [Field L] [Group G] {n j : ℕ} {x y z : ℂ}
variable {T : Table ℓ c k a}
lemma periods (hr : Continuous ρ) (hf : (Set.range (fun g => Q (ρ g))).Finite) :
    ∃ U : OpenNormalSubgroup GQ, ∀ u ∈ U, ∀ g, Q (ρ (u*g)) = Q (ρ g) := by
  let W := Set.range (fun g => Q (ρ g))
  letI : Finite W := hf
  let f : GQ × GQ → W := fun y => ⟨Q (ρ (y.1*y.2)),⟨_,rfl⟩⟩
  have hc : Continuous f :=
    ((cont_q hr).comp (continuous_fst.mul continuous_snd)).subtype_mk _
  obtain ⟨U,hU⟩ := New.exists_openNormalSubgroup_apply_eq (k:=ℚ) (Ω:=Ω) hc
  refine ⟨U,fun u hu g => ?_⟩
  have h : Q (ρ (u*g)) = Q (ρ (1*g)) := congrArg Subtype.val (hU u hu g)
  rwa [one_mul] at h
lemma arith_values (hf : OGP.Form N k χ a) (T : Table ℓ c k a)
    (hi : (Set.range (fun g => Q (T.ρ g))).Finite) (g : GQ) :
    ∃ u : T.E, T.localMap u = Q (T.ρ g) := by
  let W := Set.range (fun g => Q (T.ρ g)) ∩ Set.range T.localMap
  have hw : W.Finite := hi.subset Set.inter_subset_left
  have hd : Dense {g | Q (T.ρ g) ∈ W} := by
    apply dense_arithmetic
    filter_upwards [data hf T] with p h hp g hg
    obtain ⟨x,y,_,_,_,_,he⟩ := h
    refine ⟨⟨g,rfl⟩,x^2/y,?_⟩
    rw [map_div₀,map_pow,Q,(he g hg).1,(he g hg).2]
  exact (show Q (T.ρ g) ∈ W from
    (hw.isClosed.preimage (cont_q T.cont)).closure_subset_iff.mpr
      (Set.Subset.refl _) (hd g)).2
lemma Q_central (ρ : G →* M₂ K) (x y : G) : Q (ρ (x*y)) = Q (ρ (y*x)) := by
  rw [Q,Q,map_mul,map_mul,Matrix.trace_mul_comm,Matrix.det_mul,Matrix.det_mul,
    mul_comm (ρ x).det]
end GLPrime.Orbital
end
end

-- Orbital.Frame
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Orbital
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
open GLPrime.Projective
variable {K L G : Type} [Field K] [Field L] [Group G] {n j : ℕ} {x y z : ℂ}
open Eich (cycl)
structure Frame (T : Table ℓ c k a) (G : Type) [Group G] where
  proj : GQ →* G
  onto : Function.Surjective proj
  quiet : Quiet proj
  sign : G →* (ZMod 4)ˣ
  cyclo : ∀ g, sign (proj g) = cycl 4 g
  value : G → T.E
  value_proj : ∀ g, T.localMap (value (proj g)) = Q (T.ρ g)
variable {T : Table ℓ c k a}
theorem descent (hf : OGP.Form N k χ a) (T : Table ℓ c k a) (hi : ¬UnboundedRatio T.ρ) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ Nonempty (Frame T G) := by
  have he := (finite_range hf T (Eventually.of_forall fun p _ g _ =>
    Classical.byContradiction fun h => hi ⟨g,h⟩)).1
  obtain ⟨U,hU⟩ := periods T.cont he
  let J : Subgroup GQ := (U : Subgroup GQ) ⊓ (cycl 4).ker
  have ho : IsOpen (J : Set GQ) :=
    U.isOpen.inter (isOpen_ker_cyclotomicCharMod (Ω:=Ω) (Γ:=GQ) (K:=ℚ) (N:=4)).out
  haveI : J.Normal := by unfold J;infer_instance
  let proj₀ := QuotientGroup.mk' J
  let s := QuotientGroup.lift J (cycl 4) (show J ≤ _ from inf_le_right)
  choose b hb using arith_values hf T he
  let f : (GQ ⧸ J) → T.E := fun x => b x.out
  have hv (g : GQ) : T.localMap (f (proj₀ g)) = Q (T.ρ g) := by
    let y := (proj₀ g).out
    have hy : proj₀ g = proj₀ y := (proj₀ g).out_eq.symm
    have hu : g⁻¹*y ∈ J := QuotientGroup.eq.mp hy
    rw [show f (proj₀ g) = b y from rfl,hb,show y = g*(g⁻¹*y) by group,
      Q_central,hU _ hu.1 g]
  have hq : Quiet proj₀ := by
    filter_upwards [ho.mem_nhds J.one_mem] with g hg
    exact (QuotientGroup.eq_one_iff g).mpr hg
  exact ⟨GQ ⧸ J,inferInstance,J.quotient_finite_of_isOpen ho,
    ⟨⟨proj₀,QuotientGroup.mk_surjective,hq,s,fun _ => rfl,f,hv⟩⟩⟩
lemma Frame.profile (R : Frame T G) : Profile R.value := by
  constructor
  · intro g h
    obtain ⟨g,rfl⟩ := R.onto g
    obtain ⟨h,rfl⟩ := R.onto h
    apply T.localMap.injective
    rw [← map_mul,← map_mul,R.value_proj,R.value_proj,Q_central]
  intro g
  obtain ⟨g,rfl⟩ := R.onto g
  apply Sequence.of_map T.localMap
  simp only [← map_pow,R.value_proj]
  exact sequence T.ρ g
lemma Frame.preimage_open (R : Frame T G) (J : Subgroup G) :
    IsOpen (J.comap R.proj : Set GQ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  filter_upwards [R.quiet.at_point g] with y hy
  exact (show R.proj y ∈ J by rw [hy];exact hg)
end GLPrime.Orbital
end
end

-- Orbital.Rational
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Orbital
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
open GLPrime.Projective
variable {K L G : Type} [Field K] [Field L] [Group G] {n j : ℕ} {x y z : ℂ}
variable {T : Table ℓ c k a}
def eta : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (algebraMap ℤ ℂ)
lemma eta_unit (u : (ZMod 4)ˣ) : eta u.val = if u = 1 then 1 else -1 := by
  have he : ZMod.χ₄ u.val = if u = 1 then 1 else -1 := by revert u;decide
  rw [eta,MulChar.ringHomComp_apply,he]
  split <;> simp
def average (R : Frame T G) (g : G) : ℚ :=
  if R.sign g = 1 then 2 * Algebra.trace ℚ T.E (R.value g) else 0
lemma int_average (hi : ¬UnboundedRatio T.ρ) (R : Frame T G) (g : G) :
    ∃ j : ℤ, (j:ℚ) = average R g := by
  obtain ⟨g,rfl⟩ := R.onto g
  have hm : IsIntegral ℤ (R.value (R.proj g)) := by
    apply remove_int T.localMap
    rw [R.value_proj]
    exact Classical.byContradiction fun h => hi ⟨g,h⟩
  obtain ⟨j,hj⟩ : ∃ j : ℤ, algebraMap ℤ ℚ j = Algebra.trace ℚ T.E (R.value (R.proj g)) :=
    IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace hm)
  unfold average
  split
  · exact ⟨2*j,by rw [← hj];push_cast;rfl⟩
  exact ⟨0,Int.cast_zero⟩
structure Rational (H : Subgroup G) (f : G → ℤ) : Prop where
  central : ∀ g h, f (g*h) = f (h*g)
  cyclic : ∀ g h, Subgroup.zpowers g = Subgroup.zpowers h → f g = f h
  support : ∀ g, g ∉ H → f g = 0
lemma rational [Finite G] (R : Frame T G) {f : G → ℤ}
    (hf : ∀ g, (f g:ℚ) = average R g) : Rational R.sign.ker f := by
  constructor
  · intro g h
    apply Int.cast_injective (α:=ℚ)
    rw [hf,hf,average,average,map_mul,map_mul,mul_comm (R.sign g),R.profile.central]
  · intro g h he
    have hh : R.sign g = 1 ↔ R.sign h = 1 := by
      change g ∈ R.sign.ker ↔ h ∈ R.sign.ker
      rw [← Subgroup.zpowers_le,he,Subgroup.zpowers_le]
    apply Int.cast_injective (α:=ℚ)
    rw [hf,hf,average,average,if_congr hh (by rw [R.profile.cyclic T.arch he]) rfl]
  · intro g hg
    apply Int.cast_injective (α:=ℚ)
    rw [hf,average,if_neg (show R.sign g ≠ 1 from hg),Int.cast_zero]
lemma average_sum (R : Frame T G) (g : G) :
    (average R g : ℂ) = ∑ i : T.E →ₐ[ℚ] ℂ, i (R.value g) * (1+eta (R.sign g).val) := by
  rw [← sum_mul,← trace_eq_sum_embeddings ℂ,eta_unit,average]
  split <;> simp <;> ring
end GLPrime.Orbital
end
end

-- Orbital.Inversion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Orbital
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
open GLPrime.Projective
variable {K L G : Type} [Field K] [Field L] [Group G] {n j : ℕ} {x y z : ℂ}
theorem inversion {I : Type} [PartialOrder I] [Fintype I] (F : I → ℤ) :
    ∃ t : I → ℤ, ∀ a, ∑ b, (if a ≤ b then t b else 0) = F a := by
  letI : LocallyFiniteOrder I := Fintype.toLocallyFiniteOrder
  let t := fun b => ∑ c : I, IncidenceAlgebra.mu ℤ b c * F c
  refine ⟨t,fun a => ?_⟩
  have hh (b c : I) :
      (if a ≤ b then IncidenceAlgebra.mu ℤ b c * F c else 0) =
      (if a ≤ b ∧ b ≤ c then IncidenceAlgebra.mu ℤ b c else 0) * F c := by
    by_cases h : b ≤ c
    · simp [h,ite_mul]
    simp [h,IncidenceAlgebra.apply_eq_zero_of_not_le h]
  have ht (b : I) : (if a ≤ b then t b else 0) =
      ∑ c, if a ≤ b then IncidenceAlgebra.mu ℤ b c * F c else 0 := by
    rw [sum_ite_irrel];simp [t]
  simp_rw [ht,hh]
  rw [sum_comm]
  have hk (c : I) : (univ.filter fun b => a ≤ b ∧ b ≤ c) = Icc a c := by ext;simp
  simp_rw [← sum_mul,← sum_filter,hk,IncidenceAlgebra.sum_Icc_mu_left]
  simp [ite_mul]
abbrev Parts (H : Subgroup G) := {J : Subgroup G // J ≤ H}
lemma finite_subgroups [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun J : Subgroup G => (J : Set G)) SetLike.coe_injective
lemma Rational.indicators {H : Subgroup G} {f : G → ℤ} (hf : Rational H f) [Fintype (Parts H)] :
    ∃ t : Parts H → ℤ, ∀ g : G, ∑ J : Parts H, (if g ∈ J.val then t J else 0) = f g := by
  let F (J : Parts H) := if h : ∃ x, Subgroup.zpowers x = J.val then f h.choose else 0
  obtain ⟨t,ht⟩ := inversion F
  refine ⟨t,fun g => ?_⟩
  by_cases hg : g ∈ H
  · let J : Parts H := ⟨Subgroup.zpowers g,Subgroup.zpowers_le.mpr hg⟩
    have he : ∃ x, Subgroup.zpowers x = J.val := ⟨g,rfl⟩
    have hh : F J = f g := by
      unfold F
      rw [dif_pos he]
      exact hf.cyclic _ _ he.choose_spec
    rw [← hh,← ht]
    refine sum_congr rfl fun K _ => ?_
    exact if_congr Subgroup.zpowers_le.symm rfl rfl
  rw [hf.support g hg]
  exact sum_eq_zero fun J _ => if_neg (fun h => hg (J.property h))
end GLPrime.Orbital
end
end

-- Orbital.Fixed
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Orbital
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
open GLPrime.Projective
variable {K L G : Type} [Field K] [Field L] [Group G] {n j : ℕ} {x y z : ℂ}
def fixed (J : Subgroup G) (g : G) : ℕ :=
  Nat.card {x : G ⧸ J // g • x = x}
lemma fixed_sum (J : Subgroup G) [Fintype (G ⧸ J)] (g : G) (n : ℤ) :
    (∑ x : G ⧸ J, if g • x = x then n else 0) = (fixed J g : ℤ) * n := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,fixed,Nat.card_eq_fintype_card,Fintype.card_subtype]
lemma conjugate_mem (J : Subgroup G) (g x : G) :
    x⁻¹*g*x ∈ J ↔ g • (x : G ⧸ J) = (x : G ⧸ J) := by
  rw [mul_assoc,← QuotientGroup.eq,eq_comm]
  rfl
lemma count [Fintype G] (J : Subgroup G) (g : G) (n : ℤ) :
    (∑ x : G, if x⁻¹*g*x ∈ J then n else 0) = Nat.card J * fixed J g * n := by
  letI : Fintype (G ⧸ J) := Fintype.ofFinite _
  let e := Subgroup.groupEquivQuotientProdSubgroup (s:=J)
  have he : (∑ x : G, if x⁻¹*g*x ∈ J then n else 0) =
      ∑ y : (G ⧸ J) × J, if g • y.1 = y.1 then n else 0 := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    change _ = (if g • (x : G ⧸ J) = (x : G ⧸ J) then n else 0)
    split_ifs with h h' h'
    · rfl
    · exact (h' ((conjugate_mem J g x).mp h)).elim
    · exact (h ((conjugate_mem J g x).mpr h')).elim
    · rfl
  rw [he,Fintype.sum_prod_type]
  change (∑ x : G ⧸ J, ∑ _y : J, if g • x = x then n else 0) = _
  have h (x : G ⧸ J) : (∑ _y : J, if g • x = x then n else 0) =
      (Nat.card J:ℤ) * (if g • x = x then n else 0) := by
    rw [sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  simp_rw [h]
  rw [← mul_sum,fixed_sum,mul_assoc]
theorem combination [Finite G] {H : Subgroup G} {f : G → ℤ} (h : Rational H f)
    [Fintype (Parts H)] :
    ∃ b : Parts H → ℤ, ∀ g, (Nat.card G : ℤ) * f g = ∑ J, b J * fixed J.val g := by
  letI : Fintype G := Fintype.ofFinite _
  obtain ⟨t,ht⟩ := h.indicators
  refine ⟨fun J => Nat.card J.val * t J,fun g => ?_⟩
  have he : ∀ x : G, f (x⁻¹*g*x) = f g := by
    intro x
    rw [h.central,mul_inv_cancel_left]
  calc
    _ = ∑ x : G, f (x⁻¹*g*x) := by simp [he,Nat.card_eq_fintype_card]
    _ = ∑ x : G, ∑ J : Parts H, if x⁻¹*g*x ∈ J.val then t J else 0 :=
        sum_congr rfl fun _ _ => (ht _).symm
    _ = _ := by rw [sum_comm];apply sum_congr rfl;intro J _;rw [count];ring
end GLPrime.Orbital
end
end

-- Orbital.Character
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Orbital
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
open GLPrime.Projective
variable {K L G : Type} [Field K] [Field L] [Group G] {n j : ℕ} {x y z : ℂ}
variable {T : Table ℓ c k a}
theorem Frame.artin [Finite G] (R : Frame T G) (hi : ¬UnboundedRatio T.ρ)
    [Fintype (Parts R.sign.ker)] :
    ∃ b : Parts R.sign.ker → ℤ, ∀ g : G, (Nat.card G:ℂ) *
      ∑ i : T.E →ₐ[ℚ] ℂ, i (R.value g) * (1+eta (R.sign g).val) =
      ∑ J, (b J:ℂ) * (fixed J.val g:ℂ) := by
  choose f hf using int_average hi R
  obtain ⟨b,hb⟩ := combination (rational R hf)
  refine ⟨b,fun g => ?_⟩
  rw [← average_sum,← hf]
  push_cast
  exact_mod_cast hb g
lemma Frame.excluded (R : Frame T G) (J : Parts R.sign.ker)
    (hc : IsComplexConj c) (x : GQ) : x*c*x⁻¹ ∉ J.val.comap R.proj := by
  intro h
  have he : R.sign (R.proj (x*c*x⁻¹)) = 1 := J.property h
  rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,mul_comm _ (R.sign (R.proj c)),
    mul_assoc,mul_inv_cancel,mul_one,R.cyclo] at he
  have hh := Eich.cycl_conj 4 hc
  rw [he,Units.val_one] at hh
  exact (by decide : (1:ZMod 4) ≠ -1) hh
end GLPrime.Orbital
end
end

-- Cycles.Center
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Cycles
open scoped Pointwise
open New NumberField GLPrime.PlaceTheory GLPrime.GalChar GLPrime.QuarticField
open GLPrime.Orbital (Frame Parts)
variable {p n m : ℕ} {K : Type} [Field K] [NumberField K] [Algebra K Ω]
  {A : ClosurePlace} {v w : FinPlace K} {x y g : GQ}
  {G : Type} [Group G] {φ : GQ →* G} {J : Subgroup G}
lemma translated [Fact p.Prime] (hA : A.valuation (p:Ω) < 1) (u : Point K p) :
    ∃ x : GQ, IsPlaceOver (x⁻¹ • A) u.v := by
  have hu := u.v.isPlaceOver_placeOver
  have hd := isPlaceOver_ratPlace_of_valuation_lt_one (Fact.out : p.Prime) hA
  have he := isPlaceOver_ratPlace_of_valuation_lt_one (Fact.out : p.Prime)
    (hu.valuation_natCast_lt_one_iff.mpr u.belongs)
  obtain ⟨x,hx⟩ := hd.exists_smul GQ he
  refine ⟨x⁻¹,?_⟩
  rwa [inv_inv,hx]
lemma translate_mem (h : Fixes K (J.comap φ)) (hx : φ x ∈ J)
    (hv : IsPlaceOver A v) : IsPlaceOver (x • A) v := by
  intro t
  have he := smul_apply_smul_lt_one_iff x (A:=A) (x:=algebraMap K Ω (t:K))
  rw [(h x).mp hx] at he
  exact he.trans (hv t)
lemma same (h : Fixes K (J.comap φ)) (hv : IsPlaceOver (x⁻¹ • A) v)
    (hw : IsPlaceOver (y⁻¹ • A) w) (he : (φ x : G ⧸ J) = φ y) : v = w := by
  have ht : φ (x⁻¹*y) ∈ J := by rw [map_mul,map_inv];exact QuotientGroup.eq.mp he
  have hu := translate_mem h ht hw
  rw [mul_smul,smul_inv_smul] at hu
  exact hv.unique hu
lemma power (hg : IsFrob A p g) (hv : IsPlaceOver (x⁻¹ • A) v)
    (n : ℕ) : IsPlaceOver ((g^n*x)⁻¹ • A) v := by
  have hf : (g^n)⁻¹ • A = A := (decompGroup GQ A).inv_mem
    ((decompGroup GQ A).pow_mem hg.mem_decompGroup _)
  rwa [mul_inv_rev,mul_smul,hf]
lemma cycle (h : Detect K (J.comap φ) p) (hg : IsFrob A p g)
    (hv : (p:𝓞 K) ∈ v.asIdeal) (hx : IsPlaceOver (x⁻¹ • A) v) (n : ℕ) :
    φ g ^ n • (φ x : G ⧸ J) = (φ x : G ⧸ J) ↔ v.asIdeal.inertiaDeg ℤ ∣ n := by
  rw [← Orbital.conjugate_mem,h v hv _ hx _ (hg.conj x⁻¹),conj_pow,inv_inv,
    Subgroup.mem_comap,map_mul,map_mul,map_inv,map_pow]
end GLPrime.Cycles
end
end

-- Cycles.Blocks
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Cycles
open scoped Pointwise
open New NumberField GLPrime.PlaceTheory GLPrime.GalChar GLPrime.QuarticField
open GLPrime.Orbital (Frame Parts)
variable {p n m : ℕ} {K : Type} [Field K] [NumberField K] [Algebra K Ω]
  {A : ClosurePlace} {v w : FinPlace K} {x y g : GQ}
  {G : Type} [Group G] {φ : GQ →* G} {J : Subgroup G}
lemma period_left {X : Type} [MulAction G X] {b : G} {z : X} {d : ℕ}
    (h : ∀ n : ℕ, b^n • z = z ↔ d ∣ n)
    (hn : n < d) (he : b^n • z = b^m • z) : n ≤ m := by
  by_contra! hm
  have hh : b^(n-m) • z = z := by
    apply MulAction.injective (b^m)
    dsimp only
    rw [← mul_smul,← pow_add,Nat.add_sub_of_le hm.le,he]
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hm) ((h _).mp hh)
  omega
variable [Fact p.Prime]
abbrev Labels (K : Type) [Field K] (p : ℕ) := Σ v : Point K p, Fin v.degree
def orbitMap (φ : GQ →* G) (J : Subgroup G) (g : GQ) (b : Point K p → GQ)
    (v : Labels K p) : G ⧸ J := φ (g^v.snd.val * b v.fst)
lemma move (φ : GQ →* G) (J : Subgroup G) (g b : GQ) (m n : ℕ) :
    φ g^n • (φ (g^m*b) : G ⧸ J) = (φ (g^m*b) : G ⧸ J) ↔
    φ g^n • (φ b : G ⧸ J) = (φ b : G ⧸ J) := by
  rw [map_mul,map_pow]
  change φ g ^ n • (φ g ^ m • (φ b : G ⧸ J)) = (φ g ^ m • (φ b : G ⧸ J)) ↔ _
  rw [← mul_smul,← pow_add,add_comm,pow_add,mul_smul]
  exact (MulAction.injective _).eq_iff
lemma orbit_inj (hf : Fixes K (J.comap φ)) (h : Detect K (J.comap φ) p)
    (hg : IsFrob A p g) {b : Point K p → GQ} (hb : ∀ v, IsPlaceOver ((b v)⁻¹ • A) v.v) :
    Function.Injective (orbitMap φ J g b) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ he
  change (φ (g^i.val*b v) : G ⧸ J) = φ (g^j.val*b w) at he
  have hv : v.v = w.v := same hf (power hg (hb v) _) (power hg (hb w) _) he
  have hh : v = w := by cases v; cases w;congr
  subst w
  rw [map_mul,map_mul,map_pow,map_pow] at he
  change φ g ^ i.val • (φ (b v) : G ⧸ J) = φ g ^ j.val • (φ (b v) : G ⧸ J) at he
  have hl := cycle h hg v.belongs (hb v)
  have hi : i = j := Fin.ext (le_antisymm (period_left hl i.isLt he) (period_left hl j.isLt he.symm))
  rw [hi]
end GLPrime.Cycles
end
end

-- Cycles.Residue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Cycles
open scoped Pointwise
open New NumberField GLPrime.PlaceTheory GLPrime.GalChar GLPrime.QuarticField
open GLPrime.Orbital (Frame Parts)
variable {p n m : ℕ} {K : Type} [Field K] [NumberField K] [Algebra K Ω]
  {A : ClosurePlace} {v w : FinPlace K} {x y g : GQ}
  {G : Type} [Group G] {φ : GQ →* G} {J : Subgroup G}
def traceAt (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  ∑ u : Point K p, if u.degree ∣ n then u.degree else 0
variable [Finite G] [Fact p.Prime]
theorem frobenius (hf : Fixes K (J.comap φ)) (h : Detect K (J.comap φ) p)
    (hr : Module.finrank ℚ K = J.index) (hp : (discr K).natAbs < p)
    (ha : Arithmetic p g) (n : ℕ) :
    Orbital.fixed J (φ g ^ n) = traceAt K p n := by
  obtain ⟨A,hA,hg⟩ := ha
  choose b hb using translated (K:=K) hA
  letI : Fintype (G ⧸ J) := Fintype.ofFinite _
  have ht : Function.Bijective (orbitMap φ J g b) := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨orbit_inj hf h hg hb,?_⟩
    rw [Nat.card_eq_fintype_card (α:=Labels K p)]
    simp only [Labels,Fintype.card_sigma,Fintype.card_fin,Point.sum_degree hp,hr,Subgroup.index]
  let e := Equiv.ofBijective _ ht
  have hm : (∑ v : Labels K p, if v.fst.degree ∣ n then (1:ℤ) else 0) =
      ∑ q : G ⧸ J, if φ g ^ n • q = q then (1:ℤ) else 0 := by
    refine Fintype.sum_equiv e _ _ ?_
    rintro ⟨u,i⟩
    change _ = (if φ g ^ n • (φ (g^i.val*b u) : G ⧸ J) = (φ (g^i.val*b u) : G ⧸ J)
      then (1:ℤ) else 0)
    exact if_congr ((move φ J g (b u) i.val n).trans
      (cycle h hg u.belongs (hb u) n)).symm rfl rfl
  rw [Orbital.fixed_sum,mul_one,Fintype.sum_sigma] at hm
  apply Int.ofNat_inj.mp
  rw [← hm,traceAt]
  push_cast
  apply sum_congr rfl
  intro v _
  by_cases hv : v.degree ∣ n <;> simp [hv]
theorem eventually_frobenius (φ : GQ →* G) (hφ : Function.Surjective φ) (J : Subgroup G)
    [Fact (IsOpen (J.comap φ : Set GQ))] :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : GQ), Arithmetic p g → ∀ n : ℕ,
      Orbital.fixed J (φ g ^ n) = traceAt (fixed (J.comap φ)) p n := by
  have hr : Module.finrank ℚ (fixed (J.comap φ)) = J.index :=
    (finrank_fixedFieldOf (J.comap φ)).trans (J.index_comap_of_surjective hφ)
  have : (J.comap φ).FiniteIndex := ⟨(J.index_comap_of_surjective hφ).trans_ne
    (Subgroup.index_ne_zero)⟩
  filter_upwards [(fixed_subgroup (J.comap φ)).detect,
    eventually_gt_atTop (discr (fixed (J.comap φ))).natAbs] with p h hp hP g hg n
  exact frobenius (fixed_subgroup _) (h hP.out) hr hp hg n
end GLPrime.Cycles
end
end

-- Cycles.TransformSystem
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Cycles
open scoped Pointwise
open New NumberField GLPrime.PlaceTheory GLPrime.GalChar GLPrime.QuarticField
open GLPrime.Orbital (Frame Parts)
variable {p n m : ℕ} {K : Type} [Field K] [NumberField K] [Algebra K Ω]
  {A : ClosurePlace} {v w : FinPlace K} {x y g : GQ}
  {G : Type} [Group G] {φ : GQ →* G} {J : Subgroup G}
open GLPrime.Orbital (eta orbit)
open GLPrime.Conjugates (character conjugate)
open GLPrime.Harmonic (Table)
open OGP (Form wt)
variable {N P k ℓ : ℕ} [Fact ℓ.Prime] {c : GQ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T : Table ℓ c k a} {R : Frame T G}
structure ComparisonData (k : ℕ) where
  N : ℕ
  I : Type
  [fi : Fintype I]
  [ni : Nonempty I]
  f : I → ℕ → ℂ
  χ : I → DirichletCharacter ℂ N
  form : ∀ i, Form N k (χ i) (f i)
  J : Type
  [fj : Fintype J]
  K : J → Type
  [field : ∀ j, Field (K j)]
  [nf : ∀ j, NumberField (K j)]
  [complex : ∀ j, IsTotallyComplex (K j)]
  b : J → ℤ
  identities : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ r : I → ℂ,
    (∀ i, r i ≠ 0 ∧ (wt k (f i) p : ℂ) = orbit (r i) 1) ∧
    ∀ n : ℕ, ∑ i, orbit (r i) n * (1 + eta p ^ n) =
      ∑ j, (b j:ℂ) * traceAt (K j) p n
instance CFi (D : ComparisonData k) : Fintype D.I := D.fi
instance CNi (D : ComparisonData k) : Nonempty D.I := D.ni
instance CFj (D : ComparisonData k) : Fintype D.J := D.fj
instance CField (D : ComparisonData k) (j : D.J) : Field (D.K j) := D.field j
instance CNumber (D : ComparisonData k) (j : D.J) : NumberField (D.K j) := D.nf j
instance CImag (D : ComparisonData k) (j : D.J) : IsTotallyComplex (D.K j) := D.complex j
lemma ComparisonData.degree (D : ComparisonData k) :
    (∑ j, D.b j * (Module.finrank ℚ (D.K j) : ℤ)) = 8 * (Fintype.card D.I : ℤ) := by
  have h : ∀ᶠ p : ℕ in atTop, ∀ j : D.J, (discr (D.K j)).natAbs < p :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨B,hB⟩ := eventually_atTop.mp (D.identities.and h)
  obtain ⟨p,hp,ht⟩ := Nat.exists_infinite_primes B
  have : Fact p.Prime := ⟨ht⟩
  obtain ⟨r,_,he⟩ := (hB _ hp).1
  have hu (j : D.J) : traceAt (D.K j) p 0 = Module.finrank ℚ (D.K j) := by
    simp [traceAt,Point.sum_degree ((hB _ hp).2 j)]
  have hm := he 0
  simp only [hu,orbit,pow_zero,inv_one,sum_const,card_univ,nsmul_eq_mul] at hm
  have hh : (∑ j : D.J, (D.b j:ℂ) * Module.finrank ℚ (D.K j)) = 8 * (Fintype.card D.I:ℂ) := by
    rw [← hm];ring
  exact_mod_cast hh
end GLPrime.Cycles
end
end

-- Cycles.Anchor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Cycles
open scoped Pointwise
open New NumberField GLPrime.PlaceTheory GLPrime.GalChar GLPrime.QuarticField
open GLPrime.Orbital (Frame Parts)
variable {p n m : ℕ} {K : Type} [Field K] [NumberField K] [Algebra K Ω]
  {A : ClosurePlace} {v w : FinPlace K} {x y g : GQ}
  {G : Type} [Group G] {φ : GQ →* G} {J : Subgroup G}
open GLPrime.Orbital (eta orbit)
open GLPrime.Conjugates (character conjugate)
open GLPrime.Harmonic (Table)
open OGP (Form wt)
variable {N P k ℓ : ℕ} [Fact ℓ.Prime] {c : GQ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T : Table ℓ c k a} {R : Frame T G}
lemma transform_weight (R : Frame T G) (he : Projective.DataAt T χ p)
    [Fact p.Prime] (hg : Arithmetic p g) (hp : p.Coprime (N*P^2))
    {i : T.E →ₐ[ℚ] ℂ} {σ : ℂ ≃+* ℂ} (hσ : ∀ x, σ (T.arch x) = i x)
    (hf : Form (N*P^2) k (character σ (DM.Exclude.neu P χ)) (conjugate σ (DM.Exclude.remove P a))) :
    (wt k (conjugate σ (DM.Exclude.remove P a)) p:ℂ) = i (R.value (R.proj g)) := by
  have hc : p.Coprime P := hp.of_dvd_right
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
  have hh := weight_square hf hp
  rw [conjugate,DM.Exclude.value a hc,Conjugates.character_apply,DM.Exclude.neu_nat,
    MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc),one_pow,mul_one] at hh
  obtain ⟨x,y,_,_,hx,hy,hxy⟩ := he
  have hu : R.value (R.proj g) = x^2/y := by
    apply T.localMap.injective
    rw [R.value_proj, Harmonic.Q,(hxy g hg).1,(hxy g hg).2,map_div₀,map_pow]
  have hn : y ≠ 0 := fun h => Harmonic.det_ne T.ρ g (by rw [(hxy g hg).2,h,map_zero])
  rw [hu,map_div₀,map_pow,eq_div_iff ((map_ne_zero i).mpr hn),← hσ,← hσ,hx,hy,map_mul,map_pow,map_natCast σ,hh]
lemma twist (R : Frame T G) [Fact p.Prime] (hg : Arithmetic p g) (hp : p.Coprime 4) (n : ℕ) :
    eta (R.sign (R.proj g ^ n)).val = eta p ^ n := by
  rw [map_pow,R.cyclo,Units.val_pow_eq_pow_val,Eich.cycl_frob hg hp,map_pow]
end GLPrime.Cycles
end
end

-- Cycles.Descent
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Cycles
open scoped Pointwise
open New NumberField GLPrime.PlaceTheory GLPrime.GalChar GLPrime.QuarticField
open GLPrime.Orbital (Frame Parts)
variable {p n m : ℕ} {K : Type} [Field K] [NumberField K] [Algebra K Ω]
  {A : ClosurePlace} {v w : FinPlace K} {x y g : GQ}
  {G : Type} [Group G] {φ : GQ →* G} {J : Subgroup G}
open GLPrime.Orbital (eta orbit)
open GLPrime.Conjugates (character conjugate)
open GLPrime.Harmonic (Table)
open OGP (Form wt)
variable {N P k ℓ : ℕ} [Fact ℓ.Prime] {c : GQ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T : Table ℓ c k a} {R : Frame T G}
lemma imaginary (R : Frame T G) (J : Parts R.sign.ker) (hc : IsComplexConj c)
    [Fact (IsOpen (J.val.comap R.proj : Set GQ))] :
    IsTotallyComplex (fixed (J.val.comap R.proj)) := by
  constructor
  intro v
  apply InfinitePlace.not_isReal_iff_isComplex.mp
  intro hv
  obtain ⟨d,hd⟩ := exists_isComplexConj (J.val.comap R.proj) hv
  obtain ⟨z,hz⟩ := conjugates hc (g:=d.val) hd
  exact R.excluded J hc z (hz.symm ▸ d.property)
theorem comparison (hf : Form N k χ a) (hk : 3 ≤ k) (hc : IsComplexConj c)
    (T : Table ℓ c k a) (hi : ¬Harmonic.UnboundedRatio T.ρ) :
    Nonempty (ComparisonData k) := by
  obtain ⟨G,hG,hg,⟨R⟩⟩ := Orbital.descent hf T hi
  have : Finite (Subgroup G) := Orbital.finite_subgroups
  letI : Fintype (Parts R.sign.ker) := Fintype.ofFinite _
  letI : Fintype G := Fintype.ofFinite _
  let J := Parts R.sign.ker
  have ho (j : Parts R.sign.ker) : Fact (IsOpen (j.val.comap R.proj : Set GQ)) :=
    ⟨R.preimage_open _⟩
  let F (j : Parts R.sign.ker) : Type := fixed (j.val.comap R.proj)
  have hz (j : Parts R.sign.ker) : IsTotallyComplex (F j) := imaginary R _ hc
  obtain ⟨b,hb⟩ := R.artin hi
  choose σ hσ using fun i : T.E →ₐ[ℚ] ℂ => Growth.move T.arch i.toRingHom
  obtain ⟨P,hP,hforms⟩ := Conjugates.forms hf hk
  let I := G × (T.E →ₐ[ℚ] ℂ)
  have : Nonempty (T.E →ₐ[ℚ] ℂ) := ⟨T.arch.toRatAlgHom⟩
  let f (i : I) := conjugate (σ i.2) (DM.Exclude.remove P a)
  let ξ (i : I) := character (σ i.2) (DM.Exclude.neu P χ)
  refine ⟨⟨N*P^2,I,f,ξ,fun i => hforms (σ i.2),J,F,b,?_⟩⟩
  have ht : ∀ᶠ p : ℕ in atTop, ∀ j : Parts R.sign.ker, ∀ [Fact p.Prime] (g : GQ),
      Arithmetic p g → ∀ n : ℕ,
        Orbital.fixed j.val (R.proj g ^ n) = traceAt (F j) p n :=
    eventually_all.mpr fun j => eventually_frobenius R.proj R.onto j.val
  filter_upwards [ht,Projective.data hf T,eventually_gt_atTop (N*P^2),eventually_gt_atTop 4]
    with p hr hd hp hl hpr
  obtain ⟨g,hg⟩ := IndexSign.arithmetic_exists hpr.out
  have hu := hpr.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hf.level (pow_pos hP 2)) hp)
  have hv := hpr.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) hl)
  choose r hn he using fun i : T.E →ₐ[ℚ] ℂ => R.profile.orbits i.toRingHom (R.proj g)
  refine ⟨fun i => r i.2,fun i => ⟨hn i.2,?_⟩,fun n => ?_⟩
  · rw [← he,pow_one]
    exact transform_weight R hd hg hu (i:=i.2) (hσ i.2) (hforms (σ i.2))
  have ha := hb (R.proj g ^ n)
  rw [twist R hg hv] at ha
  simp_rw [hr _ g hg] at ha
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  simp_rw [← he]
  exact ha
end GLPrime.Cycles
end
end

-- EulerFacts.Log
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.EulerFacts
open PowerSeries
variable {F G : (PowerSeries ℂ)} {t u : ℕ → ℂ} {m n d k p q : ℕ} {x y z : ℂ}
def more (t : ℕ → ℂ) : (PowerSeries ℂ) := PowerSeries.mk fun n => t (n+1)
lemma more_coeff (t : ℕ → ℂ) (n : ℕ) : coeff n (more t) = t (n+1) := coeff_mk ..
lemma more_add (t u : ℕ → ℂ) : more (t+u) = more t + more u := by
  apply PowerSeries.ext;intro n;rw [map_add,more_coeff,more_coeff,more_coeff,Pi.add_apply]
lemma more_zero : more 0 = 0 := by
  apply PowerSeries.ext;intro n;rw [more_coeff,map_zero];rfl
lemma more_neg (t : ℕ → ℂ) : more (-t) = -more t := by
  apply PowerSeries.ext;intro n;rw [map_neg,more_coeff,more_coeff];rfl
structure Generates (F : (PowerSeries ℂ)) (t : ℕ → ℂ) : Prop where
  constant : constantCoeff F = 1
  law : derivative F = F * more t
namespace Generates
lemma ne (h : Generates F t) : F ≠ 0 := by
  intro he
  have hh := h.constant
  rw [he,map_zero] at hh
  exact zero_ne_one hh
lemma one : Generates 1 0 :=
  ⟨map_one _,by rw [derivative_one,more_zero,mul_zero]⟩
lemma mul (hf : Generates F t) (hg : Generates G u) : Generates (F*G) (t+u) := by
  constructor
  · rw [map_mul,hf.constant,hg.constant,one_mul]
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hf.law,hg.law,more_add]
  ring
lemma inverse (h : Generates F t) (he : G*F=1) : Generates G (-t) := by
  constructor
  · simpa [h.constant] using congrArg constantCoeff he
  apply mul_left_cancel₀ h.ne
  have hd := congrArg derivative he
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.law,derivative_one] at hd
  rw [more_neg]
  linear_combination hd
lemma trivial (h : Generates F 0) : F = 1 := by
  apply derivative.ext
  · rw [h.law,more_zero,mul_zero,derivative_one]
  rw [h.constant,map_one]
lemma unique (hf : Generates F t) (hg : Generates G t) : F = G := by
  have hh := PowerSeries.inv_mul_cancel G (hg.constant.trans_ne one_ne_zero)
  have hm := hf.mul (hg.inverse hh)
  rw [add_neg_cancel] at hm
  rw [← one_mul G,← hm.trivial,mul_assoc,hh,mul_one]
lemma pow (hf : Generates F t) (n : ℕ) : Generates (F^n) (fun j => (n:ℂ)*t j) := by
  induction n with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul]; exact one
  | succ n ih =>
    have h := ih.mul hf
    rw [pow_succ]
    convert h using 1
    funext j;rw [Pi.add_apply,Nat.cast_succ];ring
lemma product {I : Type} {P : I → (PowerSeries ℂ)} {v : I → ℕ → ℂ} (s : Finset I)
    (h : ∀ i, Generates (P i) (v i)) :
    Generates (∏ i ∈ s, P i) (fun j => ∑ i ∈ s, v i j) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact one
  | insert i s hi ih =>
    rw [prod_insert hi]
    convert (h i).mul ih using 1
    funext j;rw [Pi.add_apply,sum_insert hi]
end Generates
end GLPrime.EulerFacts
end
end

end Ogp01AnglesTypicalProof
