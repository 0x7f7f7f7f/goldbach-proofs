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
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Fold.Bundle
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
variable [NeZero Q]
structure Compatible (ξ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (χ : DirichletCharacter ℂ Q) (j : ℕ) : Prop where
  small : j ≤ 1
  level : N ∣ Q
  large : Large M Q
  match_char : ∀ d : ℤ, IsUnit (d:ZMod Q) → χ d = ξ d * conj (ψ d)
def pair (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (j : ℕ) (τ : ℍ) :=
  OGP.series f τ * conj (theta ψ j τ)
def weight (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) (s : ℂ) (τ : ℍ) :=
  (τ.im:ℂ)^ell k j s * pair f ψ j τ
def atom (χ : DirichletCharacter ℂ Q) (k j : ℕ) (s : ℂ) (τ : ℍ) [NeZero c] (hq : Q ∣ c) (d : ℤ) :=
  (Shim.X c s / c) * χ.changeLevel hq d * quad (d:ZMod c) *
    Arch.core k j 0 0 s τ.im (τ.re + d/(c:ℝ))
lemma Compatible.ident (hc : Compatible ξ ψ χ j) (h : G 1 0 = c) (hq : Q ∣ c) :
    χ.changeLevel hq (G 1 1) = ξ (G 1 1) * conj (ψ (G 1 1)) := by
  have hd := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (act_corr h))
  let F := ZMod.castHom hq (ZMod Q)
  have ht : IsUnit (G 1 1:ZMod Q) := by simpa only [map_intCast] using hd.map F
  have he := χ.changeLevel_eq_cast_of_dvd hq hd.unit
  change _ = χ (F _) at he
  rw [IsUnit.unit_spec,map_intCast F,hc.match_char _ ht] at he
  exact he
lemma height [NeZero c] (h : G 1 0 = c) (τ : ℍ) (w : ℂ) :
    ((G • τ).im:ℂ)^w =
    (τ.im:ℂ)^w * (↑(‖(c:ℂ)*point c (G 1 1) τ‖^2) : ℂ)^(-w) := by
  rw [act_im h,div_eq_mul_inv,ofReal_mul,ofReal_inv,num_cpow τ.im_pos,
    inv_cpow _ _ (by rw [arg_ofReal_of_nonneg (sq_nonneg _)];exact Real.pi_ne_zero.symm),
    cpow_neg]
lemma weight_atom [NeZero c] (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f)
    (h : G 1 0 = c) (hq : Q ∣ c) (τ : ℍ) (s : ℂ) :
    weight f ψ k j s (G • τ) =
      weight f ψ k j s τ * lead k j * atom χ k j s τ hq (G 1 1) := by
  have hl : Large M c := dvd_trans hc.large hq
  rw [weight,height h,pair,act_form h (hc.level.trans hq) hf,
    act_theta h hl ψ hc.small,map_mul,map_mul,map_mul,map_mul,map_pow,Unary.conj_quad,
    weight,pair,atom,hc.ident h,point_eq]
  have he := powers (c:=c) k j s τ.im_pos (τ.re + G 1 1/(c:ℝ))
  linear_combination (τ.im:ℂ)^ell k j s * OGP.series f τ * conj (theta ψ j τ) *
    ξ (G 1 1) * conj (ψ (G 1 1)) * quad (G 1 1:ZMod c) * he
end GLPrime.Eisen.Fold
end
end
-- Fold.Index
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
def entries (G : SL) := (G 1 0,G 1 1)
lemma prim (G : SL) : DM.Grid.factor (entries G) = 1 := by
  apply Int.isCoprime_iff_gcd_eq_one.mp
  exact ⟨-G 0 1,G 0 0,by unfold entries;simp only;linear_combination sl2_det_coordinates G⟩
lemma represented (G : SL) : ∃ v, DM.vec₀ v = entries G := DM.vec_exists _ (prim G)
def signedIdx (G : SL) : CosetIdx × Bool := (represented G).choose
def idx (G : SL) := (signedIdx G).1
lemma signed_idx (G : SL) : DM.vec₀ (signedIdx G) = entries G := (represented G).choose_spec
lemma idx_signed (r : CosetIdx) (b : Bool) : idx (DM.signed r b) = r := by
  have he := DM.vec_inj ((signed_idx (DM.signed r b)).trans (DM.signed_vec r b).symm)
  exact congrArg Prod.fst he
lemma idx_matrix (r : CosetIdx) : idx (matrix r) = r := idx_signed r true
lemma idx_neg (r : CosetIdx) : idx (-matrix r) = r := idx_signed r false
lemma represent (G : SL) :
    entries G = entries (matrix (idx G)) ∨ entries G = entries (-matrix (idx G)) := by
  let b := (signedIdx G).2
  have he : entries G = entries (DM.signed (idx G) b) :=
    (signed_idx G).symm.trans (DM.signed_vec (idx G) b)
  cases hb : b
  · rw [hb] at he;exact .inr he
  · rw [hb] at he;exact .inl he
lemma idx_eq (h : entries G = entries H) : idx G = idx H :=
  congrArg Prod.fst (DM.vec_inj ((signed_idx G).trans (h.trans (signed_idx H).symm)))
lemma idx_neg_all (G : SL) : idx (-G) = idx G := by
  rcases represent G with h | h
  · exact (idx_eq (show entries (-G) = entries (-matrix (idx G)) from
      congrArg Neg.neg h)).trans (idx_neg _)
  · refine (idx_eq (H:=matrix (idx G)) ?_).trans (idx_matrix _)
    have he := congrArg Neg.neg h
    change entries (-G) = - -entries (matrix (idx G)) at he
    rwa [neg_neg] at he
lemma entries_mul (h : entries G = entries H) (g : SL) :
    entries (G*g) = entries (H*g) := by
  obtain ⟨i,hi⟩ := (sl2_same_bottom_row_iff_translation G H).mp (Prod.mk.inj h)
  rw [hi,mul_assoc]
  exact Prod.ext (DM.bottom_trans (H*g) i).1 (DM.bottom_trans (H*g) i).2
lemma move_idx (G g : SL) : idx (G*g) = idx (matrix (idx G) * g) := by
  rcases represent G with h | h
  · exact idx_eq (entries_mul h _)
  rw [idx_eq (entries_mul h g),neg_mul,idx_neg_all]
def shift (g : SL) : Equiv.Perm CosetIdx where
  toFun r := idx (matrix r * g)
  invFun r := idx (matrix r * g⁻¹)
  left_inv r := by dsimp only;rw [← move_idx,mul_inv_cancel_right,idx_matrix]
  right_inv r := by dsimp only;rw [← move_idx,inv_mul_cancel_right,idx_matrix]
lemma shift_apply (g : SL) (r : CosetIdx) : shift g r = idx (matrix r * g) := rfl
end GLPrime.Eisen.Fold
end
end
-- Fold.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
def Period (W : ℍ → ℂ) := ∀ z, W ((1:ℝ) +ᵥ z) = W z
lemma theta_period (ψ : DirichletCharacter ℂ M) (j : ℕ) (z : ℂ) :
    theta ψ j (1+z) = theta ψ j z := by
  refine tsum_congr fun i => ?_
  have he := Unary.wave_int (c:=1) (i^2)
  rw [Subsingleton.elim (((i^2:ℤ):ZMod 1)) 0,AddChar.map_zero_eq_one] at he
  rw [Int.cast_pow,Nat.cast_one,div_one] at he
  rw [Unary.uterm,Unary.uterm,add_mul,one_mul,Registry.Heat.wave_add,he,one_mul]
lemma period_weight (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) (s : ℂ) :
    Period (weight f ψ k j s) := by
  intro τ
  rw [weight,UpperHalfPlane.vadd_im,pair,UpperHalfPlane.coe_vadd,Complex.ofReal_one,
    theta_period,OGP.series_period,weight,pair]
variable {W : ℍ → ℂ}
lemma Period.bottom (hp : Period W) (he : entries G = entries H) (τ : ℍ) :
    W (G • τ) = W (H • τ) := by
  obtain ⟨i,hi⟩ := (sl2_same_bottom_row_iff_translation G H).mp (Prod.mk.inj he)
  rw [hi,mul_smul,UpperHalfPlane.modular_T_zpow_smul]
  exact int_vadd_inv_of_periodic hp _ _
lemma Period.ident (hp : Period W) (G : SL) (τ : ℍ) :
    W (G • τ) = W (matrix (idx G) • τ) := by
  rcases represent G with h | h
  · exact hp.bottom h τ
  rw [hp.bottom h,ModularGroup.SL_neg_smul]
def values (W : ℍ → ℂ) (τ : ℍ) (r : CosetIdx) := W (matrix r • τ)
lemma values_eq (W : ℍ → ℂ) (τ : ℍ) (r : CosetIdx) :
    values W τ r = W (r.out⁻¹ • τ) := by rw [values,DM.act]
lemma values_tsum (W : ℍ → ℂ) (τ : ℍ) :
    ∑' r, values W τ r = folded W τ :=
  tsum_congr (values_eq W τ)
lemma Period.shift (hp : Period W) (g : SL) (τ : ℍ) (r : CosetIdx) :
    values W (g • τ) r = values W τ (Fold.shift g r) := by
  rw [values,values,shift_apply,← mul_smul,hp.ident (matrix r * g)]
lemma Period.shift_sum (hp : Period W) (g : SL) (h : Summable (values W τ)) :
    Summable (values W (g • τ)) :=
  (h.comp_injective (Fold.shift g).injective).congr (fun r => (hp.shift g τ r).symm)
end GLPrime.Eisen.Fold
end
end
-- Fold.Mask
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
open DM (Label label lift)
variable {W : ℍ → ℂ}
def mask (l : Label Q) : ℂ := if l.val 1 0 = 0 then 1 else 0
def sieve (Q : ℕ) (W : ℍ → ℂ) (τ : ℍ) (r : CosetIdx) :=
  mask (label Q (matrix r)) * values W τ r
def restricted (Q : ℕ) (W : ℍ → ℂ) (τ : ℍ) := ∑' r, sieve Q W τ r
lemma mask_label (Q : ℕ) (G : SL) :
    mask (label Q G) = if (Q:ℤ) ∣ G 1 0 then 1 else 0 := by
  simp only [mask,show (label Q G).val 1 0 = (G 1 0:ZMod Q) from rfl,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
lemma mask_index (Q : ℕ) (G : SL) :
    mask (label Q (matrix (idx G))) = mask (label Q G) := by
  rw [mask_label,mask_label]
  rcases represent G with h | h
  · have he := congrArg Prod.fst h
    change G 1 0 = matrix (idx G) 1 0 at he
    rw [he]
  · have he := congrArg Prod.fst h
    change G 1 0 = -(matrix (idx G) 1 0) at he
    simp only [he,dvd_neg]
lemma dominated (l : CosetIdx → Label Q) (h : Summable (values W τ)) :
    Summable (fun r => mask (l r) * values W τ r) := by
  refine Summable.of_norm_bounded h.norm (fun r => ?_)
  rw [mask]
  split <;> simp
lemma sieve_sum (Q : ℕ) (h : Summable (values W τ)) : Summable (sieve Q W τ) :=
  dominated (fun r => label Q (matrix r)) h
variable [NeZero Q]
def mult (Q : ℕ) [NeZero Q] := ∑ l : Label Q, mask l
lemma mult_pos (Q : ℕ) [NeZero Q] : mult Q ≠ 0 := by
  have hu : (1:Label Q).val 1 0 = 0 := by change (1 : Matrix (Fin 2) (Fin 2) (ZMod Q)) 1 0 = 0;simp
  rw [mult]
  simp only [mask,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_ne_zero]
  exact card_ne_zero.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
lemma count (l : Label Q) : ∑ g : Label Q, mask (l*g⁻¹) = mult Q := by
  exact Equiv.sum_comp ((Equiv.inv (Label Q)).trans (Equiv.mulLeft l)) mask
lemma Period.sieve (hp : Period W) (g : Label Q) (τ : ℍ) :
    restricted Q W (lift g • τ) =
      ∑' r, mask (label Q (matrix r)*g⁻¹) * values W τ r := by
  rw [restricted,← (Fold.shift (lift g)).tsum_eq
    (fun r => mask (label Q (matrix r)*g⁻¹) * values W τ r)]
  refine tsum_congr fun r => ?_
  have he : label Q (matrix (idx (matrix r * lift g)))*g⁻¹ =
      label Q (matrix (idx (matrix r * lift g)) * (lift g)⁻¹) := by
    rw [map_mul,map_inv,DM.label_lift]
  rw [Fold.sieve,hp.shift,shift_apply,he,← mask_index Q (_ * (lift g)⁻¹),← move_idx,
    mul_inv_cancel_right,idx_matrix]
lemma Period.total (hp : Period W) (Q : ℕ) [NeZero Q] (h : Summable (values W τ)) :
    ∑ g : Label Q, restricted Q W (lift g • τ) = mult Q * folded W τ := by
  have he := (hasSum_sum (s:=univ) fun (g : Label Q) _ =>
    (dominated (fun r => label Q (matrix r)*g⁻¹) h).hasSum).tsum_eq
  simp_rw [hp.sieve]
  rw [← he,← values_tsum,← tsum_mul_left]
  refine tsum_congr fun r => ?_
  rw [← sum_mul,count]
end GLPrime.Eisen.Fold
end
end
-- Fold.Cell
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
open DM (Label label lift)
variable {W : ℍ → ℂ}
def pos (r : CosetIdx) := ((row r).1.toNat,(row r).2)
lemma in_range {c : ℕ} {d : ℤ} (h : 0 < c) (he : IsUnit (d:ZMod c)) :
    (c,d) ∈ Set.range pos := by
  have hg := Int.isCoprime_iff_gcd_eq_one.mp ((ZMod.isUnit_intCast_iff_isCoprime d c).mp he)
  obtain ⟨r,b,hr⟩ := repr _ _ hg
  have hh := rpos r
  cases b
  · simp only [Bool.false_eq_true,ite_false] at hr
    rw [← hr] at hh
    dsimp only at hh
    omega
  · simp only [ite_true] at hr
    exact ⟨r,by rw [pos,← hr];simp⟩
lemma hit_zero : (0,1) ∈ Set.range pos := by
  obtain ⟨r,hr⟩ := (gamma0_cusp_row_bijective 1 1).2
    ⟨(0,1),by simp,isCoprime_one_left,.inr ⟨rfl,rfl⟩⟩
  have he : row r = (0,1) := congrArg Subtype.val hr
  exact ⟨r,by simp [pos,he]⟩
lemma pos_first (r : CosetIdx) : matrix r 1 0 = ((pos r).1:ℤ) := by
  change (row r).1 = (((row r).1.toNat):ℤ)
  have hr := rpos r
  omega
lemma pos_second (r : CosetIdx) : matrix r 1 1 = (pos r).2 := rfl
lemma pos_inj : Function.Injective pos := by
  intro r q e
  have hh : entries (matrix r) = entries (matrix q) := by
    rw [entries,entries,pos_first r,pos_first q,pos_second r,pos_second q,e]
  simpa only [idx_matrix] using idx_eq hh
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ) (s : ℂ) (τ : ℍ)
def cell (W : ℍ → ℂ) (x : ℕ × ℤ) : ℂ :=
  if hn : x.1 = 0 then (if x.2 = 1 then W τ else 0)
  else if hq : Q ∣ x.1 then
    haveI : NeZero x.1 := ⟨hn⟩
    W τ * lead k j * atom χ k j s τ hq x.2
  else 0
lemma cell_subset (W : ℍ → ℂ) : Function.support (cell χ k j s τ W) ⊆ Set.range pos := by
  rintro ⟨c,d⟩ ht
  by_cases hz : c = 0
  · by_cases hd : d = 1
    · subst c d; exact hit_zero
    · exact (ht (by simp [cell,hz,hd])).elim
  have : NeZero c := ⟨hz⟩
  by_cases hd : IsUnit (d:ZMod c)
  · exact in_range (Nat.pos_of_ne_zero hz) hd
  exact (ht (by
    simp only [cell,hz,↓reduceDIte]
    split
    · rw [atom,MulChar.map_nonunit _ hd];ring
    · rfl)).elim
end GLPrime.Eisen.Fold
end
end
-- Fold.Table
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
open DM (Label label lift)
variable {W : ℍ → ℂ}
variable [NeZero Q]
lemma zero_values (hp : Period W) (r : CosetIdx) (he : (pos r).1 = 0) (τ : ℍ) :
    values W τ r = W τ ∧ (pos r).2 = 1 := by
  have hh := rpos r
  have hx := pos_first r
  rw [he,Nat.cast_zero] at hx
  change (row r).1 = 0 at hx
  have hy : (row r).2 = 1 := (hh.resolve_left (by omega)).2
  have hb : entries (matrix r) = entries 1 :=
    Prod.ext (by change (row r).1 = (1:SL) 1 0;rw [hx];rfl)
      (by change (row r).2 = (1:SL) 1 1;rw [hy];rfl)
  exact ⟨(hp.bottom hb τ).trans (by rw [one_smul]),hy⟩
lemma cell_eq (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f) (s : ℂ) (τ : ℍ) (r : CosetIdx) :
    cell χ k j s τ (weight f ψ k j s) (pos r) = sieve Q (weight f ψ k j s) τ r := by
  have he : (Q:ℤ) ∣ matrix r 1 0 ↔ Q ∣ (pos r).1 := by rw [pos_first];exact_mod_cast Iff.rfl
  rw [sieve,mask_label]
  simp only [he]
  by_cases h : (pos r).1 = 0
  · obtain ⟨hv,hd⟩ := zero_values (period_weight f ψ k j s) r h τ
    simp [cell,h,hd,hv]
  have : NeZero (pos r).1 := ⟨h⟩
  rw [cell,dite_eq_right h]
  by_cases hq : Q ∣ (pos r).1
  · rw [dite_eq_left hq,ite_eq_left hq,one_mul,values,weight_atom hc hf (pos_first r) hq,pos_second]
  rw [dite_eq_right hq,ite_eq_right hq,zero_mul]
lemma cell_sum (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f) (s : ℂ) (τ : ℍ)
    (hs : Summable (values (weight f ψ k j s) τ)) :
    Summable (cell χ k j s τ (weight f ψ k j s)) := by
  refine (pos_inj.summable_iff ?_).mp ?_
  · exact fun x hx => Classical.byContradiction (fun h => hx (cell_subset χ k j s τ _ h))
  exact (sieve_sum Q hs).congr fun r => (cell_eq hc hf s τ r).symm
lemma cell_tsum (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f) (s : ℂ) (τ : ℍ) :
    restricted Q (weight f ψ k j s) τ = ∑' x, cell χ k j s τ (weight f ψ k j s) x := by
  rw [restricted,← pos_inj.tsum_eq (cell_subset χ k j s τ _)]
  exact tsum_congr fun r => (cell_eq hc hf s τ r).symm
end GLPrime.Eisen.Fold
end
end
-- Fold.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
open DM (Label label lift)
variable {W : ℍ → ℂ}
variable [NeZero Q]
lemma atom_split [NeZero c] (χ : DirichletCharacter ℂ Q) (k j : ℕ) (s : ℂ) (τ : ℍ)
    (hq : Q ∣ c) (d : ZMod c) (l : ℤ) :
    atom χ k j s τ hq (Unary.splitInt c (d,l)) =
    (Shim.X c s / c) * (χ.changeLevel hq d * quad d) *
      Arch.core k j 0 0 s τ.im (τ.re + d.val/(c:ℝ) + l) := by
  have hh : τ.re + (Unary.splitInt c (d,l) : ℝ) / c = τ.re + d.val/(c:ℝ) + l := by
    have ht : (c:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
    rw [Unary.split_apply]
    dsimp only
    push_cast
    field_simp
    ring
  rw [atom,Unary.split_cast,hh,mul_assoc (_ / _) (χ.changeLevel hq d)]
lemma cell_row (χ : DirichletCharacter ℂ Q) (k j : ℕ) (s : ℂ) (τ : ℍ)
    (W : ℍ → ℂ) (hs : Summable (cell χ k j s τ W)) (n : ℕ) :
    ∑' d : ℤ, cell χ k j s τ W (n,d) =
      (if n=0 then W τ else 0) + W τ * lead k j * Arch.row χ k j τ s n := by
  by_cases hn : n = 0
  · simp [cell,hn,Arch.row]
  have : NeZero n := ⟨hn⟩
  by_cases hq : Q ∣ n
  · rw [Unary.split_tsum (c:=n) (hs.prod_factor n),Arch.row,dite_eq_left hn,dite_eq_left hq,
      ite_eq_right hn,zero_add,mul_sum,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← tsum_mul_left,← tsum_mul_left,← tsum_mul_left]
    refine tsum_congr fun l => ?_
    simp only [cell,dite_eq_right hn,dite_eq_left hq]
    rw [atom_split];ring
  simp [cell,hn,hq,Arch.row]
theorem restricted_eval (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f)
    (h₁ : 2 < s.re) (h₂ : s.re < 4) (τ : ℍ)
    (hs : Summable (values (weight f ψ k j s) τ)) :
    restricted Q (weight f ψ k j s) τ =
      weight f ψ k j s τ +
        weight f ψ k j s τ * lead k j * ∑' n, Arch.row χ k j τ s n := by
  let W := weight f ψ k j s
  have h := cell_sum hc hf s τ hs
  rw [cell_tsum hc hf,h.tsum_prod]
  have he : Summable (fun n : ℕ => if n = 0 then W τ else 0) :=
    summable_of_ne_finset_zero (s:={0}) (by intro n hn;simp only [mem_singleton] at hn;rw [ite_eq_right hn])
  rw [tsum_congr (cell_row χ k j s τ (weight f ψ k j s) h)]
  rw [he.tsum_add ((Arch.row_sum k j χ τ h₁ h₂).mul_left (W τ * lead k j)),
    tsum_ite_eq,tsum_mul_left]
end GLPrime.Eisen.Fold
end
end
-- Fold.Rapid
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open OGP Asymptotics UpperHalfPlane CongruenceSubgroup ModularForm
open scoped ModularForm Manifold
open GLPrime.Registry
lemma scalar (hf : Form N k ξ f) : Scalar N k (waveFun f) := by
  refine ⟨hf.wave.holo,?_,fun G => (hf.vanishes G).isBoundedAtImInfty⟩
  intro G hg
  have ht : DM.reduce N G = 1 := congrArg Subtype.val hg
  have h₀ : G ∈ Gamma0 N := Gamma0_mem.mpr (by rw [← DM.reduce_apply,ht];rfl)
  have h₁ : (G 1 1:ZMod N) = 1 := by rw [← DM.reduce_apply,ht];rfl
  rw [hf.slash_char G h₀,h₁,map_one,one_smul]
lemma exp_slash (hf : Form N k ξ f) (G : SL) :
    (waveFun f ∣[(k:ℤ)] G) =O[atImInfty] fun τ => Real.exp (-2 * π * τ.im / N) := by
  have hs := scalar hf
  have ha : Scalar N k (waveFun f ∣[(k:ℤ)] G) := by
    rw [by_label hs.law (show DM.label N G = DM.label N G from rfl)]
    exact hs.slash _
  exact (hf.vanishes G).exp_decay_atImInfty (by exact_mod_cast hf.level : 0 < (N:ℝ))
    (periodic_comp_ofComplex ha.period) ha.hol (hs.bdd _)
def mag (k : ℕ) (f : ℕ → ℂ) (τ : ℍ) := ‖series f τ‖ * τ.im ^ ((k:ℝ)/2)
lemma mag_nn (k : ℕ) (f : ℕ → ℂ) (τ : ℍ) : 0 ≤ mag k f τ := by unfold mag;positivity
lemma rapid (hf : Form N k ξ f) (G : SL) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, mag k f (G • τ) * τ.im ^ m ≤ C := by
  have hN : (0:ℝ) < N := by exact_mod_cast hf.level
  have hp : -2 * π / N < (0:ℝ) := div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) hN
  have he := (isLittleO_exp_mul_rpow_of_lt (((k:ℝ)/2)+m) hp).isBigO.comp_tendsto
    (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop)
  have ht : (fun τ : ℍ => mag k f (G • τ) * τ.im ^ m) =O[atImInfty] fun _ => (1:ℝ) := by
    have hb : (fun τ : ℍ => mag k f (G • τ) * τ.im ^ m) =
        fun τ : ℍ => ‖(waveFun f ∣[(k:ℤ)] G) τ‖ * τ.im ^ (((k:ℝ)/2)+m) := by
      funext τ
      rw [Real.rpow_add τ.im_pos,Real.rpow_natCast,← mul_assoc,weight_slash]
      rfl
    rw [hb]
    refine ((exp_slash hf G).norm_left.mul (isBigO_refl
      (fun τ : ℍ => τ.im ^ (((k:ℝ)/2)+m)) _)).trans ?_
    simpa only [Function.comp_def,div_mul_eq_mul_div,zero_mul,Real.exp_zero] using! he
  obtain ⟨C,hC,h⟩ := ht.exists_pos
  rw [isBigOWith_iff,atImInfty,eventually_comap,eventually_atTop] at h
  obtain ⟨T,hT⟩ := h
  obtain ⟨L,hL,hb⟩ := hf.bound
  refine ⟨max C (L * (max 1 T)^m),lt_max_of_lt_left hC,fun τ => ?_⟩
  rcases le_total T τ.im with h₁ | h₁
  · apply le_max_of_le_left
    simpa only [Real.norm_of_nonneg (mul_nonneg (mag_nn _ _ _) (pow_nonneg τ.im_pos.le m)),
      norm_one,mul_one] using hT _ h₁ τ rfl
  apply le_max_of_le_right
  exact mul_le_mul (hb _ (G • τ).im_pos)
    (pow_le_pow_left₀ τ.im_pos.le (le_max_of_le_right h₁) _) (by positivity) hL.le
end GLPrime.Eisen.Fold
end
end
-- Rankin.Matrices
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {G : SL(2,ℤ)} {c d₀ a₀ j₀ : ℤ}
abbrev Row := ℤ × ℤ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def mat (r : Row) (x : ℝ) : Mat :=
  !![1 + x*r.1*r.2, x*r.2^2; -x*r.1^2, 1 - x*r.1*r.2]
theorem det_mat (r : Row) (x : ℝ) : (mat r x).det = 1 := by
  simp [mat,det_fin_two]
  ring
theorem mat_mul (r : Row) (x y : ℝ) : mat r x * mat r y = mat r (x+y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat] <;> ring
theorem mat_zero (r : Row) : mat r 0 = 1 := by simp [mat,one_fin_two]
def U (r : Row) (x : ℝ) : GL (Fin 2) ℝ :=
  ⟨mat r x,mat r (-x),by rw [mat_mul,add_neg_cancel,mat_zero],
    by rw [mat_mul,neg_add_cancel,mat_zero]⟩
theorem det_U (r : Row) (x : ℝ) : ((U r x).det:ℝ) = 1 := det_mat r x
def bottom (g : SL(2,ℤ)) : Row := (g 1 0,g 1 1)
theorem conjugate_U (g : SL(2,ℤ)) (x : ℝ) :
    mapGL ℝ g * U (bottom g) x = upperRightHom x * mapGL ℝ g := by
  have h : (g 0 0:ℝ) * g 1 1 - (g 0 1:ℝ)*g 1 0 = 1 := by
    exact_mod_cast (show g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 from
      (det_fin_two (g:Matrix _ _ ℤ)).symm.trans (det_coe g))
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [U,mat,bottom,upperRightHom_apply,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination x * (g 1 0:ℝ) * h
  · linear_combination x * (g 1 1:ℝ) * h
  · ring
  · ring
def S (Q : ℕ) [NeZero Q] (t : ℤ) : GL (Fin 2) ℝ :=
  ⟨!![(t:ℝ), 1/(Q:ℝ); -(Q:ℝ), 0],!![(0:ℝ), -1/(Q:ℝ); (Q:ℝ), t],by
      have hq : (Q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
      ext i j
      fin_cases i <;> fin_cases j <;> simp [one_fin_two,Matrix.mul_apply,Fin.sum_univ_two,hq] <;>
        field_simp <;> ring,by
      have hq : (Q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
      ext i j
      fin_cases i <;> fin_cases j <;> simp [one_fin_two,Matrix.mul_apply,Fin.sum_univ_two,hq] <;>
        field_simp <;> ring⟩
theorem det_S (t : ℤ) : ((S Q t).det:ℝ) = 1 := by
  have hq : (Q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  rw [val_det_apply]
  simp [S,det_fin_two,hq]
abbrev IMat := Matrix (Fin 2) (Fin 2) ℤ
def B (Q : ℕ) (a c d t j : ℤ) : IMat :=
  !![a*d^2, j; (Q:ℤ)*(1-a*c*d), a*c^2+(1-a*c*d)*t]
set_option maxHeartbeats 800000 in
theorem ratio (hj : a₀*d₀*(d₀*t-c) - 1 = Q*j₀) :
    (↑(U ((Q:ℤ)*c,d₀) (a₀/(Q:ℝ)) * (S Q t)⁻¹) : Mat) =
    (B Q a₀ c d₀ t j₀).map (Int.castRingHom ℝ) := by
  have hq : (Q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hh : (a₀:ℝ)*d₀*((d₀:ℝ)*t-c) - 1 = Q*(j₀:ℝ) := by exact_mod_cast hj
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U,S,mat,B,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> try ring
  linear_combination hh
end GLPrime.Eisen.Rankin
end
end
-- Rankin.CuspRatio
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {G : SL(2,ℤ)} {c d₀ a₀ j₀ : ℤ}
open CongruenceSubgroup
omit [NeZero Q] in
theorem via_integer (hf : Form N k ξ f) {A D : GL (Fin 2) ℝ}
    (hA : (A.det:ℝ) = 1) (hB : (D.det:ℝ) = 1) (g : IMat)
    (hg : (↑(A * D⁻¹) : Mat) = g.map (Int.castRingHom ℝ))
    (hl : (N:ℤ) ∣ g 1 0) :
    waveFun f ∣[(k:ℤ)] A = ξ (g 1 1) • (waveFun f ∣[(k:ℤ)] D) := by
  have hd : (A * D⁻¹).det.val = 1 := by
    rw [map_mul,map_inv,Units.val_mul,hA,one_mul]
    have hh := (D.det).mul_inv
    rw [hB,one_mul] at hh
    exact hh
  rw [val_det_apply,hg] at hd
  change ((Int.castRingHom ℝ).mapMatrix g).det = 1 at hd
  rw [← RingHom.map_det] at hd
  change (g.det : ℝ) = 1 at hd
  have hd' : g.det = 1 := by exact_mod_cast hd
  let γ : SL(2,ℤ) := ⟨g,hd'⟩
  have h : mapGL ℝ γ = A * D⁻¹ := by
    apply Units.ext
    rw [mapGL_coe_matrix,hg]
    rfl
  have he : A = mapGL ℝ γ * D := by rw [h,inv_mul_cancel_right]
  have hu : γ ∈ Gamma0 N := Gamma0_mem.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hl)
  have hγ := hf.slash_char γ hu
  rw [ModularForm.SL_slash] at hγ
  change waveFun f ∣[(k:ℤ)] mapGL ℝ γ = _ at hγ
  rw [he,SlashAction.slash_mul,hγ,ModularForm.smul_slash,σ,if_pos (by rw [hB];exact zero_lt_one)]
  rfl
omit [NeZero Q] in
lemma ratio_residue (ha : (a₀:ZMod Q)*d₀*((d₀:ZMod Q)*t-c) = 1) (j : ℤ) :
    (d₀:ZMod Q) * (B Q a₀ c d₀ t j 1 1:ZMod Q) = (d₀:ZMod Q)*t-c := by
  change (d₀:ZMod Q) * ((a₀*c^2+(1-a₀*c*d₀)*t:ℤ):ZMod Q) = _
  push_cast
  linear_combination -(c:ZMod Q) * ha
omit [NeZero Q] in
lemma ratio_char (h : N ∣ Q) (ha : (a₀:ZMod Q)*d₀*((d₀:ZMod Q)*t-c) = 1) (j : ℤ) :
    ξ (B Q a₀ c d₀ t j 1 1) =
    ξ.changeLevel h ((d₀:ZMod Q)*t-c) * (ξ.changeLevel h)⁻¹ d₀ := by
  have hd := isUnit_of_mul_isUnit_right (IsUnit.of_mul_eq_one _ ha)
  have hm := ratio_residue ha j
  have hu : IsUnit ((d₀:ZMod Q)*t-c) := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans ha)
  rw [← hm] at hu ⊢
  rw [map_mul,mul_right_comm,← MulChar.mul_apply,mul_inv_cancel,MulChar.one_apply hd,
    one_mul,lift_unit h ξ (isUnit_of_mul_isUnit_right hu),map_intCast (ZMod.castHom h (ZMod N))]
theorem cusp_ratio (hf : Form N k ξ f) (h : N ∣ Q)
    (ha : (a₀:ZMod Q)*d₀*((d₀:ZMod Q)*t-c) = 1) :
    waveFun f ∣[(k:ℤ)] U ((Q:ℤ)*c,d₀) (a₀/(Q:ℝ)) =
    (ξ.changeLevel h ((d₀:ZMod Q)*t-c) * (ξ.changeLevel h)⁻¹ d₀) • (waveFun f ∣[(k:ℤ)] S Q t) := by
  have hl : (Q:ℤ) ∣ a₀*d₀*(d₀*t-c) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha,sub_self]
  obtain ⟨j,hj⟩ := hl
  rw [via_integer hf (det_U _ _) (det_S t) _ (ratio hj)
    (dvd_mul_of_dvd_left (by exact_mod_cast h : (N:ℤ) ∣ (Q:ℤ)) (1-a₀*c*d₀)),
    ratio_char h ha]
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Translate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {G : SL(2,ℤ)} {c d₀ a₀ j₀ : ℤ}
def tw (χ : DirichletCharacter ℂ Q) (f : ℕ → ℂ) (n : ℕ) := χ n * f n
omit [NeZero Q] in
theorem slash_translate (k : ℕ) (f : ℕ → ℂ) (x : ℝ) (z : ℍ) :
    (waveFun f ∣[(k:ℤ)] upperRightHom x) z = waveFun f (x +ᵥ z) := by
  have ht : upperRightHom x • z = x +ᵥ z := by
    ext
    simp [σ,num,denom,coe_vadd,UpperHalfPlane.coe_smul,num,add_comm]
  rw [ModularForm.slash_apply,ht]
  simp [σ,denom,GeneralLinearGroup.val_det_apply]
lemma trans_sum (hf : Form N k ξ f) (a : ZMod Q) (z : ℍ) :
    HasSum (fun n : ℕ => stdAddChar ((n:ZMod Q)*a) * term f z n)
      ((waveFun f ∣[(k:ℤ)] upperRightHom (a.val/(Q:ℝ))) z) := by
  rw [slash_translate]
  refine (hf.summ _ ((a.val/(Q:ℝ)) +ᵥ z).im_pos).hasSum.congr_fun (fun n => ?_)
  have ht := ZMod.stdAddChar_coe (N:=Q) ((n:ℤ)*a.val)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
  rw [term,term,ht,coe_vadd,mul_left_comm,← Complex.exp_add]
  push_cast
  congr 2
  ring
lemma trans_coeff (hχ : χ.IsPrimitive) (x : ZMod Q) :
    coeffG χ * (∑ a, χ⁻¹ a * stdAddChar (x*a)) = χ x := by
  have h₁ := gauss_shift χ⁻¹ hχ.inv x
  have h₂ := gauss_inverse χ⁻¹ hχ.inv
  rw [inv_inv] at h₁ h₂
  rw [show (∑ a, χ⁻¹ a * stdAddChar (x*a)) = phaseSum (χ⁻¹ : DirichletCharacter ℂ Q) x from
    sum_congr rfl (fun _ _ => mul_comm _ _),h₁,mul_comm, mul_assoc,h₂,mul_one]
theorem twist_sum (hf : Form N k ξ f) (hχ : χ.IsPrimitive) (z : ℍ) :
    waveFun (tw χ f) z = coeffG χ * ∑ a : ZMod Q, χ⁻¹ a *
      (waveFun f ∣[(k:ℤ)] upperRightHom (a.val/(Q:ℝ))) z := by
  have H := hasSum_sum (s:=univ) (f:=fun a : ZMod Q => fun n : ℕ =>
    χ⁻¹ a * (stdAddChar ((n:ZMod Q)*a) * term f z n)) (fun a _ =>
      (trans_sum hf a z).mul_left (χ⁻¹ a))
  refine HasSum.tsum_eq ((H.mul_left (coeffG χ)).congr_fun (fun n => ?_))
  symm
  change coeffG χ * ∑ a, χ⁻¹ a * (stdAddChar ((n:ZMod Q)*a) * term f z n) = term (tw χ f) z n
  simp_rw [← mul_assoc]
  rw [← sum_mul,← mul_assoc,trans_coeff hχ,term,term,tw,← mul_assoc]
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Reindex
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
theorem via_units (g : ZMod Q → ℂ) (hg : ∀ a, ¬IsUnit a → g a = 0) :
    (∑ a, g a) = ∑ u : (ZMod Q)ˣ, g u := by
  symm
  refine Fintype.sum_of_injective (fun u : (ZMod Q)ˣ => (u:ZMod Q))
    Units.val_injective _ _ ?_ fun _ => rfl
  intro a ha
  exact hg a (fun h => ha ⟨h.unit,rfl⟩)
theorem paired {d : ZMod Q} (hd : IsUnit d) (c : ZMod Q)
    (f g : ZMod Q → ℂ)
    (hf : ∀ a, ¬ IsUnit a → f a = 0)
    (hg : ∀ t, ¬ IsUnit (d*t-c) → g t = 0)
    (h : ∀ a t, a*d*(d*t-c) = 1 → f a = g t) :
    ∑ a, f a = ∑ t, g t := by
  let E := (hd.unit.mulLeft.trans (Equiv.addRight (-c))).trans hd.unit.mulLeft
  have he (t : ZMod Q) : E t = d*(d*t-c) := by
    simp [E,sub_eq_add_neg]
  have hs (x : ZMod Q) (hx : ¬ IsUnit x) : g (E.symm x) = 0 := by
    apply hg
    intro hu
    have ha := hd.mul hu
    rw [← he,E.apply_symm_apply] at ha
    exact hx ha
  rw [← Equiv.sum_comp E.symm g,via_units f hf,via_units _ hs,
    ← Equiv.sum_comp (Equiv.inv (ZMod Q)ˣ) (fun u : (ZMod Q)ˣ => f u)]
  refine sum_congr rfl fun u _ => h _ _ ?_
  rw [mul_assoc,← he,E.apply_symm_apply]
  exact u.inv_mul
omit [NeZero Q] in
lemma eval_inv {v w : ZMod Q} (hv : v*w = 1) : χ⁻¹ v = χ w := by
  have hu := IsUnit.of_mul_eq_one _ hv
  calc
    χ⁻¹ v = χ⁻¹ v * (χ v * χ w) := by rw [← map_mul,hv,map_one,mul_one]
    _ = χ w := by rw [← mul_assoc,← MulChar.mul_apply,inv_mul_cancel,MulChar.one_apply hu,one_mul]
theorem kernel_via {d : ZMod Q} (hd : IsUnit d) (c : ZMod Q)
    (χ η : DirichletCharacter ℂ Q) (K F : ZMod Q → ℂ)
    (h : ∀ a t, a*d*(d*t-c) = 1 → F a = (η (d*t-c) * η⁻¹ d) * K t) :
    kernel χ η K c d = coeffG χ * ∑ a, χ⁻¹ a * F a := by
  rw [kernel,mul_assoc]
  congr 1
  rw [mul_sum]
  symm
  refine paired hd c _ _ (fun a ha => by rw [MulChar.map_nonunit _ ha,zero_mul])
    (fun t ht => by rw [MulChar.map_nonunit _ ht,zero_mul,mul_zero]) ?_
  intro a t ha
  rw [h a t ha,eval_inv (by rwa [mul_assoc] at ha : a*(d*(d*t-c))=1),map_mul,
    MulChar.mul_apply,MulChar.mul_apply]
  ring
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {G : SL(2,ℤ)} {c d₀ a₀ j₀ : ℤ}
open CongruenceSubgroup Conjectures.QuadraticPrimes.LpfBaselineMatrices
def pair (k : ℕ) (f : ℕ → ℂ) (χ : DirichletCharacter ℂ Q) (z : ℍ) :=
  petersson (k:ℤ) (waveFun f) (waveFun (tw χ f)) z
def K (k : ℕ) (f : ℕ → ℂ) (z : ℍ) (t : ZMod Q) :=
  petersson (k:ℤ) (waveFun f) (waveFun f ∣[(k:ℤ)] S Q (t.val:ℤ)) z
def valU (k : ℕ) (f : ℕ → ℂ) (r : Row) (z : ℍ) (x : ℝ) :=
  petersson (k:ℤ) (waveFun f) (waveFun f ∣[(k:ℤ)] U r x) z
omit [NeZero Q] in
lemma char_unit_of_dvd (hg : (Q:ℤ) ∣ G 1 0) : IsUnit (G 1 1:ZMod Q) := by
  have he := congrArg (fun x : ℤ => (x : ZMod Q)) (sl2_det_coordinates G)
  have h₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mpr hg
  apply IsUnit.of_mul_eq_one (G 0 0:ZMod Q)
  rw [mul_comm]
  simpa only [Int.cast_sub,Int.cast_mul,h₀,mul_zero,sub_zero,Int.cast_one] using he
omit [NeZero Q] in
theorem translated_pair (hf : Form N k ξ f) (hg : (N:ℤ) ∣ G 1 0) (x : ℝ) (z : ℍ) :
    petersson (k:ℤ) (waveFun f) (waveFun f ∣[(k:ℤ)] upperRightHom x) (G • z) =
    valU k f (bottom G) z x := by
  have hc := hf.slash_char G (Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hg))
  rw [ModularForm.SL_slash] at hc
  change waveFun f ∣[(k:ℤ)] mapGL ℝ G = _ at hc
  have hn := OGP.char_unit ξ (sl2_det_coordinates G) hg
  rw [← petersson_slash_SL,ModularForm.SL_slash,ModularForm.SL_slash]
  change petersson (k:ℤ) (waveFun f ∣[(k:ℤ)] mapGL ℝ G)
    ((waveFun f ∣[(k:ℤ)] upperRightHom x) ∣[(k:ℤ)] mapGL ℝ G) z = _
  rw [hc,← SlashAction.slash_mul,← conjugate_U,SlashAction.slash_mul,hc,
    ModularForm.smul_slash,σ,ite_eq_left (by rw [det_U];exact zero_lt_one)]
  simp only [valU,petersson,Pi.smul_apply,smul_eq_mul,show (ContinuousAlgEquiv.refl ℝ ℂ) (ξ (G 1 1)) = ξ (G 1 1) from rfl,map_mul]
  have hh : conj (ξ (G 1 1)) * ξ (G 1 1) = 1 := by
    rw [Complex.conj_mul',hn,Complex.ofReal_one,one_pow]
  linear_combination (conj (waveFun f z) * (waveFun f ∣[(k:ℤ)] U (bottom G) x) z *
    (z.im:ℂ)^(k:ℤ)) * hh
theorem pair_eq (hf : Form N k ξ f) (hχ : χ.IsPrimitive) (hg : (N:ℤ) ∣ G 1 0)
    (z : ℍ) : pair k f χ (G • z) =
      coeffG χ * ∑ a : ZMod Q, χ⁻¹ a * valU k f (bottom G) z (a.val/(Q:ℝ)) := by
  simp_rw [← translated_pair hf hg]
  rw [pair,petersson,twist_sum hf hχ]
  simp only [mul_sum,sum_mul,petersson]
  exact sum_congr rfl fun _ _ => by ring
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Primitive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {G : SL(2,ℤ)} {c d₀ a₀ j₀ : ℤ}
open CongruenceSubgroup Conjectures.QuadraticPrimes.LpfBaselineMatrices
def phi (k : ℕ) (f : ℕ → ℂ) (χ ν : DirichletCharacter ℂ Q) (z : ℍ) :=
  kernel χ ν (K k f z)
theorem primitive (hf : Form N k ξ f) (h : N ∣ Q) (hχ : χ.IsPrimitive)
    (hg : G 1 0 = (Q:ℤ)*c) (z : ℍ) :
    phi k f χ (ξ.changeLevel h) z c (G 1 1) = pair k f χ (G • z) := by
  have hd : (Q:ℤ) ∣ G 1 0 := ⟨c,hg⟩
  have hh : (N:ℤ) ∣ G 1 0 := dvd_trans (by exact_mod_cast h : (N:ℤ) ∣ (Q:ℤ)) hd
  rw [phi,pair_eq hf hχ hh]
  refine kernel_via (char_unit_of_dvd hd) _ _ _ _ _ ?_
  intro a t ha
  have he : ((a.val:ℤ):ZMod Q) * G 1 1 * ((G 1 1:ZMod Q)*(t.val:ℤ)-c) = 1 := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using ha
  have hw := cusp_ratio hf h he
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at hw
  simp only [valU,bottom,hg,hw,K,petersson,Pi.smul_apply,smul_eq_mul]
  ring
omit [NeZero Q] in
theorem coeff_hom (χ ν : DirichletCharacter ℂ Q) (x : ZMod Q) :
    (χ * ν⁻¹) x * (χ * ν) x = χ x ^ 2 := by
  rw [← MulChar.mul_apply,mul_mul_mul_comm,inv_mul_cancel,mul_one,MulChar.mul_apply,sq]
lemma hom (χ ν : DirichletCharacter ℂ Q) (K : ZMod Q → ℂ) (x c d : ZMod Q) :
    kernel χ ν K (x*c) (x*d) = χ x ^ 2 * kernel χ ν K c d := by
  rw [kernel,kernel,map_mul (χ * ν⁻¹),← coeff_hom χ ν]
  simp_rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_assoc x,← mul_sub,map_mul (χ * ν)]
  ring
def V (k : ℕ) (f : ℕ → ℂ) (χ ν : DirichletCharacter ℂ Q) (z : ℍ) (r : Row) :=
  if (Q:ℤ) ∣ r.1 then phi k f χ ν z (r.1 / (Q:ℤ)) r.2 else 0
theorem V_eq (k : ℕ) (f : ℕ → ℂ) (χ ν : DirichletCharacter ℂ Q)
    (z : ℍ) (c d : ℤ) :
    V k f χ ν z (Q*c,d) = phi k f χ ν z c d := by
  have hq : (Q:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  simp only [V,dvd_mul_right,ite_true,Int.mul_ediv_cancel_left _ hq]
theorem V_bottom (hf : Form N k ξ f) (h : N ∣ Q) (hχ : χ.IsPrimitive)
    (G : SL(2,ℤ)) (z : ℍ) :
    V k f χ (ξ.changeLevel h) z (bottom G) = Fold.mask (DM.label Q G) * pair k f χ (G • z) := by
  rw [bottom,Fold.mask_label]
  by_cases hg : (Q:ℤ) ∣ G 1 0
  · rw [ite_eq_left hg,one_mul]
    obtain ⟨c,hc⟩ := hg
    rw [hc,V_eq,primitive hf h hχ hc]
  · simp only [V,hg,ite_false,zero_mul]
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
lemma V_scale (k : ℕ) (f : ℕ → ℂ) (χ ν : DirichletCharacter ℂ Q)
    (z : ℍ) (x : ℤ) (r : Row) :
    V k f χ ν z (x • r) = χ x ^ 2 * V k f χ ν z r := by
  rcases r with ⟨c,d⟩
  have he : x • ((c,d):Row) = (x*c,x*d) := by simp
  rw [he]
  by_cases hc : (Q:ℤ) ∣ c
  · obtain ⟨a,rfl⟩ := hc
    rw [mul_left_comm x,V_eq,V_eq]
    simp only [phi,Int.cast_mul,hom]
  · have hz : V k f χ ν z (c,d) = 0 := by simp [V,hc]
    rw [hz,mul_zero]
    unfold V
    split
    next h =>
      change (Q:ℤ) ∣ x*c at h
      have hn : ¬ IsUnit (x:ZMod Q) := by
        intro hu
        apply hc
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
        rw [Int.cast_mul] at h
        exact hu.mul_left_cancel (h.trans (mul_zero _).symm)
      simp only [phi,kernel,Int.cast_mul x d,map_mul (χ * ν⁻¹),MulChar.map_nonunit _ hn,
        zero_mul,mul_zero]
    · rfl
lemma V_zero [Nontrivial (ZMod Q)] (k : ℕ) (f : ℕ → ℂ) (χ ν : DirichletCharacter ℂ Q)
    (z : ℍ) : V k f χ ν z 0 = 0 := by
  simpa [MulChar.map_nonunit χ (show ¬IsUnit (0:ZMod Q) by simp)] using
    V_scale k f χ ν z 0 (0:Row)
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure DeltaRankin
open DM (matrix)
lemma vec_eq (r : CosetIdx) (n : ℕ) (b : Bool) :
    vec (r,n,b) = signN n b • bottom (matrix r) := by
  have he : bottom (matrix r) = row r := rfl
  rw [he]
  ext <;> simp [vec,zsmul_eq_mul]
lemma V_vec (hf : Form N k ξ f) (h : N ∣ Q) (hχ : χ.IsPrimitive) (z : ℍ)
    (r : CosetIdx) (n : ℕ) (b : Bool) :
    V k f χ (ξ.changeLevel h) z (vec (r,n,b)) =
      (χ ((n+1:ℕ):ZMod Q))^2 * (Fold.mask (DM.label Q (matrix r)) * pair k f χ (matrix r • z)) := by
  rw [vec_eq,V_scale,V_bottom hf h hχ]
  have he : χ (signN n b) ^ 2 = χ ((n+1:ℕ):ZMod Q) ^ 2 := by
    rw [← map_pow,← map_pow]
    congr 1
    cases b <;> simp only [signN,Bool.false_eq_true,ite_true,ite_false,Int.cast_neg,neg_sq,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add,Nat.cast_one]
  rw [he]
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Poisson
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open ZMod Complex
open scoped UpperHalfPlane
variable [NeZero N]
abbrev Cells (Q : ℕ) := ZMod Q × ZMod Q
def rowMod (N : ℕ) (r : Row) : Cells N := (r.1,r.2)
def bracket (a b : Cells N) : ZMod N := a.1*b.2 - a.2*b.1
def hat (F : Cells N → ℂ) (x : Cells N) : ℂ :=
  ∑ a, ZMod.stdAddChar (bracket a x) * F a
def along (F : Cells N → ℂ) (m k : ZMod N) :=
  ∑ d, stdAddChar (-(k*d)) * F (m,d)
theorem along_hat (F : Cells N → ℂ) (m k : ZMod N) :
    along (hat F) k m = N * along F m k := by
  have h₀ (t : ZMod N) : ∑ i, stdAddChar (t*i) = if t = 0 then (N:ℂ) else 0 := by
    split_ifs with h
    · simp [h]
    exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)
  unfold along hat
  simp_rw [mul_sum]
  rw [sum_comm,Fintype.sum_prod_type]
  have h₁ (a d : ZMod N) :
      (∑ b, stdAddChar (-(m*b)) * (stdAddChar (bracket (a,d) (k,b)) * F (a,d))) =
        (if a=m then (N:ℂ) else 0) * (stdAddChar (-(k*d)) * F (a,d)) := by
    have h₂ := h₀ (a-m)
    simp only [sub_eq_zero] at h₂
    rw [← h₂,sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_assoc,← mul_assoc,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    congr 2
    unfold bracket
    dsimp only
    ring
  simp only [h₁,ite_mul,zero_mul]
  rw [sum_eq_single m]
  · simp
  · intro b _ hb
    simp [hb]
  simp
theorem shifted_poisson {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∑' j : ℤ, Complex.exp (-π * (a:ℂ) * (j+(x:ℂ))^2)) =
      1 / (Real.sqrt a:ℂ) * ∑' j : ℤ,
        Complex.exp (-π / (a:ℂ) * (j:ℂ)^2 - 2 * π * I * (x:ℂ) * j) := by
  let c := Complex.exp (-π * (a:ℂ) * (x:ℂ)^2)
  have h := Complex.tsum_exp_neg_quadratic (a:=(a:ℂ)) (by simpa using ha) ((a:ℂ)*x)
  rw [Real.sqrt_eq_rpow,ofReal_cpow ha.le]
  push_cast
  calc
    _ = c * ∑' n : ℤ, Complex.exp (-π * (a:ℂ) * n^2 + 2*π*((a:ℂ)*x)*n) := by
      rw [← (Equiv.neg ℤ).tsum_eq (fun j : ℤ => Complex.exp (-π * (a:ℂ) * (j+(x:ℂ))^2)),
        ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [Equiv.neg_apply,Int.cast_neg]
      unfold c
      rw [← Complex.exp_add]
      congr 1
      ring
    _ = _ := by
      rw [h,mul_left_comm,← tsum_mul_left]
      congr 1
      refine tsum_congr fun n => ?_
      unfold c
      rw [← Complex.exp_add]
      congr 1
      have ha' : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
def divRem (N : ℕ) [NeZero N] : ZMod N × ℤ ≃ ℤ where
  toFun z := z.1.val + (N:ℤ)*z.2
  invFun n := ((n:ZMod N),n/(N:ℤ))
  right_inv n := by simpa only [ZMod.val_intCast] using Int.emod_add_mul_ediv n (N:ℤ)
  left_inv := by
    rintro ⟨d,k⟩
    have hn : (N:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hd : (d.val:ℤ) / (N:ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast d.val_lt)
    simpa [Int.add_mul_ediv_left _ _ hn,ZMod.natCast_self] using hd
theorem row_residues (N : ℕ) [NeZero N] {g : ℤ → ℂ} (hg : Summable g) :
    ∑' k : ℤ, g k = ∑ d : ZMod N, ∑' j : ℤ, g (d.val + (N:ℤ)*j) := by
  have hs := (divRem N).summable_iff.mpr hg
  rw [← (divRem N).tsum_eq g]
  exact hs.tsum_prod.trans (tsum_fintype _)
def shiftZ (z : ℍ) (N : ℕ) [NeZero N] : ℍ :=
  ⟨⟨-z.re/N,z.im/N⟩,div_pos z.im_pos (by exact_mod_cast NeZero.pos N)⟩
def wave (z : ℍ) (u : ℝ) (N : ℕ) (m k : ℤ) :=
  DeltaRankin.phase (-z.re/N) (z.im/N) u m k
theorem wave_sum (z : ℍ) {u : ℝ} (hu : 0 < u) (N : ℕ) [NeZero N] :
    Summable (Function.uncurry (wave z u N)) :=
  DeltaRankin.phsum (shiftZ z N) hu
theorem wave_swap (z : ℍ) (u : ℝ) (N : ℕ) (m k : ℤ) :
    wave z u N m k = wave z u⁻¹ N k m := by
  unfold wave DeltaRankin.phase
  rw [div_inv_eq_mul,inv_mul_eq_div]
  ring_nf
def rowScale (z : ℍ) (u : ℝ) (N : ℕ) := u/(z.im/N)
def rowCenter (z : ℍ) (N : ℕ) (m d : ℤ) := ((m:ℝ)*z.re+d)/N
def rowConstant (z : ℍ) (u : ℝ) (N : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (-π * (u:ℂ) * z.im / N * (m:ℂ)^2)
set_option maxHeartbeats 600000 in
theorem row_gaussian (z : ℍ) (u : ℝ) (N : ℕ) [NeZero N] (m d j : ℤ) :
    (DeltaRankin.gauss z (u/N) (m,d+(N:ℤ)*j):ℂ) =
      rowConstant z u N m *
      Complex.exp (-π * (rowScale z u N:ℂ) * (j+(rowCenter z N m d:ℂ))^2) := by
  rw [rowConstant,← Complex.exp_add,DeltaRankin.gauss,DeltaRankin.Q,
    ← Complex.normSq_eq_norm_sq,normSq_apply,Complex.ofReal_exp]
  unfold rowScale rowCenter
  simp only [add_re, mul_re, intCast_re, intCast_im, add_im, mul_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im]
  push_cast
  congr 1
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hy : (z.im:ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
  field_simp
  ring
set_option maxHeartbeats 600000 in
theorem row_wave (z : ℍ) {u : ℝ} (hu : 0 < u) (N : ℕ) [NeZero N] (m d k : ℤ) :
    rowConstant z u N m *
      Complex.exp (-π / (rowScale z u N:ℂ) * (k:ℂ)^2 -
        2 * π * I * (rowCenter z N m d:ℂ) * k) =
      ZMod.stdAddChar (-((k:ZMod N)*(d:ZMod N))) * wave z u N m k := by
  rw [← Int.cast_mul,← Int.cast_neg,ZMod.stdAddChar_coe]
  unfold rowConstant rowScale rowCenter wave DeltaRankin.phase
  rw [← Complex.exp_add,← Complex.exp_add]
  push_cast
  congr 1
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hy : (z.im:ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
  have hu' : (u:ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  field_simp
  ring
set_option maxHeartbeats 650000 in
theorem row_poisson (z : ℍ) {u : ℝ} (hu : 0 < u) (N : ℕ) [NeZero N] (m d : ℤ) :
    ∑' j : ℤ, (DeltaRankin.gauss z (u/N) (m,d+(N:ℤ)*j):ℂ) =
      1 / (Real.sqrt (rowScale z u N):ℂ) * ∑' k : ℤ,
        ZMod.stdAddChar (-((k:ZMod N)*(d:ZMod N))) * wave z u N m k := by
  have hn : 0 < N := NeZero.pos N
  have ha : 0 < rowScale z u N := by unfold rowScale; positivity
  simp_rw [row_gaussian]
  rw [tsum_mul_left,shifted_poisson ha,mul_left_comm,← tsum_mul_left]
  exact congrArg (_ * ·) (tsum_congr fun k => row_wave z hu N m d k)
theorem bounded_multiplier {ι α : Type*} [Fintype α] {g : ι → ℂ} (hg : Summable g)
    (h : ι → α) (F : α → ℂ) : Summable (fun r => F (h r) * g r) := by
  refine Summable.of_norm_bounded (hg.norm.mul_left (∑ x, ‖F x‖)) ?_
  intro r
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (single_le_sum (f:=fun x => ‖F x‖)
    (fun _ _ => norm_nonneg _) (mem_univ _)) (norm_nonneg _)
def cellGauss (F : Cells N → ℂ) (z : ℍ) (u : ℝ) (r : Row) :=
  F (rowMod N r) * (DeltaRankin.gauss z (u/N) r:ℂ)
def cellWave (F : Cells N → ℂ) (z : ℍ) (u : ℝ) (m k : ℤ) :=
  along F m k * wave z u N m k
theorem cellGauss_sum (F : Cells N → ℂ) (z : ℍ) {u : ℝ} (hu : 0 < u) :
    Summable (cellGauss F z u) := by
  have hn : 0 < N := NeZero.pos N
  exact bounded_multiplier (Complex.summable_ofReal.mpr (DeltaRankin.gsum z
    (div_pos hu (by exact_mod_cast hn : (0:ℝ) < N)))) (rowMod N) F
theorem cellWave_sum (F : Cells N → ℂ) (z : ℍ) {u : ℝ} (hu : 0 < u) :
    Summable (Function.uncurry (cellWave F z u)) :=
  bounded_multiplier (wave_sum z hu N) (rowMod N) (Function.uncurry (along F))
theorem sum_progression (F : Cells N → ℂ) (z : ℍ) {u : ℝ} (hu : 0 < u)
    (m : ℤ) (d : ZMod N) :
    (∑' j : ℤ, cellGauss F z u (m,d.val+(N:ℤ)*j)) =
      1 / (Real.sqrt (rowScale z u N):ℂ) * ∑' k : ℤ,
        ZMod.stdAddChar (-((k:ZMod N)*d)) * F (m,d) * wave z u N m k := by
  have he (j : ℤ) : rowMod N (m,d.val+(N:ℤ)*j) = ((m:ZMod N),d) := by
    simp [rowMod,ZMod.natCast_self]
  simp_rw [cellGauss,he]
  rw [tsum_mul_left,row_poisson z hu,mul_left_comm,← tsum_mul_left]
  refine congrArg (_ * ·) (tsum_congr fun k => ?_)
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  ring
theorem sum_row (F : Cells N → ℂ) (z : ℍ) {u : ℝ} (hu : 0 < u) (m : ℤ) :
    (∑' j : ℤ, cellGauss F z u (m,j)) =
      1 / (Real.sqrt (rowScale z u N):ℂ) * ∑' k : ℤ, cellWave F z u m k := by
  have hs (d : ZMod N) :
      Summable fun k : ℤ =>
        ZMod.stdAddChar (-((k:ZMod N)*d)) * F (m,d) * wave z u N m k := by
    apply Summable.of_norm_bounded (((wave_sum z hu N).prod_factor m).norm.mul_left ‖F (m,d)‖)
    intro k
    simp [AddChar.norm_apply]
  rw [row_residues N ((cellGauss_sum F z hu).prod_factor m)]
  simp_rw [sum_progression F z hu]
  rw [← mul_sum,← Summable.tsum_finsetSum (fun d _ => hs d)]
  refine congrArg (_ * ·) (tsum_congr fun k => ?_)
  rw [cellWave,along,sum_mul]
theorem sum_gaussian (F : Cells N → ℂ) (z : ℍ) {u : ℝ} (hu : 0 < u) :
    (∑' r : Row, cellGauss F z u r) =
      1 / (Real.sqrt (rowScale z u N):ℂ) * ∑' m : ℤ, ∑' k : ℤ, cellWave F z u m k := by
  rw [(cellGauss_sum F z hu).tsum_prod,← tsum_mul_left]
  exact tsum_congr fun m => sum_row F z hu m
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Theta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
def compress (Q : ℕ) (r : Row) : Row := (Q*r.1,r.2)
lemma compress_inj : Function.Injective (compress Q) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  simp only [compress,Prod.mk.injEq] at he
  exact Prod.ext (mul_left_cancel₀ (by exact_mod_cast NeZero.ne Q : (Q:ℤ) ≠ 0) he.1) he.2
def dil (Q : ℕ) [NeZero Q] (z : ℍ) : ℍ :=
  ⟨(Q:ℂ)*z,by simpa using mul_pos (by exact_mod_cast NeZero.pos Q : (0:ℝ) < Q) z.im_pos⟩
theorem scaled_gauss (z : ℍ) (v : ℝ) (r : Row) :
    DeltaRankin.gauss z (v/((Q*Q:ℕ):ℝ)) (compress Q r) =
      DeltaRankin.gauss (dil Q z) (v/Q) r := by
  have hq : (Q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hz := z.im_pos
  have hi : (dil Q z).im = Q*z.im := by simp [dil]
  rw [DeltaRankin.gauss,DeltaRankin.gauss,DeltaRankin.Q,DeltaRankin.Q,hi]
  simp only [compress,dil,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,UpperHalfPlane.coe_mk,
    mul_assoc,mul_left_comm (Q:ℂ)]
  congr 1
  field_simp
def pkt (k : ℕ) (f : ℕ → ℂ) (χ ν : DirichletCharacter ℂ Q) (z : ℍ) :=
  Function.uncurry (phi k f χ ν z)
def theta (k : ℕ) (f : ℕ → ℂ) (χ ν : DirichletCharacter ℂ Q) (z : ℍ) (v : ℝ) :=
  ∑' r : Row, V k f χ ν z r * (DeltaRankin.gauss z (v/((Q*Q:ℕ):ℝ)) r:ℂ)
theorem theta_compress (k : ℕ) (f : ℕ → ℂ) (χ ν : DirichletCharacter ℂ Q) (z : ℍ) (v : ℝ) :
    theta k f χ ν z v = ∑' r, cellGauss (pkt k f χ ν z) (dil Q z) v r := by
  have he : Function.support (fun r => V k f χ ν z r *
      (DeltaRankin.gauss z (v/((Q*Q:ℕ):ℝ)) r:ℂ)) ⊆ Set.range (compress Q) := by
    rintro ⟨c,d⟩ h
    by_cases hc : (Q:ℤ) ∣ c
    · obtain ⟨a,rfl⟩ := hc
      exact ⟨(a,d),rfl⟩
    exact (h (by simp [V,hc])).elim
  rw [theta,← compress_inj.tsum_eq he]
  refine tsum_congr fun r => ?_
  rw [scaled_gauss,compress,V_eq]
  rfl
def root (χ ν : DirichletCharacter ℂ Q) := factor χ ν / Q
theorem root_norm (hχ : χ.IsPrimitive) (ν : DirichletCharacter ℂ Q) :
    ‖root χ ν‖ = 1 := by
  have hq := NeZero.pos Q
  have hu : ‖ν (-1)‖ = 1 := ν.unit_norm_eq_one (isUnit_one.neg).unit
  rw [root,factor,norm_div,norm_div,norm_mul,norm_pow,norm_gauss χ hχ,hu,one_mul,
    show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg Q),Complex.norm_natCast]
  field_simp
theorem root_pair (hχ : χ.IsPrimitive) (ν : DirichletCharacter ℂ Q) :
    root χ ν * root χ⁻¹ ν = 1 := by
  have hq : (Q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  unfold root factor
  rw [div_mul_div_comm,div_mul_div_comm,mul_mul_mul_comm,← sq,square_neg,one_mul,← mul_pow,
    gauss_product χ hχ,mul_pow,show 4=2*2 by decide,pow_mul,square_neg,one_pow,one_mul]
  field_simp
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Reflect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
theorem partial_reflection (h : N ∣ Q) (h₂ : N^2 ∣ Q) (hχ : χ.IsPrimitive)
    (ξ : DirichletCharacter ℂ N) (k : ℕ) (f : ℕ → ℂ) (z : ℍ) (m l : ZMod Q) :
    along (pkt k f χ (ξ.changeLevel h) z) m l =
    root χ (ξ.changeLevel h) * along (pkt k f χ⁻¹ (ξ.changeLevel h) z) l m := by
  rw [root,div_mul_eq_mul_div,eq_div_iff (by exact_mod_cast NeZero.ne Q),mul_comm,← along_hat]
  rw [along,along,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [hat,Fintype.sum_prod_type]
  change stdAddChar (-(m*b)) * dft (kernel χ (ξ.changeLevel h) (K k f z)) l b = _
  rw [scalar h h₂ hχ,mul_left_comm]
  rfl
theorem wave_exchange (h : N ∣ Q) (h₂ : N^2 ∣ Q) (hχ : χ.IsPrimitive)
    (ξ : DirichletCharacter ℂ N) (k : ℕ) (f : ℕ → ℂ) (z w : ℍ) (hv : 0 < v) :
    (∑' m : ℤ, ∑' l : ℤ, cellWave (pkt k f χ (ξ.changeLevel h) z) w v⁻¹ m l) =
    root χ (ξ.changeLevel h) * ∑' l : ℤ, ∑' m : ℤ,
      cellWave (pkt k f χ⁻¹ (ξ.changeLevel h) z) w v l m := by
  rw [← (cellWave_sum (pkt k f χ⁻¹ (ξ.changeLevel h) z) w hv).tsum_comm,← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [cellWave,partial_reflection h h₂ hχ,wave_swap,inv_inv,cellWave,mul_assoc]
theorem theta_inv (h : N ∣ Q) (h₂ : N^2 ∣ Q) (hχ : χ.IsPrimitive)
    (ξ : DirichletCharacter ℂ N) (k : ℕ) (f : ℕ → ℂ) (z : ℍ) (hv : 0 < v) :
    theta k f χ (ξ.changeLevel h) z v⁻¹ =
      (v:ℂ) * (root χ (ξ.changeLevel h) * theta k f χ⁻¹ (ξ.changeLevel h) z v) := by
  rw [theta_compress,theta_compress,sum_gaussian _ _ (inv_pos.mpr hv),sum_gaussian _ _ hv,
    wave_exchange h h₂ hχ _ _ _ _ _ hv,rowScale,rowScale,DeltaRankin.rootinv _ v hv]
  ring
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Grid
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open UpperHalfPlane hiding I
variable {G : SL}
def move (G : SL) (r : Row) := (r.1*G 0 0+r.2*G 1 0,r.1*G 0 1+r.2*G 1 1)
theorem move_mul (G H : SL) (r : Row) : move H (move G r) = move (G*H) r := by
  simp [move,Matrix.mul_apply,Fin.sum_univ_two]
  constructor <;> ring
def moveEquiv (G : SL) : Row ≃ Row where
  toFun := move G
  invFun := move G⁻¹
  left_inv r := by rw [move_mul,mul_inv_cancel];simp [move]
  right_inv r := by rw [move_mul,inv_mul_cancel];simp [move]
lemma denom_ne (G : SL) (z : ℍ) : (G 1 0:ℂ)*z+G 1 1 ≠ 0 := by
  exact denom_ne_zero G z
theorem Q_move (G : SL) (z : ℍ) (r : Row) :
    DeltaRankin.Q (G • z) r = DeltaRankin.Q z (moveEquiv G r) := by
  have he : (r.1:ℂ)*(G • z : ℍ)+r.2 =
      ((↑(move G r).1:ℂ)*z+(move G r).2) / ((G 1 0:ℂ)*z+G 1 1) := by
    rw [Fold.action]
    have hd := denom_ne G z
    unfold move
    push_cast
    rw [eq_div_iff hd,add_mul,mul_assoc,div_mul_cancel₀ _ hd]
    ring
  rw [DeltaRankin.Q,DeltaRankin.Q,he,ModularGroup.im_smul_eq_div_normSq,
    ModularGroup.denom_apply,Complex.normSq_eq_norm_sq,norm_div,div_pow]
  have hn := norm_ne_zero_iff.mpr (denom_ne G z)
  change _ = ‖(↑(move G r).1:ℂ)*z+(move G r).2‖ ^ 2 / z.im
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hn)]
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Magnitudes
section
namespace GLPrime.BaseRankinMagnitudes
alias one_zpowBase := one_zpow
end GLPrime.BaseRankinMagnitudes
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open UpperHalfPlane hiding I
variable {G : SL}
open GLPrime.Registry Asymptotics
open Fold (mag mag_nn exp_slash)
omit [NeZero Q] in
theorem mag_decay (hf : Form N k ξ f) (G : SL) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ z : ℍ, mag k f (G • z) ≤ C * Real.exp (-a*z.im) := by
  have hN : (0:ℝ) < N := by exact_mod_cast hf.level
  have hb' : 0 < 2 * π / N := by positivity
  obtain ⟨a,ha,hab⟩ := exists_between hb'
  have hm : (fun z : ℍ => mag k f (G • z)) =O[atImInfty] fun z => Real.exp (-a*z.im) := by
    have he : (fun z : ℍ => mag k f (G • z)) =
        fun z : ℍ => ‖(waveFun f ∣[(k:ℤ)] G) z‖ * z.im ^ ((k:ℝ)/2) := by
      funext z
      rw [weight_slash]
      rfl
    rw [he]
    refine ((exp_slash hf G).norm_left.mul (isBigO_refl (fun z : ℍ => z.im^((k:ℝ)/2)) _)).trans ?_
    simpa only [Function.comp_def,neg_div,neg_mul,div_mul_eq_mul_div] using!
      ((isLittleO_exp_mul_rpow_of_lt ((k:ℝ)/2) (neg_lt_neg hab)).isBigO.comp_tendsto
        (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop))
  obtain ⟨D,hD,h⟩ := hm.exists_pos
  rw [isBigOWith_iff,atImInfty,eventually_comap,eventually_atTop] at h
  obtain ⟨T,hT⟩ := h
  obtain ⟨B,_,hb⟩ := hf.bound
  refine ⟨a,max D (B / Real.exp (-a*T)),ha,lt_max_of_lt_left hD,fun z => ?_⟩
  rcases le_total T z.im with ht|ht
  · have hh := hT _ ht z rfl
    rw [Real.norm_of_nonneg (mag_nn _ _ _),Real.norm_of_nonneg (by positivity)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine (hb _ (G • z).im_pos).trans ?_
    have he : B ≤ max D (B / Real.exp (-a*T)) * Real.exp (-a*T) :=
      (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
    exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht (by linarith))) (le_max_of_le_left hD.le))
theorem K_norm (k : ℕ) (f : ℕ → ℂ) (z : ℍ) (t : ZMod Q) :
    ‖K k f z t‖ = mag k f z * mag k f (S Q t.val • z) := by
  let g := waveFun f ∣[(k:ℤ)] S Q t.val
  have h := congrArg norm (petersson_slash k (waveFun f) (waveFun f) (S Q t.val) z)
  rw [det_S,abs_one,ofReal_one,GLPrime.BaseRankinMagnitudes.one_zpowBase,one_mul,norm_σ,← weight_sq,← weight_sq] at h
  have he : ‖g z‖ * z.im ^ ((k:ℝ)/2) = mag k f (S Q t.val • z) :=
    (sq_eq_sq₀ (by positivity) (mag_nn _ _ _)).mp h
  rw [← he]
  change ‖petersson k (waveFun f) g z‖ =
    (‖waveFun f z‖ * z.im^((k:ℝ)/2)) * _
  rw [mul_mul_mul_comm,← sq,← Real.rpow_mul_natCast z.im_pos.le,Nat.cast_ofNat,
    div_mul_cancel₀ _ two_ne_zero,Real.rpow_natCast]
  simp [petersson,abs_of_pos z.im_pos]
theorem K_cont (hf : Form N k ξ f) (t : ZMod Q) :
    Continuous (fun z => K k f z t) :=
  petersson_continuous _ hf.wave.cont
    (ModularFormClass.holo (CuspForm.translate hf.cusp (S Q t.val))).continuous
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Decay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open UpperHalfPlane hiding I
variable {G : SL}
theorem V_cont (hf : Form N k ξ f) (χ ν : DirichletCharacter ℂ Q) (r : Row) :
    Continuous (fun z => V k f χ ν z r) := by
  unfold V
  split
  · exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (K_cont hf _))
  · exact continuous_const
theorem phi_bound (χ ν : DirichletCharacter ℂ Q) (k : ℕ) (f : ℕ → ℂ) (z : ℍ)
    (c d : ZMod Q) (h : ∀ t : ZMod Q, ‖K k f z t‖ ≤ a) :
    ‖phi k f χ ν z c d‖ ≤ ‖coeffG χ‖ * (Q*a) := by
  rw [phi,kernel,norm_mul,norm_mul]
  apply mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) ((χ * ν⁻¹).norm_le_one _)) _
    (norm_nonneg _) (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  rw [show (Q:ℝ)*a = ∑ _t : ZMod Q, a by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]]
  exact sum_le_sum fun t _ => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((χ * ν).norm_le_one _)).trans (h t)
theorem V_decay (hf : Form N k ξ f) (χ ν : DirichletCharacter ℂ Q) (G : SL) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ r z, ‖V k f χ ν (G • z) r‖ ≤ C * Real.exp (-a*z.im) := by
  obtain ⟨a,D,ha,hD,hd⟩ := mag_decay hf G
  obtain ⟨B,hB,hb⟩ := hf.bound
  refine ⟨a,‖coeffG χ‖ * (Q * (D*B)) + 1,ha,by positivity,fun r z => ?_⟩
  have hp (t : ZMod Q) : ‖K k f (G • z) t‖ ≤ D * B * Real.exp (-a*z.im) := by
    rw [K_norm,mul_right_comm]
    exact mul_le_mul (hd z) (hb _ (S Q t.val • G • z).im_pos) (Fold.mag_nn _ _ _) (by positivity)
  unfold V
  split
  · refine (phi_bound χ ν _ _ _ _ _ hp).trans ?_
    rw [← mul_assoc (Q:ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  · rw [norm_zero]
    positivity
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Lattice
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
def qinv (z : ℍ) (s : ℂ) (r : Row) : ℂ := if r = 0 then 0 else 1 / (DeltaRankin.Q z r:ℂ)^s
theorem qinv_sum (z : ℍ) {s : ℂ} (hs : 1 < s.re) : Summable (qinv z s) := by
  refine Summable.of_norm_bounded_eventually (DeltaRankin.qsum z hs) ?_
  filter_upwards [eventually_cofinite_ne (0:Row)] with r hr
  rw [qinv,ite_eq_right hr,norm_div,norm_one,norm_cpow_eq_rpow_re_of_pos (DeltaRankin.qpos z hr)]
theorem qinv_vec (z : ℍ) (s : ℂ) (r : CosetIdx) (n : ℕ) (b : Bool) :
    qinv z s (DeltaRankin.vec (r,n,b)) =
      ((r.out⁻¹ • z).im:ℂ)^s * (1 / ((n:ℂ)+1)^(2*s)) := by
  have hn : DeltaRankin.vec (r,n,b) ≠ 0 := by
    intro h
    have h' := DeltaRankin.vg r n b
    simp [h] at h'
  rw [qinv,ite_eq_right hn,DeltaRankin.epow]
def L2 (s : ℂ) := DirichletCharacter.LFunction (α^2) (2*s)
theorem L2_series {s : ℂ} (hs : 1 < s.re) :
    L2 α s = ∑' n : ℕ, α (n+1:ℕ)^2 / ((n:ℂ)+1)^(2*s) := by
  have h : 1 < (2*s).re := by simp; linarith
  have hh : Summable (LSeries.term (fun n : ℕ => (α^2) n) (2*s)) :=
    (α^2).LSeriesSummable_of_one_lt_re h
  rw [L2,DirichletCharacter.LFunction_eq_LSeries _ h,LSeries,hh.tsum_eq_zero_add,
    LSeries.term_zero,zero_add]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n),MulChar.pow_apply' _ two_ne_zero,
    Nat.cast_succ (R := ℂ)]
theorem V_sum (hg : Form N l ξ g) (z : ℍ) {w : Row → ℂ} (hw : Summable w) :
    Summable fun r => V l g α δ z r * w r := by
  obtain ⟨a,C,_,_,h⟩ := V_decay hg α δ 1
  simp only [one_smul] at h
  refine Summable.of_norm_bounded (hw.norm.mul_left (C * Real.exp (-a*z.im))) fun r => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)
def W (s : ℂ) (z : ℍ) := (z.im:ℂ)^s * pair l g α z
theorem lattice_eq (hg : Form N l ξ g) (h : N ∣ Q) (hα : α.IsPrimitive)
    (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    (∑' r, V l g α (ξ.changeLevel h) z r * qinv z s r) =
    (2*L2 α s) * Fold.restricted Q (W α l g s) z := by
  let F := fun r : Row => V l g α (ξ.changeLevel h) z r * qinv z s r
  have hsupp : Function.support F ⊆ Set.range DeltaRankin.vec := by
    intro r hr
    exact DeltaRankin.vsurj r (by intro e; simp [Function.mem_support,F,qinv,e] at hr)
  have hh : Summable (F ∘ DeltaRankin.vec) :=
    (V_sum α _ l g hg z (qinv_sum z hs)).comp_injective DeltaRankin.vinj
  change (∑' r, F r) = _
  rw [← DeltaRankin.vinj.tsum_eq hsupp,← Function.comp_def,hh.tsum_prod,Fold.restricted,
    ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  rw [(hh.prod_factor r).tsum_prod,L2_series α hs,← tsum_mul_left,← tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype,Fintype.sum_bool]
  simp only [Function.comp_apply,F,V_vec hg h hα,qinv_vec,Fold.sieve,Fold.values,W,DM.act]
  ring
end GLPrime.Eisen.Rankin
end
end
-- Rankin.StripDecay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open UpperHalfPlane hiding I
variable {G : SL}
open DRMeasure Conjectures.QuadraticPrimes.LpfBaselineMatrices
theorem strip_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {S : Set ℍ} (hm : MeasurableSet S) (hS : ∀ z ∈ S, |z.re| ≤ 1)
    {f : ℍ → E} (hf : Continuous f) {a C t : ℝ} (ha : 0 < a) (ht : 1 < t)
    (hb : ∀ z : ℍ, ‖f z‖ ≤ C * (z.im^t * Real.exp (-a*z.im))) :
    IntegrableOn f S := by
  let X := Set.Icc (-1:ℝ) 1
  have hx : IntegrableOn (fun _ : ℝ => C) X := integrableOn_const measure_Icc_lt_top.ne
  have hy : IntegrableOn (fun y : ℝ => y^(t-2:ℝ) * Real.exp (-a*y)) (Set.Ioi (0:ℝ)) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := t-2) (by linarith) one_pos ha
  have hxy := hx.integrable.mul_prod hy.integrable
  rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hxy
  rw [integrableOn_iff_euclid hm]
  have hs : upperHalfPlaneXY '' S ⊆ X ×ˢ Set.Ioi (0:ℝ) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨abs_le.mp (hS _ hz),z.im_pos⟩
  apply IntegrableOn.mono_set _ hs
  refine Integrable.mono' hxy (((measurable_snd.pow_const 2).inv.smul
    (hf.measurable.comp upper_half_plane_at_measurable)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioi)] with p hp
  have h : 0 < p.2 := hp.2
  simp only [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (p.2^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (hb _) (by positivity)).trans_eq ?_
  rw [upperHalfPlaneAt_im (p := p) h,show t-(2:ℝ) = t-((2:ℕ):ℝ) by norm_num,Real.rpow_sub_natCast h.ne']
  ring
theorem fd_estimate {a t : ℝ} (ha : 0 < a) (ht : 1 < t) :
    IntegrableOn (fun z : ℍ => z.im^t * Real.exp (-a*z.im)) ModularGroup.fdo := by
  rw [integrableOn_fdo_iff_fd]
  refine strip_estimate measurableSet_fd ?_ ?_ (C := 1) ha ht ?_
  · intro z hz
    have h := (show upperHalfPlaneXY z ∈ gapF by rw [← image_fd]; exact ⟨z,hz,rfl⟩).1
    exact h.trans (by norm_num)
  · exact (continuous_im.rpow_const (fun z => Or.inl z.im_ne_zero)).mul (by fun_prop)
  · intro z
    rw [one_mul,Real.norm_of_nonneg (by positivity)]
end GLPrime.Eisen.Rankin
end
end
-- Fold.Height
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open UpperHalfPlane
def tower (h : ℝ) := 1 + h + h⁻¹
lemma tower_one (hh : 0 < h) : 1 ≤ tower h := by
  unfold tower; exact le_trans (le_add_of_nonneg_right hh.le)
    (le_add_of_nonneg_right (by positivity))
lemma tower_pos (hh : 0 < h) : 0 < tower h := zero_lt_one.trans_le (tower_one hh)
lemma norm_bound (hz : τ ∈ ModularGroup.fdo) : ‖(τ:ℂ)‖ ≤ 2 * τ.im := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [coe_re,coe_im,abs_of_pos τ.im_pos,two_mul]
  exact add_le_add_left (hz.2.le.trans (DM.min_height hz)) _
def scale (G : SL) := 2 * (‖(G 1 0:ℂ)‖ + ‖(G 1 1:ℂ)‖)
lemma lower (G : SL) (hz : τ ∈ ModularGroup.fdo) : 1/2 ≤ ‖denom G τ‖ := by
  rw [ModularGroup.denom_apply]
  by_cases hc : G 1 0 = 0
  · have hd : G 1 1 ≠ 0 := by
      intro he
      have hh := sl2_det_coordinates G
      simp [he,hc] at hh
    rw [hc,Int.cast_zero,zero_mul,zero_add,norm_intCast]
    exact (by norm_num : (1:ℝ)/2 ≤ 1).trans (by exact_mod_cast Int.one_le_abs hd)
  have hh : (1:ℝ) ≤ |(G 1 0:ℝ)| := by exact_mod_cast Int.one_le_abs hc
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only [Complex.add_im,Complex.intCast_im,Complex.mul_im,Complex.intCast_re,zero_mul,coe_im,add_zero,
    abs_mul,abs_of_pos τ.im_pos]
  exact (DM.min_height hz).trans (le_mul_of_one_le_left τ.im_pos.le hh)
lemma upper (G : SL) (hz : τ ∈ ModularGroup.fdo) : ‖denom G τ‖ ≤ scale G * τ.im := by
  rw [ModularGroup.denom_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,scale]
  have he := mul_le_mul_of_nonneg_left (norm_bound hz) (norm_nonneg (G 1 0:ℂ))
  have hd := mul_le_mul_of_nonneg_left (DM.min_height hz) (norm_nonneg (G 1 1:ℂ))
  linarith
lemma tower_bound (G : SL) (hz : τ ∈ ModularGroup.fdo) :
    tower (G • τ).im ≤ (6 + scale G ^ 2) * τ.im := by
  have hd : (1:ℝ)/4 ≤ ‖denom G τ‖^2 := by nlinarith [lower G hz]
  have ht := pow_le_pow_left₀ (norm_nonneg _) (upper G hz) 2
  have hp := τ.im_pos
  have hu : τ.im / ‖denom G τ‖^2 ≤ 4 * τ.im := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hl : ‖denom G τ‖^2 / τ.im ≤ scale G^2 * τ.im := by
    rw [div_le_iff₀ hp]
    nlinarith
  rw [tower,ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,inv_div]
  linarith [DM.min_height hz]
lemma control (hf : OGP.Form N k ξ f) (G : SL) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ ModularGroup.fdo, mag k f (G • τ) * tower (G • τ).im ^ m ≤ C := by
  obtain ⟨B,hB,h⟩ := rapid hf G m
  refine ⟨B*(6+scale G^2)^m,by positivity,fun τ hz => ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (tower_pos (G • τ).im_pos).le (tower_bound G hz) m) (mag_nn _ _ _)).trans ?_
  rw [mul_pow,mul_comm ((6+_)^m),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h τ) (by positivity)
end GLPrime.Eisen.Fold
end
end
-- Fold.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
open DM (Label label lift)
variable {W : ℍ → ℂ}
variable {R : ℝ}
open Arch (kernel domain region)
def beta (j : ℕ) (s : ℂ) := (s.re+j+1)/2
lemma ell_re (k j : ℕ) (s : ℂ) : (ell k j s).re = ((k:ℝ)/2) + beta j s := by
  simp [ell,beta,div_ofNat_re];ring
lemma weight_norm (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) (s : ℂ) (τ : ℍ) :
    ‖weight f ψ k j s τ‖ = mag k f τ * τ.im ^ beta j s * ‖theta ψ j τ‖ := by
  rw [weight,pair,norm_mul,norm_mul,Complex.norm_conj,norm_cpow_eq_rpow_re_of_pos τ.im_pos,
    ell_re,Real.rpow_add τ.im_pos,mag]
  ring
lemma beta_bound (hj : j ≤ 1) (hs : s ∈ domain) (hh : 0 < h) :
    h ^ beta j s ≤ tower h ^ 3 := by
  have hy : (j:ℝ) ≤ 1 := by exact_mod_cast hj
  have hb : beta j s ≤ 3 := by unfold beta;linarith [hs.1.2]
  have hp : 0 ≤ beta j s := by unfold beta;have := hs.1.1;positivity
  rw [← Real.rpow_ofNat]
  refine (Real.rpow_le_rpow hh.le ?_ hp).trans
    (Real.rpow_le_rpow_of_exponent_le (tower_one hh) hb)
  unfold tower
  exact le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (by positivity))
lemma weight_bound (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k : ℕ) (hj : j ≤ 1)
    (hs : s ∈ domain) (τ : ℍ) :
    ‖weight f ψ k j s τ‖ ≤ (mag k f τ * tower τ.im ^ 5) * Unary.Ctheta := by
  rw [weight_norm]
  have hh : Unary.shape τ.im ≤ tower τ.im^2 := by
    unfold Unary.shape tower
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add_left (le_add_of_nonneg_right τ.im_pos.le) _) 2
  have ht := (Unary.theta_bound ψ hj τ.im_pos).trans
    (mul_le_mul_of_nonneg_right hh Unary.Ctheta_nn)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (beta_bound hj hs τ.im_pos) (mag_nn k f τ))
    ht (norm_nonneg _) (mul_nonneg (mag_nn _ _ _) (pow_nonneg (tower_pos τ.im_pos).le _))).trans_eq ?_
  ring
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ)
def twist (s : ℂ) := (χ^2).LFunction (2*s)
def bridge (τ : ℍ) (s : ℂ) := twist χ s + lead k j * kernel χ k j τ s
def cap (Q k j : ℕ) (a R : ℝ) := R + ‖lead k j‖ * (Arch.factor Q k j a R * 2)
lemma bound_bridge (ha : 0 < a) (hs : s ∈ region a R) (ht : ‖twist χ s‖ < R) (τ : ℍ) :
    ‖bridge χ k j τ s‖ ≤ cap (Q:=Q) k j a R * tower τ.im ^ 18 := by
  have hr := (norm_nonneg _).trans ht.le
  have hh : Arch.budget τ.im ≤ 2 * tower τ.im ^ 18 := by
    unfold Arch.budget tower
    gcongr
    exact le_add_of_nonneg_right τ.im_pos.le
  have hb := (Arch.bound_kernel χ k j ha hs τ).trans
    (mul_le_mul_of_nonneg_left hh (Arch.factor_nn Q k j ha hr))
  have he := le_mul_of_one_le_right hr (one_le_pow₀ (n:=18) (tower_one τ.im_pos))
  rw [bridge,cap,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (ht.le.trans he) ?_)
  rw [norm_mul,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
end GLPrime.Eisen.Fold
end
end
-- Fold.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
open DM (Label label lift)
variable {W : ℍ → ℂ}
variable {R : ℝ}
open Arch (kernel domain region)
open MeasureTheory
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
def patch (a R : ℝ) := {s : ℂ | s ∈ region a R ∧ ‖twist χ s‖ < R}
lemma twist_diff (hn : χ^2 ≠ 1) (s : ℂ) : DifferentiableAt ℂ (twist χ) s :=
  ((χ^2).differentiableAt_LFunction _ (Or.inr hn)).comp s
    (differentiableAt_id.const_mul (2:ℂ))
lemma patch_open (hn : χ^2 ≠ 1) (a R : ℝ) : IsOpen (patch χ a R) := by
  have h : Continuous (twist χ) := (show Differentiable ℂ (twist χ) from twist_diff χ hn).continuous
  exact (Arch.region_open a R).inter (isOpen_lt h.norm (continuous_const (y:=R)))
lemma patch_mem (hs : s ∈ domain) : ∃ a R : ℝ, 0 < a ∧ s ∈ patch χ a R := by
  obtain ⟨a,R,ha,h₀,h₁,h₂,h₃⟩ := Arch.region_mem hs
  refine ⟨a,R+‖twist χ s‖,ha,⟨h₀,h₁,?_,?_⟩,?_⟩ <;> linarith [norm_nonneg s,norm_nonneg (twist χ s)]
def part (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) (s : ℂ) (τ : ℍ) :=
  weight f ψ k j s τ * bridge χ k j τ s
lemma part_bound (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (G : SL) (ha : 0 < a) (hr : 0 ≤ R) :
    ∃ C : ℝ, ∀ τ ∈ ModularGroup.fdo, ∀ s ∈ patch χ a R, ‖part χ f ψ k j s (G • τ)‖ ≤ C := by
  obtain ⟨D,hD,hd⟩ := control hf G 23
  have hh := Arch.factor_nn Q k j ha hr
  have hc : 0 ≤ cap Q k j a R := by unfold cap;positivity
  refine ⟨D * Unary.Ctheta * cap Q k j a R,fun τ hτ s hs => ?_⟩
  rw [part,norm_mul]
  have h₁ := weight_bound f ψ k hj hs.1.1 (G • τ)
  have h₂ := bound_bridge χ k j ha hs.1 hs.2 (G • τ)
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hd τ hτ) Unary.Ctheta_nn) hc)
  exact le_of_eq (by ring)
lemma weight_cont (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (s : ℂ) : Continuous (weight f ψ k j s) := by
  have hh : Continuous (fun τ : ℍ => (τ.im:ℂ) ^ ell k j s) :=
    (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).cpow continuous_const (fun τ =>
      by left;simpa using τ.im_pos)
  have ht : Continuous (fun τ : ℍ => theta ψ j τ) :=
    continuous_iff_continuousAt.mpr fun τ =>
      (Unary.theta_cont ψ hj τ.im_pos).comp UpperHalfPlane.continuous_coe.continuousAt
  exact hh.mul (hf.wave.cont.mul ht.star)
lemma part_cont (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (hs : s ∈ domain) : Continuous (part χ f ψ k j s) :=
  (weight_cont hf ψ hj s).mul (continuous_const.add
    (continuous_const.mul (Arch.cont_kernel χ k j hs)))
lemma weight_diff (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) (τ : ℍ) (s : ℂ) :
    DifferentiableAt ℂ (fun w => weight f ψ k j w τ) s := by
  have ht : DifferentiableAt ℂ (ell k j) s := by unfold ell;fun_prop
  exact (ht.const_cpow (Or.inl (ofReal_ne_zero.mpr τ.im_pos.ne'))).mul_const _
lemma part_diff (hn : χ^2 ≠ 1) (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ)
    (τ : ℍ) (hs : s ∈ domain) : DifferentiableAt ℂ (fun w => part χ f ψ k j w τ) s :=
  (weight_diff f ψ k j τ s).mul ((twist_diff χ hn s).add
    ((Arch.holo_kernel χ k j hs τ).const_mul (lead k j)))
end GLPrime.Eisen.Fold
end
end
-- Fold.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
open DM (Label label lift)
variable {W : ℍ → ℂ}
variable {R : ℝ}
open Arch (kernel domain region)
open MeasureTheory
lemma local_holo {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℂ → X → ℂ} {U : Set ℂ} (ho : IsOpen U) (hs : s ∈ U)
    (hm : ∀ w ∈ U, AEStronglyMeasurable (F w) μ)
    (hd : ∀ x, DifferentiableOn ℂ (fun w => F w x) U)
    {B : X → ℝ} (hi : Integrable B μ) (hb : ∀ᵐ x ∂μ, ∀ w ∈ U, ‖F w x‖ ≤ B x) :
    DifferentiableAt ℂ (fun w => ∫ x, F w x ∂μ) s := by
  let K (w : ℂ) := if w ∈ U then F w else 0
  have he (w : ℂ) (hw : w ∈ U) : K w = F w := by simp [K,hw]
  have hk : DifferentiableAt ℂ (fun w => ∫ x, K w x ∂μ) s := by
    refine Arch.integral_holo ho hs ?_ (.of_forall fun x => ?_) hi ?_
    · intro w;unfold K
      split
      · exact hm _ ‹_›
      · exact aestronglyMeasurable_zero
    · exact (hd x).congr fun w hw => congrFun (he _ hw) _
    · filter_upwards [hb] with x hx
      intro w hw;rw [he w hw];exact hx w hw
  apply hk.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hs] with w hw
  rw [he w hw]
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
def tile (χ : DirichletCharacter ℂ Q) (f : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ M) (k j : ℕ) (G : SL) (s : ℂ) :=
  ∫ τ in ModularGroup.fdo, part χ f ψ k j s (G • τ)
lemma part_meas (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (G : SL) (hs : s ∈ domain) :
    Measurable (fun τ : ℍ => part χ f ψ k j s (G • τ)) :=
  (part_cont χ hf ψ hj hs).measurable.comp (continuous_const_smul (G : GL (Fin 2) ℝ)).measurable
lemma part_int (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (G : SL) (hs : s ∈ domain) :
    IntegrableOn (fun τ : ℍ => part χ f ψ k j s (G • τ)) ModularGroup.fdo := by
  obtain ⟨a,R,ha,h⟩ := patch_mem χ hs
  obtain ⟨C,hc⟩ := part_bound χ hf ψ hj G ha ((norm_nonneg _).trans h.2.le)
  refine (integrableOn_const (C:=C) DM.fdo_fin.ne).mono'
    (part_meas χ hf ψ hj G hs).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_fdo] with τ ht using hc τ ht s h
theorem tile_holo (hn : χ^2 ≠ 1) (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M)
    (hj : j ≤ 1) (G : SL) (hs : s ∈ domain) :
    DifferentiableAt ℂ (tile χ f ψ k j G) s := by
  obtain ⟨a,R,ha,h⟩ := patch_mem χ hs
  obtain ⟨C,hc⟩ := part_bound χ hf ψ hj G ha ((norm_nonneg _).trans h.2.le)
  unfold tile
  refine local_holo (patch_open χ hn a R) h
    (fun w hw => (part_meas χ hf ψ hj G hw.1.1).aestronglyMeasurable)
    (fun τ w hw => (part_diff χ hn f ψ k j (G • τ) hw.1.1).differentiableWithinAt)
    (integrableOn_const (C:=C) DM.fdo_fin.ne) ?_
  filter_upwards [ae_restrict_mem measurableSet_fdo] with τ ht using hc τ ht
def whole (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) (s : ℂ) :=
  (∑ g : Label Q, tile χ f ψ k j (lift g) s) / mult Q
theorem whole_holo (hn : χ^2 ≠ 1) (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M)
    (hj : j ≤ 1) (hs : s ∈ domain) :
    DifferentiableAt ℂ (whole χ f ψ k j) s := by
  unfold whole
  exact (DifferentiableAt.fun_sum (fun g _ => tile_holo χ hn hf ψ hj (lift g) hs)).div_const _
end GLPrime.Eisen.Fold
end
end
-- Fold.Match
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
open DM (Label label lift)
variable {W : ℍ → ℂ}
variable {R : ℝ}
open Arch (kernel domain region)
open MeasureTheory
open scoped ENNReal
lemma ae_sum (hc : Continuous W) (hp : Period W) (hi : IntegrableOn W unitHorocycleStrip) :
    ∀ᵐ τ ∂volume.restrict ModularGroup.fdo, Summable (values W τ) := by
  have hn : ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, ‖W (r.out⁻¹ • z)‖ₑ < ⊤ := by
    rw [lintegral_unfold_cosets (W:=fun z => ‖W z‖ₑ) hc.measurable.enorm
      (fun z => congrArg (fun x : ℂ => ‖x‖ₑ) (hp z))]
    exact hi.2
  have hm (r : CosetIdx) : Measurable (fun z : ℍ => ‖W (r.out⁻¹ • z)‖ₑ) :=
    (hc.measurable.comp (measurable_const_smul r.out⁻¹)).enorm
  filter_upwards [ae_lt_top (Measurable.tsum hm) hn.ne] with τ ht
  have h : Summable (fun r : CosetIdx => W (r.out⁻¹ • τ)) :=
    (tsum_eNorm_ne_top_iff_summable_norm.mp ht.ne).of_norm
  exact h.congr (fun r => (values_eq W τ r).symm)
lemma domain_of (h₁ : 2 < s.re) (h₂ : s.re < 4) : s ∈ domain := by
  refine ⟨⟨by linarith,h₂⟩,?_⟩;intro he;norm_num [he] at h₁
variable [NeZero Q]
lemma part_eq (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f) (hn : χ^2 ≠ 1)
    (h₁ : 2 < s.re) (h₂ : s.re < 4)
    (hs : Summable (values (weight f ψ k j s) τ)) :
    part χ f ψ k j s τ = twist χ s * restricted Q (weight f ψ k j s) τ := by
  rw [part,bridge,Arch.kernel_eq k j χ τ hn h₁ h₂,restricted_eval hc hf h₁ h₂ τ hs,twist]
  ring
lemma total_eq (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f) (hn : χ^2 ≠ 1)
    (h₁ : 2 < s.re) (h₂ : s.re < 4)
    (hs : Summable (values (weight f ψ k j s) τ)) :
    ∑ g : Label Q, part χ f ψ k j s (lift g • τ) =
    (twist χ s * mult Q) * folded (weight f ψ k j s) τ := by
  have hp := period_weight f ψ k j s
  rw [mul_assoc,← hp.total Q hs,mul_sum]
  exact sum_congr rfl fun g _ => part_eq hc hf hn h₁ h₂ (hp.shift_sum _ hs)
theorem whole_eq (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f) (hn : χ^2 ≠ 1)
    (h₁ : 2 < s.re) (h₂ : s.re < 4)
    (hi : IntegrableOn (weight f ψ k j s) unitHorocycleStrip) :
    whole χ f ψ k j s = twist χ s * ∫ z in unitHorocycleStrip, weight f ψ k j s z := by
  have ht := weight_cont hf ψ hc.small s
  have hp := period_weight f ψ k j s
  have he : (∑ g : Label Q, tile χ f ψ k j (lift g) s) =
      (twist χ s * mult Q) * ∫ z in unitHorocycleStrip, weight f ψ k j s z := by
    rw [← (unfoldInt ht hp hi).2,← integral_const_mul]
    unfold tile
    rw [← integral_finsetSum _ (fun g _ => part_int χ hf ψ hc.small (lift g) (domain_of h₁ h₂))]
    apply integral_congr_ae
    filter_upwards [ae_sum ht hp hi] with τ hτ using total_eq hc hf hn h₁ h₂ hτ
  rw [whole,he,mul_right_comm, mul_div_cancel_right₀ _ (mult_pos _)]
end GLPrime.Eisen.Fold
end
end
-- Rankin.Periodic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (hg : Form N l ξ g) (h : N ∣ Q) (hα : α.IsPrimitive)
include hg h hα
lemma identity_row (z : ℍ) :
    pair l g α z = V l g α (ξ.changeLevel h) z (bottom 1) := by
  rw [V_bottom hg h hα,Fold.mask_label,one_smul]
  simp
lemma W_cont (s : ℂ) : Continuous (W α l g s) := by
  have ht : Continuous (pair l g α) := by
    rw [show pair l g α = (fun z => V l g α (ξ.changeLevel h) z (bottom 1)) from
      funext (identity_row α l g hg h hα)]
    exact V_cont hg _ _ _
  have hh : Continuous (fun z : ℍ => (z.im:ℂ)) := continuous_ofReal.comp UpperHalfPlane.continuous_im
  exact (hh.cpow continuous_const (fun z => ofReal_mem_slitPlane.mpr z.im_pos)).mul ht
omit hg h hα in
lemma W_period (s : ℂ) : Fold.Period (W α l g s) := by
  intro z
  simp only [W,pair,UpperHalfPlane.petersson,waveFun,UpperHalfPlane.coe_vadd,ofReal_one,
    series_period,show ((1:ℝ) +ᵥ z).im = z.im by simp]
lemma pair_decay : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ z : ℍ, ‖pair l g α z‖ ≤ C * Real.exp (-a*z.im) := by
  obtain ⟨a,C,ha,hC,hv⟩ := V_decay hg α (ξ.changeLevel h) 1
  simp only [one_smul] at hv
  refine ⟨a,C,ha,hC,fun z => ?_⟩
  rw [identity_row α l g hg h hα]
  exact hv _ _
theorem strip_int {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (W α l g s) unitHorocycleStrip := by
  obtain ⟨a,C,ha,hC,hv⟩ := pair_decay α l g hg h hα
  refine strip_estimate measurableSet_strip ?_ (W_cont α l g hg h hα s) (C := C) ha hs ?_
  · intro z hz
    exact (abs_of_nonneg hz.1).le.trans hz.2.le
  · intro z
    rw [W,norm_mul,norm_cpow_eq_rpow_re_of_pos z.im_pos,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hv z) (by positivity)
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Control
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
theorem fd_in_dom {z : ℍ} (hz : z ∈ ModularGroup.fd) : (z:ℂ) ∈ ThetaReflection.dom := by
  refine ⟨z.im_pos,hz.2,?_⟩
  have h := hz.1
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (z:ℂ)]
theorem theta_meas (hg : Form N l ξ g) :
    Measurable (fun p : ℍ × ℝ => theta l g α δ p.1 p.2) := by
  unfold theta
  refine Measurable.tsum fun r => ?_
  apply Measurable.mul ((V_cont hg α δ r).measurable.comp measurable_fst)
  apply Complex.measurable_ofReal.comp
  unfold DeltaRankin.gauss DeltaRankin.Q
  fun_prop
lemma tile_measurable (F : ℍ × ℝ → ℂ) (hF : Measurable F) :
    Measurable (fun p : ℍ × ℝ => F (A • p.1,p.2)) := by
  have hA : Measurable (fun z : ℍ => A • z) :=
    (continuous_const_smul (A : GL (Fin 2) ℝ)).measurable
  have he : Measurable (fun p : ℍ × ℝ => (A • p.1,p.2)) :=
    (hA.comp measurable_fst).prodMk measurable_snd
  exact hF.comp he
theorem theta_measurable (hg : Form N l ξ g) :
    Measurable (fun p : ℍ × ℝ => theta l g α δ (A • p.1) p.2) :=
  tile_measurable A _ (theta_meas α δ l g hg)
set_option maxHeartbeats 600000 in
theorem theta_bound [Nontrivial (ZMod Q)] {a C : ℝ} (hC : 0 < C)
    (hv : ∀ r (z : ℍ), ‖V l g α δ (A • z) r‖ ≤ C * Real.exp (-a*z.im))
    {z : ℍ} (hz : z ∈ ModularGroup.fd) {u : ℝ} (hu : 0 < u) :
    ‖theta l g α δ (A • z) u‖ ≤ C * Real.exp (-a*z.im) *
      (Real.exp (-(u/((Q*Q:ℕ):ℝ)/z.im)/2) * (2*z.im^2*((u/((Q*Q:ℕ):ℝ))^2)⁻¹)) *
      ThetaReflection.mass := by
  let v := u/((Q*Q:ℕ):ℝ)
  have hq := NeZero.pos Q
  have hv0 : 0 < v := by unfold v; positivity
  let B := Real.exp (-(v/z.im)/2) * (2*z.im^2*(v^2)⁻¹)
  have hw : HasSum (fun r => ThetaReflection.weight (moveEquiv A r)) ThetaReflection.mass :=
    (moveEquiv A).hasSum_iff.mpr ThetaReflection.weight_sum.hasSum
  refine tsum_of_norm_bounded (hw.mul_left
    (C * Real.exp (-a*z.im) * B)) (fun r => ?_)
  rw [norm_mul,Complex.norm_real]
  by_cases hr : r = 0
  · rw [hr,V_zero,norm_zero,zero_mul]
    unfold B ThetaReflection.weight
    positivity
  have hnz : moveEquiv A r ≠ 0 := by
    have hh : moveEquiv A 0 = 0 := by change move _ _ = _;simp [move]
    exact fun he => hr ((moveEquiv A).injective (he.trans hh.symm))
  have he : DeltaRankin.gauss (A • z) v r = ThetaReflection.summand z v (moveEquiv A r) := by
    rw [ThetaReflection.summand,ite_eq_right (show moveEquiv A r ≠ (0,0) from hnz),DeltaRankin.gauss,Q_move,DeltaRankin.Q,UpperHalfPlane.coe_im]
    congr 1
    ring
  have ht : ‖DeltaRankin.gauss (A • z) v r‖ ≤ B * ThetaReflection.weight (moveEquiv A r) :=
    he ▸ ThetaReflection.term_bound (fd_in_dom hz) hv0 (moveEquiv A r)
  rw [mul_assoc _ B]
  exact mul_le_mul (hv r z) ht (norm_nonneg _) (by positivity)
theorem scale_exponent {u a y N : ℝ} (hu : 1 < u) (ha : 0 < a) (hy : 0 < y) (hn : 0 < N)
    (s : ℂ) :
    ‖(u:ℂ)^(s-1)‖ ≤ Real.exp (u/N/y/2) * Real.exp (a*y/2) *
      ThetaReflection.growth (6+N/a) s := by
  have hp : 0 < u := by linarith
  let X := 1 + ‖s‖
  have hx : 0 ≤ X := by unfold X; positivity
  have hg : 1 ≤ X^2 := one_le_pow₀ (by unfold X; simp)
  have h₁ := ThetaReflection.log_estimate (div_pos (div_pos hp hn) hy) hx
  have h₂ := ThetaReflection.log_estimate (mul_pos ha hy) hx
  have h₃ := ThetaReflection.log_estimate (div_pos hn ha) hx
  have hh : Real.log u * X ≤ u/N/y/2 + a*y/2 + (6+N/a)*X^2 := by
    rw [Real.log_div (div_pos hp hn).ne' hy.ne',Real.log_div hp.ne' hn.ne'] at h₁
    rw [Real.log_mul ha.ne' hy.ne'] at h₂
    rw [Real.log_div hn.ne' ha.ne'] at h₃
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hg (div_pos hn ha).le,(div_pos hn ha)]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp,Real.rpow_def_of_pos hp,
    ThetaReflection.growth,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_left (by unfold X; simp; linarith [Complex.re_le_norm s])
    (Real.log_nonneg hu.le)).trans hh
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Half
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
def thetaJ (s : ℂ) (z : ℍ) (u : ℝ) := (u:ℂ)^(s-1) * theta l g α δ (A • z) u
def thetaHalf (s : ℂ) (z : ℍ) := ∫ u : ℝ in Ioi 1, thetaJ α δ l g A s z u
def halfM (s : ℂ) := ∫ z in ModularGroup.fdo, thetaHalf α δ l g A s z
def thetaMajor (Q : ℕ) (a C : ℝ) (z : ℍ) :=
  (C * 2 * ((Q*Q:ℕ):ℝ)^2 * ThetaReflection.mass) * (z.im^2 * Real.exp (-(a/2)*z.im))
def growthRate (Q : ℕ) (a : ℝ) := 6 + ((Q*Q:ℕ):ℝ) / a
theorem thetaJ_meas (hg : Form N l ξ g) (s : ℂ) : Measurable (Function.uncurry (thetaJ α δ l g A s)) := by
  apply Measurable.mul _ (theta_measurable α δ l g A hg)
  change Measurable (fun p : ℍ × ℝ => (p.2:ℂ)^(s-1))
  fun_prop
theorem thetaHalf_meas (hg : Form N l ξ g) (s : ℂ) : Measurable (thetaHalf α δ l g A s) :=
  ((thetaJ_meas α δ l g A hg s).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (1 : ℝ)))).measurable
theorem major_integral (Q : ℕ) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    IntegrableOn (thetaMajor Q a C) ModularGroup.fdo := by
  have hi := fd_estimate (half_pos ha) (t:=2) (by norm_num)
  refine (hi.integrable.const_mul (C * 2 * ((Q*Q:ℕ):ℝ)^2 * ThetaReflection.mass)).congr
    (.of_forall fun z => ?_)
  simp only [thetaMajor,Real.rpow_two]
theorem growthRate_pos (Q : ℕ) {a : ℝ} (ha : 0 < a) : 0 ≤ growthRate Q a := by
  unfold growthRate
  positivity
variable [Nontrivial (ZMod Q)]
set_option maxHeartbeats 600000 in
theorem thetaJ_bound {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hv : ∀ r (z : ℍ), ‖V l g α δ (A • z) r‖ ≤ C * Real.exp (-a*z.im))
    {z : ℍ} (hz : z ∈ ModularGroup.fd) {u : ℝ} (hu : 1 < u) (s : ℂ) :
    ‖thetaJ α δ l g A s z u‖ ≤ ThetaReflection.growth (growthRate Q a) s *
      (thetaMajor Q a C z * (u^2)⁻¹) := by
  have hn : (0:ℝ) < ((Q*Q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos Q) (NeZero.pos Q)
  have hc := scale_exponent hu ha z.im_pos hn s
  have ht := theta_bound α δ l g A hC hv hz (lt_trans zero_lt_one hu)
  rw [thetaJ,norm_mul]
  refine (mul_le_mul hc ht (norm_nonneg _) ((norm_nonneg _).trans hc)).trans_eq ?_
  let w := u/((Q*Q:ℕ):ℝ)/z.im
  have h₁ : Real.exp (w/2) * Real.exp (-w/2) = 1 := by
    rw [← Real.exp_add,show w/2 + -w/2 = 0 by ring,Real.exp_zero]
  have h₂ : Real.exp (a*z.im/2) * Real.exp (-a*z.im) = Real.exp (-(a/2)*z.im) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold thetaMajor growthRate
  rw [← h₂,div_pow,inv_div]
  unfold w at h₁
  linear_combination
    (C * 2 * ((Q*Q:ℕ):ℝ)^2 * ThetaReflection.mass * z.im^2 *
      Real.exp (a*z.im/2) * Real.exp (-a*z.im) * (u^2)⁻¹ *
      ThetaReflection.growth (6+((Q*Q:ℕ):ℝ)/a) s) * h₁
set_option maxHeartbeats 500000 in
theorem thetaHalf_bound (hg : Form N l ξ g) {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hv : ∀ r (z : ℍ), ‖V l g α δ (A • z) r‖ ≤ C * Real.exp (-a*z.im))
    {z : ℍ} (hz : z ∈ ModularGroup.fd) :
    Differentiable ℂ (fun s => thetaHalf α δ l g A s z) ∧
      ∀ s, ‖thetaHalf α δ l g A s z‖ ≤ ThetaReflection.growth (growthRate Q a) s *
        thetaMajor Q a C z := by
  have hm (s : ℂ) : Measurable (thetaJ α δ l g A s z) :=
    by
      have hz' : Measurable (fun u : ℝ => (z,u)) := measurable_prodMk_left
      have hm' := (thetaJ_meas α δ l g A hg s).comp hz'
      simpa only [Function.comp_def,Function.uncurry] using hm'
  have hd : ∀ᵐ u ∂volume.restrict (Ioi (1:ℝ)), Differentiable ℂ (fun s => thetaJ α δ l g A s z u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := zero_lt_one.trans hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu'.ne'
    unfold thetaJ
    apply Differentiable.mul_const
    exact ((differentiable_id.sub (differentiable_const (1:ℂ))).const_cpow (.inl hu0))
  have hi := ThetaReflection.integrate_entire (fun s => thetaJ α δ l g A s z)
    (fun u : ℝ => thetaMajor Q a C z * (u^2)⁻¹) (growthRate Q a) (growthRate_pos Q ha)
    (ThetaReflection.inv_square.1.const_mul (thetaMajor Q a C z)) hm hd
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => thetaJ_bound α δ l g A ha hC hv hz hu)
  refine ⟨hi.2.1,fun s => ?_⟩
  simpa only [thetaHalf,integral_const_mul,ThetaReflection.inv_square.2,mul_one] using hi.2.2 s
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Entire
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
def completeR (s : ℂ) := halfM α δ l g A s + root α δ * halfM α⁻¹ δ l g A (1-s)
theorem completeR_reflect (hχ : α.IsPrimitive) (s : ℂ) :
    completeR α δ l g A s = root α δ * completeR α⁻¹ δ l g A (1-s) := by
  rw [completeR,completeR,mul_add,← mul_assoc (root α δ),root_pair hχ δ,
    inv_inv,sub_sub_cancel,one_mul,add_comm]
variable [Nontrivial (ZMod Q)]
variable (hg : Form N l ξ g)
include hg
theorem halfM_entire :
    (∀ s, IntegrableOn (thetaHalf α δ l g A s) ModularGroup.fdo) ∧
    Differentiable ℂ (halfM α δ l g A) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖halfM α δ l g A s‖ ≤ ThetaReflection.growth B s := by
  obtain ⟨a,C,ha,hC,hv⟩ := V_decay hg α δ A
  have hd {z : ℍ} (hz : z ∈ ModularGroup.fd) := thetaHalf_bound α δ l g A hg ha hC hv hz
  have H := ThetaReflection.integrate_entire (thetaHalf α δ l g A) (thetaMajor Q a C)
    (growthRate Q a) (growthRate_pos Q ha) (major_integral Q ha C)
    (thetaHalf_meas α δ l g A hg)
    ((ae_restrict_mem measurableSet_fdo).mono fun z hz =>
      (hd (ModularGroup.fdo_subset_fd hz)).1)
    ((ae_restrict_mem measurableSet_fdo).mono fun z hz =>
      (hd (ModularGroup.fdo_subset_fd hz)).2)
  let D := ∫ z in ModularGroup.fdo, thetaMajor Q a C z
  refine ⟨H.1,H.2.1,growthRate Q a + |D|,add_nonneg (growthRate_pos Q ha) (abs_nonneg _),fun s => ?_⟩
  apply (H.2.2 s).trans
  unfold ThetaReflection.growth
  rw [add_mul,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hb : 1 ≤ (1+‖s‖)^2 := one_le_pow₀ (by simp)
  exact (le_abs_self D).trans ((le_mul_of_one_le_right (abs_nonneg D) hb).trans
    (by linarith only [Real.add_one_le_exp (|D| * (1+‖s‖)^2)]))
theorem completeR_entire : Differentiable ℂ (completeR α δ l g A) := by
  unfold completeR
  apply Differentiable.add (halfM_entire α δ l g A hg).2.1
  apply Differentiable.const_mul
  exact (halfM_entire α⁻¹ δ l g A hg).2.1.comp (f:=fun s : ℂ => 1-s) ((differentiable_const _).sub differentiable_id)
theorem completeR_growth (hχ : α.IsPrimitive) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖completeR α δ l g A s‖ ≤ Real.exp (B * (1 + ‖s‖)^2) := by
  obtain ⟨B,hB,h⟩ := (halfM_entire α δ l g A hg).2.2
  obtain ⟨C,hC,k⟩ := (halfM_entire α⁻¹ δ l g A hg).2.2
  refine ⟨1+(B+4*C),by positivity,fun s => ?_⟩
  unfold completeR
  apply (norm_add_le _ _).trans
  rw [norm_mul,root_norm hχ δ,one_mul]
  refine (add_le_add (h s) (k (1-s))).trans ?_
  have hw : 1 ≤ (1+‖s‖)^2 := one_le_pow₀ (by simp)
  have hw' : 1+‖1-s‖ ≤ 2*(1+‖s‖) := by
    have hh := norm_sub_le (1:ℂ) s
    rw [norm_one] at hh
    linarith [norm_nonneg s]
  let E := Real.exp ((B+4*C)*(1+‖s‖)^2)
  have hb : ThetaReflection.growth B s ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hc : ThetaReflection.growth C (1-s) ≤ E := by
    refine Real.exp_le_exp.mpr ?_
    have hu := pow_le_pow_left₀ (by positivity) hw' 2
    linarith only [mul_le_mul_of_nonneg_left hu hC,mul_nonneg hB (sq_nonneg (1+‖s‖))]
  refine (add_le_add hb hc).trans ?_
  rw [← two_mul,add_mul,one_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hw,Real.add_one_le_exp ((1+‖s‖)^2)]) (Real.exp_pos _).le
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Mellin
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
theorem split_zero (g : ℝ → ℂ) (hg : IntegrableOn g (Ioi 0)) :
    (∫ u in Ioi (0:ℝ), g u) = (∫ u in Ioi (1:ℝ), g u) +
      ∫ u in Ioi (1:ℝ), |-(u^2)⁻¹| • g u⁻¹ := by
  have him : (fun x : ℝ => x⁻¹) '' Ioi 1 = Set.Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨inv_pos.mpr (zero_lt_one.trans hx),inv_lt_one_of_one_lt₀ hx⟩
    intro h
    exact ⟨t⁻¹,one_lt_inv₀ h.1 |>.mpr h.2,inv_inv _⟩
  have hd : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(x^2)⁻¹) (Ioi 1) x :=
    fun x hx => (hasDerivAt_inv (zero_lt_one.trans hx).ne').hasDerivWithinAt
  have hin : InjOn (fun x : ℝ => x⁻¹) (Ioi 1) := inv_injective.injOn
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_eq_integral_Ioo,← him,integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hd hin,add_comm]
theorem q_nn (z : ℍ) (r : Row) : 0 ≤ DeltaRankin.Q z r := by
  unfold DeltaRankin.Q
  positivity
variable (hg : Form N l ξ g)
include hg
theorem theta_series_convergence (z : ℍ) {s : ℂ} (hs : 1 < s.re)
    {N : ℝ} (hn : 0 < N) :
    Summable fun r => ‖V l g α δ z r‖ / (DeltaRankin.Q z r/N)^s.re := by
  obtain ⟨a,C,ha,hC,hv⟩ := V_decay hg α δ 1
  simp only [one_smul] at hv
  refine Summable.of_nonneg_of_le (fun r => div_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (div_nonneg (q_nn z r) hn.le) _)) (fun r => ?_)
    ((DeltaRankin.qsum z hs).mul_left (C * Real.exp (-a*z.im) * N^s.re))
  rw [Real.div_rpow (q_nn z r) hn.le,div_div_eq_mul_div]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hv r z) (by positivity))
    (Real.rpow_nonneg (q_nn z r) _)).trans_eq ?_
  ring
theorem theta_sum (z : ℍ) {u : ℝ} (hu : 0 < u) :
    HasSum (fun r => V l g α δ z r * Real.exp (-π * (DeltaRankin.Q z r/((Q*Q:ℕ):ℝ)) * u))
      (theta l g α δ z u) := by
  have hn : 0 < Q := NeZero.pos Q
  have h := V_sum α δ l g hg z (Complex.summable_ofReal.mpr
    (DeltaRankin.gsum z (div_pos hu (by positivity : (0:ℝ) < ((Q*Q:ℕ):ℝ)))))
  refine h.hasSum.congr_fun (fun r => ?_)
  unfold DeltaRankin.gauss
  rw [show -π * (DeltaRankin.Q z r/((Q*Q:ℕ):ℝ)) * u =
    -π * DeltaRankin.Q z r * (u/((Q*Q:ℕ):ℝ)) by ring]
variable [Nontrivial (ZMod Q)]
theorem theta_mellin (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => (u:ℂ)^(s-1) * theta l g α δ z u) (Ioi 0) ∧
    mellin (theta l g α δ z) s =
      ((π:ℂ)^(-s) * Gamma s * ((Q*Q:ℕ):ℂ)^s) * ∑' r, V l g α δ z r * qinv z s r := by
  have hn : (0:ℝ) < ((Q*Q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos Q) (NeZero.pos Q)
  have hi := DeltaRankin.mellinPi (p:=fun r => DeltaRankin.Q z r/((Q*Q:ℕ):ℝ))
    (a:=fun r => V l g α δ z r) (F:=theta l g α δ z) (s:=s) (fun r => by
      by_cases hr : r = 0
      · exact .inl (by rw [hr,V_zero])
      exact .inr (div_pos (DeltaRankin.qpos z hr) hn))
    (zero_lt_one.trans hs) (fun t ht => theta_sum α δ l g hg z ht)
    (theta_series_convergence α δ l g hg z hs hn)
  refine ⟨hi.1,hi.2.trans ?_⟩
  conv_rhs => rw [mul_assoc ((π:ℂ)^(-s)*Gamma s),← tsum_mul_left]
  congr 1
  refine tsum_congr fun r => ?_
  by_cases hr : r = 0
  · simp [hr,V_zero]
  rw [qinv,ite_eq_right hr,ofReal_div,div_cpow_ofReal_nonneg (q_nn z r) hn.le,ofReal_natCast,div_div_eq_mul_div]
  ring
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Folded
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
variable [Nontrivial (ZMod Q)] (h : N ∣ Q) (h₂ : N^2 ∣ Q)
  (hα : α.IsPrimitive) (hg : Form N l ξ g)
include h₂ hα
omit [Nontrivial (ZMod Q)] in
theorem thetaJ_inv (z : ℍ) (s : ℂ) {u : ℝ} (hu : 0 < u) :
    |-(u^2)⁻¹| • thetaJ α (ξ.changeLevel h) l g A s z u⁻¹ =
    root α (ξ.changeLevel h) * thetaJ α⁻¹ (ξ.changeLevel h) l g A (1-s) z u := by
  have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [thetaJ,thetaJ,theta_inv h h₂ hα _ _ _ _ hu,abs_neg,abs_of_pos (by positivity : 0 < (u^2)⁻¹),
    Complex.real_smul,ofReal_inv,ofReal_pow,ofReal_inv,inv_cpow_ofReal_nonneg hu.le,
    cpow_sub _ _ hu',cpow_one,show 1-s-1 = -s by ring,cpow_neg]
  have hs : (u:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl hu')
  field_simp
include hg
def archRank (Q : ℕ) (s : ℂ) := (π:ℂ)^(-s) * Gamma s * ((Q*Q:ℕ):ℂ)^s
theorem folded_mellin (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    thetaHalf α (ξ.changeLevel h) l g A s z +
      root α (ξ.changeLevel h) * thetaHalf α⁻¹ (ξ.changeLevel h) l g A (1-s) z =
      archRank Q s * ((2*L2 α s) * Fold.restricted Q (W α l g s) (A • z)) := by
  obtain ⟨hi,hm⟩ := theta_mellin α (ξ.changeLevel h) l g hg (A • z) hs
  rw [archRank,← lattice_eq α l g hg h hα _ hs,← hm]
  change _ = ∫ u in Ioi (0:ℝ), thetaJ α (ξ.changeLevel h) l g A s z u
  change IntegrableOn (thetaJ α (ξ.changeLevel h) l g A s z) (Ioi 0) at hi
  rw [split_zero _ hi,thetaHalf,thetaHalf,← integral_const_mul]
  refine congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioi ?_)
  exact fun u hu => (thetaJ_inv (ξ:=ξ) α l g A h h₂ hα z s (zero_lt_one.trans hu)).symm
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Growth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
def Growth (F : ℂ → ℂ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖F z‖ ≤ Real.exp (B * (1+‖z‖)^2)
variable {F H : ℂ → ℂ}
lemma Growth.add (hf : Growth F) (hh : Growth H) : Growth (fun z => F z + H z) := by
  obtain ⟨C,hC,h⟩ := Shim08.combine F H hf hh
  exact ⟨C,hC,fun z => (norm_add_le _ _).trans (h z)⟩
lemma Growth.mul (hf : Growth F) (hh : Growth H) : Growth (fun z => F z * H z) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,j⟩ := hh
  refine ⟨C+D,by positivity,fun z => ?_⟩
  rw [norm_mul,add_mul,Real.exp_add]
  exact mul_le_mul (h z) (j z) (norm_nonneg _) (by positivity)
lemma growth_const (x : ℂ) : Growth (fun _ => x) := by
  refine ⟨‖x‖,norm_nonneg _,fun z => ?_⟩
  have hb : 1 ≤ (1+‖z‖)^2 := one_le_pow₀ (by simp)
  exact (le_mul_of_one_le_right (norm_nonneg x) hb).trans
    (by linarith only [Real.add_one_le_exp (‖x‖ * (1+‖z‖)^2)])
lemma Growth.scale (hf : Growth F) (x : ℂ) : Growth (fun z => F z / x) := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (growth_const _)
lemma growth_sum {I : Type} (t : Finset I) (F : I → ℂ → ℂ) (h : ∀ i, Growth (F i)) :
    Growth (fun z => ∑ i ∈ t, F i z) := by
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty];exact growth_const _
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih
lemma Growth.quotient (hf : Growth F) (hh : Growth H) {G : ℂ → ℂ}
    (df : Differentiable ℂ F) (dh : Differentiable ℂ H) (dg : Differentiable ℂ G)
    (hn : H 0 ≠ 0) (he : ∀ z, F z = H z * G z) : Growth G := by
  refine Shim08.quot_growth (fun z => F z / H 0) (fun z => H z / H 0) G (df.div_const _)
    (dh.div_const _) dg (div_self hn) (fun z => ?_) (Shim08.combine _ _ (hf.scale _) (hh.scale _))
  rw [he];ring
end GLPrime.Eisen.Rankin
end
end
