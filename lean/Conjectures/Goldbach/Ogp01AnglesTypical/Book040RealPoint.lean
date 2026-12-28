import Conjectures.Goldbach.Ogp01AnglesTypical.Book003Local
import Conjectures.Goldbach.Ogp01AnglesTypical.Book005AngleLaw
import Conjectures.Goldbach.Ogp01AnglesTypical.Book010Line
import Conjectures.Goldbach.Ogp01AnglesTypical.Book014Quadratic
import Conjectures.Goldbach.Ogp01AnglesTypical.Book017Hecke
import Conjectures.Goldbach.Ogp01AnglesTypical.Book025Delta
import Conjectures.Goldbach.Ogp01AnglesTypical.Book028MeanFourth
import Conjectures.Goldbach.Ogp01AnglesTypical.Book030Lindelof
import Conjectures.Goldbach.Ogp01AnglesTypical.Book039Square
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- DirichletRay.Bases
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
structure Bases (w : ι → ℝ) : Prop where
  pos (i : ι) : 0 < w i
  finite (x : ℝ) : {i | w i ≤ x}.Finite
lemma Bases.minimal (h : Bases w) (S : Set ι) (hne : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, w i ≤ w j := by
  obtain ⟨i,hi⟩ := hne
  let T := S ∩ {j | w j ≤ w i}
  have ht : T.Finite := (h.finite _).subset Set.inter_subset_right
  obtain ⟨k,hk,hm⟩ := Set.exists_min_image T w ht ⟨i,hi,le_refl (w i)⟩
  refine ⟨k,hk.1,fun j hj => ?_⟩
  rcases le_total (w j) (w i) with hl|hl
  · exact hm j ⟨hj,hl⟩
  · exact le_trans hk.2 hl
lemma Bases.lower (h : Bases w) : ∃ x : ℝ, 0 < x ∧ ∀ i, x ≤ w i := by
  cases isEmpty_or_nonempty ι with
  | inl h₀ => exact ⟨1,one_pos,fun i => isEmptyElim i⟩
  | inr h₁ =>
    obtain ⟨i,_,hm⟩ := h.minimal Set.univ Set.univ_nonempty
    exact ⟨w i,h.pos i,fun j => hm j (Set.mem_univ _)⟩
lemma Bases.union (h : Bases w) (g : Bases v) : Bases (Sum.elim w v) := by
  refine ⟨?_,fun x => ?_⟩
  · rintro (i|j)
    · exact h.pos i
    · exact g.pos j
  · refine (((h.finite x).image Sum.inl).union ((g.finite x).image Sum.inr)).subset ?_
    rintro (i|j) hi
    · exact .inl ⟨i,hi,rfl⟩
    · exact .inr ⟨j,hi,rfl⟩
lemma Bases.product (h : Bases w) (g : Bases v) : Bases (fun p : ι × κ => w p.1 * v p.2) := by
  obtain ⟨r,hr,hh⟩ := h.lower
  obtain ⟨s,hs,hg⟩ := g.lower
  refine ⟨fun p => mul_pos (h.pos _) (g.pos _),fun x =>
    ((h.finite (x/s)).prod (g.finite (x/r))).subset ?_⟩
  rintro ⟨i,j⟩ hp
  refine ⟨(le_div_iff₀ hs).mpr ?_,(le_div_iff₀ hr).mpr ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hg j) (h.pos i).le).trans hp
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (hh i) (g.pos j).le).trans hp
lemma Bases.nat : Bases (fun n : ℕ => (n:ℝ)+1) := by
  refine ⟨fun n => by positivity,fun x => ?_⟩
  refine (Set.finite_le_nat ⌈x⌉₊).subset fun n hn => ?_
  exact Nat.cast_le.mp ((le_add_of_nonneg_right zero_le_one).trans (le_trans hn (Nat.le_ceil x)))
end GLPrime.DirichletRay
end
end

-- DirichletRay.Ring
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
inductive Expansion (F : ℝ → ℂ) : Prop where
  | mk (ι : Type) (a : ι → ℂ) (w : ι → ℝ) (hw : Bases w)
    (sum : ∀ s : ℝ, 1 < s → HasSum (fun i => a i * (w i:ℂ)^(-(s:ℂ))) (F s))
lemma Expansion.congr (h : Expansion F) (he : ∀ s, 1 < s → F s = G s) : Expansion G := by
  obtain ⟨ι,a,w,hw,h⟩ := h
  exact ⟨ι,a,w,hw,fun s hs => he s hs ▸ h s hs⟩
lemma Expansion.add (h : Expansion F) (g : Expansion G) : Expansion (fun s => F s + G s) := by
  cases h with | mk I a w hw h =>
  cases g with | mk J b v hv g =>
  refine ⟨I ⊕ J,Sum.elim a b,Sum.elim w v,hw.union hv,fun s hs => ?_⟩
  apply HasSum.sum
  · exact h s hs
  · exact g s hs
lemma Expansion.mul (h : Expansion F) (g : Expansion G) : Expansion (fun s => F s * G s) := by
  cases h with | mk I a w hw h =>
  cases g with | mk J b v hv g =>
  refine ⟨I × J,fun p => a p.1 * b p.2,_,hw.product hv,fun s hs => ?_⟩
  let p := fun i : I => a i * (w i:ℂ)^(-(s:ℂ))
  let q := fun j : J => b j * (v j:ℂ)^(-(s:ℂ))
  have hp : HasSum p (F s) := h s hs
  have hq : HasSum q (G s) := g s hs
  have ht : Summable (fun u : I × J => p u.1 * q u.2) :=
    summable_mul_of_summable_norm (f:=p) (g:=q) hp.summable.norm hq.summable.norm
  refine (hp.mul hq ht).congr_fun ?_
  intro t
  unfold p q
  rw [ofReal_mul,mul_cpow_ofReal_nonneg (hw.pos _).le (hv.pos _).le]
  ring
lemma Expansion.monomial (hx : 0 < x) (z : ℂ) : Expansion (fun s => z * (x:ℂ)^(-(s:ℂ))) := by
  refine ⟨Unit,fun _ => z,fun _ => x,⟨fun _ => hx,fun _ => Set.toFinite _⟩,fun s hs => ?_⟩
  simp
lemma Expansion.const (z : ℂ) : Expansion (fun _ => z) := by
  simpa using monomial one_pos z
lemma Expansion.neg (h : Expansion F) : Expansion (fun s => -F s) := by
  simpa using (const (-1)).mul h
lemma Expansion.sub (h : Expansion F) (g : Expansion G) : Expansion (fun s => F s - G s) := by
  simpa only [sub_eq_add_neg] using h.add g.neg
lemma Expansion.pow (h : Expansion F) (n : ℕ) : Expansion (fun s => F s ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h
lemma Expansion.sum {u : ι → ℝ → ℂ} (L : Finset ι) (h : ∀ i ∈ L, Expansion (u i)) :
    Expansion (fun s => ∑ i ∈ L, u i s) := by
  induction L using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i L hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))
lemma Expansion.prod {u : ι → ℝ → ℂ} (L : Finset ι) (h : ∀ i ∈ L, Expansion (u i)) :
    Expansion (fun s => ∏ i ∈ L, u i s) := by
  induction L using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i L hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
end GLPrime.DirichletRay
end
end

-- DirichletRay.Powers
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
lemma Expansion.cpow {x : ℝ} (hx : 0 < x) (d : ℝ) (z : ℂ) :
    Expansion (fun s => (x:ℂ)^((d:ℂ)*s+z)) := by
  let b := Real.exp (-d * Real.log x)
  have hb : 0 < b := Real.exp_pos _
  refine (monomial hb ((x:ℂ)^z)).congr (fun s _ => ?_)
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),← exp_add,← ofReal_log hb.le]
  unfold b
  rw [Real.log_exp,ofReal_mul,ofReal_neg,ofReal_log hx.le]
  congr 1
  ring
end GLPrime.DirichletRay
end
end

-- DirichletRay.Ordinary
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
lemma ordinary {f : ℕ → ℂ} (h : ∀ s : ℝ, 1 < s → LSeriesSummable f s) :
    Expansion (fun s => LSeries f s) := by
  refine ⟨ℕ,fun n => f (n+1),_,Bases.nat,fun s hs => ?_⟩
  have ht : Summable (LSeries.term f s) := h s hs
  rw [LSeries,ht.tsum_eq_zero_add,LSeries.term_zero,zero_add]
  refine ((summable_nat_add_iff 1).mpr ht).hasSum.congr_fun (fun n => ?_)
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n),Nat.cast_succ,ofReal_add,ofReal_natCast,
    ofReal_one,cpow_neg,div_eq_mul_inv]
lemma nat_sq : Bases (fun n : ℕ => ((n:ℝ)+1)^2) := by
  refine ⟨fun n => by positivity,fun x => (Bases.nat.finite x).subset ?_⟩
  intro n hn
  change (n:ℝ)+1 ≤ x
  exact (le_self_pow₀ (by simp) (by decide : (2:ℕ) ≠ 0)).trans hn
lemma double_term (n : ℕ) (s : ℝ) :
    (ofReal (((n:ℝ)+1)^2))^(-(s:ℂ)) = (((n:ℂ)+1)^(2*(s:ℂ)))⁻¹ := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  rw [cpow_neg,show ((n:ℝ)+1)^2 = ((n:ℝ)+1)*((n:ℝ)+1) from sq _,ofReal_mul,
    mul_cpow_ofReal_nonneg hn.le hn.le,ofReal_add,ofReal_natCast,ofReal_one,
    two_mul,cpow_add _ _ (by exact_mod_cast hn.ne')]
end GLPrime.DirichletRay
end
end

-- Compare.Backward
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
open Complex OGP Rankin GLPrime.DirichletRay
open scoped MatrixGroups ModularForm UpperHalfPlane
open DM (Label)
variable {N M q Q k r : ℕ} {ξ : DirichletCharacter ℂ N}
  {c d : ℕ → ℂ} {α : DirichletCharacter ℂ Q} {μ ρ : DirichletCharacter ℂ M}
  {f g : ℍ → ℂ} {σ : ℝ} {s : ℂ}
lemma expanded_run [NeZero M] (α : DirichletCharacter ℂ Q) (b : Cells M → ℂ) (x : Cells M) :
    DirichletRay.Expansion fun σ => run α b σ x := by
  refine ⟨ℕ,fun n => α (n+1:ℕ)^2 * rescale b (n+1) x,_,nat_sq,fun σ hs => ?_⟩
  have he := run_sum (s:=(σ:ℂ)) α b hs x
  refine he.hasSum.congr_fun (fun n => ?_)
  rw [double_term,elem,div_eq_mul_inv]
  ring
lemma expanded_sumD [NeZero N] [NeZero Q] [NeZero M] (hN : N.Coprime M) (hf : Input M k ξ f)
    (hg : Input M k ξ g) (α : DirichletCharacter ℂ Q) (b : Cells M → ℂ) :
    DirichletRay.Expansion fun σ => sumD hN k f g α b σ := by
  unfold sumD
  refine DirichletRay.Expansion.sum _ (fun H _ => ?_)
  exact (expanded_run α b (lastRow H)).mul (ordinary (fun σ hs =>
    ((component_tiny hN hf hg H).twist α).sum hs))
lemma arg_power {n : ℕ} (hn : 0 < n) (k : ℕ) :
    DirichletRay.Expansion fun σ => (n:ℂ)^(argR k σ) := by
  have he := DirichletRay.Expansion.cpow (Nat.cast_pos.mpr hn : 0 < (n:ℝ)) 1 ((k:ℂ)-1)
  simpa only [argR,ofReal_natCast,ofReal_one,one_mul,add_sub_assoc] using he
theorem expanded_backward [NeZero N] [NeZero Q] [NeZero M] [NeZero r]
    (hnm : N.Coprime (M*r)) (hQ : Q.Coprime (M*r))
    (hc : Source k ξ μ c) (hd : Source k ξ (μ*ρ) d) (α : DirichletCharacter ℂ Q) :
    DirichletRay.Expansion fun σ => backward (k:=k) (c:=c) (d:=d) α ρ hnm hQ σ := by
  exact (arg_power (NeZero.pos (M*r)) k).mul
    (expanded_sumD hnm (hc.input r) (hd.input r) _ _)
end GLPrime.Eisen.General
end
end

-- RealTwist.Recurrence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Satake (P)
open PowerSeries
open scoped ComplexOrder
variable {v : ℝ} {F G : PowerSeries ℂ}
def W (v : ℝ) := PowerSeries.mk fun j => ((GLPrime.Line.Satake.P v j : ℂ))^2
def den (v : ℝ) : PowerSeries ℂ :=
  1-X*C ((v:ℂ)^2-1)+X*X*C ((v:ℂ)^2-1)-X*X*X
lemma W_eq (v : ℝ) : W v * den v = 1 + X := by
  rw [den,mul_sub,mul_add,mul_sub,mul_one]
  simp only [← mul_assoc]
  generalize hr : (v:ℂ)^2-1 = r
  apply PowerSeries.ext
  intro n
  match n with
  | 0 | 1 | 2 =>
    simp only [map_sub,map_add,PowerSeries.coeff_mul_C,coeff_succ_mul_X,coeff_zero_mul_X,W,coeff_mk,
      coeff_one,coeff_X]
    subst r
    norm_num [GLPrime.Line.Satake.P] <;> ring
  | n+3 =>
    simp only [map_sub,map_add,PowerSeries.coeff_mul_C,coeff_succ_mul_X,W,coeff_mk,
      coeff_one,coeff_X,Nat.succ_ne_zero,ite_false,show n+3 ≠ 1 by omega]
    have h₃ : GLPrime.Line.Satake.P v (n+3) =
        v*GLPrime.Line.Satake.P v (n+2)-GLPrime.Line.Satake.P v (n+1) := by rw [GLPrime.Line.Satake.P]
    have h₂ : GLPrime.Line.Satake.P v (n+2) =
        v*GLPrime.Line.Satake.P v (n+1)-GLPrime.Line.Satake.P v n := by rw [GLPrime.Line.Satake.P]
    subst r
    rw [h₃,h₂]
    push_cast
    ring
def seqOne : PowerSeries ℂ := PowerSeries.mk fun _ => 1
def squares := expand 2 two_ne_zero seqOne
lemma seqOne_mul : seqOne*(1-X) = 1 := by
  apply PowerSeries.ext
  rintro (_|n)
  · simp [seqOne,mul_sub,coeff_one]
  simp [seqOne,mul_sub,coeff_succ_mul_X,coeff_one]
lemma squares_coeff (n : ℕ) : PowerSeries.coeff n squares = if Even n then 1 else 0 := by
  simp [squares,coeff_expand,even_iff_two_dvd,seqOne]
lemma squares_mul : squares * (1-X^2) = 1 := by
  have h := congrArg (fun F : PowerSeries ℂ => PowerSeries.expand 2 two_ne_zero F) seqOne_mul
  rw [map_mul,map_sub,map_one,PowerSeries.expand_X] at h
  exact h
def localR (v : ℝ) := squares * W v
def quadratic (v : ℝ) (Y : PowerSeries ℂ) : PowerSeries ℂ :=
    (1-Y)^2*((1+Y)^2-C ((v:ℂ)^2)*Y)
lemma localR_mul (v : ℝ) : localR v * quadratic v X = 1 := by
  apply mul_right_cancel₀ (show (1+X:PowerSeries ℂ) ≠ 0 by
    intro he;simpa using congrArg constantCoeff he)
  calc
    _ = (squares*(1-X^2))*(W v * den v) := by
      rw [localR,quadratic,den,map_sub,map_one]
      ring
    _ = _ := by rw [squares_mul,W_eq]
end GLPrime.Eisen.RealTwist
end
end

-- RealTwist.Double
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Satake (P)
open PowerSeries
open scoped ComplexOrder
variable {v : ℝ} {F G : PowerSeries ℂ}
lemma scale_constant (z w : ℂ) : rescale z (C w) = C w := by
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale,coeff_C]
  split
  · next h => rw [h,pow_zero,one_mul]
  rw [mul_zero]
lemma denominator (v : ℝ) :
    quadratic v X * rescale (-1 : ℂ) (quadratic v X) =
      expand 2 two_ne_zero (quadratic (v^2-2) X) := by
  simp only [quadratic,map_mul,map_pow,map_add,map_sub,map_one,rescale_X,scale_constant,
    expand_X,expand_C,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_ofNat,
    map_neg,map_ofNat]
  ring
lemma inert (v : ℝ) :
    localR v * rescale (-1 : ℂ) (localR v) =
      expand 2 two_ne_zero (localR (v^2-2)) := by
  let Y := expand 2 two_ne_zero (quadratic (v^2-2) X)
  have hy : expand 2 two_ne_zero (localR (v^2-2)) * Y = 1 := by
    rw [← map_mul,localR_mul,map_one]
  have hn : Y ≠ 0 := right_ne_zero_of_mul (hy.trans_ne one_ne_zero)
  apply mul_right_cancel₀ hn
  rw [hy,show Y = _ from (denominator v).symm,mul_mul_mul_comm,localR_mul,
    ← map_mul,localR_mul,map_one,one_mul]
def Positive (F : PowerSeries ℂ) := ∀ n, 0 ≤ PowerSeries.coeff n F
lemma Positive.mul (h : Positive F) (h' : Positive G) : Positive (F*G) := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact sum_nonneg (fun _ _ => mul_nonneg (h _) (h' _))
lemma Positive.double (h : Positive F) : Positive (expand 2 two_ne_zero F) := by
  intro n
  rw [coeff_expand]
  split
  · exact h _
  exact le_rfl
lemma localR_positive (v : ℝ) : Positive (localR v) := by
  apply Positive.mul
  · intro n;rw [squares_coeff];split <;> simp
  intro n
  rw [W,coeff_mk,← Complex.ofReal_pow,Complex.zero_le_real]
  exact sq_nonneg _
lemma pos_pair (v : ℝ) (w : ℂ) (hw : w^2 = 1) :
    Positive (localR v * rescale w (localR v)) := by
  rcases sq_eq_one_iff.mp hw with rfl|rfl
  · rw [rescale_one, RingHom.id_apply]
    exact (localR_positive _).mul (localR_positive _)
  rw [inert]
  exact (localR_positive _).double
end GLPrime.Eisen.RealTwist
end
end

-- RealTwist.Factors
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Satake (P)
open PowerSeries
open scoped ComplexOrder
variable {v : ℝ} {F G : PowerSeries ℂ}
open OGP
open Adjoint (mark weights squareIndicator squareIndicator_mul square_power squareIndicator_apply)
open Periodic (weightFun weightFun_mul wt_good)
open ArithmeticFunction (IsMultiplicative)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
  {ψ : DirichletCharacter ℂ q} (hf : Form N k ξ f)
def atPrime (p : ℕ) (F : ArithmeticFunction ℂ) :=
  PowerSeries.mk fun j => F (p^j)
lemma at_mul (hp : p.Prime) (F G : ArithmeticFunction ℂ) :
    atPrime p (F*G) = atPrime p F * atPrime p G := by
  apply PowerSeries.ext
  intro n
  rw [atPrime,coeff_mk,Quartic.mul_at_pow _ _ hp,PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_eq_map,sum_map]
  simp only [atPrime,coeff_mk]
  rfl
def sqFun : ArithmeticFunction ℂ := ⟨fun n => (squareIndicator n:ℂ),by simp⟩
lemma sqFun_mul : IsMultiplicative sqFun := by
  refine ⟨by simp [sqFun,squareIndicator_mul.map_one],?_⟩
  intro m n hm
  simp [sqFun,squareIndicator_mul.map_mul_of_coprime hm]
def tint (ψ : DirichletCharacter ℂ q) (F : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨mark ψ F,by simp [mark]⟩
lemma tint_mul (ψ : DirichletCharacter ℂ q) {F : ArithmeticFunction ℂ}
    (hF : IsMultiplicative F) : IsMultiplicative (tint ψ F) := by
  refine ⟨by simp [tint,mark,hF.map_one],?_⟩
  intro m n hm
  simp only [tint,mark,ArithmeticFunction.coe_mk,hF.map_mul_of_coprime hm,Nat.cast_mul,map_mul]
  ring
lemma at_tint (ψ : DirichletCharacter ℂ q) (F : ArithmeticFunction ℂ) (p : ℕ) :
    atPrime p (tint ψ F) = rescale (ψ p) (atPrime p F) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale,atPrime,atPrime,coeff_mk,coeff_mk]
  change F (p^n) * ψ ↑(p^n) = _
  rw [Nat.cast_pow,map_pow ψ,mul_comm]
def basic (hf : Form N k ξ f) := sqFun * weightFun k f hf
def rank (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ q) := tint ψ (basic hf)
lemma basic_mul : IsMultiplicative (basic hf) :=
  sqFun_mul.mul (weightFun_mul k f hf)
lemma rank_mul (ψ : DirichletCharacter ℂ q) : IsMultiplicative (rank hf ψ) :=
  tint_mul _ (basic_mul hf)
lemma at_basic (hp : p.Prime) (h : ¬p ∣ N) :
    atPrime p (basic hf) = localR (HolShift.absolute k f p) := by
  rw [basic,at_mul hp,localR]
  congr 1
  · apply PowerSeries.ext
    intro n
    rw [atPrime,coeff_mk,squares_coeff]
    change (↑(squareIndicator (p^n)):ℂ) = _
    rw [squareIndicator_apply (pow_ne_zero _ hp.ne_zero)]
    simp [square_power hp]
  apply PowerSeries.ext
  intro n
  rw [atPrime,coeff_mk,W,coeff_mk]
  exact wt_good k f hf hp h n
lemma at_ramified (h : ¬IsUnit (p:ZMod q)) (ψ : DirichletCharacter ℂ q) :
    atPrime p (rank hf ψ) = 1 := by
  rw [rank,at_tint,MulChar.map_nonunit ψ h,rescale_zero_apply,
    ← coeff_zero_eq_constantCoeff,atPrime,coeff_mk,pow_zero,(basic_mul hf).map_one,map_one]
lemma positive_prime (h : N ∣ q) (he : ψ^2=1) (hp : p.Prime) :
    Positive (atPrime p (rank hf (1:DirichletCharacter ℂ q) * rank hf ψ)) := by
  rw [at_mul hp]
  by_cases hu : IsUnit (p:ZMod q)
  · have hd := hp.coprime_iff_not_dvd.mp (((ZMod.isUnit_iff_coprime _ _).mp hu).of_dvd_right h)
    have hw : ψ p ^ 2 = 1 := by rw [← MulChar.pow_apply' ψ two_ne_zero,he,MulChar.one_apply hu]
    rw [rank,rank,at_tint,at_tint,MulChar.one_apply hu,rescale_one,RingHom.id_apply,
      at_basic hf hp hd]
    exact pos_pair _ _ hw
  rw [at_ramified hf hu,at_ramified hf hu,one_mul]
  intro n
  rw [coeff_one]
  split <;> simp
theorem positive (h : N ∣ q) (he : ψ^2=1) :
    0 ≤ (⇑(rank hf (1:DirichletCharacter ℂ q) * rank hf ψ) : ℕ → ℂ) := by
  intro n
  change 0 ≤ (rank hf (1:DirichletCharacter ℂ q) * rank hf ψ) n
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    simpa only [atPrime,coeff_mk] using positive_prime hf h he hp n
  | coprime a b _ _ hab ha hb =>
    rw [((rank_mul hf _).mul (rank_mul hf _)).map_mul_of_coprime hab]
    exact mul_nonneg ha hb
end GLPrime.Eisen.RealTwist
end
end

-- RealTwist.Landau
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Set Metric
def Alternating (F : ℂ → ℂ) (x : ℝ) :=
  ∀ n : ℕ, (0:ℂ) ≤ (-1)^n * iteratedDeriv n F x
theorem analytic_iter {F : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ F z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n F) z := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iteratedDeriv_succ];exact ih.deriv
theorem alt_shift {F : ℂ → ℂ} {x y r : ℝ}
    (hf : ∀ z ∈ ball (y:ℂ) r, AnalyticAt ℂ F z)
    (h : Alternating F y) (hxy : x ≤ y) (hr : y-x < r) : Alternating F x := by
  have hm : (x:ℂ) ∈ ball (y:ℂ) r := by
    rw [mem_ball,dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    linarith
  intro n
  have hd : DifferentiableOn ℂ (iteratedDeriv n F) (ball (y:ℂ) r) :=
    fun z hz => (analytic_iter (hf z hz) n).differentiableAt.differentiableWithinAt
  have ht := (hasSum_taylorSeries_on_ball hd hm).mul_left ((-1:ℂ)^n)
  rw [← ht.tsum_eq]
  apply tsum_nonneg
  intro k
  have he : iteratedDeriv k (iteratedDeriv n F) = iteratedDeriv (k+n) F := by
    rw [iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,
      Function.iterate_add_apply]
  have hp : 0 ≤ ((y-x:ℝ):ℂ) := by rw [zero_le_real];linarith
  simpa only [smul_eq_mul,he,show (x:ℂ)-y = ((y-x:ℝ):ℂ)*(-1:ℂ) by push_cast;ring,
    mul_pow,pow_add,mul_assoc,mul_comm,mul_left_comm] using
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℂ) k.factorial))
      (mul_nonneg (pow_nonneg hp k) (h (k+n)))
theorem propagate {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, AnalyticAt ℂ F (t:ℂ))
    (h : Alternating F b) : Alternating F a := by
  obtain ⟨r,hr,ht⟩ := (isCompact_Icc (a:=a) (b:=b) |>.image continuous_ofReal).exists_thickening_subset_open
    (isOpen_analyticAt ℂ F) (by rintro _ ⟨x,hx,rfl⟩; exact hf _ hx)
  have hd (x : ℝ) (hx : x ∈ Icc a b) : ∀ z ∈ ball (x:ℂ) r, AnalyticAt ℂ F z :=
    fun _ hz => ht (mem_thickening_iff.mpr ⟨x,⟨x,hx,rfl⟩,hz⟩)
  have he (n : ℕ) : ∀ x ∈ Icc a b, b - n*(r/2) ≤ x → Alternating F x := by
    induction n with
    | zero =>
      intro x hx hx'
      simp at hx'
      rw [le_antisymm hx.2 hx']
      exact h
    | succ n ih =>
      intro x hx hx'
      let y := min (x+r/2) b
      have hl : x ≤ y := le_min (by linarith) hx.2
      have hu : y ≤ x+r/2 := min_le_left _ _
      have hy : y ∈ Icc a b := ⟨hx.1.trans hl,min_le_right _ _⟩
      have hp : b-n*(r/2) ≤ y := by
        push_cast at hx'
        apply le_min
        · linarith
        exact sub_le_self _ (by positivity)
      exact alt_shift (hd y hy) (ih y hy hp) hl (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(r/2))
  rw [div_lt_iff₀ (by positivity)] at hn
  exact he n a ⟨le_rfl,hab⟩ (by linarith)
lemma alternating_right {G : ℂ → ℂ} {a : ℕ → ℂ} (ha : 0 ≤ a)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    (he : ∀ s : ℂ, 1 < s.re → G s = LSeries a s) {x : ℝ} (hx : 1 < x) :
    Alternating G x := by
  have h₀ : LSeries.abscissaOfAbsConv a ≤ ((1:ℝ):EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s h => hs s h)
  have h₁ : LSeries.abscissaOfAbsConv a < x := h₀.trans_lt (by exact_mod_cast hx)
  have h₂ : Set.EqOn G (LSeries a) {s : ℂ | 1 < s.re} := fun s h => he s h
  have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  intro n
  rw [h₂.iteratedDeriv_of_isOpen ho n (show (x:ℂ) ∈ {s : ℂ | 1 < s.re} from hx)]
  exact LSeries.iteratedDeriv_alternating ha h₁ _
lemma above_one {G : ℂ → ℂ} {a : ArithmeticFunction ℂ} (ha : 0 ≤ (a : ℕ → ℂ))
    (h₁ : a 1 = 1) (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    (he : ∀ s : ℂ, 1 < s.re → G s = LSeries a s) {x : ℝ} (hx : 1 < x) :
    Alternating (fun s : ℂ => G s - 1) x := by
  let f : ℕ → ℂ := fun n => a n - (1:ArithmeticFunction ℂ) n
  have hh : 0 ≤ f := by
    intro n
    by_cases hn : n = 1
    · simp [f,hn,h₁]
    simpa [f,ArithmeticFunction.one_apply,hn] using ha n
  have ht (s : ℂ) : LSeriesSummable (⇑(1:ArithmeticFunction ℂ)) s := by
    apply summable_of_ne_finset_zero (s:={1})
    intro n hn
    have h : n ≠ 1 := by simpa using hn
    simp [LSeries.term_def,ArithmeticFunction.one_apply,h]
  refine alternating_right hh (fun s h => (hs s h).sub (ht s)) ?_ hx
  intro s h
  change G s-1 = LSeries ((a:ℕ → ℂ) - ⇑(1:ArithmeticFunction ℂ)) s
  rw [he s h,LSeries_sub (hs _ h) (ht s)]
  congr 1
  rw [LSeries,tsum_eq_single 1]
  · simp
  intro n hn
  simp [LSeries.term_def,ArithmeticFunction.one_apply,hn]
theorem landau {G : ℂ → ℂ} {a : ArithmeticFunction ℂ} (ha : 0 ≤ (a : ℕ → ℂ))
    (h₁ : a 1 = 1) (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    (he : ∀ s : ℂ, 1 < s.re → G s = LSeries a s)
    (hg : ∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ G t) : 1 ≤ G 0 := by
  have h := propagate (by norm_num : (0:ℝ) ≤ 2)
    (fun t ht => (hg t ht.1).sub analyticAt_const) (above_one ha h₁ hs he (by norm_num)) 0
  simpa [sub_nonneg] using h
end GLPrime.Eisen.RealTwist
end
end

-- RealTwist.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open General
open Adjoint (mark weights squareIndicator)
open Rankin (rankinL coefR L2)
open ArithmeticFunction (IsMultiplicative)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
  {ψ : DirichletCharacter ℂ q} (hf : Form N k ξ f)
lemma rank_apply (ψ : DirichletCharacter ℂ q) :
    ⇑(rank hf ψ) =
      LSeries.convolution ((fun n => (squareIndicator n:ℂ) * ψ n)) (coefR ψ k f) := by
  change mark ψ ⇑(sqFun * Periodic.weightFun k f hf) = _
  rw [← ArithmeticFunction.coe_mul,Adjoint.mark_conv]
  rfl
lemma sq_sum (ψ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    LSeriesSummable (fun n => (squareIndicator n:ℂ) * ψ n) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans ?_
  simp only [squareIndicator,ArithmeticFunction.coe_mk]
  split <;> simp
lemma rank_sum (ψ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    LSeriesSummable (rank hf ψ) s := by
  rw [rank_apply]
  exact (sq_sum ψ hs).convolution (Rankin.coef_sum ψ k f hf hs)
lemma rank_value [NeZero q] (ψ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    LSeries (rank hf ψ) s = rankinL ψ k f s := by
  rw [rank_apply,LSeries_convolution' (sq_sum ψ hs) (Rankin.coef_sum ψ k f hf hs),
    Adjoint.sq_series ψ hs,rankinL]
def paired (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ q) :=
  rank hf (1:DirichletCharacter ℂ q) * rank hf ψ
lemma paired_sum (ψ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    LSeriesSummable (paired hf ψ) s := by
  rw [paired,← ArithmeticFunction.coe_mul]
  exact (rank_sum hf 1 hs).convolution (rank_sum hf ψ hs)
lemma paired_value [NeZero q] (ψ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    LSeries (paired hf ψ) s =
      rankinL (1:DirichletCharacter ℂ q) k f s * rankinL ψ k f s := by
  rw [paired,← ArithmeticFunction.coe_mul,LSeries_convolution' (rank_sum hf 1 hs)
    (rank_sum hf ψ hs),rank_value hf _ hs,rank_value hf ψ hs]
end GLPrime.Eisen.RealTwist
end
end

-- RealTwist.Prepare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open General
open Adjoint (mark weights squareIndicator)
open Rankin (rankinL coefR L2)
open ArithmeticFunction (IsMultiplicative)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
  {ψ : DirichletCharacter ℂ q} (hf : Form N k ξ f)
open Complex DirichletCharacter
open Hybrid (peel peel_diff peel_right)
variable {K M : ℕ} [NeZero q]
lemma peel_zero (k U : ℕ) (F : ℂ → ℂ) : peel k U F 0 = 0 := by
  have h : GLPrime.Smooth.Edge.factor (Hybrid.shifts k) 0 = 0 := by
    apply prod_eq_zero (mem_univ (0:Fin 4))
    simp [Hybrid.shifts,Gammaℝ_def]
  rw [Hybrid.peel,h,inv_zero,mul_zero]
lemma one_at (n : ℕ) (α : DirichletCharacter ℂ 1) : α n = 1 := by
  rw [show (n:ZMod 1) = 1 from Subsingleton.elim _ _,map_one]
omit [NeZero q] in
lemma combine_one (ψ : DirichletCharacter ℂ q) (α : DirichletCharacter ℂ 1) :
    Rankin.coefR (combine (α,ψ)) k f = Rankin.coefR ψ k f := by
  ext1 n
  rw [coefR,coefR,combine_nat,one_at,one_mul]
omit [NeZero q] in
lemma same_support (ψ : DirichletCharacter ℂ q) (he : ψ^2=1)
    (d : q ∣ q^3) (n : ℕ) :
    (ψ.changeLevel d ^ 2) n = (ψ^2) n := by
  rw [← map_pow,he,map_one]
  by_cases hu : n.Coprime q
  · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (hu.pow_right 3)),
      MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hu)]
  have hn : ¬ n.Coprime (q^3) := fun h => hu (h.of_dvd_right d)
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hn),
    MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hu)]
lemma eq_of_same [NeZero M] (α : DirichletCharacter ℂ M) (β : DirichletCharacter ℂ q)
    (he : ∀ n : ℕ, α n = β n) (hs : 1 < s.re) : α.LFunction s = β.LFunction s := by
  rw [α.LFunction_eq_LSeries hs,β.LFunction_eq_LSeries hs]
  exact LSeries_congr (fun {n} _ => he n) s
lemma row_square (α : DirichletCharacter ℂ 1) (ψ : DirichletCharacter ℂ q) (he : ψ^2=1)
    (d : q ∣ q^3) (hs : 1 < s.re) :
    rowL α (ψ.changeLevel d ^ 2) s = L2 ψ s := by
  have ht : 1 < (2*s).re := by simp;linarith
  rw [row_LFunction _ _ hs,L2]
  refine eq_of_same _ _ (fun n => ?_) ht
  rw [combine_nat,one_at,one_mul,same_support ψ he]
lemma forward_square (α : DirichletCharacter ℂ 1) (ψ : DirichletCharacter ℂ q) (he : ψ^2=1)
    (d : q ∣ q^3) (ht : Enabled 1 (q^3) 2) (hs : 1 < s.re) :
    forward α (ψ.changeLevel d ^ 2) 2 k f (DM.twist f ψ) s =
      (width (q^3) 2:ℂ) * regularizer 2 s * rankinL ψ k f s := by
  rw [forward,corr_eq α ht,row_square α ψ he d hs,scaled_eq_coef,combine_one,rankinL,mul_assoc]
end GLPrime.Eisen.RealTwist
end
end

-- Compare.Reflected
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open General
open Adjoint (mark weights squareIndicator)
open Rankin (rankinL coefR L2)
open ArithmeticFunction (IsMultiplicative)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
  {ψ : DirichletCharacter ℂ q} (hf : Form N k ξ f)
open Complex DirichletCharacter
open Hybrid (peel peel_diff peel_right)
variable {K M : ℕ} [NeZero q]
def Reflected (k : ℕ) (L : ℂ → ℂ) : Prop :=
  ∃ (U : ℕ) (F : ℂ → ℂ) (D : ℝ → ℂ), 0 < U ∧ Differentiable ℂ F ∧ DirichletRay.Expansion D ∧
    ∀ s : ℝ, 1 < s → F s = archD U k s * regularizer 2 s * L s ∧
      F (1-s) = archD U k s * D s
lemma reflected_aux {ξ₀ : DirichletCharacter ℂ 1} {ν₀ : DirichletCharacter ℂ K}
    (hf : Form (1*K) k (combine (ξ₀,ν₀)) f) (hK : K ∣ q) (hq : 1 < q)
    (he : ψ^2=1) : Reflected k (rankinL ψ k f) := by
  let α := (1 : DirichletCharacter ℂ 1)
  have hM : K*q^2 ∣ q^3 := by
    rw [show q^3 = q*q^2 by ring]
    exact mul_dvd_mul_right hK _
  have hu := Nat.coprime_one_left (q^3)
  have hv := Nat.coprime_one_left (q^3*2)
  have hh : Enabled 1 (q^3) 2 :=
    Or.inr ⟨rfl,one_lt_pow₀ hq (by decide),rfl⟩
  have h₁ := left_source (dvd_trans (dvd_mul_right _ _) hM) hu hf
  have h₂ := right_source ψ hM hu hf
  let d : q ∣ q^3 := dvd_pow_self _ (by decide : 3 ≠ 0)
  let ρ := (ψ.changeLevel d)^2
  obtain ⟨F,ω,hF,_,_,h⟩ := functional (dvd_refl 1) α ρ hv hv h₁ h₂
    isPrimitive_one_level_one hh (by simp)
  let U := 1*(1*(q^3*2))
  let w := (width (q^3) 2:ℂ)
  have hw : w ≠ 0 := by unfold w; exact_mod_cast (width_pos (q^3) 2).ne'
  have hb := expanded_backward hv hv h₁ h₂ α
  refine ⟨U,fun z => F z/w,_,by unfold U;positivity,hF.div_const _,
    (DirichletRay.Expansion.const (ω/w)).mul hb,fun s hs => ?_⟩
  have hs' : 1 < (s:ℂ).re := hs
  dsimp only
  constructor
  · rw [(h s hs').1,forward_square α ψ he d hh hs',div_eq_iff hw]
    unfold U w
    ring
  · rw [(h s hs').2]
    unfold U
    ring
include hf in
theorem reflected (hd : N ∣ q) (hq : 1 < q) (he : ψ^2=1) :
    Reflected k (rankinL ψ k f) := by
  obtain ⟨K,hK⟩ : ∃ K, N = 1*K := ⟨N,(one_mul _).symm⟩
  subst N
  have hK : 0 < K := by simpa using hf.level
  let _ : NeZero K := ⟨hK.ne'⟩
  obtain ⟨⟨ξ₀,ν₀⟩,rfl⟩ := (combine_bijective (Nat.coprime_one_left K)).surjective ξ
  exact reflected_aux hf (by simpa using hd) hq he
end GLPrime.Eisen.RealTwist
end
end

-- GaussFour.Grid
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
abbrev Z := Fin 4 → ℤ
abbrev X := Fin 4 → ℝ
def grid : Z →+ X where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
lemma grid_val (n : Z) (i : Fin 4) : grid n i = n i := rfl
lemma grid_inj : Function.Injective grid := by
  intro m n h
  exact funext (fun i => Int.cast_injective (show (m i:ℝ) = n i from congrFun h i))
theorem sum_sq (ha : 0 < a) (d : ℕ) :
    Summable fun m : Fin d → ℤ => Real.exp (-a * ∑ i, (m i : ℝ)^2) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    rw [← (Fin.consEquiv (n:=d) (fun _ => ℤ)).summable_iff]
    refine ((Registry.Heat.decay_int a ha).mul_of_nonneg ih
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).congr ?_
    rintro ⟨m,n⟩
    simp [Fin.consEquiv,Fin.sum_univ_succ,mul_add,Real.exp_add]
lemma decay (ha : 0 < a) : Summable fun n : Z => Real.exp (-a * ‖grid n‖^2) := by
  apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _ (sum_sq (a:=a/4) (by positivity) 4)
  intro n
  have hu : ∑ i, (n i : ℝ)^2 ≤ 4 * ‖grid n‖^2 := by
    calc
      _ ≤ ∑ _ : Fin 4, ‖grid n‖^2 := by
        apply sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (grid n) i) 2
      _ = _ := by simp
  rw [Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hu ha.le]
end GLPrime.Four
end
end

-- GaussFour.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {B : X ≃L[ℝ] V} {m n : Z} {x y : X}
lemma lower (B : X ≃L[ℝ] V) : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖^2 ≤ ‖B x‖^2 := by
  let C := ‖B.symm.toContinuousLinearMap‖ + 1
  have hp : 0 < C := by unfold C; positivity
  refine ⟨(C^2)⁻¹,by positivity,fun x => ?_⟩
  have hh : ‖x‖ ≤ C * ‖B x‖ := calc
    _ = ‖B.symm.toContinuousLinearMap (B x)‖ := by simp
    _ ≤ _ := (B.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  rw [inv_mul_le_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hh _
lemma decay_map (B : X ≃L[ℝ] V) (ha : 0 < a) :
    Summable fun n : Z => Real.exp (-a * ‖B (grid n)‖^2) := by
  obtain ⟨c,hc,h⟩ := lower B
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
    (decay (a:=a*c) (by positivity))
  intro n
  rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) ha.le
def GaussianBound (f : X → ℂ) := ∃ a : ℝ, 0 < a ∧ ∀ x, ‖f x‖ ≤ Real.exp (-a * ‖x‖^2)
lemma GaussianBound.shift {f : X → ℂ} (h : GaussianBound f) (R : ℝ) :
    ∃ b : Z → ℝ, Summable b ∧
      ∀ n x, ‖x‖ ≤ R → ‖f (x + grid n)‖ ≤ b n := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨_,(decay (a:=a/2) (by positivity)).mul_left (Real.exp (a*R^2)),fun n x hx => ?_⟩
  have hu : ‖grid n‖ ≤ ‖x+grid n‖ + R := by
    simpa using (norm_sub_le (x+grid n) x).trans (add_le_add le_rfl hx)
  have he := pow_le_pow_left₀ (norm_nonneg _) hu 2
  refine (h _).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have ho : ‖grid n‖^2 ≤ 2*‖x+grid n‖^2 + 2*R^2 := by nlinarith [sq_nonneg (‖x+grid n‖ - R)]
  nlinarith [mul_le_mul_of_nonneg_left ho ha.le]
end GLPrime.Four
end
end

-- GaussFour.Period
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
open UnitAddTorus
variable {m n : Z} {x y : X} {f : X → ℂ}
abbrev T := UnitAddTorus (Fin 4)
def torus (x : X) : T := fun i => x i
lemma onto : Function.Surjective torus := by
  intro y
  have hu (i : Fin 4) : ∃ r : ℝ, (r : UnitAddCircle) = y i := QuotientAddGroup.mk_surjective _
  choose x hx using hu
  exact ⟨x,funext hx⟩
lemma quotient : Topology.IsQuotientMap torus := by
  let q : Fin 4 → ℝ → UnitAddCircle := fun _ r => r
  have ho : IsOpenMap torus := IsOpenMap.piMap (f:=q)
    (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  exact ho.isQuotientMap
    (continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)) onto
lemma torus_shift (x : X) (n : Z) : torus (x + grid n) = torus x := by
  ext i
  change ((x i + (n i:ℝ):ℝ) : UnitAddCircle) = ↑(x i)
  rw [AddCircle.coe_add,add_eq_left,AddCircle.coe_eq_zero_iff]
  exact ⟨n i,by simp⟩
lemma shift_of_torus (he : torus x = torus y) : ∃ n, x = y + grid n := by
  have hu (i : Fin 4) : ∃ k : ℤ, (k:ℝ) = x i - y i := by
    have hh : (↑(x i) : UnitAddCircle) = ↑(y i) := congrFun he i
    have hv : ((x i-y i:ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub,hh,sub_self]
    rw [AddCircle.coe_eq_zero_iff] at hv
    simpa using hv
  choose n hn using hu
  exact ⟨n,funext fun i => by rw [Pi.add_apply,grid_val,hn];ring⟩
def periodic (f : X → ℂ) (x : X) := ∑' n : Z, f (x + grid n)
lemma continuous_periodic (hc : Continuous f) (hf : GaussianBound f) : Continuous (periodic f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨b,hb,he⟩ := hf.shift (‖x‖+1)
  have hs : {y : X | ‖y‖ ≤ ‖x‖+1} ∈ 𝓝 x :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (by linarith : ‖x‖ < ‖x‖+1))
  apply ContinuousOn.continuousAt _ hs
  exact continuousOn_tsum (f:=fun n x => f (x+grid n)) (fun _ => by fun_prop) hb he
lemma periodic_eq (f : X → ℂ) (he : torus x = torus y) : periodic f x = periodic f y := by
  obtain ⟨n,rfl⟩ := shift_of_torus he
  simpa only [periodic,show ∀ k : Z, Equiv.addLeft n k = n+k from fun _ => rfl,map_add,add_assoc] using
    (Equiv.addLeft n).tsum_eq (fun m => f (y + grid m))
lemma on_torus (hc : Continuous f) (hf : GaussianBound f) :
    ∃ g : C(T,ℂ), ∀ x, g (torus x) = periodic f x := by
  choose j hj using onto
  let g : T → ℂ := periodic f ∘ j
  have he (x) : g (torus x) = periodic f x := periodic_eq f (hj _)
  have hg : Continuous g := quotient.continuous_iff.mpr
    (show Continuous (g ∘ torus) by rw [show g ∘ torus = periodic f from funext he];exact continuous_periodic hc hf)
  exact ⟨⟨g,hg⟩,he⟩
end GLPrime.Four
end
end

-- GaussFour.Tile
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
open UnitAddTorus
variable {m n : Z} {x y : X} {f : X → ℂ}
def cube (n : Z) : Set X := {x | ∀ i, x i ∈ Ioc (grid n i) (grid n i + 1)}
lemma cube_meas (n : Z) : MeasurableSet (cube n) := by
  rw [cube,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc
lemma cube_iff : x ∈ cube n ↔ (fun i => ⌈x i⌉ - 1) = n := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [sub_eq_iff_eq_add,Int.ceil_eq_iff,Int.cast_add,Int.cast_one,add_sub_cancel_right]
  rfl
lemma cubes : (⋃ n : Z, cube n) = Set.univ := by
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨_,cube_iff.mpr rfl⟩
lemma cube_disjoint : Pairwise (Function.onFun Disjoint cube) := by
  intro m n h
  exact Set.disjoint_left.mpr fun _ hm hn => h ((cube_iff.mp hm).symm.trans (cube_iff.mp hn))
lemma cube_translation (x : X) (n : Z) : x+grid n ∈ cube n ↔ x ∈ cube 0 := by
  unfold cube
  simp only [Set.mem_ofPred_eq,Pi.add_apply,Set.mem_Ioc,map_zero,Pi.zero_apply]
  apply forall_congr'
  intro i
  constructor <;> intro h <;> constructor <;> linarith
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → E}
lemma translated_integral (F : X → E) (n : Z) :
    (∫ x in cube n, F x) = ∫ x in cube 0, F (x+grid n) := by
  rw [← integral_indicator (cube_meas n),← integral_indicator (cube_meas 0),
    ← integral_add_right_eq_self _ (grid n)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases h : x ∈ cube 0
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem ((cube_translation x n).mpr h)]
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt (cube_translation x n).mp h)]
lemma integral_partition (h : Integrable F) :
    HasSum (fun n : Z => ∫ x in cube 0, F (x+grid n)) (∫ x, F x) := by
  have hi : IntegrableOn F (⋃ n : Z, cube n) := h.integrableOn
  have ht := hasSum_integral_iUnion cube_meas cube_disjoint hi
  rw [cubes,setIntegral_univ] at ht
  simp_rw [← translated_integral]
  exact ht
lemma integral_periodic (h : Integrable f) :
    (∫ x in cube 0, periodic f x) = ∫ x, f x := by
  unfold periodic
  have h' (n : Z) : IntegrableOn (fun x => f (x+grid n)) (cube 0) :=
    (h.comp_add_right (grid n)).integrableOn
  rw [← integral_tsum_of_summable_integral_norm h' (integral_partition h.norm).summable]
  exact (integral_partition h).tsum_eq
end GLPrime.Four
end
end

-- GaussFour.Fourier
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
open UnitAddTorus
variable {m n : Z} {x y : X} {f : X → ℂ}
def modulate (f : X → ℂ) (m : Z) (x : X) := mFourier (-m) (torus x) * f x
lemma coefficient_eq (g : C(T,ℂ)) (hg : ∀ x, g (torus x) = periodic f x)
    (m : Z) (h : Integrable (modulate f m)) :
    mFourierCoeff g m = ∫ x, modulate f m x := by
  rw [mFourierCoeff_eq_integral _ _ 0,← integral_periodic h]
  have hc : cube 0 = {x : X | ∀ i, x i ∈ Set.Ioc ((0:X) i) ((0:X) i + 1)} := by
    rw [cube,map_zero]
  rw [← hc]
  apply integral_congr_ae
  filter_upwards with x
  change mFourier (-m) (torus x) * g (torus x) = _
  rw [hg,periodic,← tsum_mul_left,periodic]
  exact tsum_congr fun n => by rw [modulate,torus_shift]
lemma wave_zero (m : Z) : mFourier m (torus 0) = 1 := by
  simp [mFourier,torus]
lemma poisson (hc : Continuous f) (hf : GaussianBound f)
    (hi : ∀ m, Integrable (modulate f m))
    (hs : Summable fun m => ∫ x, modulate f m x) :
    (∑' n : Z, f (grid n)) = ∑' m, ∫ x, modulate f m x := by
  obtain ⟨g,hg⟩ := on_torus hc hf
  have he : mFourierCoeff g = fun m => ∫ x, modulate f m x :=
    funext (fun m => coefficient_eq g hg _ (hi m))
  have hp := (hasSum_mFourier_series_apply_of_summable (f:=g) (he.symm ▸ hs) (torus 0)).tsum_eq
  rw [hg] at hp
  simpa only [he,wave_zero,smul_eq_mul,mul_one,periodic,zero_add] using hp.symm
end GLPrime.Four
end
end

-- GaussFour.Mass
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
open UnitAddTorus
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {B D : X ≃L[ℝ] V} {m n : Z} {x y : X}
def Mass (B : X ≃L[ℝ] V) (c : ℝ) :=
  ∀ f : V → ℂ, (∫ x : X, f (B x)) = c * (∫ v, f v)
open MeasureTheory.Measure in
lemma mass_exists (B : X ≃L[ℝ] V) : ∃ c : ℝ, 0 < c ∧ Mass B c := by
  let c := addHaarScalarFactor ((volume:Measure X).map B) volume
  have hc : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure ..
  have hm : (volume:Measure X).map B = c • volume := isAddLeftInvariant_eq_smul ..
  refine ⟨c,hc,fun f => ?_⟩
  have hme : MeasurableEmbedding (B : X → V) := B.toHomeomorph.measurableEmbedding
  rw [← hme.integral_map,hm,integral_smul_nnreal_measure]
  rfl
def gauss (v : V) := Complex.exp (- (π:ℂ) * ‖v‖^2)
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma gauss_norm (v : V) : ‖gauss v‖ = Real.exp (-π * ‖v‖^2) := by
  rw [gauss,Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma gauss_ne (v : V) : gauss v ≠ 0 := Complex.exp_ne_zero _
lemma gauss_bound (B : X ≃L[ℝ] V) : GaussianBound (gauss ∘ B) := by
  obtain ⟨c,hc,h⟩ := lower B
  refine ⟨π*c,by positivity,fun x => ?_⟩
  rw [Function.comp_apply,gauss_norm,Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) Real.pi_pos.le
lemma gauss_sum (B : X ≃L[ℝ] V) : Summable fun n : Z => gauss (B (grid n)) := by
  apply Summable.of_norm
  simpa only [gauss_norm] using decay_map B Real.pi_pos
lemma fourier_gauss (v : V) : 𝓕 (gauss : V → ℂ) v = gauss v := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold gauss
  rw [fourier_gaussian_innerProductSpace
    (show 0 < (π:ℂ).re from Real.pi_pos),div_self hp,Complex.one_cpow,one_mul]
  congr 1
  field_simp
end GLPrime.Four
end
end

-- GaussFour.Transform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
open UnitAddTorus
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {B D : X ≃L[ℝ] V} {m n : Z} {x y : X}
def Paired (B D : X ≃L[ℝ] V) :=
  ∀ x y, ⟪B x, D y⟫_ℝ = ∑ i, x i * y i
lemma wave_formula (x : X) (n : Z) :
    mFourier (-n) (torus x) =
      Complex.exp (↑(-2*π*(∑ i, x i * grid n i)) * Complex.I) := by
  simp only [mFourier,ContinuousMap.coe_mk,torus,Pi.neg_apply,fourier_coe_apply,
    Complex.ofReal_one,div_one,← Complex.exp_sum,grid_val]
  congr 1
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  ring
lemma transform (h : Paired B D) (hc : Mass B c) (n : Z) :
    ∫ x, modulate (gauss ∘ B) n x = c * gauss (D (grid n)) := by
  rw [← fourier_gauss,Real.fourier_eq',← hc]
  apply integral_congr_ae
  filter_upwards with x
  rw [modulate,wave_formula,Function.comp_apply,h,smul_eq_mul]
theorem paired_poisson (h : Paired B D) (hp : 0 < c) (hc : Mass B c) :
    (∑' n : Z, gauss (B (grid n))) = c * (∑' n : Z, gauss (D (grid n))) := by
  have hi (m) : Integrable (modulate (gauss ∘ B) m) := by
    by_contra hf
    have he := transform h hc m
    rw [integral_undef hf] at he
    exact (mul_ne_zero (by exact_mod_cast hp.ne') (gauss_ne _)) he.symm
  have hs : Summable fun m => ∫ x, modulate (gauss ∘ B) m x := by
    simp_rw [transform h hc]
    exact (gauss_sum D).mul_left (c:ℂ)
  have ht := poisson (f:=gauss ∘ B) (by unfold gauss; fun_prop) (gauss_bound B) hi hs
  simp_rw [transform h hc,tsum_mul_left] at ht
  exact ht
end GLPrime.Four
end
end

-- GaussFour.Dual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B D : X ≃L[ℝ] V} {m n : Z} {x y : X}
lemma dual_point (B : X ≃L[ℝ] V) (y : X) :
    ∃ v : V, ∀ x, ⟪B x, v⟫_ℝ = ∑ i, x i * y i := by
  let l : V →L[ℝ] ℝ :=
    { toFun v := ∑ i, B.symm v i * y i
      map_add' a b := by simp [add_mul,sum_add_distrib]
      map_smul' r a := by simp [mul_assoc,Finset.mul_sum]
      cont := by fun_prop }
  refine ⟨(InnerProductSpace.toDual ℝ V).symm l,fun x => ?_⟩
  rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
  change (∑ i, B.symm (B x) i * y i) = _
  rw [B.symm_apply_apply]
lemma inner_ext (B : X ≃L[ℝ] V) {u v : V}
    (h : ∀ x, ⟪B x, u⟫_ℝ = ⟪B x, v⟫_ℝ) : u = v :=
  ext_inner_left ℝ (B.surjective.forall.mpr h)
lemma dual (B : X ≃L[ℝ] V) : ∃ D, Paired B D := by
  choose d hd using dual_point B
  let L : X →ₗ[ℝ] V :=
    { toFun := d
      map_add' x y := inner_ext B fun z => by
        rw [inner_add_right,hd,hd,hd]
        simp [mul_add,sum_add_distrib]
      map_smul' r x := inner_ext B fun z => by
        simp only [RingHom.id_apply,real_inner_smul_right,hd,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  have hi : Function.Injective L := by
    intro x y he
    change d x = d y at he
    ext i
    have ht := hd x (Pi.single i 1)
    rw [he,hd] at ht
    simpa [Pi.single_apply] using ht.symm
  refine ⟨(L.linearEquivOfInjective hi B.toLinearEquiv.finrank_eq).toContinuousLinearEquiv,?_⟩
  exact fun x y => hd y x
end GLPrime.Four
end
end

-- GaussFour.Plane
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
abbrev Plane := EuclideanSpace ℂ (Fin 2)
abbrev Frame := X ≃L[ℝ] Plane
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
def stretch (z : Fin 2 → ℂ) (v : Plane) : Plane := WithLp.toLp 2 (fun i => z i * v i)
lemma stretch_apply (z : Fin 2 → ℂ) (v : Plane) (i : Fin 2) :
    stretch z v i = z i * v i := rfl
def diagonal (z : Fin 2 → ℂ) (hz : ∀ i, z i ≠ 0) : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := stretch z
      invFun := stretch (fun i => (z i)⁻¹)
      map_add' := fun x y => by ext i; simp [stretch_apply,mul_add]
      map_smul' := fun r x => by ext i; simp [stretch_apply,mul_left_comm]
      left_inv := fun x => by ext i; simp [stretch_apply,inv_mul_cancel_left₀ (hz i)]
      right_inv := fun x => by ext i; simp [stretch_apply,mul_inv_cancel_left₀ (hz i)] }
lemma diagonal_apply (z : Fin 2 → ℂ) (hz : ∀ i, z i ≠ 0) (v : Plane) (i : Fin 2) :
    diagonal z hz v i = z i * v i := rfl
lemma stretch_adjoint (z : Fin 2 → ℂ) (u v : Plane) :
    ⟪stretch z u,v⟫_ℝ = ⟪u,stretch (fun i => conj (z i)) v⟫_ℝ := by
  simp only [real_inner_eq_re_inner ℂ,PiLp.inner_apply,RCLike.inner_apply,stretch_apply,
    map_mul,mul_assoc,mul_left_comm,mul_comm]
lemma plane_norm (v : Plane) : ‖v‖^2 = ‖v 0‖^2 + ‖v 1‖^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
lemma plane_rank : Module.finrank ℝ Plane = 4 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ Plane]
  simp [Plane]
end GLPrime.Four
end
end

-- GaussFour.Commutator
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
abbrev Auto := Plane ≃L[ℝ] Plane
open MeasureTheory.Measure in
lemma linear_factor (A : Auto) : ∃ c : ℝ, 0 < c ∧
    ∀ f : Plane → ℂ, (∫ x, f (A x)) = c * ∫ v, f v := by
  let c := addHaarScalarFactor ((volume:Measure Plane).map A) volume
  have hc : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure ..
  have hm : (volume:Measure Plane).map A = c • volume := isAddLeftInvariant_eq_smul ..
  refine ⟨c,hc,fun f => ?_⟩
  have hme : MeasurableEmbedding (A : Plane → Plane) := A.toHomeomorph.measurableEmbedding
  rw [← hme.integral_map,hm,integral_smul_nnreal_measure]
  rfl
lemma commutator (S U R : Auto) (he : ∀ v, R (U (S v)) = S (U v)) (f : Plane → ℂ) :
    (∫ x, f (R x)) = ∫ x, f x := by
  obtain ⟨c,hc,hS⟩ := linear_factor S
  obtain ⟨d,hd,hU⟩ := linear_factor U
  have ht : (∫ v, f (R (U (S v)))) = ∫ v, f (S (U v)) := by simp only [he]
  rw [hS (fun v => f (R (U v))), hU (fun v => f (R v)),hU (fun v => f (S v)),hS,
    mul_left_comm (d:ℂ)] at ht
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne') (mul_left_cancel₀ (by exact_mod_cast hc.ne') ht)
def swapPlane : Auto :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 (fun i => x (Fin.rev i))
      invFun := fun x => WithLp.toLp 2 (fun i => x (Fin.rev i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp }
lemma swap_zero (u : Plane) : swapPlane u 0 = u 1 := rfl
lemma swap_one (u : Plane) : swapPlane u 1 = u 0 := rfl
end GLPrime.Four
end
end

-- GaussFour.Flow
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open scoped Matrix
open Real (exp sqrt)
def flow (r : ℝ) : Auto :=
  diagonal ![(exp (r/2):ℂ),↑(exp (-r/2))] (by
    intro i;fin_cases i <;> simp [Real.exp_ne_zero])
lemma flow0 (r : ℝ) (v : Plane) : flow r v 0 = (exp (r/2):ℂ) * v 0 := rfl
lemma flow1 (r : ℝ) (v : Plane) : flow r v 1 = (exp (-r/2):ℂ) * v 1 := rfl
lemma flow_integral (r : ℝ) (f : Plane → ℂ) :
    (∫ x, f (flow r x)) = ∫ x, f x := by
  let S := diagonal ![(exp (r/2):ℂ),1] (by intro i;fin_cases i <;> simp [Real.exp_ne_zero])
  refine commutator S swapPlane _ ?_ f
  intro v
  ext i
  fin_cases i
  · change flow r (swapPlane (S v)) 0 = S (swapPlane v) 0
    rw [flow0,swap_zero]
    simp [S,diagonal_apply,swap_zero]
  change flow r (swapPlane (S v)) 1 = S (swapPlane v) 1
  rw [flow1,swap_one]
  simp [S,diagonal_apply,swap_one,neg_div,Real.exp_neg,inv_mul_cancel_left₀,
    Real.exp_ne_zero]
def scale (t : ℝ) (ht : 0 < t) : Auto :=
  diagonal (fun _ => (√t:ℂ)) (fun _ => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne')
lemma scale_apply (ht : 0 < t) (v : Plane) : scale t ht v = √t • v := by
  ext i
  rw [scale,diagonal_apply,PiLp.smul_apply,Complex.real_smul]
lemma scale_integral (ht : 0 < t) (f : Plane → ℂ) :
    (∫ v, f (scale t ht v)) = ((t:ℂ)^2)⁻¹ * ∫ v, f v := by
  simp_rw [scale_apply]
  rw [Measure.integral_comp_smul_of_nonneg volume f _ (hR:=Real.sqrt_nonneg _),plane_rank,
    show (√t)^4 = t^2 by rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt ht.le],
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
end GLPrime.Four
end
end

-- GaussFour.Coordinates
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
lemma flow_pair (r : ℝ) (u v : Plane) :
    ⟪flow r u,flow (-r) v⟫_ℝ = ⟪u,v⟫_ℝ := by
  simp only [real_inner_eq_re_inner ℂ,PiLp.inner_apply,Fin.sum_univ_two,flow0,flow1,
    RCLike.inner_apply,map_mul,Complex.conj_ofReal,neg_neg,neg_div,Real.exp_neg,Complex.ofReal_inv,map_inv₀]
  have h : (exp (r/2):ℂ) ≠ 0 := by simp
  congr 1 <;> field_simp <;> ring
lemma scale_pair (ht : 0 < t) (u v : Plane) :
    ⟪scale t ht u,scale t⁻¹ (inv_pos.mpr ht) v⟫_ℝ = ⟪u,v⟫_ℝ := by
  rw [scale_apply,scale_apply,real_inner_smul_left,real_inner_smul_right,Real.sqrt_inv,
    mul_inv_cancel_left₀ (Real.sqrt_pos.mpr ht).ne']
def adjusted (B : Frame) (r t : ℝ) (ht : 0 < t) :=
  (B.trans (flow r)).trans (scale t ht)
lemma Paired.adjust (hd : Paired B D) (r : ℝ) (ht : 0 < t) :
    Paired (adjusted B r t ht) (adjusted D (-r) t⁻¹ (inv_pos.mpr ht)) := by
  intro x y
  simp only [adjusted,ContinuousLinearEquiv.trans_apply,scale_pair,flow_pair,hd x y]
lemma Mass.adjust (h : Mass B c) (r : ℝ) (ht : 0 < t) : Mass (adjusted B r t ht) (c/t^2) := by
  intro f
  change (∫ x, f (scale t ht (flow r (B x)))) = _
  rw [h (fun v => f (scale t ht (flow r v))),flow_integral r (fun v => f (scale t ht v)),
    scale_integral ht,Complex.ofReal_div,Complex.ofReal_pow,div_eq_mul_inv,mul_assoc]
theorem adjusted_poisson (hd : Paired B D) (hp : 0 < c) (h : Mass B c) (r : ℝ) (ht : 0 < t) :
    (∑' n : Z, gauss (adjusted B r t ht (grid n))) =
      (↑(c/t^2):ℂ) * ∑' n : Z, gauss (adjusted D (-r) t⁻¹ (inv_pos.mpr ht) (grid n)) :=
  paired_poisson (hd.adjust r ht) (by positivity) (h.adjust r ht)
end GLPrime.Four
end
end

-- GaussFour.Theta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
def quad (r : ℝ) (v : Plane) := exp r * ‖v 0‖^2 + exp (-r) * ‖v 1‖^2
def pulse (t r : ℝ) (v : Plane) := exp (-π*t*quad r v)
def theta (B : Frame) (t r : ℝ) := ∑' n : Z, pulse t r (B (grid n))
lemma flow_norm (r : ℝ) (v : Plane) : ‖flow r v‖^2 = quad r v := by
  rw [plane_norm,flow0,flow1,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _),
    mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,quad]
  norm_num
  ring_nf
lemma gauss_adjust (B : Frame) (r : ℝ) (ht : 0 < t) (n : Z) :
    gauss (adjusted B r t ht (grid n)) = pulse t r (B (grid n)) := by
  rw [adjusted,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.trans_apply,
    scale_apply,gauss,← Complex.ofReal_pow,norm_smul,mul_pow,flow_norm,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht.le,pulse,Complex.ofReal_exp]
  push_cast
  congr 1
  ring
theorem theta_transform (hd : Paired B D) (hp : 0 < c) (h : Mass B c) (r : ℝ) (ht : 0 < t) :
    theta B t r = (c/t^2) * theta D t⁻¹ (-r) := by
  have he := adjusted_poisson hd hp h r ht
  simp_rw [gauss_adjust,← Complex.ofReal_tsum,← Complex.ofReal_mul,Complex.ofReal_inj] at he
  exact he
end GLPrime.Four
end
end

-- GaussFour.Bounds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
abbrev Z' := {n : Z // n ≠ 0}
lemma grid_min (hn : n ≠ 0) : 1 ≤ ‖grid n‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hh : 1 ≤ |(n i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact hh.trans (norm_le_pi_norm (grid n) i)
lemma quad_lower (hr : |r| ≤ R) (v : Plane) : exp (-R) * ‖v‖^2 ≤ quad r v := by
  rw [plane_norm,mul_add,quad]
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hl) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hu)) (sq_nonneg _))
lemma pulse_pos (t r : ℝ) (v : Plane) : 0 < pulse t r v := Real.exp_pos _
lemma pulse_bound (ha : 0 < a) (ht : a ≤ t) (hr : |r| ≤ R) (v : Plane) :
    pulse t r v ≤ exp (-(π*a*exp (-R))*‖v‖^2) := by
  rw [pulse,Real.exp_le_exp,neg_mul,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc (π*a)]
  exact mul_le_mul (by gcongr) (quad_lower hr _) (by positivity) (by have := ha.trans_le ht; positivity)
lemma pulse_summable (B : Frame) (ht : 0 < t) (r : ℝ) :
    Summable fun n : Z => pulse t r (B (grid n)) :=
  Summable.of_nonneg_of_le (fun n => (pulse_pos ..).le) (fun n => pulse_bound ht le_rfl le_rfl _)
    (decay_map B (by positivity))
lemma theta_tail (B : Frame) (ht : 0 < t) (r : ℝ) :
    theta B t r - 1 = ∑' n : Z', pulse t r (B (grid n.val)) := by
  have h := (pulse_summable B ht r).sum_add_tsum_compl (s:={0})
  have e : pulse t r (B (grid 0)) = 1 := by simp [pulse,quad]
  have hu : (↑({0}:Finset Z):Set Z)ᶜ = {x | x ≠ 0} := by ext x; simp
  rw [hu,Finset.sum_singleton,e] at h
  exact sub_eq_iff_eq_add.mpr ((add_comm _ _).trans h).symm
lemma pulse_continuous (v : Plane) :
    Continuous fun p : ℝ × ℝ => pulse p.1 p.2 v := by unfold pulse quad; fun_prop
set_option maxHeartbeats 600000 in
theorem theta_continuous (B : Frame) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun x : ℝ × ℝ => theta B x.1 x.2) p := by
  let U := {x : ℝ × ℝ | p.1/2 < x.1 ∧ |x.2| < |p.2|+1}
  have hu : U ∈ 𝓝 p :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_snd.abs continuous_const)).mem_nhds
        ⟨half_lt_self hp,lt_add_one |p.2|⟩
  have ha : 0 < p.1/2 := half_pos hp
  refine ContinuousOn.continuousAt (s:=U) ?_ hu
  refine continuousOn_tsum (f:=fun n (x : ℝ × ℝ) => pulse x.1 x.2 (B (grid n)))
    (fun n => (pulse_continuous _).continuousOn)
    (decay_map B (a:=π*(p.1/2)*exp (-(|p.2|+1))) (by positivity)) ?_
  intro n x hx
  rw [Real.norm_eq_abs,abs_of_pos (pulse_pos ..)]
  exact pulse_bound ha hx.1.le hx.2.le _
end GLPrime.Four
end
end

-- GaussFour.Fast
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
lemma min_image (B : Frame) : ∃ c : ℝ, 0 < c ∧ ∀ n : Z', c ≤ ‖B (grid n.val)‖^2 := by
  obtain ⟨c,hc,h⟩ := lower B
  refine ⟨c,hc,fun n => le_trans ?_ (h _)⟩
  exact le_mul_of_one_le_right hc.le (one_le_pow₀ (grid_min n.property))
lemma pulse_fast (hc : 0 < c) (hv : c ≤ ‖v‖^2) (ht : 2 ≤ t) (hr : |r| ≤ R) :
    pulse t r v ≤ exp (-(π*exp (-R)*c/2)*t) * exp (-(π*exp (-R))*‖v‖^2) := by
  have ht' : 0 < t := by linarith
  refine (pulse_bound ht' le_rfl hr _).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have he : c * t/2 + ‖v‖^2 ≤ t * ‖v‖^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hv ht'.le, mul_le_mul_of_nonneg_right ht (sq_nonneg ‖v‖)]
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ π * exp (-R) by positivity)]
theorem theta_fast (B : Frame) (R : ℝ) :
    ∃ a C : ℝ, 0 < a ∧ ∀ t r : ℝ, 2 ≤ t → |r| ≤ R →
    |theta B t r - 1| ≤ C * exp (-a * t) := by
  obtain ⟨c,hc,h⟩ := min_image B
  let a := π*exp (-R)*c/2
  let b := π*exp (-R)
  let f := fun n : Z' => exp (-b*‖B (grid n.val)‖^2)
  have he : Summable f := (decay_map B (a:=b) (by unfold b;positivity)).subtype _
  refine ⟨a,∑' n, f n,by unfold a;positivity,fun t r ht hr => ?_⟩
  have ht' : 0 < t := by linarith
  rw [theta_tail B ht',abs_of_nonneg (tsum_nonneg (fun _ => (pulse_pos ..).le)),
    mul_comm,← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n => pulse_fast hc (h n) ht hr)
    ((pulse_summable B ht' r).subtype _) (he.mul_left _)
end GLPrime.Four
end
end

-- GaussFour.Average
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
open Asymptotics
def avg (B : Frame) (R t : ℝ) := ∫ r in (0 : ℝ)..R, theta B t r
lemma theta_continuous_r (B : Frame) (ht : 0 < t) : Continuous (theta B t) :=
  continuous_iff_continuousAt.mpr fun r =>
    (theta_continuous B (p:=(t,r)) ht).comp (continuousAt_const.prodMk continuousAt_id)
lemma avg_continuous (B : Frame) (R : ℝ) : ContinuousOn (avg B R) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun x : Set.Ioi (0:ℝ) => theta B x.val)
  refine continuous_iff_continuousAt.mpr fun p => ?_
  exact (theta_continuous B (p:=(p.1.val,p.2)) p.1.property).comp
    (f:=fun q : Set.Ioi (0:ℝ) × ℝ => (q.1.val,q.2))
    ((continuous_subtype_val.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd)
lemma avg_tail (B : Frame) (R : ℝ) (ht : 0 < t) :
    avg B R t - R = ∫ r in (0:ℝ)..R, theta B t r - 1 := by
  rw [intervalIntegral.integral_sub ((theta_continuous_r B ht).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const]
  simp [avg]
theorem avg_fast (B : Frame) (hR : 0 < R) (s : ℝ) :
    (fun t => (avg B R t:ℂ) - R) =O[atTop] (fun t : ℝ => t ^ s) := by
  obtain ⟨a,C,ha,h⟩ := theta_fast B R
  refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop ha s).isBigO
  refine isBigO_iff.mpr ⟨C*R,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  change ‖(avg B R t:ℂ) - R‖ ≤ C * R * ‖exp (-a*t)‖
  rw [← Complex.ofReal_sub,Complex.norm_real,avg_tail B R (by linarith),Real.norm_eq_abs (exp _),
    abs_of_pos (Real.exp_pos _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C*exp (-a*t)) ?_).trans ?_
  · intro r hr
    rw [Set.uIoc_of_le hR.le] at hr
    rw [Real.norm_eq_abs]
    exact h t r ht ((abs_of_pos hr.1).le.trans hr.2)
  · rw [sub_zero,abs_of_pos hR]; exact le_of_eq (by ring)
end GLPrime.Four
end
end

-- UnitFlow.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
variable {α : Fin 2 → ℂ}
def Step (α : Fin 2 → ℂ) (R : ℝ) : Prop :=
  ‖α 0‖^2 = exp R ∧ ‖α 1‖^2 = exp (-R)
lemma Step.nonzero (h : Step α R) (i : Fin 2) : α i ≠ 0 := by
  intro he
  fin_cases i
  · have hu := h.1
    simp [show α 0 = 0 from he, (Real.exp_pos R).ne] at hu
  · have hu := h.2
    simp [show α 1 = 0 from he, (Real.exp_pos (-R)).ne] at hu
lemma Step.conj (h : Step α R) : Step (fun i => conj (α i)) R := by
  simpa [Step] using h
def Stable (B : Frame) (α : Fin 2 → ℂ) : Prop :=
  ∀ l : ℤ, ∀ n : Z, ∃ m : Z, B (grid m) = stretch (fun i => α i ^ l) (B (grid n))
lemma single_coord (v : Plane) (h : Paired B D) (i : Fin 4) :
    ⟪B (grid (Pi.single i 1)),v⟫_ℝ = D.symm v i := by
  have he := h (grid (Pi.single i 1)) (D.symm v)
  simpa [grid_val,Pi.single_apply] using he
lemma Stable.dual (h : Stable B α) (hd : Paired B D) :
    Stable D (fun i => conj (α i)) := by
  intro l n
  choose m hm using h l
  let u := stretch (fun i => conj (α i) ^ l) (D (grid n))
  refine ⟨fun i => ∑ j, m (Pi.single i 1) j * n j,?_⟩
  change D _ = u
  apply D.symm.injective
  rw [D.symm_apply_apply]
  ext i
  rw [← single_coord _ hd]
  have hu : u = stretch (fun i => conj (α i ^ l)) (D (grid n)) := by
    simp only [u,map_zpow₀]
  rw [hu,← stretch_adjoint,← hm,hd]
  simp [grid_val]
end GLPrime.Four
end
end

-- UnitFlow.Translate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
variable {α : Fin 2 → ℂ}
def Stable.move (h : Stable B α) (l : ℤ) (n : Z) := (h l n).choose
lemma Stable.eval (h : Stable B α) (l : ℤ) (n : Z) :
    B (grid (h.move l n)) = stretch (fun i => α i ^ l) (B (grid n)) :=
  (h l n).choose_spec
lemma Stable.move_zero (h : Stable B α) (n : Z) : h.move 0 n = n := by
  apply grid_inj
  apply B.injective
  rw [h.eval]
  ext i
  simp [stretch_apply]
lemma Stable.move_add (h : Stable B α) (hs : Step α R) (l m : ℤ) (n : Z) :
    h.move (l + m) n = h.move l (h.move m n) := by
  apply grid_inj
  apply B.injective
  rw [h.eval,h.eval,h.eval]
  ext i
  simp only [stretch_apply,zpow_add₀ (hs.nonzero _),mul_assoc]
def Stable.shift (h : Stable B α) (hs : Step α R) (l : ℤ) : Z ≃ Z where
  toFun := h.move l
  invFun := h.move (-l)
  left_inv n := by rw [← h.move_add hs,neg_add_cancel,h.move_zero]
  right_inv n := by rw [← h.move_add hs,add_neg_cancel,h.move_zero]
lemma exp_imul (r : ℝ) (l : ℤ) : exp (l*r) = exp r ^ l := by
  rw [mul_comm,Real.exp_mul,Real.rpow_intCast]
lemma Step.pow (hs : Step α R) (l : ℤ) :
    Step (fun i => α i ^ l) (l*R) := by
  unfold Step
  rw [norm_zpow,norm_zpow,← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,
    mul_comm l,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,hs.1,hs.2,← exp_imul,
    ← exp_imul,mul_neg]
  exact ⟨rfl,rfl⟩
lemma quad_stretch (hs : Step α R) (r : ℝ) (v : Plane) :
    quad r (stretch α v) = quad (r+R) v := by
  simp only [quad,stretch_apply,norm_mul,mul_pow,hs.1,hs.2,neg_add,Real.exp_add,mul_assoc]
lemma Stable.quad_move (h : Stable B α) (hs : Step α R) (l : ℤ) (n : Z) (r : ℝ) :
    quad r (B (grid (h.move l n))) = quad (r+l*R) (B (grid n)) := by
  rw [h.eval,quad_stretch (hs.pow _)]
end GLPrime.Four
end
end

-- UnitFlow.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
variable {α : Fin 2 → ℂ}
lemma theta_periodic (h : Stable B α) (hs : Step α R) (t r : ℝ) :
    theta B t (r+R) = theta B t r := by
  unfold theta
  rw [← (h.shift hs 1).tsum_eq (fun n => pulse t r (B (grid n)))]
  refine tsum_congr fun n => ?_
  change pulse t (r+R) _ = pulse t r (B (grid (h.move 1 n)))
  simp only [pulse,h.quad_move hs,Int.cast_one,one_mul]
lemma avg_transform (h : Stable B α) (hs : Step α R) (hd : Paired B D)
    (hc : 0 < c) (hm : Mass B c) (ht : 0 < t) :
    avg B R (1/t) = c * t^2 * avg D R t := by
  have hu (r : ℝ) : theta B (1/t) r = c * t^2 * theta D t (R-r) := by
    rw [theta_transform hd hc hm _ (one_div_pos.mpr ht), one_div, inv_inv, inv_pow, div_inv_eq_mul,
      sub_eq_neg_add,theta_periodic (h.dual hd) hs.conj]
  unfold avg
  simp_rw [hu]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left,
    sub_self,sub_zero]
def thetaPair (h : Stable B α) (hs : Step α R) (hr : 0 < R) (hd : Paired B D)
    (hc : 0 < c) (hm : Mass B c) : WeakFEPair ℂ where
  f := Complex.ofReal ∘ avg B R
  g := Complex.ofReal ∘ avg D R
  hf_int := (Complex.continuous_ofReal.comp_continuousOn (avg_continuous B R)).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn (avg_continuous D R)).locallyIntegrableOn
    measurableSet_Ioi
  k := 2
  ε := c
  f₀ := R
  g₀ := R
  hk := by norm_num
  hε := by exact_mod_cast hc.ne'
  h_feq t ht := by
    simp only [Function.comp_apply,avg_transform h hs hd hc hm (show 0 < t from ht)]
    simp
  hf_top := avg_fast B hr
  hg_top := avg_fast D hr
end GLPrime.Four
end
end

-- UnitFlow.Axis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
variable {α : Fin 2 → ℂ}
lemma Stable.move_ne (h : Stable B α) (hs : Step α R) (l : ℤ) (hn : n ≠ 0) :
    h.move l n ≠ 0 := by
  intro he
  have hh := (h.shift hs l).injective
  apply hn
  apply hh
  change h.move l n = h.move l 0
  rw [he]
  apply grid_inj
  apply B.injective
  rw [h.eval]
  ext j
  simp [stretch_apply]
lemma shrink (hR : 0 < R) (hc : 0 < c) (b : ℝ) : ∃ l : ℤ, exp (-(l*R)) * b < c := by
  obtain ⟨l,hl⟩ := exists_int_gt (b/c/R)
  refine ⟨l,?_⟩
  rw [Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
  exact (div_lt_iff₀ hc).mp (((div_lt_iff₀ hR).mp hl).trans_le
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)))
lemma no_axis (hR : 0 < R) (hc : 0 < c) (h : ∀ l : ℤ, c ≤ quad (l*R) v) :
    v 0 ≠ 0 ∧ v 1 ≠ 0 := by
  constructor
  · intro hz
    obtain ⟨l,hl⟩ := shrink hR hc (‖v 1‖^2)
    exact hl.not_ge (by simpa [quad,hz] using h l)
  · intro hz
    obtain ⟨l,hl⟩ := shrink hR hc (‖v 0‖^2)
    exact hl.not_ge (by simpa [quad,hz,neg_mul] using h (-l))
lemma Stable.regular (h : Stable B α) (hs : Step α R) (hR : 0 < R) {n : Z} (hn : n ≠ 0) :
    B (grid n) 0 ≠ 0 ∧ B (grid n) 1 ≠ 0 := by
  obtain ⟨c,hc,hc'⟩ := min_image B
  refine no_axis hR hc fun l => ?_
  have he := hc' ⟨_,h.move_ne hs l hn⟩
  have hu := h.quad_move hs l n 0
  rw [zero_add] at hu
  rw [← hu]
  simpa [quad,plane_norm] using he
end GLPrime.Four
end
end

end Ogp01AnglesTypicalProof
