import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalTwistEntries
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book040RealPoint.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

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
open Ogp01AnglesFixedProof.GLPrime.Eisen hiding corr
open Ogp01AnglesFixedProof.GLPrime.Eisen.General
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
open Ogp01AnglesFixedProof.GLPrime.Eisen hiding corr
open Ogp01AnglesFixedProof.GLPrime.Eisen.General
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
open Ogp01AnglesFixedProof.GLPrime.Eisen hiding corr
open Ogp01AnglesFixedProof.GLPrime.Eisen.General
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
end GLPrime.Eisen.RealTwist
end
end

-- RealTwist.Factors
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
open Ogp01AnglesFixedProof.GLPrime.Eisen hiding corr
open Ogp01AnglesFixedProof.GLPrime.Eisen.General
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
end GLPrime.Eisen.RealTwist
end
end

-- RealTwist.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
open Ogp01AnglesFixedProof.GLPrime.Eisen hiding corr
open Ogp01AnglesFixedProof.GLPrime.Eisen.General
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
open Ogp01AnglesFixedProof.GLPrime.Eisen hiding corr
open Ogp01AnglesFixedProof.GLPrime.Eisen.General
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
variable {K M : ℕ} [NeZero q]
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
open Ogp01AnglesFixedProof.GLPrime.Eisen hiding corr
open Ogp01AnglesFixedProof.GLPrime.Eisen.General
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
end GLPrime.Four
end
end

end DeltaShadowAngles
