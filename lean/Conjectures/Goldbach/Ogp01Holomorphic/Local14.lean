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
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Lib.ClassField.Places.DecompositionCompletion
import Lib.General.Geometry.GaloisCovers
import Lib.PadicHodge.PeriodRings.Ainf
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- RealPoint.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
open OGP.Model OGP.Gain.Pairs GLPrime.Eisen.Quartic.Mertens
lemma entry_bound (hp' : 0 < A) (hv : ∀ p, ‖a p‖ ≤ A) (hx : 0 < X) (hl : 1 ≤ log X) (n : ℕ) :
    |(LSeries.term (selected a) (abscissa X:ℂ) n).re - approx a X n| ≤
      A*(exp 1/log X) * weight (abscissa X) n := by
  have ha := hp'
  have hh := zero_lt_one.trans_le hl
  by_cases hn : n.Prime
  · have hp : (0:ℝ) < n := by exact_mod_cast hn.pos
    have he : (LSeries.term (selected a) (abscissa X:ℂ) n).re = (a n).re/(n:ℝ)^abscissa X := by
      rw [LSeries.term_of_ne_zero hn.ne_zero,selected,ite_eq_left hn,← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow hp.le,Complex.div_ofReal_re]
    have hi : approx a X n =
        (a n).re * (if (n:ℝ) ≤ X then (1:ℝ)/n else 0) := by
      simp [Mertens.approx,mem_primes hx.le,hn,mul_ite,div_eq_mul_inv]
    rw [he,hi,div_eq_mul_one_div (a n).re,← mul_sub,abs_mul,weight,
      ArithmeticFunction.vonMangoldt_apply_prime hn,mul_assoc]
    exact mul_le_mul ((Complex.abs_re_le_norm _).trans (hv n))
      (discrepancy hp hx hl (by exact_mod_cast hn.one_le)) (abs_nonneg _) ha.le
  have he : LSeries.term (selected a) (abscissa X:ℂ) n = 0 := by
    by_cases h : n = 0
    · simp [h]
    rw [LSeries.term_of_ne_zero h,selected,ite_eq_right hn,zero_div]
  rw [he,Mertens.approx,ite_eq_right (fun h => hn ((mem_primes hx.le).mp h).1),Complex.zero_re,
    sub_zero,abs_zero]
  exact mul_nonneg (by positivity) (weight_nn _ _)
lemma approximate (hp' : 0 < A) (hv : ∀ p, ‖a p‖ ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      |(LSeries (selected a) (abscissa X:ℂ)).re - unionMass (fun n => (a n).re) (primes X)| ≤ C := by
  obtain ⟨B,hB,h⟩ := weight_size
  have hp := hp'
  refine ⟨A*exp 1*(1+B),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hx hl
  have hs := abscissa_gt hl
  have hb := bounded_sum (a:=selected a) (fun p => by unfold selected;split;exact hv p;exact (norm_zero).le.trans hp'.le) (show 1 < (abscissa X:ℂ).re from hs)
  have he := (Complex.hasSum_re hb.hasSum).sub (approx_sum a X)
  have hh := zero_lt_one.trans_le hl
  rw [← Real.norm_eq_abs]
  apply (he.norm_le_of_bounded
    ((weights hs).hasSum.mul_left (A*(exp 1/log X))) (fun n => by
      rw [Real.norm_eq_abs];exact entry_bound hp' hv hx hl n)).trans
  apply (mul_le_mul_of_nonneg_left (h _ hs (abscissa_le hl)) (by positivity : 0 ≤ A*(exp 1/log X))).trans
  rw [abscissa,add_sub_cancel_left,one_div_one_div]
  field_simp
  nlinarith
def scale (X : ℝ) := log 20 + center X
lemma scale_top : Tendsto scale atTop atTop :=
  tendsto_atTop_add_const_left _ _ OGP.Gain.Pairs.center_top
lemma scale_path (hx : 1 < X) : path (scale X) = abscissa X := by
  have hp := Real.log_pos hx
  rw [path,scale,center,Real.exp_neg,Real.exp_add,Real.exp_log hp,
    Real.exp_log (by norm_num : (0:ℝ) < 20),test,abscissa]
  field_simp
theorem approx_osc (E : Datum) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      |transform E (scale X) - unionMass (osc E) (primes X)| ≤ C := by
  obtain ⟨C,hC,h⟩ := approximate (by norm_num : (0:ℝ) < 2) (terms_bound E)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with X hu hx
  rw [transform,scale_path hx]
  rw [terms_selected] at hu
  exact hu
end GLPrime.Line.Point
end
end
-- RealPoint.Ordinary
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
open OGP.Model OGP.Gain.Pairs GLPrime.Eisen.Quartic.Mertens
lemma repair (E : Datum) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ,
      |unionMass (osc E) (primes X) - (unionMass (absolute E.k E.c) (primes X) -
        Layer.mu * unionMass plain (primes X))| ≤ C := by
  have hg : ∀ᶠ p : ℕ in atTop, p.Prime →
      osc E p = absolute E.k E.c p - Layer.mu * plain p := by
    filter_upwards [eventually_gt_atTop E.L] with p hp hp'
    have h : Square.good E p := ⟨hp',fun hh => hp.not_ge (Nat.le_of_dvd E.form.level hh)⟩
    rw [osc,ite_eq_left h,plain,mul_one]
    rfl
  obtain ⟨C,hC,h⟩ := finite_change (f:=osc E)
    (g:=fun p => absolute E.k E.c p - Layer.mu * plain p) hg
  refine ⟨C,hC,fun X => ?_⟩
  simpa only [unionMass,sub_div,mul_div_assoc,sum_sub_distrib,mul_sum] using h X
theorem ordinary (E : Datum) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      |unionMass (absolute E.k E.c) (primes X) - Layer.mu * center X -
        transform E (scale X)| ≤ C := by
  obtain ⟨A,hA,ha⟩ := approx_osc E
  obtain ⟨B,hB,hb⟩ := repair E
  obtain ⟨D,hD,hd⟩ := plain_mertens
  have hh := Layer.mu_pos
  refine ⟨A+B+Layer.mu*D,by positivity,?_⟩
  filter_upwards [ha,hd] with X h₁ h₂
  have h₃ := hb X
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₃.1,h₃.2,
    mul_le_mul_of_nonneg_left h₂.1 hh.le,mul_le_mul_of_nonneg_left h₂.2 hh.le]
end GLPrime.Line.Point
end
end
-- RealPoint.Harmonic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
open OGP.Model OGP.Gain.Pairs GLPrime.Eisen.Quartic.Mertens
theorem All.harmonic (h : All E) : HolShift.Harmonic E.k E.c Layer.mu := by
  intro δ hδ
  let M := 1+20/δ
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hM' : 10/M < δ := by
    rw [div_lt_iff₀ (zero_lt_one.trans_le hM)]
    unfold M
    field_simp
    linarith
  obtain ⟨A,_,ha⟩ := Point.ordinary E
  obtain ⟨B,_,hb⟩ := h.transform hM
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ha,
    (scale_top.comp tendsto_natCast_atTop_atTop).eventually hb,
    OGP.Model.center_top (sub_pos.mpr hM') (A+B+10/M*log 20)] with H h₁ h₂ h₃
  have h₄ : |Point.transform E (scale H)| ≤ 10/M*(log 20+center H) + B := h₂
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₄).2,h₃]
end GLPrime.Line.Point
end
end
-- RealPoint.Two
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
def data (hl : GLPrime.Local.GoodPrime) (hf : Form N k χ a) (hn : ¬ HasCM a) : Datum :=
  ⟨N,k,χ,a,hf,hn,hl _ _ _ _ hf,fun _ hp hd => hl.bad hf hp hd⟩
end GLPrime.Line.Point
end
end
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
-- LogGamma.Change
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
open Real (exp sqrt)
lemma exp_image : exp '' (Set.univ : Set ℝ) = Set.Ioi 0 := by
  rw [Set.image_univ,Real.range_exp]
lemma exp_diff (x : ℝ) (_ : x ∈ (Set.univ : Set ℝ)) :
    HasDerivWithinAt exp (exp x) Set.univ x :=
  (Real.hasDerivAt_exp x).hasDerivWithinAt
lemma jacobian (s x : ℝ) : |exp x| * (exp x) ^ (s-1) = exp (s*x) := by
  rw [abs_of_pos (Real.exp_pos _),← Real.exp_mul,← Real.exp_add]
  congr 1
  ring
lemma logarithm (s : ℝ) (f : ℝ → ℝ) :
    (∫ t : ℝ in Set.Ioi 0, t ^ (s-1) * f t) = ∫ u : ℝ, exp (s*u) * f (exp u) := by
  rw [← exp_image,integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ exp_diff
    Real.exp_injective.injOn,setIntegral_univ]
  simp_rw [smul_eq_mul,← mul_assoc,jacobian]
lemma mellin_log (f : ℝ → ℝ) (s : ℝ)
    (h : HasMellin (fun t => (f t:ℂ)) s z) :
    Integrable (fun u : ℝ => exp (s*u) * f (exp u)) ∧
      ((∫ u : ℝ, exp (s*u) * f (exp u) : ℝ):ℂ) = z := by
  obtain ⟨hi,hz⟩ := h
  have he (x : ℝ) : |exp x| • ((exp x:ℂ) ^ ((s:ℂ)-1) • (f (exp x):ℂ)) =
      (↑(exp (s*x) * f (exp x)) : ℂ) := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_cpow (Real.exp_pos x).le,
      smul_eq_mul,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,jacobian,Complex.ofReal_mul]
  rw [MellinConvergent,← exp_image,integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ exp_diff Real.exp_injective.injOn,integrableOn_univ] at hi
  rw [mellin,← exp_image,integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ exp_diff
    Real.exp_injective.injOn,setIntegral_univ] at hz
  simp_rw [he] at hi hz
  exact ⟨by simpa [-Complex.ofReal_exp] using hi.re, (integral_complex_ofReal ..).symm.trans hz⟩
end GLPrime.Four
end
end
-- LogGamma.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
open Real (exp sqrt)
def single (s a x : ℝ) := exp (s*x) * exp (-(a*exp x))
def fullGamma (s : ℝ) := (2:ℝ)⁻¹ * (π^2 : ℝ)^(-s) * Real.Gamma s ^ 2
lemma single_eval (hs : 0 < s) (ha : 0 < a) :
    (∫ x : ℝ, single s a x) = a ^ (-s) * Real.Gamma s := by
  rw [Real.rpow_neg ha.le,← Real.inv_rpow ha.le,← one_div,
    ← Real.integral_rpow_mul_exp_neg_mul_Ioi hs ha]
  exact (logarithm s fun t => exp (-(a*t))).symm
end GLPrime.Four
end
end
-- LogGamma.Reflect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
open Real (exp sqrt)
variable {α : Fin 2 → ℂ}
variable {ι : Type}
def Regular (F : ℂ → ℂ) := ∀ z : ℂ, z ≠ 0 → z ≠ 1 → DifferentiableAt ℂ F z
end GLPrime.Four
end
end
-- DirichletRay.Compress
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
def coeff (a : ι → ℂ) (w : ι → ℝ) (x : ℝ) := ∑' i : {i // w i = x}, a i.val
lemma coeff_hasSum (hw : Bases w) (a : ι → ℂ) (x : ℝ) :
    HasSum (fun i : {i // w i = x} => a i.val) (coeff a w x) := by
  have hf : {i | w i = x}.Finite := (hw.finite x).subset fun i hi => le_of_eq hi
  let _ := hf.fintype
  exact (hasSum_fintype _).summable.hasSum
lemma coeff_sum (hw : Bases w)
    (h : HasSum (fun i => a i * (w i:ℂ)^(-(s:ℂ))) z) :
    HasSum (fun x : ℝ => coeff a w x * (x:ℂ)^(-(s:ℂ))) z := by
  have ht := (Equiv.sigmaFiberEquiv w).hasSum_iff.mpr h
  refine HasSum.sigma ht fun x => ((coeff_hasSum hw a x).mul_right _).congr_fun ?_
  intro i
  change a i.val * (w i.val:ℂ)^(-(s:ℂ)) = _
  rw [i.property]
abbrev Support (a : ι → ℂ) (w : ι → ℝ) := {x : ℝ // coeff a w x ≠ 0}
lemma coeff_support {x : ℝ} (h : coeff a w x ≠ 0) : x ∈ Set.range w := by
  by_contra hn
  have : IsEmpty {i // w i = x} := ⟨fun i => hn ⟨i.val,i.property⟩⟩
  apply h
  unfold coeff
  rw [show (fun i : {i // w i = x} => a i.val) = (fun _ => (0:ℂ)) from
    funext fun i => (hn ⟨i.val,i.property⟩).elim,tsum_zero]
lemma support_bases (hw : Bases w) (a : ι → ℂ) : Bases (fun x : Support a w => x.val) := by
  constructor
  · intro x
    obtain ⟨i,hi⟩ := coeff_support x.property
    exact hi ▸ hw.pos i
  · intro y
    refine (((hw.finite y).image w).preimage (f:=fun x : Support a w => x.val)
      Subtype.val_injective.injOn).subset ?_
    intro x hx
    obtain ⟨i,hi⟩ := coeff_support x.property
    exact ⟨i,le_trans (le_of_eq hi) hx,hi⟩
lemma restrict_sum (hw : Bases w)
    (h : HasSum (fun i => a i * (w i:ℂ)^(-(s:ℂ))) z) :
    HasSum (fun x : Support a w => coeff a w x.val * (x.val:ℂ)^(-(s:ℂ))) z := by
  have hu : Function.support (fun x : ℝ => coeff a w x * (x:ℂ)^(-(s:ℂ))) ⊆
      {x | coeff a w x ≠ 0} := fun x hx => left_ne_zero_of_mul hx
  exact (hasSum_subtype_iff_of_support_subset hu).mpr (coeff_sum hw h)
end GLPrime.DirichletRay
end
end
-- DirichletRay.Gap
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
lemma Bases.gap (hw : Bases w) (hi : Function.Injective w) (m : ι) (hm : ∀ i, w m ≤ w i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, i ≠ m → δ ≤ Real.log (w i) - Real.log (w m) := by
  by_cases he : {i | i ≠ m}.Nonempty
  · obtain ⟨n,hn,h⟩ := hw.minimal _ he
    have hl := (hm n).lt_of_ne (fun h' => hn (hi h'.symm))
    refine ⟨_,sub_pos.mpr (Real.log_lt_log (hw.pos m) hl),fun i hne => ?_⟩
    exact sub_le_sub (Real.log_le_log (hw.pos n) (h i hne)) le_rfl
  · exact ⟨1,one_pos,fun i hi => (he ⟨i,hi⟩).elim⟩
lemma power_ratio (hx : 0 < x) (hy : 0 < y) (s : ℝ) :
    ‖(x:ℂ)^(s:ℂ) * (y:ℂ)^(-(s:ℂ))‖ =
      Real.exp (-(Real.log y - Real.log x) * s) := by
  rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hx,norm_cpow_eq_rpow_re_of_pos hy,
    ofReal_re,neg_re,ofReal_re,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hy,← Real.exp_add]
  congr 1
  ring
def normalized (x s : ℝ) (z : ℂ) (y : ℝ) := (x:ℂ)^(s:ℂ) * (z * (y:ℂ)^(-(s:ℂ)))
lemma norm_scaled (hx : 0 < x) (hy : 0 < y) (s : ℝ) (z : ℂ) :
    ‖normalized x s z y‖ = ‖z‖ * Real.exp (-(Real.log y - Real.log x)*s) := by
  rw [normalized,mul_left_comm,norm_mul,power_ratio hx hy]
lemma norm_gap (hx : 0 < x) (hy : 0 < y) (hs : 2 ≤ s)
    (ht : t ≤ Real.log y - Real.log x) (z : ℂ) :
    ‖normalized x s z y‖ ≤ Real.exp (-t*(s-2)) * ‖normalized x 2 z y‖ := by
  rw [norm_scaled hx hy,norm_scaled hx hy,mul_left_comm,← Real.exp_add]
  have h := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hs)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
lemma center (hx : 0 < x) (s : ℝ) (z : ℂ) : normalized x s z x = z := by
  rw [normalized,mul_left_comm,← cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),add_neg_cancel,cpow_zero,
    mul_one]
end GLPrime.DirichletRay
end
end
-- DirichletRay.Estimate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
def Dominant (F : ℝ → ℂ) (x : ℝ) (z : ℂ) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ ∀ s : ℝ, 2 ≤ s → ‖(x:ℂ)^(s:ℂ) * F s - z‖ ≤ Real.exp (-d*(s-2)) * C
lemma normalized_sum (x : ℝ) (hs : HasSum (fun i => a i * (w i:ℂ)^(-(s:ℂ))) z) :
    HasSum (fun i => normalized x s (a i) (w i)) ((x:ℂ)^(s:ℂ) * z) :=
  hs.mul_left _
lemma normalized_tail (hw : Bases w) (m : ι)
    (hh : HasSum (fun i => a i * (w i:ℂ)^(-(s:ℂ))) z) :
    HasSum (fun i => if i = m then 0 else normalized (w m) s (a i) (w i))
      ((w m:ℂ)^(s:ℂ) * z - a m) := by
  have hn := normalized_sum (w m) hh
  refine (hn.sub (hasSum_ite_eq m (a m))).congr_fun (fun i => ?_)
  by_cases hi : i = m
  · subst i
    simp [center (hw.pos m)]
  · simp [hi,Ne.symm hi]
theorem dominant_of_min (hw : Bases w) (hi : Function.Injective w) (m : ι)
    (hm : ∀ i, w m ≤ w i)
    (h : ∀ s : ℝ, 1 < s → HasSum (fun i => a i * (w i:ℂ)^(-(s:ℂ))) (F s)) :
    Dominant F (w m) (a m) := by
  obtain ⟨δ,hδ,hg⟩ := hw.gap hi m hm
  let c := fun i => ‖normalized (w m) 2 (a i) (w i)‖
  have hc : Summable c := (normalized_sum (w m) (h 2 (by norm_num))).summable.norm
  refine ⟨δ,∑' i, c i,hδ,fun s hs => ?_⟩
  have ht := normalized_tail hw m (h s (by linarith))
  rw [← ht.tsum_eq,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm ht.summable.norm).trans
    (ht.summable.norm.tsum_le_tsum ?_ (hc.mul_left _))
  intro i
  by_cases he : i = m
  · rw [if_pos he,norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · rw [if_neg he]
    exact norm_gap (hw.pos _) (hw.pos _) hs (hg i he) _
end GLPrime.DirichletRay
end
end
-- DirichletRay.Lead
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
theorem Expansion.lead (h : Expansion F) (hn : ∃ s : ℝ, 1 < s ∧ F s ≠ 0) :
    ∃ (x : ℝ) (z : ℂ), 0 < x ∧ z ≠ 0 ∧ Dominant F x z := by
  cases h with | mk I a w hw h =>
  have hne : Nonempty (Support a w) := by
    obtain ⟨s,hs,he⟩ := hn
    by_contra! hi
    exact he (by simpa only [tsum_empty] using (restrict_sum hw (h s hs)).tsum_eq.symm)
  have hb := support_bases hw a
  obtain ⟨m,_,hm⟩ := hb.minimal Set.univ Set.univ_nonempty
  exact ⟨_,_,hb.pos m,m.property,dominant_of_min (a:=fun x : Support a w => coeff a w x.val)
    hb Subtype.val_injective m (fun j => hm j (Set.mem_univ _)) (fun s hs => restrict_sum hw (h s hs))⟩
end GLPrime.DirichletRay
end
end
-- DirichletRay.Weaken
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
lemma Dominant.bounded (h : Dominant F x z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 2 ≤ s → ‖(x:ℂ)^(s:ℂ) * F s‖ ≤ C := by
  obtain ⟨d,C,hd,h⟩ := h
  refine ⟨|C|+‖z‖,by positivity,fun s hs => ?_⟩
  refine (norm_le_norm_sub_add _ z).trans (add_le_add
    ((h s hs).trans ?_) le_rfl)
  have ht : Real.exp (-d*(s-2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left (abs_nonneg _) ht)
lemma Dominant.weaken (h : Dominant F x z) (hy : 0 < y) (hlt : y < x) :
    Dominant F y 0 := by
  obtain ⟨C,hc,h⟩ := h.bounded
  have hx := hy.trans hlt
  have hd := sub_pos.mpr (Real.log_lt_log hy hlt)
  refine ⟨_,C,hd,fun s hs => ?_⟩
  have he : (y:ℂ)^(s:ℂ) * F s =
      (y:ℂ)^(s:ℂ) * (x:ℂ)^(-(s:ℂ)) * ((x:ℂ)^(s:ℂ) * F s) := by
    rw [mul_assoc,← mul_assoc ((x:ℂ)^(-(s:ℂ))),← cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),
      neg_add_cancel,cpow_zero,one_mul]
  rw [sub_zero,he,norm_mul,power_ratio hy hx]
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (h s hs) (norm_nonneg _) (Real.exp_pos _).le
end GLPrime.DirichletRay
end
end
-- DirichletRay.Polynomial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
open Asymptotics Polynomial
variable {P Q : ℂ[X]} {u : ℂ}
lemma ray_tendsto : Tendsto Complex.ofReal atTop (Bornology.cobounded ℂ) := by
  refine tendsto_norm_atTop_iff_cobounded.mp (tendsto_id.congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  simp [abs_of_nonneg hs]
lemma polynomial_zero (h : Tendsto (fun s : ℝ => P.eval (s:ℂ)) atTop (𝓝 0)) : P = 0 := by
  by_contra hn
  have he : (1:ℂ[X]).degree ≤ P.degree := by
    rw [degree_one]
    exact zero_le_degree_iff.mpr hn
  have hh := ((Polynomial.isBigO_cobounded_of_degree_le he).comp_tendsto ray_tendsto).trans_tendsto h
  simp only [Function.comp_def,eval_one] at hh
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hh)
lemma polynomial_bound (P : ℂ[X]) :
    (fun s : ℝ => P.eval (s:ℂ)) =O[atTop] (fun s : ℝ => s ^ (P.natDegree:ℝ)) := by
  have h := P.isBigO_cobounded_pow_natDegree.comp_tendsto ray_tendsto
  apply (isBigO_norm_right.mpr h).congr' (.refl _ _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  simp [norm_pow,abs_of_nonneg hs]
lemma Dominant.approx (h : Dominant F x z) (r : ℝ) :
    (fun s : ℝ => (x:ℂ)^(s:ℂ) * F s - z) =o[atTop] (fun s : ℝ => s^r) := by
  obtain ⟨d,C,hd,h⟩ := h
  refine IsBigO.trans_isLittleO ?_ (isLittleO_exp_neg_mul_rpow_atTop hd r)
  refine isBigO_iff.mpr ⟨Real.exp (2*d)*C,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs
  refine (h s hs).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_right_comm (Real.exp _),← Real.exp_add]
  ring_nf
lemma Dominant.poly (h : Dominant F x z) (P : ℂ[X]) :
    Tendsto (fun s : ℝ => P.eval (s:ℂ) * ((x:ℂ)^(s:ℂ)*F s-z)) atTop (𝓝 0) := by
  rw [← isLittleO_one_iff ℝ]
  refine ((polynomial_bound P).mul_isLittleO (h.approx (-(P.natDegree:ℝ)))).congr' (.refl _ _) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [← Real.rpow_add hs,add_neg_cancel,Real.rpow_zero]
end GLPrime.DirichletRay
end
end
-- DirichletRay.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
open Asymptotics Polynomial
variable {P Q : ℂ[X]} {u : ℂ}
lemma compare (h : Dominant F x z) (g : Dominant G x u)
    (he : ∀ s : ℝ, 1 < s → P.eval (s:ℂ) * F s = Q.eval (s:ℂ) * G s) :
    ∀ t : ℂ, P.eval t * z = Q.eval t * u := by
  have hd : P * C z - Q * C u = 0 := by
    apply polynomial_zero
    have ht := (g.poly Q).sub (h.poly P)
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
    simp only [Pi.sub_apply,eval_sub,eval_mul,eval_C]
    linear_combination -(x:ℂ)^(s:ℂ) * he s hs
  intro t
  simpa only [eval_mul,eval_C] using congrArg (Polynomial.eval t) (sub_eq_zero.mp hd)
lemma obstruction (hF : Expansion F) (hG : Expansion G)
    (hP : P.eval 0 = 0) (hp : P.eval 1 ≠ 0) (hQ : Q.eval 0 ≠ 0) (hq : Q.eval 1 = 0)
    (he : ∀ s : ℝ, 1 < s → P.eval (s:ℂ) * F s = Q.eval (s:ℂ) * G s)
    (hn : ∃ s : ℝ, 1 < s ∧ P.eval (s:ℂ) * F s ≠ 0) : False := by
  obtain ⟨s,hs,hn⟩ := hn
  have hf' := right_ne_zero_of_mul hn
  rw [he s hs] at hn
  have hg' := right_ne_zero_of_mul hn
  obtain ⟨x,z,hx,hz,h⟩ := hF.lead ⟨s,hs,hf'⟩
  obtain ⟨y,u,hy,hu,g⟩ := hG.lead ⟨s,hs,hg'⟩
  rcases lt_trichotomy x y with hl|rfl|hl
  · have hx' := compare h (g.weaken hx hl) he 1
    rw [mul_zero] at hx'
    exact mul_ne_zero hp hz hx'
  · have hx' := compare h g he 1
    rw [hq,zero_mul] at hx'
    exact mul_ne_zero hp hz hx'
  · have hy' := compare (h.weaken hy hl) g he 0
    rw [hP,zero_mul] at hy'
    exact mul_ne_zero hQ hu hy'.symm
end GLPrime.DirichletRay
end
end
-- Compare.Identity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
def region : Set ℂ := ({0,1} : Set ℂ)ᶜ
lemma mem_region : z ∈ region ↔ z ≠ 0 ∧ z ≠ 1 := by simp [region]
lemma region_connected : IsPreconnected region := by
  apply IsConnected.isPreconnected
  apply IsPathConnected.isConnected
  exact Set.Countable.isPathConnected_compl_of_one_lt_rank
    (by simp only [Complex.rank_real_complex,Nat.one_lt_ofNat]) (Set.toFinite _).countable
lemma reg_analytic (h : Regular F) : AnalyticOnNhd ℂ F region := by
  have ho : IsOpen region := (Set.toFinite _).isClosed.isOpen_compl
  exact DifferentiableOn.analyticOnNhd
    (fun z hz => (h z (mem_region.mp hz).1 (mem_region.mp hz).2).differentiableWithinAt) ho
lemma equality (hf : Regular F) (hg : Regular G) (h : ∀ x : ℝ, 1 < x → F x = G x) :
    Set.EqOn F G region := by
  refine (reg_analytic hf).eqOn_of_preconnected_of_frequently_eq (reg_analytic hg)
    region_connected (show ((2:ℝ):ℂ) ∈ region by rw [mem_region];norm_num) ?_
  have ht : Tendsto Complex.ofReal (𝓝[≠] (2:ℝ)) (𝓝[≠] ((2:ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ofReal_injective.ne hy
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (1:ℝ)<2))] with y hy
  exact h y hy
lemma region_right (hx : 1 < x) : (x:ℂ) ∈ region := by
  rw [mem_region]
  exact ⟨ofReal_ne_zero.mpr (by linarith),by exact_mod_cast hx.ne'⟩
lemma region_left (hx : 1 < x) : 1 - (x:ℂ) ∈ region := by
  rw [mem_region]
  have hu := mem_region.mp (region_right hx)
  exact ⟨sub_ne_zero.mpr hu.2.symm,fun h => hu.1 (by linear_combination -h)⟩
end GLPrime.RankComparison
end
end
-- Compare.Rise
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
open Polynomial
def rise (m : ℕ) : ℂ[X] := ∏ i ∈ Finset.range m, (Polynomial.X + C (i:ℂ))
lemma rise_zero {m : ℕ} (h : 0 < m) : (rise m).eval 0 = 0 := by
  rw [rise,eval_prod]
  exact prod_eq_zero (mem_range.mpr h) (by simp)
lemma rise_ne (m : ℕ) (hs : 0 < s.re) : (rise m).eval s ≠ 0 := by
  rw [rise,eval_prod]
  refine prod_ne_zero_iff.mpr (fun i _ he => ?_)
  have hi : 0 ≤ (i:ℝ) := by positivity
  have hh := congrArg Complex.re he
  simp only [eval_add,eval_X,eval_C,add_re,natCast_re,zero_re] at hh
  linarith
lemma rise_gamma (m : ℕ) (hs : 0 < s.re) :
    Gamma (s+m) = (rise m).eval s * Gamma s := by
  induction m with
  | zero => simp [rise]
  | succ m ih =>
    have hn : s+m ≠ 0 := by
      intro he
      have h := congrArg Complex.re he
      simp only [add_re,natCast_re,zero_re] at h
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    rw [Nat.cast_succ,← add_assoc,Gamma_add_one _ hn,ih,rise,rise,prod_range_succ,eval_mul,
      eval_add,eval_X,eval_C]
    ring
def reversed (P : ℂ[X]) := P.comp (1-Polynomial.X)
lemma reverse_eq (P : ℂ[X]) (s : ℂ) : (reversed P).eval s = P.eval (1-s) := by
  simp [reversed,eval_comp]
end GLPrime.RankComparison
end
end
-- Compare.Arch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
open GLPrime.Eisen GLPrime.Eisen.Rankin
open GLPrime.Eisen.General (archD arch regularizer)
def scale (U k : ℕ) (s : ℂ) := 2 * (π:ℂ)^(-((k-1:ℕ):ℂ)) * (U:ℂ)^s * 4^(-argR k s)
lemma scale_ne (hU : 0 < U) (k : ℕ) (s : ℂ) : scale U k s ≠ 0 := by
  unfold scale
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero _) _) _
  · exact cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_pos.ne'))
  · exact cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hU.ne'))
  · exact cpow_ne_zero_iff.mpr (.inl (by norm_num))
lemma scale_diff (hU : 0 < U) (k : ℕ) : Differentiable ℂ (scale U k) := by
  unfold scale argR
  exact ((differentiable_const _).mul
    (differentiable_id.const_cpow (.inl (show (U:ℂ) ≠ 0 by exact_mod_cast hU.ne')))).mul
    ((show Differentiable ℂ (fun s : ℂ => -(s+k-1)) by fun_prop).const_cpow
      (.inl (show (4:ℂ) ≠ 0 by norm_num)))
lemma full_gamma (x : ℝ) :
    (fullGamma x : ℂ) = 2⁻¹ * ((π:ℂ)^(-(x:ℂ)) * Gamma (x:ℂ))^2 := by
  have hp := Real.pi_pos
  rw [fullGamma,ofReal_mul,ofReal_mul,ofReal_inv,ofReal_ofNat,ofReal_cpow (by positivity),
    ofReal_neg,ofReal_pow (Real.Gamma x),← Gamma_ofReal,show (π^2:ℝ) = π*π from sq _,ofReal_mul,
    mul_cpow_ofReal_nonneg hp.le hp.le]
  ring
lemma arch_shift (U : ℕ) (hk : 2 ≤ k) (hx : 1 < x) :
    archD U k x = (fullGamma x:ℂ) * (rise (k-1)).eval (x:ℂ) * scale U k x := by
  have ha : argR k x = (x:ℂ) + ((k-1:ℕ):ℂ) := by
    rw [argR,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,add_sub_assoc]
  have hx' : 0 < (x:ℂ).re := by simp;linarith
  rw [archD,arch,gammaR,full_gamma,scale,ha,rise_gamma _ hx',neg_add,
    cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_pos.ne')]
  ring
end GLPrime.RankComparison
end
end
-- Compare.Powers
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
open GLPrime.Eisen GLPrime.Eisen.Rankin
open GLPrime.Eisen.General (regularizer)
lemma nat_power {n : ℕ} (hn : 0 < n) {f : ℝ → ℂ} (a : ℝ) (b : ℂ)
    (he : ∀ x : ℝ, f x = (a:ℂ)*x+b) :
    Expansion fun x => (n:ℂ)^(f x) := by
  have ht := Expansion.cpow (Nat.cast_pos.mpr hn : 0 < (n:ℝ)) a b
  simp only [ofReal_natCast] at ht
  exact ht.congr (fun x _ => by rw [he x])
lemma scale_right (hU : 0 < U) (k : ℕ) :
    Expansion fun x => scale U k x := by
  have ht := nat_power (n:=4) (by decide) (f:=fun x => -argR k x) (-1) (1-(k:ℂ))
    (fun x => by simp [argR];ring)
  norm_num only [Nat.cast_ofNat] at ht
  exact ((Expansion.const _).mul (nat_power hU (f:=fun x => x) 1 0 (fun x => by simp))).mul ht
lemma scale_left (hU : 0 < U) (k : ℕ) :
    Expansion fun x => scale U k (1-x) := by
  have ht := nat_power (n:=4) (by decide) (f:=fun x => -argR k (1-x)) 1 (-(k:ℂ))
    (fun x => by simp [argR];ring)
  norm_num only [Nat.cast_ofNat] at ht
  exact ((Expansion.const _).mul
    (nat_power hU (f:=fun x => 1-(x:ℂ)) (-1) 1 (fun x => by simp;ring))).mul ht
lemma regularizer_left : Expansion fun x => regularizer 2 (1-x) := by
  have ht := nat_power (n:=2) (by decide) (f:=fun x => -(2*(1-(x:ℂ)))) 2 (-2)
    (fun x => by push_cast;ring)
  norm_num only [Nat.cast_ofNat] at ht
  refine ((Expansion.const 1).sub ((Expansion.const 4).mul ht)).congr (fun x _ => ?_)
  rw [regularizer,ite_eq_right (by decide : (2:ℕ) ≠ 1),cpow_neg,div_eq_mul_inv]
lemma regularizer_two : regularizer 2 2 ≠ 0 := by
  rw [regularizer,ite_eq_right (by decide : (2:ℕ) ≠ 1),
    show (2:ℂ)*2 = ((4:ℕ):ℂ) by norm_num,cpow_natCast]
  norm_num
end GLPrime.RankComparison
end
end
-- Quartet.Link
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
variable {J : (Ideal (𝓞 K))⁰} {d : (𝓞 K)ˣ}
abbrev Star (J : (Ideal (𝓞 K))⁰) := {x : 𝓞 K // x ∈ J.val ∧ x ≠ 0}
end GLPrime.Four
end
end
-- Quartet.Class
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
variable {J : (Ideal (𝓞 K))⁰} {d : (𝓞 K)ˣ}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
omit [IsTotallyComplex K]
abbrev Fiber (J : (Ideal (𝓞 K))⁰) :=
  {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹}
lemma principal (I : Fiber J) :
    ∃ x ≠ (0:𝓞 K), I.val.val * J.val = Ideal.span {x} :=
  ClassGroup.mk0_eq_mk0_inv_iff.mp I.property
def generator (I : Fiber J) := (principal I).choose
lemma gen_ne (I : Fiber J) : generator I ≠ 0 := (principal I).choose_spec.1
lemma gen_span (I : Fiber J) :
    Ideal.span {generator I} = I.val.val * J.val := (principal I).choose_spec.2.symm
lemma gen_mem (I : Fiber J) : generator I ∈ J.val := by
  rw [← Ideal.span_singleton_le_iff_mem,gen_span]
  exact Ideal.mul_le_right
def genUnit (p : Fiber J × (𝓞 K)ˣ) : Star J :=
  ⟨p.2.val * generator p.1,J.val.mul_mem_left _ (gen_mem _),mul_ne_zero p.2.ne_zero (gen_ne _)⟩
lemma span_action (p : Fiber J × (𝓞 K)ˣ) :
    Ideal.span {(genUnit p).val} = p.1.val.val * J.val := by
  rw [← gen_span,Ideal.span_singleton_eq_span_singleton]
  exact Associated.symm ⟨p.2,mul_comm _ _⟩
lemma gen_inj : Function.Injective (genUnit (J:=J)) := by
  rintro ⟨I,u⟩ ⟨H,v⟩ he
  have hh : I.val.val * J.val = H.val.val * J.val := by
    rw [← span_action (J:=J) (I,u),he,span_action]
  have heq : I = H := Subtype.ext (Subtype.ext (mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero J) hh))
  subst H
  exact Prod.ext rfl (Units.ext (mul_right_cancel₀ (gen_ne I) (congrArg Subtype.val he)))
lemma gen_surj : Function.Surjective (genUnit (J:=J)) := by
  intro x
  have hu : J.val ∣ Ideal.span {x.val} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J.val).mpr x.property.1)
  obtain ⟨I,hI⟩ := hu
  rw [mul_comm] at hI
  have hn : I ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hI
    exact x.property.2 (Ideal.span_singleton_eq_bot.mp hI)
  let I' : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hn⟩
  let p : Fiber J := ⟨I',ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨_,x.property.2,hI.symm⟩⟩
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp ((gen_span p).trans hI.symm)
  exact ⟨(p,u),Subtype.ext ((mul_comm _ _).trans hu)⟩
end GLPrime.Four
end
end
-- Quartet.Label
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
variable {J : (Ideal (𝓞 K))⁰} {d : (𝓞 K)ˣ}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
abbrev Label (J : (Ideal (𝓞 K))⁰) := Fiber J × torsion K
def rootGen (p : Label J) := genUnit (p.1,p.2.val)
end GLPrime.Four
end
end
-- Quartet.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
open Real (exp sqrt)
variable {ι τ : Type} [Fintype τ] [Nonempty τ] {w : ι → ℝ}
open Complex
lemma regular_scale {F : ℂ → ℂ} (h : Regular F) (ha : 0 < a) (t : ℂ) :
    Regular (fun z => (a:ℂ)^z / t * F z) := by
  intro z hz hz'
  have hn := ofReal_ne_zero.mpr ha.ne'
  exact ((differentiableAt_id.const_cpow (.inl hn)).div_const t).mul (h z hz hz')
end GLPrime.Four
end
end
-- Quartet.Individual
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
variable {J : (Ideal (𝓞 K))⁰} {d : (𝓞 K)ˣ}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
abbrev ClassFiber (C : ClassGroup (𝓞 K)) :=
  {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C}
lemma norm_pos (I : (Ideal (𝓞 K))⁰) : 0 < (I.val.absNorm:ℝ) :=
  Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
end GLPrime.Four
end
end
-- Place.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
open Polynomial
lemma integral_mem {C : Type} [CommRing C] {f : C →+* ℂ} {P : Polynomial C}
    (h : P.Monic) (he : P.eval₂ f x = 0)
    (hb : ∀ i ∈ P.support, f (P.coeff i) ∈ V) : x ∈ V := by
  have hu : P.map f ∈ lifts V.toSubring.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    by_cases hi : i ∈ P.support
    · exact ⟨⟨_,hb i hi⟩,rfl⟩
    rw [notMem_support_iff.mp hi,map_zero]
    exact ⟨0,map_zero _⟩
  obtain ⟨Q,hQ⟩ := (mem_lifts _).mp hu
  have hq : Q.Monic := monic_of_injective (f:=V.toSubring.subtype) Subtype.val_injective
    (by rw [hQ];exact h.map f)
  have hx : IsIntegral V x := by
    refine ⟨Q,hq,?_⟩
    change Q.eval₂ V.toSubring.subtype x = _
    rw [← eval_map,hQ,eval_map,he]
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx
  exact hz ▸ z.property
def Bound (b : ι → ℂ) (x : ℂ) :=
  ∀ᶠ p : ℕ in atTop, ∀ (V : ValuationSubring ℂ) [CharP (ResidueField V) p],
    (∀ i, b i ∈ V) → x ∈ V
lemma Bound.integral {C : Type} [CommRing C] {f : C →+* ℂ}
    (hf : ∀ a, Bound b (f a)) (hx : f.IsIntegralElem x) : Bound b x := by
  obtain ⟨P,hP,he⟩ := hx
  filter_upwards [(eventually_all_finset P.support).mpr (fun i _ => hf (P.coeff i))]
    with p hp V _ hb
  exact integral_mem hP he (fun i hi => hp i hi V hb)
lemma Bound.add (h : Bound b x) (g : Bound b y) : Bound b (x+y) := by
  filter_upwards [h,g] with p a c V _ hv
  exact V.toSubring.add_mem (a V hv) (c V hv)
lemma Bound.mul (h : Bound b x) (g : Bound b y) : Bound b (x*y) := by
  filter_upwards [h,g] with p a c V _ hv
  exact V.toSubring.mul_mem (a V hv) (c V hv)
end GLPrime.PlaceTheory
end
end
-- Place.Algebraic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
lemma nat_inv_mem (V : ValuationSubring ℂ) [CharP (ResidueField V) p]
    (hn : 0 < n) (hp : n < p) : (n:ℂ)⁻¹ ∈ V := by
  have hu : (n:ResidueField V) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ p]
    exact Nat.not_dvd_of_pos_of_lt hn hp
  have he : V.valuation (n:ℂ) = 1 := by
    refine ((V.valuation_le_one_iff _).mpr (natCast_mem V n)).eq_or_lt.resolve_right ?_
    intro h
    have hv : residue V (n:V) = 0 := by
      rw [residue_eq_zero_iff,V.valuation_lt_one_iff]
      simpa using h
    exact hu ((map_natCast (residue V) n).symm.trans hv)
  rw [← V.valuation_le_one_iff,map_inv₀,he,inv_one]
lemma Bound.rat (b : ι → ℂ) (a : ℚ) : Bound b (algebraMap ℚ ℂ a) := by
  filter_upwards [eventually_gt_atTop a.den] with p hp V _ _
  change (a:ℂ) ∈ V
  rw [Rat.cast_def,div_eq_mul_inv]
  exact V.toSubring.mul_mem (intCast_mem V _) (nat_inv_mem V a.den_pos hp)
lemma Bound.algebraic (b : ι → ℂ) (h : IsAlgebraic ℚ x) : Bound b x :=
  Bound.integral (Bound.rat b) (isAlgebraic_iff_isIntegral.mp h)
lemma Bound.coeffs [CharZero K] [Algebra.IsAlgebraic ℚ K] (b : ι → ℂ) (k : K →+* ℂ)
    (x : K) : Bound b (k x) := by
  apply Bound.algebraic
  exact (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) x).algHom (k.toRatAlgHom)
end GLPrime.PlaceTheory
end
end
-- Place.Normalization
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
open MvPolynomial
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
lemma polynomials (k : K →+* ℂ) (f : MvPolynomial ι K →+* ℂ)
    (h : ∀ z, f (C z) = k z) (a : MvPolynomial ι K) :
    Bound (fun i => f (X i)) (f a) := by
  induction a using MvPolynomial.induction_on with
  | C z => rw [h];exact Bound.coeffs _ k z
  | add a c ha hc => rw [map_add];exact ha.add hc
  | mul_X a i ha =>
    rw [map_mul]
    exact ha.mul (.of_forall fun _ _ _ hb => hb i)
theorem normalize (k : K →+* ℂ) (s : Finset ℂ) :
    ∃ n : ℕ, ∃ f : MvPolynomial (Fin n) K →+* ℂ, Function.Injective f ∧
      (∀ z, f (C z) = k z) ∧
      ∀ᶠ p : ℕ in atTop, ∀ (V : ValuationSubring ℂ) [CharP (ResidueField V) p],
        (∀ i, f (X i) ∈ V) → ∀ x ∈ s, x ∈ V := by
  let := k.toAlgebra
  let S := Algebra.adjoin K (s:Set ℂ)
  let := Algebra.FiniteType.adjoin_of_finite (R:=K) s.finite_toSet
  obtain ⟨n,g,hg,hi⟩ := exists_integral_inj_algHom_of_fg K S
  let f := S.val.toRingHom.comp g.toRingHom
  have hf (z) : f (C z) = k z := by
    change (S.val.comp g) (algebraMap _ _ z) = _
    exact (S.val.comp g).commutes z
  have ht (x : ℂ) (hx : x ∈ s) : Bound (fun i => f (X i)) x := by
    let y : S := ⟨x,Algebra.subset_adjoin hx⟩
    have hy : g.toRingHom.IsIntegralElem y := hi y
    exact Bound.integral (polynomials k f hf) (hy.map S.val.toRingHom)
  refine ⟨n,f,Subtype.val_injective.comp hg,hf,?_⟩
  filter_upwards [(eventually_all_finset s).mpr ht] with p hp V _ hb x hx
  exact hp x hx V hb
end GLPrime.PlaceTheory
end
end
-- Place.Shrink
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
open MvPolynomial
def shrink (ι : Type) (r : K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval (fun i => C r * X i)
lemma shrink_C (ι : Type) (r a : K) : shrink ι r (C a) = C a := (shrink ι r).commutes a
lemma shrink_X (r : K) (i : ι) : shrink ι r (X i) = C r * X i := aeval_X _ _
lemma shrink_left {r : K} (hr : r ≠ 0) (ι : Type) :
    (shrink ι r).comp (shrink ι r⁻¹) = AlgHom.id _ _ := by
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply,shrink_X,map_mul,shrink_C,shrink_X,← mul_assoc,← map_mul,
    inv_mul_cancel₀ hr,map_one,one_mul,AlgHom.id_apply]
lemma shrink_inj {r : K} (hr : r ≠ 0) (ι : Type) : Function.Injective (shrink ι r) := by
  have h := shrink_left (inv_ne_zero hr) ι
  rw [inv_inv] at h
  exact Function.LeftInverse.injective (g:=shrink ι r⁻¹) (fun a => DFunLike.congr_fun h a)
end GLPrime.PlaceTheory
end
end
-- Place.Embedding
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
open New MvPolynomial
variable [Fact p.Prime] [CharZero K] [Countable K]
omit [Countable K] [CharZero K] in
lemma bounded_scale {ι : Type} [Finite ι] (y : ι → PadicAlgCl p) :
    ∃ n : ℕ, ∀ i, (p:PadicAlgCl p)^n * y i ∈ intQpBar p := by
  have h (i) : ∀ᶠ n : ℕ in atTop, (p:PadicAlgCl p)^n * y i ∈ intQpBar p := by
    have hp : ‖(p:PadicAlgCl p)‖ < 1 := New.norm_p_lt_one
    have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const (y i)
    rw [zero_mul] at ht
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
    rw [← ValuationSubring.valuation_le_one_iff]
    apply le_of_lt
    rw [New.Selmer.valuation_intQpBar_lt_one_iff]
    simpa only [Metric.mem_ball,dist_zero_right] using hn
  exact (eventually_all.mpr h).exists
theorem integral_equiv (k : K →+* ℂ) (e : K →+* PadicAlgCl p)
    (f : MvPolynomial (Fin n) K →+* ℂ) (hf : Function.Injective f)
    (hk : ∀ z, f (C z) = k z) :
    ∃ φ : ℂ ≃+* PadicAlgCl p, (∀ z, φ (k z) = e z) ∧ ∀ i, φ (f (X i)) ∈ intQpBar p := by
  obtain ⟨φ,hφ⟩ := exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl k e k.injective e.injective
  obtain ⟨m,hm⟩ := bounded_scale (fun i => φ (f (X i)))
  let r := (p:K)^m
  have hr : r ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne p)
  let g := (φ.toRingHom.comp f).comp (shrink (Fin n) r).toRingHom
  have hg : Function.Injective g := (φ.injective.comp hf).comp (shrink_inj hr _)
  obtain ⟨ψ,hψ⟩ := exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl f g hf hg
  refine ⟨ψ,fun z => ?_,fun i => ?_⟩
  · rw [← hk,hψ]
    change φ (f (shrink _ r (C z))) = _
    rw [shrink_C,hk,hφ]
  rw [hψ]
  change φ (f (shrink _ r (X i))) ∈ _
  rw [shrink_X,map_mul,map_mul,hk,hφ]
  simpa only [r,map_pow,map_natCast] using hm i
end GLPrime.PlaceTheory
end
end
-- Inertia.Reads
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
variable {Γ K : Type*} [LinearOrderedCommGroupWithZero Γ] [Field K] {ν : Valuation K Γ}
  {a b c e : K} {ι : Type*}
structure Reads (ν : Valuation K Γ) (a b : K) : Prop where
  sub : ν (a-b) < 1
  right : ν b ≤ 1
namespace Reads
lemma left (h : Reads ν a b) : ν a ≤ 1 := by
  simpa using ν.map_add_le h.sub.le h.right
lemma refl (h : ν a ≤ 1) : Reads ν a a := ⟨by simp,h⟩
lemma zero (ν : Valuation K Γ) : Reads ν 0 0 := refl (by simp)
lemma one (ν : Valuation K Γ) : Reads ν 1 1 := refl (by simp)
lemma symm (h : Reads ν a b) : Reads ν b a :=
  ⟨by rw [ν.map_sub_swap];exact h.sub,h.left⟩
lemma trans (h : Reads ν a b) (k : Reads ν b c) : Reads ν a c :=
  ⟨by simpa using ν.map_add_lt h.sub k.sub,k.right⟩
lemma add (h : Reads ν a b) (k : Reads ν c e) : Reads ν (a+c) (b+e) := by
  refine ⟨?_,ν.map_add_le h.right k.right⟩
  rw [add_sub_add_comm]
  exact ν.map_add_lt h.sub k.sub
lemma mul (h : Reads ν a b) (k : Reads ν c e) : Reads ν (a*c) (b*e) := by
  refine ⟨?_,by rw [map_mul];exact (mul_le_of_le_one_right zero_le k.right).trans h.right⟩
  rw [show a*c-b*e = (a-b)*c + b*(c-e) by ring]
  apply ν.map_add_lt
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le k.left).trans_lt h.sub
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le h.right).trans_lt k.sub
lemma sum (s : Finset ι) {f g : ι → K} (h : ∀ i ∈ s, Reads ν (f i) (g i)) :
    Reads ν (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero _
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
lemma prod (s : Finset ι) {f g : ι → K} (h : ∀ i ∈ s, Reads ν (f i) (g i)) :
    Reads ν (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact one _
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))
lemma at_one : Reads ν a 1 ↔ ν (a-1) < 1 :=
  ⟨fun h => h.sub,fun h => ⟨h,by simp⟩⟩
lemma at_zero : Reads ν a 0 ↔ ν a < 1 :=
  ⟨fun h => by simpa using h.sub,fun h => ⟨by simpa,by simp⟩⟩
end Reads
end GLPrime.ModularField
end
end
-- World.Weak
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
def changeAt (A : DM.SL) (f : ℍ → ℂ) (τ : ℍ) := f (A⁻¹ • τ)
lemma change_one (f : ℍ → ℂ) : changeAt 1 f = f := by
  ext τ
  simp [changeAt]
lemma change_mul (A B : DM.SL) (f : ℍ → ℂ) :
    changeAt (A*B) f = changeAt A (changeAt B f) := by
  ext τ
  simp [changeAt,mul_smul]
lemma change_hol (A : DM.SL) (h : MDiff f) : MDiff (changeAt A f) := by
  have hh : MDiff (f ∣[(0:ℤ)] A⁻¹) := h.slash 0 ((A⁻¹ : DM.SL) : GL (Fin 2) ℝ)
  rw [show f ∣[(0:ℤ)] A⁻¹ = changeAt A f by
    exact Registry.slash_of fun τ => by simp [Registry.top,changeAt]] at hh
  exact hh
def Growth (f : ℍ → ℂ) := ∃ n : ℕ, Leading 1 (-(n:ℤ)) f 0
lemma growth_of (h : Leading 1 l f z) : Growth f := by
  refine ⟨l.natAbs + 1,h.before ?_⟩
  omega
lemma Growth.add (a : Growth f) (b : Growth g) : Growth (f + g) := by
  obtain ⟨n,hn⟩ := a
  obtain ⟨m,hm⟩ := b
  have h : Leading 1 (-(↑(n+m+1:ℕ):ℤ)) f 0 := hn.before (by omega)
  exact growth_of (h.add (hm.before (by omega)))
lemma Growth.mul (a : Growth f) (b : Growth g) : Growth (f * g) := by
  obtain ⟨n,hn⟩ := a
  obtain ⟨m,hm⟩ := b
  exact growth_of (hn.mul hm)
structure Weak (f : ℍ → ℂ) : Prop where
  hol : MDiff f
  orb : (Set.range fun A => changeAt A f).Finite
  cusp : ∀ A, Growth (changeAt A f)
namespace Weak
lemma move (h : Weak f) (A : DM.SL) : Weak (changeAt A f) where
  hol := change_hol _ h.hol
  orb := h.orb.subset (by rintro _ ⟨B,rfl⟩;exact ⟨B*A,change_mul _ _ _⟩)
  cusp B := by rw [← change_mul]; exact h.cusp _
lemma growth (h : Weak f) : Growth f := by simpa [change_one] using h.cusp 1
lemma add (a : Weak f) (b : Weak g) : Weak (f + g) where
  hol := a.hol.add b.hol
  orb := (Set.Finite.image2 (· + ·) a.orb b.orb).subset (by
    rintro _ ⟨A,rfl⟩
    exact ⟨_,⟨A,rfl⟩,_,⟨A,rfl⟩,rfl⟩)
  cusp A := (a.cusp A).add (b.cusp A)
lemma mul (a : Weak f) (b : Weak g) : Weak (f * g) where
  hol := a.hol.mul b.hol
  orb := (Set.Finite.image2 (· * ·) a.orb b.orb).subset (by
    rintro _ ⟨A,rfl⟩
    exact ⟨_,⟨A,rfl⟩,_,⟨A,rfl⟩,rfl⟩)
  cusp A := (a.cusp A).mul (b.cusp A)
lemma fixed (h : MDiff f) (ha : ∀ A, changeAt A f = f) (hb : Growth f) : Weak f where
  hol := h
  orb := (Set.finite_singleton f).subset (by rintro _ ⟨A,rfl⟩;exact ha A)
  cusp A := by rw [ha];exact hb
lemma const (x : ℂ) : Weak (fun _ => x) :=
  fixed mdifferentiable_const (fun _ => rfl) (growth_of (Leading.const x))
end Weak
lemma invariant_change (A : DM.SL) : changeAt A invariant = invariant := by
  funext τ
  simpa [Registry.top,changeAt] using
    Registry.slash_val (Registry.invariant_level.law A⁻¹) τ
lemma invariant_weak : Weak invariant :=
  Weak.fixed Registry.invariant_level.hol invariant_change
    (growth_of (Registry.invariant_level.lead 1))
end GLPrime.ModularField
end
end
-- World.Ring
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
def weakRing : Subalgebra ℂ (ℍ → ℂ) := {
  carrier := {f | Weak f}
  algebraMap_mem' := Weak.const
  , add_mem' := Weak.add
  mul_mem' := Weak.mul
}
abbrev R := ↥weakRing
def atPoint (τ : ℍ) : R →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ℍ => ℂ) τ).comp weakRing.val
variable {u v : R}
lemma weak (u : R) : Weak (fun τ => atPoint τ u) := u.property
lemma values (h : ∀ τ, atPoint τ u = atPoint τ v) : u = v :=
  Subtype.ext (funext h)
lemma nonzero (h : u ≠ 0) : ∃ τ, atPoint τ u ≠ 0 := by
  by_contra! ha
  apply h
  exact values fun τ => by rw [ha,map_zero]
instance : IsDomain R := by
  have : NoZeroDivisors R := ⟨by
    intro u v h
    have hh : (fun τ => atPoint τ u) * (fun τ => atPoint τ v) = 0 := by
      funext τ
      simp only [Pi.mul_apply,← map_mul,h,map_zero,Pi.zero_apply]
    exact ((UpperHalfPlane.mul_eq_zero_iff (weak u).hol (weak v).hol).mp hh).imp
      (fun e => Subtype.ext e) (fun e => Subtype.ext e)⟩
  exact NoZeroDivisors.to_isDomain _
def j : R := ⟨invariant,invariant_weak⟩
def moveEquiv (A : DM.SL) : R ≃+* R where
  toFun u := ⟨changeAt A u.val,(weak u).move A⟩
  invFun u := ⟨changeAt A⁻¹ u.val,(weak u).move A⁻¹⟩
  left_inv u := Subtype.ext (by
    change changeAt A⁻¹ (changeAt A u.val) = u.val
    rw [← change_mul,inv_mul_cancel,change_one])
  right_inv u := Subtype.ext (by
    change changeAt A (changeAt A⁻¹ u.val) = u.val
    rw [← change_mul,mul_inv_cancel,change_one])
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
def move : DM.SL →* R ≃+* R where
  toFun := moveEquiv
  map_one' := RingEquiv.ext fun u => Subtype.ext (change_one u.val)
  map_mul' A B := RingEquiv.ext fun u => Subtype.ext (change_mul A B u.val)
lemma move_at (A : DM.SL) (u : R) (τ : ℍ) :
    atPoint τ (move A u) = atPoint (A⁻¹ • τ) u := rfl
lemma move_j (A : DM.SL) : move A j = j := Subtype.ext (invariant_change _)
lemma move_c (A : DM.SL) (z : ℂ) :
    move A (algebraMap ℂ R z) = algebraMap ℂ R z := rfl
abbrev E := FractionRing R
abbrev liftR : R →+* E := algebraMap R E
lemma liftR_inj : Function.Injective liftR := IsFractionRing.injective R E
def act : DM.SL →* E ≃+* E :=
  (IsFractionRing.ringEquivOfRingEquivHom R E).comp move
lemma act_lift (A : DM.SL) (u : R) : act A (liftR u) = liftR (move A u) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
lemma act_c (A : DM.SL) (z : ℂ) : act A (algebraMap ℂ E z) = algebraMap ℂ E z := by
  rw [IsScalarTower.algebraMap_apply ℂ R E,act_lift,move_c]
end GLPrime.ModularField
end
end
-- World.J
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
def Stable (u : R) := ∀ A, move A u = u
lemma Stable.law (h : Stable u) (A : DM.SL) (τ : ℍ) :
    atPoint (A • τ) u = atPoint τ u := by
  simpa only [move_at,inv_inv] using congrArg (atPoint τ) (h A⁻¹)
lemma Stable.slash (h : Stable u) (A : DM.SL) :
    (fun τ => atPoint τ u) ∣[(0:ℤ)] A = fun τ => atPoint τ u :=
  Registry.slash_of fun τ => by rw [Registry.top,zpow_zero,one_mul];exact h.law A τ
lemma Stable.const (h : Stable u) (hh : IsBoundedAtImInfty (fun τ => atPoint τ u)) :
    ∃ z, u = algebraMap ℂ R z := by
  have hs : Registry.Scalar 1 0 (fun τ => atPoint τ u) :=
    ⟨(weak u).hol,fun A _ => h.slash A,fun A => by rw [h.slash];exact hh⟩
  obtain ⟨z,hz⟩ := hs.constant
  exact ⟨z,Subtype.ext hz⟩
lemma Stable.period (h : Stable u) (τ : ℍ) :
    atPoint ((↑(1:ℕ):ℝ) +ᵥ τ) u = atPoint τ u := by
  simpa only [Registry.at_trans,Int.cast_one,Nat.cast_one] using
    congrFun (h.slash (trans 1)) τ
lemma lead_j : Leading 1 (-1) (fun τ => atPoint τ j) 1 := by
  change Leading 1 (-1) invariant 1
  simpa using Registry.invariant_level.lead 1
lemma lead_pow (m : ℕ) : Leading 1 (-(m:ℤ)) (fun τ => atPoint τ (j^m)) 1 := by
  simp only [map_pow]
  induction m with
  | zero => simpa using (Leading.const (N:=1) 1)
  | succ n ih =>
    simpa only [Nat.cast_succ,neg_add,pow_succ,one_mul] using ih.mul lead_j
open Polynomial
lemma Stable.expression_aux (h : Stable u) (hc : Leading 1 (-(m:ℤ)) (fun τ => atPoint τ u) z) :
    ∃ P : Polynomial ℂ, aeval j P = u := by
  induction m generalizing u z with
  | zero =>
    simp only [Nat.cast_zero,neg_zero,Leading.zero] at hc
    obtain ⟨x,hx⟩ := h.const (Registry.limit_bdd hc)
    exact ⟨C x,by rw [aeval_C,hx]⟩
  | succ n ih =>
    let v := u - algebraMap ℂ R z * j^(n+1)
    have hv : Stable v := by intro A; simp only [v,map_sub,h A,map_mul,map_pow,move_j,move_c]
    have hl : Leading 1 (-(↑(n+1:ℕ):ℤ)) (fun τ => atPoint τ v) 0 := by
      simpa only [v,map_sub,map_mul,AlgHom.commutes,show ∀ z : ℂ, algebraMap ℂ ℂ z = z from fun _ => rfl,
        mul_one,sub_self] using hc.sub ((lead_pow (n+1)).scale z)
    obtain ⟨x,hx⟩ := Leading.next hl (weak v).hol hv.period
    rw [show -(↑(n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega] at hx
    obtain ⟨P,hP⟩ := ih hv hx
    exact ⟨P + C z * X^(n+1),by rw [map_add,hP,map_mul,aeval_C,map_pow,aeval_X,sub_add_cancel]⟩
lemma Stable.expression (h : Stable u) : ∃ P : Polynomial ℂ, aeval j P = u := by
  obtain ⟨n,hn⟩ := (weak u).growth
  exact h.expression_aux hn
end GLPrime.ModularField
end
end
-- World.Orbit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
lemma finite_move (u : R) : (Set.range fun A => move A u).Finite := by
  apply Set.Finite.of_finite_image (f:=Subtype.val) _ (Set.injOn_of_injective Subtype.val_injective)
  exact (weak u).orb.subset (by rintro _ ⟨_,⟨A,rfl⟩,rfl⟩;exact ⟨A,rfl⟩)
def deck (u : R) := (finite_move u).toFinset
lemma mem_deck : v ∈ deck u ↔ ∃ A, move A u = v := by
  rw [deck,Set.Finite.mem_toFinset]
  rfl
lemma in_deck (u : R) : u ∈ deck u := mem_deck.mpr ⟨1,by simp⟩
lemma move_deck (A : DM.SL) (u : R) : (deck u).image (move A) = deck u := by
  ext v
  rw [mem_image,mem_deck]
  constructor
  · rintro ⟨_,hx,rfl⟩
    obtain ⟨B,rfl⟩ := mem_deck.mp hx
    exact ⟨A*B,by rw [map_mul];rfl⟩
  rintro ⟨B,rfl⟩
  refine ⟨_,mem_deck.mpr ⟨A⁻¹*B,rfl⟩,?_⟩
  change (move A * move (A⁻¹*B)) u = _
  rw [← map_mul,mul_inv_cancel_left]
lemma deck_product {D : Type*} [CommMonoid D] (A : DM.SL) (u : R) (F : R → D) :
    ∏ v ∈ deck u, F (move A v) = ∏ v ∈ deck u, F v := by
  calc
    _ = ∏ v ∈ (deck u).image (move A), F v :=
      (prod_image (Set.injOn_of_injective (move A).injective)).symm
    _ = _ := by rw [move_deck]
lemma norm_fixed (u : R) : Stable (∏ v ∈ deck u, v) := by
  intro A
  rw [map_prod]
  exact deck_product A u id
lemma norm_nonzero (hu : u ≠ 0) : ∏ v ∈ deck u, v ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun v hv => ?_
  obtain ⟨A,rfl⟩ := mem_deck.mp hv
  rw [Ne,← map_zero (move A)]
  exact (move A).injective.ne hu
theorem fraction (a : E) : ∃ u v : R, v ≠ 0 ∧ Stable v ∧ a * liftR v = liftR u := by
  obtain ⟨s,t,ht,he⟩ := IsFractionRing.div_surjective R a
  have h : t ∣ ∏ v ∈ deck t, v := dvd_prod_of_mem id (in_deck t)
  obtain ⟨q,hq⟩ := h
  refine ⟨s*q,_,norm_nonzero (nonZeroDivisors.ne_zero ht),norm_fixed t,?_⟩
  rw [hq,map_mul,map_mul,← mul_assoc,← he]
  exact congrArg (· * liftR q) (div_mul_cancel₀ _ (map_ne_zero_of_mem_nonZeroDivisors _ liftR_inj ht))
lemma move_iff {a : E} (h : a * liftR v = liftR u) (hv : v ≠ 0) (hs : Stable v) :
    act A a = a ↔ move A u = u := by
  have hn : liftR v ≠ 0 := by rw [Ne,← map_zero liftR]; exact liftR_inj.ne hv
  rw [← liftR_inj.eq_iff,← act_lift,← h,map_mul,act_lift,hs A,mul_left_inj' hn]
end GLPrime.ModularField
end
end
-- World.Surjective
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
lemma j_at (τ : ℍ) : atPoint τ j = invariant τ := rfl
set_option maxHeartbeats 450000 in
lemma j_onto : Function.Surjective invariant := by
  intro z
  by_contra! hn
  let f := fun τ => invariant τ - z
  have he : ∀ τ, f τ ≠ 0 := fun τ => sub_ne_zero.mpr (hn τ)
  have ho : MDiff f := Registry.invariant_level.hol.sub mdifferentiable_const
  let g := fun τ => (f τ)⁻¹
  have g0 : Leading 1 1 g 1 := by
    have ht : Leading 1 (-1) invariant 1 := lead_j
    have hf : Leading 1 (-1) f 1 := by
      simpa only [f,sub_zero] using ht.sub ((Leading.const z).before (by decide))
    simpa only [g,neg_neg,inv_one] using hf.inv one_ne_zero
  have gh : ∀ A, changeAt A g = g := by
    intro A
    funext τ
    unfold changeAt g f
    rw [show invariant (A⁻¹ • τ) = invariant τ from congrFun (invariant_change A) τ]
  have ha : ∀ A : DM.SL, g ∣[(0:ℤ)] A = g := by
    intro A
    exact Registry.slash_of fun τ => by
      rw [Registry.top,zpow_zero,one_mul]
      simpa only [changeAt,inv_inv] using congrFun (gh A⁻¹) τ
  have ht : Tendsto g atImInfty (𝓝 0) := g0.later (by decide)
  have hv : Registry.Scalar 1 0 g :=
    ⟨Registry.hol_inv ho he,fun A _ => ha A,fun A => by rw [ha];exact Registry.limit_bdd ht⟩
  obtain ⟨w,eq⟩ := hv.constant
  rw [eq] at ht
  have hw0 : w = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  obtain ⟨τ⟩ := (inferInstance : Nonempty ℍ)
  exact inv_ne_zero (he τ) ((congrFun eq τ).trans hw0)
end GLPrime.ModularField
end
end
-- World.Subfield
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
def space {G : Type*} [Group G] (ρ : DM.SL →* G) : Subfield E := {
  carrier := {a | ∀ A : DM.SL, ρ A = 1 → act A a = a}
  zero_mem' := fun _ _ => map_zero _
  one_mem' := fun _ _ => map_one _
  inv_mem' := by
    intro a ha A h
    rw [map_inv₀,ha A h]
  , add_mem' := by
    intro a b ha hb A h
    rw [map_add,ha A h,hb A h]
  neg_mem' := by
    intro a ha A h
    rw [map_neg,ha A h]
  mul_mem' := by
    intro a b ha hb A h
    rw [map_mul,ha A h,hb A h]
}
abbrev principal (N : ℕ) := space (label N)
abbrev full := space (1 : DM.SL →* Unit)
lemma full_iff : a ∈ full ↔ ∀ A, act A a = a :=
  ⟨fun h A => h A rfl,fun h A _ => h A⟩
lemma full_generated (S : Subfield E) (hc : ∀ z : ℂ, algebraMap ℂ E z ∈ S)
    (hj : liftR j ∈ S) : full ≤ S := by
  have pol : ∀ u : R, Stable u → liftR u ∈ S := by
    intro u hu
    obtain ⟨P,hP⟩ := hu.expression
    rw [← hP]
    clear hP
    induction P using Polynomial.induction_on' with
    | add P Q hp hq => rw [map_add,map_add];exact S.add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,
        Polynomial.aeval_X,map_mul,map_pow]
      refine S.mul_mem ?_ (S.pow_mem hj _)
      have hh := hc c
      rw [IsScalarTower.algebraMap_apply ℂ R E] at hh
      exact hh
  intro a ha
  obtain ⟨u,v,hv,hs,h⟩ := fraction a
  have hu : Stable u := fun A => (move_iff h hv hs).mp (full_iff.mp ha A)
  have hn : liftR v ≠ 0 := by rw [Ne,← map_zero liftR]; exact liftR_inj.ne hv
  exact (div_eq_iff hn).mpr h.symm ▸ S.div_mem (pol u hu) (pol v hs)
variable {G : Type*} [Group G] {ρ : DM.SL →* G}
lemma act_equal (ha : a ∈ space ρ) (h : ρ A = ρ B) : act A a = act B a := by
  have he := ha (B⁻¹ * A) (by rw [map_mul,map_inv,h,inv_mul_cancel])
  have ht := congrArg (act B) he
  change (act B * act (B⁻¹ * A)) a = _ at ht
  rwa [← map_mul,mul_inv_cancel_left] at ht
lemma full_le (ρ : DM.SL →* G) : full ≤ space ρ :=
  fun _ ha A _ => full_iff.mp ha A
lemma full_c (z : ℂ) : algebraMap ℂ E z ∈ full :=
  full_iff.mpr fun A => act_c A z
lemma full_j : liftR j ∈ full := full_iff.mpr fun A => by rw [act_lift,move_j]
end GLPrime.ModularField
end
end
-- World.Grid
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
def reduceRow (N : ℕ) (r : Fin 2 → ℤ) : Fin 2 → ZMod N := (↑) ∘ r
def rotate (A : DM.SL) (α : Fin 2 → ZMod N) : Fin 2 → ZMod N := α ᵥ* DM.reduce N A
lemma reduce_rotate (N : ℕ) (A : DM.SL) (r : Fin 2 → ℤ) :
    reduceRow N (r ᵥ* A) = rotate A (reduceRow N r) := by
  funext j
  simp [rotate,reduceRow,vecMul,dotProduct,Fin.sum_univ_two]
lemma rotate_mul (A B : DM.SL) (α : Fin 2 → ZMod N) :
    rotate B (rotate A α) = rotate (A*B) α := by
  rw [rotate,rotate,rotate,vecMul_vecMul,map_mul];rfl
lemma rotate_one (α : Fin 2 → ZMod N) : rotate 1 α = α := by
  rw [rotate,map_one];exact vecMul_one _
lemma rotate_inj (A : DM.SL) :
    Function.Injective (rotate (N:=N) A) :=
  Function.LeftInverse.injective (g:=rotate A⁻¹) fun x => by
    rw [rotate_mul,mul_inv_cancel,rotate_one]
def pairChange (A : DM.SL) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun r := r ᵥ* A
  invFun r := r ᵥ* (A⁻¹).val
  left_inv r := by
    dsimp only
    rw [vecMul_vecMul]
    change r ᵥ* (A*A⁻¹).val = r
    rw [mul_inv_cancel]
    exact vecMul_one _
  right_inv r := by
    dsimp only
    rw [vecMul_vecMul]
    change r ᵥ* (A⁻¹*A).val = r
    rw [inv_mul_cancel]
    exact vecMul_one _
def grain (α : Fin 2 → ZMod N) (τ : ℍ) (r : Fin 2 → ℤ) : ℂ :=
  if reduceRow N r = α then eisSummand 12 r τ else 0
def raw (α : Fin 2 → ZMod N) (τ : ℍ) := ∑' r, grain α τ r
lemma summable_grain (α : Fin 2 → ZMod N) (τ : ℍ) : Summable (grain α τ) := by
  apply ((summable_eisSummand (k:=12) (by decide) τ).indicator {r | reduceRow N r = α}).congr
  intro r
  simp [Set.indicator,grain]
lemma raw_law (α : Fin 2 → ZMod N) (A : DM.SL) (τ : ℍ) :
    raw α (A • τ) = Registry.top 12 A τ * raw (rotate A α) τ := by
  rw [raw,raw,← (pairChange A).tsum_eq (grain (rotate A α) τ),← tsum_mul_left]
  exact tsum_congr fun r => by
    change grain α (A • τ) r = Registry.top 12 A τ * grain (rotate A α) τ (r ᵥ* A)
    simp only [grain,reduce_rotate,(rotate_inj A).eq_iff,eisSummand_SL2_apply,Registry.top]
    split <;> simp
def lane (α : Fin 2 → ZMod N) (τ : ℍ) (m : ℤ) := ∑' y : ℤ, grain α τ ![m,y]
lemma raw_lanes (α : Fin 2 → ZMod N) (τ : ℍ) :
    raw α τ = lane α τ 0 + (∑' m : ℕ+, lane α τ m) + (∑' m : ℕ+, lane (-α) τ m) := by
  have hs : Summable fun p : ℤ × ℤ => grain α τ ![p.1,p.2] :=
    (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_grain α τ)
  have h : raw α τ = ∑' m, lane α τ m := by
    rw [raw,← (finTwoArrowEquiv ℤ).symm.tsum_eq]
    exact hs.tsum_prod
  have ht : Summable (lane α τ) := hs.prod
  rw [h,tsum_int_eq_zero_add_tsum_pnat ht]
  congr 1
  exact tsum_congr fun m => by
    rw [lane,lane,← tsum_comp_neg]
    refine tsum_congr fun y => ?_
    have he : reduceRow N ![-(m:ℤ),-y] = -reduceRow N ![(m:ℤ),y] := by
      funext i; fin_cases i <;> simp [reduceRow]
    simp only [grain,he,neg_eq_iff_eq_neg]
    split
    · simp only [eisSummand,cons_val_zero,cons_val_one,Int.cast_neg,neg_mul,← neg_add]
      norm_num; ring
    rfl
end GLPrime.ModularField
end
end
-- World.Horizontal
section
namespace GLPrime.BaseWorldHorizontal
alias zpow_negBase := zpow_neg
end GLPrime.BaseWorldHorizontal
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
def phase (b : ZMod N) := omegaN N ^ b.val
omit [NeZero N] in
lemma phase_ne (b : ZMod N) : phase b ≠ 0 := pow_ne_zero _ (omega_ne _)
lemma phase_norm (b : ZMod N) : ‖phase b‖ = 1 := by
  rw [phase,norm_pow,(omega_primitive N).norm'_eq_one (NeZero.ne N),one_pow]
lemma phase_inj : Function.Injective (phase (N:=N)) := by
  intro a b h
  have he : omegaN N ^ (a.val:ℤ) = omegaN N ^ (b.val:ℤ) := by
    rw [zpow_natCast,zpow_natCast];exact h
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using (Registry.omega_iff _ _).mp he
def fee (N : ℕ) : ℂ := ((-2 * π * Complex.I) ^ 12 / (Nat.factorial 11:ℂ)) / (N:ℂ)^12
lemma fee_ne (N : ℕ) [NeZero N] : fee N ≠ 0 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold fee
  exact div_ne_zero (div_ne_zero (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero))
    (by exact_mod_cast Nat.factorial_ne_zero _)) (pow_ne_zero _ hn)
def offset (m : ℕ+) (b : ZMod N) (τ : ℍ) : ℍ :=
  ⟨((m:ℕ)* (τ:ℂ) + b.val) / N,by
    simp only [Complex.div_natCast_im,Complex.add_im,Complex.natCast_im,
      Complex.mul_im,Complex.natCast_re,zero_mul,add_zero]
    exact div_pos (mul_pos (Nat.cast_pos.mpr m.prop) τ.im_pos) (Nat.cast_pos.mpr (NeZero.pos N))⟩
lemma at_offset (m : ℕ+) (b : ZMod N) (τ : ℍ) :
    Complex.exp (2 * π * Complex.I * offset m b τ) = phase b * qt N τ ^ (m:ℕ) := by
  unfold phase omegaN Registry.qt Function.Periodic.qParam offset
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  change 2 * (π:ℂ) * Complex.I * (((m:ℕ)*(τ:ℂ)+b.val)/N) = _
  push_cast
  ring
omit [NeZero N] in
lemma row_eq {b m : ℤ} :
    reduceRow N ![m,b] = α ↔ (m:ZMod N) = α 0 ∧ (b:ZMod N) = α 1 := by
  constructor
  · intro he
    exact ⟨congrFun he 0,congrFun he 1⟩
  rintro ⟨h,k⟩
  funext j;fin_cases j <;> assumption
lemma reduce_lane (m : ℕ+) (α : Fin 2 → ZMod N) (τ : ℍ) (h : ((m:ℕ):ZMod N) = α 0) :
    lane α τ m =
      (∑' t : ℤ, 1 / ((offset m (α 1) τ:ℂ) + t)^12) / (N:ℂ)^12 := by
  let s : ℤ → ℤ := fun t => (α 1).val + (N:ℤ)*t
  have hn : (N:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hc : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hi : Function.Injective s := fun _ _ he => mul_left_cancel₀ hn (add_left_cancel he)
  have hz : ∀ b : ℤ, b ∉ Set.range s → grain α τ ![(m:ℤ),b] = 0 := by
    intro b hb
    unfold grain
    apply ite_eq_right;intro he
    have ht : (N:ℤ) ∣ b - (α 1).val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,
        ZMod.natCast_zmod_val,(row_eq.mp he).2,sub_self]
    obtain ⟨t,ht⟩ := ht
    exact hb ⟨t,by unfold s; rw [← ht];ring⟩
  have ht : Function.support (fun b => grain α τ ![(m:ℤ),b]) ⊆ Set.range s :=
    fun b hb => by_contra fun e => hb (hz b e)
  rw [lane,← hi.tsum_eq ht,← tsum_div_const]
  exact tsum_congr fun t => by
    simp only [grain,row_eq,s,Int.cast_add,Int.cast_natCast,Int.cast_mul,
      ZMod.natCast_self,ZMod.natCast_zmod_val,h,zero_mul,add_zero,and_self,ite_true,
      eisSummand,Matrix.cons_val_zero,Matrix.cons_val_one,GLPrime.BaseWorldHorizontal.zpow_negBase]
    change _ = 1 / ((((m:ℕ)*(τ:ℂ)+(α 1).val)/N)+t)^12 / (N:ℂ)^12
    rw [show (12:ℤ) = (↑(12:ℕ)) by rfl,zpow_natCast,one_div,div_eq_mul_inv,← mul_inv,
      ← mul_pow]
    congr 2
    field_simp
    ring
end GLPrime.ModularField
end
end
-- World.Charge
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
def leg (α : Fin 2 → ZMod N) (m d : ℕ) :=
  if (m:ZMod N) = α 0 then (d:ℂ)^11 * phase (α 1)^d else 0
def charge (α : Fin 2 → ZMod N) (n : ℕ) :=
  ∑ r ∈ n.divisorsAntidiagonal, leg α r.1 r.2
def pairTerm (α : Fin 2 → ZMod N) (z : ℂ) (p : ℕ+ × ℕ+) :=
  leg α p.1 p.2 * z ^ (p.1 * p.2 : ℕ)
lemma sum_pairTerm (α : Fin 2 → ZMod N) (hz : ‖z‖ < 1) : Summable (pairTerm α z) := by
  refine Summable.of_norm_bounded (summable_prod_mul_pow 11 hz).norm (fun p => ?_)
  simp only [pairTerm,leg,norm_mul,norm_pow]
  split
  · rw [norm_mul, norm_pow,norm_pow,phase_norm,one_pow,mul_one]
  simp only [norm_zero,zero_mul]
  positivity
lemma charge_sum (α : Fin 2 → ZMod N) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => charge α n * z ^ n)
      (∑' m : ℕ+, ∑' d : ℕ+, pairTerm α z (m,d)) := by
  have hs := sum_pairTerm α hz
  rw [← hs.tsum_prod]
  have h : Summable (pairTerm α z ∘ sigmaAntidiagonalEquivProd) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hs
  have hh : HasSum (fun n : ℕ+ => charge α n * z ^ (n:ℕ))
      (∑' p, pairTerm α z p) := by
    rw [← sigmaAntidiagonalEquivProd.tsum_eq (pairTerm α z)]
    apply h.hasSum.sigma
    intro n
    convert hasSum_fintype _ using 1
    rw [charge,sum_mul,← sum_attach]
    symm
    exact sum_congr rfl fun r _ => by
      change leg α r.val.1 r.val.2 * z^(r.val.1*r.val.2) = _
      rw [(Nat.mem_divisorsAntidiagonal.mp r.property).1]
  simpa [charge] using (hasSum_pnat_iff (f:=fun n => charge α n * z ^ n)).mp hh
lemma lane_fourier (α : Fin 2 → ZMod N) (τ : ℍ) (m : ℕ+) :
    lane α τ m = fee N * ∑' d : ℕ+, pairTerm α (qt N τ) (m,d) := by
  by_cases h : ((m:ℕ):ZMod N) = α 0
  · rw [reduce_lane m α τ h,qExpansion_identity_pnat (k:=11) (by decide),at_offset]
    simp only [fee,pairTerm,leg,h,ite_true,mul_pow,← pow_mul,← mul_assoc,div_mul_eq_mul_div]
  have h0 (y : ℤ) : grain α τ ![(m:ℤ),y] = 0 := by
    simp [grain,row_eq,h]
  simp [lane,h0,pairTerm,leg,h]
end GLPrime.ModularField
end
end
-- World.Disk
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
def diskSum (c : ℕ → ℂ) (z : ℂ) := ∑' n, c n * z ^ n
def InDisk (c : ℕ → ℂ) := ∀ z : ℂ, ‖z‖ < 1 → Summable fun n => c n * z ^ n
open Metric
lemma InDisk.series {c : ℕ → ℂ} (h : InDisk c) :
    HasFPowerSeriesOnBall (diskSum c) (.ofScalars ℂ c) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    rcases eq_or_ne r 0 with rfl | hr'
    · simp
    lift r to NNReal using hr.ne_top
    let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
    apply FormalMultilinearSeries.le_radius_of_summable
    simpa [norm_mul,mul_comm] using (h r (by simpa using hr)).norm
  · simp
  intro y hy
  rw [← ENNReal.coe_one, eball_coe, NNReal.coe_one,mem_ball_zero_iff] at hy
  simpa [mul_comm,diskSum] using (h y hy).hasSum
lemma InDisk.analytic {c : ℕ → ℂ} (h : InDisk c) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (diskSum c) z := by
  apply h.series.analyticAt_of_mem
  rw [← ENNReal.coe_one,eball_coe,NNReal.coe_one,mem_ball_zero_iff];exact hz
lemma qt_inside [NeZero N] (τ : ℍ) : ‖Registry.qt N τ‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr (NeZero.pos N)) τ.im_pos
lemma InDisk.hol {c : ℕ → ℂ} (h : InDisk c) (N : ℕ) [NeZero N] :
    MDiff (fun τ => diskSum c (Registry.qt N τ)) := fun τ =>
  (h.analytic (qt_inside _)).differentiableAt.mdifferentiableAt.comp τ (Registry.qt_hol N τ)
end GLPrime.ModularField
end
end
-- Coeff.Small
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
def overBag (A : (Subalgebra ℚ ℂ)) : Subring (PowerSeries ℂ) := {
  carrier := {F | ∀ n, F.coeff n ∈ A}
  zero_mem' n := by simp
  one_mem' n := by rw [PowerSeries.coeff_one]; split <;> simp
  , add_mem' {F G} h g n := by rw [map_add];exact A.add_mem (h n) (g n)
  neg_mem' {F} h n := by rw [map_neg];exact A.neg_mem (h n)
  mul_mem' {F G} h g n := by
    rw [PowerSeries.coeff_mul]
    exact A.sum_mem fun i _ => A.mul_mem (h _) (g _)
}
lemma over_iff : F ∈ overBag A ↔ ∀ n, F.coeff n ∈ A := Iff.rfl
lemma over_mono (h : A ≤ B) : overBag A ≤ overBag B :=
  fun _ hf => over_iff.mpr fun n => h (over_iff.mp hf n)
def collected : Subalgebra ℂ (PowerSeries ℂ) := {
  carrier := {F | ∃ A : (Subalgebra ℚ ℂ), A.FG ∧ F ∈ overBag A}
  zero_mem' := ⟨⊥,Subalgebra.fg_bot,zero_mem _⟩
  one_mem' := ⟨⊥,Subalgebra.fg_bot,one_mem _⟩
  , add_mem' := by
    rintro F G ⟨A,hA,h⟩ ⟨B,hB,g⟩
    exact ⟨_,hA.sup hB,add_mem (over_mono le_sup_left h) (over_mono le_sup_right g)⟩
  mul_mem' := by
    rintro F G ⟨A,hA,h⟩ ⟨B,hB,g⟩
    exact ⟨_,hA.sup hB,mul_mem (over_mono le_sup_left h) (over_mono le_sup_right g)⟩
  algebraMap_mem' z := by
    refine ⟨_,Subalgebra.fg_adjoin_finset ({z}:Finset ℂ),over_iff.mpr ?_⟩
    intro n
    change PowerSeries.coeff n (PowerSeries.C z) ∈ _
    rw [PowerSeries.coeff_C]
    split
    · exact Algebra.subset_adjoin (by simp)
    · exact zero_mem _
}
lemma collected_iff : F ∈ collected ↔ ∃ A : (Subalgebra ℚ ℂ), A.FG ∧ F ∈ overBag A := Iff.rfl
lemma gather {ι : Type*} (s : Finset ι) (g : ι → (PowerSeries ℂ)) (h : ∀ i ∈ s, g i ∈ collected) :
    ∃ A : (Subalgebra ℚ ℂ), A.FG ∧ ∀ i ∈ s, g i ∈ overBag A := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥,Subalgebra.fg_bot,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨A,hA,hg⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨B,hB,hb⟩ := collected_iff.mp (h i (mem_insert_self _ _))
    refine ⟨_,hA.sup hB,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact over_mono le_sup_right hb
    · exact over_mono le_sup_left (hg j hj)
lemma over_eval (h : ∀ i ∈ U.support, U.coeff i ∈ overBag A) (hf : F ∈ overBag A) :
    U.eval F ∈ overBag A := by
  rw [Polynomial.eval_eq_sum,Polynomial.sum]
  exact (overBag A).sum_mem fun i hi => mul_mem (h i hi) (pow_mem hf i)
end GLPrime.Eisen.Coeff
end
end
-- Coeff.Initial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open PowerSeries (coeff)
lemma leading_mul (h : PowerSeries.X ^ n ∣ F) (g : PowerSeries.X ^ d ∣ G) :
    PowerSeries.coeff (n+d) (F*G) = PowerSeries.coeff n F * PowerSeries.coeff d G := by
  obtain ⟨J,rfl⟩ := h
  obtain ⟨K,rfl⟩ := g
  rw [mul_mul_mul_comm,← pow_add]
  have he (r : ℕ) (H : (PowerSeries ℂ)) : PowerSeries.coeff r (PowerSeries.X^r * H) = PowerSeries.coeff 0 H := by
    simpa using PowerSeries.coeff_X_pow_mul H r 0
  rw [he,he,he,PowerSeries.coeff_zero_eq_constantCoeff,map_mul]
lemma leading_exists (hf : F ≠ 0) :
    ∃ d : ℕ, PowerSeries.X ^ d ∣ F ∧ PowerSeries.coeff d F ≠ 0 := by
  have h : ∃ d : ℕ, PowerSeries.coeff d F ≠ 0 := by
    by_contra! he
    exact hf (PowerSeries.ext fun n => by simp [he])
  exact ⟨Nat.find h, PowerSeries.X_pow_dvd_iff.mpr fun m hm =>
    not_ne_iff.mp (Nat.find_min h hm), Nat.find_spec h⟩
def takeTerms (F : (PowerSeries ℂ)) (n : ℕ) : (PowerSeries ℂ) :=
  PowerSeries.mk (fun i => if i < n then F.coeff i else 0)
lemma take_mem (h : ∀ i < n, F.coeff i ∈ A) : takeTerms F n ∈ overBag A := by
  refine over_iff.mpr fun i => ?_
  rw [takeTerms,PowerSeries.coeff_mk]
  split
  · exact h i ‹_›
  · exact zero_mem _
lemma take_divides (F : (PowerSeries ℂ)) (n : ℕ) : PowerSeries.X^n ∣ takeTerms F n - F := by
  refine PowerSeries.X_pow_dvd_iff.mpr fun m hm => ?_
  simp [takeTerms,hm]
lemma root_term (hu : U = (Polynomial.X - Polynomial.C F) * V)
    (hv : PowerSeries.X ^ d ∣ V.eval F) (hn : d < n) :
    PowerSeries.coeff (n+d) (U.eval (takeTerms F n)) = -PowerSeries.coeff n F * PowerSeries.coeff d (V.eval F) := by
  let G := takeTerms F n
  have he : PowerSeries.X^n ∣ V.eval G - V.eval F :=
    (take_divides F n).trans (Polynomial.sub_dvd_eval_sub _ _ V)
  have hd : PowerSeries.X^d ∣ V.eval G :=
    by simpa using dvd_add ((pow_dvd_pow _ hn.le).trans he) hv
  have hc : PowerSeries.coeff d (V.eval G) = PowerSeries.coeff d (V.eval F) := by
    have h := PowerSeries.X_pow_dvd_iff.mp he d hn
    rwa [map_sub, sub_eq_zero] at h
  rw [hu,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    leading_mul (take_divides F n) hd,hc,map_sub]
  simp [takeTerms]
end GLPrime.Eisen.Coeff
end
end
-- Coeff.Root
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
lemma root_collected (h : ∀ i ∈ U.support, U.coeff i ∈ collected)
    (hu : U = (Polynomial.X - Polynomial.C F) * V) (hv : V.eval F ≠ 0) :
    F ∈ collected := by
  obtain ⟨A,hA,ha⟩ := gather U.support U.coeff h
  obtain ⟨d,hd,hne⟩ := leading_exists hv
  let α := PowerSeries.coeff d (V.eval F)
  let S : Finset ℂ := insert α⁻¹ ((range (d+1)).image fun i => F.coeff i)
  let B := A ⊔ Algebra.adjoin ℚ (↑S : Set ℂ)
  have hs {w : ℂ} (h : w ∈ S) : w ∈ B :=
    (show Algebra.adjoin ℚ (↑S : Set ℂ) ≤ B from le_sup_right) (Algebra.subset_adjoin h)
  refine collected_iff.mpr ⟨B,hA.sup (Subalgebra.fg_adjoin_finset S),over_iff.mpr ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : d < n
    · have hm : U.eval (takeTerms F n) ∈ overBag B :=
        over_eval (fun i hi => over_mono le_sup_left (ha i hi)) (take_mem ih)
      have hc := over_iff.mp hm (n+d)
      rw [root_term hu hd hn] at hc
      have hz := B.neg_mem (B.mul_mem hc (hs (mem_insert_self _ _)))
      rw [mul_assoc,mul_inv_cancel₀ hne,mul_one,neg_neg] at hz
      exact hz
    · exact hs (mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (by omega))))
def splitPoly (S : Finset (PowerSeries ℂ)) : Polynomial (PowerSeries ℂ) := ∏ x ∈ S, (Polynomial.X - Polynomial.C x)
theorem split_collected (S : Finset (PowerSeries ℂ)) (h : ∀ j : ℕ, S.val.esymm j ∈ collected)
    (hf : F ∈ S) : F ∈ collected := by
  apply root_collected (U:=splitPoly S) (V:=splitPoly (S.erase F))
  · intro i hi
    have hdeg : (splitPoly S).natDegree = S.card := 
      Polynomial.natDegree_multiset_prod_X_sub_C_eq_card S.val
    have hle : i ≤ S.val.card := (Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hi)).trans hdeg.le
    change (S.val.map (fun t => Polynomial.X - Polynomial.C t)).prod.coeff i ∈ collected
    rw [Multiset.prod_X_sub_C_coeff _ hle]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (h _)
  · exact (mul_prod_erase S (fun x => Polynomial.X - Polynomial.C x) hf).symm
  · rw [splitPoly,Polynomial.eval_prod]
    apply prod_ne_zero_iff.mpr
    intro y hy
    rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact sub_ne_zero.mpr (mem_erase.mp hy).1.symm
end GLPrime.Eisen.Coeff
end
end
-- Coeff.Level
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
lemma eisen_collected (hk : 3 ≤ k) (he : Even k) :
    qExpansion 1 (E hk) ∈ collected := by
  let c : ℂ := -(2*k/bernoulli k : ℂ)
  let A := Algebra.adjoin ℚ (({c} : Finset ℂ) : Set ℂ)
  have h : c ∈ A := Algebra.subset_adjoin (by simp)
  refine collected_iff.mpr ⟨A,Subalgebra.fg_adjoin_finset _,over_iff.mpr ?_⟩
  intro m
  rw [EisensteinSeries.E_qExpansion_coeff hk he]
  split
  · exact one_mem _
  · exact A.mul_mem h (A.natCast_mem _)
lemma full_one (f : ModularForm 𝒮ℒ l) : qExpansion 1 f ∈ collected := by
  let φ := qExpansionAlgHom 1 one_pos one_mem_strictPeriods_SL
  have h : ⊤ ≤ collected.comap φ := by
    rw [← adjoin_E₄_E₆_eq_top,Algebra.adjoin_le_iff]
    rintro _ (rfl|h)
    · rw [SetLike.mem_coe,Subalgebra.mem_comap]
      simp only [φ,qExpansionAlgHom_apply]
      exact eisen_collected (k:=4) (by decide) (by decide)
    · rw [Set.mem_singleton_iff] at h
      subst h
      rw [SetLike.mem_coe,Subalgebra.mem_comap]
      simp only [φ,qExpansionAlgHom_apply]
      exact eisen_collected (k:=6) (by decide) (by decide)
  have hg : φ (DirectSum.of _ l f) ∈ collected := h (show DirectSum.of _ l f ∈ ⊤ from trivial)
  simpa only [φ,qExpansionAlgHom_apply] using hg
open Function.Periodic (qParam)
lemma param_pow [NeZero N] (τ : ℍ) : qParam N τ ^ N = qParam 1 τ := by
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [qParam,qParam,← Complex.exp_nat_mul]
  push_cast
  congr 1
  field_simp
def SeriesAt (f : ℍ → ℂ) (F : (PowerSeries ℂ)) (N : ℕ) : Prop :=
  ∀ τ : ℍ, HasSum (fun m => F.coeff m • qParam N τ ^ m) (f τ)
lemma expand_series [NeZero N] (h : SeriesAt f F 1) :
    SeriesAt f (PowerSeries.expand N (NeZero.ne N) F) N := by
  intro τ
  have inj : Function.Injective (N * ·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left (NeZero.pos N) he
  refine (inj.hasSum_iff fun m hm => ?_).mp ?_
  · have h' : ¬N ∣ m := fun ⟨i,hi⟩ => hm ⟨i,hi.symm⟩
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h',zero_smul]
  · simpa only [Function.comp_def,PowerSeries.coeff_expand_mul,pow_mul,param_pow,Nat.cast_one]
      using h τ
end GLPrime.Eisen.Coeff
end
end
-- Coeff.Width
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
lemma expanded_iff [NeZero N] :
    PowerSeries.expand N (NeZero.ne N) F ∈ collected ↔ F ∈ collected := by
  constructor
  · intro h
    obtain ⟨A,hA,hf⟩ := collected_iff.mp h
    refine collected_iff.mpr ⟨A,hA,over_iff.mpr fun i => ?_⟩
    simpa only [PowerSeries.coeff_expand_mul] using over_iff.mp hf (N*i)
  · intro h
    obtain ⟨A,hA,hf⟩ := collected_iff.mp h
    refine collected_iff.mpr ⟨A,hA,over_iff.mpr fun i => ?_⟩
    rw [PowerSeries.coeff_expand]
    split
    · exact over_iff.mp hf _
    · exact zero_mem _
lemma by_series [NeZero N] (ha : AnalyticAt ℂ (cuspFunction N f) 0)
    (hs : SeriesAt f F 1) : qExpansion N f ∈ collected ↔ F ∈ collected := by
  have he : PowerSeries.expand N (NeZero.ne N) F = qExpansion N f :=
    PowerSeries.ext fun n =>
      @qExpansion_coeff_unique (ℍ → ℂ) ⟨id, Function.injective_id⟩ N f _
        (by exact_mod_cast NeZero.pos N) ha (expand_series hs) n
  rw [← he,expanded_iff]
lemma full_width [NeZero N] (f : ModularForm 𝒮ℒ l) :
    qExpansion N f ∈ collected := by
  have hn : (N:ℝ) ∈ (𝒮ℒ).strictPeriods := by
    simpa using (𝒮ℒ).strictPeriods.nsmul_mem one_mem_strictPeriods_SL N
  have ha := ModularFormClass.analyticAt_cuspFunction_zero f
    (show 0 < (N:ℝ) by exact_mod_cast NeZero.pos N) hn
  have hs : SeriesAt f (qExpansion 1 f) 1 := by
    intro τ
    simpa [smul_eq_mul] using ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL τ
  exact (by_series ha hs).mpr (full_one f)
end GLPrime.Eisen.Coeff
end
end
