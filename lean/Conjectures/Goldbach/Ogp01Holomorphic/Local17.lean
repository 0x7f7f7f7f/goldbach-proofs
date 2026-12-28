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
-- GaussPlace.Scale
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
variable {V : ValuationSubring ℂ} {X Y Z : PField}
open IsLocalRing
variable {F G : (PowerSeries ℂ)} {S T : Submodule ℤ ℂ}
lemma primitive_series (V : ValuationSubring ℂ) (h : F ∈ arithmeticRing) (hf : F ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ A : PowerSeries V, rq V A ≠ 0 ∧ inc (PowerSeries ℂ) F = constQ c * iq V A := by
  obtain ⟨n,hn,hm⟩ := attained V h hf
  let c := F.coeff n
  have hc (i : ℕ) : F.coeff i / c ∈ V := by
    rw [← V.valuation_le_one_iff,map_div₀,div_le_one₀ (V.valuation.pos_iff.mpr hn)]
    exact hm _
  let A := PowerSeries.mk (fun i => (⟨_,hc i⟩:V))
  have he : A.coeff n = 1 := by
    unfold A
    rw [PowerSeries.coeff_mk]
    exact Subtype.ext (div_self hn)
  refine ⟨c,hn,A,?_,?_⟩
  · apply inc_ne
    intro hz
    change PowerSeries.map (residue V) A = 0 at hz
    have hh := congrArg (PowerSeries.coeff n) hz
    rw [PowerSeries.coeff_map,he,map_one,map_zero] at hh
    exact one_ne_zero hh
  rw [constQ,iq,RingHom.comp_apply,← map_mul]
  congr 1
  ext i
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_map]
  unfold A
  rw [PowerSeries.coeff_mk]
  exact (mul_div_cancel₀ _ hn).symm
end GLPrime.ModularField
end
end
-- GaussPlace.Normalize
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
variable {V : ValuationSubring ℂ} {X Y Z : PField}
open IsLocalRing
variable {F G : (PowerSeries ℂ)} {S T : Submodule ℤ ℂ}
lemma arith_ratio (h : X ∈ arithmeticField) (hx : X ≠ 0) :
    ∃ F G : (PowerSeries ℂ), F ∈ arithmeticRing ∧ G ∈ arithmeticRing ∧ F ≠ 0 ∧ G ≠ 0 ∧
      inc (PowerSeries ℂ) F / inc (PowerSeries ℂ) G = X := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨f,g,hg,rfl⟩ := get_fraction x
  have hf : f ≠ 0 := by intro hz;subst f;simp at hx
  refine ⟨f.val,g.val,f.property,g.property,?_,?_,?_⟩
  · exact arith_inj.ne hf
  · exact arith_inj.ne hg
  rw [map_div₀,extend_inc,extend_inc];rfl
lemma constQ_div (z y : ℂ) : constQ (z/y) = constQ z / constQ y := by
  let f : ℂ →+* PField := (inc (PowerSeries ℂ)).comp PowerSeries.C
  exact map_div₀ f _ _
lemma constQ_ne (hx : x ≠ 0) : constQ x ≠ 0 :=
  inc_ne (by rw [Ne,← map_zero PowerSeries.C];exact PowerSeries.C_injective.ne hx)
lemma arith_normalize (V : ValuationSubring ℂ) (h : X ∈ arithmeticField) (hx : X ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ ∃ Y : ResidueQ V, Y ≠ 0 ∧ Reduces V (constQ z * X) Y := by
  obtain ⟨F,G,hF,hG,hf,hg,rfl⟩ := arith_ratio h hx
  obtain ⟨u,hu,A,ha,he⟩ := primitive_series V hF hf
  obtain ⟨v,hv,B,hb,hd⟩ := primitive_series V hG hg
  refine ⟨v/u,div_ne_zero hv hu,_,div_ne_zero ha hb,A,B,hb,?_,rfl⟩
  rw [constQ_div,he,hd]
  have hn := constQ_ne hu
  have hm := constQ_ne hv
  rw [mul_div_mul_comm,← mul_assoc,div_mul_div_cancel₀ hn,div_self hm,one_mul]
end GLPrime.ModularField
end
end
-- Frob.Expand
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
variable {V : ValuationSubring ℂ} {F G : PowerSeries V} {X Y Z : PField}
open IsLocalRing
variable {X' Y' Z' : ResidueQ V}
variable {p : ℕ} {σ : ℂ ≃+* ℂ}
variable {K : Type} [Field K]
lemma ps_expand_injective (K : Type) [Field K] (p : ℕ) [NeZero p] :
    Function.Injective (PowerSeries.expand (R:=K) p (NeZero.ne p)).toRingHom := by
  intro F G he
  change PowerSeries.expand p (NeZero.ne p) F = PowerSeries.expand p (NeZero.ne p) G at he
  ext i
  rw [← PowerSeries.coeff_expand_mul p (NeZero.ne p) F,he,PowerSeries.coeff_expand_mul]
def expandQ (K : Type) [Field K] (p : ℕ) [NeZero p] :
    FractionRing (PowerSeries K) →+* FractionRing (PowerSeries K) :=
  extend (ps_expand_injective K p)
lemma expand_inc (p : ℕ) [NeZero p] (F : (PowerSeries K)) :
    expandQ K p (inc (PowerSeries K) F) = inc (PowerSeries K) (PowerSeries.expand p (NeZero.ne p) F) :=
  extend_inc (ps_expand_injective K p) F
lemma expand_twice (p : ℕ) [NeZero p] (X : FractionRing (PowerSeries K)) :
    expandQ K p (expandQ K p X) = expandQ K (p*p) X := by
  have he (F : (PowerSeries K)) : PowerSeries.expand p (NeZero.ne _) (PowerSeries.expand p (NeZero.ne _) F) =
      PowerSeries.expand (p*p) (NeZero.ne _) F := by
    rw [PowerSeries.expand_mul]
  obtain ⟨F,G,_,rfl⟩ := get_fraction X
  simp only [map_div₀,expand_inc,he]
def rotateQ (x : ℂ) (h : x ≠ 0) : PField →+* PField :=
  extend (PowerSeries.rescale_injective h)
lemma rotate_inc (x : ℂ) (h : x ≠ 0) (F : (PowerSeries ℂ)) :
    rotateQ x h (inc (PowerSeries ℂ) F) = inc (PowerSeries ℂ) (PowerSeries.rescale x F) := extend_inc _ _
lemma expand_const (p : ℕ) [NeZero p] (x : ℂ) : expandQ ℂ p (constQ x) = constQ x := by
  rw [constQ,expand_inc,PowerSeries.expand_C]
lemma rotate_const (h : x ≠ 0) (z : ℂ) : rotateQ x h (constQ z) = constQ z := by
  rw [constQ,rotate_inc]
  congr 1
  ext n
  rw [PowerSeries.coeff_rescale,PowerSeries.coeff_C]
  split <;> simp_all
end GLPrime.ModularField
end
end
-- Frob.Parameter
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
variable {V : ValuationSubring ℂ} {F G : PowerSeries V} {X Y Z : PField}
open IsLocalRing
variable {X' Y' Z' : ResidueQ V}
variable {p : ℕ} {σ : ℂ ≃+* ℂ}
lemma expand_iq (p : ℕ) [NeZero p] (F : PowerSeries V) :
    expandQ ℂ p (iq V F) = iq V (PowerSeries.expand p (NeZero.ne p) F) := by
  simp only [iq,RingHom.comp_apply,expand_inc,PowerSeries.map_expand]
lemma expand_rq (p : ℕ) [NeZero p] (F : PowerSeries V) :
    expandQ (ResidueField V) p (rq V F) = rq V (PowerSeries.expand p (NeZero.ne p) F) := by
  simp only [rq,RingHom.comp_apply,expand_inc,PowerSeries.map_expand]
lemma Reduces.expand (h : Reduces V X X') (p : ℕ) [NeZero p] :
    Reduces V (expandQ ℂ p X) (expandQ (ResidueField V) p X') := by
  obtain ⟨F,G,hG,rfl,rfl⟩ := h
  refine ⟨PowerSeries.expand p (NeZero.ne p) F,PowerSeries.expand p (NeZero.ne p) G,?_,?_,?_⟩
  · rw [← expand_rq];exact (map_ne_zero _).mpr hG
  · rw [map_div₀,expand_iq,expand_iq]
  rw [map_div₀,expand_rq,expand_rq]
lemma rotate_iq (z : V) (h : z.val ≠ 0) (F : PowerSeries V) :
    rotateQ z.val h (iq V F) = iq V (PowerSeries.rescale z F) := by
  have hh := PowerSeries.rescale_map V.toSubring.subtype z F
  rw [iq,RingHom.comp_apply,RingHom.comp_apply,rotate_inc]
  exact congrArg (inc (PowerSeries ℂ)) hh
lemma rotate_rq (z : V) (h : residue V z = 1) (F : PowerSeries V) :
    rq V (PowerSeries.rescale z F) = rq V F := by
  rw [rq,RingHom.comp_apply,RingHom.comp_apply,← PowerSeries.rescale_map,h,PowerSeries.rescale_one]
  rfl
lemma Reduces.rotate (h : Reduces V X X') (z : V) (hz : z.val ≠ 0) (hr : residue V z = 1) :
    Reduces V (rotateQ z.val hz X) X' := by
  obtain ⟨F,G,hG,rfl,rfl⟩ := h
  exact ⟨PowerSeries.rescale z F,PowerSeries.rescale z G,by rw [rotate_rq z hr];exact hG,
    by rw [map_div₀,rotate_iq,rotate_iq],by rw [rotate_rq z hr,rotate_rq z hr]⟩
lemma Reduces.prod (s : Finset ι) (f : ι → PField) (g : ι → ResidueQ V)
    (h : ∀ i ∈ s, Reduces V (f i) (g i)) : Reduces V (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty];exact .one
  | @insert x s hx ih =>
    rw [prod_insert hx,prod_insert hx]
    exact (h x (mem_insert_self _ _)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))
lemma Reduces.pow (h : Reduces V X X') (n : ℕ) : Reduces V (X^n) (X'^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact .one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h
end GLPrime.ModularField
end
end
-- Frob.Fresh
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
variable {V : ValuationSubring ℂ} {F G : PowerSeries V} {X Y Z : PField}
open IsLocalRing
variable {X' Y' Z' : ResidueQ V}
variable {p : ℕ} {σ : ℂ ≃+* ℂ}
def ResidueFrob (V : ValuationSubring ℂ) (p : ℕ) (σ : ℂ ≃+* ℂ) :=
  ∀ x ∈ V, V.valuation (σ x - x^p) < 1
namespace ResidueFrob
lemma stable (h : ResidueFrob V p σ) (hx : x ∈ V) : σ x ∈ V := by
  have ht := V.valuation.map_add_le (h _ hx).le ((V.valuation_le_one_iff _).mpr (V.pow_mem hx p))
  apply (V.valuation_le_one_iff _).mp
  simpa using ht
def integralMap (h : ResidueFrob V p σ) : V →+* V :=
  (σ.toRingHom.comp V.toSubring.subtype).codRestrict V.toSubring (fun z => h.stable z.property)
lemma powers (h : ResidueFrob V p σ) (z : V) :
    residue V (integralMap h z) = residue V z ^ p := by
  rw [← map_pow,← sub_eq_zero,← map_sub,residue_eq_zero_iff,V.valuation_lt_one_iff]
  exact h _ z.property
lemma shift (h : ResidueFrob V p σ) (F : PowerSeries V) :
    qAct σ (iq V F) = iq V (PowerSeries.map h.integralMap F) := by
  rw [iq,RingHom.comp_apply,RingHom.comp_apply,qAct_inc]
  congr 1
variable [Fact p.Prime] [CharP (ResidueField V) p]
lemma expand_power (h : ResidueFrob V p σ) (F : PowerSeries V) :
    rq V (PowerSeries.expand p (NeZero.ne p) (PowerSeries.map h.integralMap F)) =
      rq V F ^ p := by
  have he : PowerSeries.map (residue V) (PowerSeries.map h.integralMap F) =
      PowerSeries.map (frobenius (ResidueField V) p) (PowerSeries.map (residue V) F) := by
    ext i
    simp only [PowerSeries.coeff_map]
    exact h.powers _
  rw [rq,RingHom.comp_apply,RingHom.comp_apply,← map_pow]
  rw [PowerSeries.map_expand,he,← PowerSeries.map_expand,PowerSeries.map_frobenius_expand]
theorem reduces (h : ResidueFrob V p σ) (hr : Reduces V X X') :
    Reduces V (expandQ ℂ p (qAct σ X)) (X'^p) := by
  obtain ⟨F,G,hG,rfl,rfl⟩ := hr
  refine ⟨PowerSeries.expand p (NeZero.ne _) (PowerSeries.map h.integralMap F),
    PowerSeries.expand p (NeZero.ne _) (PowerSeries.map h.integralMap G),?_,?_,?_⟩
  · rw [h.expand_power];exact pow_ne_zero _ hG
  · rw [map_div₀,map_div₀,h.shift,h.shift,expand_iq,expand_iq]
  rw [h.expand_power,h.expand_power,div_pow]
end ResidueFrob
end GLPrime.ModularField
end
end
-- Place.Choose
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
open GLPrime.ModularField
def overRing (φ : ℂ ≃+* PadicAlgCl p) : ValuationSubring ℂ := (intQpBar p).comap φ.toRingHom
lemma over_small (φ : ℂ ≃+* PadicAlgCl p) : (overRing φ).valuation (p:ℂ) < 1 := by
  rw [overRing,comap_apply_lt_one_iff,map_natCast,Selmer.valuation_intQpBar_lt_one_iff]
  exact New.norm_p_lt_one
instance over_char (φ : ℂ ≃+* PadicAlgCl p) : CharP (ResidueField (overRing φ)) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),← map_natCast (residue (overRing φ)),
    residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
  simpa using over_small φ
lemma over_good (φ : ℂ ≃+* PadicAlgCl p) (hp : 1728 < p) (s : Finset ℂ)
    (h : ∀ z ∈ s, φ z ∈ intQpBar p) : GoodConstants (overRing φ) s := by
  refine ⟨?_,⟨p,by exact_mod_cast NeZero.ne p,(overRing φ).mem_nonunits_iff.mpr (over_small φ)⟩,h⟩
  have hv : (↑(1728:ℕ) : ResidueField (overRing φ)) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  norm_num at hv ⊢
  exact hv
omit [Fact p.Prime] in
theorem choose_over [Algebra.IsAlgebraic ℚ K] (k : K →+* ℂ) (s : Finset ℂ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (e : K →+* PadicAlgCl p),
      ∃ φ : ℂ ≃+* PadicAlgCl p, (∀ z, φ (k z) = e z) ∧ GoodConstants (overRing φ) s := by
  obtain ⟨n,f,hf,hk,hu⟩ := normalize k s
  filter_upwards [hu,eventually_gt_atTop 1728] with p hv hp _ e
  obtain ⟨φ,hφ,hb⟩ := integral_equiv k e f hf hk
  exact ⟨φ,hφ,over_good φ hp s (hv (overRing φ) hb)⟩
end GLPrime.PlaceTheory
end
end
-- Place.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
open New
open GLPrime.ModularField
variable [Fact p.Prime] {A : ClosurePlace} {g : Gal(Ω/ℚ)}
lemma lift_pad (e : Ω →+* PadicAlgCl p) (he : (intQpBar p).comap e = A)
    (hg : IsFrob A p g) :
    ∃ u : Gp p, (∀ z, u (e z) = e (g z)) ∧ IsFrob (intQpBar p) p u := by
  obtain ⟨j,hj⟩ := exists_inducesPlace ℚ Gal(Ω/ℚ) he
  let : ThePrime p := ⟨⟩
  let : Period.OverGp (decompGroup Gal(Ω/ℚ) A) p := { toGp := j, isOpen_range := ⟨hj.2.1.isOpen_range⟩ }
  let : GaloisRep.PadicPlaceEmbedding ℚ A p := ⟨e,hj⟩
  let s : decompGroup Gal(Ω/ℚ) A := ⟨g,hg.left⟩
  exact ⟨j s,hj.1.2 s,(GaloisRep.PadicPlaceEmbedding.isFrob_iff (s:=s)).mpr hg⟩
lemma lift_phi (k : Ω →+* ℂ) (e : Ω →+* PadicAlgCl p)
    (φ : ℂ ≃+* PadicAlgCl p) (hφ : ∀ z, φ (k z) = e z)
    (he : (intQpBar p).comap e = A) (hg : IsFrob A p g) :
    ∃ σ : ℂ ≃+* ℂ, (∀ z, σ (k z) = k (g z)) ∧ ResidueFrob (overRing φ) p σ := by
  obtain ⟨u,hu,hf⟩ := lift_pad e he hg
  let σ := φ.trans (u.toRingEquiv.trans φ.symm)
  have hs (x) : φ (σ x) = u (φ x) := φ.apply_symm_apply _
  refine ⟨σ,fun z => φ.injective (by rw [hs,hφ,hu,hφ]),?_⟩
  intro x hx
  have hx' : φ x ∈ intQpBar p := hx
  rw [overRing,comap_apply_lt_one_iff,map_sub,map_pow,RingEquiv.toRingHom_eq_coe]
  exact (show (intQpBar p).valuation (φ (σ x) - φ x ^ p) < 1 from
    by rw [hs]; exact hf.right _ (((intQpBar p).valuation_le_one_iff _).mpr hx'))
end GLPrime.PlaceTheory
end
end
-- Place.Density
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
open New
open GLPrime.ModularField
variable [Fact p.Prime] {A : ClosurePlace} {g : Gal(Ω/ℚ)}
open NumberField IsDedekindDomain
open scoped Pointwise
abbrev GQ := Gal(Ω/ℚ)
theorem countable_omega : Countable Ω := by
  rw [← Set.countable_univ_iff]
  exact (Algebraic.countable ℚ Ω).mono (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
scoped instance : Countable Ω := countable_omega
def Arithmetic (p : ℕ) (g : GQ) :=
  ∃ A : ClosurePlace, A.valuation (p:Ω) < 1 ∧ IsFrob A p g
omit [Fact p.Prime] in
lemma Arithmetic.conj (h : Arithmetic p g) (y : GQ) : Arithmetic p (y * g * y⁻¹) := by
  obtain ⟨A,ha,hf⟩ := h
  refine ⟨_,?_,hf.conj y⟩
  rw [smul_eq_comap,comap_apply_lt_one_iff,map_natCast]
  exact ha
lemma q_tends : Tendsto (fun w : FinPlace ℚ => w.q) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro n
  rw [eventually_cofinite]
  have hh := (Ring.HasFiniteQuotients.finite_absNorm_le (S:=𝓞 ℚ) n).preimage
    (HeightOneSpectrum.asIdeal_injective.injOn)
  exact hh.subset (fun w hw => (lt_of_not_ge hw).le)
lemma dense_arithmetic {P : GQ → Prop}
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : GQ), Arithmetic p g → P g) :
    Dense {g | P g} := by
  have hd : Dense {g | P (g⁻¹)} := by
    apply dense_of_mostFrobenii (E:=ℚ)
    refine eventually_mostFrobenii (q_tends.eventually h) (fun x hx => ?_)
    let : Fact x.place.q.Prime := ⟨x.prime_q⟩
    exact hx _ ⟨x.valuationSubring,x.isPlaceOver.valuation_q_lt_one,x.isFrob_inv⟩
  exact (Homeomorph.inv GQ).isOpenQuotientMap.dense_preimage_iff.mp hd
omit [Fact p.Prime] in
theorem lifts (k : Ω →+* ℂ) (s : Finset ℂ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : GQ), Arithmetic p g →
      ∃ (V : ValuationSubring ℂ) (_ : CharP (ResidueField V) p) (σ : ℂ ≃+* ℂ),
        GoodConstants V s ∧ (∀ z, σ (k z) = k (g z)) ∧ ResidueFrob V p σ := by
  filter_upwards [choose_over k s] with p h _ g hg
  obtain ⟨A,ha,hg⟩ := hg
  obtain ⟨e,he⟩ := exists_comap_intQpBar_eq ha
  obtain ⟨φ,hφ,hV⟩ := h e
  obtain ⟨σ,hσ,hf⟩ := lift_phi k e φ hφ he hg
  exact ⟨overRing φ,inferInstance,σ,hV,hσ,hf⟩
end GLPrime.PlaceTheory
end
end
-- Transfer.Matrix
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
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
def rep (p : ℕ) (J : ZMod p → ℤ) : Option (ZMod p) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(p:ℤ),0;0,1]
  | some x => !![1,J x;0,p]
lemma rep_det (t : Option (ZMod p)) : (rep p J t).det = p := by
  cases t <;> simp [rep, Matrix.det_fin_two]
def Lifts (J : ZMod p → ℤ) := ∀ x, (J x : ZMod p) = x
def onLine (p : ℕ) (R₀ : Matrix (Fin 2) (Fin 2) ℤ) : Option (ZMod p) → Prop
  | none => ∀ k, (R₀ k 0 : ZMod p) = 0
  | some x => ∀ k, (R₀ k 1 : ZMod p) = (R₀ k 0 : ZMod p) * x
lemma onLine.factor (h : onLine p R₀ t) (hl : Lifts J) :
    ∃ S₀ : Matrix (Fin 2) (Fin 2) ℤ, R₀ = S₀ * rep p J t := by
  cases t with
  | none =>
    have hv (k) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h k)
    choose u hu using hv
    refine ⟨Matrix.of (fun k j => if j = 0 then u k else R₀ k 1),?_⟩
    ext k j
    fin_cases j <;> simp [rep,Matrix.mul_apply,Fin.sum_univ_two,hu,mul_comm]
  | some x =>
    have hv (k) : (p:ℤ) ∣ R₀ k 1 - R₀ k 0 * J x := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,hl x,h k,sub_self]
    choose u hu using hv
    refine ⟨Matrix.of (fun k j => if j = 0 then R₀ k 0 else u k),?_⟩
    ext k j
    fin_cases j <;> simp [rep,Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination hu k
lemma onLine.factor_sl [NeZero p] (h : onLine p R₀ t) (hl : Lifts J)
    (hd : R₀.det = p) : ∃ T : DM.SL, R₀ = T.val * rep p J t := by
  obtain ⟨S₀,hs⟩ := h.factor hl
  rw [hs,Matrix.det_mul,rep_det] at hd
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  exact ⟨⟨S₀,mul_right_cancel₀ hp (hd.trans (one_mul _).symm)⟩,hs⟩
end GLPrime.ModularField
end
end
-- Transfer.Perm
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
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
open Registry.Operators (rearrange perm ratio)
variable [Fact p.Prime]
lemma onLine.ratio_of (x y : ZMod p) (h : ∀ k,
    (R₀ k 0 : ZMod p) = 0 ∧ (R₀ k 1 : ZMod p) = 0 ∨
    (R₀ k 0 : ZMod p) = y ∧ (R₀ k 1 : ZMod p) = x) :
    onLine p R₀ (Registry.Operators.ratio x y) := by
  rw [Registry.Operators.ratio]
  split
  · rename_i hy
    intro k
    rcases h k with hk|hk
    · exact hk.1
    exact hk.1.trans hy
  rename_i hy
  intro k
  rcases h k with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · rw [h₀,h₁,zero_mul]
  rw [h₀,h₁,mul_div_cancel₀ _ hy]
def indexPerm (p : ℕ) [Fact p.Prime] (A : DM.SL) : Equiv.Perm (Option (ZMod p)) :=
  rearrange p (A 0 0) (A 0 1) (A 1 0) (A 1 1) (by rw [← Matrix.det_fin_two,A.property])
lemma onLine.forPerm (hl : Lifts J) (A : DM.SL) (t : Option (ZMod p)) :
    onLine p (rep p J t * A.val) (indexPerm p A t) := by
  change onLine p _ (perm (A 0 0 : ZMod p) (A 0 1) (A 1 0) (A 1 1) t)
  cases t with
  | none =>
    rw [perm]
    apply onLine.ratio_of
    intro k
    fin_cases k <;> simp [rep,Matrix.mul_apply,Fin.sum_univ_two,ZMod.natCast_self]
  | some x =>
    rw [perm]
    apply onLine.ratio_of
    intro k
    fin_cases k <;> simp [rep,Matrix.mul_apply,Fin.sum_univ_two,ZMod.natCast_self,hl x]
lemma rep_factor (hl : Lifts J) (A : DM.SL) (t : Option (ZMod p)) :
    ∃ T : DM.SL, rep p J t * A.val = T.val * rep p J (indexPerm p A t) :=
  (onLine.forPerm hl A t).factor_sl hl (by rw [Matrix.det_mul,A.property,rep_det,mul_one])
end GLPrime.ModularField
end
end
-- Transfer.Real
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
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
variable [NeZero p]
lemma rep_real (t : Option (ZMod p)) :
    0 < ((Int.castRingHom ℝ).mapMatrix (rep p J t)).det := by
  rw [← RingHom.map_det,rep_det]
  simp [NeZero.pos p]
def repGL (J : ZMod p → ℤ) (t : Option (ZMod p)) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero _ (rep_real (J:=J) t).ne'
lemma rep_pos (J : ZMod p → ℤ) (t : Option (ZMod p)) :
    0 < (repGL J t).det.val := rep_real _
lemma rep_val (J : ZMod p → ℤ) (t : Option (ZMod p)) (i j : Fin 2) :
    repGL J t i j = rep p J t i j := rfl
lemma rep_none (J : ZMod p → ℤ) (τ : ℍ) :
    ((repGL J none • τ : ℍ) : ℂ) = (p:ℂ) * τ := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (rep_pos _ _)]
  simp [UpperHalfPlane.num,UpperHalfPlane.denom,rep_val,rep]
lemma rep_some (J : ZMod p → ℤ) (i : ZMod p) (τ : ℍ) :
    ((repGL J (some i) • τ : ℍ) : ℂ) = ((τ:ℂ) + J i) / p := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (rep_pos _ _)]
  simp [UpperHalfPlane.num,UpperHalfPlane.denom,rep_val,rep]
lemma rep_intertwine (he : rep p J t * A.val = B.val * rep p J s) (τ : ℍ) :
    repGL J t • (A • τ) = B • (repGL J s • τ) := by
  have h : repGL J t * (A : GL (Fin 2) ℝ) = (B : GL (Fin 2) ℝ) * repGL J s := by
    apply Units.ext
    have hi := congrArg (Int.castRingHom ℝ).mapMatrix he
    simp only [map_mul] at hi
    exact hi
  change repGL J t • ((A : GL (Fin 2) ℝ) • τ) =
    (B : GL (Fin 2) ℝ) • (repGL J s • τ)
  rw [← mul_smul,h,mul_smul]
end GLPrime.ModularField
end
end
-- Transfer.Infinity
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
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
variable [NeZero p]
open Function.Periodic (qParam)
lemma rep_tendsto (J : ZMod p → ℤ) (t : Option (ZMod p)) :
    Tendsto (fun τ : ℍ => repGL J t • τ) atImInfty atImInfty := by
  have h : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  rw [UpperHalfPlane.atImInfty,tendsto_comap_iff]
  cases t with
  | none =>
    simpa only [Function.comp_def,← coe_im,rep_none,Complex.mul_im,Complex.natCast_re,
      Complex.natCast_im,zero_mul,add_zero] using! h.const_mul_atTop hp
  | some i =>
    simpa only [Function.comp_def,← coe_im,rep_some,Complex.div_natCast_im,Complex.add_im,
      Complex.intCast_im,add_zero,← div_eq_mul_inv] using! h.atTop_mul_const (inv_pos.mpr hp)
lemma rep_none_q (J : ZMod p → ℤ) (τ : ℍ) :
    qt 1 (repGL J none • τ) = qt 1 τ ^ p := by
  rw [Registry.qt,Registry.qt,qParam,qParam,← Complex.exp_nat_mul,rep_none]
  congr 1
  ring
lemma rep_some_q (J : ZMod p → ℤ) (i : ZMod p) (τ : ℍ) :
    qt 1 (repGL J (some i) • τ) ^ p = qt 1 τ := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [Registry.qt,qParam,← Complex.exp_nat_mul,rep_some]
  simp only [Nat.cast_one,Complex.ofReal_one,div_one]
  rw [show (p:ℂ) * (2 * π * Complex.I * (((τ:ℂ) + J i) / p)) =
      2 * π * Complex.I * τ + J i * (2 * π * Complex.I) by field_simp,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  simp [Registry.qt,qParam]
lemma Growth.branch (h : Growth f) (J : ZMod p → ℤ) (t : Option (ZMod p)) :
    Growth (fun τ : ℍ => f (repGL J t • τ)) := by
  obtain ⟨n,hn⟩ := h
  cases t with
  | none =>
    refine ⟨p*n,?_⟩
    simpa only [Leading,Function.comp_def,neg_neg,zpow_natCast,rep_none_q,← pow_mul]
      using Tendsto.comp hn (rep_tendsto J none)
  | some i =>
    have h' : Leading 1 (-(↑(p*n:ℕ):ℤ)) f 0 := by
      rcases (Nat.le_mul_of_pos_left n (NeZero.pos p)).eq_or_lt with e|e
      · rw [← e];exact hn
      exact hn.before (by omega)
    refine ⟨n,?_⟩
    simpa only [Leading,Function.comp_def,neg_neg,zpow_natCast,pow_mul,rep_some_q]
      using Tendsto.comp h' (rep_tendsto J (some i))
end GLPrime.ModularField
end
end
-- Transfer.Pull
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
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
open Registry.Operators (rearrange perm ratio)
variable [Fact p.Prime]
def takeRep (J : ZMod p → ℤ) (t : Option (ZMod p)) (f : ℍ → ℂ) (τ : ℍ) :=
  f (repGL J t • τ)
lemma change_takeRep (hl : Lifts J) (t : Option (ZMod p)) (A : DM.SL) (f : ℍ → ℂ) :
    ∃ B : DM.SL, changeAt A (takeRep J t f) =
      takeRep J (indexPerm p A⁻¹ t) (changeAt B f) := by
  obtain ⟨B,he⟩ := rep_factor hl A⁻¹ t
  refine ⟨B⁻¹,?_⟩
  funext τ
  simp only [changeAt,takeRep,rep_intertwine he,inv_inv]
lemma takeRep_hol (h : MDiff f) (J : ZMod p → ℤ) (t : Option (ZMod p)) :
    MDiff (takeRep J t f) := h.comp (mdifferentiable_smul (rep_pos J t))
lemma Weak.takeRep_weak (h : Weak f) (hl : Lifts J) (t : Option (ZMod p)) :
    Weak (takeRep J t f) where
  hol := takeRep_hol h.hol J t
  orb := by
    apply (Set.Finite.image2 (takeRep J) (Set.finite_univ) h.orb).subset
    rintro _ ⟨A,rfl⟩
    obtain ⟨B,hB⟩ := change_takeRep hl t A f
    exact ⟨_,Set.mem_univ _,_,⟨B,rfl⟩,hB.symm⟩
  cusp A := by
    obtain ⟨B,hB⟩ := change_takeRep hl t A f
    rw [hB]
    exact (h.cusp B).branch J _
def pullR (hl : Lifts J) (t : Option (ZMod p)) : R →+* R where
  toFun u := ⟨takeRep J t u.val,(weak u).takeRep_weak hl t⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
lemma pullR_at (hl : Lifts J) (t : Option (ZMod p)) (u : R) (τ : ℍ) :
    atPoint τ (pullR hl t u) = atPoint (repGL J t • τ) u := rfl
lemma pullR_inj (hl : Lifts J) (t : Option (ZMod p)) : Function.Injective (pullR hl t) := by
  intro u v h
  apply values
  intro τ
  simpa only [pullR_at,smul_inv_smul] using
    congrArg (atPoint ((repGL J t)⁻¹ • τ)) h
def pull (hl : Lifts J) (t : Option (ZMod p)) : E →+* E := extend (pullR_inj hl t)
lemma pull_lift (hl : Lifts J) (t : Option (ZMod p)) (u : R) :
    pull hl t (liftR u) = liftR (pullR hl t u) := extend_inc _ u
lemma pull_const (hl : Lifts J) (t : Option (ZMod p)) (x : ℂ) :
    pull hl t (algebraMap ℂ E x) = algebraMap ℂ E x := by
  rw [IsScalarTower.algebraMap_apply ℂ R E,pull_lift]
  rfl
end GLPrime.ModularField
end
end
-- Frob.Rotations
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
variable {V : ValuationSubring ℂ} {F G : PowerSeries V} {X Y Z : PField}
open IsLocalRing
variable {X' Y' Z' : ResidueQ V}
variable {p : ℕ} {σ : ℂ ≃+* ℂ}
variable [Fact p.Prime] [CharP (ResidueField V) p]
open Registry (omegaN omega_primitive omega_ne)
lemma root_vanish (p : ℕ) [Fact p.Prime] [CharP (ResidueField V) p] (hz : x^p = 1) :
    ∃ z : V, z.val = x ∧ residue V z = 1 := by
  have ht : V.valuation x ^ p = 1 := by rw [← map_pow,hz,map_one]
  have hm : x ∈ V := (V.valuation_le_one_iff x).mp
    ((pow_le_one_iff_of_nonneg zero_le (NeZero.ne p)).mp ht.le)
  let z : V := ⟨x,hm⟩
  have he : z^p = 1 := Subtype.ext hz
  refine ⟨z,rfl,?_⟩
  apply (frobenius (ResidueField V) p).injective
  rw [map_one,frobenius_def,← map_pow,he,map_one]
def branchQ (p : ℕ) [NeZero p] (i : ℤ) :=
  rotateQ (omegaN p ^ i) (zpow_ne_zero _ (omega_ne _))
lemma Reduces.branch (p : ℕ) [Fact p.Prime] [CharP (ResidueField V) p]
    (h : Reduces V X X') (i : ℤ) : Reduces V (branchQ p i X) X' := by
  have he : (omegaN p ^ i)^p = 1 := by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,
      (omega_primitive _).pow_eq_one,one_zpow]
  obtain ⟨z,hz,hv⟩ := root_vanish (V:=V) p he
  unfold branchQ
  have hn : z.val ≠ 0 := by rw [hz];exact zpow_ne_zero _ (omega_ne _)
  simpa only [hz] using h.rotate z hn hv
def finiteQ (p : ℕ) [NeZero p] (J : ZMod p → ℤ) (X : PField) :=
  ∏ i : ZMod p, branchQ p (J i) X
lemma Reduces.finite (p : ℕ) [Fact p.Prime] [CharP (ResidueField V) p]
    (h : Reduces V X X') (J : ZMod p → ℤ) :
    Reduces V (finiteQ p J X) (X'^p) := by
  have he := Reduces.prod univ _ _ (fun i _ => h.branch p (J i))
  simpa only [prod_const,card_univ,ZMod.card,finiteQ] using he
end GLPrime.ModularField
end
end
-- Frob.Identity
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
variable {V : ValuationSubring ℂ} {F G : PowerSeries V} {X Y Z : PField}
open IsLocalRing
variable {X' Y' Z' : ResidueQ V}
variable {p : ℕ} {σ : ℂ ≃+* ℂ}
variable [Fact p.Prime] [CharP (ResidueField V) p]
open Registry (omegaN omega_primitive omega_ne)
def comparisonQ (p : ℕ) [NeZero p] (J : ZMod p → ℤ) (σ : ℂ ≃+* ℂ) (X Y : PField) :=
  (finiteQ p J X * expandQ ℂ (p*p) (qAct σ Y)) /
  (expandQ ℂ p (qAct σ X) * (expandQ ℂ p Y)^p)
lemma ResidueFrob.comparison (h : ResidueFrob V p σ)
    (hx : Reduces V X X') (hy : Reduces V Y Y') (hn : X' ≠ 0) (hm : Y' ≠ 0)
    (J : ZMod p → ℤ) : Reduces V (comparisonQ p J σ X Y) 1 := by
  have hi := (h.reduces hy).expand p
  rw [expand_twice,map_pow] at hi
  have he := (hx.finite p J).mul hi
  have hf := (h.reduces hx).mul ((hy.expand p).pow p)
  have hu := mul_ne_zero (pow_ne_zero p hn)
    (pow_ne_zero p ((map_ne_zero (expandQ (ResidueField V) p)).mpr hm))
  have hr := he.div hf hu
  rwa [div_self hu] at hr
omit [CharP (ResidueField V) p] in
lemma finite_scale (J : ZMod p → ℤ) (x : ℂ) :
    finiteQ p J (constQ x * X) = constQ x ^ p * finiteQ p J X := by
  simp only [finiteQ,branchQ,map_mul,rotate_const,prod_mul_distrib,prod_const,card_univ,ZMod.card]
omit [CharP (ResidueField V) p] in
lemma compare_scale (J : ZMod p → ℤ) (x y : ℂ) :
    comparisonQ p J σ (constQ x * X) (constQ y * Y) =
      constQ ((x^p * σ y)/(σ x * y^p)) * comparisonQ p J σ X Y := by
  have h (x y : ℂ) : constQ (x*y) = constQ x * constQ y := by simp [constQ]
  have k (x : ℂ) : constQ (x^p) = constQ x ^ p := by simp [constQ]
  simp only [comparisonQ,finite_scale,map_mul,qAct_const,expand_const,mul_pow,constQ_div,h,k]
  rw [div_mul_div_comm]
  congr 1 <;> ring
theorem ResidueFrob.arithmetic (h : ResidueFrob V p σ) (hx : X ∈ arithmeticField)
    (hy : Y ∈ arithmeticField) (hn : X ≠ 0) (hm : Y ≠ 0) (J : ZMod p → ℤ) :
    ∃ z : ℂ, z ≠ 0 ∧ Reduces V (constQ z * comparisonQ p J σ X Y) 1 := by
  obtain ⟨x,hx,X',hX,hr⟩ := arith_normalize V hx hn
  obtain ⟨y,hy,Y',hY,hs⟩ := arith_normalize V hy hm
  have hi := h.comparison hr hs hX hY J
  rw [compare_scale] at hi
  refine ⟨_,?_,hi⟩
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hx) ((map_ne_zero _).mpr hy))
    (mul_ne_zero ((map_ne_zero _).mpr hx) (pow_ne_zero _ hy))
end GLPrime.ModularField
end
end
-- Kummer.Support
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
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
variable {ψ φ : U →* ℂ} {θ₁ θ₂ θ₃ : Gamma1 N →* ℂ} {ρ : ℂ ≃+* ℂ}
open Eisen.Coeff
variable [NeZero N]
def supported (N : ℕ) [NeZero N] : Subfield E := {
  carrier := {a | ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → Shift N σ a a}
  zero_mem' := ⟨∅,fun _ _ => Shift.zero⟩
  one_mem' := ⟨∅,fun _ _ => Shift.one⟩
  , add_mem' := by
    rintro a b ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨s ∪ t,fun σ h => (hs σ fun z hz => h z (mem_union_left _ hz)).add
      (ht σ fun z hz => h z (mem_union_right _ hz))⟩
  mul_mem' := by
    rintro a b ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨s ∪ t,fun σ h => (hs σ fun z hz => h z (mem_union_left _ hz)).mul
      (ht σ fun z hz => h z (mem_union_right _ hz))⟩
  neg_mem' := by
    rintro a ⟨s,hs⟩
    exact ⟨s,fun σ h => (hs σ h).neg⟩
  inv_mem' := by
    rintro a ⟨s,hs⟩
    exact ⟨s,fun σ h => (hs σ h).inv⟩
}
lemma principal_support (hN : 4 ≤ N) : principal N ≤ supported N := by
  apply principal_generated hN
  · intro z
    refine ⟨{z},fun σ h => ?_⟩
    simpa only [h z (mem_singleton_self z)] using Shift.const N σ z
  · exact ⟨∅,fun σ _ => Shift.invariant N σ⟩
  intro α ha
  refine ⟨{Registry.omegaN N},fun σ h => ?_⟩
  have hm : Multiplier σ (1:ZMod N) := by
    intro x;rw [mul_one,phase,map_pow,h _ (mem_singleton_self _)]
  have he : scaleRow 1 α = α := by ext i;fin_cases i <;> simp [scaleRow]
  simpa only [he] using Shift.scale hm ha
variable [NeZero d]
def cAct (hN : 5 ≤ N) (d : ℕ) [NeZero d] (σ : ℂ ≃+* ℂ)
    (χ : FChar (Gamma1 N) d) : FChar (Gamma1 N) d :=
  ⟨_,(transport_character hN σ χ.property).choose_spec.1⟩
lemma cAct_spec (hN : 5 ≤ N) (σ : ℂ ≃+* ℂ) (χ : FChar (Gamma1 N) d) :
    Transport N d σ χ.val (cAct hN d σ χ).val :=
  (transport_character hN σ χ.property).choose_spec.2
def onCharacters (hN : 5 ≤ N) (d : ℕ) [NeZero d] :
    (ℂ ≃+* ℂ) →* Function.End (FChar (Gamma1 N) d) where
  toFun := cAct hN d
  map_one' := by
    funext χ
    exact Subtype.ext ((cAct_spec hN 1 χ).unique (by omega) (Transport.id hN χ.property))
  map_mul' σ ρ := by
    funext χ
    exact Subtype.ext ((cAct_spec hN (σ*ρ) χ).unique (by omega)
      ((cAct_spec hN ρ χ).comp (cAct_spec hN σ _) (by omega)))
theorem finite_support (hN : 5 ≤ N) (d : ℕ) [NeZero d] :
    ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → onCharacters hN d σ = 1 := by
  have hv (χ : FChar (Gamma1 N) d) : ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ,
      (∀ z ∈ s, σ z = z) → Transport N d σ χ.val χ.val := by
    obtain ⟨a,ha,he⟩ := χ.property.represent (principal_le_column _) (free_column hN)
    obtain ⟨s,hs⟩ := principal_support (N:=N) (by omega) (column_le _ (he.power χ.property))
    exact ⟨s,fun σ h => ⟨a,a,ha,ha,he,he,hs σ h⟩⟩
  choose s hs using hv
  let := finite_char (Gamma1 N) d
  let := Fintype.ofFinite (FChar (Gamma1 N) d)
  refine ⟨univ.biUnion s,fun σ h => ?_⟩
  funext χ
  exact Subtype.ext ((cAct_spec hN σ χ).unique (by omega)
    (hs χ σ fun z hz => h z (mem_biUnion.mpr ⟨χ,mem_univ _,hz⟩)))
end GLPrime.ModularField
end
end
-- Absolute.Specialize
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Absolute
variable {K S : Type} [Field K] [IsAlgClosed K] [CommRing S] [IsDomain S]
variable [Algebra K S] [Algebra.FiniteType K S] {x : S}
lemma separates (K : Type) [Field K] [IsAlgClosed K] [Algebra K S] [Algebra.FiniteType K S]
    (hx : x ≠ 0) : ∃ f : S →ₐ[K] K, f x ≠ 0 := by
  let := isJacobsonRing_of_finiteType (A:=K) (B:=S)
  have hm : ∃ I : Ideal S, I.IsMaximal ∧ x ∉ I := by
    by_contra! h
    have hj : x ∈ (⊥ : Ideal S).jacobson := Ideal.mem_sInf.mpr fun I hI => h I hI.2
    rw [← Ideal.radical_eq_jacobson,Ideal.IsPrime.radical (inferInstance : (⊥ : Ideal S).IsPrime),Ideal.mem_bot] at hj
    exact hx hj
  obtain ⟨I,hI,hx⟩ := hm
  let : Field (S ⧸ I) := Ideal.Quotient.field I
  let := finite_of_finite_type_of_isJacobsonRing K (S ⧸ I)
  let φ : (S ⧸ I) →ₐ[K] K := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ K I),?_⟩
  rw [AlgHom.comp_apply]
  intro he
  exact hx (Ideal.Quotient.eq_zero_iff_mem.mp (φ.injective (he.trans (map_zero φ).symm)))
abbrev Family (S : Type) [Zero S] := Finset {x : S // x ≠ 0}
lemma separates_all (K : Type) [Field K] [IsAlgClosed K] [Algebra K S] [Algebra.FiniteType K S]
    (s : Family S) : ∃ f : S →ₐ[K] K, ∀ x ∈ s, f x.val ≠ 0 := by
  obtain ⟨f,hf⟩ := separates K (prod_ne_zero_iff.mpr
    (show ∀ x ∈ s, x.val ≠ (0:S) from fun x _ => x.property))
  rw [map_prod,prod_ne_zero_iff] at hf
  exact ⟨f,hf⟩
end GLPrime.Absolute
end
end
-- Absolute.Ultra
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Absolute
open Cardinal
variable {ι : Type}
abbrev Ultra (ι : Type) (l : Ultrafilter ι) := Germ (l:Filter ι) ℂ
def constants (l : Ultrafilter ι) : ℂ →+* Ultra ι l :=
  (Germ.coeRingHom _).comp (Pi.constRingHom ι ℂ)
lemma ultra_size (l : Ultrafilter ι) [Countable ι] : #(Ultra ι l) ≤ #ℂ := by
  have h : Function.Surjective (Germ.coeRingHom (R:=ℂ) (l:Filter ι)) :=
    fun x => Germ.inductionOn x (fun f => ⟨f,rfl⟩)
  refine (mk_le_of_surjective h).trans ?_
  simp only [mk_arrow,mk_complex,lift_id]
  exact (power_le_power_left (ne_of_gt (aleph0_pos.trans aleph0_lt_continuum)) mk_le_aleph0).trans_eq continuum_power_aleph0
def extendMap (l : Ultrafilter ι) (σ : ℂ ≃+* ℂ) : Ultra ι l →+* Ultra ι l where
  toFun := Germ.map σ
  map_zero' := by exact congrArg (constants l) (map_zero σ)
  map_one' := by exact congrArg (constants l) (map_one σ)
  map_add' x y := Germ.inductionOn₂ x y fun f g => by
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall (fun i => map_add σ _ _)
  map_mul' x y := Germ.inductionOn₂ x y fun f g => by
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall (fun i => map_mul σ _ _)
end GLPrime.Absolute
end
end
-- Absolute.Independent
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Absolute
variable {K S : Type} [Field K] [IsAlgClosed K] [CommRing S] [IsDomain S]
variable [Algebra K S] [Algebra.FiniteType K S] {x : S}
abbrev sample (S : Type) [Zero S] : Ultrafilter (Family S) := Ultrafilter.of atTop
lemma independent (k : K →+* ℂ) (S : Type) [CommRing S] [IsDomain S]
    [Algebra K S] [Algebra.FiniteType K S] (σ : ℂ ≃+* ℂ) (hs : ∀ z, σ (k z) = k z) :
    ∃ f : S →+* Ultra _ (sample S), Function.Injective f ∧
      ∀ z, extendMap (sample S) σ (f z) = f z := by
  choose g hg using (separates_all (S:=S) K)
  let r (s : Family S) := k.comp (g s).toRingHom
  let F : S →+* (Family S → ℂ) := RingHom.pi r
  let f := (Germ.coeRingHom ((sample S):Filter _)).comp F
  refine ⟨f,(injective_iff_map_eq_zero f).mpr ?_,?_⟩
  · intro z hz
    by_contra hn
    let y : {z : S // z ≠ 0} := ⟨z,hn⟩
    have he : ∀ᶠ i in ((sample S):Filter _), F z i = 0 :=
      (Germ.coe_eq (g := fun _ => (0:ℂ))).mp hz
    have hu : ∀ᶠ i in ((sample S):Filter (Family S)), ({y}:Family S) ⊆ i :=
      (eventually_ge_atTop ({y}:Family S)).filter_mono (Ultrafilter.of_le _)
    obtain ⟨i,hi,hz⟩ := (hu.and he).exists
    exact hg i y (hi (mem_singleton_self _)) (k.injective (hz.trans (map_zero k).symm))
  · intro z
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun i => hs (g i z)
end GLPrime.Absolute
end
end
-- Absolute.Relative
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Absolute
open Cardinal
lemma countable_of_finiteType (K : Type) [Field K] [Countable K] (S : Type) [CommRing S]
    [Algebra K S] [Algebra.FiniteType K S] : Countable S := by
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K S)
  exact mk_le_aleph0_iff.mp ((mk_le_of_surjective hf).trans mk_le_aleph0)
lemma prescribe {D : Type} [Field D] (f g : D →+* ℂ) (s : Finset D) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x ∈ s, σ (f x) = g x := by
  let R := Subfield.closure (↑s : Set D)
  have : Countable R := mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max _).trans
    (max_le (le_aleph0_iff_set_countable.mpr s.finite_toSet.countable) le_rfl))
  obtain ⟨σ,hσ⟩ := New.exists_ringEquiv_extend (L:=ℂ) rfl (f.comp R.subtype) (g.comp R.subtype)
    (RingHom.injective _) (RingHom.injective _)
  exact ⟨σ,fun x hx => hσ ⟨x,Subfield.subset_closure hx⟩⟩
end GLPrime.Absolute
end
end
-- Absolute.Displacement
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Absolute
variable {K : Type} [Field K] [IsAlgClosed K] [Countable K]
  {σ τ : ℂ ≃+* ℂ} {s : Finset ℂ} {G : Type*} [Monoid G]
lemma displace (k : K →+* ℂ) (σ : ℂ ≃+* ℂ) (hs : ∀ z, σ (k z) = k z)
    (t : Finset ℂ) : ∃ α β : ℂ ≃+* ℂ, (∀ z ∈ t, β z = σ z) ∧ (∀ z ∈ t, β (α z) = α z) := by
  let := k.toAlgebra
  let u := t ∪ t.image σ
  let S := Algebra.adjoin K (↑u:Set ℂ)
  have hu (z : ℂ) (hz : z ∈ u) : z ∈ S := Algebra.subset_adjoin hz
  let := Algebra.FiniteType.adjoin_of_finite (R:=K) u.finite_toSet
  let := countable_of_finiteType K S
  let R := Ultra _ (sample S)
  let c : ℂ →+* R := constants (sample S)
  let q := S.val.toRingHom
  have hq : Function.Injective q := Subtype.val_injective
  obtain ⟨f,hf,hg⟩ := independent k S σ hs
  obtain ⟨e,he⟩ := New.exists_ringHom_complex_extend (f:=c.comp q) (φ:=q)
    (c.injective.comp hq) hq (ultra_size _)
  have hc (z : ℂ) (hz : z ∈ u) : e (c z) = z :=
    DFunLike.congr_fun he (⟨z,hu z hz⟩ : S)
  obtain ⟨α,hα⟩ := New.exists_ringEquiv_extend rfl q (e.comp f) hq
    (e.injective.comp hf)
  let φ := extendMap (sample S) σ
  let r : t → S := fun z => ⟨z,hu z (mem_union_left _ z.property)⟩
  obtain ⟨β,hβ⟩ := prescribe e (e.comp φ) (t.image c ∪ (univ.image (fun x : t => f (r x))))
  refine ⟨α,β,?_,?_⟩
  · intro z hz
    have h : β (e (c z)) = e (c (σ z)) :=
      hβ (c z) (mem_union_left _ (mem_image_of_mem _ hz))
    rwa [hc _ (mem_union_left _ hz),hc _ (mem_union_right _ (mem_image_of_mem _ hz))] at h
  intro z hz
  let x := r ⟨z,hz⟩
  have h : β (e (f x)) = e (φ (f x)) :=
    hβ (f x) (mem_union_right _ (mem_image_of_mem _ (mem_univ (⟨z,hz⟩ : t))))
  have ha : α z = e (f x) := hα x
  rw [ha,h,show φ (f x) = f x from hg x]
end GLPrime.Absolute
end
end
-- Absolute.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Absolute
variable {K : Type} [Field K] [IsAlgClosed K] [Countable K]
  {σ τ : ℂ ≃+* ℂ} {s : Finset ℂ} {G : Type*} [Monoid G]
def Small (r : (ℂ ≃+* ℂ) →* G) := ∃ s : Finset ℂ,
  ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → r σ = 1
lemma Small.descent {r : (ℂ ≃+* ℂ) →* G} (hr : Small r)
    (k : K →+* ℂ) (hs : ∀ z, σ (k z) = k z) : r σ = 1 := by
  obtain ⟨s,H⟩ := hr
  obtain ⟨α,β,hβ,ha⟩ := displace k σ hs s
  have he : r (α⁻¹ * β * α) = 1 := by
    apply H
    intro z hz
    change α.symm (β (α z)) = z
    rw [ha z hz,RingEquiv.symm_apply_apply]
  have hb : r β = 1 := by
    calc
      _ = r (α * (α⁻¹ * β * α) * α⁻¹) := by congr 1;group
      _ = 1 := by rw [map_mul,map_mul,he,mul_one,← map_mul,mul_inv_cancel,map_one]
  have hp : r (β⁻¹ * σ) = 1 := by
    apply H
    intro z hz
    change β.symm (σ z) = z
    rw [← hβ z hz,RingEquiv.symm_apply_apply]
  calc
    _ = r β * r (β⁻¹ * σ) := by rw [← map_mul,mul_inv_cancel_left]
    _ = 1 := by rw [hp,hb,one_mul]
lemma Small.eq {r : (ℂ ≃+* ℂ) →* G} (hr : Small r)
    (k : K →+* ℂ) (hs : ∀ z, σ (k z) = τ (k z)) : r σ = r τ := by
  have he : r (τ⁻¹ * σ) = 1 := hr.descent k (fun z => by
    change τ.symm (σ (k z)) = k z
    rw [hs,RingEquiv.symm_apply_apply])
  simpa only [← map_mul,mul_inv_cancel_left,mul_one] using congrArg (fun v => r τ * v) he
end GLPrime.Absolute
end
end
-- Absolute.Relations
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Absolute
open MvPolynomial
variable {K ι : Type} [Field K]
lemma fixed_polynomial (p : MvPolynomial ι K) :
    ∃ t : Finset K, ∀ σ : K ≃+* K, (∀ z ∈ t, σ z = z) → map σ.toRingHom p = p := by
  refine ⟨p.support.image (fun m => p.coeff m),fun σ h => ?_⟩
  ext m
  rw [coeff_map]
  by_cases he : p.coeff m = 0
  · rw [he,map_zero]
  exact h _ (mem_image_of_mem _ (mem_support_iff.mpr he))
lemma stable [Finite ι] (I : Ideal (MvPolynomial ι K)) :
    ∃ t : Finset K, ∀ σ : K ≃+* K, (∀ z ∈ t, σ z = z) →
      ∀ p ∈ I, map σ.toRingHom p ∈ I := by
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian I
  choose t ht using (fixed_polynomial (K:=K) (ι:=ι))
  refine ⟨s.biUnion t,fun σ h => ?_⟩
  have hi : I ≤ I.comap (MvPolynomial.map σ.toRingHom) := by
    conv_lhs => rw [← hs]
    apply Ideal.span_le.mpr
    intro p hp
    rw [SetLike.mem_coe,Ideal.mem_comap,ht p σ fun z hz => h z (mem_biUnion.mpr ⟨p,hp,hz⟩)]
    rw [← hs]
    exact Ideal.subset_span hp
  exact fun _ hp => hi hp
lemma relations [Finite ι] (k : K →+* ℂ) (v : ι → ℂ) :
    ∃ t : Finset K, ∀ σ : K ≃+* K, (∀ z ∈ t, σ z = z) →
      RingHom.ker (eval₂Hom k v) = RingHom.ker (eval₂Hom (k.comp σ.toRingHom) v) := by
  obtain ⟨t,ht⟩ := stable (RingHom.ker (eval₂Hom k v))
  refine ⟨t,fun σ h => ?_⟩
  have he (p : MvPolynomial ι K) :
      p ∈ RingHom.ker (eval₂Hom (k.comp σ.toRingHom) v) ↔
        map σ.toRingHom p ∈ RingHom.ker (eval₂Hom k v) := by
    rw [RingHom.mem_ker,RingHom.mem_ker,eval₂Hom_map_hom]
  ext p
  rw [he]
  refine ⟨ht σ h p,fun hp => ?_⟩
  have hu : ∀ z ∈ t, σ.symm z = z :=
    fun z hz => σ.symm_apply_eq.mpr (h z hz).symm
  have hx := ht σ.symm hu _ hp
  have hi : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id K :=
    RingHom.ext (fun z => σ.symm_apply_apply z)
  rwa [MvPolynomial.map_map,hi,MvPolynomial.map_id] at hx
end GLPrime.Absolute
end
end
-- Absolute.Realize
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Absolute
variable {K : Type} [Field K] [IsAlgClosed K] [Countable K]
  {σ τ : ℂ ≃+* ℂ} {s : Finset ℂ} {G : Type*} [Monoid G]
open MvPolynomial
lemma realize {R : Type} [CommRing R] [Countable R] {f g : R →+* ℂ}
    (h : RingHom.ker f = RingHom.ker g) :
    ∃ σ : ℂ ≃+* ℂ, ∀ z, σ (f z) = g z := by
  let I := RingHom.ker f
  have : Countable (R ⧸ RingHom.ker f) :=
    Cardinal.mk_le_aleph0_iff.mp ((Cardinal.mk_le_of_surjective
      (Ideal.Quotient.mk_surjective (I:=I))).trans Cardinal.mk_le_aleph0)
  have hk (a : R) (ha : a ∈ I) : g a = 0 :=
    RingHom.mem_ker.mp (h.le ha)
  obtain ⟨σ,hσ⟩ := New.exists_ringEquiv_extend rfl (RingHom.kerLift f)
    (Ideal.Quotient.lift I g hk) (RingHom.kerLift_injective f)
    (RingHom.lift_injective_of_ker_le_ideal I hk h.ge)
  exact ⟨σ,fun z => hσ (Ideal.Quotient.mk I z)⟩
omit [IsAlgClosed K] in
lemma lift_fixing (k : K →+* ℂ) (s : Finset ℂ) :
    ∃ t : Finset K, ∀ σ : K ≃+* K, (∀ z ∈ t, σ z = z) →
      ∃ τ : ℂ ≃+* ℂ, (∀ z, τ (k z) = k (σ z)) ∧ (∀ z ∈ s, τ z = z) := by
  obtain ⟨t,ht⟩ := relations k (Subtype.val : s → ℂ)
  refine ⟨t,fun σ h => ?_⟩
  obtain ⟨τ,hτ⟩ := realize (ht σ h)
  refine ⟨τ,fun z => ?_,fun z hz => ?_⟩
  · simpa using hτ (C z)
  · simpa using hτ (X (⟨z,hz⟩ : s))
end GLPrime.Absolute
end
end
-- Absolute.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Absolute
variable {K : Type} [Field K] [IsAlgClosed K] [Countable K]
  {σ τ : ℂ ≃+* ℂ} {s : Finset ℂ} {G : Type*} [Monoid G]
variable [CharZero K] {r : (ℂ ≃+* ℂ) →* G}
omit [CharZero K] [IsAlgClosed K] in
lemma lifts (k : K →+* ℂ) (σ : K ≃+* K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ z, τ (k z) = k (σ z) :=
  New.exists_ringEquiv_extend rfl k (k.comp σ.toRingHom) k.injective (k.comp σ.toRingHom).injective
def lift (k : K →+* ℂ) (σ : Gal(K/ℚ)) := (lifts k σ.toRingEquiv).choose
omit [IsAlgClosed K] in
lemma lift_spec (k : K →+* ℂ) (σ : Gal(K/ℚ)) (z : K) : lift k σ (k z) = k (σ z) :=
  (lifts k σ.toRingEquiv).choose_spec z
def restrict (hr : Small r) (k : K →+* ℂ) : Gal(K/ℚ) →* G where
  toFun σ := r (lift k σ)
  map_one' := hr.descent k (lift_spec k 1)
  map_mul' σ τ := by
    rw [← map_mul]
    apply hr.eq k
    intro z
    rw [lift_spec]
    change k (σ (τ z)) = lift k σ (lift k τ (k z))
    rw [lift_spec,lift_spec]
lemma restrict_spec (hr : Small r) (k : K →+* ℂ) (g : Gal(K/ℚ))
    (hs : ∀ z, σ (k z) = k (g z)) : restrict hr k g = r σ :=
  hr.eq k fun z => (lift_spec k g z).trans (hs z).symm
lemma Small.profinite (hr : Small r) (k : K →+* ℂ) :
    ∃ t : Finset K, ∀ g : Gal(K/ℚ), (∀ z ∈ t, g z = z) → restrict hr k g = 1 := by
  obtain ⟨s,h⟩ := hr
  obtain ⟨t,ht⟩ := lift_fixing k s
  refine ⟨t,fun g hg => ?_⟩
  obtain ⟨σ,hσ,hs⟩ := ht g.toRingEquiv hg
  exact (restrict_spec ⟨s,h⟩ k g hσ).trans (h σ hs)
omit [Countable K] [IsAlgClosed K] in
lemma locally_trivial [Algebra.IsIntegral ℚ K] {ρ : Gal(K/ℚ) →* G}
    (h : ∃ t : Finset K, ∀ g : Gal(K/ℚ), (∀ z ∈ t, g z = z) → ρ g = 1) :
    ∀ᶠ g in 𝓝 (1 : Gal(K/ℚ)), ρ g = 1 := by
  obtain ⟨t,ht⟩ := h
  apply Eventually.mono (t.eventually_all.mpr
    (show ∀ z ∈ t, ∀ᶠ g in 𝓝 (1 : Gal(K/ℚ)), g z = z from fun z _ =>
      (stabilizer_isOpen_of_isIntegral (K:=ℚ) z).mem_nhds (Subgroup.one_mem _)))
  exact ht
end GLPrime.Absolute
end
end
-- Kummer.Galois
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
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
variable {ψ φ : U →* ℂ} {θ₁ θ₂ θ₃ : Gamma1 N →* ℂ} {ρ : ℂ ≃+* ℂ}
open Absolute
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Countable K] 
  [Algebra.IsAlgebraic ℚ K] [NeZero N] [NeZero d]
def galois (hN : 5 ≤ N) (d : ℕ) [NeZero d] (k : K →+* ℂ) :
    Gal(K/ℚ) →* Function.End (FChar (Gamma1 N) d) :=
  Absolute.restrict (r:=onCharacters hN d) (finite_support hN d) k
omit [Algebra.IsAlgebraic ℚ K] in
lemma galois_spec (hN : 5 ≤ N) (k : K →+* ℂ) (g : Gal(K/ℚ))
    (hs : ∀ z, σ (k z) = k (g z)) (χ : FChar (Gamma1 N) d) :
    Transport N d σ χ.val (galois hN d k g χ).val := by
  have he : galois hN d k g = onCharacters hN d σ :=
    restrict_spec (r:=onCharacters hN d) (finite_support hN d) k g hs
  rw [he]
  exact cAct_spec hN σ χ
theorem galois_open (hN : 5 ≤ N) (d : ℕ) [NeZero d] (k : K →+* ℂ) :
    ∀ᶠ g in 𝓝 (1 : Gal(K/ℚ)), galois hN d k g = 1 := by
  let := Algebra.isAlgebraic_iff_isIntegral.mp (inferInstance : Algebra.IsAlgebraic ℚ K)
  exact locally_trivial (Small.profinite (r:=onCharacters hN d) (finite_support hN d) k)
end GLPrime.ModularField
end
end
-- Transfer.Detector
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
variable {V : ValuationSubring ℂ} {X Y Z : PField} {p ℓ : ℕ} {σ : ℂ ≃+* ℂ}
variable {χ ψ θ ρ : Gamma1 M →* ℂ}
def DetectAt (V : ValuationSubring ℂ) (M d : ℕ) :=
  ∀ (n : ℕ) [NeZero n] (χ : Gamma1 M →* ℂ), FiniteOrder d χ →
    ∀ a : E, eigen χ a → Image V n (a^d) 1 → χ = 1
lemma detectAt_all (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] (hc : N.Coprime ℓ) :
    ∃ s : Finset ℂ, ∀ (V : ValuationSubring ℂ), GoodConstants V s →
      ∀ (r : ℕ), 0 < r → ∀ (m : ℕ), DetectAt V (N*ℓ^r) (ℓ^m) := by
  obtain ⟨s,hs⟩ := chart_detection N ℓ hc
  exact ⟨s,fun V hv r hr m => hs V hv r hr m⟩
def charDiv {U : Type} [Group U] (f g : U →* ℂ) : U →* ℂ where
  toFun A := f A / g A
  map_one' := by simp
  map_mul' A B := by simp [div_mul_div_comm]
theorem DetectAt.eq [NeZero d] [NeZero n] (hd : DetectAt V M d)
    (hx : FiniteOrder d χ) (hy : FiniteOrder d ψ) (ha : eigen χ a) (hb : eigen ψ b)
    (he : Chart n (ambient ((a/b)^d)) X) (hr : Reduces V (constQ z * X) 1) : χ = ψ := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq z (NeZero.pos d)
  have hv : FiniteOrder d (charDiv χ ψ) := by
    intro A
    change (χ A / ψ A)^d = _
    rw [div_pow,hx A,hy A,div_one]
  have hu : eigen (charDiv χ ψ) (a/b) := by
    intro A
    change _ = algebraMap ℂ E (χ A / ψ A) * _
    rw [map_div₀,ha A,hb A,map_div₀,div_mul_div_comm]
  have ht := hd n _ hv _ (hu.scale c) ⟨_,by
    rw [mul_pow,← map_pow,hc,map_mul]
    exact (constChart n z).mul he,hr⟩
  ext A
  have h : χ A / ψ A = 1 := DFunLike.congr_fun ht A
  exact (div_eq_one_iff_eq (isUnit_iff_ne_zero.mp ((Group.isUnit A).map ψ))).mp h
lemma eigen.powChar (ha : eigen χ a) (p : ℕ) : eigen (χ^p) (a^p) := by
  intro A
  rw [map_pow,ha A,mul_pow,MonoidHom.pow_apply,map_pow]
lemma FiniteOrder.mulChar (hx : FiniteOrder d χ) (hy : FiniteOrder d ψ) (p : ℕ) :
    FiniteOrder d (χ*ψ^p) := by
  intro A
  rw [MonoidHom.mul_apply,MonoidHom.pow_apply,mul_pow,hx A,← pow_mul,Nat.mul_comm,pow_mul,hy A,
    one_pow,one_mul]
end GLPrime.ModularField
end
end
-- Transfer.Diamond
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
variable {V : ValuationSubring ℂ} {X Y Z : PField} {p ℓ : ℕ} {σ : ℂ ≃+* ℂ}
variable {χ ψ θ ρ : Gamma1 M →* ℂ}
def diamondConj (B : Gamma0 M) : Gamma1 M →* Gamma1 M where
  toFun A := ⟨B.val * A.val * B.val⁻¹,by
    let D : Gamma0 M := ⟨A.val,Gamma1_in_Gamma0 M A.property⟩
    have hD : D ∈ Gamma1' M := (Gamma1_to_Gamma0_mem D).mpr ((Gamma1_mem M _).mp A.property)
    have h : B*D*B⁻¹ ∈ Gamma1' M :=
      (inferInstance : (Gamma0Map M).ker.Normal).conj_mem D hD B
    exact (Gamma1_mem M _).mpr ((Gamma1_to_Gamma0_mem _).mp h)⟩
  map_one' := by apply Subtype.ext; change B.val * 1 * B.val⁻¹ = 1; group
  map_mul' A C := by
    apply Subtype.ext
    change B.val * (A.val*C.val) * B.val⁻¹ =
      (B.val*A.val*B.val⁻¹) * (B.val*C.val*B.val⁻¹)
    group
lemma eigen.diamond (ha : eigen χ a) (B : Gamma0 M) :
    eigen (χ.comp (diamondConj B)) (act B.val⁻¹ a) := by
  intro A
  have h : A.val * B.val⁻¹ = B.val⁻¹ * (diamondConj B A).val := by
    change _ = B.val⁻¹ * (B.val * A.val * B.val⁻¹)
    group
  have he := congrArg (fun D => act D a) h
  simp only [map_mul] at he
  change act A.val (act B.val⁻¹ a) = act B.val⁻¹ (act (diamondConj B A).val a) at he
  rw [he,ha _,map_mul,act_c,MonoidHom.comp_apply]
lemma FiniteOrder.diamond (h : FiniteOrder d χ) (B : Gamma0 M) :
    FiniteOrder d (χ.comp (diamondConj B)) := fun _ => h _
lemma Shift.invDiamond [NeZero M] (hs : Shift M σ⁻¹ (a^d) (c^d)) (hM : 4 ≤ M)
    (hc : eigen ρ c) (hr : FiniteOrder d ρ) (B : Gamma0 M) :
    Shift M σ ((act B.val⁻¹ c)^d) ((act B.val⁻¹ a)^d) := by
  have h := hs.symm.diamond hM (hc.power hr) ((Gamma0 M).inv_mem B.property)
  rwa [inv_inv,map_pow,map_pow] at h
end GLPrime.ModularField
end
end
-- Transfer.Width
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
variable {V : ValuationSubring ℂ} {X Y Z : PField} {p ℓ : ℕ} {σ : ℂ ≃+* ℂ}
variable {χ ψ θ ρ : Gamma1 M →* ℂ}
open Eisen.Coeff
open Function.Periodic (qParam)
variable {s t : Mer} {F G : (PowerSeries ℂ)}
lemma powers_series [NeZero p] (h : SeriesAt f F M) (g : ℍ → ℍ)
    (he : ∀ τ, qt M (g τ) = qt N τ ^ p) :
    SeriesAt (fun τ => f (g τ)) (PowerSeries.expand p (NeZero.ne p) F) N := by
  intro τ
  have inj : Function.Injective (p * ·) := fun _ _ e => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) e
  refine (inj.hasSum_iff fun m hm => ?_).mp ?_
  · have h' : ¬p ∣ m := fun ⟨i,hi⟩ => hm ⟨i,hi.symm⟩
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h',zero_smul]
  · have hv := he τ
    unfold Registry.qt at hv
    simpa only [Function.comp_def,PowerSeries.coeff_expand_mul,pow_mul,hv] using h (g τ)
lemma rotate_series (h : SeriesAt f F M) (g : ℍ → ℍ)
    (he : ∀ τ, qt M (g τ) = x * qt N τ) :
    SeriesAt (fun τ => f (g τ)) (PowerSeries.rescale x F) N := by
  intro τ
  have hv := he τ
  unfold Registry.qt at hv
  refine (h (g τ)).congr_fun ?_
  intro n
  rw [hv,PowerSeries.coeff_rescale,smul_eq_mul,smul_eq_mul,mul_pow]
  ring
lemma qt_width (M p : ℕ) [NeZero M] [NeZero p] (τ : ℍ) :
    qt M τ = qt (M*p) τ ^ p := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hM : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [Registry.qt,Registry.qt,qParam,qParam,← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp
lemma Chart.grow [NeZero M] (h : Chart M s X) (p : ℕ) [NeZero p] :
    Chart (M*p) s (expandQ ℂ p X) := by
  apply Chart.ind (P := fun t Y => Chart (M*p) t (expandQ ℂ p Y)) h
  · intro h F hf
    rw [expand_inc]
    exact Chart.series (powers_series hf id (qt_width M p))
  intro s t X Y hx hy
  rw [map_div₀]
  exact hx.div hy
end GLPrime.ModularField
end
end
-- Transfer.Compare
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
variable {V : ValuationSubring ℂ} {X Y Z : PField} {p ℓ : ℕ} {σ : ℂ ≃+* ℂ}
variable {χ ψ θ ρ : Gamma1 M →* ℂ}
variable [NeZero M] [Fact p.Prime] [CharP (IsLocalRing.ResidueField V) p] [NeZero d]
variable {B₀ : Gamma0 M} {J : ZMod p → ℤ} {L : E}
def NormChart (M p d : ℕ) [NeZero M] [NeZero p] (B₀ : Gamma0 M) (J : ZMod p → ℤ)
    (a L : E) :=
  ∀ X Y, Chart M (ambient (a^d)) X → Chart M (ambient ((act B₀.val⁻¹ a)^d)) Y →
    Chart (M*p) (ambient (L^d)) (finiteQ p J X * expandQ ℂ (p*p) Y)
omit [CharP (IsLocalRing.ResidueField V) p] [NeZero d] in
lemma NormChart.compare (ht : NormChart M p d B₀ J a L)
    (hx : Chart M (ambient (a^d)) X) (hy : Chart M (ambient (c^d)) Y)
    (hs : Shift M σ (a^d) (b^d)) (hr : Shift M σ (c^d) ((act B₀.val⁻¹ a)^d)) :
    Chart (M*p) (ambient ((L/(b*c^p))^d)) (comparisonQ p J σ X Y) := by
  have hu := ht _ _ hx (hr.transforms hy)
  have hv := (hs.transforms hx).grow p
  have hw := (hy.grow p).pow p
  rw [div_pow,mul_pow,← pow_mul,Nat.mul_comm p d,pow_mul,map_div₀,map_mul,map_pow ambient (c^d)]
  exact hu.div (hv.mul hw)
omit [NeZero d] in
lemma arithmetic_col (hM : 4 ≤ M) (ha : a ≠ 0) (hχ : FiniteOrder d χ) (he : eigen χ a) :
    ∃ X ∈ arithmeticField, X ≠ 0 ∧ Chart M (ambient (a^d)) X := by
  obtain ⟨X,hx,hy⟩ := arithmetic_expansion hM (column_le M (he.power hχ))
  exact ⟨_,hx,fun h => pow_ne_zero d ha ((map_eq_zero_iff _ ambient.injective).mp
    ((hy.cancel Chart.zero).mpr h)),hy⟩
theorem NormChart.characters (ht : NormChart M p d B₀ J a L) (hM : 4 ≤ M)
    (hd : DetectAt V M d) (hf : ResidueFrob V p σ)
    (hx : FiniteOrder d χ) (hy : FiniteOrder d ψ) (hz : FiniteOrder d ρ) (hu : FiniteOrder d θ)
    (ht₁ : Transport M d σ χ ψ) (ht₂ : Transport M d σ⁻¹ χ ρ)
    (ha : a ≠ 0) (he : eigen χ a) (hL : eigen θ L) :
    θ = ψ * (ρ.comp (diamondConj B₀))^p := by
  obtain ⟨b,_,hb,hs⟩ := ht₁.apply hM ha he
  obtain ⟨c,hc,hg,hr⟩ := ht₂.apply hM ha he
  have hc' := (map_ne_zero (act B₀.val⁻¹)).mpr hc
  obtain ⟨X,hX,hn,hnX⟩ := arithmetic_col hM ha hx he
  obtain ⟨Y,hY,hm,hmY⟩ := arithmetic_col hM hc' (hz.diamond B₀) (hg.diamond B₀)
  obtain ⟨z,_,hv⟩ := hf.arithmetic hX hY hn hm J
  exact hd.eq hu (hy.mulChar (hz.diamond B₀) _) hL (hb.mul ((hg.diamond B₀).powChar _))
    (ht.compare hnX hmY hs (hr.invDiamond hM hg hz B₀)) hv
end GLPrime.ModularField
end
end
-- Transfer.Mer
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
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
open Registry.Operators (rearrange perm ratio)
variable [Fact p.Prime]
variable {X Y Z : PField} {q q' : Mer}
open Function.Periodic (qParam)
open Registry (omegaN omega_ne)
def takeH (J : ZMod p → ℤ) (t : Option (ZMod p)) : H →+* H where
  toFun h := ⟨takeRep J t h.val,takeRep_hol (holo h) J t⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
lemma takeH_at (J : ZMod p → ℤ) (t : Option (ZMod p)) (h : H) (τ : ℍ) :
    evalH τ (takeH J t h) = evalH (repGL J t • τ) h := rfl
lemma takeH_inj (J : ZMod p → ℤ) (t : Option (ZMod p)) : Function.Injective (takeH J t) := by
  intro u v h
  apply eval_ext
  intro τ
  simpa only [takeH_at,smul_inv_smul] using congrArg (evalH ((repGL J t)⁻¹ • τ)) h
def merPull (J : ZMod p → ℤ) (t : Option (ZMod p)) : Mer →+* Mer :=
  extend (takeH_inj J t)
lemma merPull_inc (J : ZMod p → ℤ) (t : Option (ZMod p)) (h : H) :
    merPull J t (inc H h) = inc H (takeH J t h) := extend_inc _ h
lemma ambient_pull (hl : Lifts J) (t : Option (ZMod p)) (a : E) :
    ambient (pull hl t a) = merPull J t (ambient a) := by
  obtain ⟨u,v,_,rfl⟩ := get_fraction a
  change ambient (pull hl t (liftR u / liftR v)) = merPull J t (ambient (liftR u / liftR v))
  simp only [map_div₀,ambient_lift,pull_lift,merPull_inc]
  rfl
lemma rep_none_width [NeZero M] (J : ZMod p → ℤ) (τ : ℍ) :
    qt M (repGL J none • τ) = qt (M*p) τ ^ (p*p) := by
  rw [pow_mul,← qt_width,Registry.qt,Registry.qt,qParam,qParam,← Complex.exp_nat_mul,rep_none]
  congr 1
  ring
lemma rep_some_width [NeZero M] (J : ZMod p → ℤ) (i : ZMod p) (τ : ℍ) :
    qt M (repGL (fun j => (M:ℤ)*J j) (some i) • τ) =
      omegaN p ^ J i * qt (M*p) τ := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hM : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [Registry.qt,Registry.qt,qParam,qParam,rep_some,omegaN,← Complex.exp_int_mul,← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring
end GLPrime.ModularField
end
end
-- Transfer.Chart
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
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
open Registry.Operators (rearrange perm ratio)
variable [Fact p.Prime]
variable {X Y Z : PField} {q q' : Mer}
open Function.Periodic (qParam)
open Registry (omegaN omega_ne)
def mulLift (M : ℕ) (J : ZMod p → ℤ) (i : ZMod p) : ℤ := (M:ℤ)*J i
variable [NeZero M]
lemma Chart.none_rep (h : Chart M q X) (J : ZMod p → ℤ) :
    Chart (M*p) (merPull J none q) (expandQ ℂ (p*p) X) := by
  apply Chart.ind (P := fun r Y =>
    Chart (M*p) (merPull J none r) (expandQ ℂ (p*p) Y)) h
  · intro h F hf
    rw [expand_inc,merPull_inc]
    exact Chart.series (powers_series hf (fun τ : ℍ => repGL J none • τ) (rep_none_width J))
  intro s t X Y hx hy
  rw [map_div₀,map_div₀]
  exact hx.div hy
lemma Chart.some_rep (h : Chart M q X) (J : ZMod p → ℤ) (i : ZMod p) :
    Chart (M*p) (merPull (mulLift M J) (some i) q) (branchQ p (J i) X) := by
  apply Chart.ind (P := fun r Y =>
    Chart (M*p) (merPull (mulLift M J) (some i) r) (branchQ p (J i) Y)) h
  · intro h F hf
    rw [branchQ,rotate_inc,merPull_inc]
    exact Chart.series (rotate_series hf (fun τ : ℍ => repGL (mulLift M J) (some i) • τ)
      (rep_some_width J i))
  intro s t X Y hx hy
  rw [map_div₀,map_div₀]
  exact hx.div hy
omit [Fact p.Prime] in
lemma Chart.prod (S : Finset ι) (A : ι → Mer) (B : ι → PField)
    (h : ∀ i ∈ S, Chart M (A i) (B i)) :
    Chart M (∏ i ∈ S, A i) (∏ i ∈ S, B i) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Chart.one
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self i S)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
lemma Chart.finite_rep (h : Chart M q X) (J : ZMod p → ℤ) :
    Chart (M*p) (∏ i : ZMod p, merPull (mulLift M J) (some i) q) (finiteQ p J X) :=
  Chart.prod _ _ _ (fun i _ => h.some_rep J i)
end GLPrime.ModularField
end
end
-- Transfer.Norm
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
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
open Registry.Operators (rearrange perm ratio)
variable [Fact p.Prime]
variable {X Y Z : PField} {q q' : Mer}
open Function.Periodic (qParam)
open Registry (omegaN omega_ne)
def adjust (B : DM.SL) : Option (ZMod p) → DM.SL
  | none => B
  | some _ => 1
def branch (hl : Lifts J) (B : DM.SL) (t : Option (ZMod p)) : E →+* E :=
  (pull hl t).comp (act (adjust B t)⁻¹).toRingHom
def heckeNorm (hl : Lifts J) (B : DM.SL) (a : E) : E :=
  ∏ t : Option (ZMod p), branch hl B t a
lemma heckeNorm_ne (hl : Lifts J) (B : DM.SL) (ha : a ≠ 0) : heckeNorm hl B a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => (map_ne_zero _).mpr ha
lemma branch_some (hl : Lifts J) (B : DM.SL) (i : ZMod p) (a : E) :
    branch hl B (some i) a = pull hl (some i) a := by
  change pull hl (some i) (act (1:DM.SL)⁻¹ a) = _
  rw [inv_one,map_one]
  rfl
lemma branch_none (hl : Lifts J) (B : DM.SL) (a : E) :
    branch hl B none a = pull hl none (act B⁻¹ a) := rfl
lemma branch_const (hl : Lifts J) (B : DM.SL) (t : Option (ZMod p)) (x : ℂ) :
    branch hl B t (algebraMap ℂ E x) = algebraMap ℂ E x := by
  change pull hl t (act _ (algebraMap ℂ E x)) = _
  rw [act_c,pull_const]
lemma norm_chart [NeZero M] (hl : Lifts (mulLift M J)) (B : Gamma0 M) (a : E) (d : ℕ) :
    NormChart M p d B J a (heckeNorm hl B.val a) := by
  intro X Y hx hy
  have he : heckeNorm hl B.val a ^ d = heckeNorm hl B.val (a^d) := by
    simp only [heckeNorm,prod_pow,map_pow]
  rw [he,heckeNorm,Fintype.prod_option,branch_none,map_mul,map_prod,mul_comm (ambient _)]
  simp only [branch_some,ambient_pull,map_pow (act B.val⁻¹)]
  exact (hx.finite_rep J).mul (hy.none_rep (mulLift M J))
end GLPrime.ModularField
end
end
-- Transfer.Correct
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
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
open Registry.Operators (rearrange perm ratio)
variable [Fact p.Prime]
variable {B₀ : Gamma0 M} {T : DM.SL}
def corrected (J : ZMod p → ℤ) (B : DM.SL) (t : Option (ZMod p)) :=
  (adjust B t).val * rep p J t
lemma corrected_factor (hl : Lifts J) (B A : DM.SL) (t : Option (ZMod p)) :
    ∃ T : DM.SL, corrected J B t * A.val = T.val * corrected J B (indexPerm p A t) := by
  obtain ⟨C,hC⟩ := rep_factor hl A t
  refine ⟨adjust B t * C * (adjust B (indexPerm p A t))⁻¹,?_⟩
  simp only [corrected,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_assoc,hC]
  simp only [← Matrix.mul_assoc,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,mul_one]
omit [Fact p.Prime] in
lemma corrected_strip (he : corrected J B t * A.val = T.val * corrected J B s) :
    rep p J t * A.val = ((adjust B t)⁻¹ * T * adjust B s).val * rep p J s := by
  have h := congrArg (((adjust B t)⁻¹).val * ·) he
  simp only [corrected,← Matrix.mul_assoc,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_mul] at h
  rw [mul_assoc (adjust B t)⁻¹]
  exact h
def stable (M : ℕ) (R₀ : Matrix (Fin 2) (Fin 2) ℤ) :=
  (R₀ 0 0 : ZMod M) = 1 ∧ (R₀ 1 0 : ZMod M) = 0
lemma stable.mul (hr : stable M R₀) (hs : stable M S₀) : stable M (R₀*S₀) := by
  simp [stable,Matrix.mul_apply,Fin.sum_univ_two,hr.1,hr.2,hs.1,hs.2]
lemma stable.cancel (hs : stable M S₀) (h : stable M (R₀*S₀)) : stable M R₀ := by
  simpa [stable,Matrix.mul_apply,Fin.sum_univ_two,hs.1,hs.2] using h
lemma stable.of_mem (h : A ∈ Gamma1 M) : stable M A.val :=
  ⟨((Gamma1_mem M A).mp h).1,((Gamma1_mem M A).mp h).2.2⟩
lemma stable.mem (h : stable M A.val) : A ∈ Gamma1 M := by
  have he := congrArg (Int.cast (R:=ZMod M)) A.property
  rw [Matrix.det_fin_two,Int.cast_sub,Int.cast_mul,Int.cast_mul,h.1,h.2,Int.cast_one,
    one_mul,mul_zero,sub_zero] at he
  exact (Gamma1_mem _ _).mpr ⟨h.1,he,h.2⟩
end GLPrime.ModularField
end
end
-- Transfer.Cover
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
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
open Registry.Operators (rearrange perm ratio)
variable [Fact p.Prime]
variable {B₀ : Gamma0 M} {T : DM.SL}
def BaseAt (p : ℕ) (B : Gamma0 M) := (B.val 1 1 : ZMod M) = p
omit [Fact p.Prime] in
lemma base_exists [NeZero M] (h : p.Coprime M) : ∃ B : Gamma0 M, BaseAt p B := by
  let g := ZMod.unitOfCoprime p h
  let A := DM.lift (Registry.diag g)
  have he : (DM.reduce M A).val = !![(g⁻¹).val,0;0,g.val] := by
    change (label M (DM.lift (Registry.diag g))).val.val = _
    rw [DM.label_lift,Registry.diag_eq]
  have hA : A ∈ Gamma0 M := by rw [Gamma0_mem,← DM.reduce_apply,he]; rfl
  refine ⟨⟨A,hA⟩,?_⟩
  change (A 1 1 : ZMod M) = _
  rw [← DM.reduce_apply,he]
  rfl
lemma lift_exists (h : p.Coprime M) : ∃ J : ZMod p → ℤ, Lifts (mulLift M J) := by
  have hm : (M:ZMod p) ≠ 0 := by
    exact (ZMod.unitOfCoprime M h.symm).ne_zero
  refine ⟨fun i => ((M:ZMod p)⁻¹*i).val,fun i => ?_⟩
  simp [mulLift,mul_inv_cancel_left₀ hm]
omit [Fact p.Prime] in
lemma BaseAt.stable_rep (h : BaseAt p B₀) (J : ZMod p → ℤ) (t : Option (ZMod p)) :
    stable M (corrected J B₀.val t) := by
  cases t with
  | some i =>
    simp [stable,corrected,adjust,rep]
  | none =>
    have he := congrArg (Int.cast (R:=ZMod M)) B₀.val.property
    have hc := Gamma0_mem.mp B₀.property
    unfold BaseAt at h
    rw [Matrix.det_fin_two,Int.cast_sub,Int.cast_mul,Int.cast_mul,h,hc,Int.cast_one,
      mul_zero,sub_zero] at he
    simp [stable,corrected,adjust,rep,Matrix.mul_apply,Fin.sum_univ_two,hc,he]
def Covers (J : ZMod p → ℤ) (B₀ : Gamma0 M) (A : Gamma1 M) 
    (T : Option (ZMod p) → Gamma1 M) :=
  ∀ t, corrected J B₀.val t * A.val.val =
    (T t).val.val * corrected J B₀.val (indexPerm p A.val t)
lemma covers_exists (hl : Lifts J) (hb : BaseAt p B₀) (A : Gamma1 M) :
    ∃ T, Covers J B₀ A T := by
  choose T hT using corrected_factor hl B₀.val A.val
  have hm (t) : T t ∈ Gamma1 M := by
    apply stable.mem
    apply (hb.stable_rep J (indexPerm p A.val t)).cancel
    rw [← hT t]
    exact (hb.stable_rep J _).mul (stable.of_mem A.property)
  exact ⟨fun t => ⟨T t,hm t⟩,hT⟩
end GLPrime.ModularField
end
end
-- Transfer.Action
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
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
open Registry.Operators (rearrange perm ratio)
variable [Fact p.Prime]
variable {B₀ : Gamma0 M} {T : DM.SL}
lemma corrected_smul (he : corrected J B t * A.val = T.val * corrected J B s) (τ : ℍ) :
    adjust B s • (repGL J s • (A⁻¹ • τ)) =
      T⁻¹ • (adjust B t • (repGL J t • τ)) := by
  have ht := rep_intertwine (corrected_strip he) (A⁻¹ • τ)
  rw [smul_inv_smul] at ht
  rw [ht,mul_smul,mul_smul,smul_inv_smul,inv_smul_smul]
lemma branch_lift (hl : Lifts J) (t : Option (ZMod p)) (B : DM.SL) (u : R) :
    branch hl B t (liftR u) = liftR (pullR hl t (move (adjust B t)⁻¹ u)) := by
  change pull hl t (act _ (liftR u)) = _
  rw [act_lift,pull_lift]
lemma branch_act (hl : Lifts J) (he : corrected J B t * A.val = T.val * corrected J B s)
    (a : E) : act A (branch hl B s a) = branch hl B t (act T a) := by
  have hv (u : R) : act A (branch hl B s (liftR u)) = branch hl B t (act T (liftR u)) := by
    simp only [branch_lift,act_lift]
    refine congrArg liftR (values ?_)
    intro τ
    simp only [move_at,pullR_at,inv_inv,corrected_smul he]
  obtain ⟨u,v,_,rfl⟩ := get_fraction a
  change act A (branch hl B s (liftR u / liftR v)) = branch hl B t (act T (liftR u / liftR v))
  simp only [map_div₀,hv]
variable {A₀ : Gamma1 M} {T₀ : Option (ZMod p) → Gamma1 M} {χ : Gamma1 M →* ℂ}
lemma Covers.norm_act (hl : Lifts J) (he : Covers J B₀ A₀ T₀) (ha : eigen χ a) :
    act A₀.val (heckeNorm hl B₀.val a) =
      algebraMap ℂ E (∏ t, χ (T₀ t)) * heckeNorm hl B₀.val a := by
  rw [heckeNorm,map_prod,map_prod,← prod_mul_distrib]
  rw [← Equiv.prod_comp (indexPerm p A₀.val) (fun t => act A₀.val (branch hl B₀.val t a))]
  refine prod_congr rfl (fun t _ => ?_)
  rw [branch_act hl (he t),ha _,map_mul,branch_const]
end GLPrime.ModularField
end
end
-- Transfer.Relation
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
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
open Registry.Operators (rearrange perm ratio)
variable [Fact p.Prime]
variable {B₀ : Gamma0 M} {T : DM.SL}
variable {χ ψ θ ρ : Gamma1 M →* ℂ}
variable {V : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ}
variable {A₀ : Gamma1 M} {T₀ : Option (ZMod p) → Gamma1 M}
lemma heckeNorm_fixed (hl : Lifts J) (hb : BaseAt p B₀) (ha : eigen χ a) (hx : FiniteOrder d χ) :
    (heckeNorm hl B₀.val a)^d ∈ column M := by
  intro A hA
  let A₀ : Gamma1 M := ⟨A,hA⟩
  obtain ⟨T₀,ht⟩ := covers_exists hl hb A₀
  have hh : (∏ t, χ (T₀ t)) ^ d = 1 := by
    rw [← prod_pow]
    exact prod_eq_one (fun t _ => hx _)
  rw [map_pow,ht.norm_act hl ha,mul_pow,← map_pow,hh,map_one,one_mul]
lemma Covers.norm_value (hl : Lifts J) (he : Covers J B₀ A₀ T₀) (hn : a ≠ 0)
    (ha : eigen χ a) (ht : eigen θ (heckeNorm hl B₀.val a)) :
    ∏ t, χ (T₀ t) = θ A₀ := by
  apply (algebraMap ℂ E).injective
  apply mul_right_cancel₀ (heckeNorm_ne hl B₀.val hn)
  rw [← he.norm_act hl ha,← ht A₀]
variable [NeZero M] [NeZero d] [CharP (IsLocalRing.ResidueField V) p]
theorem Covers.relation (hl : Lifts (mulLift M J)) (hb : BaseAt p B₀)
    (he : Covers (mulLift M J) B₀ A₀ T₀) (hM : 5 ≤ M)
    (hd : DetectAt V M d) (hf : ResidueFrob V p σ)
    (hx : FiniteOrder d χ) (hy : FiniteOrder d ψ) (hz : FiniteOrder d ρ)
    (ht₁ : Transport M d σ χ ψ) (ht₂ : Transport M d σ⁻¹ χ ρ) :
    ∏ t, χ (T₀ t) = ψ A₀ * ρ (diamondConj B₀ A₀)^p := by
  obtain ⟨a,hn,ha⟩ := hx.represent (principal_le_column _) (free_column hM)
  obtain ⟨θ,hu,ht⟩ := eigen_exists (heckeNorm_ne hl _ hn) (heckeNorm_fixed hl hb ha hx)
  have hi := (norm_chart hl B₀ a d).characters (by omega) hd hf hx hy hz hu ht₁ ht₂ hn ha ht
  rw [he.norm_value hl hn ha ht,hi,MonoidHom.mul_apply,MonoidHom.pow_apply,MonoidHom.comp_apply]
end GLPrime.ModularField
end
end
-- Transfer.Galois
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
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
open Registry.Operators (rearrange perm ratio)
variable [Fact p.Prime]
variable {B₀ : Gamma0 M} {T : DM.SL}
variable {V : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ}
variable {A₀ : Gamma1 M} {T₀ : Option (ZMod p) → Gamma1 M}
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Countable K]
variable [NeZero M] [NeZero d]
def diamondChar (B : Gamma0 M) (χ : FChar (Gamma1 M) d) : FChar (Gamma1 M) d :=
  ⟨_,χ.property.diamond B⟩
omit [NeZero d] in
lemma Transport.diamond {χ ψ : Gamma1 M →* ℂ} (h : Transport M d σ χ ψ)
    (hM : 4 ≤ M) (hx : FiniteOrder d χ) (B : Gamma0 M) :
    Transport M d σ (χ.comp (diamondConj B)) (ψ.comp (diamondConj B)) := by
  obtain ⟨a,b,ha,hb,he,hf,hs⟩ := h
  refine ⟨_,_,(map_ne_zero _).mpr ha,(map_ne_zero _).mpr hb,he.diamond B,hf.diamond B,?_⟩
  rw [← map_pow,← map_pow]
  exact hs.diamond hM (he.power hx) ((Gamma0 M).inv_mem B.property)
lemma Covers.galois (hl : Lifts (mulLift M J)) (hb : BaseAt p B₀)
    (he : Covers (mulLift M J) B₀ A₀ T₀) (hM : 5 ≤ M) [CharP (IsLocalRing.ResidueField V) p]
    (hd : DetectAt V M d) (hf : ResidueFrob V p σ)
    (k : K →+* ℂ) (g : Gal(K/ℚ)) (hs : ∀ z, σ (k z) = k (g z)) (χ : FChar (Gamma1 M) d) :
    ∏ t, χ.val (T₀ t) = (GLPrime.ModularField.galois hM d k g χ).val A₀ *
      (GLPrime.ModularField.galois hM d k g⁻¹ (diamondChar B₀ χ)).val A₀ ^ p := by
  have hr (z) : σ⁻¹ (k z) = k (g⁻¹ z) := by
    apply σ.injective
    rw [hs]
    exact (σ.apply_symm_apply _).trans (congrArg k (g.apply_symm_apply z)).symm
  have h₁ := galois_spec hM k g hs χ
  have h₂ := galois_spec hM k g⁻¹ hr χ
  have h₃ := galois_spec hM k g⁻¹ hr (diamondChar B₀ χ)
  have hu := h₃.unique (by omega) (h₂.diamond (by omega) χ.property B₀)
  rw [hu,MonoidHom.comp_apply]
  exact he.relation hl hb hM hd hf χ.property (GLPrime.ModularField.galois hM d k g χ).property
    (GLPrime.ModularField.galois hM d k g⁻¹ χ).property h₁ h₂
end GLPrime.ModularField
end
end
-- Place.Hecke
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
open New CongruenceSubgroup GLPrime.ModularField
open scoped MatrixGroups
variable {M N d ℓ : ℕ} {g : GQ} {k : Ω →+* ℂ}
def Correspondence (k : Ω →+* ℂ) (M d p : ℕ) [NeZero M] [NeZero d] [Fact p.Prime]
    (g : GQ) :=
  ∀ (hM : 5 ≤ M) (B : Gamma0 M), BaseAt p B →
    ∀ (J : ZMod p → ℤ), Lifts (mulLift M J) →
    ∀ (A : Gamma1 M) (T : Option (ZMod p) → Gamma1 M), Covers (mulLift M J) B A T →
    ∀ χ : FChar (Gamma1 M) d,
      ∏ t, χ.val (T t) = (galois hM d k g χ).val A *
        (galois hM d k g⁻¹ (diamondChar B χ)).val A ^ p
theorem uniform_hecke (k : Ω →+* ℂ) (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime]
    (hc : N.Coprime ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : GQ), Arithmetic p g →
      ∀ (r : ℕ), 0 < r → ∀ (m : ℕ), Correspondence k (N*ℓ^r) (ℓ^m) p g := by
  obtain ⟨s,hs⟩ := detectAt_all N ℓ hc
  filter_upwards [lifts k s] with p h _ g hg r hr m hM B hb J hl A T ht χ
  obtain ⟨V,hp,σ,hu,he,hf⟩ := h g hg
  exact ht.galois hl hb hM (hs V hu r hr m) hf k g he χ
end GLPrime.PlaceTheory
end
end
-- GalChar.Product
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New CongruenceSubgroup GLPrime.ModularField GLPrime.PlaceTheory
open scoped MatrixGroups
variable {M d p : ℕ} {k : Ω →+* ℂ} {g y : GQ}
variable [NeZero M] [NeZero d] {χ ψ θ : FChar (Gamma1 M) d}
omit [NeZero d] in
lemma product {σ : ℂ ≃+* ℂ} {f g f' g' : Gamma1 M →* ℂ}
    (h : Transport M d σ f f') (u : Transport M d σ g g') :
    Transport M d σ (f*g) (f'*g') := by
  obtain ⟨a,b,ha,hb,he,hf,hs⟩ := h
  obtain ⟨c,e,hc,hd,hj,hi,ht⟩ := u
  refine ⟨a*c,b*e,mul_ne_zero ha hc,mul_ne_zero hb hd,he.mul hj,hf.mul hi,?_⟩
  rw [mul_pow,mul_pow]
  exact hs.mul ht
lemma transport_mul (hM : 5 ≤ M) (k : Ω →+* ℂ) (g : GQ) (h : χ.val = ψ.val * θ.val) :
    (galois hM d k g χ).val = (galois hM d k g ψ).val * (galois hM d k g θ).val := by
  have hs := galois_spec hM k g (Absolute.lift_spec k g) χ
  rw [h] at hs
  exact hs.unique (by omega) (product (galois_spec hM k g (Absolute.lift_spec k g) ψ)
    (galois_spec hM k g (Absolute.lift_spec k g) θ))
lemma transport_one (hM : 5 ≤ M) (k : Ω →+* ℂ) (g : GQ) (h : χ.val = 1) :
    (galois hM d k g χ).val = 1 := by
  apply MonoidHom.ext
  intro A
  have ht := transport_mul (d:=d) (χ:=χ) (ψ:=χ) (θ:=χ) hM k g (by rw [h,mul_one])
  have hu := DFunLike.congr_fun ht A
  rw [MonoidHom.mul_apply] at hu
  have hn := isUnit_iff_ne_zero.mp (Group.isUnit A |>.map (galois hM d k g χ).val)
  apply mul_left_cancel₀ hn
  rw [MonoidHom.one_apply,mul_one]
  exact hu.symm
end GLPrime.GalChar
end
end
-- GalChar.Evaluate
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
abbrev V (M : ℕ) (S : Type) [CommRing S] := Additive (Gamma1 M) →+ S
def ev (v : V M S) (A : Gamma1 M) := v (ofMul A)
lemma ev_mul (v : V M S) (A B : Gamma1 M) : ev v (A*B) = ev v A + ev v B :=
  v.map_add _ _
lemma ev_add (v w : V M S) (A : Gamma1 M) : ev (v+w) A = ev v A + ev w A := rfl
lemma ev_smul (r : S) (v : V M S) (A : Gamma1 M) : ev (r • v) A = r * ev v A := rfl
lemma ev_ext {v w : V M S} (h : ∀ A, ev v A = ev w A) : v = w :=
  AddMonoidHom.ext (fun a => h a.toMul)
def test (hd : (d:S) = 0) (v : V M S) (ψ : AddChar S ℂ) : FChar (Gamma1 M) d :=
  ⟨{ toFun A := ψ (ev v A)
     map_one' := by change ψ (v 0) = 1;rw [map_zero,AddChar.map_zero_eq_one]
     map_mul' A B := by rw [ev_mul,AddChar.map_add_eq_mul] },
    by
      intro A
      change ψ (ev v A) ^ d = _
      rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,hd,zero_mul,AddChar.map_zero_eq_one]⟩
lemma test_apply (hd : (d:S) = 0) (v : V M S) (ψ : AddChar S ℂ) (A : Gamma1 M) :
    (test hd v ψ).val A = ψ (ev v A) := rfl
lemma test_add (hd : (d:S) = 0) (v : V M S) (ψ φ : AddChar S ℂ) :
    (test hd v (ψ+φ)).val = (test hd v ψ).val * (test hd v φ).val :=
  MonoidHom.ext (fun _ => rfl)
lemma test_add_v (hd : (d:S) = 0) (v w : V M S) (ψ : AddChar S ℂ) :
    (test hd (v+w) ψ).val = (test hd v ψ).val * (test hd w ψ).val :=
  MonoidHom.ext (fun _ => ψ.map_add_eq_mul _ _)
lemma dual_ext [Finite S] {x y : S} (h : ∀ ψ : AddChar S ℂ, ψ x = ψ y) : x = y :=
  AddChar.doubleDualEmb_injective (AddChar.ext _ _ h)
end GLPrime.GalChar
end
end
-- GalChar.Bidual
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
variable [NeZero M] [NeZero d] (hM : 5 ≤ M) (hd : (d:S) = 0) (k : Ω →+* ℂ)
def transformed (g : GQ) (v : V M S) (A : Gamma1 M) : AddChar (AddChar S ℂ) ℂ where
  toFun ψ := (galois hM d k g (test hd v ψ)).val A
  map_zero_eq_one' := DFunLike.congr_fun (transport_one (χ:=test hd v 0) hM k g
    (MonoidHom.ext fun _ => rfl)) A
  map_add_eq_mul' ψ φ := DFunLike.congr_fun (transport_mul hM k g (test_add hd v ψ φ)) A
variable [Finite S]
def transformedValue (g : GQ) (v : V M S) (A : Gamma1 M) : S :=
  AddChar.doubleDualEquiv.symm (transformed hM hd k g v A)
lemma value_test (g : GQ) (v : V M S) (A : Gamma1 M) (ψ : AddChar S ℂ) :
    ψ (transformedValue hM hd k g v A) = (galois hM d k g (test hd v ψ)).val A := by
  rw [← AddChar.doubleDualEmb_apply,transformedValue,
    AddChar.doubleDualEmb_doubleDualEquiv_symm_apply]
  rfl
def onValues (g : GQ) (v : V M S) : V M S where
  toFun a := transformedValue hM hd k g v a.toMul
  map_zero' := by
    apply dual_ext
    intro ψ
    rw [value_test,AddChar.map_zero_eq_one]
    exact map_one _
  map_add' a b := by
    apply dual_ext
    intro ψ
    rw [AddChar.map_add_eq_mul,value_test,value_test,value_test]
    exact map_mul _ _ _
lemma onValues_test (g : GQ) (v : V M S) (ψ : AddChar S ℂ) :
    test hd (onValues hM hd k g v) ψ = galois hM d k g (test hd v ψ) :=
  Subtype.ext (MonoidHom.ext (fun A => value_test hM hd k g v A ψ))
end GLPrime.GalChar
end
end
-- GalChar.Linear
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
variable [NeZero M] [NeZero d] (hM : 5 ≤ M) (hd : (d:S) = 0) (k : Ω →+* ℂ)
variable [Finite S]
omit [NeZero M] [NeZero d] in
lemma test_ext {v w : V M S} (h : ∀ ψ, test hd v ψ = test hd w ψ) : v = w := by
  apply ev_ext
  intro A
  apply dual_ext
  intro ψ
  exact DFunLike.congr_fun (congrArg Subtype.val (h ψ)) A
omit [NeZero M] [NeZero d] [Finite S] in
lemma test_scalar (r : S) (v : V M S) (ψ : AddChar S ℂ) :
    test hd (r • v) ψ = test hd v (ψ.mulShift r) := rfl
def linear (g : GQ) : Module.End S (V M S) where
  toFun := onValues hM hd k g
  map_add' v w := by
    apply test_ext hd
    intro ψ
    apply Subtype.ext
    rw [test_add_v,onValues_test,onValues_test,onValues_test]
    exact transport_mul hM k g (test_add_v hd v w ψ)
  map_smul' r v := by
    change onValues hM hd k g (r • v) = r • onValues hM hd k g v
    apply test_ext hd
    intro ψ
    rw [onValues_test,test_scalar,test_scalar,onValues_test]
lemma linear_test (g : GQ) (v : V M S) (ψ : AddChar S ℂ) :
    test hd (linear hM hd k g v) ψ = galois hM d k g (test hd v ψ) :=
  onValues_test hM hd k g v ψ
def action : GQ →* Module.End S (V M S) where
  toFun := linear hM hd k
  map_one' := by
    apply LinearMap.ext
    intro v
    apply test_ext hd
    intro ψ
    rw [linear_test,map_one]
    rfl
  map_mul' x y := by
    apply LinearMap.ext
    intro v
    change linear hM hd k (x*y) v = linear hM hd k x (linear hM hd k y v)
    apply test_ext hd
    intro ψ
    rw [linear_test,linear_test,linear_test,map_mul]
    rfl
lemma action_test (g : GQ) (v : V M S) (ψ : AddChar S ℂ) :
    test hd (action hM hd k g v) ψ = galois hM d k g (test hd v ψ) :=
  linear_test hM hd k g v ψ
theorem action_open : ∀ᶠ g in 𝓝 (1 : GQ), action hM hd k g = 1 := by
  filter_upwards [galois_open hM d k] with g h
  apply LinearMap.ext
  intro v
  apply test_ext hd
  intro ψ
  rw [action_test,h]
  rfl
end GLPrime.GalChar
end
end
-- GalChar.Hecke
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
variable [NeZero M] [NeZero d] (hM : 5 ≤ M) (hd : (d:S) = 0) (k : Ω →+* ℂ)
variable [Finite S]
def diamond (B : Gamma0 M) (v : V M S) : V M S where
  toFun a := ev v (diamondConj B a.toMul)
  map_zero' := by
    change ev v (diamondConj B 1) = _
    rw [map_one]
    exact map_zero v
  map_add' a b := by
    change ev v (diamondConj B (a.toMul*b.toMul)) = _
    rw [map_mul,ev_mul]
omit [Finite S] [NeZero M] [NeZero d] in
lemma test_diamond (B : Gamma0 M) (v : V M S) (ψ : AddChar S ℂ) :
    diamondChar B (test hd v ψ) = test hd (diamond B v) ψ :=
  Subtype.ext (MonoidHom.ext (fun _ => rfl))
omit [Finite S] in
lemma test_sum {ι : Type} (s : Finset ι) (f : ι → S) (ψ : AddChar S ℂ) :
    ψ (∑ t ∈ s, f t) = ∏ t ∈ s, ψ (f t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
variable [Fact p.Prime] {B : Gamma0 M} {J : ZMod p → ℤ}
  {A : Gamma1 M} {T : Option (ZMod p) → Gamma1 M}
theorem hecke (v : V M S) (h : Correspondence k M d p g)
    (hb : BaseAt p B) (hl : Lifts (mulLift M J)) (ht : Covers (mulLift M J) B A T) :
    ∑ t, ev v (T t) = ev (action hM hd k g v) A +
      (p:S) * ev (action hM hd k g⁻¹ (diamond B v)) A := by
  apply dual_ext
  intro ψ
  rw [test_sum,AddChar.map_add_eq_mul,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow,
    ← test_apply hd,← test_apply hd,action_test,action_test,← test_diamond]
  exact h hM B hb J hl A T ht (test hd v ψ)
end GLPrime.GalChar
end
end
-- GaloisTrace.Law
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
structure Law (t : G → R) (d : G →* R) : Prop where
  two : IsUnit (2:R)
  one : t 1 = 2
  central : ∀ g h, t (g*h) = t (h*g)
  product : ∀ g h, t g*t h = t (g*h) + d h * t (g*h⁻¹)
lemma Law.flip (l : Law t d) (x : G) : t x = d x*t x⁻¹ := by
  have h := l.product 1 x
  rw [l.one,one_mul,one_mul] at h
  linear_combination h
end GLPrime.CubicTrace
end
end
-- GaloisTrace.Character
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
variable {V : Type*} [AddCommGroup V] [Module R V]
  {ρ : G →* Module.End R V} {v : V}
def Faith (R : Type*) [CommRing R] {W : Type*} [AddCommGroup W] [Module R W] (u : W) :=
  Function.Injective fun a : R => a • u
def Relation (ρ : G →* Module.End R V) (d : G →* R) (v : V) (x : G) (a : R) :=
  ∀ y : G, ρ (y⁻¹*x*y) v + d x • ρ (y⁻¹*x⁻¹*y) v = a • v
lemma Relation.self (h : Relation ρ d v x a) :
    ρ x v + d x • ρ x⁻¹ v = a • v := by
  simpa only [inv_one,one_mul,mul_one] using h 1
lemma Relation.unique (hf : Faith R v) (h : Relation ρ d v x a)
    (h' : Relation ρ d v x b) : a = b := hf (h.self.symm.trans h'.self)
lemma Relation.orbit (h : Relation ρ d v x a) (y : G) :
    ρ x (ρ y v) + d x • ρ x⁻¹ (ρ y v) = a • ρ y v := by
  have ht := congrArg (ρ y) (h y)
  rw [map_add,map_smul,map_smul,← mul_apply_eq_comp,← mul_apply_eq_comp,
    ← map_mul,← map_mul,← mul_assoc y,mul_inv_cancel_left,← mul_assoc y,mul_inv_cancel_left,
    map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp] at ht
  exact ht
lemma Relation.product (hf : Faith R v) (h : ∀ x, Relation ρ d v x (t x)) (x y : G) :
    t x*t y = t (x*y) + d y * t (x*y⁻¹) := by
  apply hf
  change (t x*t y) • v = (t (x*y) + d y*t (x*y⁻¹)) • v
  rw [mul_comm (t x),mul_smul,← (h x).self,smul_add,smul_comm (t y) (d x),
    ← map_smul,← (h y).self,← (h y).orbit x⁻¹,add_smul,mul_smul,
    ← (h (x*y)).self,← (h (x*y⁻¹)).self]
  have hu : d y * d y⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  simp only [mul_inv_rev,inv_inv,map_mul,mul_apply_eq_comp,map_add,map_smul,smul_add,
    ← mul_smul,show d y*(d x*d y⁻¹) = d x by rw [mul_left_comm,hu,mul_one]]
  abel
lemma Relation.rotate (h : Relation ρ d v (x*y) a) :
    Relation ρ d v (y*x) a := by
  intro z
  have hh := h (x*z)
  rw [show (x*z)⁻¹ * (x*y) * (x*z) = z⁻¹ * (y*x) * z by group,
    show (x*z)⁻¹ * (x*y)⁻¹ * (x*z) = z⁻¹ * (y*x)⁻¹ * z by group,map_mul d] at hh
  rw [map_mul d,mul_comm (d y)]
  exact hh
lemma Relation.law (hf : Faith R v) (h₂ : IsUnit (2:R))
    (h : ∀ x, Relation ρ d v x (t x)) : Law t d where
  two := h₂
  one := (h 1).unique hf (by
    intro y
    simp only [inv_one,map_one,mul_one,inv_mul_cancel,one_apply_eq_self,one_smul,two_smul])
  central x y := (h (x*y)).rotate.unique hf (h (y*x))
  product := Relation.product hf h
end GLPrime.CubicTrace
end
end
-- GaloisTrace.Eigen
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
variable {V : Type*} [AddCommGroup V] [Module R V]
  {ρ : G →* Module.End R V} {v : V}
def Frobenius (ρ : G →* Module.End R V) (d : G →* R) (v : V) (x : G) (a : R) :=
  ∀ y : G, ρ (y⁻¹*x*y) v + d (y⁻¹*x*y) • ρ ((y⁻¹*x*y)⁻¹) v = a • v
lemma conjugation_det (d : G →* R) (x y : G) : d (y⁻¹*x*y) = d x := by
  rw [map_mul,map_mul,mul_comm (d y⁻¹),mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
lemma Frobenius.relation (h : Frobenius ρ d v x a) : Relation ρ d v x a := by
  intro y
  have hh := h y
  rw [conjugation_det,mul_inv_rev,mul_inv_rev,inv_inv] at hh
  simpa only [mul_assoc] using hh
end GLPrime.CubicTrace
end
end
-- GalChar.Scalar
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
variable [NeZero M] [NeZero d] (hM : 5 ≤ M) (hd : (d:S) = 0) (k : Ω →+* ℂ)
variable [Finite S]
variable [Fact p.Prime] {v : V M S} {a b : S}
def EigenAt (p : ℕ) [Fact p.Prime] (v : V M S) (a b : S) :=
  ∃ B : Gamma0 M, BaseAt p B ∧ diamond B v = b • v ∧
    ∃ J : ZMod p → ℤ, Lifts (mulLift M J) ∧ ∀ (A : Gamma1 M) (T : Option (ZMod p) → Gamma1 M),
      Covers (mulLift M J) B A T → ∑ t, ev v (T t) = a * ev v A
theorem EigenAt.equation (hx : EigenAt p v a b) (h : Correspondence k M d p g) :
    action hM hd k g v + ((p:S)*b) • action hM hd k g⁻¹ v = a • v := by
  obtain ⟨B,hb,he,J,hl,hs⟩ := hx
  apply ev_ext
  intro A
  obtain ⟨T,ht⟩ := covers_exists hl hb A
  have hh := hecke hM hd k v h hb hl ht
  rw [hs A T ht,he,map_smul,ev_smul,← mul_assoc] at hh
  rw [ev_add,ev_smul,ev_smul]
  exact hh.symm
theorem EigenAt.all_conjugates (hx : EigenAt p v a b) (δ : GQ →* S)
    (h : ∀ z, Arithmetic p z → Correspondence k M d p z) (hg : Arithmetic p g)
    (hδ : δ g = (p:S)*b) :
    CubicTrace.Frobenius (action hM hd k) δ v g a := by
  intro y
  rw [CubicTrace.conjugation_det,hδ]
  exact hx.equation hM hd k (h _ (by simpa only [inv_inv] using hg.conj y⁻¹))
end GLPrime.GalChar
end
end
-- GalChar.Nearby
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
def Quiet {U : Type} [Monoid U] (f : GQ →* U) := ∀ᶠ g in 𝓝 (1 : GQ), f g = 1
lemma Quiet.at_point {U : Type} [Monoid U] {f : GQ →* U} (h : Quiet f) (g : GQ) :
    ∀ᶠ y in 𝓝 g, f y = f g := by
  have ht : Tendsto (fun y => g⁻¹*y) (𝓝 g) (𝓝 1) := by
    simpa only [id_eq,inv_mul_cancel] using (tendsto_const_nhds (x:=g⁻¹)).mul (tendsto_id (x:=𝓝 g))
  filter_upwards [ht.eventually h] with y hy
  calc f y = f (g*(g⁻¹*y)) := by rw [mul_inv_cancel_left]
       _ = f g := by rw [map_mul,hy,mul_one]
lemma nearby_mem (h : IsOpen (H:Set GQ)) (g : GQ) :
    ∀ᶠ y in 𝓝 g, y ∈ H ↔ g ∈ H := by
  have ht : Tendsto (fun y => g⁻¹*y) (𝓝 g) (𝓝 1) := by
    simpa only [id_eq,inv_mul_cancel] using (tendsto_const_nhds (x:=g⁻¹)).mul (tendsto_id (x:=𝓝 g))
  filter_upwards [ht (h.mem_nhds H.one_mem)] with y hy
  have hh : g⁻¹*y ∈ H := hy
  exact ⟨fun e => (H.mul_mem_cancel_right e).mp hh |> H.inv_mem_iff.mp,
    fun e => by simpa using H.mul_mem e hh⟩
lemma frob_congr (h : Frobenius ρ δ v y a)
    (h₁ : ρ y = ρ g) (h₂ : ρ y⁻¹ = ρ g⁻¹) (h₃ : δ y = δ g) :
    Frobenius ρ δ v g a := by
  intro z
  have hh := h z
  rw [conjugation_det,mul_inv_rev,mul_inv_rev,inv_inv] at hh ⊢
  simp only [map_mul,h₁,h₂,h₃] at hh ⊢
  exact hh
theorem from_dense (h₁ : Quiet ρ) (h₂ : Quiet δ) (h₃ : IsOpen (H : Set GQ))
    (h : Dense {g | ∃ a, Frobenius ρ δ v g a ∧ (g ∉ H → a^2 = δ g)}) :
    ∀ g : GQ, ∃ a, Frobenius ρ δ v g a ∧ (g ∉ H → a^2 = δ g) := by
  intro g
  have hi := (continuous_inv.tendsto g).eventually (h₁.at_point g⁻¹)
  obtain ⟨y,⟨a,ha,he⟩,hu,hv,hd,hm⟩ := ((mem_closure_iff_frequently.mp (h g)).and_eventually
    ((h₁.at_point g).and (hi.and ((h₂.at_point g).and (nearby_mem h₃ g))))).exists
  exact ⟨a,frob_congr ha hu hv hd,fun hg => (he (mt hm.mp hg)).trans hd⟩
end GLPrime.GalChar
end
end
-- GalChar.Reduce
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
def Packet (M : ℕ) (c : GQ) (N : ℕ) (a b : ℕ → S) :=
  ∃ (v : V M S) (δ : GQ →* S), Faith S v ∧ Quiet δ ∧ δ c = -1 ∧
    ∀ p : ℕ, N ≤ p → ∀ [Fact p.Prime], (∃ t, EigenAt p v (a p) t ∧ b p = (p:S)*t) ∧
      ∀ g, Arithmetic p g → δ g = b p
variable [NeZero M] [NeZero d] [Finite S] [IsLocalRing S]
  {a b : ℕ → S}
end GLPrime.GalChar
end
end
-- QuarticField.Arch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]
lemma conjugates (hc : IsComplexConj c) (hg : IsComplexConj g) : ∃ z : GQ, z*c*z⁻¹ = g := by
  obtain ⟨i,hi⟩ : ∃ i : Ω →+* ℂ, ∀ x : Ω, i (c • x) = star (i x) := hc
  obtain ⟨j,hj⟩ : ∃ j : Ω →+* ℂ, ∀ x : Ω, j (g • x) = star (j x) := hg
  obtain ⟨z,hz⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq GQ (K:=ℚ) j i (RingHom.ext_rat _ _)
  refine ⟨z,?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  ext x
  apply j.injective
  change j ((z*c) • x) = j ((g*z) • x)
  rw [mul_smul,mul_smul,hz,hj,hz,hi]
def Fixes (K : Type) [Field K] [Algebra K Ω] (J : Subgroup GQ) :=
  ∀ g, g ∈ J ↔ ∀ x : K, g • algebraMap K Ω x = algebraMap K Ω x
abbrev fixed (J : Subgroup GQ) := fixedFieldOf (K:=ℚ) (Ω:=Ω) J
variable [Fact (IsOpen (J : Set GQ))]
lemma fixed_subgroup (J : Subgroup GQ) [Fact (IsOpen (J : Set GQ))] : Fixes (fixed J) J := by
  intro g
  have he := (eq_fixingSubgroup_of_isProGalois (K:=ℚ) (L:=fixed J) (Ω:=Ω) (V:=J)).1
  conv => lhs; rw [he]
  simp only [mem_fixingSubgroup_iff,Set.forall_mem_range]
end GLPrime.QuarticField
end
end
-- QuarticField.Difference
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]
variable {A : ClosurePlace} {v : FinPlace K} {x : Ω}
open IsLocalRing
lemma residue_char [Fact p.Prime] (hp : A.valuation (p:Ω) < 1) :
    CharP (ResidueField A) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),← map_natCast (residue A),
    residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
  simpa using hp
lemma integer_small [Fact p.Prime] (hp : A.valuation (p:Ω) < 1) {b : ℤ}
    (hb : A.valuation (b:Ω) < 1) : p ∣ b.natAbs := by
  have := residue_char hp
  have he : residue A (b:A) = 0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    simpa using hb
  rw [map_intCast,CharP.intCast_eq_zero_iff _ p] at he
  exact Int.natCast_dvd_natCast.mp ((Int.dvd_natAbs).mpr he)
lemma separate (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (A : ClosurePlace),
      A.valuation (p:Ω) < 1 → ¬ A.valuation x < 1 := by
  have : Algebra.IsAlgebraic ℤ Ω := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic ℚ Ω)
  obtain ⟨b,hb,hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R:=ℤ) x⁻¹).exists_integral_multiple
  filter_upwards [eventually_gt_atTop b.natAbs] with p h _ A hp hs
  have hm : b • x⁻¹ ∈ A := Subring.isIntegrallyClosedIn_iff.mp inferInstance hy.tower_top
  have he : A.valuation (b:Ω) < 1 := by
    have hh := (A.valuation_le_one_iff _).mpr hm
    calc
      A.valuation (b:Ω) = A.valuation (b • x⁻¹) * A.valuation x := by
        rw [← map_mul,zsmul_eq_mul,mul_assoc,inv_mul_cancel₀ hx,mul_one]
      _ ≤ A.valuation x := mul_le_of_le_one_left' hh
      _ < 1 := hs
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hb) h (integer_small hp he)
end GLPrime.QuarticField
end
end
-- QuarticField.Distinct
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]
variable {A : ClosurePlace} {v : FinPlace K} {x : Ω}
open IsLocalRing
def agrees (K : Type) [Field K] [Algebra K Ω] (A : ClosurePlace) (g : GQ) :=
  ∀ x : 𝓞 K, A.valuation (g • (algebraMap K Ω x) - algebraMap K Ω x) < 1
lemma Fixes.ints (h : Fixes K J) :
    g ∈ J ↔ ∀ x : 𝓞 K, g • (algebraMap K Ω x) = algebraMap K Ω x := by
  refine ⟨fun hg x => (h g).mp hg x,(h g).mpr ∘ ?_⟩
  intro hg
  have he : g.toRingEquiv.toRingHom.comp (algebraMap K Ω) = algebraMap K Ω :=
    IsFractionRing.ringHom_ext (A:=𝓞 K) hg
  exact fun x => DFunLike.congr_fun he x
lemma Fixes.match_coset (h : Fixes K J) (g y : GQ)
    (he : (g : GQ ⧸ J) = y) (x : 𝓞 K) :
    g • (algebraMap K Ω x) = y • (algebraMap K Ω x) := by
  have hj := QuotientGroup.eq.mp he
  have hh := h.ints.mp hj x
  rw [mul_smul,inv_smul_eq_iff] at hh
  exact hh.symm
lemma Fixes.discriminate (h : Fixes K J) (u : GQ ⧸ J) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (A : ClosurePlace), A.valuation (p:Ω) < 1 →
      ∀ g : GQ, (g : GQ ⧸ J) = u → agrees K A g → g ∈ J := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective u
  by_cases hg : g ∈ J
  · refine Eventually.of_forall fun p _ _ _ y he _ => ?_
    exact h.ints.mpr fun x => (h.match_coset y g he x).trans (h.ints.mp hg x)
  obtain ⟨x,hx⟩ := not_forall.mp (mt h.ints.mpr hg)
  filter_upwards [separate (sub_ne_zero.mpr hx)] with p hp _ A hA y he hy
  have hi := hy x
  rw [h.match_coset y g he x] at hi
  exact (hp A hA hi).elim
lemma Fixes.uniform (h : Fixes K J) [J.FiniteIndex] :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (A : ClosurePlace), A.valuation (p:Ω) < 1 →
      ∀ g : GQ, agrees K A g → g ∈ J := by
  filter_upwards [eventually_all.mpr h.discriminate] with p hp _ A hA g hg
  exact hp g A hA g rfl hg
end GLPrime.QuarticField
end
end
-- QuarticField.Residue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]
variable {A : ClosurePlace} {v : FinPlace K} {x : Ω}
open IsLocalRing
variable [Fact p.Prime]
lemma residue_degree (hv : (p:𝓞 K) ∈ v.asIdeal) (hA : IsPlaceOver A v)
    (hg : IsFrob A p g) (n : ℕ) :
    v.asIdeal.inertiaDeg ℤ ∣ n ↔ agrees K A (g^n) := by
  rw [v.inertiaDeg_dvd_iff_forall_pow_eq hv n,agrees]
  apply forall_congr'
  intro x
  rw [← sub_eq_zero,← map_pow,← map_sub,Ideal.Quotient.eq_zero_iff_mem,← hA]
  have ht := (hg.pow n).valuation_sub_pow_lt_one ((A.valuation_le_one_iff _).mpr
    (Cohomology.algebraMap_ringOfIntegers_mem A x))
  simp only [map_sub,map_pow]
  constructor
  · intro he
    simpa only [sub_add_sub_cancel] using A.valuation.map_add_lt ht he
  intro he
  simpa only [sub_sub_sub_cancel_left] using A.valuation.map_sub_lt he ht
end GLPrime.QuarticField
end
end
-- QuarticField.Detect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]
variable {A : ClosurePlace} {v : FinPlace K} {x : Ω}
open IsLocalRing
def Detect (K : Type) [Field K] [Algebra K Ω] (J : Subgroup GQ) (p : ℕ) :=
  ∀ v : FinPlace K, (p:𝓞 K) ∈ v.asIdeal → ∀ A : ClosurePlace, IsPlaceOver A v →
    ∀ g : GQ, IsFrob A p g → ∀ n : ℕ, v.asIdeal.inertiaDeg ℤ ∣ n ↔ g^n ∈ J
lemma Fixes.detect (h : Fixes K J) [J.FiniteIndex] :
    ∀ᶠ p : ℕ in atTop, p.Prime → Detect K J p := by
  filter_upwards [h.uniform] with p hp h' v hv A hA g hg n
  have : Fact p.Prime := ⟨h'⟩
  rw [residue_degree hv hA hg]
  refine ⟨hp A (hA.valuation_natCast_lt_one_iff.mpr hv) _,fun hn x => ?_⟩
  rw [(h _).mp hn,sub_self,map_zero]
  exact zero_lt_one
end GLPrime.QuarticField
end
end
-- QuarticField.Points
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
structure Point (K : Type) [Field K] (p : ℕ) where
  v : FinPlace K
  belongs : (p:𝓞 K) ∈ v.asIdeal
def baseIdeal (p : ℕ) : Ideal ℤ := Ideal.span {(p:ℤ)}
instance : (baseIdeal p).IsPrime := by
  apply (Ideal.span_singleton_prime (by exact_mod_cast NeZero.ne p : (p:ℤ) ≠ 0)).mpr
  exact Nat.prime_iff_prime_int.mp Fact.out
instance : (baseIdeal p).IsMaximal := by
  exact Int.ideal_span_isMaximal_of_prime p
omit [NumberField K] in
lemma above {P : Ideal (𝓞 K)} [h : P.IsPrime] :
    P.LiesOver (baseIdeal p) ↔ (p : 𝓞 K) ∈ P := by
  rw [baseIdeal,Ideal.liesOver_span_iff h.ne_top (Nat.prime_iff_prime_int.mp Fact.out)]
  simp
namespace Point
def equiv (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Point K p ≃ (baseIdeal p).primesOver (𝓞 K) where
  toFun u := ⟨u.v.asIdeal,u.v.isPrime,above.mpr u.belongs⟩
  invFun P := ⟨⟨P.val,P.property.1,fun hb => by
    have h := above.mp P.property.2
    rw [hb,Ideal.mem_bot] at h
    exact (by exact_mod_cast NeZero.ne p : (p : 𝓞 K) ≠ 0) h⟩,above.mp P.property.2⟩
  left_inv x := rfl
  right_inv x := rfl
instance : Fintype (Point K p) := Fintype.ofEquiv _ (equiv K p).symm
def degree (u : Point K p) := u.v.asIdeal.inertiaDeg ℤ
omit [Fact p.Prime] in
lemma pos (u : Point K p) : 0 < u.degree := Ideal.inertiaDeg_pos _ _
lemma norm (u : Point K p) : u.v.q = p ^ u.degree :=
  u.v.q_eq_pow_inertiaDeg u.belongs
end Point
end GLPrime.QuarticField
end
end
