import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalBook099QuotientData
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.AngularGraphConstruction
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.AngularGraphStart
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include RangeWords, RangeTests.
The imports, selections and namespaces are specialized to the discriminant. -/
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7 CurveBSD.BSD.P7.Graph

namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

section
/-! Primitive traces in an arbitrary symmetric degree. The loss is bounded
by the valuation of the dimension. -/
noncomputable section
open NumberField Finset
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B m : ℕ} {ρ : GQ →* M₂ ℚ_[p]}

lemma char_bound (hr : rich ρ B) (m : ℕ) (g : GQ) :
    ‖character ρ m g‖ ≤ 1 := by
  rw [character,← Harmonic.trace,Matrix.trace]
  exact ultrametric_sum zero_le_one (fun i _ => act_integral (hr.2.2 g) i i)

end GLPrime.Swell
end
end

-- Swell.Levels
section
/-! Totally complex finite levels, adapted from OpenAI math 0364b3e06d,
BSDSpec.Trace.Template.Colors. -/
noncomputable section
open CurveBSD
open Filter Topology NumberField
open Function Set
namespace GLPrime.Swell.Extension
open BSD BSD.P7 BSD.P2

private lemma totally (L : FiniteGaloisIntermediateField ℚ Qbar)
    (h : qbarConj ∉ L.toIntermediateField.fixingSubgroup) :
    IsTotallyComplex L := by
  let : IsGalois ℚ L := L.isGalois
  let : NumberField L := NumberField.of_module_finite ℚ L
  constructor
  intro w
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hw
  let i := (Complex.ofRealHom.comp (InfinitePlace.embedding_of_isReal hw)).toRatAlgHom
  let j := qbarComplex.comp L.val
  obtain ⟨σ,e⟩ := normal_embedding_trans i j
  apply h
  refine (IntermediateField.mem_fixingSubgroup_iff ..).mpr fun x hx => qbarComplex.injective ?_
  refine (qbarComplex_qbarConj x).trans ?_
  change (starRingEnd ℂ) (j ⟨x,hx⟩) = j ⟨x,hx⟩
  specialize e ⟨x,hx⟩
  refine (congrArg (starRingEnd ℂ) e.symm).trans (Eq.trans ?_ e)
  exact Complex.conj_ofReal _

private lemma label_level {X : Type} (f : GQ → X) (hf : IsLocallyConstant f)
    (hm : ∀ {g g' h h'}, f g = f g' → f h = f h' → f (g*h) = f (g'*h'))
    (he : f qbarConj ≠ f 1) :
    ∃ F : Level, ∀ g h, F.res g = F.res h ↔ f g = f h := by
  let c : Con GQ := ⟨Setoid.ker f, @hm⟩
  obtain ⟨L,hker⟩ := GalAbs.exists_quotient_ker_eq c.subgroup (hf {f 1})
  rw [GalAbs.quotient_ker_val] at hker
  let F : Level := ⟨L, totally L (by rw [hker]; exact he)⟩
  have k : F.res.ker = c.subgroup := F.ker_res.trans hker
  refine ⟨F,fun g h => ?_⟩
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, k]
  change f (g * h⁻¹) = f 1 ↔ _
  constructor
  · intro eq
    simpa using hm eq (rfl : f h = _)
  · intro eq
    simpa using hm eq (rfl : f h⁻¹ = _)


open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic GLPrime.GalChar
open New

variable {p : ℕ} [hp : Fact p.Prime] {B n : ℕ} {ρ : GQ →* M₂ ℚ_[p]}

lemma distinct (hr : rich ρ B) (q : ℕ) [NeZero q] (ho : 2 < p) (hn : 0 < n) :
    label hr q n qbarConj ≠ label hr q n 1 := by
  intro he
  have hc : IsComplexConj (Γ:=PlaceTheory.GQ) qbarConj :=
    ⟨qbarComplex.toRingHom, fun x => qbarComplex_qbarConj x⟩
  have t := (agree_iff _ _ _).mp he |>.2.1
  have h := Eich.cycl_conj (p^n) hc
  rw [t,map_one,Units.val_one] at h
  have hz : (2 : ZMod (p ^ n)) = 0 := by
    rw [one_add_one_eq_two.symm]
    exact eq_neg_iff_add_eq_zero.mp h
  have hd : (p ^ n) ∣ (2 : ℕ) := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using hz
  exact (lt_of_lt_of_le ho (Nat.le_self_pow hn.ne' _)).not_ge (Nat.le_of_dvd (by decide) hd)

structure Cut (hr : rich ρ B) (q n : ℕ) [NeZero q] where
  F : Level
  eq : ∀ g h, F.res g = F.res h ↔ label hr q n g = label hr q n h

lemma finite_level (hr : rich ρ B) (q : ℕ) [NeZero q] (ho : 2 < p) (hn : 0 < n) :
    Nonempty (Cut hr q n) := by
  have hc : IsLocallyConstant (label hr q n) := by
    intro s
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [(label_quiet hr q n).at_point x] with y hy
    exact show label hr q n y ∈ s from hy.symm ▸ (show label hr q n x ∈ s from hx)
  have hm : ∀ {g g' h h' : PlaceTheory.GQ}, label hr q n g = label hr q n g' →
      label hr q n h = label hr q n h' → label hr q n (g*h) = label hr q n (g'*h') := by
    intro g g' h h' he hh
    rw [map_mul,map_mul,he,hh]
  obtain ⟨F,hF⟩ := label_level _ hc (@hm)
    (distinct hr q ho hn)
  exact ⟨F,hF⟩

end GLPrime.Swell.Extension
end
end

-- Swell.Shades
section
/-! Color fibers at low precision, using the counting argument in OpenAI math 0364b3e06d. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable [Places E]

open Extension
variable {hr : rich ρ B} {g h : GQ} {j : ℕ}

lemma truncated {x y : ℤ_[p]} (h : ‖(x:ℚ_[p])-y‖ ≤ ‖(p : ℚ_[p])‖^n) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow,PadicInt.norm_def,PadicInt.coe_sub,
    ← Padic.norm_p_pow, norm_pow]
  exact h

lemma smaller (hn : j ≤ n) (he : label hr q n g = label hr q n h) :
    label hr q j g = label hr q j h := by
  have eq := (label_agree he).1.lower hn
  rw [agree_iff]
  refine ⟨?_,?_,(label_agree he).2⟩
  · exact Matrix.ext fun i l =>
      truncated (x:=whole hr g i l) (y:=whole hr h i l) (eq.mat i l)
  · unfold Eich.cycl
    rw [cyclotomicCharMod_prime_pow_eq]
    exact Units.ext (truncated (x:=(cyclotomicChar Ω p g).val)
      (y:=(cyclotomicChar Ω p h).val) eq.power)

namespace Extension.Cut
variable (D : Cut hr q n)

def lift (g : D.F.G) : GQ := (D.F.surjective_res g).choose

def res : GQ →* D.F.G := D.F.res

lemma lift_res (x : D.F.G) : D.res (D.lift x) = x :=
  (D.F.surjective_res x).choose_spec

lemma same (g h : GQ) :
    D.res g = D.res h ↔ label hr q n g = label hr q n h := D.eq g h

lemma size : Nat.card D.F.G ≤ p^(5*n)*q := by
  let f := label hr q n ∘ D.lift
  have hi : Function.Injective f := by
    intro x y he
    simpa only [D.lift_res] using (D.same (D.lift x) (D.lift y)).mpr he
  exact (Nat.card_le_card_of_injective f hi).trans (label_card hr q n)

private lemma fiber {X Y : Type} [Finite X] [Nonempty X] [Finite Y]
    (f : X → Y) :
    ∃ a, Nat.card X ≤ Nat.card Y * Nat.card {x // f x = f a} := by
  let := Fintype.ofFinite Y
  obtain ⟨a,ha⟩ := Finite.exists_max (fun a => Nat.card {x // f x = f a})
  refine ⟨a,?_⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Y, Nat.card {x // f x = f a} := Finset.sum_le_sum (fun y _ => by
      cases isEmpty_or_nonempty {x // f x = y} with
      | inl _ => simp
      | inr h => obtain ⟨x,rfl⟩ := h.some; exact ha x)
    _ = _ := by simp [Nat.card_eq_fintype_card]

lemma shades (hj : j ≤ n) {c : ℝ} (hc : (p : ℝ)^(5*j)*q ≤ c)
    {I : Type} (f : I → GQ) :
    ∃ s : Colors D.F I c,
      ∀ i x, label hr q j (D.lift (s.color i x)) = label hr q j (f i) := by
  obtain ⟨b,hb⟩ := fiber (label hr q j ∘ D.lift)
  refine ⟨{
    idx := {u // label hr q j (D.lift u) = label hr q j (D.lift b)}
    fintype := Fintype.ofFinite _
    color := fun i u => D.res (f i) * b⁻¹ * u.1
    inj := fun _ _ _ e => Subtype.ext (mul_left_cancel e)
    dense := ?_
  }, ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
    exact_mod_cast hb.trans (Nat.mul_le_mul_right _ (label_card hr q j))
  · rintro i ⟨x,hx⟩
    trans label hr q j (f i * (D.lift b)⁻¹ * D.lift x)
    · apply smaller hj
      rw [← D.same,D.lift_res,map_mul,map_mul,map_inv,D.lift_res,D.lift_res]
    · change label hr q j (D.lift x) = label hr q j (D.lift b) at hx
      rw [map_mul,map_mul,map_inv,hx,inv_mul_cancel_right]

end Extension.Cut

end GLPrime.Swell
end
end

-- Swell.Arithmetic
section
/-! Matching a prolongation given by an absolute value with its valuation ring. -/
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Published
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.Fiber
open CurveBSD.BSDSpec
open Trace Abelian NumberField

variable {p q n m k N : ℕ} {s : ℂ} {v : FinitePrime ℚ}
  {w : Prolong v} {F : Trace.Frame ℚ} {g : GQ}

open scoped NNReal

def valuation (w : Prolong v) : Valuation Ω ℝ≥0 where
  toFun x := ⟨w.abs x,w.abs.nonneg x⟩
  map_zero' := by ext;exact w.abs.map_zero
  map_one' := by ext;exact w.abs.map_one
  map_mul' x y := by ext;exact w.abs.map_mul x y
  map_add_le_max' x y := by
    rcases le_max_iff.mp (w.nonarch x y) with h|h
    · exact le_max_of_le_left (NNReal.coe_le_coe.mp h)
    · exact le_max_of_le_right (NNReal.coe_le_coe.mp h)

def location (w : Prolong v) : ClosurePlace := (valuation w).valuationSubring

lemma member_iff (x : Ω) : x ∈ location w ↔ w.abs x ≤ 1 := by
  rw [location,Valuation.mem_valuationSubring_iff,← NNReal.coe_le_coe]
  rfl

lemma weak_iff (x : Ω) : (location w).valuation x ≤ 1 ↔ w.abs x ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, member_iff]

lemma strict_iff (x : Ω) : (location w).valuation x < 1 ↔ w.abs x < 1 := by
  rw [location, ← (valuation w).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one,
    ← NNReal.coe_lt_coe]
  rfl

lemma decomposition (h : w.Decomposition g) : g ∈ decompGroup GQ (location w) := by
  rw [mem_decompGroup_iff]
  intro x
  rw [member_iff,member_iff]
  exact iff_of_eq (congrArg (· ≤ 1) (h x))

lemma inertia (h : w.Inertia g) : g ∈ inertiaGroup GQ (location w) := by
  rw [mem_inertiaGroup_iff]
  refine ⟨decomposition h.1,fun x hx => (strict_iff _).mpr ?_⟩
  rw [pow_one]
  exact h.2 x ((weak_iff _).mp hx)

lemma isFrob (h : w.Arithmetic g) : IsFrob (location w) (Abelian.q v) g :=
  ⟨decomposition h.1,fun x hx => (strict_iff _).mpr (h.2 x ((weak_iff _).mp hx))⟩

lemma normalized (p : Nat.Primes) (hp : p.val ∣ Abelian.q v) (w : Prolong v) :
    (location w).valuation p.val < 1 := by
  rw [strict_iff]
  change w.abs p.val < 1
  rw [w.normalization p hp]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)

lemma index (p : Nat.Primes) (hp : p.val ∣ Abelian.q v) (w : Prolong v) :
    v = New.ratPlace p.prop := by
  by_contra h
  have hv := New.valuation_eq_one_of_ne_ratPlace p.prop h
  have hu := (w.above (p.val:ℚ)⁻¹).mpr (by rw [map_inv₀,hv,inv_one])
  rw [map_inv₀,map_natCast,map_inv₀,w.normalization p hp,inv_inv] at hu
  exact (show 1 < (p.val:ℝ) by exact_mod_cast p.prop.one_lt).not_ge hu

end GLPrime.Published
end

/-! Every rational frame has one place for every prime and the prescribed Frobenius. -/
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Published
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.Fiber
open CurveBSD.BSDSpec
open Trace Abelian NumberField

variable {p q n m k N : ℕ} {s : ℂ} {v : FinitePrime ℚ}
  {w : Prolong v} {F : Trace.Frame ℚ} {g : GQ}

lemma index_rat (F : Trace.Frame ℚ) (v : F.V) :
    F.index v = New.ratPlace (F.p v).prop :=
  index _ (by rw [← F.q_eq];exact F.p_dvd _) (F.prolong v)

lemma norm_rat (F : Trace.Frame ℚ) (v : F.V) : F.q v = (F.p v).val := by
  rw [F.q_eq,index_rat]
  exact New.q_ratPlace _

lemma prime_bij (F : Trace.Frame ℚ) : Function.Bijective F.p := by
  constructor
  · intro v v' hv
    apply F.index.injective
    rw [index_rat,index_rat F v']
    simpa using congrArg (fun p : Nat.Primes => New.ratPlace p.prop) hv
  intro p
  let v := F.index.symm (New.ratPlace p.prop)
  refine ⟨v,Subtype.ext ?_⟩
  rw [← norm_rat,F.q_eq]
  unfold v
  rw [Equiv.apply_symm_apply]
  exact New.q_ratPlace _

def primeEquiv (F : Trace.Frame ℚ) : F.V ≃ Nat.Primes :=
  Equiv.ofBijective F.p (prime_bij F)

lemma val_small (F : Trace.Frame ℚ) (v : F.V) :
    (location (F.prolong v)).valuation (F.p v).val < 1 :=
  normalized _ (by rw [← F.q_eq];exact F.p_dvd _) _

lemma arithmetic (F : Trace.Frame ℚ) (v : F.V) :
    PlaceTheory.Arithmetic (F.p v).val (F.frob v) := by
  refine ⟨_,val_small F v,?_⟩
  have h := isFrob (F.arithmetic v)
  rwa [← F.q_eq,norm_rat] at h

lemma unram (F : Trace.Frame ℚ) (v : F.V) (h : g ∈ F.inertia v) :
    g ∈ inertiaGroup GQ (location (F.prolong v)) :=
  inertia ((F.mem_inertia v g).mp h)

end GLPrime.Published
end

noncomputable section
open CurveBSD
open BSDSpec.Trace BSD
open GLPrime.PlaceTheory New
namespace GLPrime.Swell

def frob (r : Nat.Primes) : GQ := (BSD.ratPlace r).arithFrob

lemma arithmetic (r : Nat.Primes) : Arithmetic r.val (frob r) :=
  Published.arithmetic (standard ℚ) (BSD.ratPlace r)

lemma local_inertia (r : Nat.Primes) (g : GQ) (h : g ∈ (BSD.ratPlace r).inertia) :
    ∃ A : ClosurePlace, A.valuation (r.val:Ω) < 1 ∧ g ∈ inertiaGroup GQ A :=
  ⟨_,Published.val_small (standard ℚ) (BSD.ratPlace r),
    Published.unram (standard ℚ) (BSD.ratPlace r) h⟩

end GLPrime.Swell
end
end

-- Swell.Lift
section
/-! Cyclotomic characters and arithmetic classes on the finite level. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}

open Extension
namespace Extension.Cut
variable {hr : rich ρ B} (D : Cut hr q n)


lemma solve_conj (r : Nat.Primes) {x y : D.F.G}
    (h : IsConj (D.res (frob r)) (x⁻¹*y)) :
    ∃ g : GQ, Arithmetic r.val g ∧
      label hr q n ((D.lift x)⁻¹ * D.lift y) = label hr q n g := by
  obtain ⟨z,hz⟩ := isConj_iff.mp h
  refine ⟨_,(arithmetic r).conj (D.lift z),?_⟩
  rw [← D.same,map_mul,map_inv,D.lift_res,D.lift_res,map_mul,map_mul,map_inv,D.lift_res,hz]

lemma compatible {r : Nat.Primes} {x y : D.F.G}
    (hc : r.val.Coprime q) (he : Eich.cycl q (D.lift x) = 1)
    (h : IsConj (D.res (frob r)) (x⁻¹*y)) :
    (Eich.cycl q (D.lift y)).val.val = r.val % q := by
  haveI : Fact r.val.Prime := ⟨r.prop⟩
  obtain ⟨g,hg,hl⟩ := D.solve_conj r h
  have hh := (label_agree hl).2
  rw [map_mul,map_inv,he,inv_one,one_mul] at hh
  rw [hh,Eich.cycl_frob hg hc,ZMod.val_natCast]

end Extension.Cut

end GLPrime.Swell
end
end

-- Swell.Origin
section
/-! A representation and one coefficient field independent of the degree and the progression. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}

variable [Places E]
open GLPrime.Local Graph Real
variable {ι : E →+* ℂ} {f : ℕ → ℂ} {w P : ℕ}

def degree (w m : ℕ) := ((w-1 : ℕ):ℝ)/2 * m

lemma degree_nn (w m : ℕ) : 0 ≤ degree w m := by unfold degree; positivity

lemma degree_eq (w m : ℕ) (r : Nat.Primes) :
    (size r)^degree w m = root w r.val ^ m := by
  rw [degree,Real.rpow_mul (size_pos r).le,Real.rpow_natCast,div_eq_mul_inv,
    Real.rpow_mul (size_pos r).le,Real.rpow_natCast,← one_div,← Real.sqrt_eq_rpow]
  rfl

structure Origin (ρ : GQ →* M₂ ℚ_[p]) (e : E →+* ℚ_[p]) (ι : E →+* ℂ)
    (f : ℕ → ℂ) (w B P : ℕ) : Prop where
  hr : rich ρ B
  odd : 2 < p
  good : p < P
  data : ∀ r : Nat.Primes, P ≤ r.val → ∀ m : ℕ, ∃ u : 𝓞 E,
    ι u = f (r.val^m) ∧
    (∀ g, Arithmetic r.val g → character ρ m g = e u) ∧
    (∀ j : E →+* ℂ, ‖j u‖ ≤ (m+1:ℝ)*size r ^ degree w m)
  unram : ∀ r : Nat.Primes, P ≤ r.val → ∀ g : GQ, g ∈ (CurveBSD.BSD.ratPlace r).inertia → ρ g = 1

section
local instance {k : ℕ} {a : ℕ → ℂ} (M : Model k a) : Fact M.ℓ.Prime := M.prime

lemma fromModel (A : Model w f) :
    Origin A.T.ρ A.T.localMap A.T.arch f w A.B A.P := by
  refine ⟨A.openImage,A.odd,A.good,?_,?_⟩
  · intro r hr m
    have : Fact r.val.Prime := ⟨r.prop⟩
    obtain ⟨u,hu,hf,hc,hj⟩ := (A.primes r.val hr).2 m
    refine ⟨⟨u,hu⟩,hf,hc,fun j => ?_⟩
    rw [degree_eq]
    exact hj j
  · intro r hr g hg
    have : Fact r.val.Prime := ⟨r.prop⟩
    obtain ⟨V,hV,h⟩ := local_inertia r g hg
    exact (A.primes r.val hr).1 V hV g h

end

def omitted (P q : ℕ) := primes (↑P + ↑q)

lemma outside {r : Nat.Primes} (h : r ∉ omitted P q) :
    P ≤ r.val ∧ r.val.Coprime q := by
  rw [omitted,mem_primes,not_le] at h
  have h' : P+q < r.val := by exact_mod_cast h
  exact ⟨by omega,r.prop.coprime_iff_not_dvd.mpr
    (fun hd => (show q < r.val by omega).not_ge (Nat.le_of_dvd (NeZero.pos q) hd))⟩

lemma omit_cost (P q : ℕ) :
    (∑ r ∈ omitted P q, Real.log (size r)) ≤ (↑P + ↑q : ℝ)^2 := by
  unfold omitted
  calc
    _ ≤ ∑ _r ∈ primes (↑P + ↑q), ((P:ℝ)+q) := Finset.sum_le_sum (fun r hr =>
      (Real.log_le_self (size_pos r).le).trans (mem_primes.mp hr))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (card_primes (by positivity)) (by positivity)

namespace Origin
variable (A : Origin ρ e ι f w B P)

include A in
lemma unram_label {q : ℕ} [NeZero q] {r : Nat.Primes} (h : r ∉ omitted P q)
    {g : GQ} (hg : g ∈ (CurveBSD.BSD.ratPlace r).inertia) (n : ℕ) :
    label A.hr q n g = 1 := by
  have : Fact r.val.Prime := ⟨r.prop⟩
  obtain ⟨V,hV,H⟩ := local_inertia r g hg
  obtain ⟨h₁,h₂⟩ := outside h
  exact unramified _ hV (A.good.trans_le h₁).ne' h₂ H (A.unram _ h₁ _ hg) n

end Origin

end GLPrime.Swell
end
end

-- Swell.Discriminant
section
/-! The ramification budget and the exact number of digits used by the extension. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}

variable [Places E]
open Graph Real Extension
variable {ι : E →+* ℂ} {f : ℕ → ℂ} {w P d M b : ℕ}
variable (A : Origin ρ e ι f w B P)

variable (D : Cut A.hr q n)

lemma cut_unram (r : Nat.Primes) (hr : r ∉ omitted P q) : D.F.Unram r := by
  intro g hg
  exact ((D.same g 1).mpr ((A.unram_label hr hg n).trans
    (map_one (label A.hr q n)).symm)).trans (map_one D.res)

lemma disc_bound :
    D.F.logRootDisc ≤ ((P:ℝ)+q)^2 + (5*(n:ℝ)*Real.log p + Real.log q) := by
  have hd : Module.finrank ℚ D.F ≤ p^(5*n)*q := by
    simpa only [P2.Level.G,IsGalois.card_aut_eq_finrank] using D.size
  refine (D.F.logRootDisc_le _ (cut_unram A D)).trans (add_le_add (omit_cost P q) ?_)
  refine (log_le_log (Nat.cast_pos.mpr Module.finrank_pos) (Nat.cast_le.mpr hd)).trans_eq ?_
  have hp' := hp.out.pos
  have hq := NeZero.pos q
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
  norm_num

end GLPrime.Swell
end
end

end DeltaShadowAngles
