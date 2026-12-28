import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalPrimePowers
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalSamplingDecoder
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalForcedObstruction
-- SPDX-License-Identifier: Apache-2.0

open Ogp01AnglesFixedProof

section
/-! The real and integral normalizations of the same even Hecke coefficients. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B t k : ℕ}
  {ρ : GQ →* M₂ ℚ_[p]} {g h : GQ}

open GLPrime.Local HeckeNormalization

def tauZ (r : ℕ) (j : Fin m) : ℤ := (r:ℤ)^(twist j) * frozenTau (r^(deg j))

def jointZ (r : ℕ) (a : Fin m → ℤ) : ℤ := ∑ j, a j * tauZ r j

lemma tau_root {r : ℕ} (hr : r.Prime) (k : ℕ) :
    (frozenTau (r^k):ℝ) = (root 12 r)^k * DeltaAngles.Uval k r := by
  have h := GLPrime.Riesz.identify DeltaAngles.form DeltaAngles.angles hr hr.not_dvd_one k
  have hf : (frozenTau (r^k):ℂ) = MordellHecke.a (r^k) := GoldbachMomentShadow.frozenTauFourier _
  rw [GLPrime.Riesz.values,← hf,one_pow,one_mul,← GLPrime.Line.Satake.P_cos,
    DeltaAngles.cos_eq hr,div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (root_pos 12 hr).ne')),mul_comm] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast,Complex.ofReal_mul,Complex.ofReal_pow]
  exact h

lemma tauZ_cast {r : ℕ} (hr : r.Prime) (j : Fin m) :
    (tauZ r j:ℝ) = (r:ℝ)^weight m * Frozen.A (j.val+1) r := by
  rw [tauZ,Int.cast_mul,Int.cast_pow,Int.cast_natCast,tau_root hr,deg,pow_mul,
    root_sq,← mul_assoc,← pow_mul,← pow_add]
  rw [show (12:ℕ)-1=11 by decide,twist_add]
  rfl

lemma tauZ_abs {r : ℕ} (hr : r.Prime) (j : Fin m) :
    |(tauZ r j:ℝ)| ≤ (r:ℝ)^weight m * (2*m+1:ℝ) := by
  rw [tauZ_cast hr,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (r:ℝ)^weight m)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (DeltaAngles.Uval_le hr (deg j)).trans ?_
  exact_mod_cast Nat.add_le_add_right (deg_le j) 1

lemma signal_fin (m r : ℕ) (v : ℕ → ℝ) : Frozen.signal m v r =
    ∑ j : Fin m, v (j.val+1) * Frozen.A (j.val+1) r := by
  symm
  refine sum_bij' (fun j _ => j.val+1)
    (fun i h => ⟨i-1,by have hi := mem_Icc.mp h; omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro j _
    exact mem_Icc.mpr (by omega)
  · intro i _
    exact mem_univ _
  · intro j _
    exact Fin.ext (by simp)
  · intro i h
    have hi := mem_Icc.mp h
    dsimp
    omega
  intro _ _
  rfl

lemma jointZ_cast {r : ℕ} (hr : r.Prime) (a : Fin m → ℤ) :
    (jointZ r a:ℝ) = (r:ℝ)^weight m * ∑ j, (a j:ℝ) * Frozen.A (j.val+1) r := by
  rw [jointZ,Int.cast_sum,mul_sum]
  exact sum_congr rfl fun j _ => by rw [Int.cast_mul,tauZ_cast hr,mul_left_comm]

end
end HeckeResearch.Sampling
end

section
/-! An integral Galois test for the coefficients of the discriminant cusp form. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B t k : ℕ}
  {ρ : GQ →* M₂ ℚ_[p]} {g h : GQ} {M b : ℕ}
open HeckeResearch.Readings.Word
open GLPrime.Swell GLPrime.Swell.Extension
variable {P : ℕ} {r : Nat.Primes}

def costDisc (p P M : ℕ) := ((P:ℝ)+30)^2 + (5*(M:ℝ)*Real.log p + Real.log 30)

structure Ground (ρ : GQ →* M₂ ℚ_[p]) (B P : ℕ) : Prop where
  hr : rich ρ B
  odd : 2 < p
  good : p < P
  trace : ∀ r : Nat.Primes, P ≤ r.val → ∀ k : ℕ, ∀ g, Arithmetic r.val g →
    character ρ k g = (HeckeNormalization.frozenTau (r.val^k):ℚ_[p])
  unram : ∀ M (D : Cut hr 30 M) (r : Nat.Primes), r ∉ omitted P 30 → D.F.Unram r
  disc : ∀ M (D : Cut hr 30 M), D.F.logRootDisc ≤ costDisc p P M

lemma from_origin {E : Type} [Field E] [NumberField E]
    {e : E →+* ℚ_[p]} {ι : E →+* ℂ} (A : Origin ρ e ι MordellHecke.a 12 B P) :
    Ground ρ B P := by
  let _ := CurveBSD.BSD.Places.canonical E
  refine ⟨A.hr,A.odd,A.good,?_,fun _ D => cut_unram A D,fun _ D => ?_⟩
  · intro r hr k g hg
    obtain ⟨u,hu,hf,_⟩ := A.data r hr k
    have he : (u:E) = (HeckeNormalization.frozenTau (r.val^k) : E) := by
      apply ι.injective
      rw [hu,map_intCast]
      exact (GoldbachMomentShadow.frozenTauFourier _).symm
    rw [hf g hg,he,map_intCast]
  simpa only [costDisc,Nat.cast_ofNat] using disc_bound A D

theorem ground_exists :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ B P : ℕ, ∃ ρ : GQ →* M₂ ℚ_[p], Ground ρ B P := by
  obtain ⟨A,_⟩ := model DeltaAngles.form DeltaAngles.no_cm
  let _ : Fact A.ℓ.Prime := A.prime
  exact ⟨A.ℓ,A.prime,A.B,A.P,A.T.ρ,from_origin (fromModel A)⟩

namespace Ground
variable (A : Ground ρ B P)

lemma coeffz (hr : P ≤ r.val) (hg : Arithmetic r.val g) (j : Fin m) :
    coeffZ A.hr (deg j) (twist j) g = (tauZ r.val j : ℤ_[p]) := by
  let _ : Fact r.val.Prime := ⟨r.prop⟩
  apply PadicInt.ext
  rw [PadicInt.coe_intCast]
  change coeff ρ (deg j) (twist j) g = _
  rw [coeff,A.trace r hr _ _ hg,eps_prime hg (A.good.trans_le hr).ne',
    tauZ,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

lemma mod_trace {x : GQ} (hr : P ≤ r.val) (hg : Arithmetic r.val g)
    (he : label A.hr 30 M x = label A.hr 30 M g) (j : Fin m) :
    PadicInt.toZModPow M (coeffZ A.hr (deg j) (twist j) x) =
      (tauZ r.val j : W p M) := by
  rw [← map_intCast (PadicInt.toZModPow M),← A.coeffz hr hg]
  exact reduce_eq (coeff_paired A.hr (label_agree he).1 _ _)

lemma mod_underlying {x : GQ} (hr : P ≤ r.val) (hg : Arithmetic r.val g)
    (he : label A.hr 30 M x = label A.hr 30 M g) :
    PadicInt.toZModPow M (epsZ p x) = (r.val : W p M) := by
  let _ : Fact r.val.Prime := ⟨r.prop⟩
  rw [← map_natCast (PadicInt.toZModPow M)]
  apply reduce_eq
  rw [PadicInt.coe_natCast,← eps_prime (p:=p) hg (A.good.trans_le hr).ne']
  exact (label_agree he).1.power

end Ground

end
end HeckeResearch.Sampling
end

section
/-! A common source palette, one family of independent readouts, and a fixed progression for the comparison.
Adapted from Ogp01AnglesFixed and OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B t k : ℕ}
  {ρ : GQ →* M₂ ℚ_[p]} {g h : GQ} {M b : ℕ}
open HeckeResearch.Readings.Word
open GLPrime.Swell GLPrime.Swell.Extension
variable {P : ℕ} {r : Nat.Primes}

open CurveBSD.BSD.P7

variable {c : ℝ} {a : Fin 30} {A : Ground ρ B P} {T : SamplingFamily ρ B t m}
  {D : Cut A.hr 30 M}

structure Paint (A : Ground ρ B P) (T : SamplingFamily ρ B t m) (D : Cut A.hr 30 M)
    (a : Fin 30) (c : ℝ) where
  src : Colors D.F (Fin (size m + 1)) c
  near : Colors D.F (Fin (size m)) c
  far : Colors D.F (Fin 2) c
  src_eq : ∀ i x, label A.hr 30 (coarse B t m) (D.lift (src.color i x))⁻¹ =
    label A.hr 30 (coarse B t m) (T.src.atPoint (augIndex m i))
  near_eq : ∀ i x, label A.hr 30 (coarse B t m) (D.lift (near.color i x)) =
    label A.hr 30 (coarse B t m) (T.whereAt (index m i))
  far_eq : ∀ i x, (GLPrime.Eich.cycl 30 (D.lift (far.color i x))).val.val = a.val

lemma paint_exists (A : Ground ρ B P) (T : SamplingFamily ρ B t m) (D : Cut A.hr 30 M)
    (h : coarse B t m ≤ M) (hc : (p:ℝ)^(5*coarse B t m)*30 ≤ c)
    (ha : a.val.Coprime 30) : Nonempty (Paint A T D a c) := by
  have hc' : (p:ℝ)^(5*coarse B t m)*(↑(30:ℕ):ℝ) ≤ c := by simpa using hc
  obtain ⟨s,hs⟩ := D.shades h hc' (fun i => (T.src.atPoint (augIndex m i) : GQ)⁻¹)
  obtain ⟨l,hl⟩ := D.shades h hc' (fun i => T.whereAt (index m i))
  obtain ⟨g,hg⟩ := cyclotomicCharMod_surjective 30 (ZMod.unitOfCoprime a.val ha)
  obtain ⟨f,hf⟩ := D.shades h hc' (fun _ : Fin 2 => g)
  refine ⟨s,l,f,?_,hl,?_⟩
  · intro i x
    rw [map_inv,hs,map_inv,inv_inv]
  intro i x
  rw [(label_agree (hf i x)).2,GLPrime.Eich.cycl,hg,ZMod.coe_unitOfCoprime,
    ZMod.val_natCast_of_lt a.isLt]

namespace Paint
variable (V : Paint A T D a c)

lemma src_one (i x) : GLPrime.Eich.cycl 30 (D.lift (V.src.color i x)) = 1 := by
  have he := (label_agree (V.src_eq i x)).2
  rw [map_inv, show GLPrime.Eich.cycl 30 (T.src.atPoint (augIndex m i)) = 1 from
    (T.src.atPoint _).property,inv_eq_one] at he
  exact he

def point (i : Fin (size m+1)) (x : V.src.idx) : Kernel 30 :=
  ⟨(D.lift (V.src.color i x))⁻¹,by rw [MonoidHom.mem_ker,map_inv,V.src_one,inv_one]⟩

lemma far_class (hr : r ∉ omitted P 30) {i x j z}
    (h : IsConj (D.res (frob r)) ((V.src.color i x)⁻¹ * V.far.color j z)) :
    r.val % 30 = a.val :=
  (D.compatible (outside hr).2 (V.src_one i x) h).symm.trans (V.far_eq j z)

end Paint

end
end HeckeResearch.Sampling
end

section
/-! Simultaneous readout at an arbitrary prime edge, with time indices left free. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B t k : ℕ}
  {ρ : GQ →* M₂ ℚ_[p]} {g h : GQ} {M b : ℕ}
open HeckeResearch.Readings.Word
open GLPrime.Swell GLPrime.Swell.Extension
variable {P : ℕ} {r : Nat.Primes}

open CurveBSD.BSD.P7

variable {c : ℝ} {a : Fin 30} {A : Ground ρ B P} {T : SamplingFamily ρ B t m}
  {D : Cut A.hr 30 M}

namespace Paint
variable (V : Paint A T D a c) {X Y Z : Type} (hm : 2 ≤ m) (hb : b ≤ M)

abbrev Src (X : Type) := Fin (size m+1) × (X × V.src.idx)
abbrev Near (Z : Type) := Fin (size m) × (Z × V.near.idx)
abbrev Far (Z : Type) := Fin 2 × (Z × V.far.idx)

def panels (hm : 2 ≤ m) (hb : b ≤ M) (y : V.Src X) :=
  T.panel A.hr hm hb (V.point y.1 y.2.2)

def extra (y : V.Src X) := spare p m M (V.point y.1 y.2.2)

def nearRow (z : V.Near Z) : Row p M z.1 := T.marked A.hr _ (V.near_eq z.1 z.2.2) M

def farRow (a' : Fin m → ℤ) (z : V.Far Z) : Front p (size m) M :=
  shrink M (index m) (T.combine a' (D.lift (V.far.color z.1 z.2.2)))

def zeta (z : V.Near Z) := spare p m M (D.lift (V.near.color z.1 z.2.2))⁻¹

def reader (hm : 2 ≤ m) (hfit : jointLoss B t m + b ≤ M) (X : Type) :
    Reader (V.panels (X:=X) hm (Nat.le_of_add_left_le hfit)) V.extra (jointLoss B t m) := by
  unfold panels extra
  exact T.reader (Y:=X × V.src.idx) A.hr hm hfit (fun y => V.point y.1 y.2.2) (fun y => V.src_eq y.1 y.2.2)

lemma near_dot (y : V.Src X) (z : V.Near Z) (hr : r ∉ omitted P 30)
    (h : IsConj (D.res (frob r)) ((V.src.color y.1 y.2.2)⁻¹ * V.near.color z.1 z.2.2)) :
    (V.nearRow z).v ⬝ᵥ (V.panels hm hb y).col = (tauZ r.val (index m z.1).1 : W p M) := by
  obtain ⟨g,hg,he⟩ := D.solve_conj r h
  rw [nearRow,panels,Sinks.marked_apply]
  exact A.mod_trace (outside hr).1 hg he _

lemma far_dot (a' : Fin m → ℤ) (y : V.Src X) (z : V.Far Z) (hr : r ∉ omitted P 30)
    (h : IsConj (D.res (frob r)) ((V.src.color y.1 y.2.2)⁻¹ * V.far.color z.1 z.2.2)) :
    V.farRow a' z ⬝ᵥ (V.panels hm hb y).col = (jointZ r.val a' : W p M) := by
  obtain ⟨g,hg,he⟩ := D.solve_conj r h
  rw [farRow,panels,Sinks.total_apply,jointZ,Int.cast_sum]
  exact sum_congr rfl fun j _ => by
    rw [Int.cast_mul]
    exact congrArg ((a' j:W p M) * ·) (A.mod_trace (outside hr).1 hg he j)

lemma extra_edge (y : V.Src X) (z : V.Near Z) (hr : r ∉ omitted P 30)
    (h : IsConj (D.res (frob r)) ((V.src.color y.1 y.2.2)⁻¹ * V.near.color z.1 z.2.2)) :
    V.extra y = ((r.val^weight m:ℕ):W p M) * V.zeta z := by
  obtain ⟨g,hg,he⟩ := D.solve_conj r h
  let u := (D.lift (V.src.color y.1 y.2.2))⁻¹
  let v := D.lift (V.near.color z.1 z.2.2)
  have hh : epsZ p u = epsZ p (u*v) * epsZ p v⁻¹ := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul]
    change eps p u = eps p (u*v) * eps p v⁻¹
    rw [← map_mul,mul_inv_cancel_right]
  change spare p m M u = _ * spare p m M v⁻¹
  rw [spare,spare,hh,mul_pow,map_mul,map_pow,A.mod_underlying (outside hr).1 hg he,Nat.cast_pow]

end Paint

end
end HeckeResearch.Sampling
end
