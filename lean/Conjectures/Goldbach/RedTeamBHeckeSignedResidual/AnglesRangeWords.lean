import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook099QuotientData
-- SPDX-License-Identifier: Apache-2.0

open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.CurveBSD
/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.RangeWords, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7 CurveBSD.BSD.P7.Graph

namespace Ogp01AnglesFixedProof

-- Swell.LocalRing
section
/-! The digit ring attached to a degree-one completion. -/
noncomputable section
open NumberField CurveBSD.BSD P7
namespace GLPrime.Swell

variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable (e : E →+* ℚ_[p])

lemma integer_bound (u : 𝓞 E) : ‖e u‖ ≤ 1 := by
  have h : IsIntegral ℤ (e u) := map_isIntegral_int e u.2
  obtain ⟨y,hy⟩ := (isIntegrallyClosed_iff (R:=ℤ_[p]) ℚ_[p]).mp inferInstance h.tower_top
  rw [← hy]
  exact y.2

def atPrime : 𝓞 E →+* ℤ_[p] where
  toFun x := ⟨e x, integer_bound e x⟩
  map_one' := PadicInt.ext (by simp)
  map_mul' x y := PadicInt.ext (by simp; rfl)
  map_zero' := PadicInt.ext (by simp)
  map_add' x y := PadicInt.ext (by simp; rfl)

lemma atPrime_val (x : 𝓞 E) : (atPrime e x : ℚ_[p]) = e x := rfl

def digitMap (n : ℕ) := (PadicInt.toZModPow n).comp (atPrime e)

lemma ontoZ {R : Type} [CommRing R] {n : ℕ} [NeZero n]
    (f : R →+* ZMod n) : Function.Surjective f := by
  intro x
  exact ⟨x.val, (map_natCast f _).trans (ZMod.natCast_zmod_val x)⟩

def fiberIdeal := RingHom.ker (digitMap e 1)

lemma norm_fiberIdeal : Ideal.absNorm (fiberIdeal e) = p := by
  let v : (𝓞 E ⧸ fiberIdeal e) ≃+* ZMod (p^1) :=
    RingHom.quotientKerEquivOfSurjective (ontoZ (digitMap e 1))
  rw [Ideal.absNorm_apply]
  change Nat.card (𝓞 E ⧸ fiberIdeal e) = p
  rw [Nat.card_congr v.toEquiv,Nat.card_eq_fintype_card,ZMod.card,pow_one]

lemma nonzero_ideal : fiberIdeal e ≠ ⊥ := by
  rw [Ne,← Ideal.absNorm_eq_zero_iff,norm_fiberIdeal]
  exact hp.out.ne_zero

lemma map_ideal (n : ℕ) : (fiberIdeal e)^n ≤ RingHom.ker (digitMap e n) := by
  have z : Ideal.map (atPrime e) (fiberIdeal e) ≤ Ideal.span {(p : ℤ_[p])} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change atPrime e x ∈ Ideal.span {(p : ℤ_[p])}
    change atPrime e x ∈ RingHom.ker (PadicInt.toZModPow 1) at hx
    rwa [PadicInt.ker_toZModPow,pow_one] at hx
  have z' := Ideal.pow_right_mono z n
  rw [← Ideal.map_pow,Ideal.span_singleton_pow,← PadicInt.ker_toZModPow,
    Ideal.map_le_iff_le_comap] at z'
  exact z'

-- Class group argument as in OpenAI math 0364b3e06d, BSD.FPlace.Local.
open scoped nonZeroDivisors in
lemma generator_exists :
    ∃ u : 𝓞 E, ∃ h : ℕ, 0 < h ∧ Ideal.span {u} = (fiberIdeal e)^h := by
  let I : nonZeroDivisors (Ideal (𝓞 E)) :=
    ⟨fiberIdeal e, mem_nonZeroDivisors_iff_ne_zero.mpr (nonzero_ideal e)⟩
  let h := orderOf (ClassGroup.mk0 I)
  have : Submodule.IsPrincipal ((fiberIdeal e)^h) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ h).property).mp
    change ClassGroup.mk0 (I^h) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one _
  exact ⟨_,h,orderOf_pos _,Ideal.span_singleton_generator _⟩

end GLPrime.Swell
end
end

-- Swell.Digits
section
/-! Compatible maps from the local integers to the word rings. -/
noncomputable section
open NumberField CurveBSD.BSD P7
namespace GLPrime.Swell
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]}

structure LocalBase (e : E →+* ℚ_[p]) where
  b : 𝓞 E
  d : ℕ
  pos : 0 < d
  span : Ideal.span {b} = (fiberIdeal e)^d

lemma localBase (e : E →+* ℚ_[p]) : Nonempty (LocalBase e) := by
  obtain ⟨b,d,h,s⟩ := generator_exists e
  exact ⟨⟨b,d,h,s⟩⟩

namespace LocalBase
variable (v : LocalBase e)
lemma norm : Ideal.absNorm (Ideal.span {v.b}) = p^v.d := by
  rw [v.span,map_pow,norm_fiberIdeal]

variable [Places E]

abbrev radix : Radix where
  E := E
  π := v.b
  ne := by
    intro h
    have a := v.norm
    rw [h, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.absNorm_eq_zero_iff.mpr rfl] at a
    exact (pow_ne_zero _ hp.out.ne_zero) a.symm
  pp := by rw [v.norm]; exact hp.out.isPrimePow.pow v.pos.ne'

lemma q : v.radix.q = p ^ v.d := v.norm

lemma small (m : ℕ) :
    RingHom.ker (v.radix.wd m) ≤ RingHom.ker (digitMap e (v.d*m)) := by
  refine le_trans ?_ (map_ideal e _)
  rw [pow_mul,← v.span, Ideal.span_singleton_pow]
  exact fun x hx => Ideal.mem_span_singleton.mpr
    (v.radix.wd_eq_zero.mp (RingHom.mem_ker.mp hx))

def project (m : ℕ) : v.radix.W m →+* ZMod (p^(v.d*m)) :=
  (v.radix.wd m).liftOfRightInverse _ (v.radix.wd_surj m).hasRightInverse.choose_spec
    ⟨digitMap e (v.d*m), v.small m⟩

lemma exact_project (m : ℕ) (x : 𝓞 E) :
    v.project m (v.radix.wd m x) = digitMap e (v.d*m) x := by
  rw [project,RingHom.liftOfRightInverse_comp_apply]

lemma bijective (m : ℕ) : Function.Bijective (v.project m) := by
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  refine ⟨ontoZ _,?_⟩
  rw [v.radix.card,v.q,Nat.card_eq_fintype_card,ZMod.card,pow_mul]

def back (m : ℕ) : ZMod (p^(v.d*m)) ≃+* v.radix.W m :=
  (RingEquiv.ofBijective (v.project m) (v.bijective m)).symm

def reduce (m : ℕ) : ℤ_[p] →+* v.radix.W m :=
  (v.back m).toRingHom.comp (PadicInt.toZModPow _)

lemma reduce_global (m : ℕ) (x : 𝓞 E) :
    v.reduce m (atPrime e x) = v.radix.wd m x := by
  apply (v.bijective m).1
  rw [v.exact_project]
  exact RingEquiv.apply_symm_apply (RingEquiv.ofBijective _ (v.bijective m)) _

lemma reduce_zero (m : ℕ) (x : ℤ_[p]) :
    v.reduce m x = 0 ↔ ‖x‖ ≤ (p : ℝ) ^ (-(v.d*m : ℕ) : ℤ) := by
  erw [reduce,RingHom.comp_apply,map_eq_zero_iff _ (v.back m).injective,
      ← RingHom.mem_ker,PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]

end LocalBase
end GLPrime.Swell
end
end

-- Swell.Word
section
/-! Divisibility and truncation in a split local ring. -/
noncomputable section
open NumberField CurveBSD.BSD P7
namespace GLPrime.Swell.LocalBase

variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} (v : LocalBase e) [Places E]

lemma reduce_vanish (m : ℕ) (x : ℤ_[p]) :
    v.reduce m x = 0 ↔ ‖(x:ℚ_[p])‖ ≤ ‖(p:ℚ_[p])‖^(v.d*m) := by
  rw [v.reduce_zero,PadicInt.norm_def,← norm_pow,Padic.norm_p_pow]

include v in
lemma divide (m : ℕ) (x : 𝓞 E) :
    v.b ^ m ∣ x ↔ ‖e x‖ ≤ ‖(p : ℚ_[p])‖ ^ (v.d*m) := by
  rw [← atPrime_val,← v.reduce_vanish,v.reduce_global,v.radix.wd_eq_zero]

lemma one_digit (x : 𝓞 E) : v.b ∣ x ↔ ‖e x‖ ≤ ‖(p : ℚ_[p])‖ ^ v.d := by
  simpa only [pow_one,mul_one] using v.divide 1 x

lemma radix_norm : ‖e v.b‖ = ‖(p : ℚ_[p])‖ ^ v.d := by
  refine le_antisymm ((v.one_digit _).mp dvd_rfl) ?_
  have h : v.b ∣ (p : 𝓞 E)^v.d := by
    rw [v.one_digit]
    simp
  obtain ⟨x,hx⟩ := h
  calc
    _ = ‖e ((↑((p : 𝓞 E)^v.d)) : E)‖ := by simp
    _ = ‖e v.b‖ * ‖e x‖ := by rw [hx]; simp
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (integer_bound e x)

lemma reduce_same {m : ℕ} {x y : ℤ_[p]}
    (h : ‖(x:ℚ_[p])-y‖ ≤ ‖(p:ℚ_[p])‖ ^ (v.d*m)) :
    v.reduce m x = v.reduce m y := by
  rw [← sub_eq_zero,← map_sub,v.reduce_vanish,PadicInt.coe_sub]
  exact h

lemma agreement {m L : ℕ} (h : m ≤ L) (x : ℤ_[p]) :
    v.radix.red h (v.reduce L x) = v.reduce m x := by
  obtain ⟨a,ha⟩ := v.radix.wd_surj L (v.reduce L x)
  rw [← ha,v.radix.red_wd,← v.reduce_global]
  rw [← v.reduce_global,← sub_eq_zero,← map_sub,v.reduce_vanish] at ha
  rw [← sub_eq_zero,← map_sub,v.reduce_vanish]
  exact ha.trans (pow_le_pow_of_le_one (norm_nonneg _)
    (by simpa only [← PadicInt.coe_natCast, ← PadicInt.norm_def] using
      (PadicInt.norm_le_one (p : ℤ_[p]))) (Nat.mul_le_mul_left v.d h))

lemma multiple (m : ℕ) (x : ℤ_[p]) (h : ‖(x:ℚ_[p])‖ ≤ ‖(p:ℚ_[p])‖ ^ v.d) :
    v.radix.t m ∣ v.reduce m x := by
  by_cases hm : m = 0
  · subst m
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨a,ha⟩ := v.radix.wd_surj m (v.reduce m x)
  have h₁ := congrArg (v.radix.red (Nat.one_le_iff_ne_zero.mpr hm)) ha
  have h₂ : v.reduce 1 x = 0 := by
    rw [v.reduce_vanish,mul_one]
    exact h
  rw [v.radix.red_wd,v.agreement,h₂,v.radix.wd_eq_zero,pow_one] at h₁
  rw [← ha]
  exact map_dvd _ h₁

end GLPrime.Swell.LocalBase
end
end

-- Swell.Normalize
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

lemma char_one (ρ : GQ →* M₂ ℚ_[p]) (m : ℕ) :
    character ρ m 1 = ↑(m+1 : ℕ) := by
  rw [character,← Harmonic.trace,map_one,act_one,Matrix.trace_one,Fintype.card_fin]

lemma divisor_bound {s : ℕ} (h : ∀ g, ‖character ρ m g‖ ≤ ‖(p : ℚ_[p])‖ ^ s) : s ≤ m+1 := by
  have h₁ := h 1
  rw [char_one, ← norm_pow, Padic.norm_p_pow] at h₁
  have h₂ : p^s ∣ m+1 := by
    have z : (p : ℤ)^s ∣ ((m+1:ℕ):ℤ) := by
      apply (Padic.norm_int_le_pow_iff_dvd _ _).mp
      rw [Int.cast_natCast]
      exact h₁
    exact_mod_cast z
  exact (Nat.lt_pow_self hp.out.one_lt (n:=s)).le.trans (Nat.le_of_dvd (by omega) h₂)

structure Primitive (ρ : GQ →* M₂ ℚ_[p]) (m : ℕ) where
  s : ℕ
  bound : ∀ g, ‖character ρ m g‖ ≤ ‖(p : ℚ_[p])‖ ^ s
  g : GQ
  equality : ‖character ρ m g‖ = ‖(p : ℚ_[p])‖ ^ s

lemma primitive (hr : rich ρ B) (m : ℕ) : Nonempty (Primitive ρ m) := by
  let S := {s ∈ range (m+2) | ∀ g, ‖character ρ m g‖ ≤ ‖(p : ℚ_[p])‖^s}
  have hs : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),
    fun g => by rw [pow_zero]; exact char_bound hr m g⟩⟩
  let s := S.max' hs
  have hu := (mem_filter.mp (S.max'_mem hs)).2
  have ex : ∃ g, ‖character ρ m g‖ = ‖(p : ℚ_[p])‖^s := by
    by_contra! he
    have h : ∀ g, ‖character ρ m g‖ ≤ ‖(p : ℚ_[p])‖^(s+1) := by
      intro g
      have h' := lt_of_le_of_ne (hu g) (he g)
      rw [← norm_pow,Padic.norm_p_pow,Padic.norm_lt_pow_iff_norm_le_pow_sub_one] at h'
      rw [← norm_pow,Padic.norm_p_pow, Nat.cast_add, Nat.cast_one, neg_add, ← sub_eq_add_neg]
      exact h'
    have ht : s+1 ∈ S :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (divisor_bound h)),h⟩
    exact (Nat.not_succ_le_self s) (Finset.le_max' S _ ht)
  obtain ⟨g,hg⟩ := ex
  exact ⟨s,hu,g,hg⟩

end GLPrime.Swell
end
end

-- Swell.Scale
section
/-! Removing a common local factor at all the good primes. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B m : ℕ} {ρ : GQ →* M₂ ℚ_[p]}

namespace LocalBase
variable (v : LocalBase e) [Places E]

def twist : E := (p : E)^(v.d-1) / v.b

lemma norm_twist : ‖e v.twist‖ = ‖(p : ℚ_[p])‖⁻¹ := by
  have hn := norm_pos_iff.mpr (prime_ne p)
  rw [twist,map_div₀,map_pow,map_natCast,norm_div,norm_pow,v.radix_norm,
    div_eq_iff (by positivity), ← pow_one ‖(p : ℚ_[p])‖, pow_one]
  rw [show v.d = v.d-1+1 from (Nat.sub_add_cancel v.pos).symm, pow_succ]
  rw [show v.d-1+1-1 = v.d-1 by omega]
  field_simp

lemma twist_ne : v.twist ≠ 0 := by
  intro h
  have H := v.norm_twist
  rw [h,map_zero,norm_zero] at H
  exact (inv_ne_zero (norm_ne_zero_iff.mpr (prime_ne p))) H.symm

lemma clear {s : ℕ} (u : 𝓞 E) (h : ‖e u‖ ≤ ‖(p : ℚ_[p])‖ ^ s) :
    ∃ x : 𝓞 E, (x:E) = v.twist^s * u := by
  have hh : v.b^s ∣ (((p : 𝓞 E)^(v.d-1))^s * u) := by
    apply (v.divide _ _).mpr
    simp only [map_mul,map_pow,map_natCast, norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [← pow_mul, ← pow_add,show (v.d-1)*s+s = v.d*s by
      have he : v.d-1+1 = v.d := Nat.sub_add_cancel v.pos
      simpa only [Nat.add_mul, one_mul] using congrArg (· * s) he]
  obtain ⟨x,hx⟩ := hh
  have hb : (v.b : E) ≠ 0 := by exact_mod_cast v.radix.ne
  refine ⟨x,?_⟩
  have H := congrArg (fun z : 𝓞 E => (z:E)) hx
  simp at H
  rw [twist,div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero s hb),mul_comm]
  exact H.symm

def localScale (s : ℕ) := e (v.twist ^ s)

lemma scale_norm (s : ℕ) : ‖v.localScale s‖ = (‖(p : ℚ_[p])‖^s)⁻¹ := by
  rw [localScale,map_pow,norm_pow,v.norm_twist,inv_pow]

lemma scale_ne (s : ℕ) : v.localScale s ≠ 0 :=
  (map_ne_zero _).mpr (pow_ne_zero _ v.twist_ne)

lemma scale_le (s : ℕ) : ‖(v.localScale s)⁻¹‖ ≤ 1 := by
  rw [norm_inv,v.scale_norm, inv_inv]
  exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le

def packet (a : Primitive ρ m) (g : GQ) : ℤ_[p] :=
  ⟨v.localScale a.s * character ρ m g,by
    change ‖v.localScale a.s * character ρ m g‖ ≤ 1
    rw [norm_mul,v.scale_norm,inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr (prime_ne p)) _),mul_one]
    exact a.bound g⟩

lemma packet_unit (a : Primitive ρ m) : IsUnit (v.packet a a.g) := by
  rw [PadicInt.isUnit_iff,PadicInt.norm_def]
  change ‖v.localScale a.s * character ρ m a.g‖ = 1
  rw [norm_mul,v.scale_norm,a.equality,inv_mul_cancel₀]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (prime_ne p))

end LocalBase
end GLPrime.Swell
end
end

-- Swell.Samples
section
/-! Integral sampling of primitive traces and cyclotomic powers. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

def basisRow (h : GQ) (j : Ix m) : ℤ_[p] :=
  ⟨coordinate T.right (rows m ρ h) j,T.snk.integral (Submodule.subset_span ⟨h,rfl⟩) j⟩

def basisCol (g : GQ) (j : Ix m) := v.packet a (g * T.sink j)

def control (k : ℕ) (g : GQ) (i : Fin (k+1)) : ℤ_[p] :=
  (cyclotomicChar Ω p g).val ^ i.val

lemma control_val (g : GQ) (i : Fin (k+1)) :
    (control (p:=p) k g i : ℚ_[p]) = eps p g ^ i.val :=
  PadicInt.coe_pow _ _

def augmented (g : GQ) : Ext m k → ℤ_[p] :=
  Sum.elim (basisCol v a T g) (control k g)

lemma col_dot (g : GQ) (j : Ix m) :
    (basisCol v a T g j : ℚ_[p]) =
      (fun ij => cols m k ρ g (.inl ij)) ⬝ᵥ (v.localScale a.s • T.right j) := by
  rw [dotProduct_smul,smul_eq_mul]
  exact congrArg (v.localScale a.s * ·) (trace_pair ρ g (T.sink j) m k).symm

lemma pairing (g h : GQ) :
    basisRow T h ⬝ᵥ basisCol v a T g = v.packet a (g*h) := by
  apply PadicInt.ext
  rw [dotProduct,PadicInt.coe_sum]
  simp only [PadicInt.coe_mul,col_dot,dotProduct_smul,smul_eq_mul]
  change ∑ j, coordinate T.right (rows m ρ h) j * _ =
    v.localScale a.s * character ρ m (g*h)
  let f := fun ij => cols m k ρ g (.inl ij)
  have he : f ⬝ᵥ rows m ρ h = character ρ m (g*h) := trace_pair _ _ _ _ _
  rw [← he]
  have hf : rows m ρ h = ∑ i, coordinate T.right (rows m ρ h) i • T.right i :=
    T.snk.expand _
  conv => rhs; rw [hf,dotProduct_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [dotProduct_smul,smul_eq_mul]
  exact mul_left_comm _ _ _

lemma chooseRow (g : GQ) : ∃ x, x ⬝ᵥ basisCol v a T g = 1 := by
  obtain ⟨u,hu⟩ := v.packet_unit a
  refine ⟨u⁻¹.val • basisRow T (g⁻¹ * a.g),?_⟩
  rw [smul_dotProduct,pairing,mul_inv_cancel_left,smul_eq_mul,← hu]
  exact u.inv_val

def basisCoord (g : Kernel q) (j : Ext m k) : ℤ_[p] :=
  ⟨coordinate T.left (cols m k ρ g) j, T.src.integral (Submodule.subset_span ⟨g,rfl⟩) j⟩

lemma coord_source (i : Ext m k) : basisCoord T (T.source i) = Pi.single i 1 := by
  funext j
  apply PadicInt.ext
  have hh : Fiber.Frame (Set.range (sources m k q ρ)) (loss B C m k * dim m k) T.left := T.src
  change coordinate T.left (T.left i) j = _
  rw [hh.column]
  by_cases h : j = i
  · simp [h]
  · simp [h]

end GLPrime.Swell
end
end

-- Swell.Decoder
section
/-! The augmented sample matrix has a controlled determinant. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Matrix

def changeOfSamples : Matrix (Ext m k) (Ext m k) ℚ_[p] :=
  fromBlocks (v.localScale a.s • T.rightᵀ) 0 0 1

def sampleMatrix : Matrix (Ext m k) (Ext m k) ℤ_[p] :=
  Matrix.of fun i => augmented v a T (T.source i)

lemma convert_augmented (g : GQ) :
    PadicInt.Coe.ringHom ∘ augmented v a T g = cols m k ρ g ᵥ* changeOfSamples v a T := by
  rw [changeOfSamples,vecMul_fromBlocks,vecMul_zero,vecMul_zero,vecMul_one, add_zero,zero_add]
  funext i
  rcases i with i | i
  · exact col_dot v a T g i
  · exact control_val g i

lemma convert_sample :
    (sampleMatrix v a T).map PadicInt.Coe.ringHom = T.left * changeOfSamples v a T := by
  ext i j
  exact congrFun (convert_augmented v a T (T.source i)) j

lemma multiply_sample (g : Kernel q) :
    basisCoord T g ᵥ* sampleMatrix v a T = augmented v a T g := by
  funext i
  apply PadicInt.ext
  change PadicInt.Coe.ringHom ((basisCoord T g ᵥ* sampleMatrix v a T) i) = (PadicInt.Coe.ringHom ∘ augmented v a T g) i
  rw [RingHom.map_vecMul,convert_sample,convert_augmented,← vecMul_vecMul]
  have hh : (PadicInt.Coe.ringHom ∘ basisCoord T g) ᵥ* T.left = cols m k ρ g := by
    rw [Matrix.vecMul_eq_sum]
    exact (T.src.expand _).symm
  rw [hh]

def waste (B C m k : ℕ) := loss B C m k * dim m k + precision B m * (m+1)^2

lemma sample_lower :
    ‖(p : ℚ_[p])‖^waste B C m k ≤ ‖((sampleMatrix v a T).det : ℚ_[p])‖ := by
  change _ ≤ ‖PadicInt.Coe.ringHom (sampleMatrix v a T).det‖
  rw [RingHom.map_det]
  change _ ≤ ‖((sampleMatrix v a T).map PadicInt.Coe.ringHom).det‖
  rw [convert_sample,det_mul,changeOfSamples,det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,
    det_smul,det_transpose,norm_mul,norm_mul,norm_pow,waste,pow_add]
  have h₁ : 1 ≤ ‖v.localScale a.s‖ := by
    rw [v.scale_norm,one_le_inv₀ (pow_pos (norm_pos_iff.mpr (prime_ne p)) _)]
    exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le
  exact mul_le_mul T.src.lower (T.snk.lower.trans
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h₁))) (by positivity) (norm_nonneg _)

lemma exact_clearance : (sampleMatrix v a T).det ∣
    (atPrime e v.b)^waste B C m k := by
  let z := (sampleMatrix v a T).det
  let x := (atPrime e v.b)^waste B C m k
  have hd : ‖(x : ℚ_[p])‖ ≤ ‖(z : ℚ_[p])‖ := by
    unfold x z
    rw [PadicInt.coe_pow,atPrime_val,norm_pow,v.radix_norm,← pow_mul]
    exact (pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le
      (Nat.le_mul_of_pos_left _ v.pos)).trans (sample_lower v a T)
  have hz : 0 < ‖(z : ℚ_[p])‖ :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr (prime_ne p)) _) (sample_lower v a T)
  refine ⟨⟨(x:ℚ_[p])/z,?_⟩,?_⟩
  · change ‖(x:ℚ_[p])/z‖ ≤ 1
    rw [norm_div]
    exact div_le_one_of_le₀ hd hz.le
  · apply PadicInt.ext
    change (x:ℚ_[p]) = z * ((x:ℚ_[p])/z)
    exact (mul_div_cancel₀ _ (norm_pos_iff.mp hz)).symm

end GLPrime.Swell
end
end

-- Swell.ReadDigits
section
/-! Decoding all the integral augmented columns with a single linear map. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Matrix

def decoder :=
  (exact_clearance v a T).choose • (sampleMatrix v a T).adjugate

lemma read (g : Kernel q) :
    augmented v a T g ᵥ* decoder v a T =
      (atPrime e v.b ^ waste B C m k) • basisCoord T g := by
  rw [decoder,← multiply_sample v a T g,vecMul_smul,vecMul_vecMul,mul_adjugate,
    vecMul_smul,vecMul_one, smul_smul, mul_comm, ← (exact_clearance v a T).choose_spec]

variable {r u N : ℕ} (I : Fin r ≃ Ix m) (J : Fin u ≃ Fin (k+1)) (H : Fin N ≃ Ext m k)
variable (b : ℕ)

def interpret : ((Fin r → (v.radix.W b)) × (Fin u → (v.radix.W b))) →ₗ[(v.radix.W b)] (Fin N → (v.radix.W b)) where
  toFun x := fun j => ((Sum.elim (x.1 ∘ I.symm) (x.2 ∘ J.symm)) ᵥ*
    (decoder v a T).map (v.reduce b)) (H j)
  map_add' := by
    intro x y
    have h : Sum.elim ((x+y).1 ∘ I.symm) ((x+y).2 ∘ J.symm) =
        Sum.elim (x.1 ∘ I.symm) (x.2 ∘ J.symm) +
        Sum.elim (y.1 ∘ I.symm) (y.2 ∘ J.symm) := by
      funext i; cases i <;> rfl
    funext j
    simp only [h,add_vecMul,Pi.add_apply]
  map_smul' := by
    intro c x
    have h : Sum.elim ((c • x).1 ∘ I.symm) ((c • x).2 ∘ J.symm) =
        c • Sum.elim (x.1 ∘ I.symm) (x.2 ∘ J.symm) := by
      funext i; cases i <;> rfl
    funext j
    simp only [h,smul_vecMul,Pi.smul_apply, RingHom.id_apply]

lemma interpret_read (g : Kernel q) :
    interpret v a T I J H b (v.reduce b ∘ basisCol v a T g ∘ I,
      v.reduce b ∘ control k g ∘ J) =
      (v.radix.t b ^ waste B C m k) • (v.reduce b ∘ basisCoord T g ∘ H) := by
  have he : Sum.elim ((v.reduce b ∘ basisCol v a T g ∘ I) ∘ I.symm)
      ((v.reduce b ∘ control k g ∘ J) ∘ J.symm) =
        v.reduce b ∘ augmented v a T g := by
    funext j
    cases j <;> simp [augmented]
  funext j
  change (Sum.elim _ _ ᵥ* (decoder v a T).map (v.reduce b)) (H j) = _
  rw [he,← RingHom.map_vecMul,read,Pi.smul_apply,smul_eq_mul,map_mul,map_pow,v.reduce_global]
  rfl

lemma interpret_surj (i : Fin N) :
    ∃ x, interpret v a T I J H b x = Pi.single i (v.radix.t b ^ waste B C m k) := by
  refine ⟨_, (interpret_read v a T I J H b (T.source (H i))).trans ?_⟩
  rw [coord_source]
  funext j
  by_cases h : j = i
  · simp [h]
  · simp [h]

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
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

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
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Extension
namespace Extension.Cut
variable {hr : rich ρ B} (D : Cut hr q n)

lemma cyclotomic {M : ℕ} (hn : v.d*M ≤ n) :
    ∃ c : D.F.G →* (v.radix.W M)ˣ, ∀ g : GQ,
        (c (D.res g)).val = v.reduce M (cyclotomicChar Ω p g).val := by
  let f := MonoidHom.toHomUnits ((v.reduce M).toMonoidHom.comp
    ((Units.coeHom _).comp (cyclotomicChar (Γ:=GQ) Ω p)))
  have k : D.res.ker ≤ f.ker := by
    intro x hx
    rw [MonoidHom.mem_ker,← map_one D.res,D.same] at hx
    rw [MonoidHom.mem_ker,← map_one f]
    exact Units.ext (v.reduce_same (x:=(cyclotomicChar Ω p x).val)
      (y:=(cyclotomicChar (Γ:=GQ) Ω p 1).val) (((label_agree hx).1.lower hn).power))
  obtain ⟨c,e⟩ := exists_factor_of_surjective D.res D.F.surjective_res f k
  exact ⟨c,fun x => congrArg Units.val (DFunLike.congr_fun e.symm x)⟩

lemma cyclo_prime {r : Nat.Primes} (hne : r.val ≠ p)
    {M : ℕ} {c : D.F.G →* (v.radix.W M)ˣ}
    (hc : ∀ g : GQ, (c (D.res g)).val = v.reduce M (cyclotomicChar Ω p g).val) :
    (c (D.res (frob r))).val = r.val := by
  haveI : Fact r.val.Prime := ⟨r.prop⟩
  have he : (cyclotomicChar Ω p (frob r)).val = ↑r.val := by
    apply PadicInt.ext
    rw [PadicInt.coe_natCast]
    exact eps_prime (arithmetic r) hne
  rw [hc,he,map_natCast]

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

lemma packet_eq (u : 𝓞 E) (g h : GQ) (hs : v.d*n+a.s ≤ k)
    (h₁ : e u = v.localScale a.s * character ρ m h)
    (h₂ : ‖character ρ m g - character ρ m h‖ ≤ ‖(p : ℚ_[p])‖^k) :
    v.reduce n (v.packet a g) = v.radix.wd n u := by
  rw [← v.reduce_global]
  apply v.reduce_same
  rw [atPrime_val,h₁]
  change ‖v.localScale a.s * character ρ m g - _‖ ≤ _
  rw [← mul_sub,norm_mul,v.scale_norm,inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr (prime_ne p)) _),
    ← pow_add,add_comm]
  exact h₂.trans (pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le hs)

end GLPrime.Swell
end
end

-- Swell.Parity
section
/-! Explicit precision for the two bases modulo one radix digit. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

def sampleAt (d B C m k : ℕ) := d + loss B C m k

variable {g : GQ} {hr : rich ρ B}

lemma at_source (hm : 0 < m) (hq : q ≤ p^C) (g : Kernel q) (i : Ext m k)
    (he : label hr q (sampleAt v.d B C m k) g =
      label hr q (sampleAt v.d B C m k) (T.source i))
    (j : Ext m k) (b : ℕ) :
    v.radix.t b ∣ v.reduce b (basisCoord T g j) - (if j = i then 1 else 0) := by
  have hh : Fiber.Frame (Set.range (sources m k q ρ)) (loss B C m k * dim m k) T.left := T.src
  have ha : ‖(basisCoord T g j:ℚ_[p]) - basisCoord T (T.source i) j‖ ≤ ‖(p : ℚ_[p])‖^v.d :=
    hh.digits (cols_thick hr hm hq k) ((label_agree he).1.cols hr m k) j
  have ht := v.multiple b (basisCoord T g j - basisCoord T (T.source i) j) ha
  rw [coord_source,map_sub] at ht
  by_cases h : j=i <;> simpa [h] using ht

lemma at_sink (hm : 0 < m) (i : Ix m)
    (he : label hr q (sampleAt v.d B C m k) g =
      label hr q (sampleAt v.d B C m k) (T.sink i))
    (j : Ix m) (M : ℕ) :
    v.radix.t M ∣ v.reduce M (basisRow T g j) - (if j = i then 1 else 0) := by
  have hh : Fiber.Frame (Set.range (rows m ρ)) (precision B m * (m+1)^2) T.right := T.snk
  have hu : v.d + precision B m ≤ sampleAt v.d B C m k :=
    Nat.add_le_add_left (Nat.le_add_left _ _) _
  have ha : ‖(basisRow T g j:ℚ_[p]) - basisRow T (T.sink i) j‖ ≤ ‖(p : ℚ_[p])‖^v.d :=
    hh.digits (rows_thick hr hm) (((label_agree he).1.lower hu).rows hr m) j
  have ht := v.multiple M (basisRow T g j - basisRow T (T.sink i) j) ha
  have hc : basisRow T (T.sink i) j = (if j = i then 1 else 0) := by
    apply PadicInt.ext
    change coordinate T.right (T.right i) j = _
    rw [hh.column]
    by_cases h : j=i <;> simp [h]
  rw [hc,map_sub] at ht
  by_cases h : j=i <;> simpa [h] using ht

lemma move_dot {I J : Type} [Fintype I] [Fintype J]
    (b : ℕ) (e' : I ≃ J) (f h : J → ℤ_[p]) :
    ((v.reduce b ∘ f ∘ e') ⬝ᵥ (v.reduce b ∘ h ∘ e')) =
    v.reduce b (f ⬝ᵥ h) := by
  rw [RingHom.map_dotProduct]
  exact Equiv.sum_comp e' (fun j => v.reduce b (f j) * v.reduce b (h j))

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
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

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

include v A in
lemma scaled {r : Nat.Primes} (hr : P ≤ r.val) (a : Primitive ρ m) :
    ∃ x : 𝓞 E, ι x = ι v.twist ^ a.s * f (r.val^m) ∧
    (∀ g, Arithmetic r.val g → e x = v.localScale a.s * character ρ m g) ∧
    (∀ j : E →+* ℂ, ‖j x‖ ≤ (‖j v.twist‖ ^ a.s * (m+1:ℝ))*size r ^ degree w m) := by
  obtain ⟨u,hj,he,hb⟩ := A.data r hr m
  obtain ⟨x,hx⟩ := v.clear (s:=a.s) u
    (by rw [← he _ (arithmetic r)]; exact a.bound _)
  refine ⟨x,?_,?_,?_⟩
  · rw [hx,map_mul,map_pow,hj]
  · intro g hg
    rw [hx,map_mul,he g hg]
    rfl
  · intro j
    rw [hx,map_mul,norm_mul,map_pow,norm_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb j) (by positivity)

end Origin

end GLPrime.Swell
end
end

end Ogp01AnglesFixedProof
end SignedDelta
