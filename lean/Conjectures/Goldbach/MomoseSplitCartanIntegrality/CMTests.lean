import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ModularPolynomial
import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LaurentModel
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CMPeriods
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TestProducts
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PrimeResidues

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.CMTests in the Goldbach archive (Apache-2.0).

section PolyPole

/-! Reading off degree and leading coefficient at a pole of order e. -/

open Polynomial LaurentSeries
open scoped Classical
noncomputable section
namespace PhiPrime

theorem intEval_X' {R : Type*} [CommRing R] (x : R) : intEval x X = x := aeval_X _

variable {z : ℂ⸨X⸩} {e : ℤ}

private theorem constant_start (a : ℤ) :
    StartsWith (intEval z (C a)) 0 (a:ℂ) := by
  have he : intEval z (C a) = HahnSeries.single 0 (a:ℂ) := by
    rw [←HahnSeries.C_apply]
    simp [intEval]
  rw [he]
  exact startsWith_single _ _

theorem eval_start (hz : StartsWith z (-e) 1) (he : 0 < e) (P : ℤ[X]) :
    StartsWith (intEval z P) (-(P.natDegree:ℤ)*e) (P.leadingCoeff:ℂ) := by
  have hi (i : ℕ) : StartsWith (intEval z (C (P.coeff i) * X^i))
      (-(i:ℤ)*e) ((P.coeff i):ℂ) := by
    rw [map_mul,map_pow,intEval_X' z]
    simpa only [zero_add,one_pow,mul_one,mul_neg,neg_mul] using
      (constant_start (z := z) (P.coeff i)).mul (hz.pow i)
  let f (i : ℕ) := intEval z (C (P.coeff i) * X^i)
  have hsum (s : Finset ℕ) (hs : ∀ i ∈ s, i < P.natDegree) :
      StartsWith (∑ i ∈ s, f i) (-(P.natDegree:ℤ)*e) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨by simp,by simp⟩
    | @insert i s hn ih =>
      rw [Finset.sum_insert hn]
      have hlt : (i:ℤ) < P.natDegree := by exact_mod_cast hs i (Finset.mem_insert_self i s)
      have h : StartsWith (f i) (-(P.natDegree:ℤ)*e) 0 := by
        apply startsWith_zero_iff.mpr
        exact (hi i).le_orderTop (by
          have := mul_lt_mul_of_pos_right hlt he
          rw [neg_mul,neg_mul]
          omega)
      simpa only [zero_add] using h.add (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)))
  have heq : intEval z P = ∑ i ∈ Finset.range (P.natDegree+1), f i := by
    dsimp only [f]
    rw [←map_sum]
    exact congrArg (intEval z) (P.as_sum_range_C_mul_X_pow)
  rw [heq,Finset.sum_range_succ]
  simpa only [zero_add, f, coeff_natDegree] using
    (hsum (Finset.range P.natDegree) (fun _ => Finset.mem_range.mp)).add (hi P.natDegree)

theorem zero_of_regular (hz : StartsWith z (-e) 1) (he : 0 < e) {P : ℤ[X]}
    (h : (1:ℤ) ≤ (intEval z P).orderTop) : P = 0 := by
  have hh := (eval_start hz he P).coeff_eq
  rw [le_orderTop_iff.mp h _ (by rw [neg_mul];have := mul_nonneg (Int.natCast_nonneg P.natDegree) he.le;omega)] at hh
  exact leadingCoeff_eq_zero.mp (Int.cast_eq_zero.mp hh.symm)

end PhiPrime

end
end PolyPole

section PhiDiagonal

/-!
The q+1 factors at infinity compute the pole of the diagonal.
The q small branches contribute q² in total, and the large branch
contributes another q² with negative leading coefficient.
-/

open LaurentSeries Polynomial
noncomputable section
namespace PhiPrime

variable (q : ℕ) [hq : Fact q.Prime]

def diagonal : ℤ[X] := -((Φ q).eval (X : ℤ[X]))

theorem diagonal_eval {R : Type*} [CommRing R] (x : R) :
    intEval x (diagonal q) = -((Φ q).map (intEval x)).eval x := by
  rw [diagonal, map_neg, ←Polynomial.eval_map_apply, show intEval x X = x from aeval_X x]

theorem diagonal_start :
    StartsWith (intEval (substXPow q J) (diagonal q)) (-(2 * (q:ℤ)) * q) 1 := by
  have hq' : 1 < (q:ℤ) := by exact_mod_cast hq.out.one_lt
  have hmid : StartsWith (substXPow q J) (-(q:ℤ)) 1 := by
    simpa using J_start.substXPow q
  have hbig : StartsWith (substXPow q (substXPow q J)) (-((q:ℤ)^2)) 1 := by
    simpa [pow_two] using hmid.substXPow q
  have hsmall (b : ZMod q) :
      StartsWith (substXPow q J - rescale (ζ q b) J) (-(q:ℤ)) 1 := by
    have hs := J_start.rescale_unit (ζ q b)
    refine ⟨LaurentSeries.le_orderTop_sub hmid.le (hs.le_orderTop (by omega)), ?_⟩
    rw [HahnSeries.coeff_sub, hmid.coeff_eq, hs.eq_zero _ (by omega), sub_zero]
  have hlarge : StartsWith (substXPow q (substXPow q J) - substXPow q J) (-((q:ℤ)^2)) 1 := by
    have hlt : -((q:ℤ)^2) < -(q:ℤ) := by nlinarith
    refine ⟨LaurentSeries.le_orderTop_sub hbig.le (hmid.le_orderTop hlt.le), ?_⟩
    rw [HahnSeries.coeff_sub, hbig.coeff_eq, hmid.eq_zero _ hlt, sub_zero]
  rw [diagonal_eval, Φ_expansion, Polynomial.eval_mul, Polynomial.eval_prod,
    ←neg_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, neg_sub]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hh := hlarge.mul (StartsWith.prod (s := Finset.univ) (fun b _ => hsmall b))
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Finset.prod_const_one, mul_one] at hh
  convert hh using 1
  ring

theorem diagonal_spec : (diagonal q).Monic ∧ (diagonal q).natDegree = 2*q := by
  have h := diagonal_start q
  have hn : diagonal q ≠ 0 := by
    intro hzero
    exact h.ne_zero one_ne_zero (by rw [hzero, map_zero])
  have hmid : StartsWith (substXPow q J) (-(q:ℤ)) 1 := by
    simpa using J_start.substXPow q
  have hs := eval_start hmid (by exact_mod_cast hq.out.pos) (diagonal q)
  have hc : ((diagonal q).leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast leadingCoeff_ne_zero.mpr hn
  obtain ⟨hp,hl⟩ := (startsWith_iff_order_eq hc).mp hs
  obtain ⟨hp',hl'⟩ := (startsWith_iff_order_eq one_ne_zero).mp h
  constructor
  · unfold Monic
    exact_mod_cast (show ((diagonal q).leadingCoeff : ℂ) = 1 from hl.symm.trans hl')
  · have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
    have he := neg_injective (mul_right_cancel₀ hq' (hp.symm.trans hp'))
    exact_mod_cast he

end PhiPrime

end
end PhiDiagonal

section JTruncConstants

/-!
Polynomial checks with a nilpotent argument. Seven coefficients
suffice because the largest pole of a symmetric coefficient has
order six in the common parameter.
-/

namespace PhiPrime
variable {R : Type*} [CommRing R]

def e4approx (t : R) := 1 + 240*t + 2160*t^2 +
        6720*t^3 + 17520*t^4 + 30240*t^5 +
        60480*t^6 + 82560*t^7

def e6approx (t : R) := 1 - 504*t - 16632*t^2 -
        122976*t^3 - 532728*t^4 - 1575504*t^5 -
        4058208*t^6 - 8471232*t^7

def approxJ (t : R) := 1 + 744*t + 196884*t^2 +
        21493760*t^3 + 864299970*t^4 + 20245856256*t^5 +
        333202640600*t^6

theorem approximation (t : R) (ht : t^8 = 0) :
    approxJ t * (e4approx t ^ 3 - e6approx t ^ 2) = 1728 * t * e4approx t ^ 3 := by
  unfold approxJ e4approx e6approx
  linear_combination (-7347496297082688 + 99172616514306048*t - 693323737166592000*t^2 +
        2534164461613218816*t^3 - 3542263830803207808*t^4 + 20175359325278575104*t^5 +
        975679009306248913920*t^6 + 21759059057208712501248*t^7 + 308512764640535301808128*t^8 +
        2134505412169011776102400*t^9 + 9615080388944671312232448*t^10 + 31791416760950979034054656*t^11 +
        87453186505049515452825600*t^12 + 198538370664122010894336000*t^13 + 314621291568574171054080000*t^14 +
        438136634865987761209344000*t^15 + 526899631255179957633024000*t^16 + 533436635287811167617024000*t^17 +
        423472525407947452317696000*t^18 + 187507000828748994969600000*t^19) * ht

theorem second_coefficient (t : R) (ht : t^7 = 0) :
    t^2 * (-approxJ (t^4) - t^3 * (approxJ t - approxJ (-t)) +
      approxJ (t^2)^2 - 1488*t^2 * approxJ (t^2) + 162000*t^4) = 0 := by
  unfold approxJ
  linear_combination (8504046600192*t^5 + 802981773312000*t^7 + 45126282572587008*t^9 +
        1748538125383406850*t^11 + 49320541086215536640*t^13 + 985868760067370045280*t^15 +
        13491945531414459187200*t^17 + 111023999702479565719400*t^19) * ht

theorem first_coefficient (t : R) (ht : t^7 = 0) :
    t * (approxJ (t^4) * (approxJ t - approxJ (-t)) - t^3 * approxJ t * approxJ (-t) -
      1488*t * approxJ (t^2)^2 - 40773375*t^3 * approxJ (t^2) - 8748000000*t^5) = 0 := by
  unfold approxJ
  linear_combination (-8504046600192*t - 802981773312000*t^3 - 57699493972129026*t^5 -
        168136552849225338720*t^7 - 111105470242160982624104*t^9 - 2600954411419787467680*t^11 -
        73388927982176472145920*t^13 - 1466937717994337257152000*t^15 - 20076014080425564548628480*t^17 -
        165202891767898516561792128*t^19 + 14323555176845312000*t^21 + 13491945531414459187200*t^23) * ht

theorem constant_coefficient (t : R) (ht : t^7 = 0) :
    approxJ (t^4) * approxJ t * approxJ (-t) - approxJ (t^2)^3 +
      162000*t^2 * approxJ (t^2)^2 - 8748000000*t^4 * approxJ (t^2) +
      157464000000000*t^6 = 0 := by
  unfold approxJ
  linear_combination (6237696682398978*t + 165790506970509660000*t^3 + 111023873495779700020536*t^5 +
        123486691818658638327552*t^7 + 82607407331862585457481574*t^9 + 32940105833913862049000368*t^11 +
        21864703946595852025938474648*t^13 + 3621649930687494100711031040*t^15 + 2384538878979695861939371091224*t^17 +
        44366451755678144297973643392*t^19 + 93213107619708176158567987936320*t^21 - 47078534368997040157126510559232*t^23 +
        1550170467590357686063965005023200*t^25 - 6687989732544559248607639579641600*t^27) * ht

end PhiPrime

end JTruncConstants

section JTruncation

/-! The first seven terms of the normalized j-series, recovered from
the two short Eisenstein expansions. -/

open PowerSeries
open scoped ArithmeticFunction.sigma
noncomputable section
namespace PhiPrime

private theorem e4_terms : X^8 ∣ E4s - e4approx X := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  simp only [E4s,map_sub,qExpansion_E₄_coeff,e4approx,map_add,coeff_ofNat_mul,
    coeff_one,coeff_X,coeff_X_pow]
  have h : ∀ i : Fin 8, σ 3 i.val = ![0,1,9,28,73,126,252,344] i := by decide +kernel
  rw [show σ 3 n = ![0,1,9,28,73,126,252,344] (⟨n,hn⟩ : Fin 8) from h ⟨n,hn⟩]
  interval_cases n <;> norm_num [Matrix.cons_val_succ]

private theorem e6_terms : X^8 ∣ E6s - e6approx X := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  simp only [E6s,map_sub,qExpansion_E₆_coeff,e6approx,coeff_ofNat_mul,
    coeff_one,coeff_X,coeff_X_pow]
  have h : ∀ i : Fin 8, σ 5 i.val = ![0,1,33,244,1057,3126,8052,16808] i := by decide +kernel
  rw [show σ 5 n = ![0,1,33,244,1057,3126,8052,16808] (⟨n,hn⟩ : Fin 8) from h ⟨n,hn⟩]
  interval_cases n <;> norm_num [Matrix.cons_val_succ]

section Quotient

variable {R : Type*} [CommRing R] {t a b : R} {n : ℕ}

def jet (t : R) (n : ℕ) := Ideal.Quotient.mk (Ideal.span {t^n})

theorem jet_eq : jet t n a = jet t n b ↔ t^n ∣ a-b := by
  rw [←sub_eq_zero,←map_sub,jet,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

theorem jet_zero : jet t n a = 0 ↔ t^n ∣ a := by
  rw [jet,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

theorem jet_nil (t : R) (n : ℕ) : (jet t n t)^n = 0 := by rw [←map_pow,jet_zero]

theorem map_approxJ {S : Type*} [CommRing S] (g : R →+* S) (t : R) :
    g (approxJ t) = approxJ (g t) := by
  simp only [approxJ,map_add,map_mul,map_pow,map_one,map_ofNat]

end Quotient

private theorem congruence :
    X^8 ∣ (approxJ X - normalized) * (E4s^3 - E6s^2) := by
  have h : normalized * (E4s^3 - E6s^2) = 1728 * X * E4s^3 := by
    rw [←discriminant_series,mul_left_comm,normalized_relation,mul_assoc]
  rw [sub_mul,h,←jet_eq]
  let g := jet (X : PowerSeries ℂ) 8
  have he : g E4s = e4approx (g X) := by
    rw [show g E4s = g (e4approx X) from jet_eq.mpr e4_terms]
    simp only [e4approx,map_add,map_mul,map_pow,map_one,map_ofNat]
  have hf : g E6s = e6approx (g X) := by
    rw [show g E6s = g (e6approx X) from jet_eq.mpr e6_terms]
    simp only [e6approx,map_sub,map_mul,map_pow,map_one,map_ofNat]
  change g _ = g _
  rw [map_mul,map_approxJ,map_sub,map_pow,map_pow,map_mul,map_mul,map_pow,map_ofNat,he,hf]
  exact approximation _ (jet_nil _ _)

theorem normalized_approx : X^7 ∣ normalized - approxJ X := by
  have h := congruence
  obtain ⟨U,hU,hd⟩ := delta_factor
  have hscale : IsUnit (1728 : PowerSeries ℂ) := by
    rw [isUnit_iff_constantCoeff,map_ofNat]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  rw [←discriminant_series,hd,show (8:ℕ) = 7+1 from rfl,pow_succ',mul_left_comm,
    hscale.dvd_mul_left,mul_left_comm,←mul_assoc,
    hU.dvd_mul_right,mul_dvd_mul_iff_left (X_ne_zero (R := ℂ))] at h
  rwa [dvd_sub_comm]

end PhiPrime

end
end JTruncation

section TwoJets

/-!
The three Laurent roots of the degree-two correspondence after the
common substitution. Clear precisely six powers of the parameter.
-/

open PowerSeries
noncomputable section
namespace PhiPrime

variable {R : Type*} [CommRing R]

def cleared (t u y : R) : R :=
  t^6*y^3 + t^2*(-u^2+1488*t^2*u-162000*t^4)*y^2 +
    (1488*t^2*u^2+40773375*t^4*u+8748000000*t^6)*y +
    u^3 - 162000*t^2*u^2 + 8748000000*t^4*u - 157464000000000*t^6

theorem cleared_congruence (t y : R) (ht : t^7 = 0) :
    (t^4*y - approxJ (t^4)) * (t*y - approxJ t) * (t*y + approxJ (-t)) =
      cleared t (approxJ (t^2)) y := by
  unfold cleared
  linear_combination y^2 * second_coefficient t ht + y * first_coefficient t ht +
    constant_coefficient t ht

abbrev twice : PowerSeries ℂ →+* PowerSeries ℂ :=
  (PowerSeries.expand 2 (by decide : (2:ℕ) ≠ 0)).toRingHom

abbrev minus : PowerSeries ℂ →+* PowerSeries ℂ := PowerSeries.rescale (-1:ℂ)

theorem twice_X : twice X = X^2 := PowerSeries.expand_X _ _
theorem minus_X : minus X = -X := rescale_neg_one_X

theorem jet_transport {R S : Type*} [CommRing R] [CommRing S] (t u : R)
    (he : t^7 ∣ u - approxJ t)
    (g : R →+* S) (v : S) (h : g t = v) (hn : v^7 = 0) :
    g u = approxJ v := by
  obtain ⟨r,hr⟩ := he
  have hx := congrArg g hr
  rw [map_sub,map_mul,map_pow, map_approxJ,h,hn,zero_mul] at hx
  exact sub_eq_zero.mp hx

set_option maxHeartbeats 250000 in
theorem abstract_congruence (t u y : R) (a b : R →+* R)
    (ha : a t = t^2) (hb : b t = -t) (he : t^7 ∣ u - approxJ t) :
    t^7 ∣ (t^4*y - a (a u)) * (t*y - u) * (t*y + b u) - cleared t (a u) y := by
  let f := jet t 7
  have ht : f t ^ 7 = 0 := jet_nil _ _
  have h0 := jet_transport t u he f (f t) rfl ht
  have h1 : f (b u) = approxJ (-f t) := by
    apply jet_transport t u he (f.comp b)
    · rw [RingHom.comp_apply,hb,map_neg]
    rw [neg_pow,ht,mul_zero]
  have h2 : f (a u) = approxJ (f t ^ 2) := by
    apply jet_transport t u he (f.comp a)
    · rw [RingHom.comp_apply,ha,map_pow]
    rw [pow_right_comm,ht,zero_pow (by decide : 2 ≠ 0)]
  have h4 : f (a (a u)) = approxJ (f t ^ 4) := by
    apply jet_transport t u he (f.comp (a.comp a))
    · rw [RingHom.comp_apply,RingHom.comp_apply,ha,map_pow,ha,map_pow,map_pow,←pow_mul]
    rw [pow_right_comm,ht,zero_pow (by decide : 4 ≠ 0)]
  apply jet_eq.mp
  change f _ = f _
  simp only [cleared,map_mul,map_sub,map_neg,map_add,map_pow,map_ofNat,h0,h1,h2,h4]
  exact cleared_congruence _ _ ht

set_option maxHeartbeats 250000 in
theorem jet_congruence (y : PowerSeries ℂ) :
    X^7 ∣ (X^4*y - twice (twice normalized)) * (X*y - normalized) *
      (X*y + minus normalized) - cleared X (twice normalized) y :=
  abstract_congruence X normalized y twice minus twice_X minus_X normalized_approx

end PhiPrime

end
end TwoJets

section TwoSeries

/-! The normalized series in the four arguments T, -T, T² and T⁴. -/

open LaurentSeries
noncomputable section
namespace PhiPrime

abbrev T : ℂ⸨X⸩ := HahnSeries.single 1 1

theorem T_ne : T ≠ 0 := (startsWith_single 1 (1:ℂ)).ne_zero one_ne_zero

theorem subst_T : substXPow 2 T = T^2 := by
  change substXPow 2 (HahnSeries.single 1 (1:ℂ)) =
    (HahnSeries.single 1 (1:ℂ) : ℂ⸨X⸩)^2
  rw [←HahnSeries.ofPowerSeries_X,substXPow_coe,PowerSeries.expand_X,map_pow]

theorem coe_twice (a : PowerSeries ℂ) :
    (twice a : ℂ⸨X⸩) = substXPow 2 (a : ℂ⸨X⸩) :=
  (substXPow_coe 2 a).symm

theorem twice_normalized :
    (twice normalized : ℂ⸨X⸩) = T^2 * substXPow 2 J := by
  rw [coe_twice,normalized_coe,map_mul,subst_T]

theorem four_normalized :
    (twice (twice normalized) : ℂ⸨X⸩) = T^4 * substXPow 2 (substXPow 2 J) := by
  rw [coe_twice,twice_normalized,map_mul,map_pow,subst_T,←pow_mul]

theorem rescale_powseries (u : ℂˣ) (f : PowerSeries ℂ) :
    rescale u (f : ℂ⸨X⸩) = (PowerSeries.rescale (u:ℂ) f : ℂ⸨X⸩) := by
  ext n
  change ↑(u ^ n) * (f : ℂ⸨X⸩).coeff n = _
  rcases lt_or_ge n 0 with h|h
  · simp [PowerSeries.coeff_coe,h]
  · lift n to ℕ using h
    rw [coeff_coe_powerSeries,coeff_coe_powerSeries,PowerSeries.coeff_rescale,
      zpow_natCast,Units.val_pow_eq_pow_val]

theorem zeta_zero : ζ 2 0 = 1 := by
  apply Units.ext
  simp [coe_ζ]

theorem zeta_minus : (ζ 2 1 : ℂ) = -1 := by
  refine (sq_eq_one_iff.mp ?_).resolve_left (fun he => one_ne_zero
    (ζ_injective 2 (show ζ 2 1 = ζ 2 0 by rw [zeta_zero];exact Units.ext he)))
  rw [←Units.val_pow_eq_pow_val,ζ_pow,Units.val_one]

theorem minus_normalized :
    (minus normalized : ℂ⸨X⸩) = -(T * rescale (ζ 2 1) J) := by
  have he : rescale (ζ 2 1) T = -T := by
    change twist (.id ℂ) (ζ 2 1) (HahnSeries.single 1 1) = -T
    rw [twist_single,zpow_one,zeta_minus,RingHom.id_apply,mul_one]
    exact HahnSeries.single_neg _ _
  have h := rescale_powseries (ζ 2 1) normalized
  rw [zeta_minus] at h
  change (PowerSeries.rescale (-1:ℂ) normalized : ℂ⸨X⸩) = _
  rw [←h,normalized_coe,map_mul,he,neg_mul]

theorem scale_one (f : ℂ⸨X⸩) : rescale (ζ 2 0) f = f := by
  ext n
  change ↑((ζ 2 0) ^ n) * f.coeff n = _
  rw [zeta_zero,one_zpow,Units.val_one,one_mul]

theorem two_expansion (y : ℂ⸨X⸩) :
    ((Φ 2).map (intEval (substXPow 2 J))).eval y =
      (y - substXPow 2 (substXPow 2 J)) * (y - J) * (y - rescale (ζ 2 1) J) := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0,1} := by decide
  rw [Φ_expansion,h,Finset.prod_pair (by decide : (0 : ZMod 2) ≠ 1),scale_one]
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,mul_assoc]

end PhiPrime

end
end TwoSeries

section TwoSpec

/-!
Identification of the integral modular polynomial of level two by the
principal parts in the common Laurent parameter. The comparison takes
place at every integer value of the neighbour variable.
-/

open LaurentSeries Polynomial
open scoped Classical
noncomputable section
namespace PhiPrime

def formulaTwo {R : Type*} [CommRing R] (x y : R) : R :=
  y^3 + (-x^2 + 1488*x - 162000)*y^2 + (1488*x^2 + 40773375*x + 8748000000)*y +
    x^3 - 162000*x^2 + 8748000000*x - 157464000000000

theorem map_formulaTwo {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : R) :
    f (formulaTwo x y) = formulaTwo (f x) (f y) := by
  simp only [formulaTwo,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]

theorem cleared_factor {R : Type*} [CommRing R] (t x y a b c : R) :
    (t^4*y - t^4*a) * (t*y - t*b) * (t*y + -(t*c)) - cleared t (t^2*x) y =
    t^6 * ((y-a)*(y-b)*(y-c) - formulaTwo x y) := by
  unfold cleared formulaTwo
  ring

set_option maxHeartbeats 380000 in
theorem two_regular (y : PowerSeries ℂ) :
    (1:ℤ) ≤ (((Φ 2).map (intEval (substXPow 2 J))).eval (y : ℂ⸨X⸩) -
      formulaTwo (substXPow 2 J) (y : ℂ⸨X⸩)).orderTop := by
  obtain ⟨G,hG⟩ := jet_congruence y
  have he := congrArg (HahnSeries.ofPowerSeries ℤ ℂ) hG
  have hc (t u v : PowerSeries ℂ) :
      HahnSeries.ofPowerSeries ℤ ℂ (cleared t u v) = cleared (t : ℂ⸨X⸩) (u : ℂ⸨X⸩) (v : ℂ⸨X⸩) := by
    simp only [cleared,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
  simp only [map_sub,map_mul,map_pow,map_add,HahnSeries.ofPowerSeries_X,hc,
    four_normalized,twice_normalized,minus_normalized,normalized_coe] at he
  rw [cleared_factor,show (7:ℕ) = 6+1 by decide,pow_succ _ 6,
    mul_assoc ((HahnSeries.single (1:ℤ) (1:ℂ))^6)] at he
  rw [two_expansion,mul_left_cancel₀ (pow_ne_zero 6 T_ne) he]
  exact le_orderTop_mul (startsWith_single 1 (1:ℂ)).le (zero_le_orderTop_coe G)

set_option maxHeartbeats 380000 in
theorem two_constant (a : ℤ) : (Φ 2).eval (C a) = formulaTwo X (C a) := by
  rw [←sub_eq_zero]
  have hz : StartsWith (substXPow 2 J) (-2) 1 := by simpa using J_start.substXPow 2
  apply zero_of_regular (e := 2) hz (by decide)
  rw [map_sub,←eval_map_apply,map_formulaTwo]
  have he : intEval (substXPow 2 J) (C a) = ((a:PowerSeries ℂ) : ℂ⸨X⸩) := by
    simp [intEval]
  rw [he,intEval_X' (substXPow 2 J)]
  exact two_regular _

theorem two_explicit : Φ 2 = formulaTwo (C (X : ℤ[X])) X := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (C : ℤ → ℤ[X]) := C_injective
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨a,rfl⟩
  change (Φ 2).eval (C a) = _
  rw [two_constant]
  change _ = evalRingHom (C a) (formulaTwo (C (X : ℤ[X])) X)
  rw [map_formulaTwo]
  simp

theorem two_eval {R : Type*} [CommRing R] (x y : R) :
    ((Φ 2).map (intEval x)).eval y = formulaTwo x y := by
  rw [two_explicit]
  have hx : intEval x X = x := aeval_X _
  change (evalRingHom y) ((Polynomial.mapRingHom (intEval x))
    (formulaTwo (C (X : ℤ[X])) X)) = _
  rw [map_formulaTwo,map_formulaTwo]
  simp [hx]

theorem diagonal_two_factor {R : Type*} [CommRing R] (x : R) :
    intEval x ((Φ 2).eval (X:ℤ[X])) = -(x-1728)*(x-8000)*(x+3375)^2 := by
  rw [←eval_map_apply,show intEval x X = x from aeval_X _,two_eval,formulaTwo]
  ring

theorem parametrization_two {K : Type*} [Field K] (t : K) (ht : t ≠ 0) :
    ((Φ 2).map (intEval ((t+256)^3/t^2))).eval ((t+16)^3/t) = 0 := by
  rw [two_eval,formulaTwo]
  field_simp
  ring

end PhiPrime

end
end TwoSpec

section CMSeed

/-!
An integral polynomial of small positive degree whose roots are
periods with an imaginary multiplier nonsplit at p. We allow the
embedding into ℂ to depend on the root.
-/

open Modular UpperHalfPlane Polynomial PhiPrime
open scoped Classical
noncomputable section
namespace CMPeriod

variable {p : ℕ} [hp : Fact p.Prime]

def GoodRoot (p : ℕ) {E : Type} [Field E] [Algebra ℚ E] (x : E) : Prop :=
  ∃ (ι : E →ₐ[ℚ] ℂ) (τ : ℍ), Admissible p τ ∧ ι x = jInvariant τ

def GoodPoly (p : ℕ) (H : ℤ[X]) : Prop :=
  H.Monic ∧ ∀ x : AlgebraicClosure ℚ, intEval x H = 0 → GoodRoot p x

theorem GoodRoot.neighbor {q : ℕ} [Fact q.Prime] {E : Type} [Field E] [Algebra ℚ E]
    {x y : E} (hx : GoodRoot p x) (hne : q ≠ p)
    (h : ((Φ q).map (intEval x)).eval y = 0) : GoodRoot p y := by
  obtain ⟨ι,τ,ha,hx⟩ := hx
  have hy := congrArg ι.toRingHom h
  rw [map_eval_intEval, map_zero] at hy
  change ((Φ q).map (intEval (ι x))).eval (ι y) = 0 at hy
  rw [hx] at hy
  obtain ⟨ν,hν,he⟩ := ha.of_root hne hy
  exact ⟨ι,ν,hν,he.symm⟩

theorem good_minpoly {τ : ℍ} (hτ : Admissible p τ)
    (hi : IsIntegral ℤ (jInvariant τ)) :
    GoodPoly p (minpoly ℤ (jInvariant τ)) := by
  refine ⟨minpoly.monic hi,?_⟩
  intro x hx
  have he : minpoly ℚ (jInvariant τ) = minpoly ℚ x := by
    have hQ : IsIntegral ℚ (jInvariant τ) := hi.tower_top
    refine minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hQ) ?_ (minpoly.monic hQ)
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,aeval_map_algebraMap]
    exact hx
  have hy : aeval (jInvariant τ) (minpoly ℚ x) = 0 := by
    rw [←he,minpoly.aeval]
  obtain ⟨ι,hι⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun z => ⟨Algebra.IsIntegral.isIntegral z,IsAlgClosed.splits _⟩) hy
  exact ⟨ι,τ,hτ,hι⟩

private theorem from_equation {τ : ℍ} (hτ : Admissible p τ)
    (P : ℤ[X]) (hm : P.Monic) (he : intEval (jInvariant τ) P = 0)
    (hsmall : 12 * P.natDegree + 1 < p) :
    ∃ H : ℤ[X], GoodPoly p H ∧ 0 < H.natDegree ∧ 12 * H.natDegree + 1 < p := by
  have hi : IsIntegral ℤ (jInvariant τ) := ⟨P,hm,he⟩
  have hle := natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hi he) hm.ne_zero
  exact ⟨_,good_minpoly hτ hi,minpoly.natDegree_pos hi,by omega⟩

theorem seed (hl : 23 ≤ p) :
    ∃ H : ℤ[X], GoodPoly p H ∧ 0 < H.natDegree ∧ 12 * H.natDegree + 1 < p := by
  by_cases hn : ¬ IsSquare (-1 : ZMod p) ∨ ¬ IsSquare (-2 : ZMod p) ∨
      ¬ IsSquare (-7 : ZMod p)
  · obtain ⟨τ,ht,he⟩ := diagonal_two hn
    rw [diagonal_two_factor] at he
    have hz : ∃ a : ℤ, jInvariant τ = (a:ℂ) := by
      simp only [mul_eq_zero,neg_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),
        sub_eq_zero,add_eq_zero_iff_eq_neg] at he
      rcases he with (h|h)|h
      · exact ⟨1728,by simpa using h⟩
      · exact ⟨8000,by simpa using h⟩
      · exact ⟨-3375,by simpa using h⟩
    obtain ⟨a,ha⟩ := hz
    apply from_equation ht (Polynomial.X - C a) (monic_X_sub_C a)
    · simp [intEval,ha]
    · rw [natDegree_X_sub_C]
      omega
  have hs := CMSelection.select hl
  have hlarge := ((hs.resolve_left (fun h => hn (.inl h))).resolve_left
    (fun h => hn (.inr (.inl h)))).resolve_left (fun h => hn (.inr (.inr h)))
  obtain ⟨q,hq,hns,hb⟩ := hlarge
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨τ,ht,he⟩ := diagonal_prime q hns
  apply from_equation ht (diagonal q) (diagonal_spec q).1
  · rw [diagonal,map_neg,he,neg_zero]
  · rw [(diagonal_spec q).2]
    omega

end CMPeriod

end
end CMSeed

section TestRoots

/-! Enumerate roots with multiplicity, including shared zeros of numerator and denominator. -/

open Polynomial MazurLine
open scoped Classical
noncomputable section
namespace MazurQuotient

variable {A B : ℤ[X]} {p : ℕ} [Fact p.Prime]

theorem split_over_L (hm : A.Monic) :
    ∃ a : Fin A.natDegree → L, (∀ i, aeval (a i) A = 0) ∧
      ∀ z : L, aeval z A = ∏ i, (z - a i) := by
  let P := A.map (algebraMap ℤ L)
  have hP : P.Monic := hm.map _
  have hd : P.roots.toList.length = A.natDegree := by
    rw [Multiset.length_toList,←(IsAlgClosed.splits P).natDegree_eq_card_roots]
    exact hm.natDegree_map _
  rw [←hd]
  refine ⟨fun i => P.roots.toList[i.val],?_,?_⟩
  · intro i
    rw [←eval_map_algebraMap]
    apply (mem_roots hP.ne_zero).mp
    exact Multiset.mem_toList.mp (List.getElem_mem i.isLt)
  · intro z
    rw [←eval_map_algebraMap]
    change P.eval z = _
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hP]
    exact (congrArg (fun s : Multiset L => (s.map (z - ·)).prod)
      (Multiset.coe_toList P.roots).symm).trans (Fin.prod_univ_fun_getElem
        P.roots.toList (z - ·)).symm

theorem polyTest_supported (p : ℕ) [Fact p.Prime] (hA : A.Monic) (hB : B.Monic)
    (hd : A.natDegree = B.natDegree) :
    ∃ S : Finset L, (polyTest p A B hA hB hd).Supported S ∧
      ∀ x ∈ S, aeval x A = 0 ∨ aeval x B = 0 := by
  obtain ⟨a,ha,ea⟩ := split_over_L hA
  have h : ∃ b : Fin A.natDegree → L, (∀ i, aeval (b i) B = 0) ∧
      ∀ z : L, aeval z B = ∏ i, (z - b i) := by rw [hd];exact split_over_L hB
  obtain ⟨b,hb,eb⟩ := h
  refine ⟨Finset.univ.image a ∪ Finset.univ.image b,⟨_,a,b,?_,?_⟩,?_⟩
  · intro i
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i))⟩
  · intro z
    change aeval z A / aeval z B = _
    rw [ea,eb,Finset.prod_div_distrib]
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact .inl (ha i)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact .inr (hb i)

end MazurQuotient

end
end TestRoots

section CMTest

/-! From complex periods of all conjugate roots to the CM hypothesis in reciprocity. -/

open WeierstrassCurve Polynomial MazurLine IntermediateField CMPeriod
open scoped Classical
noncomputable section
namespace MazurQuotient

variable {p : ℕ} [Fact p.Prime]

theorem cmValue_of_good {x : L} (h : GoodRoot p x) : CMValue p x := by
  obtain ⟨ι,τ,⟨α,d,hα,hd,hs,hn,hst⟩,hj⟩ := h
  have : FiniteDimensional ℚ ℚ⟮x⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  have : NumberField ℚ⟮x⟯ := NumberField.of_module_finite ℚ ℚ⟮x⟯
  let A : WeierstrassCurve ℚ⟮x⟯ := ofJ (pointOf ℚ x)
  have hx : algebraMap ℚ⟮x⟯ L A.j = x := by unfold A;rw [ofJ_j];rfl
  refine ⟨ℚ⟮x⟯,inferInstance,A,inferInstance,d,hx,hn,?_⟩
  haveI : A.IsElliptic := by unfold A; infer_instance
  refine exists_certificate_L (A.map (algebraMap ℚ⟮x⟯ L)) ι τ ?_ α hα d hd hs hst
  exact (congrArg ι ((A.map_j (algebraMap ℚ⟮x⟯ L)).trans hx)).trans hj

theorem cmTest_of_good {A B : ℤ[X]} (hA : GoodPoly p A) (hB : GoodPoly p B)
    (hd : A.natDegree = B.natDegree) : CMTest (polyTest p A B hA.1 hB.1 hd) := by
  refine ⟨polyTest_constant p hA.1 hB.1 hd,?_⟩
  obtain ⟨S,hS,he⟩ := polyTest_supported p hA.1 hB.1 hd
  refine ⟨S,hS,?_⟩
  intro x hx
  rcases he x hx with h | h
  · exact ⟨⟨A,hA.1,h⟩,cmValue_of_good (hA.2 x h)⟩
  · exact ⟨⟨B,hB.1,h⟩,cmValue_of_good (hB.2 x h)⟩

end MazurQuotient

end
end CMTest
