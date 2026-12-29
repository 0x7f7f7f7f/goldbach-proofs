import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.GaussAction
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.IntegralOrbits
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ParameterChanges
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.RationalLifting
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.VerticalAction

section WLDiscFractionData

/-! Normalize a rational function on the closed Gauss unit ball by
the same scalar in numerator and denominator. -/

namespace WL.GaussData

open Polynomial

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
variable [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
variable [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)

theorem residue_polynomial (P : M[X]) (hb : ∀ n, ‖P.coeff n‖ ≤ 1) :
    D.res (D.j (inc (algebraMap M[X] (RatFunc M) P))) =
      inc (algebraMap k[X] (RatFunc k) (coeffMap r P)) := by
  let b := D.j.comp inc
  have hx : ‖b RatFunc.X‖ ≤ 1 := (D.norm_j _).le.trans D.norm_X.le
  have hx' : D.res (b RatFunc.X) = inc RatFunc.X := by
    rw [RingHom.comp_apply, D.comm, D.var]
  have hc (n : ℕ) : ‖(b.comp RatFunc.C) (P.coeff n)‖ ≤ 1 :=
    (D.norm_j _).le.trans ((D.norm_C _).le.trans (hb n))
  have hr (n : ℕ) : D.res ((b.comp RatFunc.C) (P.coeff n)) =
      (inc.comp RatFunc.C) (r (P.coeff n)) := by
    rw [RingHom.comp_apply, RingHom.comp_apply, D.comm, D.const _ (hb n)]
    rfl
  have he := (D.laws.eval_res _ _ r P hx hc hr).2
  rw [eval_rat, hx', eval_rat] at he
  exact he

theorem normalized_fraction (hr : ResidueLaws r) (z : RatFunc M) (hz : ‖D.b z‖ ≤ 1) :
    ∃ P Q : M[X], (∀ n, ‖P.coeff n‖ ≤ 1) ∧ (∀ n, ‖Q.coeff n‖ ≤ 1) ∧
      coeffMap r Q ≠ 0 ∧
      z = algebraMap M[X] (RatFunc M) P / algebraMap M[X] (RatFunc M) Q ∧
      D.res (D.j (inc z)) = inc (algebraMap k[X] (RatFunc k) (coeffMap r P) /
        algebraMap k[X] (RatFunc k) (coeffMap r Q)) := by
  let i := algebraMap M[X] (RatFunc M)
  obtain ⟨m, hm, hgm, hq, n, hn⟩ := scale_gauss z.denom_ne_zero
  let Q := C m⁻¹ * z.denom
  let P := C m⁻¹ * z.num
  have he : z * i Q = i P := by
    have hden : i z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
    dsimp only [P, Q]
    rw [map_mul, map_mul, mul_left_comm z]
    exact congrArg (fun t => i (C m⁻¹) * t) ((eq_div_iff hden).mp z.num_div_denom.symm)
  have hQ : ‖D.b (i Q)‖ = 1 := by
    dsimp only [Q, i]
    rw [map_mul, map_mul, norm_mul, D.gauss, D.gauss, gaussNorm_C]
    change ‖m⁻¹‖ * _ = _
    rw [norm_inv, ← hgm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
  have hP : ‖D.b (i P)‖ ≤ 1 := by rw [← he, map_mul, norm_mul, hQ, mul_one]; exact hz
  have hp (l : ℕ) : ‖P.coeff l‖ ≤ 1 :=
    (gauss_bound P l).trans ((D.gauss P).symm.le.trans hP)
  have hQ' : ‖D.j (inc (i Q))‖ = 1 := (D.norm_j _).trans hQ
  have hnz : D.res (D.j (inc (i Q))) ≠ 0 :=
    fun h => ((D.laws.zero_iff _ hQ'.le).mp h).ne hQ'
  have hi : i Q ≠ 0 := by
    intro h
    rw [h, map_zero, norm_zero] at hQ
    exact zero_ne_one hQ
  refine ⟨P, Q, hp, hq, ?_, (eq_div_iff hi).mpr he, ?_⟩
  · intro h
    have hc := congrArg (fun S : k[X] => S.coeff n) h
    rw [coeff_coeffMap hr.res_zero, hn, hr.res_one, coeff_zero] at hc
    exact one_ne_zero hc
  · rw [map_div₀, ← D.residue_polynomial P hp, ← D.residue_polynomial Q hq,
      eq_div_iff hnz, ← (D.laws.operations _ _ ((D.norm_j z).le.trans hz) hQ'.le).2,
      ← map_mul, ← map_mul]
    exact congrArg (fun t => D.res (D.j (inc t))) he

end WL.GaussData

end WLDiscFractionData

section WLDiscCoefficients

/-! A finite set of constants controls both descent and normalized
reduction of rational functions. For unbounded constants it suffices to
include their inverses in the same set. -/

namespace WL.GaussData

open Polynomial

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
variable [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
variable [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)

private theorem lift_coefficients {T : Type} [CommRing T] (ι : T →+* M) (s : T →+* k)
    (hr : ResidueLaws r) (he : ∀ t, r (ι t) = s t) (P : M[X])
    (hp : ∀ n ∈ P.support, P.coeff n ∈ Set.range ι) :
    ∃ U : T[X], U.map s = coeffMap r P ∧
      U.eval₂ (RatFunc.C.comp ι) RatFunc.X = algebraMap M[X] (RatFunc M) P := by
  have hl : P ∈ lifts ι := by
    rw [lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ∈ P.support
    · exact hp n hn
    · exact ⟨0, (map_zero ι).trans (notMem_support_iff.mp hn).symm⟩
  obtain ⟨U, rfl⟩ := (mem_lifts _).mp hl
  refine ⟨U, ?_, ?_⟩
  · ext n
    rw [coeff_map, coeff_coeffMap hr.res_zero, coeff_map, he]
  · rw [← eval₂_map]
    exact RatFunc.aeval_X_left_eq_algebraMap _

private theorem ratfunc_eval {K : Type} [Field K] (P : K[X]) :
    P.eval₂ RatFunc.C RatFunc.X = algebraMap K[X] (RatFunc K) P :=
  RatFunc.aeval_X_left_eq_algebraMap _

theorem finite_coefficients (hr : ResidueLaws r) (B A : Finset (RatFunc M))
    (hb : ∀ b ∈ B, ‖D.b b‖ ≤ 1) :
    ∃ S : Finset M, ∀ {T : Type} [CommRing T] (ι : T →+* M) (s : T →+* k),
      (∀ t, ‖ι t‖ ≤ 1 ∧ r (ι t) = s t) →
      (∀ m ∈ S, ‖m‖ ≤ 1 → m ∈ Set.range ι) →
      (∀ a ∈ A, ∀ {K : Type} [Field K] (i : AlgebraicClosure (RatFunc M) →+* AlgebraicClosure K),
        (∀ t, i (inc (RatFunc.C (ι t))) ∈ Set.range inc) →
        i (inc RatFunc.X) ∈ Set.range inc → i (inc a) ∈ Set.range inc) ∧
      (∀ b ∈ B, ∃ P Q : T[X], Q.map s ≠ 0 ∧
        b = P.eval₂ (RatFunc.C.comp ι) RatFunc.X / Q.eval₂ (RatFunc.C.comp ι) RatFunc.X ∧
        D.res (D.j (inc b)) = inc ((P.map s).eval₂ RatFunc.C RatFunc.X /
          (Q.map s).eval₂ RatFunc.C RatFunc.X)) := by
  classical
  choose P Q hp hq hn he hres using fun b : B => D.normalized_fraction hr b (hb _ b.property)
  let G := (A.image RatFunc.num ∪ A.image RatFunc.denom) ∪
    (Finset.univ.image P ∪ Finset.univ.image Q)
  let W := G.biUnion fun L => L.support.image L.coeff
  let S := W ∪ W.image Inv.inv
  refine ⟨S, ?_⟩
  intro T _ ι s hs hS
  have hm (L : M[X]) (hL : L ∈ G) (n : ℕ) (hn : n ∈ L.support) : L.coeff n ∈ W :=
    Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_image_of_mem L.coeff hn⟩
  constructor
  · intro a ha K _ i hc hx
    let F := (inc (F := K)).fieldRange
    let l := i.comp inc
    have hconst (m : M) (hw : m ∈ W) : l (RatFunc.C m) ∈ F := by
      by_cases hu : ‖m‖ ≤ 1
      · obtain ⟨t, rfl⟩ := hS _ (Finset.mem_union_left _ hw) hu
        exact hc t
      · have hi : ‖m⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge hu)).le
        obtain ⟨t, ht⟩ := hS _ (Finset.mem_union_right _ (Finset.mem_image_of_mem Inv.inv hw)) hi
        have ht' : l (RatFunc.C (ι t)) ∈ F := hc t
        rw [ht, map_inv₀, map_inv₀] at ht'
        simpa only [inv_inv] using F.inv_mem ht'
    have hpoly (L : M[X]) (hL : L ∈ G) : l (algebraMap M[X] (RatFunc M) L) ∈ F := by
      rw [← eval_rat, eval₂_eq_sum, sum_def]
      exact F.sum_mem fun n hn => F.mul_mem (hconst _ (hm L hL n hn)) (F.pow_mem hx n)
    change l a ∈ F
    rw [← a.num_div_denom, map_div₀]
    exact F.div_mem (hpoly _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem RatFunc.num ha))))
      (hpoly _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem RatFunc.denom ha))))
  · intro b hb'
    let z : B := ⟨b, hb'⟩
    have lift (L : M[X]) (hL : L ∈ G) (hl : ∀ n, ‖L.coeff n‖ ≤ 1) :=
      lift_coefficients ι s hr (fun t => (hs t).2) L
        (fun n hn => hS _ (Finset.mem_union_left _ (hm L hL n hn)) (hl n))
    obtain ⟨U, hu, hu'⟩ := lift (P z)
      (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem P
        (Finset.mem_univ z)))) (hp z)
    obtain ⟨V, hv, hv'⟩ := lift (Q z)
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem Q
        (Finset.mem_univ z)))) (hq z)
    refine ⟨U, V, by rw [hv]; exact hn z, by rw [hu', hv']; exact he z, ?_⟩
    rw [hu, hv, ratfunc_eval, ratfunc_eval]
    exact hres z

end WL.GaussData

end WLDiscCoefficients

section WLDiscSeries

/-! One choice of power series for every numerator and denominator works
for all target fraction fields, embeddings and compatible valuations. -/

namespace WL

open Polynomial

variable {T M k E : Type} [CommRing T] [Field k] [Field E] [Algebra (PowerSeries k) E]

private theorem series_eval {F Z : Type} [Field F] [Field Z]
    (i : RatFunc F →+* Z) (g : PowerSeries T →+* Z) (e : T →+* F) (U : PowerSeries T)
    (hc : ∀ t, i (RatFunc.C (e t)) = g (PowerSeries.C t))
    (hx : i RatFunc.X = g U) (P : T[X]) :
    i (P.eval₂ (RatFunc.C.comp e) RatFunc.X) = g (P.eval₂ PowerSeries.C U) := by
  have he : i.comp (RatFunc.C.comp e) = g.comp PowerSeries.C := RingHom.ext hc
  rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, he, hx]

theorem Vertical.fraction [IsFractionRing (PowerSeries k) E]
    {K V Ω : Type} [Field K] [Algebra (PowerSeries T) K]
    [NontriviallyNormedField V] [NontriviallyNormedField Ω] [Algebra V Ω]
    {s : T →+* k} {b : K →+* V} {j : AlgebraicClosure K →+* Ω}
    {res : Ω → AlgebraicClosure E} (h : Vertical s b j res)
    (u v : PowerSeries T) (hv : PowerSeries.map s v ≠ 0) :
    ‖j (inc (algebraMap (PowerSeries T) K u / algebraMap (PowerSeries T) K v))‖ ≤ 1 ∧
    res (j (inc (algebraMap (PowerSeries T) K u / algebraMap (PowerSeries T) K v))) =
      inc (algebraMap (PowerSeries k) E (PowerSeries.map s u) /
        algebraMap (PowerSeries k) E (PowerSeries.map s v)) := by
  obtain ⟨hu, heu⟩ := h.base u
  obtain ⟨hb, heb⟩ := h.base v
  let y := j (inc (algebraMap (PowerSeries T) K v))
  have hn : res y ≠ 0 := by
    rw [show y = _ from rfl, heb]
    exact fun h0 => hv (IsFractionRing.injective (PowerSeries k) E
      ((inc.injective (h0.trans (map_zero inc).symm)).trans (map_zero _).symm))
  have h1 : ‖y‖ = 1 := hb.antisymm (not_lt.mp fun hlt => hn ((h.zero_iff y hb).mpr hlt))
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (h1.trans_ne one_ne_zero)
  rw [map_div₀, map_div₀, map_div₀, ← heu, ← heb]
  have hd : ‖j (inc (algebraMap (PowerSeries T) K u)) / y‖ ≤ 1 := by
    rw [norm_div, h1, div_one]
    exact hu
  refine ⟨hd, (eq_div_iff hn).mpr ?_⟩
  rw [← (h.operations _ _ hd hb).2, div_mul_cancel₀ _ hy]

namespace GaussData

variable {V Ω : Type} [NontriviallyNormedField M] {r : M → k}
variable [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
variable [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)

theorem series_coefficients [IsFractionRing (PowerSeries k) E]
    (B : Finset (RatFunc M)) (ι : T →+* M) (s : T →+* k)
    (hb : ∀ b ∈ B, ∃ P Q : T[X], Q.map s ≠ 0 ∧
      b = P.eval₂ (RatFunc.C.comp ι) RatFunc.X / Q.eval₂ (RatFunc.C.comp ι) RatFunc.X ∧
      D.res (D.j (inc b)) = inc ((P.map s).eval₂ RatFunc.C RatFunc.X /
        (Q.map s).eval₂ RatFunc.C RatFunc.X))
    (q : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E)
    (qC : ∀ a, q (inc (RatFunc.C a)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C a)))
    (U : PowerSeries T)
    (qX : q (inc RatFunc.X) = inc (algebraMap (PowerSeries k) E (PowerSeries.map s U))) :
    ∃ u v : RatFunc M → PowerSeries T, (∀ b ∈ B, PowerSeries.map s (v b) ≠ 0) ∧
      ∀ {K : Type} [Field K] [Algebra (PowerSeries T) K]
        (i : AlgebraicClosure (RatFunc M) →+* AlgebraicClosure K),
        (∀ t, i (inc (RatFunc.C (ι t))) = inc (algebraMap (PowerSeries T) K (PowerSeries.C t))) →
        i (inc RatFunc.X) = inc (algebraMap (PowerSeries T) K U) →
        (∀ t ∈ B, i (inc t) =
          inc (algebraMap (PowerSeries T) K (u t) / algebraMap (PowerSeries T) K (v t))) ∧
        ∀ {V' Ω' : Type} [NontriviallyNormedField V'] [NontriviallyNormedField Ω']
          [Algebra V' Ω'] {b' : K →+* V'} {j : AlgebraicClosure K →+* Ω'}
          {res : Ω' → AlgebraicClosure E}, Vertical s b' j res →
          ∀ t ∈ B, ‖j (i (inc t))‖ ≤ 1 ∧ res (j (i (inc t))) = q (D.res (D.j (inc t))) := by
  choose! P Q hn he hr using hb
  let u (t : RatFunc M) := (P t).eval₂ PowerSeries.C U
  let v (t : RatFunc M) := (Q t).eval₂ PowerSeries.C U
  have hq (L : T[X]) : q (inc ((L.map s).eval₂ RatFunc.C RatFunc.X)) =
      inc (algebraMap (PowerSeries k) E (PowerSeries.map s (L.eval₂ PowerSeries.C U))) := by
    rw [eval₂_map]
    refine series_eval (q.comp inc)
      ((inc.comp (algebraMap (PowerSeries k) E)).comp (PowerSeries.map s)) s U ?_ qX L
    intro t
    change q (inc (RatFunc.C (s t))) =
      inc (algebraMap (PowerSeries k) E (PowerSeries.map s (PowerSeries.C t)))
    rw [PowerSeries.map_C, qC]
  have hv (t : RatFunc M) (ht : t ∈ B) : PowerSeries.map s (v t) ≠ 0 := by
    intro hz
    have heq := hq (Q t)
    rw [show PowerSeries.map s ((Q t).eval₂ PowerSeries.C U) = 0 from hz,
      map_zero, map_zero] at heq
    have h0 := (inc (F := RatFunc k)).injective ((q.injective (heq.trans (map_zero q).symm)).trans (map_zero inc).symm)
    exact RatFunc.algebraMap_ne_zero (hn t ht) ((RatFunc.aeval_X_left_eq_algebraMap _).symm.trans h0)
  refine ⟨u, v, hv, ?_⟩
  intro K _ _ i hiC hiX
  have hi (L : T[X]) : i (inc (L.eval₂ (RatFunc.C.comp ι) RatFunc.X)) =
      inc (algebraMap (PowerSeries T) K (L.eval₂ PowerSeries.C U)) :=
    series_eval (i.comp inc) (inc.comp (algebraMap (PowerSeries T) K)) ι U hiC hiX L
  have hf (t : RatFunc M) (ht : t ∈ B) : i (inc t) =
      inc (algebraMap (PowerSeries T) K (u t) / algebraMap (PowerSeries T) K (v t)) := by
    conv_lhs => rw [he t ht, map_div₀, map_div₀, hi, hi]
    rw [map_div₀]
  refine ⟨hf, ?_⟩
  intro V' Ω' _ _ _ b' j res H t ht
  rw [hf t ht, hr t ht, map_div₀ (inc (F := RatFunc k)), map_div₀ q, hq, hq,
    ← map_div₀ (inc (F := E))]
  exact H.fraction (u t) (v t) (hv t ht)

end GaussData
end WL

end WLDiscSeries

section WLSeriesDetect

/-! Descend a monic equation to the chosen open set. Injectivity keeps
both degrees occurring in the resultant unchanged. -/

namespace WL
open Polynomial

theorem resultant_derivative_map {D L : Type} [CommRing D] [CommRing L]
    {f : D →+* L} (hf : Function.Injective f) (P : D[X]) :
    (P.map f).resultant (P.map f).derivative = f (P.resultant P.derivative) := by
  rw [derivative_map,natDegree_map_eq_of_injective hf,natDegree_map_eq_of_injective hf,
    resultant_map_map]

theorem detect_monic {D K F : Type} [CommRing D] [Field K] [Field F] [Algebra D K]
    (hD : Function.Injective (algebraMap D K)) (P : F[X]) (hP : P.Monic)
    (i : AlgebraicClosure F →+* AlgebraicClosure K) (x : AlgebraicClosure F)
    (hx : aeval x P = 0)
    (hc : ∀ n, i (inc (P.coeff n)) ∈ Set.range (algebraMap D (AlgebraicClosure K)))
    (hr : ∃ δ : D, IsUnit δ ∧
      algebraMap D (AlgebraicClosure K) δ = i (inc (P.resultant P.derivative))) :
    Detected D (fun g : AG K => g (i x) = i x) := by
  have hinj : Function.Injective (algebraMap D (AlgebraicClosure K)) := by
    rw [IsScalarTower.algebraMap_eq D K _]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp hD
  have hl : P.map (i.comp inc) ∈ lifts (algebraMap D (AlgebraicClosure K)) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact hc n
  obtain ⟨Q,hQ⟩ := (mem_lifts _).mp hl
  have hm : Q.Monic := monic_of_injective hinj (hQ.symm ▸ hP.map _)
  obtain ⟨δ,hδ,hres⟩ := hr
  have he : Q.resultant Q.derivative = δ := by
    apply hinj
    rw [← resultant_derivative_map hinj,hQ,resultant_derivative_map (i.comp inc).injective]
    exact hres.symm
  have hd := (isUnit_resultant_iff_isCoprime (g := Q.derivative) hm).mp (he.symm ▸ hδ)
  have hu : IsCoprime (aeval (AdjoinRoot.root Q) Q) (aeval (AdjoinRoot.root Q) Q.derivative) :=
    hd.map (aeval (R := D) (AdjoinRoot.root Q)).toRingHom
  rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,isCoprime_zero_left] at hu
  have hz : aeval (i x) Q = 0 := by
    rw [← eval_map_algebraMap,hQ,← map_map,eval_map,eval₂_hom,eval_map_algebraMap,hx,map_zero]
  obtain ⟨B,b,a,e,hf,ht,y,hy⟩ := monic_cover Q hm hu (i x) hz
  exact ⟨B,b,a,e,hf,ht,fun _ hg => hy ▸ hg y⟩

end WL

end WLSeriesDetect

section WLSeriesAway

/-! A common denominator for all coefficients and both directions
of the resultant suffices, uniformly in the fraction field. -/

namespace WL
open Polynomial

theorem detect_away {T k F : Type} [CommRing T] [IsDomain T] [Field k] [Field F]
    (s : T →+* k) (P : F[X]) (hP : P.Monic)
    (x : AlgebraicClosure F) (hx : aeval x P = 0) (hδ : P.resultant P.derivative ≠ 0)
    (B : Finset F) (hB : ∀ n, P.coeff n ∈ B) (hr : P.resultant P.derivative ∈ B)
    (hi : (P.resultant P.derivative)⁻¹ ∈ B) (u v : F → PowerSeries T)
    (hv : ∀ b ∈ B, PowerSeries.map s (v b) ≠ 0) :
    ∃ d : PowerSeries T, PowerSeries.X ∣ d ∧ PowerSeries.map s d ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (PowerSeries T) K] [IsFractionRing (PowerSeries T) K]
        [Algebra (Localization.Away d) K] [IsScalarTower (PowerSeries T) (Localization.Away d) K]
        (i : AlgebraicClosure F →+* AlgebraicClosure K),
        (∀ b ∈ B, i (inc b) =
          inc (algebraMap (PowerSeries T) K (u b) / algebraMap (PowerSeries T) K (v b))) →
        Detected (Localization.Away d) (fun g : AG K => g (i x) = i x) := by
  let d := PowerSeries.X * ∏ b ∈ B, v b
  refine ⟨d,dvd_mul_right _ _,?_,?_⟩
  · unfold d
    rw [map_mul,PowerSeries.map_X,map_prod]
    exact mul_ne_zero PowerSeries.X_ne_zero (Finset.prod_ne_zero_iff.mpr hv)
  intro K _ _ _ _ _ i he
  let D := Localization.Away d
  have inj : Function.Injective (algebraMap D K) := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d)]
    intro a b
    refine ⟨congrArg _,?_⟩
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    exact fun h => congrArg _ (IsFractionRing.injective (PowerSeries T) K h)
  have H (b : F) (hb : b ∈ B) : i (inc b) ∈ Set.range (algebraMap D (AlgebraicClosure K)) := by
    have hu : IsUnit (algebraMap (PowerSeries T) D (v b)) :=
      IsLocalization.Away.isUnit_of_dvd d
        (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem v hb) _)
    obtain ⟨w,hw⟩ := isUnit_iff_exists_inv'.mp hu
    refine ⟨algebraMap (PowerSeries T) D (u b) * w,?_⟩
    rw [he b hb,IsScalarTower.algebraMap_apply D K _]
    apply congrArg inc
    rw [IsScalarTower.algebraMap_apply (PowerSeries T) D K (u b),
      IsScalarTower.algebraMap_apply (PowerSeries T) D K (v b)]
    apply (eq_div_iff (hu.map (algebraMap D K)).ne_zero).mpr
    rw [← map_mul,mul_assoc,hw,mul_one]
  apply detect_monic inj P hP i x hx (fun n => H _ (hB n))
  obtain ⟨a,ha⟩ := H _ hr
  obtain ⟨b,hb⟩ := H _ hi
  refine ⟨a,isUnit_iff_exists_inv.mpr ⟨b,?_⟩,ha⟩
  have hinj : Function.Injective (algebraMap D (AlgebraicClosure K)) := by
    rw [IsScalarTower.algebraMap_eq D K _]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp inj
  apply hinj
  rw [map_mul,ha,hb,← map_mul,← map_mul,mul_inv_cancel₀ hδ,map_one,map_one,map_one]

end WL

end WLSeriesAway

section WLSeriesParameter

/-! Lift any local coordinate through reduction, and verify the
transcendence needed for the induced rational function embeddings. -/

namespace WL
open IsLocalRing PowerSeries

theorem lift_parameter {T k : Type} [CommRing T] [IsLocalRing T] [Field k]
    (s : T →+* k) (hs : Function.Surjective s) {u : PowerSeries k} (hu : Parameter u) :
    ∃ U : PowerSeries T, constantCoeff U = 0 ∧ IsUnit (coeff 1 U) ∧ PowerSeries.map s U = u := by
  obtain ⟨a,ha⟩ := X_dvd_iff.mpr hu.1
  obtain ⟨b,hb⟩ := PowerSeries.map_surjective s hs a
  let U := X * b
  have he : PowerSeries.map s U = u := by rw [show U = _ from rfl,map_mul,map_X,hb,ha]
  refine ⟨U,by rw [show U = _ from rfl,map_mul,constantCoeff_X,zero_mul],?_,he⟩
  by_contra hn
  have h : coeff 1 U ∈ RingHom.ker s := by rw [ker_eq_maximalIdeal s hs]; exact hn
  apply hu.2
  rw [← he,coeff_map]
  exact h

theorem series_transcendental {T : Type} [CommRing T] [IsDomain T] {U : PowerSeries T}
    (h₀ : constantCoeff U = 0) (hne : U ≠ 0) : Transcendental T U := by
  intro h
  obtain ⟨a,ha,b,hb⟩ := h.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hne)
  have he := congrArg constantCoeff hb
  rw [PowerSeries.algebraMap_eq,constantCoeff_C,map_mul,h₀,zero_mul] at he
  exact ha he

theorem series_transcendental_frac {T : Type} [CommRing T] [IsDomain T]
    (L K : Type) [Field L] [Algebra T L] [IsFractionRing T L]
    [Field K] [Algebra (PowerSeries T) K] [IsFractionRing (PowerSeries T) K]
    [Algebra T K] [Algebra L K] [IsScalarTower T L K] [IsScalarTower T (PowerSeries T) K]
    {U : PowerSeries T} (h₀ : constantCoeff U = 0) (hne : U ≠ 0) :
    Transcendental L (algebraMap (PowerSeries T) K U) := by
  intro h
  exact series_transcendental h₀ hne
    ((isAlgebraic_algebraMap_iff (IsFractionRing.injective (PowerSeries T) K)).mp
      ((IsFractionRing.isAlgebraic_iff T L K).mpr h))

theorem series_transcendental_map {T : Type} [CommRing T] [IsDomain T]
    (K : Type) [Field K] [Algebra (PowerSeries T) K] [IsFractionRing (PowerSeries T) K]
    [Algebra T K] [IsScalarTower T (PowerSeries T) K]
    {U : PowerSeries T} (h₀ : constantCoeff U = 0) (hne : U ≠ 0) :
    Transcendental T (algebraMap (PowerSeries T) K U) :=
  (transcendental_algebraMap_iff (IsFractionRing.injective (PowerSeries T) K)).mpr
    (series_transcendental h₀ hne)

end WL

end WLSeriesParameter

section WLSeriesEmbedding

/-! Embed the algebraic constants over the coefficient ring first.
The lifted parameter stays transcendental over these constants. -/

namespace WL
open PowerSeries

theorem series_embedding (W : Type) {T M : Type} [CommRing W] [IsDomain W]
    [CommRing T] [IsDomain T] [Field M] [Algebra W T] [Algebra W M]
    [Algebra.IsAlgebraic W M] (hW : Function.Injective (algebraMap W M))
    (ψ : T →+* M) (hψ : Function.Injective ψ)
    (hw : ∀ w, ψ (algebraMap W T w) = algebraMap W M w)
    (U : PowerSeries T) (h₀ : constantCoeff U = 0) (h₁ : IsUnit (coeff 1 U))
    (K : Type) [Field K] [Algebra (PowerSeries T) K] [IsFractionRing (PowerSeries T) K] :
    ∃ i : AlgebraicClosure (RatFunc M) →+* AlgebraicClosure K,
      (∀ t, i (inc (RatFunc.C (ψ t))) = inc (algebraMap (PowerSeries T) K (C t))) ∧
      i (inc RatFunc.X) = inc (algebraMap (PowerSeries T) K U) := by
  let := ψ.toAlgebra
  have : IsScalarTower W T M := IsScalarTower.of_algebraMap_eq fun w => (hw w).symm
  have hWT : Function.Injective (algebraMap W T) := by
    intro a b h
    apply hW
    rw [← hw,← hw,h]
  have : Algebra.IsAlgebraic T M := Algebra.IsAlgebraic.extendScalars hWT
  let := ((algebraMap (PowerSeries T) K).comp C).toAlgebra
  have : IsScalarTower T (PowerSeries T) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hTK : Function.Injective (algebraMap T K) :=
    (IsFractionRing.injective (PowerSeries T) K).comp C_injective
  have hTC : Function.Injective (algebraMap T (AlgebraicClosure K)) := by
    rw [IsScalarTower.algebraMap_eq T K _]
    exact (inc (F := K)).injective.comp hTK
  have : Module.IsTorsionFree T M := Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  have : Module.IsTorsionFree T (AlgebraicClosure K) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hTC
  let j : M →ₐ[T] AlgebraicClosure K := IsAlgClosed.lift
  let := j.toRingHom.toAlgebra
  have : IsScalarTower T M (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun t => (j.commutes t).symm
  have hne : U ≠ 0 := by
    rintro rfl
    exact h₁.ne_zero (map_zero _)
  have ht : Transcendental T (inc (algebraMap (PowerSeries T) K U)) :=
    (transcendental_algebraMap_iff (inc (F := K)).injective).mpr
      (series_transcendental_map K h₀ hne)
  have hm := ht.extendScalars M
  let := (ratPoint hm).toAlgebra
  let i : AlgebraicClosure (RatFunc M) →ₐ[RatFunc M] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨i.toRingHom,fun t => ?_,(i.commutes _).trans (ratPoint_X hm)⟩
  exact (i.commutes _).trans ((ratPoint_C hm (ψ t)).trans
    ((j.commutes t).trans (IsScalarTower.algebraMap_apply T K _ t)))

end WL

end WLSeriesEmbedding

section WLActTransport

/-! Transport of a representation with good reduction to the chosen local
coordinate. Its conjugate has the prescribed vertical action. -/
namespace WL.GoodReduction

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r₀ : M → k}
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω] {D : GaussData r₀ V Ω}
    {p : ℕ} [Fact p.Prime] [Finite k] [CharP k p]
    {E H Z : Type} [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    [Group H] [Group Z] {θ : AG E →* H} {q : H →* Z}
    {T B : Type} [CommRing T] [IsLocalRing T] [CommRing B] [IsNoetherianRing B] [Algebra B T]
    [IsAdicComplete (Ideal.span {(p : B)}) B] {s : T →+* k} [IsAdicComplete (RingHom.ker s) T]
    {K V' Ω' : Type} [Field K] [Algebra (PowerSeries T) K] [IsFractionRing (PowerSeries T) K]
    [NontriviallyNormedField V'] [CompleteSpace V'] [NontriviallyNormedField Ω']
    [Algebra V' Ω'] [IsAlgClosure V' Ω'] {b : K →+* V'}
    {j : AlgebraicClosure K →+* Ω'} {res : Ω' → AlgebraicClosure E}

theorem transport (G : GoodReduction p D θ q)
    (r : B →+* k) (hr : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(p : B)})
    (hb : ∀ a, s (algebraMap B T a) = r a) (hs : Function.Surjective s)
    (hp : ∃ a : T, RingHom.ker s = Ideal.span {a})
    {U : PowerSeries T} (h₀ : PowerSeries.constantCoeff U = 0) (h₁ : IsUnit (PowerSeries.coeff 1 U))
    (d : PowerSeries T) [Algebra (Localization.Away d) K] (v : Vertical s b j res)
    (ρ : Gal(Ω'/V') →* AG K) (ν : Gal(Ω'/V') →* AG E)
    (hρ : ∀ t x, j (ρ t x) = t (j x)) (hν : ∀ t x, ‖x‖ ≤ 1 → res (t x) = ν t (res x))
    (i : RL M →+* AlgebraicClosure K) (hiX : i (inc RatFunc.X) = inc (algebraMap (PowerSeries T) K U))
    (hd : Detected (Localization.Away d) (fun g : AG K => g (i G.x) = i G.x))
    (f : AG K →* H)
    (hmatch : ∀ g : AG K, ∃ a : AG (RatFunc M), G.h a = f g ∧
      (∀ z ∈ tameCoordinates G.y G.e, g (i z) = i (a z)) ∧
      ∀ b : AG (RatFunc M), g (i (b G.x)) = i (a (b G.x)))
    (align : ∀ a : AG (RatFunc M), ‖j (i (a G.x))‖ ≤ 1 ∧
      res (j (i (a G.x))) = G.j (D.res (D.j (a G.x)))) :
    ∃ f' : AG K →* H,
      Detected (Localization.Away d) (fun g => f' g = 1) ∧
      (∀ t, f' (ρ t) = θ (ν t)) ∧
      ∀ h, ∃ g, RootAgree p (par T K) (res ∘ j) h g ∧ θ g = f' h := by
  let f' : AG K →* H := MonoidHom.mk' (fun g => G.w⁻¹ * f g * G.w) (by
    intro g h
    rw [map_mul]
    group)
  have comp (t : Gal(Ω'/V')) : f' (ρ t) = θ (ν t) := by
    obtain ⟨a,ha,_,ha'⟩ := hmatch (ρ t)
    have hx : ‖j (i G.x)‖ ≤ 1 ∧ res (j (i G.x)) = G.j (D.res (D.j G.x)) := align 1
    have he : ρ t (i G.x) = i (a G.x) := ha' 1
    change G.w⁻¹ * f (ρ t) * G.w = _
    rw [← ha]
    apply G.compare
    rw [← hx.2,← hν _ _ hx.1,← hρ,he,(align a).2]
  refine ⟨f',hd.mono ?_,comp,?_⟩
  · intro g hg
    obtain ⟨a,ha,_,ha'⟩ := hmatch g
    have he : g (i G.x) = i (a G.x) := ha' 1
    have hax : a G.x = G.x := i.injective (he.symm.trans hg)
    have ha1 : G.h a = G.h 1 := (G.separate a 1).mp (by rw [hax,AlgEquiv.one_apply])
    change G.w⁻¹ * f g * G.w = 1
    rw [← ha,ha1,map_one,mul_one,inv_mul_cancel]
  · have hy : i G.y ^ G.e = inc (algebraMap (PowerSeries T) K U) := by
      rw [← map_pow,G.root,hiX]
    apply v.tame_compatible p r hr hk hb hs hp h₀ h₁ ρ ν hρ hν θ q G.kernel f' comp
      G.pos G.prime hy
    apply transfer_control q G.h G.y G.pos G.control i f G.w
    intro g
    obtain ⟨a,ha,hc,_⟩ := hmatch g
    exact ⟨a,ha,hc⟩

end WL.GoodReduction

end WLActTransport

section WLExtend

noncomputable section
open scoped Classical
namespace WL

/-! A finite quotient is lifted with its full tame compatibility. -/

variable {T k E H : Type} [CommRing T] [Field k] [Field E] [Group H]

def LiftAt (p : ℕ) (s : T →+* k) (d : PowerSeries T)
    [Algebra (PowerSeries k) E] (θ : AG E →* H) : Prop :=
  ∀ (K V Ω : Type) [Field K] [Algebra (PowerSeries T) K] [IsFractionRing (PowerSeries T) K]
    [Algebra (Localization.Away d) K] [IsScalarTower (PowerSeries T) (Localization.Away d) K]
    [NontriviallyNormedField V] [CompleteSpace V]
    [NontriviallyNormedField Ω] [Algebra V Ω] [IsAlgClosure V Ω]
    (b : K →+* V) (j : AlgebraicClosure K →+* Ω) (res : Ω → AlgebraicClosure E),
    Vertical s b j res →
    ∀ (ρ : Gal(Ω/V) →* AG K) (ν : Gal(Ω/V) →* AG E),
      (∀ t x, j (ρ t x) = t (j x)) →
      (∀ t x, ‖x‖ ≤ 1 → res (t x) = ν t (res x)) →
      ∃ f : AG K →* H,
        Detected (Localization.Away d) (fun g => f g = 1) ∧
        (∀ t, f (ρ t) = θ (ν t)) ∧
        ∀ h, ∃ g, RootAgree p (par T K) (res ∘ j) h g ∧ θ g = f h

variable {p : ℕ} [Fact p.Prime] [CharP k p]
  [IsLocalRing T] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
  {Q : Type} [Group Q] [TopologicalSpace Q]

theorem extend_finite (s : T →+* k) (hs : Function.Surjective s)
    (d : PowerSeries T) (hx : PowerSeries.X ∣ d)
    (σ : AG E →* Q) (hσ : ∀ M : Subgroup Q, IsOpen (M : Set Q) →
      ∃ S : Finset (AlgebraicClosure E), ∀ g : AG E, (∀ x ∈ S, g x = x) → σ g ∈ M)
    (N : Subgroup Q) [N.Normal] (hn : IsOpen (N : Set Q))
    (ha : WildAvoid p (par k E) σ N)
    (h : LiftAt p s d ((QuotientGroup.mk' N).comp σ))
    (K V Ω : Type) [Field K] [Algebra (PowerSeries T) K] [IsFractionRing (PowerSeries T) K]
    [Algebra (Localization.Away d) K] [IsScalarTower (PowerSeries T) (Localization.Away d) K]
    [NontriviallyNormedField V] [CompleteSpace V]
    [NontriviallyNormedField Ω] [Algebra V Ω] [IsAlgClosure V Ω]
    (b : K →+* V) (j : AlgebraicClosure K →+* Ω) (res : Ω → AlgebraicClosure E)
    (v : Vertical s b j res) :
    ∃ τ : AG K →* Q,
      (∀ M : Subgroup Q, IsOpen (M : Set Q) →
        Detected (Localization.Away d) (fun g => τ g ∈ M)) ∧
      ∀ t : Gal(Ω/V), ∃ (g : AG K) (u : AG E),
        (∀ x, j (g x) = t (j x)) ∧
        (∀ x, ‖x‖ ≤ 1 → res (t x) = u (res x)) ∧ τ g = σ u := by
  obtain ⟨ρ,ν,hρ,hν⟩ := v.actions hs
  obtain ⟨f,hf,he,haction⟩ := h K V Ω b j res v ρ ν hρ hν
  have R := v.roots p
  obtain ⟨τ,hτ,hcover⟩ := glue_tame R σ hσ N hn ha f haction
  refine ⟨τ,fun M hM => ?_,fun t => ⟨ρ t,ν t,hρ t,hν t,hτ _ _ ?_ (he t).symm⟩⟩
  · obtain ⟨S,hS,hfix⟩ := hcover M hM
    exact (hf.inter (detect_coordinates p s hs d hx S hS)).mono
      (fun g hg => hfix g hg.1 hg.2)
  · intro x hx
    simp only [Function.comp_apply,hρ]
    exact (hν t _ (R.unit _ hx).le).symm

end WL

end

end WLExtend

section WLDiscSpecialize

/-! Specialize the normalized tests at a lifted coordinate. A single
conjugation of the embedding matches the complete reduced orbit while
preserving the tests defined over the rational function field. -/

namespace WL.GoodReduction

open Polynomial

variable {p : ℕ} [Fact p.Prime] {M k V Ω : Type} [NontriviallyNormedField M]
variable [Field k] [Finite k] [CharP k p] {red : M → k}
variable [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
variable [Algebra V Ω] [IsAlgClosure V Ω] {D : GaussData red V Ω}
variable {E H Z : Type} [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
variable [Group H] [Group Z] {θ : AG E →* H} {q : H →* Z} (G : GoodReduction p D θ q)

theorem specialize {W B T : Type} [CommRing W] [IsDomain W] [CommRing B]
    [IsNoetherianRing B] [IsAdicComplete (Ideal.span {(p : B)}) B]
    [CommRing T] [IsDomain T] [IsLocalRing T] [Algebra B T] [Algebra W T]
    [Algebra W M] [Algebra.IsAlgebraic W M] (hW : Function.Injective (algebraMap W M))
    (r : B →+* k) (hr : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(p : B)})
    (s : T →+* k) [IsAdicComplete (RingHom.ker s) T]
    (ψ : T →+* M) (hψ : Function.Injective ψ) (hw : ∀ w, ψ (algebraMap W T w) = algebraMap W M w)
    (hb : ∀ a, s (algebraMap B T a) = r a) (hs : Function.Surjective s)
    (hp : ∃ a : T, RingHom.ker s = Ideal.span {a})
    {L A : Finset (RatFunc M)} (tests : G.Tests L A)
    (ha : ∀ a ∈ A, ∀ {K : Type} [Field K] (i : RL M →+* AlgebraicClosure K),
      (∀ t, i (inc (RatFunc.C (ψ t))) ∈ Set.range inc) →
      i (inc RatFunc.X) ∈ Set.range inc → i (inc a) ∈ Set.range inc)
    (hl : ∀ b ∈ L, ∃ P Q : T[X], Q.map s ≠ 0 ∧
      b = P.eval₂ (RatFunc.C.comp ψ) RatFunc.X / Q.eval₂ (RatFunc.C.comp ψ) RatFunc.X ∧
      D.res (D.j (inc b)) = inc ((P.map s).eval₂ RatFunc.C RatFunc.X /
        (Q.map s).eval₂ RatFunc.C RatFunc.X)) :
    ∃ d : PowerSeries T, PowerSeries.X ∣ d ∧ PowerSeries.map s d ≠ 0 ∧ LiftAt p s d θ := by
  obtain ⟨U, h₀, h₁, hU⟩ := lift_parameter s hs G.parameter
  have hX : G.j (inc RatFunc.X) = inc (algebraMap (PowerSeries k) E (PowerSeries.map s U)) := by
    rw [hU, G.variable_image]
  obtain ⟨u, v, hv, he⟩ := D.series_coefficients L ψ s hl G.j G.coeff U hX
  obtain ⟨hn, hδ, hδ'⟩ := tests.unit
  obtain ⟨d, hd, hd', hdet⟩ := detect_away s (minpoly (RatFunc M) G.x)
    (minpoly.monic (Algebra.IsIntegral.isIntegral G.x)) G.x (minpoly.aeval _ _) hn
    L tests.coeff hδ hδ' u v hv
  refine ⟨d, hd, hd', ?_⟩
  intro K V' Ω' _ _ _ _ _ _ _ _ _ _ b j res vert ρ ν hρ hν
  obtain ⟨i, hiC, hiX⟩ := series_embedding W hW ψ hψ hw U h₀ h₁ K
  obtain ⟨hfrac, hres⟩ := he i hiC hiX
  obtain ⟨γ, hγ⟩ := tests.align vert.toResidueLaws (j.comp i) (hres vert)
  let I := i.comp γ.toRingEquiv.toRingHom
  have hI (a : RatFunc M) : I (inc a) = i (inc a) := congrArg i (γ.commutes a)
  have hA (a : RatFunc M) (h : a ∈ A) : I (inc a) ∈ Set.range inc := by
    rw [hI]
    exact ha a h i (fun t => ⟨_, (hiC t).symm⟩) ⟨_, hiX.symm⟩
  obtain ⟨f, hf⟩ := tests.descend I hA
  have hD := hdet K I (fun t ht => (hI _).trans (hfrac _ ht))
  exact G.transport r hr hk hb hs hp h₀ h₁ d vert ρ ν hρ hν I
    ((hI _).trans hiX) hD f hf hγ

end WL.GoodReduction

end WLDiscSpecialize
